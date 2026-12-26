/-
  Wave 65 — Stage 1 CLAUDE_AUDIT C55:
  Range-Guarded Fast `i64 <-> f64` vs Runtime `BigInt <-> f64` Conversion Soundness
  and Finiteness Preservation for Large Integers Overflowing `f64`
  (`verify/lean/Stage1C55BigIntFloatRoundTripSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero
  `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):
  models Stage-1 `lower_num_fast.zed`, `lower_f64_round.zed`, and `rt_shim.c` (`F64`,
  `RtInt`, `RangeFact`), proves range-guarded `IR_I2F`/`IR_F2I` equivalence to
  runtime `BigInt` conversions, exact finiteness iff `|n| < 2^1024 - 2^970`,
  lossless round-trips, and executable counterexample refutations (`CE1`–`CE7`).
-/

namespace ZedVerify.Stage1C55BigIntFloatRoundTripSound

set_option exponentiation.threshold 2048

/-! ## 1. IEEE-754 Binary64, Hybrid Runtime Integer & Range-Guard Models -/

def MAX_EXACT_INT : Nat := 2 ^ 53
def I64_MIN : Int := -(2 ^ 63 : Int)
def I64_MAX : Int := (2 ^ 63 : Int) - 1
def F64_OVERFLOW_THRESH : Nat := 2 ^ 1024 - 2 ^ 970  -- DBL_MAX + ulp/2
inductive F64 where
  | zero (neg : Bool) | normal (neg : Bool) (sig : Nat) (unb : Int)
  | subnormal (neg : Bool) (frac : Nat) | inf (neg : Bool) | nan
  deriving DecidableEq, Repr

def F64.WellFormed : F64 → Prop
  | .zero _ | .inf _ | .nan => True
  | .normal _ sig unb       => 2 ^ 52 ≤ sig ∧ sig < 2 ^ 53 ∧ -1022 ≤ unb ∧ unb ≤ 1023
  | .subnormal _ frac       => 1 ≤ frac ∧ frac < 2 ^ 52

def F64.isFinite : F64 → Bool
  | .zero _ | .normal _ _ _ | .subnormal _ _ => true
  | .inf _ | .nan                            => false
inductive RtInt where | i64 (v : Int) | big (v : Int) deriving DecidableEq, Repr
def RtInt.toInt : RtInt → Int | .i64 v | .big v => v
def inI64Range (n : Int) : Bool := decide (I64_MIN ≤ n ∧ n ≤ I64_MAX)
def canonRtInt (n : Int) : RtInt := if inI64Range n then .i64 n else .big n
inductive RangeFact where
  | exactI64 (lo hi : Int) | exactF64Int (lo hi : Int) | boundedFinite (bound : Nat) | unknown
  deriving DecidableEq, Repr

def RangeFact.Sound (rf : RangeFact) (n : Int) : Prop :=
  match rf with
  | .exactI64 lo hi      => lo ≤ n ∧ n ≤ hi ∧ I64_MIN ≤ lo ∧ hi ≤ I64_MAX
  | .exactF64Int lo hi   =>
      lo ≤ n ∧ n ≤ hi ∧ -(MAX_EXACT_INT : Int) ≤ lo ∧ hi ≤ (MAX_EXACT_INT : Int)
  | .boundedFinite bound => n.natAbs < bound ∧ bound ≤ F64_OVERFLOW_THRESH
  | .unknown             => True
inductive ConvMode where | fastI64 | rtBigInt deriving DecidableEq, Repr
def selectI2FMode : RangeFact → ConvMode
  | .exactI64 lo hi => if decide (I64_MIN ≤ lo ∧ hi ≤ I64_MAX) then .fastI64 else .rtBigInt
  | .exactF64Int lo hi =>
      if decide (-(MAX_EXACT_INT : Int) ≤ lo ∧ hi ≤ (MAX_EXACT_INT : Int)) then .fastI64 else .rtBigInt
  | .boundedFinite _ | .unknown => .rtBigInt

/-! ## 2. Structurally Recursive Bit-Length & Exact RN-Even `BigInt -> F64` -/

def bitLenFuel : Nat → Nat → Nat
  | 0, _        => 0
  | fuel + 1, m => if m == 0 then 0 else 1 + bitLenFuel fuel (m / 2)
def natBitLen (m : Nat) : Nat := bitLenFuel 1025 m
private theorem pow2_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
private theorem pow2_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) h
private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

theorem bitLenFuel_pos {fuel m : Nat} (hf : 0 < fuel) (hm : 0 < m) : 1 ≤ bitLenFuel fuel m := by
  cases fuel with | zero => contradiction | succ f => simp [bitLenFuel, Nat.ne_of_gt hm]

theorem bitLenFuel_exact : ∀ fuel m : Nat, 0 < m → m < 2 ^ fuel →
    2 ^ (bitLenFuel fuel m - 1) ≤ m ∧ m < 2 ^ bitLenFuel fuel m := by
  intro fuel; induction fuel with
  | zero => intro m hm hlt; omega
  | succ f ih =>
    intro m hm hlt
    simp only [bitLenFuel, beq_iff_eq, Nat.ne_of_gt hm, ↓reduceIte]
    by_cases hq0 : m / 2 = 0
    · have hm1 : m = 1 := by omega
      subst hm1; have h0 : bitLenFuel f 0 = 0 := by cases f <;> rfl
      simp [h0]
    · have hqpos : 0 < m / 2 := Nat.pos_of_ne_zero hq0
      have hqlt : m / 2 < 2 ^ f := by rw [Nat.pow_succ] at hlt; omega
      have hfpos : 0 < f := by cases f with | zero => omega | succ _ => exact Nat.succ_pos _
      have hrec := ih (m / 2) hqpos hqlt
      have hbl := bitLenFuel_pos hfpos hqpos
      have hsub : 1 + bitLenFuel f (m / 2) - 1 = (bitLenFuel f (m / 2) - 1) + 1 := by omega
      rw [hsub, Nat.add_comm 1 (bitLenFuel f (m / 2)), Nat.pow_succ, Nat.pow_succ]; omega

theorem bitLenFuel_sat : ∀ fuel m : Nat, 2 ^ fuel ≤ m → bitLenFuel fuel m = fuel := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro m hge
    have hmpos := Nat.lt_of_lt_of_le (pow2_pos _) hge
    have hdiv : 2 ^ f ≤ m / 2 := by rw [Nat.pow_succ] at hge; omega
    simp only [bitLenFuel, beq_iff_eq, Nat.ne_of_gt hmpos, ↓reduceIte]
    have := ih (m / 2) hdiv; omega

theorem natBitLen_le_of_lt {m k : Nat} (hk : k ≤ 1025) (h : m < 2 ^ k) : natBitLen m ≤ k := by
  by_cases hm : m = 0
  · subst hm; simp [natBitLen, bitLenFuel]
  · have hmpos := Nat.pos_of_ne_zero hm
    have hlb := (bitLenFuel_exact 1025 m hmpos (Nat.lt_of_lt_of_le h (pow2_le hk))).1
    have hpow : natBitLen m - 1 < k := Nat.lt_of_not_ge fun hge =>
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt hlb h) (pow2_le hge)
    have := bitLenFuel_pos (fuel := 1025) (by decide) hmpos; omega

theorem natBitLen_eq_of_bounds {m b : Nat} (hb : b + 1 ≤ 1025)
    (hlo : 2 ^ b ≤ m) (hhi : m < 2 ^ (b + 1)) : natBitLen m = b + 1 := by
  have hmpos := Nat.lt_of_lt_of_le (pow2_pos _) hlo
  have hle := natBitLen_le_of_lt hb hhi
  have hub := (bitLenFuel_exact 1025 m hmpos (Nat.lt_of_lt_of_le hhi (pow2_le hb))).2
  have hgt : b < natBitLen m := Nat.lt_of_not_ge fun hle' =>
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt hlo hub) (pow2_le hle')
  omega

def rnEvenStep (m shift : Nat) : Nat :=
  let q := m / 2 ^ shift
  let rem := m % 2 ^ shift
  let half := 2 ^ (shift - 1)
  if rem > half ∨ (rem = half ∧ q % 2 = 1) then q + 1 else q

def natToF64 (neg : Bool) (m : Nat) : F64 :=
  if m == 0 then .zero false
  else
    let msb := natBitLen m - 1
    if msb ≤ 52 then .normal neg (m * 2 ^ (52 - msb)) (msb : Int)
    else if msb > 1023 then .inf neg
    else
      let q' := rnEvenStep m (msb - 52)
      if q' == 2 ^ 53 then
        if msb + 1 > 1023 then .inf neg else .normal neg (2 ^ 52) ((msb + 1 : Nat) : Int)
      else .normal neg q' (msb : Int)

def bigIntToF64 (n : Int) : F64 := natToF64 (decide (n < 0)) n.natAbs
def i64ToF64Fast (v : Int) : F64 := natToF64 (decide (v < 0)) v.natAbs
def evalI2F (mode : ConvMode) (r : RtInt) : Option F64 :=
  match mode, r with
  | .fastI64, .i64 v => some (i64ToF64Fast v)
  | .fastI64, .big _ => none
  | .rtBigInt, r     => some (bigIntToF64 r.toInt)

/-! ## 3. Core Soundness & Exact Finiteness Characterization Theorems (C55) -/

private theorem thresh_decomp : F64_OVERFLOW_THRESH = 2 ^ 971 * (2 ^ 53 - 1) + 2 ^ 970 := by decide
private theorem thresh_bounds :
    2 ^ 1023 < F64_OVERFLOW_THRESH ∧ F64_OVERFLOW_THRESH < 2 ^ 1024 := by decide

private theorem rnEvenStep_lt_of_lt_thresh {m : Nat} (hm : m < F64_OVERFLOW_THRESH) :
    rnEvenStep m 971 < 2 ^ 53 := by
  have hlt : m < 2 ^ 971 * 2 ^ 53 := by rw [← Nat.pow_add]; exact Nat.lt_trans hm thresh_bounds.2
  have hq_lt : m / 2 ^ 971 < 2 ^ 53 := Nat.div_lt_of_lt_mul hlt
  dsimp only [rnEvenStep]
  by_cases hqmax : m / 2 ^ 971 = 2 ^ 53 - 1
  · have hrem_lt : m % 2 ^ 971 < 2 ^ 970 := by
      have hdm := Nat.div_add_mod m (2 ^ 971)
      rw [hqmax] at hdm; rw [thresh_decomp] at hm; omega
    have hno : ¬ (m % 2 ^ 971 > 2 ^ (971 - 1) ∨
        (m % 2 ^ 971 = 2 ^ (971 - 1) ∧ (m / 2 ^ 971) % 2 = 1)) := by omega
    simp only [hno, ↓reduceIte]; exact hq_lt
  · split <;> omega

private theorem rnEvenStep_eq_of_ge_thresh {m : Nat}
    (hlo : F64_OVERFLOW_THRESH ≤ m) (hhi : m < 2 ^ 1024) : rnEvenStep m 971 = 2 ^ 53 := by
  have hlt : m < 2 ^ 971 * 2 ^ 53 := by rw [← Nat.pow_add]; exact hhi
  have hq_lt : m / 2 ^ 971 < 2 ^ 53 := Nat.div_lt_of_lt_mul hlt
  have hdm := Nat.div_add_mod m (2 ^ 971)
  have hmlt := Nat.mod_lt m (pow2_pos 971)
  have hq_eq : m / 2 ^ 971 = 2 ^ 53 - 1 :=
    Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun h => by
      have hmul := Nat.mul_le_mul_left (2 ^ 971) (show m / 2 ^ 971 ≤ 2 ^ 53 - 2 by omega)
      have hadd : 2 ^ 971 * (2 ^ 53 - 2) + 2 ^ 971 = 2 ^ 971 * (2 ^ 53 - 1) := by decide
      rw [thresh_decomp] at hlo; omega)
  have hrem_ge : 2 ^ 970 ≤ m % 2 ^ 971 := by rw [hq_eq] at hdm; rw [thresh_decomp] at hlo; omega
  have hodd : (m / 2 ^ 971) % 2 = 1 := by rw [hq_eq]
  have hyes : m % 2 ^ 971 > 2 ^ (971 - 1) ∨
      (m % 2 ^ 971 = 2 ^ (971 - 1) ∧ (m / 2 ^ 971) % 2 = 1) := by omega
  dsimp only [rnEvenStep]; simp only [hyes, ↓reduceIte]; rw [hq_eq]

/-- Theorem 1 (C55 Range-Guarded `IR_I2F` Equivalence):
    Whenever `rf.Sound n`, range-guarded lowering agrees bit-for-bit with `bigIntToF64`. -/
theorem guarded_i2f_equiv_bigint (rf : RangeFact) (n : Int) (hs : rf.Sound n) :
    evalI2F (selectI2FMode rf) (canonRtInt n) = some (bigIntToF64 n) := by
  cases rf with
  | exactI64 lo hi =>
    rcases hs with ⟨hlo, hhi, hmin, hmax⟩
    have hin : inI64Range n = true := decide_eq_true ⟨Int.le_trans hmin hlo, Int.le_trans hhi hmax⟩
    have hg : decide (I64_MIN ≤ lo ∧ hi ≤ I64_MAX) = true := decide_eq_true ⟨hmin, hmax⟩
    simp [selectI2FMode, hg, canonRtInt, hin, evalI2F, i64ToF64Fast, bigIntToF64]
  | exactF64Int lo hi =>
    rcases hs with ⟨hlo, hhi, hmin, hmax⟩
    have hin : inI64Range n = true := decide_eq_true
      ⟨Int.le_trans (by decide : I64_MIN ≤ -(MAX_EXACT_INT : Int)) (Int.le_trans hmin hlo),
       Int.le_trans (Int.le_trans hhi hmax) (by decide : (MAX_EXACT_INT : Int) ≤ I64_MAX)⟩
    have hg : decide (-(MAX_EXACT_INT : Int) ≤ lo ∧ hi ≤ (MAX_EXACT_INT : Int)) = true :=
      decide_eq_true ⟨hmin, hmax⟩
    simp [selectI2FMode, hg, canonRtInt, hin, evalI2F, i64ToF64Fast, bigIntToF64]
  | boundedFinite _ | unknown =>
    simp [selectI2FMode, evalI2F, canonRtInt]; split <;> rfl

theorem natToF64_finite_of_lt (neg : Bool) {m : Nat} (hm : m < F64_OVERFLOW_THRESH) :
    (natToF64 neg m).isFinite = true := by
  by_cases hz : m = 0
  · subst hz; rfl
  · have hbl : natBitLen m ≤ 1024 := natBitLen_le_of_lt (by decide) (Nat.lt_trans hm thresh_bounds.2)
    have hnotgt : ¬ (natBitLen m - 1 > 1023) := by omega
    unfold natToF64; simp only [beq_iff_eq, hz, ↓reduceIte, hnotgt]
    split
    · rfl
    · split
      · rename_i _ hqeq
        have hnot1024 : ¬ (natBitLen m - 1 + 1 > 1023) := fun hge => by
          have hmsb : natBitLen m - 1 = 1023 := by omega
          rw [hmsb] at hqeq; exact Nat.ne_of_lt (rnEvenStep_lt_of_lt_thresh hm) hqeq
        simp [hnot1024, F64.isFinite]
      · rfl

theorem natToF64_inf_of_ge (neg : Bool) {m : Nat} (hm : F64_OVERFLOW_THRESH ≤ m) :
    natToF64 neg m = .inf neg := by
  have hgt1023 : 2 ^ 1023 < m := Nat.lt_of_lt_of_le thresh_bounds.1 hm
  have hmpos := Nat.lt_trans (pow2_pos 1023) hgt1023
  unfold natToF64; simp only [beq_iff_eq, Nat.ne_of_gt hmpos, ↓reduceIte]
  by_cases hbig : 2 ^ 1024 ≤ m
  · have hmsb_gt : natBitLen m - 1 > 1023 := by
      by_cases hsat : 2 ^ 1025 ≤ m
      · have := bitLenFuel_sat 1025 m hsat; unfold natBitLen; omega
      · have hub := (bitLenFuel_exact 1025 m hmpos (Nat.lt_of_not_ge hsat)).2
        have hgt : 1024 < natBitLen m := Nat.lt_of_not_ge fun hle =>
          Nat.not_le_of_gt (Nat.lt_of_le_of_lt hbig hub) (pow2_le hle)
        omega
    simp [show ¬ (natBitLen m - 1 ≤ 52) by omega, hmsb_gt]
  · have hlt := Nat.lt_of_not_ge hbig
    have hbl := natBitLen_eq_of_bounds (by decide) (Nat.le_of_lt hgt1023) hlt
    have hrn := rnEvenStep_eq_of_ge_thresh hm hlt
    rw [hbl]; simp only [↓reduceIte, Nat.lt_irrefl, hrn]; rfl

/-- Theorem 2 (Exact C55 Finiteness iff Characterization):
    `bigIntToF64 n` is finite IF AND ONLY IF `|n| < F64_OVERFLOW_THRESH = 2^1024 - 2^970`. -/
theorem bigIntToF64_finite_iff (n : Int) :
    (bigIntToF64 n).isFinite = true ↔ n.natAbs < F64_OVERFLOW_THRESH := by
  constructor
  · intro hfin
    exact Nat.lt_of_not_ge fun hge => by
      have hinf := natToF64_inf_of_ge (decide (n < 0)) hge
      simp [bigIntToF64, hinf, F64.isFinite] at hfin
  · exact natToF64_finite_of_lt (decide (n < 0))

/-- Theorem 3 (Range-Guarded `i64 -> f64` Finiteness Preservation):
    Every `i64` converts finitely, justifying `#notFinite` elision on `IR_I2F`. -/
theorem i64_to_f64_always_finite {n : Int} (hlo : I64_MIN ≤ n) (hhi : n ≤ I64_MAX) :
    (bigIntToF64 n).isFinite = true := by
  rw [bigIntToF64_finite_iff]
  have habs : n.natAbs ≤ 2 ^ 63 := by simp only [I64_MIN, I64_MAX] at hlo hhi; omega
  exact Nat.lt_trans (Nat.lt_of_le_of_lt habs (pow2_lt (by decide))) thresh_bounds.1

/-- Theorem 4 (Large BigInt Overflow): `|n| ≥ F64_OVERFLOW_THRESH` overflows to `±Inf`. -/
theorem overflow_bigint_to_f64_inf {n : Int} (hge : F64_OVERFLOW_THRESH ≤ n.natAbs) :
    bigIntToF64 n = .inf (decide (n < 0)) ∧ (bigIntToF64 n).isFinite = false := by
  have hinf := natToF64_inf_of_ge (decide (n < 0)) hge
  exact ⟨hinf, by simp [bigIntToF64, hinf, F64.isFinite]⟩

/-! ## 4. `F64 -> Int` Conversion (`f64ToBigInt` vs `f64ToI64Fast`) & Round-Trips -/

def f64ToBigInt : F64 → Option Int
  | .zero _ | .subnormal _ _ => some 0
  | .normal neg sig unb =>
      if unb < 0 then some 0
      else
        let mag := if unb ≥ 52 then sig * 2 ^ (unb - 52).toNat else sig / 2 ^ (52 - unb).toNat
        some (if neg then -(mag : Int) else (mag : Int))
  | .inf _ | .nan => none
def f64FitsI64 : F64 → Bool
  | .zero _ | .subnormal _ _ => true
  | .normal neg sig unb      => decide (unb < 63 ∨ (neg = true ∧ unb = 63 ∧ sig = 2 ^ 52))
  | .inf _ | .nan            => false
def f64ToI64Fast (x : F64) : Option Int := if f64FitsI64 x then f64ToBigInt x else none

/-- Theorem 5 (`f64ToBigInt` Definedness iff Finiteness). -/
theorem f64ToBigInt_isSome_iff_finite (x : F64) : (f64ToBigInt x).isSome = x.isFinite := by
  cases x with
  | zero _ | subnormal _ _ | inf _ | nan => rfl
  | normal _ _ _ => simp only [f64ToBigInt, F64.isFinite]; split <;> rfl

/-- Theorem 6 (Range-Guarded `f64 -> i64` Equivalence & `i64` Bounds). -/
theorem guarded_f2i_equiv_bigint {x : F64} (hwf : x.WellFormed) (hfit : f64FitsI64 x = true) :
    ∃ v, f64ToI64Fast x = some v ∧ f64ToBigInt x = some v ∧ I64_MIN ≤ v ∧ v ≤ I64_MAX := by
  cases x with
  | zero _ | subnormal _ _ =>
    exact ⟨0, by simp [f64ToI64Fast, f64FitsI64, f64ToBigInt], rfl, by decide, by decide⟩
  | inf _ | nan => simp [f64FitsI64] at hfit
  | normal neg sig unb =>
    rcases hwf with ⟨_, hsig_hi, _, _⟩
    simp only [f64FitsI64, decide_eq_true_eq] at hfit
    rw [show f64ToI64Fast (.normal neg sig unb) = f64ToBigInt (.normal neg sig unb) by
      simp [f64ToI64Fast, f64FitsI64, hfit]]
    by_cases hlt0 : unb < 0
    · exact ⟨0, by simp [f64ToBigInt, hlt0], by simp [f64ToBigInt, hlt0], by decide, by decide⟩
    · let mag := if unb ≥ 52 then sig * 2 ^ (unb - 52).toNat else sig / 2 ^ (52 - unb).toNat
      refine ⟨if neg then -(mag : Int) else (mag : Int),
        by simp [f64ToBigInt, hlt0, mag], by simp [f64ToBigInt, hlt0, mag], ?_, ?_⟩
      all_goals
        rcases hfit with hlt63 | ⟨rfl, rfl, rfl⟩
        · have hmag_lt : mag < 2 ^ 63 := by
            dsimp only [mag]; split
            · have hm := Nat.lt_of_lt_of_le
                (Nat.mul_lt_mul_of_pos_right hsig_hi (pow2_pos _))
                (Nat.mul_le_mul_left _ (pow2_le (show (unb - 52).toNat ≤ 10 by omega)))
              exact Nat.lt_of_lt_of_le hm (by decide)
            · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans hsig_hi (by decide))
          cases neg <;> simp only [I64_MIN, I64_MAX] <;> omega
        · simp only [mag, I64_MIN, I64_MAX]; decide

/-- Theorem 7 (Lossless `int -> f64 -> int` Round-Trip for `|n| ≤ 2^53`). -/
theorem int_f64_int_roundtrip_exact {n : Int} (hbound : n.natAbs ≤ MAX_EXACT_INT) :
    f64ToBigInt (bigIntToF64 n) = some n ∧ f64ToI64Fast (i64ToF64Fast n) = some n := by
  have hneg_eq : (if decide (n < 0) then -(n.natAbs : Int) else (n.natAbs : Int)) = n := by
    cases h : decide (n < 0) <;> simp_all <;> omega
  have hboth : f64ToBigInt (bigIntToF64 n) = some n ∧ f64FitsI64 (bigIntToF64 n) = true := by
    by_cases hz : n = 0
    · subst hz; decide
    · have hnz := Nat.ne_of_gt (Int.natAbs_pos.mpr hz)
      by_cases htop : n.natAbs = 2 ^ 53
      · have hconv : bigIntToF64 n = .normal (decide (n < 0)) (2 ^ 52) 53 := by
          unfold bigIntToF64; rw [htop]; cases decide (n < 0) <;> decide
        rw [hconv]; refine ⟨?_, by simp [f64FitsI64]⟩
        cases h : decide (n < 0) <;> simp_all [f64ToBigInt] <;> omega
      · have hlt53 : n.natAbs < 2 ^ 53 := by simp only [MAX_EXACT_INT] at hbound; omega
        have hmsb_le : natBitLen n.natAbs - 1 ≤ 52 := by
          have := natBitLen_le_of_lt (by decide) hlt53; omega
        have hconv : bigIntToF64 n =
            .normal (decide (n < 0)) (n.natAbs * 2 ^ (52 - (natBitLen n.natAbs - 1)))
              ((natBitLen n.natAbs - 1 : Nat) : Int) := by
          unfold bigIntToF64 natToF64; simp [hnz, hmsb_le]
        rw [hconv]; refine ⟨?_, by simp only [f64FitsI64, decide_eq_true_eq]; left; omega⟩
        simp only [f64ToBigInt, show ¬ (((natBitLen n.natAbs - 1 : Nat) : Int) < 0) by omega,
          ↓reduceIte]
        by_cases h52 : natBitLen n.natAbs - 1 = 52
        · simp only [h52, Nat.sub_self, Nat.pow_zero, Nat.mul_one]; simpa using hneg_eq
        · have hsub : (52 - ((natBitLen n.natAbs - 1 : Nat) : Int)).toNat =
              52 - (natBitLen n.natAbs - 1) := by omega
          simp only [show ¬ (((natBitLen n.natAbs - 1 : Nat) : Int) ≥ 52) by omega, ↓reduceIte, hsub]
          rw [Nat.mul_div_cancel _ (pow2_pos _)]; exact congrArg some hneg_eq
  exact ⟨hboth.1, by
    change (if f64FitsI64 (bigIntToF64 n) = true then f64ToBigInt (bigIntToF64 n) else none) = some n
    rw [hboth.2]; exact hboth.1⟩

/-- Theorem 8 (Exact `f64 -> BigInt -> f64` Round-Trip for All Large Integral `F64`). -/
theorem f64_bigint_f64_roundtrip_large_integral {neg : Bool} {sig : Nat} {unb : Int}
    (hwf : (F64.normal neg sig unb).WellFormed) (hge52 : 52 ≤ unb) :
    ∃ n, f64ToBigInt (.normal neg sig unb) = some n ∧ bigIntToF64 n = .normal neg sig unb := by
  rcases hwf with ⟨hsig_lo, hsig_hi, _, hunb_le⟩
  let k := (unb - 52).toNat; let mag := sig * 2 ^ k
  let n : Int := if neg then -(mag : Int) else (mag : Int)
  have hmag_lo : 2 ^ (52 + k) ≤ mag := by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hsig_lo
  have hmag_hi : mag < 2 ^ (52 + k + 1) := by
    rw [show 52 + k + 1 = 53 + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hsig_hi (pow2_pos _)
  have hmag_pos := Nat.lt_of_lt_of_le (pow2_pos _) hmag_lo
  have hbl := natBitLen_eq_of_bounds (by omega) hmag_lo hmag_hi
  have hnatabs : n.natAbs = mag := by cases neg <;> simp [n]
  have hneg_sign : decide (n < 0) = neg := by cases neg <;> simp [n] <;> omega
  refine ⟨n, by simp [f64ToBigInt, show ¬ (unb < 0) by omega, hge52, k, mag, n], ?_⟩
  unfold bigIntToF64 natToF64; rw [hnatabs, hneg_sign]
  simp only [beq_iff_eq, Nat.ne_of_gt hmag_pos, ↓reduceIte, show natBitLen mag - 1 = 52 + k by omega]
  by_cases hk0 : k = 0
  · simp [hk0, mag, show unb = 52 by omega]
  · have hrn : rnEvenStep mag k = sig := by
      dsimp only [rnEvenStep]; rw [Nat.mul_div_cancel _ (pow2_pos _), Nat.mul_mod_left]
      have hp := pow2_pos (k - 1)
      have hno : ¬ (0 > 2 ^ (k - 1) ∨ (0 = 2 ^ (k - 1) ∧ sig % 2 = 1)) := by omega
      simp only [hno, ↓reduceIte]
    simp [show ¬ (52 + k ≤ 52) by omega, show ¬ (52 + k > 1023) by omega,
      show 52 + k - 52 = k by omega, hrn, show ¬ (sig = 2 ^ 53) by omega,
      show ((52 + k : Nat) : Int) = unb by omega]

/-! ## 5. Executable Counterexample & Refutation Theorems (`CE1`–`CE7`) -/

/-- CE1: `2^1024` and `F64_OVERFLOW_THRESH = 2^1024 - 2^970` overflow to `+Inf` (`none`). -/
theorem ce1_unguarded_bigint_overflows_f64_to_pos_inf :
    bigIntToF64 ((2 ^ 1024 : Nat) : Int) = .inf false ∧
    bigIntToF64 (F64_OVERFLOW_THRESH : Int) = .inf false ∧
    f64ToBigInt (bigIntToF64 (F64_OVERFLOW_THRESH : Int)) = none := by
  have h1 : F64_OVERFLOW_THRESH ≤ ((2 ^ 1024 : Nat) : Int).natAbs := by
    rw [Int.natAbs_natCast]; exact Nat.le_of_lt thresh_bounds.2
  have h2 : F64_OVERFLOW_THRESH ≤ (F64_OVERFLOW_THRESH : Int).natAbs := by
    rw [Int.natAbs_natCast]; exact Nat.le_refl _
  have ha := (overflow_bigint_to_f64_inf h1).1
  rw [decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))] at ha
  have hb := (overflow_bigint_to_f64_inf h2).1
  rw [decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))] at hb
  exact ⟨ha, hb, by rw [hb]; rfl⟩

/-- CE2: `-F64_OVERFLOW_THRESH` overflows to `-Inf`, while `F64_OVERFLOW_THRESH - 1` is finite. -/
theorem ce2_tight_overflow_boundary_sign_and_finite :
    bigIntToF64 (-(F64_OVERFLOW_THRESH : Int)) = .inf true ∧
    (bigIntToF64 ((F64_OVERFLOW_THRESH - 1 : Nat) : Int)).isFinite = true := by
  have hpos := Nat.lt_trans (pow2_pos 1023) thresh_bounds.1
  constructor
  · have hge : F64_OVERFLOW_THRESH ≤ (-(F64_OVERFLOW_THRESH : Int)).natAbs := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.le_refl _
    have hlt : (-(F64_OVERFLOW_THRESH : Int)) < 0 := Int.neg_neg_of_pos (Int.natCast_pos.mpr hpos)
    have h := (overflow_bigint_to_f64_inf hge).1; rwa [decide_eq_true hlt] at h
  · rw [bigIntToF64_finite_iff, Int.natAbs_natCast]; exact Nat.sub_lt hpos (by decide)

/-- CE3: Unguarded `IR_I2F` fails on `canonRtInt (2^63)` (`.big`), while guarded succeeds. -/
theorem ce3_unguarded_fast_i2f_fails_on_bigint_repr :
    evalI2F .fastI64 (canonRtInt (2 ^ 63 : Int)) = none ∧
    evalI2F (selectI2FMode .unknown) (canonRtInt (2 ^ 63 : Int)) =
      some (.normal false (2 ^ 52) 63) := by decide

/-- CE4: `2^53 + 1` fits in `i64` but rounds to `2^53`, refuting lossless round-trip > `2^53`. -/
theorem ce4_i64_beyond_2p53_loses_roundtrip :
    inI64Range (2 ^ 53 + 1 : Int) = true ∧
    f64ToBigInt (bigIntToF64 (2 ^ 53 + 1 : Int)) = some (2 ^ 53 : Int) ∧
    f64ToBigInt (bigIntToF64 (2 ^ 53 + 1 : Int)) ≠ some (2 ^ 53 + 1 : Int) := by decide

/-- CE5: `+2^63` overflows `i64` (`f64FitsI64 = false`) while `-2^63 = I64_MIN` fits. -/
theorem ce5_f64_two_pow_63_asymmetric_i64_bound :
    f64FitsI64 (.normal false (2 ^ 52) 63) = false ∧
    f64ToI64Fast (.normal false (2 ^ 52) 63) = none ∧
    f64ToBigInt (.normal false (2 ^ 52) 63) = some (2 ^ 63 : Int) ∧
    f64FitsI64 (.normal true (2 ^ 52) 63) = true ∧
    f64ToI64Fast (.normal true (2 ^ 52) 63) = some I64_MIN := by decide

/-- CE6: Large finite `2^70` fails fast `IR_F2I` but round-trips bit-exactly via `BigInt`. -/
theorem ce6_large_finite_f64_requires_bigint_path :
    f64ToI64Fast (.normal false (2 ^ 52) 70) = none ∧
    f64ToBigInt (.normal false (2 ^ 52) 70) = some (2 ^ 70 : Int) ∧
    bigIntToF64 (2 ^ 70 : Int) = .normal false (2 ^ 52) 70 := by decide

/-- CE7: Eliding `#notFinite` checks after `int -> f64` is unsound for `.unknown` range. -/
theorem ce7_eliding_notfinite_check_unsound_for_unknown_int :
    ∃ r : RtInt, RangeFact.Sound .unknown r.toInt ∧
      evalI2F (selectI2FMode .unknown) r = some (.inf false) ∧
      (F64.inf false).isFinite = false := by
  refine ⟨.big ((2 ^ 1024 : Nat) : Int), trivial, ?_, rfl⟩
  change some (bigIntToF64 ((2 ^ 1024 : Nat) : Int)) = some (.inf false)
  rw [ce1_unguarded_bigint_overflows_f64_to_pos_inf.1]

end ZedVerify.Stage1C55BigIntFloatRoundTripSound
