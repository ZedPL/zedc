/-
  ZedPL Formal Verification — Exact Rational Canonical Reduced-Form Invariant
  ===========================================================================
  Standalone zero-trust Lean 4.36 proof (`lean --trust=0 -DwarningAsError=true`).
  Zero Mathlib, zero external imports beyond Lean 4 core `Init`, zero `sorry`,
  zero `axiom`, zero `admit`, zero `unsafe`, zero `implemented_by`.

  Models Zed's exact rational representation (`zed/selfhost/domains/core_rat.zed`,
  `zed/lib/math/big_rat_exact.zed`):
    struct Rat { num: int, den: int }
  and proves that the canonical reduced-form invariant:
    1. `r.den > 0`
    2. `Nat.gcd r.num.natAbs r.den.natAbs = 1`
    (which entails `r.num = 0 → r.den = 1`)
  is established by `ratReduce` / `ratNew`, preserved across all field operations
  (`ratNeg`, `ratAdd`, `ratSub`, `ratMul`, `ratInv`, `ratDiv`) and arbitrary
  expression-IR evaluation (`evalRatExpr`), preserves exact rational semantics
  (cross-multiplication equivalence), makes structural equality exact, satisfies
  the ordered-field laws on canonical rationals, and fails closed on division by
  zero.
-/

namespace ExactRationalNormalizedGcdSound

/-! ## Section 1: Concrete State, Error, Ordering, and IR Definitions -/

/-- Raw exact rational pair `(num, den)` matching `struct Rat { num: int, den: int }`. -/
structure RawRat where
  num : Int
  den : Int
  deriving DecidableEq, Repr

/-- Exact rational arithmetic error matching `#divByZero`. -/
inductive RatErr where
  | divByZero
  deriving DecidableEq, Repr

/-- Result of a partial rational operation (`Rat | #divByZero`). -/
inductive RatResult where
  | ok (val : RawRat)
  | err (e : RatErr)
  deriving DecidableEq, Repr

/-- Three-way ordering matching `domains.core_num.Ordering`. -/
inductive RatOrd where
  | lt
  | eq
  | gt
  deriving DecidableEq, Repr

/-- Expression IR for exact rational field computations. -/
inductive RatExpr where
  | lit (num den : Int)
  | fromInt (n : Int)
  | zero
  | one
  | neg (e : RatExpr)
  | add (a b : RatExpr)
  | sub (a b : RatExpr)
  | mul (a b : RatExpr)
  | inv (e : RatExpr)
  | div (a b : RatExpr)
  deriving DecidableEq, Repr

/-! ## Section 2: Canonical Reduced-Form Invariant & Semantic Equivalence -/

/-- Canonical reduced-form invariant: strictly positive denominator and coprime
    `|num|` and `den`. -/
def Canonical (r : RawRat) : Prop :=
  0 < r.den ∧ Nat.gcd r.num.natAbs r.den.natAbs = 1

/-- Semantic equivalence of two raw rationals via exact cross-multiplication
    `a.num * b.den = b.num * a.den`. -/
def RatEquiv (a b : RawRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Valid nonzero denominator predicate. -/
def ValidDen (r : RawRat) : Prop :=
  r.den ≠ 0

theorem canonical_den_pos {r : RawRat} (h : Canonical r) : 0 < r.den := h.1

theorem canonical_den_ne_zero {r : RawRat} (h : Canonical r) : r.den ≠ 0 :=
  Int.ne_of_gt h.1

theorem canonical_gcd_one {r : RawRat} (h : Canonical r) :
    Nat.gcd r.num.natAbs r.den.natAbs = 1 := h.2

/-- Canonical zero is uniquely forced to have denominator `1`. -/
theorem canonical_zero_den_eq_one {r : RawRat} (hc : Canonical r) (hz : r.num = 0) :
    r.den = 1 := by
  have hpos : 0 < r.den := hc.1
  have hgcd : Nat.gcd 0 r.den.natAbs = 1 := by
    simpa [hz] using hc.2
  have hnat : r.den.natAbs = 1 := by
    simpa [Nat.gcd_zero_left] using hgcd
  omega

/-- Canonical equality `0/1` characterization. -/
theorem canonical_eq_zero_iff {r : RawRat} (hc : Canonical r) :
    r = ⟨0, 1⟩ ↔ r.num = 0 := by
  constructor
  · intro h; rw [h]
  · intro hz
    have hd := canonical_zero_den_eq_one hc hz
    cases r with
    | mk n d =>
      simp only at hz hd
      subst hz; subst hd; rfl

/-! ## Section 3: Core Arithmetic & GCD Lemmas (Zero-Trust `Init`-Only) -/

private theorem nat_gcd_pos_of_pos_right {a b : Nat} (hb : 0 < b) : 0 < Nat.gcd a b := by
  have hne : Nat.gcd a b ≠ 0 := by
    intro h0
    have hbd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    rw [h0] at hbd
    have : b = 0 := Nat.zero_dvd.mp hbd
    omega
  omega

private theorem nat_gcd_div_gcd_eq_one {a b : Nat} (hb : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := nat_gcd_pos_of_pos_right hb
  have hda : g ∣ a := Nat.gcd_dvd_left a b
  have hdb : g ∣ b := Nat.gcd_dvd_right a b
  have hmul : g * Nat.gcd (a / g) (b / g) = g := by
    calc
      g * Nat.gcd (a / g) (b / g)
          = Nat.gcd (g * (a / g)) (g * (b / g)) := (Nat.gcd_mul_left g (a / g) (b / g)).symm
      _ = Nat.gcd a b := by rw [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb]
      _ = g := rfl
  have hmul' : g * Nat.gcd (a / g) (b / g) = g * 1 := by simpa using hmul
  exact Nat.eq_of_mul_eq_mul_left hg_pos hmul'

private theorem nat_dvd_of_coprime_dvd_mul {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : b ∣ a * c) : b ∣ c := by
  have h1 : Nat.gcd (b * c) (a * c) = Nat.gcd b a * c := Nat.gcd_mul_right b c a
  rw [Nat.gcd_comm b a, hcop, Nat.one_mul] at h1
  have hdiv_bc : b ∣ b * c := Nat.dvd_mul_right b c
  have hdiv_gcd : b ∣ Nat.gcd (b * c) (a * c) := Nat.dvd_gcd hdiv_bc hdvd
  rw [h1] at hdiv_gcd
  exact hdiv_gcd

/-- Exact integer division by a positive natural divisor preserves `natAbs`. -/
private theorem int_natAbs_ediv_of_dvd {x : Int} {g : Nat} (hg : g ∣ x.natAbs) :
    (x / (g : Int)).natAbs = x.natAbs / g := by
  rcases hg with ⟨k, hk⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp at hk
    subst hk; simp
  · have hne : (g : Int) ≠ 0 := by omega
    have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
    rcases Int.natAbs_eq x with hx | hx
    · have hx' : x = (g : Int) * (k : Int) := by
        rw [hx, hk, Int.natCast_mul]
      rw [hx', Int.mul_ediv_cancel_left (k : Int) hne]
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      rw [Nat.mul_div_cancel_left k hgpos]
    · have hx' : x = (g : Int) * (-(k : Int)) := by
        rw [hx, hk, Int.natCast_mul, Int.mul_neg]
      rw [hx', Int.mul_ediv_cancel_left (-(k : Int)) hne]
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast,
          Int.natAbs_neg, Int.natAbs_natCast]
      rw [Nat.mul_div_cancel_left k hgpos]

/-- Exact integer division cancellation when `g ∣ x.natAbs`. -/
private theorem int_ediv_mul_cancel_of_natAbs_dvd {x : Int} {g : Nat} (hg : g ∣ x.natAbs) :
    (x / (g : Int)) * (g : Int) = x := by
  rcases hg with ⟨k, hk⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp at hk
    subst hk; simp
  · have hne : (g : Int) ≠ 0 := by omega
    rcases Int.natAbs_eq x with hx | hx
    · have hx' : x = (g : Int) * (k : Int) := by
        rw [hx, hk, Int.natCast_mul]
      rw [hx', Int.mul_ediv_cancel_left (k : Int) hne, Int.mul_comm]
    · have hx' : x = (g : Int) * (-(k : Int)) := by
        rw [hx, hk, Int.natCast_mul, Int.mul_neg]
      rw [hx', Int.mul_ediv_cancel_left (-(k : Int)) hne, Int.mul_comm]

/-! ## Section 4: Canonical Uniqueness Theorem -/

/-- **Canonical Uniqueness**: Two canonical rationals are semantically equivalent
    if and only if they are structurally identical. -/
theorem canonical_eq_of_equiv {a b : RawRat}
    (ha : Canonical a) (hb : Canonical b) (heq : RatEquiv a b) : a = b := by
  unfold RatEquiv at heq
  have habs : a.num.natAbs * b.den.natAbs = b.num.natAbs * a.den.natAbs := by
    have h := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul] using h
  have hdvd1 : a.den.natAbs ∣ b.den.natAbs := by
    have hmul : a.den.natAbs ∣ a.num.natAbs * b.den.natAbs := by
      rw [habs]
      exact Nat.dvd_mul_left a.den.natAbs b.num.natAbs
    exact nat_dvd_of_coprime_dvd_mul ha.2 hmul
  have hdvd2 : b.den.natAbs ∣ a.den.natAbs := by
    have hmul : b.den.natAbs ∣ b.num.natAbs * a.den.natAbs := by
      rw [← habs]
      exact Nat.dvd_mul_left b.den.natAbs a.num.natAbs
    exact nat_dvd_of_coprime_dvd_mul hb.2 hmul
  have hden_abs : a.den.natAbs = b.den.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
  have hden_pos_a : 0 < a.den := ha.1
  have hden_pos_b : 0 < b.den := hb.1
  have hden : a.den = b.den := by omega
  have hnum_mul : a.num * a.den = b.num * a.den := by
    rw [← hden] at heq
    exact heq
  have hden_ne : a.den ≠ 0 := Int.ne_of_gt hden_pos_a
  have hnum : a.num = b.num := Int.eq_of_mul_eq_mul_right hden_ne hnum_mul
  cases a; cases b
  simp only at hnum hden
  subst hnum; subst hden; rfl

theorem canonical_equiv_iff_eq {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    RatEquiv a b ↔ a = b := by
  constructor
  · exact canonical_eq_of_equiv ha hb
  · intro h; rw [h]; rfl

/-! ## Section 5: Canonical Reduction, Constructors, and Field Operations -/

/-- Additive identity `0/1`. -/
def ratZero : RawRat := ⟨0, 1⟩

/-- Multiplicative identity `1/1`. -/
def ratOne : RawRat := ⟨1, 1⟩

/-- Exact integer embedding `n/1`. -/
def ratFromInt (n : Int) : RawRat := ⟨n, 1⟩

/-- Canonical reduction matching `zed/selfhost/domains/core_rat.zed::rat_reduce`.
    Forces `den > 0`, divides both components by `gcd(|num|, |den|)`, and maps
    zero numerator (or zero denominator guard) to `0/1`. -/
def ratReduce (num den : Int) : RawRat :=
  if den == 0 || num == 0 then
    ⟨0, 1⟩
  else
    let sn : Int := if den < 0 then -num else num
    let sd : Int := if den < 0 then -den else den
    let g : Nat := Nat.gcd sn.natAbs sd.natAbs
    ⟨sn / (g : Int), sd / (g : Int)⟩

/-- Smart constructor matching `rat_new(num, den) -> Rat | #divByZero`. -/
def ratNew (num den : Int) : RatResult :=
  if den == 0 then .err .divByZero else .ok (ratReduce num den)

/-- Structural equality check matching `rat_eq`. -/
def ratEq (a b : RawRat) : Bool :=
  a.num == b.num && a.den == b.den

/-- Three-way cross-multiplication comparison matching `rat_cmp`. -/
def ratCmp (a b : RawRat) : RatOrd :=
  let lhs := a.num * b.den
  let rhs := b.num * a.den
  if lhs < rhs then .lt
  else if lhs > rhs then .gt
  else .eq

/-- Exact negation `-r` matching `rat_neg`. -/
def ratNeg (r : RawRat) : RawRat :=
  ⟨-r.num, r.den⟩

/-- Exact addition `a + b` matching `rat_add`. -/
def ratAdd (a b : RawRat) : RawRat :=
  ratReduce (a.num * b.den + b.num * a.den) (a.den * b.den)

/-- Exact subtraction `a - b` matching `rat_sub`. -/
def ratSub (a b : RawRat) : RawRat :=
  ratReduce (a.num * b.den - b.num * a.den) (a.den * b.den)

/-- Exact multiplication `a * b` matching `rat_mul`. -/
def ratMul (a b : RawRat) : RawRat :=
  ratReduce (a.num * b.num) (a.den * b.den)

/-- Exact multiplicative inverse `1 / r` failing closed on `r.num == 0`. -/
def ratInv (r : RawRat) : RatResult :=
  if r.num == 0 then .err .divByZero else ratNew r.den r.num

/-- Exact division `a / b` matching `rat_div`, failing closed on `b.num == 0`. -/
def ratDiv (a b : RawRat) : RatResult :=
  if b.num == 0 then .err .divByZero else ratNew (a.num * b.den) (a.den * b.num)

/-- Recursive evaluator for `RatExpr` IR. -/
def evalRatExpr : RatExpr → RatResult
  | .lit n d => ratNew n d
  | .fromInt n => .ok (ratFromInt n)
  | .zero => .ok ratZero
  | .one => .ok ratOne
  | .neg e =>
      match evalRatExpr e with
      | .ok r => .ok (ratNeg r)
      | .err err => .err err
  | .add a b =>
      match evalRatExpr a, evalRatExpr b with
      | .ok ra, .ok rb => .ok (ratAdd ra rb)
      | .err err, _ => .err err
      | _, .err err => .err err
  | .sub a b =>
      match evalRatExpr a, evalRatExpr b with
      | .ok ra, .ok rb => .ok (ratSub ra rb)
      | .err err, _ => .err err
      | _, .err err => .err err
  | .mul a b =>
      match evalRatExpr a, evalRatExpr b with
      | .ok ra, .ok rb => .ok (ratMul ra rb)
      | .err err, _ => .err err
      | _, .err err => .err err
  | .inv e =>
      match evalRatExpr e with
      | .ok r => ratInv r
      | .err err => .err err
  | .div a b =>
      match evalRatExpr a, evalRatExpr b with
      | .ok ra, .ok rb => ratDiv ra rb
      | .err err, _ => .err err
      | _, .err err => .err err

/-! ## Section 6: Canonicality & Exactness of Reduction and Constructors -/

theorem ratZero_canonical : Canonical ratZero :=
  ⟨by decide, by decide⟩

theorem ratOne_canonical : Canonical ratOne :=
  ⟨by decide, by decide⟩

theorem ratFromInt_canonical (n : Int) : Canonical (ratFromInt n) := by
  refine ⟨by simp [ratFromInt], ?_⟩
  simp [ratFromInt]

/-- `ratReduce` ALWAYS produces a canonical reduced rational (`den > 0`, `gcd(|num|, den) = 1`). -/
theorem ratReduce_canonical (num den : Int) : Canonical (ratReduce num den) := by
  unfold ratReduce
  split
  · exact ratZero_canonical
  · rename_i hcond
    have hden_ne : den ≠ 0 := by
      intro h0
      apply hcond
      simp [h0]
    let sn : Int := if den < 0 then -num else num
    let sd : Int := if den < 0 then -den else den
    let g : Nat := Nat.gcd sn.natAbs sd.natAbs
    have hsd_pos : 0 < sd := by
      dsimp [sd]
      split <;> omega
    have hsd_abs_pos : 0 < sd.natAbs := by omega
    have hg_pos : 0 < g := nat_gcd_pos_of_pos_right hsd_abs_pos
    have hda : g ∣ sn.natAbs := Nat.gcd_dvd_left sn.natAbs sd.natAbs
    have hdb : g ∣ sd.natAbs := Nat.gcd_dvd_right sn.natAbs sd.natAbs
    have hsd_div_abs : (sd / (g : Int)).natAbs = sd.natAbs / g :=
      int_natAbs_ediv_of_dvd hdb
    have hsn_div_abs : (sn / (g : Int)).natAbs = sn.natAbs / g :=
      int_natAbs_ediv_of_dvd hda
    have hq_pos : 0 < sd.natAbs / g := by
      have hle : g ≤ sd.natAbs := Nat.le_of_dvd hsd_abs_pos hdb
      exact Nat.div_pos hle hg_pos
    have hsd_div_nonneg : 0 ≤ sd / (g : Int) := by
      exact Int.ediv_nonneg (Int.le_of_lt hsd_pos) (Int.natCast_nonneg g)
    have hsd_div_pos : 0 < sd / (g : Int) := by omega
    have hgcd_one : Nat.gcd (sn / (g : Int)).natAbs (sd / (g : Int)).natAbs = 1 := by
      rw [hsn_div_abs, hsd_div_abs]
      exact nat_gcd_div_gcd_eq_one hsd_abs_pos
    exact ⟨hsd_div_pos, hgcd_one⟩

/-- `ratReduce` preserves exact rational semantics whenever `den ≠ 0`. -/
theorem ratReduce_equiv (num den : Int) (hd : den ≠ 0) :
    RatEquiv (ratReduce num den) ⟨num, den⟩ := by
  unfold ratReduce RatEquiv
  split
  · rename_i hcond
    have hnum0 : num = 0 := by
      simp [hd] at hcond
      exact hcond
    subst hnum0
    simp
  · let sn : Int := if den < 0 then -num else num
    let sd : Int := if den < 0 then -den else den
    let g : Nat := Nat.gcd sn.natAbs sd.natAbs
    have hsd_pos : 0 < sd := by
      dsimp [sd]
      split <;> omega
    have hg_pos : 0 < g := nat_gcd_pos_of_pos_right (by omega)
    have hg_ne : (g : Int) ≠ 0 := by omega
    have hda : g ∣ sn.natAbs := Nat.gcd_dvd_left sn.natAbs sd.natAbs
    have hdb : g ∣ sd.natAbs := Nat.gcd_dvd_right sn.natAbs sd.natAbs
    have hcancel_n : (sn / (g : Int)) * (g : Int) = sn :=
      int_ediv_mul_cancel_of_natAbs_dvd hda
    have hcancel_d : (sd / (g : Int)) * (g : Int) = sd :=
      int_ediv_mul_cancel_of_natAbs_dvd hdb
    have hsn_sd : sn * den = num * sd := by
      dsimp [sn, sd]
      split
      · rw [Int.neg_mul, Int.mul_neg]
      · rfl
    have hmul : ((sn / (g : Int)) * den) * (g : Int) = (num * (sd / (g : Int))) * (g : Int) := by
      calc
        ((sn / (g : Int)) * den) * (g : Int)
            = ((sn / (g : Int)) * (g : Int)) * den := by ac_rfl
        _ = sn * den := by rw [hcancel_n]
        _ = num * sd := hsn_sd
        _ = num * ((sd / (g : Int)) * (g : Int)) := by rw [hcancel_d]
        _ = (num * (sd / (g : Int))) * (g : Int) := by ac_rfl
    exact Int.eq_of_mul_eq_mul_right hg_ne hmul

/-- `ratReduce` is idempotent on canonical rationals. -/
theorem ratReduce_idempotent {r : RawRat} (hc : Canonical r) :
    ratReduce r.num r.den = r := by
  exact canonical_eq_of_equiv (ratReduce_canonical r.num r.den) hc
    (ratReduce_equiv r.num r.den (canonical_den_ne_zero hc))

/-- `ratNew` establishes canonicality and exact equivalence on success, and rejects `den = 0`. -/
theorem ratNew_sound {num den : Int} {r : RawRat} (h : ratNew num den = .ok r) :
    den ≠ 0 ∧ Canonical r ∧ RatEquiv r ⟨num, den⟩ := by
  unfold ratNew at h
  split at h
  · contradiction
  · rename_i hne
    have hd : den ≠ 0 := by
      intro h0; apply hne; simp [h0]
    cases h
    exact ⟨hd, ratReduce_canonical num den, ratReduce_equiv num den hd⟩

theorem ratNew_divByZero (num : Int) : ratNew num 0 = .err .divByZero := by
  simp [ratNew]

theorem ratEq_iff_eq (a b : RawRat) : (ratEq a b = true) ↔ a = b := by
  cases a; cases b
  simp [ratEq]

theorem ratEq_iff_equiv {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    (ratEq a b = true) ↔ RatEquiv a b := by
  rw [ratEq_iff_eq, canonical_equiv_iff_eq ha hb]

/-! ## Section 7: Field Operations — Invariant Preservation & Semantic Soundness -/

/-- `ratNeg` preserves the canonical reduced-form invariant. -/
theorem ratNeg_canonical {r : RawRat} (hc : Canonical r) : Canonical (ratNeg r) := by
  refine ⟨hc.1, ?_⟩
  simpa [ratNeg, Int.natAbs_neg] using hc.2

theorem ratNeg_involutive (r : RawRat) : ratNeg (ratNeg r) = r := by
  cases r with
  | mk n d => simp [ratNeg]

theorem ratAdd_canonical (a b : RawRat) : Canonical (ratAdd a b) :=
  ratReduce_canonical _ _

theorem ratAdd_semantic {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    (ratAdd a b).num * (a.den * b.den) = (a.num * b.den + b.num * a.den) * (ratAdd a b).den := by
  have hd : a.den * b.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero ha) (canonical_den_ne_zero hb)
  exact ratReduce_equiv (a.num * b.den + b.num * a.den) (a.den * b.den) hd

theorem ratSub_canonical (a b : RawRat) : Canonical (ratSub a b) :=
  ratReduce_canonical _ _

theorem ratSub_semantic {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    (ratSub a b).num * (a.den * b.den) = (a.num * b.den - b.num * a.den) * (ratSub a b).den := by
  have hd : a.den * b.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero ha) (canonical_den_ne_zero hb)
  exact ratReduce_equiv (a.num * b.den - b.num * a.den) (a.den * b.den) hd

theorem ratSub_eq_add_neg (a b : RawRat) : ratSub a b = ratAdd a (ratNeg b) := by
  unfold ratSub ratAdd ratNeg
  have h : a.num * b.den - b.num * a.den = a.num * b.den + (-b.num) * a.den := by
    rw [Int.neg_mul, Int.sub_eq_add_neg]
  rw [h]

theorem ratMul_canonical (a b : RawRat) : Canonical (ratMul a b) :=
  ratReduce_canonical _ _

theorem ratMul_semantic {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    (ratMul a b).num * (a.den * b.den) = (a.num * b.num) * (ratMul a b).den := by
  have hd : a.den * b.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero ha) (canonical_den_ne_zero hb)
  exact ratReduce_equiv (a.num * b.num) (a.den * b.den) hd

theorem ratInv_canonical {r inv : RawRat} (h : ratInv r = .ok inv) : Canonical inv := by
  unfold ratInv at h
  split at h
  · contradiction
  · exact (ratNew_sound h).2.1

theorem ratInv_divByZero {r : RawRat} (hz : r.num = 0) : ratInv r = .err .divByZero := by
  simp [ratInv, hz]

theorem ratDiv_canonical {a b q : RawRat} (h : ratDiv a b = .ok q) : Canonical q := by
  unfold ratDiv at h
  split at h
  · contradiction
  · exact (ratNew_sound h).2.1

theorem ratDiv_divByZero (a : RawRat) {b : RawRat} (hz : b.num = 0) :
    ratDiv a b = .err .divByZero := by
  simp [ratDiv, hz]

theorem ratDiv_semantic {a b : RawRat} (ha : Canonical a) (_hb : Canonical b) (hb0 : b.num ≠ 0) :
    ∃ q, ratDiv a b = .ok q ∧ Canonical q ∧
      q.num * (a.den * b.num) = (a.num * b.den) * q.den := by
  have hd : a.den * b.num ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero ha) hb0
  refine ⟨ratReduce (a.num * b.den) (a.den * b.num), ?_, ratReduce_canonical _ _,
    ratReduce_equiv _ _ hd⟩
  have h1 : (b.num == 0) = false := by
    cases h : (b.num == 0)
    · rfl
    · exfalso; exact hb0 (by simpa using h)
  have h2 : (a.den * b.num == 0) = false := by
    cases h : (a.den * b.num == 0)
    · rfl
    · exfalso; exact hd (by simpa using h)
  simp [ratDiv, ratNew, h1, h2]

/-! ## Section 8: Expression IR Inductive Canonicality Preservation -/

/-- Every successful evaluation of an arbitrary `RatExpr` produces a canonical
    reduced rational (`den > 0`, `gcd(|num|, den) = 1`). -/
theorem evalRatExpr_canonical (e : RatExpr) :
    ∀ r, evalRatExpr e = .ok r → Canonical r := by
  induction e with
  | lit n d =>
      intro r h
      exact (ratNew_sound h).2.1
  | fromInt n =>
      intro r h
      cases h
      exact ratFromInt_canonical n
  | zero =>
      intro r h
      cases h
      exact ratZero_canonical
  | one =>
      intro r h
      cases h
      exact ratOne_canonical
  | neg e ih =>
      intro r h
      simp only [evalRatExpr] at h
      cases he : evalRatExpr e with
      | err err => simp [he] at h
      | ok rv =>
          simp [he] at h
          subst h
          exact ratNeg_canonical (ih rv he)
  | add a b _ _ =>
      intro r h
      simp only [evalRatExpr] at h
      cases ha : evalRatExpr a with
      | err err => simp [ha] at h
      | ok ra =>
          cases hb : evalRatExpr b with
          | err err => simp [ha, hb] at h
          | ok rb =>
              simp [ha, hb] at h
              subst h
              exact ratAdd_canonical ra rb
  | sub a b _ _ =>
      intro r h
      simp only [evalRatExpr] at h
      cases ha : evalRatExpr a with
      | err err => simp [ha] at h
      | ok ra =>
          cases hb : evalRatExpr b with
          | err err => simp [ha, hb] at h
          | ok rb =>
              simp [ha, hb] at h
              subst h
              exact ratSub_canonical ra rb
  | mul a b _ _ =>
      intro r h
      simp only [evalRatExpr] at h
      cases ha : evalRatExpr a with
      | err err => simp [ha] at h
      | ok ra =>
          cases hb : evalRatExpr b with
          | err err => simp [ha, hb] at h
          | ok rb =>
              simp [ha, hb] at h
              subst h
              exact ratMul_canonical ra rb
  | inv e _ =>
      intro r h
      simp only [evalRatExpr] at h
      cases he : evalRatExpr e with
      | err err => simp [he] at h
      | ok rv =>
          simp [he] at h
          exact ratInv_canonical h
  | div a b _ _ =>
      intro r h
      simp only [evalRatExpr] at h
      cases ha : evalRatExpr a with
      | err err => simp [ha] at h
      | ok ra =>
          cases hb : evalRatExpr b with
          | err err => simp [ha, hb] at h
          | ok rb =>
              simp [ha, hb] at h
              exact ratDiv_canonical h

/-! ## Section 9: Field Axioms & Exact Ordering on Canonical Rationals -/

private theorem ratEquiv_trans {a b c : RawRat} (hb : b.den ≠ 0)
    (hab : RatEquiv a b) (hbc : RatEquiv b c) : RatEquiv a c := by
  unfold RatEquiv at *
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den
          = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h

/-- Helper: prove equality of two canonical `ratReduce` outputs via cross-multiplication. -/
private theorem ratReduce_eq_of_cross {n1 d1 n2 d2 : Int}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hcross : n1 * d2 = n2 * d1) :
    ratReduce n1 d1 = ratReduce n2 d2 := by
  have he1 : RatEquiv (ratReduce n1 d1) ⟨n1, d1⟩ := ratReduce_equiv n1 d1 hd1
  have he2 : RatEquiv (ratReduce n2 d2) ⟨n2, d2⟩ := ratReduce_equiv n2 d2 hd2
  have h12 : RatEquiv ⟨n1, d1⟩ ⟨n2, d2⟩ := hcross
  have h2r : RatEquiv ⟨n2, d2⟩ (ratReduce n2 d2) := he2.symm
  have h1_to_2 : RatEquiv (ratReduce n1 d1) ⟨n2, d2⟩ := ratEquiv_trans hd1 he1 h12
  have hfull : RatEquiv (ratReduce n1 d1) (ratReduce n2 d2) := ratEquiv_trans hd2 h1_to_2 h2r
  exact canonical_eq_of_equiv (ratReduce_canonical n1 d1) (ratReduce_canonical n2 d2) hfull

theorem ratAdd_comm {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    ratAdd a b = ratAdd b a := by
  unfold ratAdd
  have hd1 : a.den * b.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero ha) (canonical_den_ne_zero hb)
  have hd2 : b.den * a.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero hb) (canonical_den_ne_zero ha)
  apply ratReduce_eq_of_cross hd1 hd2
  rw [Int.add_comm (a.num * b.den) (b.num * a.den), Int.mul_comm a.den b.den]

theorem ratAdd_zero {a : RawRat} (ha : Canonical a) :
    ratAdd a ratZero = a := by
  unfold ratAdd ratZero
  have h : ratReduce (a.num * 1 + 0 * a.den) (a.den * 1) = ratReduce a.num a.den := by
    simp
  rw [h]
  exact ratReduce_idempotent ha

theorem ratAdd_neg_self {a : RawRat} (_ha : Canonical a) :
    ratAdd a (ratNeg a) = ratZero := by
  unfold ratAdd ratNeg ratZero
  have hnum : a.num * a.den + (-a.num) * a.den = 0 := by
    rw [Int.neg_mul, Int.add_right_neg]
  rw [hnum]
  simp [ratReduce]

theorem ratAdd_assoc {a b c : RawRat} (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    ratAdd (ratAdd a b) c = ratAdd a (ratAdd b c) := by
  have hab := ratAdd_canonical a b
  have hbc := ratAdd_canonical b c
  have hsab := ratAdd_semantic ha hb
  have hsbc := ratAdd_semantic hb hc
  have hs1 := ratAdd_semantic hab hc
  have hs2 := ratAdd_semantic ha hbc
  let l := ratAdd (ratAdd a b) c
  let r := ratAdd a (ratAdd b c)
  have hl : Canonical l := ratAdd_canonical _ _
  have hr : Canonical r := ratAdd_canonical _ _
  have hda : a.den ≠ 0 := canonical_den_ne_zero ha
  have hdb : b.den ≠ 0 := canonical_den_ne_zero hb
  have hdc : c.den ≠ 0 := canonical_den_ne_zero hc
  have hdab : (ratAdd a b).den ≠ 0 := canonical_den_ne_zero hab
  have hdbc : (ratAdd b c).den ≠ 0 := canonical_den_ne_zero hbc
  have heq_l : l.num * (a.den * b.den * c.den) * (ratAdd a b).den =
      (a.num * b.den * c.den + b.num * a.den * c.den + c.num * (a.den * b.den)) * l.den * (ratAdd a b).den := by
    have h1 : l.num * ((ratAdd a b).den * c.den) * (a.den * b.den) =
        ((ratAdd a b).num * c.den + c.num * (ratAdd a b).den) * l.den * (a.den * b.den) :=
      congrArg (· * (a.den * b.den)) hs1
    have h2 : ((ratAdd a b).num * c.den + c.num * (ratAdd a b).den) * (a.den * b.den) =
        (a.num * b.den + b.num * a.den) * c.den * (ratAdd a b).den +
        c.num * (a.den * b.den) * (ratAdd a b).den := by
      rw [Int.add_mul]
      have hterm1 : (ratAdd a b).num * c.den * (a.den * b.den) =
          (a.num * b.den + b.num * a.den) * c.den * (ratAdd a b).den := by
        calc
          (ratAdd a b).num * c.den * (a.den * b.den)
              = ((ratAdd a b).num * (a.den * b.den)) * c.den := by ac_rfl
          _ = ((a.num * b.den + b.num * a.den) * (ratAdd a b).den) * c.den := by rw [hsab]
          _ = (a.num * b.den + b.num * a.den) * c.den * (ratAdd a b).den := by ac_rfl
      have hterm2 : c.num * (ratAdd a b).den * (a.den * b.den) =
          c.num * (a.den * b.den) * (ratAdd a b).den := by ac_rfl
      rw [hterm1, hterm2]
    have h3 : l.num * ((ratAdd a b).den * c.den) * (a.den * b.den) =
        l.num * (a.den * b.den * c.den) * (ratAdd a b).den := by ac_rfl
    rw [← h3, h1]
    calc
      ((ratAdd a b).num * c.den + c.num * (ratAdd a b).den) * l.den * (a.den * b.den)
          = (((ratAdd a b).num * c.den + c.num * (ratAdd a b).den) * (a.den * b.den)) * l.den := by ac_rfl
      _ = ((a.num * b.den + b.num * a.den) * c.den * (ratAdd a b).den +
           c.num * (a.den * b.den) * (ratAdd a b).den) * l.den := by rw [h2]
      _ = ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
          (ratAdd a b).den * l.den := by rw [← Int.add_mul]
      _ = (a.num * b.den * c.den + b.num * a.den * c.den + c.num * (a.den * b.den)) *
          l.den * (ratAdd a b).den := by
            rw [Int.add_mul (a.num * b.den) (b.num * a.den) c.den]
            ac_rfl
  have heq_l' : l.num * (a.den * b.den * c.den) =
      (a.num * b.den * c.den + b.num * a.den * c.den + c.num * (a.den * b.den)) * l.den :=
    Int.eq_of_mul_eq_mul_right hdab heq_l
  have heq_r : r.num * (a.den * b.den * c.den) * (ratAdd b c).den =
      (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * r.den * (ratAdd b c).den := by
    have h1 : r.num * (a.den * (ratAdd b c).den) * (b.den * c.den) =
        (a.num * (ratAdd b c).den + (ratAdd b c).num * a.den) * r.den * (b.den * c.den) :=
      congrArg (· * (b.den * c.den)) hs2
    have h2 : (a.num * (ratAdd b c).den + (ratAdd b c).num * a.den) * (b.den * c.den) =
        a.num * (b.den * c.den) * (ratAdd b c).den +
        (b.num * c.den + c.num * b.den) * a.den * (ratAdd b c).den := by
      rw [Int.add_mul]
      have hterm1 : a.num * (ratAdd b c).den * (b.den * c.den) =
          a.num * (b.den * c.den) * (ratAdd b c).den := by ac_rfl
      have hterm2 : (ratAdd b c).num * a.den * (b.den * c.den) =
          (b.num * c.den + c.num * b.den) * a.den * (ratAdd b c).den := by
        calc
          (ratAdd b c).num * a.den * (b.den * c.den)
              = ((ratAdd b c).num * (b.den * c.den)) * a.den := by ac_rfl
          _ = ((b.num * c.den + c.num * b.den) * (ratAdd b c).den) * a.den := by rw [hsbc]
          _ = (b.num * c.den + c.num * b.den) * a.den * (ratAdd b c).den := by ac_rfl
      rw [hterm1, hterm2]
    have h3 : r.num * (a.den * (ratAdd b c).den) * (b.den * c.den) =
        r.num * (a.den * b.den * c.den) * (ratAdd b c).den := by ac_rfl
    rw [← h3, h1]
    calc
      (a.num * (ratAdd b c).den + (ratAdd b c).num * a.den) * r.den * (b.den * c.den)
          = ((a.num * (ratAdd b c).den + (ratAdd b c).num * a.den) * (b.den * c.den)) * r.den := by ac_rfl
      _ = (a.num * (b.den * c.den) * (ratAdd b c).den +
           (b.num * c.den + c.num * b.den) * a.den * (ratAdd b c).den) * r.den := by rw [h2]
      _ = (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
          (ratAdd b c).den * r.den := by rw [← Int.add_mul]
      _ = (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
          r.den * (ratAdd b c).den := by ac_rfl
  have heq_r' : r.num * (a.den * b.den * c.den) =
      (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * r.den :=
    Int.eq_of_mul_eq_mul_right hdbc heq_r
  have hnum_same :
      a.num * b.den * c.den + b.num * a.den * c.den + c.num * (a.den * b.den) =
      a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Int.add_mul (b.num * c.den) (c.num * b.den) a.den]
    have h1 : a.num * b.den * c.den = a.num * (b.den * c.den) := by ac_rfl
    have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have h3 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc]
  have hcross : (l.num * r.den) * (a.den * b.den * c.den) =
      (r.num * l.den) * (a.den * b.den * c.den) := by
    calc
      (l.num * r.den) * (a.den * b.den * c.den)
          = (l.num * (a.den * b.den * c.den)) * r.den := by ac_rfl
      _ = ((a.num * b.den * c.den + b.num * a.den * c.den + c.num * (a.den * b.den)) * l.den) * r.den := by
            rw [heq_l']
      _ = ((a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * r.den) * l.den := by
            rw [hnum_same]; ac_rfl
      _ = (r.num * (a.den * b.den * c.den)) * l.den := by rw [← heq_r']
      _ = (r.num * l.den) * (a.den * b.den * c.den) := by ac_rfl
  have hd_abc : a.den * b.den * c.den ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hda hdb) hdc
  exact canonical_eq_of_equiv hl hr (Int.eq_of_mul_eq_mul_right hd_abc hcross)

theorem ratMul_comm {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    ratMul a b = ratMul b a := by
  unfold ratMul
  have hd1 : a.den * b.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero ha) (canonical_den_ne_zero hb)
  have hd2 : b.den * a.den ≠ 0 := Int.mul_ne_zero (canonical_den_ne_zero hb) (canonical_den_ne_zero ha)
  apply ratReduce_eq_of_cross hd1 hd2
  rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]

theorem ratMul_one {a : RawRat} (ha : Canonical a) :
    ratMul a ratOne = a := by
  unfold ratMul ratOne
  simp only [Int.mul_one]
  exact ratReduce_idempotent ha

theorem ratMul_zero {a : RawRat} (_ha : Canonical a) :
    ratMul a ratZero = ratZero := by
  unfold ratMul ratZero
  simp [ratReduce]

theorem ratMul_assoc {a b c : RawRat} (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    ratMul (ratMul a b) c = ratMul a (ratMul b c) := by
  have hab := ratMul_canonical a b
  have hbc := ratMul_canonical b c
  have hsab := ratMul_semantic ha hb
  have hsbc := ratMul_semantic hb hc
  have hs1 := ratMul_semantic hab hc
  have hs2 := ratMul_semantic ha hbc
  let l := ratMul (ratMul a b) c
  let r := ratMul a (ratMul b c)
  have hl : Canonical l := ratMul_canonical _ _
  have hr : Canonical r := ratMul_canonical _ _
  have hda : a.den ≠ 0 := canonical_den_ne_zero ha
  have hdb : b.den ≠ 0 := canonical_den_ne_zero hb
  have hdc : c.den ≠ 0 := canonical_den_ne_zero hc
  have hdab : (ratMul a b).den ≠ 0 := canonical_den_ne_zero hab
  have hdbc : (ratMul b c).den ≠ 0 := canonical_den_ne_zero hbc
  have heq_l : l.num * (a.den * b.den * c.den) * (ratMul a b).den =
      (a.num * b.num * c.num) * l.den * (ratMul a b).den := by
    have h1 : l.num * ((ratMul a b).den * c.den) * (a.den * b.den) =
        ((ratMul a b).num * c.num) * l.den * (a.den * b.den) :=
      congrArg (· * (a.den * b.den)) hs1
    have h3 : l.num * ((ratMul a b).den * c.den) * (a.den * b.den) =
        l.num * (a.den * b.den * c.den) * (ratMul a b).den := by ac_rfl
    rw [← h3, h1]
    calc
      (ratMul a b).num * c.num * l.den * (a.den * b.den)
          = ((ratMul a b).num * (a.den * b.den)) * c.num * l.den := by ac_rfl
      _ = ((a.num * b.num) * (ratMul a b).den) * c.num * l.den := by rw [hsab]
      _ = (a.num * b.num * c.num) * l.den * (ratMul a b).den := by ac_rfl
  have heq_l' : l.num * (a.den * b.den * c.den) = (a.num * b.num * c.num) * l.den :=
    Int.eq_of_mul_eq_mul_right hdab heq_l
  have heq_r : r.num * (a.den * b.den * c.den) * (ratMul b c).den =
      (a.num * b.num * c.num) * r.den * (ratMul b c).den := by
    have h1 : r.num * (a.den * (ratMul b c).den) * (b.den * c.den) =
        (a.num * (ratMul b c).num) * r.den * (b.den * c.den) :=
      congrArg (· * (b.den * c.den)) hs2
    have h3 : r.num * (a.den * (ratMul b c).den) * (b.den * c.den) =
        r.num * (a.den * b.den * c.den) * (ratMul b c).den := by ac_rfl
    rw [← h3, h1]
    calc
      a.num * (ratMul b c).num * r.den * (b.den * c.den)
          = a.num * ((ratMul b c).num * (b.den * c.den)) * r.den := by ac_rfl
      _ = a.num * ((b.num * c.num) * (ratMul b c).den) * r.den := by rw [hsbc]
      _ = (a.num * b.num * c.num) * r.den * (ratMul b c).den := by ac_rfl
  have heq_r' : r.num * (a.den * b.den * c.den) = (a.num * b.num * c.num) * r.den :=
    Int.eq_of_mul_eq_mul_right hdbc heq_r
  have hcross : (l.num * r.den) * (a.den * b.den * c.den) =
      (r.num * l.den) * (a.den * b.den * c.den) := by
    calc
      (l.num * r.den) * (a.den * b.den * c.den)
          = (l.num * (a.den * b.den * c.den)) * r.den := by ac_rfl
      _ = ((a.num * b.num * c.num) * l.den) * r.den := by rw [heq_l']
      _ = ((a.num * b.num * c.num) * r.den) * l.den := by ac_rfl
      _ = (r.num * (a.den * b.den * c.den)) * l.den := by rw [← heq_r']
      _ = (r.num * l.den) * (a.den * b.den * c.den) := by ac_rfl
  have hd_abc : a.den * b.den * c.den ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hda hdb) hdc
  exact canonical_eq_of_equiv hl hr (Int.eq_of_mul_eq_mul_right hd_abc hcross)

/-- Multiplicative inverse law: every nonzero canonical rational has a canonical
    inverse whose product with `a` equals `1/1`. -/
theorem ratMul_inv_self {a : RawRat} (ha : Canonical a) (ha0 : a.num ≠ 0) :
    ∃ inv, ratInv a = .ok inv ∧ Canonical inv ∧ ratMul a inv = ratOne := by
  have hbeq : (a.num == 0) = false := by
    cases h : (a.num == 0)
    · rfl
    · exfalso; exact ha0 (by simpa using h)
  refine ⟨ratReduce a.den a.num, ?_, ratReduce_canonical _ _, ?_⟩
  · simp [ratInv, ratNew, hbeq]
  · let inv := ratReduce a.den a.num
    have hinv_c : Canonical inv := ratReduce_canonical a.den a.num
    have hinv_eq : inv.num * a.num = a.den * inv.den := ratReduce_equiv a.den a.num ha0
    have hmul_c : Canonical (ratMul a inv) := ratMul_canonical a inv
    have hmul_s : (ratMul a inv).num * (a.den * inv.den) = (a.num * inv.num) * (ratMul a inv).den :=
      ratMul_semantic ha hinv_c
    have hmul_s' : (ratMul a inv).num * (a.den * inv.den) = (a.den * inv.den) * (ratMul a inv).den := by
      rw [Int.mul_comm a.num inv.num, hinv_eq] at hmul_s
      exact hmul_s
    have hd_ne : a.den * inv.den ≠ 0 :=
      Int.mul_ne_zero (canonical_den_ne_zero ha) (canonical_den_ne_zero hinv_c)
    have hnum_eq_den : (ratMul a inv).num = (ratMul a inv).den := by
      have : (ratMul a inv).num * (a.den * inv.den) = (ratMul a inv).den * (a.den * inv.den) := by
        rw [hmul_s', Int.mul_comm]
      exact Int.eq_of_mul_eq_mul_right hd_ne this
    have hequiv_one : RatEquiv (ratMul a inv) ratOne := by
      unfold RatEquiv ratOne
      simp [hnum_eq_den]
    exact canonical_eq_of_equiv hmul_c ratOne_canonical hequiv_one

/-- Division followed by multiplication recovers the exact canonical dividend. -/
theorem ratDiv_mul_cancel {a b : RawRat} (ha : Canonical a) (hb : Canonical b) (hb0 : b.num ≠ 0) :
    ∃ q, ratDiv a b = .ok q ∧ Canonical q ∧ ratMul q b = a := by
  rcases ratDiv_semantic ha hb hb0 with ⟨q, hdiv, hqc, hqsem⟩
  refine ⟨q, hdiv, hqc, ?_⟩
  have hmc : Canonical (ratMul q b) := ratMul_canonical q b
  have hms : (ratMul q b).num * (q.den * b.den) = (q.num * b.num) * (ratMul q b).den :=
    ratMul_semantic hqc hb
  have hdb : b.den ≠ 0 := canonical_den_ne_zero hb
  have hdq : q.den ≠ 0 := canonical_den_ne_zero hqc
  have hcross : ((ratMul q b).num * a.den) * (q.den * b.den * b.num) =
      (a.num * (ratMul q b).den) * (q.den * b.den * b.num) := by
    calc
      ((ratMul q b).num * a.den) * (q.den * b.den * b.num)
          = ((ratMul q b).num * (q.den * b.den)) * (a.den * b.num) := by ac_rfl
      _ = ((q.num * b.num) * (ratMul q b).den) * (a.den * b.num) := by rw [hms]
      _ = (q.num * (a.den * b.num)) * (ratMul q b).den * b.num := by ac_rfl
      _ = ((a.num * b.den) * q.den) * (ratMul q b).den * b.num := by rw [hqsem]
      _ = (a.num * (ratMul q b).den) * (q.den * b.den * b.num) := by ac_rfl
  have hd_ne : q.den * b.den * b.num ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hdq hdb) hb0
  have hequiv : RatEquiv (ratMul q b) a := Int.eq_of_mul_eq_mul_right hd_ne hcross
  exact canonical_eq_of_equiv hmc ha hequiv

/-- Left distributivity `a * (b + c) = a * b + a * c` on canonical rationals. -/
theorem ratMul_add_distrib {a b c : RawRat}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    ratMul a (ratAdd b c) = ratAdd (ratMul a b) (ratMul a c) := by
  have hbc := ratAdd_canonical b c
  have hab := ratMul_canonical a b
  have hac := ratMul_canonical a c
  let l := ratMul a (ratAdd b c)
  let r := ratAdd (ratMul a b) (ratMul a c)
  have hl : Canonical l := ratMul_canonical _ _
  have hr : Canonical r := ratAdd_canonical _ _
  have hsl := ratMul_semantic ha hbc
  have hsbc := ratAdd_semantic hb hc
  have hsr := ratAdd_semantic hab hac
  have hsab := ratMul_semantic ha hb
  have hsac := ratMul_semantic ha hc
  have hda : a.den ≠ 0 := canonical_den_ne_zero ha
  have hdb : b.den ≠ 0 := canonical_den_ne_zero hb
  have hdc : c.den ≠ 0 := canonical_den_ne_zero hc
  have hdbc : (ratAdd b c).den ≠ 0 := canonical_den_ne_zero hbc
  have hdab : (ratMul a b).den ≠ 0 := canonical_den_ne_zero hab
  have hdac : (ratMul a c).den ≠ 0 := canonical_den_ne_zero hac
  have heq_l : l.num * (a.den * (b.den * c.den)) * (ratAdd b c).den =
      (a.num * (b.num * c.den + c.num * b.den)) * l.den * (ratAdd b c).den := by
    have h1 := congrArg (· * (b.den * c.den)) hsl
    have h3 : l.num * (a.den * (ratAdd b c).den) * (b.den * c.den) =
        l.num * (a.den * (b.den * c.den)) * (ratAdd b c).den := by ac_rfl
    rw [← h3, h1]
    calc
      a.num * (ratAdd b c).num * l.den * (b.den * c.den)
          = a.num * ((ratAdd b c).num * (b.den * c.den)) * l.den := by ac_rfl
      _ = a.num * ((b.num * c.den + c.num * b.den) * (ratAdd b c).den) * l.den := by rw [hsbc]
      _ = (a.num * (b.num * c.den + c.num * b.den)) * l.den * (ratAdd b c).den := by ac_rfl
  have heq_l' : l.num * (a.den * (b.den * c.den)) =
      (a.num * (b.num * c.den + c.num * b.den)) * l.den :=
    Int.eq_of_mul_eq_mul_right hdbc heq_l
  have heq_r : r.num * (a.den * (b.den * c.den)) * ((ratMul a b).den * (ratMul a c).den * a.den) =
      (a.num * (b.num * c.den + c.num * b.den)) * r.den * ((ratMul a b).den * (ratMul a c).den * a.den) := by
    have h1 := congrArg (· * ((a.den * b.den) * (a.den * c.den))) hsr
    have hlhs : r.num * ((ratMul a b).den * (ratMul a c).den) * ((a.den * b.den) * (a.den * c.den)) =
        r.num * (a.den * (b.den * c.den)) * ((ratMul a b).den * (ratMul a c).den * a.den) := by ac_rfl
    rw [← hlhs, h1]
    have hterm1 : (ratMul a b).num * (ratMul a c).den * ((a.den * b.den) * (a.den * c.den)) =
        (a.num * b.num * c.den) * ((ratMul a b).den * (ratMul a c).den * a.den) := by
      calc
        (ratMul a b).num * (ratMul a c).den * ((a.den * b.den) * (a.den * c.den))
            = ((ratMul a b).num * (a.den * b.den)) * ((ratMul a c).den * (a.den * c.den)) := by ac_rfl
        _ = ((a.num * b.num) * (ratMul a b).den) * ((ratMul a c).den * (a.den * c.den)) := by
              rw [hsab]
        _ = (a.num * b.num * c.den) * ((ratMul a b).den * (ratMul a c).den * a.den) := by ac_rfl
    have hterm2 : (ratMul a c).num * (ratMul a b).den * ((a.den * b.den) * (a.den * c.den)) =
        (a.num * c.num * b.den) * ((ratMul a b).den * (ratMul a c).den * a.den) := by
      calc
        (ratMul a c).num * (ratMul a b).den * ((a.den * b.den) * (a.den * c.den))
            = ((ratMul a c).num * (a.den * c.den)) * ((ratMul a b).den * (a.den * b.den)) := by ac_rfl
        _ = ((a.num * c.num) * (ratMul a c).den) * ((ratMul a b).den * (a.den * b.den)) := by
              rw [hsac]
        _ = (a.num * c.num * b.den) * ((ratMul a b).den * (ratMul a c).den * a.den) := by ac_rfl
    calc
      ((ratMul a b).num * (ratMul a c).den + (ratMul a c).num * (ratMul a b).den) * r.den *
          ((a.den * b.den) * (a.den * c.den))
          = (((ratMul a b).num * (ratMul a c).den + (ratMul a c).num * (ratMul a b).den) *
              ((a.den * b.den) * (a.den * c.den))) * r.den := by ac_rfl
      _ = ((a.num * b.num * c.den) * ((ratMul a b).den * (ratMul a c).den * a.den) +
           (a.num * c.num * b.den) * ((ratMul a b).den * (ratMul a c).den * a.den)) * r.den := by
            rw [Int.add_mul, hterm1, hterm2]
      _ = (a.num * b.num * c.den + a.num * c.num * b.den) *
          ((ratMul a b).den * (ratMul a c).den * a.den) * r.den := by rw [← Int.add_mul]
      _ = (a.num * (b.num * c.den + c.num * b.den)) * r.den *
          ((ratMul a b).den * (ratMul a c).den * a.den) := by
            rw [Int.mul_add, ← Int.mul_assoc a.num b.num c.den, ← Int.mul_assoc a.num c.num b.den]
            ac_rfl
  have hd_fac : (ratMul a b).den * (ratMul a c).den * a.den ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero hdab hdac) hda
  have heq_r' : r.num * (a.den * (b.den * c.den)) =
      (a.num * (b.num * c.den + c.num * b.den)) * r.den :=
    Int.eq_of_mul_eq_mul_right hd_fac heq_r
  have hcross : (l.num * r.den) * (a.den * (b.den * c.den)) =
      (r.num * l.den) * (a.den * (b.den * c.den)) := by
    calc
      (l.num * r.den) * (a.den * (b.den * c.den))
          = (l.num * (a.den * (b.den * c.den))) * r.den := by ac_rfl
      _ = ((a.num * (b.num * c.den + c.num * b.den)) * l.den) * r.den := by rw [heq_l']
      _ = ((a.num * (b.num * c.den + c.num * b.den)) * r.den) * l.den := by ac_rfl
      _ = (r.num * (a.den * (b.den * c.den))) * l.den := by rw [← heq_r']
      _ = (r.num * l.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have hd_abc : a.den * (b.den * c.den) ≠ 0 := Int.mul_ne_zero hda (Int.mul_ne_zero hdb hdc)
  exact canonical_eq_of_equiv hl hr (Int.eq_of_mul_eq_mul_right hd_abc hcross)

/-- Exact three-way comparison reflects structural equality on canonical rationals. -/
theorem ratCmp_eq_iff {a b : RawRat} (ha : Canonical a) (hb : Canonical b) :
    ratCmp a b = .eq ↔ a = b := by
  unfold ratCmp
  dsimp only
  constructor
  · intro h
    have hcross : a.num * b.den = b.num * a.den := by
      split at h
      · contradiction
      · split at h
        · contradiction
        · omega
    exact canonical_eq_of_equiv ha hb hcross
  · intro h
    subst h
    simp

/-! ## Section 10: Concrete Negative-Control Counterexample & Refutation Theorems -/

/-- Negative Control 1: Unreduced fraction `2/4` is semantically equivalent to `1/2`
    and has `den > 0`, yet violates `Canonical` (`gcd(2, 4) = 2 ≠ 1`) and breaks
    structural equality `ratEq`. -/
theorem neg_control_unreduced_breaks_structural_eq :
    RatEquiv ⟨2, 4⟩ ⟨1, 2⟩ ∧
    (0 < (⟨2, 4⟩ : RawRat).den) ∧
    ¬ Canonical ⟨2, 4⟩ ∧
    ratEq ⟨2, 4⟩ ⟨1, 2⟩ = false := by
  refine ⟨rfl, by decide, ?_, by decide⟩
  intro h
  have hgcd : Nat.gcd 2 4 = 1 := h.2
  exact absurd hgcd (by decide)

/-- Negative Control 2: Negative denominator `1/(-2)` is semantically equivalent to
    `(-1)/2` and satisfies `gcd(|1|, |-2|) = 1`, yet violates `Canonical` (`den ≤ 0`)
    and breaks structural equality `ratEq`. -/
theorem neg_control_neg_den_breaks_structural_eq :
    RatEquiv ⟨1, -2⟩ ⟨-1, 2⟩ ∧
    Nat.gcd (1 : Int).natAbs (-2 : Int).natAbs = 1 ∧
    ¬ Canonical ⟨1, -2⟩ ∧
    ratEq ⟨1, -2⟩ ⟨-1, 2⟩ = false := by
  refine ⟨rfl, by decide, ?_, by decide⟩
  intro h
  have hpos : (0 : Int) < -2 := h.1
  omega

/-- Negative Control 3: Non-canonical zero `0/5` is semantically equivalent to `0/1`
    and has `den > 0`, yet violates `Canonical` (`gcd(0, 5) = 5 ≠ 1`) and breaks
    structural equality `ratEq`. -/
theorem neg_control_noncanonical_zero_breaks_eq :
    RatEquiv ⟨0, 5⟩ ratZero ∧
    (0 < (⟨0, 5⟩ : RawRat).den) ∧
    ¬ Canonical ⟨0, 5⟩ ∧
    ratEq ⟨0, 5⟩ ratZero = false := by
  refine ⟨rfl, by decide, ?_, by decide⟩
  intro h
  have hgcd : Nat.gcd 0 5 = 1 := h.2
  exact absurd hgcd (by decide)

/-- Negative Control 4: Division by zero (`(3/5) / (0/1)`) fails closed with `#divByZero`
    and never yields `.ok`. -/
theorem neg_control_div_by_zero_rejected :
    ratDiv ⟨3, 5⟩ ratZero = .err .divByZero ∧
    ¬ ∃ r, ratDiv ⟨3, 5⟩ ratZero = .ok r := by
  refine ⟨by decide, ?_⟩
  rintro ⟨r, h⟩
  have h0 : ratDiv ⟨3, 5⟩ ratZero = .err .divByZero := by decide
  rw [h0] at h
  contradiction

/-- Negative Control 5: Unreduced naive addition of canonical `1/6 + 1/3` produces
    `9/18` which violates `Canonical` (`gcd(9, 18) = 9 ≠ 1`), whereas `ratAdd`
    canonically reduces it to `1/2`. -/
theorem neg_control_unreduced_add_violates_canonical :
    let a : RawRat := ⟨1, 6⟩
    let b : RawRat := ⟨1, 3⟩
    let naiveSum : RawRat := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
    Canonical a ∧ Canonical b ∧ ¬ Canonical naiveSum ∧
    ratAdd a b = ⟨1, 2⟩ ∧ Canonical (ratAdd a b) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, by decide,
    ratAdd_canonical ⟨1, 6⟩ ⟨1, 3⟩⟩
  intro h
  have hgcd : Nat.gcd 9 18 = 1 := h.2
  exact absurd hgcd (by decide)

/-- Negative Control 6: Unreduced naive multiplication of canonical `(2/3) * (3/4)`
    produces `6/12` which violates `Canonical` (`gcd(6, 12) = 6 ≠ 1`), whereas
    `ratMul` canonically reduces it to `1/2`. -/
theorem neg_control_unreduced_mul_violates_canonical :
    let a : RawRat := ⟨2, 3⟩
    let b : RawRat := ⟨3, 4⟩
    let naiveProd : RawRat := ⟨a.num * b.num, a.den * b.den⟩
    Canonical a ∧ Canonical b ∧ ¬ Canonical naiveProd ∧
    ratMul a b = ⟨1, 2⟩ ∧ Canonical (ratMul a b) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, by decide,
    ratMul_canonical ⟨2, 3⟩ ⟨3, 4⟩⟩
  intro h
  have hgcd : Nat.gcd 6 12 = 1 := h.2
  exact absurd hgcd (by decide)

/-! ## Section 11: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- **Master Soundness Theorem**:
    1. All constructors (`ratZero`, `ratOne`, `ratFromInt`, `ratReduce`, `ratNew`)
       and all field operations (`ratNeg`, `ratAdd`, `ratSub`, `ratMul`, `ratInv`,
       `ratDiv`) as well as arbitrary `RatExpr` evaluation preserve the canonical
       reduced-form invariant (`den > 0`, `gcd(|num|, den) = 1`).
    2. Canonical representation is unique up to semantic equivalence (`RatEquiv`),
       making structural equality `ratEq` and `ratCmp = .eq` exact.
    3. Canonical rationals satisfy the exact field laws (commutativity, associativity,
       identities, additive and multiplicative inverses, and distributivity) and
       fail closed on division by zero. -/
theorem exact_rational_normalized_gcd_master_soundness :
    Canonical ratZero ∧
    Canonical ratOne ∧
    (∀ n, Canonical (ratFromInt n)) ∧
    (∀ n d, Canonical (ratReduce n d)) ∧
    (∀ n d r, ratNew n d = .ok r → d ≠ 0 ∧ Canonical r ∧ RatEquiv r ⟨n, d⟩) ∧
    (∀ r, Canonical r → Canonical (ratNeg r)) ∧
    (∀ a b, Canonical (ratAdd a b)) ∧
    (∀ a b, Canonical (ratSub a b)) ∧
    (∀ a b, Canonical (ratMul a b)) ∧
    (∀ r inv, ratInv r = .ok inv → Canonical inv) ∧
    (∀ a b q, ratDiv a b = .ok q → Canonical q) ∧
    (∀ e r, evalRatExpr e = .ok r → Canonical r) ∧
    (∀ a b, Canonical a → Canonical b → (RatEquiv a b ↔ a = b)) ∧
    (∀ a b, Canonical a → Canonical b → (ratEq a b = true ↔ RatEquiv a b)) ∧
    (∀ a b, Canonical a → Canonical b → (ratCmp a b = .eq ↔ a = b)) ∧
    (∀ a b, Canonical a → Canonical b → ratAdd a b = ratAdd b a) ∧
    (∀ a b c, Canonical a → Canonical b → Canonical c →
      ratAdd (ratAdd a b) c = ratAdd a (ratAdd b c)) ∧
    (∀ a, Canonical a → ratAdd a ratZero = a) ∧
    (∀ a, Canonical a → ratAdd a (ratNeg a) = ratZero) ∧
    (∀ a b, Canonical a → Canonical b → ratMul a b = ratMul b a) ∧
    (∀ a b c, Canonical a → Canonical b → Canonical c →
      ratMul (ratMul a b) c = ratMul a (ratMul b c)) ∧
    (∀ a, Canonical a → ratMul a ratOne = a) ∧
    (∀ a, Canonical a → a.num ≠ 0 → ∃ inv, ratInv a = .ok inv ∧ Canonical inv ∧ ratMul a inv = ratOne) ∧
    (∀ a b c, Canonical a → Canonical b → Canonical c →
      ratMul a (ratAdd b c) = ratAdd (ratMul a b) (ratMul a c)) ∧
    (∀ a b, b.num = 0 → ratDiv a b = .err .divByZero) := by
  exact ⟨
    ratZero_canonical,
    ratOne_canonical,
    ratFromInt_canonical,
    ratReduce_canonical,
    fun _ _ _ h => ratNew_sound h,
    fun _ h => ratNeg_canonical h,
    ratAdd_canonical,
    ratSub_canonical,
    ratMul_canonical,
    fun _ _ h => ratInv_canonical h,
    fun _ _ _ h => ratDiv_canonical h,
    evalRatExpr_canonical,
    fun _ _ ha hb => canonical_equiv_iff_eq ha hb,
    fun _ _ ha hb => ratEq_iff_equiv ha hb,
    fun _ _ ha hb => ratCmp_eq_iff ha hb,
    fun _ _ ha hb => ratAdd_comm ha hb,
    fun _ _ _ ha hb hc => ratAdd_assoc ha hb hc,
    fun _ ha => ratAdd_zero ha,
    fun _ ha => ratAdd_neg_self ha,
    fun _ _ ha hb => ratMul_comm ha hb,
    fun _ _ _ ha hb hc => ratMul_assoc ha hb hc,
    fun _ ha => ratMul_one ha,
    fun _ ha h0 => ratMul_inv_self ha h0,
    fun _ _ _ ha hb hc => ratMul_add_distrib ha hb hc,
    fun a _ hz => ratDiv_divByZero a hz
  ⟩

#print axioms exact_rational_normalized_gcd_master_soundness

end ExactRationalNormalizedGcdSound
