/-!
# Kintex-7 `DSP48E1` Signed 25×18+48-Bit MAC Exactness

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero axioms)
proving exact equivalence between Xilinx 7-Series Kintex-7 `DSP48E1` signed
25×18+48-bit multiply-accumulate (`MAC`) hardware arithmetic over two's-complement
bitvectors (`BitVec 25`, `BitVec 18`, `BitVec 48`) and unbounded integer (`Int`)
arithmetic within the signed 48-bit range `[-2^47, 2^47 - 1]`.

Highlights:
1. Unconditional 43-bit / 48-bit exactness of the 25×18 signed multiplier
   with tight product bounds `[-2^41 + 2^17, 2^41]`.
2. Unified 48-bit ALU (`ALUMODE = 0000` / `0011` with `CARRYIN`), `MACC`, `MSUB`,
   `MADD`, and signed 25-bit pre-adder (`D ± A`) + MAC exactness.
3. Multi-cycle stream exactness with **modulo-`2^48` wrap-around recovery**:
   even if intermediate partial sums wrap modulo `2^48`, the final accumulator
   equals the exact unbounded sum whenever the final sum is in `[-2^47, 2^47 - 1]`.
4. Exact 6-bit guard-band bound (`≤ 63` taps unconditionally overflow-free from
   `P = 0`) and tightness witness at `64` taps (`A = -2^24`, `B = -2^17`).
5. Multi-slice `PCIN → PCOUT` cascade associativity, systolic exactness, and
   exact `↔` overflow-free decision criteria.
-/

namespace ZedK7Dsp48MacExact

abbrev minInt25 : Int := -(2 ^ 24)
abbrev maxInt25 : Int := 2 ^ 24 - 1
abbrev minInt18 : Int := -(2 ^ 17)
abbrev maxInt18 : Int := 2 ^ 17 - 1
abbrev minInt48 : Int := -(2 ^ 47)
abbrev maxInt48 : Int := 2 ^ 47 - 1
abbrev mod48 : Int := 2 ^ 48

def inSigned48 (x : Int) : Prop := minInt48 ≤ x ∧ x ≤ maxInt48
def inSigned25 (x : Int) : Prop := minInt25 ≤ x ∧ x ≤ maxInt25
def carryInt (cin : Bool) : Int := if cin then 1 else 0
def carryBv48 (cin : Bool) : BitVec 48 := if cin then 1#48 else 0#48

/-- Kintex-7 `DSP48E1` 25×18 signed multiplier yielding a 48-bit sign-extended product. -/
def dsp48Mul (a : BitVec 25) (b : BitVec 18) : BitVec 48 :=
  a.signExtend 48 * b.signExtend 48

/-- Kintex-7 `DSP48E1` 48-bit ALU core (`ALUMODE = 0000` add / `0011` sub with `CARRYIN`). -/
def dsp48Alu48 (z x y : BitVec 48) (cin sub : Bool) : BitVec 48 :=
  let xy := x + y + carryBv48 cin
  if sub then z - xy else z + xy

/-- Single-cycle `DSP48E1` signed `MACC`, `MSUB`, and `MADD` (`C ± (A*B + CARRYIN)`). -/
def dsp48MacStep (p : BitVec 48) (a : BitVec 25) (b : BitVec 18) : BitVec 48 := p + dsp48Mul a b
def dsp48MsubStep (p : BitVec 48) (a : BitVec 25) (b : BitVec 18) : BitVec 48 := p - dsp48Mul a b
def dsp48MaddC (c : BitVec 48) (a : BitVec 25) (b : BitVec 18) (cin sub : Bool) : BitVec 48 :=
  dsp48Alu48 c (dsp48Mul a b) 0#48 cin sub

/-- Kintex-7 `DSP48E1` 25-bit pre-adder (`D ± A`) and fused pre-adder + 25×18 `MACC`. -/
def dsp48PreAdd (d a : BitVec 25) (subA : Bool) : BitVec 25 := if subA then d - a else d + a
def dsp48PreAddMacStep (p : BitVec 48) (d a : BitVec 25) (b : BitVec 18) (subA : Bool) :
    BitVec 48 := dsp48MacStep p (dsp48PreAdd d a subA) b

/-- Multi-cycle `DSP48E1` `MAC` accumulator stream and unbounded integer dot-product spec. -/
def dsp48MacStream (p0 : BitVec 48) (xs : List (BitVec 25 × BitVec 18)) : BitVec 48 :=
  xs.foldl (fun acc ab => dsp48MacStep acc ab.1 ab.2) p0
def intDotProduct (xs : List (BitVec 25 × BitVec 18)) : Int :=
  xs.foldl (fun acc ab => acc + ab.1.toInt * ab.2.toInt) 0

/-- Operation tag for mixed `MACC`/`MSUB` streams. -/
inductive MacOp where
  | add : MacOp
  | sub : MacOp
  deriving Repr, DecidableEq

def dsp48SignedStep (p : BitVec 48) (op : MacOp) (a : BitVec 25) (b : BitVec 18) : BitVec 48 :=
  match op with | .add => dsp48MacStep p a b | .sub => dsp48MsubStep p a b
def intOpDelta (op : MacOp) (a : BitVec 25) (b : BitVec 18) : Int :=
  match op with | .add => a.toInt * b.toInt | .sub => -(a.toInt * b.toInt)
def dsp48SignedStream (p0 : BitVec 48) (xs : List (MacOp × BitVec 25 × BitVec 18)) : BitVec 48 :=
  xs.foldl (fun acc item => dsp48SignedStep acc item.1 item.2.1 item.2.2) p0
def intSignedStream (xs : List (MacOp × BitVec 25 × BitVec 18)) : Int :=
  xs.foldl (fun acc item => acc + intOpDelta item.1 item.2.1 item.2.2) 0

/-! ## Section 1: Core Two's-Complement Range & Congruence Lemmas -/

theorem bv25_toInt_bounds (a : BitVec 25) : inSigned25 a.toInt := by
  have h1 := a.le_toInt; have h2 := a.toInt_lt; unfold inSigned25 minInt25 maxInt25; omega

theorem bv18_toInt_bounds (b : BitVec 18) : minInt18 ≤ b.toInt ∧ b.toInt ≤ maxInt18 := by
  have h1 := b.le_toInt; have h2 := b.toInt_lt; unfold minInt18 maxInt18; omega

theorem bv48_toInt_bounds (p : BitVec 48) : inSigned48 p.toInt := by
  have h1 := p.le_toInt; have h2 := p.toInt_lt; unfold inSigned48 minInt48 maxInt48; omega

private theorem bmod_2_48_exact (x : Int) (hx : inSigned48 x) : x.bmod (2 ^ 48) = x := by
  unfold inSigned48 minInt48 maxInt48 at hx; simp only [Int.bmod]; split <;> omega

private theorem bmod_2_25_exact (x : Int) (hx : inSigned25 x) : x.bmod (2 ^ 25) = x := by
  unfold inSigned25 minInt25 maxInt25 at hx; simp only [Int.bmod]; split <;> omega

theorem bv48_toInt_ofInt_exact (x : Int) (hx : inSigned48 x) : (BitVec.ofInt 48 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact bmod_2_48_exact x hx

theorem bv25_toInt_ofInt_exact (x : Int) (hx : inSigned25 x) : (BitVec.ofInt 25 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact bmod_2_25_exact x hx

theorem bv48_ofInt_add (x y : Int) :
    BitVec.ofInt 48 (x + y) = BitVec.ofInt 48 x + BitVec.ofInt 48 y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> split <;> split <;> split <;> omega

theorem bv48_ofInt_sub (x y : Int) :
    BitVec.ofInt 48 (x - y) = BitVec.ofInt 48 x - BitVec.ofInt 48 y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> split <;> split <;> split <;> omega

theorem bv48_ofInt_toInt (p : BitVec 48) : BitVec.ofInt 48 p.toInt = p := BitVec.ofInt_toInt

theorem bv48_ofInt_congr (x y : Int) (h : x % mod48 = y % mod48) :
    BitVec.ofInt 48 x = BitVec.ofInt 48 y := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  unfold mod48 at h; simp only [Int.bmod]; split <;> split <;> omega

theorem carryBv48_eq_ofInt (cin : Bool) : carryBv48 cin = BitVec.ofInt 48 (carryInt cin) := by
  cases cin <;> decide

/-! ## Section 2: Unconditional 25×18 Multiplier Exactness -/

/-- Tight signed 25×18 product bounds: `-2^41 + 2^17 ≤ a.toInt * b.toInt ≤ 2^41`. -/
theorem mul25x18_bounds (a : BitVec 25) (b : BitVec 18) :
    -(2 ^ 41 : Int) + 2 ^ 17 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ (2 ^ 41 : Int) := by
  have ⟨haL, haU⟩ := bv25_toInt_bounds a; have ⟨hbL, hbU⟩ := bv18_toInt_bounds b
  unfold minInt25 at haL; unfold maxInt25 at haU; unfold minInt18 at hbL; unfold maxInt18 at hbU
  have h1 : 0 ≤ (a.toInt + 2 ^ 24) * (b.toInt + 2 ^ 17) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (2 ^ 24 - 1 - a.toInt) * (2 ^ 17 - 1 - b.toInt) :=
    Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (a.toInt + 2 ^ 24) * (2 ^ 17 - 1 - b.toInt) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (2 ^ 24 - 1 - a.toInt) * (b.toInt + 2 ^ 17) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (a.toInt + 2 ^ 24) * (b.toInt + 2 ^ 17) =
      a.toInt * b.toInt + 2 ^ 17 * a.toInt + 2 ^ 24 * b.toInt + 2 ^ 41 := by
    have := Int.add_mul a.toInt (2 ^ 24) (b.toInt + 2 ^ 17)
    have := Int.mul_add a.toInt b.toInt (2 ^ 17)
    have := Int.mul_add (2 ^ 24 : Int) b.toInt (2 ^ 17); omega
  have e2 : (2 ^ 24 - 1 - a.toInt) * (2 ^ 17 - 1 - b.toInt) =
      a.toInt * b.toInt - (2 ^ 17 - 1) * a.toInt - (2 ^ 24 - 1) * b.toInt +
      (2 ^ 24 - 1) * (2 ^ 17 - 1) := by
    have := Int.sub_mul (2 ^ 24 - 1 : Int) a.toInt (2 ^ 17 - 1 - b.toInt)
    have := Int.mul_sub (2 ^ 24 - 1 : Int) (2 ^ 17 - 1 : Int) b.toInt
    have := Int.mul_sub a.toInt (2 ^ 17 - 1 : Int) b.toInt; omega
  have e3 : (a.toInt + 2 ^ 24) * (2 ^ 17 - 1 - b.toInt) =
      -(a.toInt * b.toInt) + (2 ^ 17 - 1) * a.toInt - 2 ^ 24 * b.toInt +
      2 ^ 24 * (2 ^ 17 - 1) := by
    have := Int.add_mul a.toInt (2 ^ 24) (2 ^ 17 - 1 - b.toInt)
    have := Int.mul_sub a.toInt (2 ^ 17 - 1 : Int) b.toInt
    have := Int.mul_sub (2 ^ 24 : Int) (2 ^ 17 - 1 : Int) b.toInt; omega
  have e4 : (2 ^ 24 - 1 - a.toInt) * (b.toInt + 2 ^ 17) =
      -(a.toInt * b.toInt) - 2 ^ 17 * a.toInt + (2 ^ 24 - 1) * b.toInt +
      (2 ^ 24 - 1) * 2 ^ 17 := by
    have := Int.sub_mul (2 ^ 24 - 1 : Int) a.toInt (b.toInt + 2 ^ 17)
    have := Int.mul_add (2 ^ 24 - 1 : Int) b.toInt (2 ^ 17)
    have := Int.mul_add a.toInt b.toInt (2 ^ 17); omega
  constructor <;> omega

theorem mul25x18_in_signed43 (a : BitVec 25) (b : BitVec 18) :
    -(2 ^ 42 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ (2 ^ 42 : Int) - 1 := by
  have ⟨hL, hU⟩ := mul25x18_bounds a b; omega

theorem mul25x18_in_signed48 (a : BitVec 25) (b : BitVec 18) :
    inSigned48 (a.toInt * b.toInt) := by
  have ⟨hL, hU⟩ := mul25x18_bounds a b; unfold inSigned48 minInt48 maxInt48; omega

theorem signExtend25_to_48_toInt (a : BitVec 25) : (a.signExtend 48).toInt = a.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]

theorem signExtend18_to_48_toInt (b : BitVec 18) : (b.signExtend 48).toInt = b.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]

/-- Unconditional exactness of the Kintex-7 `DSP48E1` 25×18 signed multiplier. -/
theorem dsp48Mul_toInt_exact (a : BitVec 25) (b : BitVec 18) :
    (dsp48Mul a b).toInt = a.toInt * b.toInt := by
  unfold dsp48Mul
  rw [BitVec.toInt_mul, signExtend25_to_48_toInt, signExtend18_to_48_toInt]
  exact bmod_2_48_exact _ (mul25x18_in_signed48 a b)

theorem dsp48Mul_eq_ofInt (a : BitVec 25) (b : BitVec 18) :
    dsp48Mul a b = BitVec.ofInt 48 (a.toInt * b.toInt) := by
  rw [← dsp48Mul_toInt_exact a b, bv48_ofInt_toInt]

/-! ## Section 3: Single-Cycle 48-Bit ALU, `MACC`, `MSUB`, `MADD`, and Pre-Adder -/

theorem dsp48Alu48_eq_ofInt (z x y : BitVec 48) (cin sub : Bool) :
    dsp48Alu48 z x y cin sub =
      BitVec.ofInt 48
        (if sub then z.toInt - (x.toInt + y.toInt + carryInt cin)
         else z.toInt + (x.toInt + y.toInt + carryInt cin)) := by
  unfold dsp48Alu48; cases sub
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv48_ofInt_add, bv48_ofInt_add, bv48_ofInt_add,
        bv48_ofInt_toInt, bv48_ofInt_toInt, bv48_ofInt_toInt, ← carryBv48_eq_ofInt]
  · simp only [↓reduceIte]
    rw [bv48_ofInt_sub, bv48_ofInt_add, bv48_ofInt_add,
        bv48_ofInt_toInt, bv48_ofInt_toInt, bv48_ofInt_toInt, ← carryBv48_eq_ofInt]

theorem dsp48Alu48_toInt_exact (z x y : BitVec 48) (cin sub : Bool)
    (hb : inSigned48
      (if sub then z.toInt - (x.toInt + y.toInt + carryInt cin)
       else z.toInt + (x.toInt + y.toInt + carryInt cin))) :
    (dsp48Alu48 z x y cin sub).toInt =
      if sub then z.toInt - (x.toInt + y.toInt + carryInt cin)
      else z.toInt + (x.toInt + y.toInt + carryInt cin) := by
  rw [dsp48Alu48_eq_ofInt, bv48_toInt_ofInt_exact _ hb]

theorem dsp48MacStep_eq_ofInt (p : BitVec 48) (a : BitVec 25) (b : BitVec 18) :
    dsp48MacStep p a b = BitVec.ofInt 48 (p.toInt + a.toInt * b.toInt) := by
  unfold dsp48MacStep; rw [bv48_ofInt_add, bv48_ofInt_toInt, ← dsp48Mul_eq_ofInt]

theorem dsp48MsubStep_eq_ofInt (p : BitVec 48) (a : BitVec 25) (b : BitVec 18) :
    dsp48MsubStep p a b = BitVec.ofInt 48 (p.toInt - a.toInt * b.toInt) := by
  unfold dsp48MsubStep; rw [bv48_ofInt_sub, bv48_ofInt_toInt, ← dsp48Mul_eq_ofInt]

theorem dsp48MacStep_toInt_exact (p : BitVec 48) (a : BitVec 25) (b : BitVec 18)
    (hb : inSigned48 (p.toInt + a.toInt * b.toInt)) :
    (dsp48MacStep p a b).toInt = p.toInt + a.toInt * b.toInt := by
  rw [dsp48MacStep_eq_ofInt, bv48_toInt_ofInt_exact _ hb]

theorem dsp48MsubStep_toInt_exact (p : BitVec 48) (a : BitVec 25) (b : BitVec 18)
    (hb : inSigned48 (p.toInt - a.toInt * b.toInt)) :
    (dsp48MsubStep p a b).toInt = p.toInt - a.toInt * b.toInt := by
  rw [dsp48MsubStep_eq_ofInt, bv48_toInt_ofInt_exact _ hb]

theorem dsp48MaddC_toInt_exact (c : BitVec 48) (a : BitVec 25) (b : BitVec 18) (cin sub : Bool)
    (hb : inSigned48
      (if sub then c.toInt - (a.toInt * b.toInt + carryInt cin)
       else c.toInt + (a.toInt * b.toInt + carryInt cin))) :
    (dsp48MaddC c a b cin sub).toInt =
      if sub then c.toInt - (a.toInt * b.toInt + carryInt cin)
      else c.toInt + (a.toInt * b.toInt + carryInt cin) := by
  unfold dsp48MaddC
  have h0 : (0#48 : BitVec 48).toInt = 0 := by decide
  have hm := dsp48Mul_toInt_exact a b
  have hb' : inSigned48
      (if sub then c.toInt - ((dsp48Mul a b).toInt + (0#48 : BitVec 48).toInt + carryInt cin)
       else c.toInt + ((dsp48Mul a b).toInt + (0#48 : BitVec 48).toInt + carryInt cin)) := by
    rw [hm, h0, Int.add_zero]; exact hb
  rw [dsp48Alu48_toInt_exact c (dsp48Mul a b) 0#48 cin sub hb', hm, h0, Int.add_zero]

theorem dsp48PreAdd_toInt_exact (d a : BitVec 25) (subA : Bool)
    (hpre : inSigned25 (if subA then d.toInt - a.toInt else d.toInt + a.toInt)) :
    (dsp48PreAdd d a subA).toInt = if subA then d.toInt - a.toInt else d.toInt + a.toInt := by
  unfold dsp48PreAdd; cases subA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    rw [BitVec.toInt_add]; exact bmod_2_25_exact _ hpre
  · simp only [↓reduceIte] at hpre ⊢
    rw [BitVec.toInt_sub]; exact bmod_2_25_exact _ hpre

theorem dsp48PreAddMacStep_toInt_exact (p : BitVec 48) (d a : BitVec 25) (b : BitVec 18)
    (subA : Bool)
    (hpre : inSigned25 (if subA then d.toInt - a.toInt else d.toInt + a.toInt))
    (hb : inSigned48
      (p.toInt + (if subA then d.toInt - a.toInt else d.toInt + a.toInt) * b.toInt)) :
    (dsp48PreAddMacStep p d a b subA).toInt =
      p.toInt + (if subA then d.toInt - a.toInt else d.toInt + a.toInt) * b.toInt := by
  unfold dsp48PreAddMacStep; have hpa := dsp48PreAdd_toInt_exact d a subA hpre
  rw [dsp48MacStep_toInt_exact p (dsp48PreAdd d a subA) b (by rw [hpa]; exact hb), hpa]

/-! ## Section 4: Multi-Cycle Accumulator & Modulo-`2^48` Wrap-Around Recovery -/

private theorem foldl_intDot_shift (xs : List (BitVec 25 × BitVec 18)) (init : Int) :
    xs.foldl (fun acc ab => acc + ab.1.toInt * ab.2.toInt) init = init + intDotProduct xs := by
  unfold intDotProduct
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init + hd.1.toInt * hd.2.toInt), ih (0 + hd.1.toInt * hd.2.toInt)]; omega

/-- Unconditional ring-homomorphism theorem (holds even across intermediate wrap-arounds). -/
theorem dsp48MacStream_eq_ofInt (p0 : BitVec 48) (xs : List (BitVec 25 × BitVec 18)) :
    dsp48MacStream p0 xs = BitVec.ofInt 48 (p0.toInt + intDotProduct xs) := by
  unfold dsp48MacStream
  induction xs generalizing p0 with
  | nil => simp only [List.foldl_nil, intDotProduct, Int.add_zero, bv48_ofInt_toInt]
  | cons hd tl ih =>
    simp only [List.foldl_cons]; rw [ih (dsp48MacStep p0 hd.1 hd.2)]
    have hstep := dsp48MacStep_eq_ofInt p0 hd.1 hd.2
    have hdot : intDotProduct (hd :: tl) = hd.1.toInt * hd.2.toInt + intDotProduct tl := by
      unfold intDotProduct; simp only [List.foldl_cons, Int.zero_add]
      exact foldl_intDot_shift tl (hd.1.toInt * hd.2.toInt)
    rw [hdot, ← Int.add_assoc, bv48_ofInt_add, bv48_ofInt_add, ← hstep, bv48_ofInt_toInt]

/-- **Wrap-Around Recovery Theorem**:
    Whenever the *final* unbounded sum `p0.toInt + intDotProduct xs ∈ [-2^47, 2^47 - 1]`,
    the `DSP48E1` accumulator equals that exact integer sum regardless of intermediate wraps. -/
theorem dsp48MacStream_toInt_exact (p0 : BitVec 48) (xs : List (BitVec 25 × BitVec 18))
    (hb : inSigned48 (p0.toInt + intDotProduct xs)) :
    (dsp48MacStream p0 xs).toInt = p0.toInt + intDotProduct xs := by
  rw [dsp48MacStream_eq_ofInt, bv48_toInt_ofInt_exact _ hb]

theorem dsp48MacStream_mod_equiv (p0 : BitVec 48) (xs : List (BitVec 25 × BitVec 18)) :
    (dsp48MacStream p0 xs).toInt % mod48 = (p0.toInt + intDotProduct xs) % mod48 := by
  rw [dsp48MacStream_eq_ofInt, BitVec.toInt_ofInt]; unfold mod48; simp only [Int.bmod]
  split <;> omega

private theorem foldl_intSigned_shift (xs : List (MacOp × BitVec 25 × BitVec 18)) (init : Int) :
    xs.foldl (fun acc item => acc + intOpDelta item.1 item.2.1 item.2.2) init =
      init + intSignedStream xs := by
  unfold intSignedStream
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init + intOpDelta hd.1 hd.2.1 hd.2.2), ih (0 + intOpDelta hd.1 hd.2.1 hd.2.2)]; omega

theorem dsp48SignedStream_eq_ofInt (p0 : BitVec 48)
    (xs : List (MacOp × BitVec 25 × BitVec 18)) :
    dsp48SignedStream p0 xs = BitVec.ofInt 48 (p0.toInt + intSignedStream xs) := by
  unfold dsp48SignedStream
  induction xs generalizing p0 with
  | nil => simp only [List.foldl_nil, intSignedStream, Int.add_zero, bv48_ofInt_toInt]
  | cons hd tl ih =>
    simp only [List.foldl_cons]; rw [ih (dsp48SignedStep p0 hd.1 hd.2.1 hd.2.2)]
    have hstep : dsp48SignedStep p0 hd.1 hd.2.1 hd.2.2 =
        BitVec.ofInt 48 (p0.toInt + intOpDelta hd.1 hd.2.1 hd.2.2) := by
      cases hd.1 with
      | add => exact dsp48MacStep_eq_ofInt p0 hd.2.1 hd.2.2
      | sub => unfold dsp48SignedStep intOpDelta; rw [dsp48MsubStep_eq_ofInt, Int.add_neg_eq_sub]
    have hsum : intSignedStream (hd :: tl) =
        intOpDelta hd.1 hd.2.1 hd.2.2 + intSignedStream tl := by
      unfold intSignedStream; simp only [List.foldl_cons, Int.zero_add]
      exact foldl_intSigned_shift tl (intOpDelta hd.1 hd.2.1 hd.2.2)
    rw [hsum, ← Int.add_assoc, bv48_ofInt_add, bv48_ofInt_add, ← hstep, bv48_ofInt_toInt]

theorem dsp48SignedStream_toInt_exact (p0 : BitVec 48)
    (xs : List (MacOp × BitVec 25 × BitVec 18))
    (hb : inSigned48 (p0.toInt + intSignedStream xs)) :
    (dsp48SignedStream p0 xs).toInt = p0.toInt + intSignedStream xs := by
  rw [dsp48SignedStream_eq_ofInt, bv48_toInt_ofInt_exact _ hb]

/-! ## Section 5: 6-Bit Guard-Band Bound (`≤ 63` Taps) & Tightness Witness (`64` Taps) -/

theorem intDotProduct_len_bounds (xs : List (BitVec 25 × BitVec 18)) :
    -(Int.ofNat xs.length * (2 ^ 41 : Int)) ≤ intDotProduct xs ∧
      intDotProduct xs ≤ Int.ofNat xs.length * (2 ^ 41 : Int) := by
  induction xs with
  | nil => simp [intDotProduct]
  | cons hd tl ih =>
    have hdot : intDotProduct (hd :: tl) = hd.1.toInt * hd.2.toInt + intDotProduct tl := by
      unfold intDotProduct; simp only [List.foldl_cons, Int.zero_add]
      exact foldl_intDot_shift tl (hd.1.toInt * hd.2.toInt)
    have ⟨hL, hU⟩ := mul25x18_bounds hd.1 hd.2
    have hlen : Int.ofNat (hd :: tl).length = Int.ofNat tl.length + 1 := by simp [List.length_cons]
    rw [hdot, hlen]
    have hmul : (Int.ofNat tl.length + 1) * (2 ^ 41 : Int) =
        Int.ofNat tl.length * (2 ^ 41 : Int) + 2 ^ 41 := by rw [Int.add_mul, Int.one_mul]
    omega

/-- **6-Bit Guard-Band Theorem**:
    Starting from `P = 0`, ANY stream of `≤ 63` arbitrary 25×18 inputs is
    unconditionally overflow-free and exact. -/
theorem dsp48MacStream_le63_exact (xs : List (BitVec 25 × BitVec 18)) (hlen : xs.length ≤ 63) :
    (dsp48MacStream 0#48 xs).toInt = intDotProduct xs := by
  have h0 : (0#48 : BitVec 48).toInt = 0 := by decide
  have ⟨hL, hU⟩ := intDotProduct_len_bounds xs
  have hlenI : Int.ofNat xs.length ≤ 63 := Int.ofNat_le.mpr hlen
  have hb : inSigned48 ((0#48 : BitVec 48).toInt + intDotProduct xs) := by
    rw [h0, Int.zero_add]; unfold inSigned48 minInt48 maxInt48
    have hscale : Int.ofNat xs.length * (2 ^ 41 : Int) ≤ 63 * (2 ^ 41 : Int) :=
      Int.mul_le_mul_of_nonneg_right hlenI (by decide)
    omega
  rw [dsp48MacStream_toInt_exact 0#48 xs hb, h0, Int.zero_add]

theorem intDotProduct_replicate (n : Nat) (a : BitVec 25) (b : BitVec 18) :
    intDotProduct (List.replicate n (a, b)) = Int.ofNat n * (a.toInt * b.toInt) := by
  induction n with
  | zero => simp [intDotProduct]
  | succ k ih =>
    rw [List.replicate_succ]
    have hdot : intDotProduct ((a, b) :: List.replicate k (a, b)) =
        a.toInt * b.toInt + intDotProduct (List.replicate k (a, b)) := by
      unfold intDotProduct; simp only [List.foldl_cons, Int.zero_add]
      exact foldl_intDot_shift (List.replicate k (a, b)) (a.toInt * b.toInt)
    have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hdot, ih, hsucc, Int.add_mul, Int.one_mul]; omega

/-- **Tightness Witness at 64 Taps**:
    At `n = 64` with `A = -2^24` and `B = -2^17`, the unbounded dot product is `+2^47`,
    overflowing `maxInt48 = 2^47 - 1` by `1` and wrapping to `-2^47` in hardware. -/
theorem dsp48MacStream_64_overflow_witness :
    let aMin : BitVec 25 := BitVec.ofInt 25 minInt25
    let bMin : BitVec 18 := BitVec.ofInt 18 minInt18
    let xs := List.replicate 64 (aMin, bMin)
    intDotProduct xs = (2 ^ 47 : Int) ∧ (dsp48MacStream 0#48 xs).toInt = minInt48 := by
  intro aMin bMin xs
  have ha : aMin.toInt = -(2 ^ 24 : Int) := by decide
  have hb : bMin.toInt = -(2 ^ 17 : Int) := by decide
  have h0 : (0#48 : BitVec 48).toInt = 0 := by decide
  have hdot : intDotProduct xs = (2 ^ 47 : Int) := by
    show intDotProduct (List.replicate 64 (aMin, bMin)) = (2 ^ 47 : Int)
    rw [intDotProduct_replicate, ha, hb]; decide
  refine ⟨hdot, ?_⟩
  rw [dsp48MacStream_eq_ofInt, h0, Int.zero_add, hdot]; decide

/-! ## Section 6: `PCIN → PCOUT` Cascade Associativity & Decision Criteria -/

theorem intDotProduct_append (xs ys : List (BitVec 25 × BitVec 18)) :
    intDotProduct (xs ++ ys) = intDotProduct xs + intDotProduct ys := by
  unfold intDotProduct; rw [List.foldl_append]
  exact foldl_intDot_shift ys (xs.foldl (fun acc ab => acc + ab.1.toInt * ab.2.toInt) 0)

theorem dsp48Cascade_assoc (p0 : BitVec 48) (xs ys : List (BitVec 25 × BitVec 18)) :
    dsp48MacStream (dsp48MacStream p0 xs) ys = dsp48MacStream p0 (xs ++ ys) := by
  unfold dsp48MacStream; rw [List.foldl_append]

theorem dsp48Cascade_toInt_exact (p0 : BitVec 48) (xs ys : List (BitVec 25 × BitVec 18))
    (hb : inSigned48 (p0.toInt + intDotProduct xs + intDotProduct ys)) :
    (dsp48MacStream (dsp48MacStream p0 xs) ys).toInt =
      p0.toInt + intDotProduct xs + intDotProduct ys := by
  rw [dsp48Cascade_assoc]
  have hb' : inSigned48 (p0.toInt + intDotProduct (xs ++ ys)) := by
    rw [intDotProduct_append, ← Int.add_assoc]; exact hb
  rw [dsp48MacStream_toInt_exact p0 (xs ++ ys) hb', intDotProduct_append, ← Int.add_assoc]

theorem dsp48MacStep_exact_iff_inSigned48 (p : BitVec 48) (a : BitVec 25) (b : BitVec 18) :
    (dsp48MacStep p a b).toInt = p.toInt + a.toInt * b.toInt ↔
      inSigned48 (p.toInt + a.toInt * b.toInt) :=
  ⟨fun h => h ▸ bv48_toInt_bounds (dsp48MacStep p a b), dsp48MacStep_toInt_exact p a b⟩

theorem dsp48MacStream_exact_iff_inSigned48 (p0 : BitVec 48)
    (xs : List (BitVec 25 × BitVec 18)) :
    (dsp48MacStream p0 xs).toInt = p0.toInt + intDotProduct xs ↔
      inSigned48 (p0.toInt + intDotProduct xs) :=
  ⟨fun h => h ▸ bv48_toInt_bounds (dsp48MacStream p0 xs), dsp48MacStream_toInt_exact p0 xs⟩

end ZedK7Dsp48MacExact
