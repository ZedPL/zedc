/-!
# Kintex-7 Bit-Exact `int[0..=2^k-1]` Synthesis onto `ceil(k/4)` `CARRY4` Slices

Standalone zero-trust Lean 4 formalization (zero imports, zero axioms, zero sorry)
proving that bit-exact synthesis of Zed unsigned range types `int[0..=2^k - 1]`
onto `ceil(k / 4)` Xilinx 7-Series Kintex-7 `CARRY4` carry-chain primitives matches
exact modular addition `(a + b) % 2^k` and exact non-overflowing integer addition
`a + b`, with exact carry-out overflow detection and minimal slice count.
-/

namespace W104K7Carry4WidthSound

/-! ## 1. Bit-Exact `int[0..=2^k - 1]` Domain & `ceil(k / 4)` Slice Geometry -/

/-- Membership in the bit-exact unsigned Zed range type `int[0..=2^k - 1]`. -/
def InUnsignedRange (k x : Nat) : Prop :=
  x ≤ 2 ^ k - 1

/-- Every power of two is strictly positive. -/
theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- `x ∈ int[0..=2^k - 1]` is equivalent to `x < 2 ^ k`. -/
theorem inUnsignedRange_iff_lt (k x : Nat) :
    InUnsignedRange k x ↔ x < 2 ^ k := by
  unfold InUnsignedRange
  have hp := pow2_pos k
  omega

/-- Exact number of Kintex-7 `CARRY4` primitives required for a `k`-bit carry chain:
    `ceil(k / 4) = (k + 3) / 4`. -/
def carry4Count (k : Nat) : Nat :=
  (k + 3) / 4

/-- Number of unused upper carry lanes in the top `CARRY4` slice (`0..=3`). -/
def unusedTopLanes (k : Nat) : Nat :=
  4 * carry4Count k - k

theorem carry4Count_zero : carry4Count 0 = 0 := rfl

theorem carry4Count_pos {k : Nat} (hk : 0 < k) : 0 < carry4Count k := by
  unfold carry4Count
  omega

theorem carry4Count_capacity (k : Nat) : k ≤ 4 * carry4Count k := by
  unfold carry4Count
  omega

theorem carry4Count_tight (k : Nat) : 4 * carry4Count k < k + 4 := by
  unfold carry4Count
  omega

theorem carry4Count_minimal (k m : Nat) (hm : k ≤ 4 * m) : carry4Count k ≤ m := by
  unfold carry4Count
  omega

theorem carry4Count_add_four (k : Nat) : carry4Count (k + 4) = carry4Count k + 1 := by
  unfold carry4Count
  omega

theorem unusedTopLanes_lt_four (k : Nat) : unusedTopLanes k < 4 := by
  unfold unusedTopLanes carry4Count
  omega

theorem carry4Count_decomp {k : Nat} (hk : 0 < k) :
    let q := (k - 1) / 4
    let r := k - 4 * q
    1 ≤ r ∧ r ≤ 4 ∧ k = 4 * q + r ∧ carry4Count k = q + 1 := by
  unfold carry4Count
  omega

/-! ## 2. Exact Xilinx 7-Series Kintex-7 `CARRY4` Primitive Semantics (UG474) -/

/-- Convert a Boolean logic level to `{0, 1}`. -/
def boolNat (b : Bool) : Nat :=
  if b then 1 else 0

theorem boolNat_false : boolNat false = 0 := rfl

theorem boolNat_true : boolNat true = 1 := rfl

theorem boolNat_le_one (b : Bool) : boolNat b ≤ 1 := by
  cases b <;> decide

theorem boolNat_lt_two (b : Bool) : boolNat b < 2 := by
  cases b <;> decide

theorem boolNat_eq_zero_iff (b : Bool) : boolNat b = 0 ↔ b = false := by
  cases b <;> simp [boolNat]

theorem boolNat_eq_one_iff (b : Bool) : boolNat b = 1 ↔ b = true := by
  cases b <;> simp [boolNat]

/-- Extract bit `i` (0-indexed from LSB) of natural number `x`. -/
def bitAt (x i : Nat) : Bool :=
  (x / 2 ^ i) % 2 == 1

theorem boolNat_bitAt (x i : Nat) : boolNat (bitAt x i) = (x / 2 ^ i) % 2 := by
  unfold bitAt boolNat
  have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : (x / 2 ^ i) % 2 = 1
  · simp [h]
  · have h0 : (x / 2 ^ i) % 2 = 0 := by omega
    simp [h0]

theorem bitAt_zero (x : Nat) : boolNat (bitAt x 0) = x % 2 := by
  rw [boolNat_bitAt]
  simp

theorem bitAt_mod_pow2 (x k i : Nat) (hi : i < k) :
    bitAt (x % 2 ^ k) i = bitAt x i := by
  unfold bitAt
  have hsub : k = i + (k - i) := by omega
  have hdiv : (x % 2 ^ k) / 2 ^ i = (x / 2 ^ i) % 2 ^ (k - i) := by
    have hk : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [Nat.mul_comm, ← Nat.pow_add, ← hsub]
    rw [hk, Nat.mod_mul_left_div_self]
  rw [hdiv]
  have h1 : k - i = (k - i - 1) + 1 := by omega
  have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
    calc
      2 ^ (k - i) = 2 ^ ((k - i - 1) + 1) := congrArg (2 ^ ·) h1
      _ = 2 ^ (k - i - 1) * 2 := Nat.pow_succ 2 (k - i - 1)
      _ = 2 * 2 ^ (k - i - 1) := Nat.mul_comm _ _
  rw [h2, Nat.mod_mul_right_mod]

/-- Single `XORCY` sum gate inside a `CARRY4` lane. -/
def xorcy (s cin : Bool) : Bool :=
  xor s cin

/-- Single `MUXCY` carry multiplexer inside a `CARRY4` lane. -/
def muxcy (s di cin : Bool) : Bool :=
  if s then cin else di

/-- Fundamental 1-bit full-adder identity for a `CARRY4` lane wired as
    `S = A ⊕ B`, `DI = A`. -/
theorem carry4_lane_full_adder (a b cin : Bool) :
    boolNat (xorcy (xor a b) cin) + 2 * boolNat (muxcy (xor a b) a cin) =
      boolNat a + boolNat b + boolNat cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Equivalent `DI = B` wiring yields the identical `MUXCY` carry-out. -/
theorem muxcy_di_symm (a b cin : Bool) :
    muxcy (xor a b) b cin = muxcy (xor a b) a cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Output pins `O[3:0]` and `CO[3:0]` of one Kintex-7 `CARRY4` primitive. -/
structure Carry4Out where
  o0 : Bool
  o1 : Bool
  o2 : Bool
  o3 : Bool
  co0 : Bool
  co1 : Bool
  co2 : Bool
  co3 : Bool
  deriving Repr, DecidableEq

/-- Exact pin-level evaluation of one Xilinx 7-Series `CARRY4` primitive.
    When `useCyinit = true` (bottom slice), carry-in is `cyinit`;
    when `useCyinit = false` (cascaded upper slice), carry-in is `ci`. -/
def evalCarry4
    (s0 s1 s2 s3 di0 di1 di2 di3 ci cyinit : Bool) (useCyinit : Bool) : Carry4Out :=
  let c0 := if useCyinit then cyinit else ci
  let o0 := xorcy s0 c0
  let co0 := muxcy s0 di0 c0
  let o1 := xorcy s1 co0
  let co1 := muxcy s1 di1 co0
  let o2 := xorcy s2 co1
  let co2 := muxcy s2 di2 co1
  let o3 := xorcy s3 co2
  let co3 := muxcy s3 di3 co2
  { o0, o1, o2, o3, co0, co1, co2, co3 }

/-- Wire one Kintex-7 `CARRY4` slice for 4-bit addition of `a` and `b`
    at bit offset `0` with LUT6 propagate `S[i] = A[i] ⊕ B[i]` and generate `DI[i] = A[i]`. -/
def evalCarry4AddSlice (a b : Nat) (ci cyinit : Bool) (useCyinit : Bool) : Carry4Out :=
  let a0 := bitAt a 0; let b0 := bitAt b 0
  let a1 := bitAt a 1; let b1 := bitAt b 1
  let a2 := bitAt a 2; let b2 := bitAt b 2
  let a3 := bitAt a 3; let b3 := bitAt b 3
  evalCarry4
    (xor a0 b0) (xor a1 b1) (xor a2 b2) (xor a3 b3)
    a0 a1 a2 a3
    ci cyinit useCyinit

/-- Unsigned value of the low `r` (`r ≤ 4`) sum output pins `O[r-1:0]` of a `CARRY4`. -/
def sliceLowSum (r : Nat) (out : Carry4Out) : Nat :=
  match r with
  | 0 => 0
  | 1 => boolNat out.o0
  | 2 => boolNat out.o0 + 2 * boolNat out.o1
  | 3 => boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2
  | _ => boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 + 8 * boolNat out.o3

/-- Carry-out tap `CO[r-1]` for a `CARRY4` slice with `r` active lanes (`r ≤ 4`). -/
def sliceCarryTap (r : Nat) (cin : Bool) (out : Carry4Out) : Bool :=
  match r with
  | 0 => cin
  | 1 => out.co0
  | 2 => out.co1
  | 3 => out.co2
  | _ => out.co3

/-- Helper: decompose `x % 2^r` for `r ∈ {1, 2, 3, 4}` into `bitAt x 0..r-1`. -/
private theorem mod2_eq_bit0 (x : Nat) :
    x % 2 = boolNat (bitAt x 0) := by
  rw [bitAt_zero]

private theorem mod4_eq_bits (x : Nat) :
    x % 4 = boolNat (bitAt x 0) + 2 * boolNat (bitAt x 1) := by
  rw [boolNat_bitAt, boolNat_bitAt]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  omega

private theorem mod8_eq_bits (x : Nat) :
    x % 8 = boolNat (bitAt x 0) + 2 * boolNat (bitAt x 1) + 4 * boolNat (bitAt x 2) := by
  rw [boolNat_bitAt, boolNat_bitAt, boolNat_bitAt]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  have h4 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h4]
  omega

private theorem mod16_eq_bits (x : Nat) :
    x % 16 =
      boolNat (bitAt x 0) + 2 * boolNat (bitAt x 1) +
        4 * boolNat (bitAt x 2) + 8 * boolNat (bitAt x 3) := by
  rw [boolNat_bitAt, boolNat_bitAt, boolNat_bitAt, boolNat_bitAt]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  have h4 : (2 : Nat) ^ 2 = 4 := rfl
  have h8 : (2 : Nat) ^ 3 = 8 := rfl
  rw [h4, h8]
  omega

/-- Upper-bound on `sliceLowSum r out` for `r ≤ 4`. -/
theorem sliceLowSum_lt (r : Nat) (hr : r ≤ 4) (out : Carry4Out) :
    sliceLowSum r out < 2 ^ r := by
  have h0 := boolNat_lt_two out.o0
  have h1 := boolNat_lt_two out.o1
  have h2 := boolNat_lt_two out.o2
  have h3 := boolNat_lt_two out.o3
  match r with
  | 0 => simp [sliceLowSum]
  | 1 => simp [sliceLowSum]; omega
  | 2 => simp [sliceLowSum]; omega
  | 3 => simp [sliceLowSum]; omega
  | 4 => simp [sliceLowSum]; omega
  | _ + 5 => omega

/-- Exact arithmetic identity for a single `CARRY4` slice with `r ≤ 4` active lanes. -/
theorem evalCarry4AddSlice_partial_exact
    (r : Nat) (hr : r ≤ 4) (a b : Nat) (ci cyinit : Bool) (useCyinit : Bool) :
    let cin := if useCyinit then cyinit else ci
    let out := evalCarry4AddSlice a b ci cyinit useCyinit
    sliceLowSum r out + 2 ^ r * boolNat (sliceCarryTap r cin out) =
      a % 2 ^ r + b % 2 ^ r + boolNat cin := by
  intro cin out
  have hfa0 := carry4_lane_full_adder (bitAt a 0) (bitAt b 0) (if useCyinit then cyinit else ci)
  have hfa1 := carry4_lane_full_adder (bitAt a 1) (bitAt b 1)
    (muxcy (xor (bitAt a 0) (bitAt b 0)) (bitAt a 0) (if useCyinit then cyinit else ci))
  have hfa2 := carry4_lane_full_adder (bitAt a 2) (bitAt b 2)
    (muxcy (xor (bitAt a 1) (bitAt b 1)) (bitAt a 1)
      (muxcy (xor (bitAt a 0) (bitAt b 0)) (bitAt a 0) (if useCyinit then cyinit else ci)))
  have hfa3 := carry4_lane_full_adder (bitAt a 3) (bitAt b 3)
    (muxcy (xor (bitAt a 2) (bitAt b 2)) (bitAt a 2)
      (muxcy (xor (bitAt a 1) (bitAt b 1)) (bitAt a 1)
        (muxcy (xor (bitAt a 0) (bitAt b 0)) (bitAt a 0) (if useCyinit then cyinit else ci))))
  match r with
  | 0 =>
    simp [sliceLowSum, sliceCarryTap, Nat.mod_one]
  | 1 =>
    simp only [out, cin, evalCarry4AddSlice, evalCarry4, sliceLowSum, sliceCarryTap, Nat.pow_one]
    rw [mod2_eq_bit0 a, mod2_eq_bit0 b]
    exact hfa0
  | 2 =>
    simp only [out, cin, evalCarry4AddSlice, evalCarry4, sliceLowSum, sliceCarryTap]
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h4, mod4_eq_bits a, mod4_eq_bits b]
    omega
  | 3 =>
    simp only [out, cin, evalCarry4AddSlice, evalCarry4, sliceLowSum, sliceCarryTap]
    have h8 : (2 : Nat) ^ 3 = 8 := rfl
    rw [h8, mod8_eq_bits a, mod8_eq_bits b]
    omega
  | 4 =>
    simp only [out, cin, evalCarry4AddSlice, evalCarry4, sliceLowSum, sliceCarryTap]
    have h16 : (2 : Nat) ^ 4 = 16 := rfl
    rw [h16, mod16_eq_bits a, mod16_eq_bits b]
    omega
  | _ + 5 => omega

/-- Full 4-lane `CARRY4` exact addition theorem (`r = 4`). -/
theorem evalCarry4AddSlice_full_exact
    (a b : Nat) (ci cyinit : Bool) (useCyinit : Bool) :
    let cin := if useCyinit then cyinit else ci
    let out := evalCarry4AddSlice a b ci cyinit useCyinit
    sliceLowSum 4 out + 16 * boolNat out.co3 =
      a % 16 + b % 16 + boolNat cin := by
  exact evalCarry4AddSlice_partial_exact 4 (by decide) a b ci cyinit useCyinit

/-- Unused upper lanes (`r..3`) in a partially populated top `CARRY4` slice cannot affect
    either the active sum outputs `O[r-1:0]` or the carry-out tap `CO[r-1]`. -/
theorem evalCarry4_upper_lane_isolation
    (r : Nat) (hr : r ≤ 4)
    (s0 s1 s2 s3 s0' s1' s2' s3' di0 di1 di2 di3 di0' di1' di2' di3' ci cyinit : Bool)
    (useCyinit : Bool)
    (h0 : 1 ≤ r → s0 = s0' ∧ di0 = di0')
    (h1 : 2 ≤ r → s1 = s1' ∧ di1 = di1')
    (h2 : 3 ≤ r → s2 = s2' ∧ di2 = di2')
    (h3 : 4 ≤ r → s3 = s3' ∧ di3 = di3') :
    let cin := if useCyinit then cyinit else ci
    let out1 := evalCarry4 s0 s1 s2 s3 di0 di1 di2 di3 ci cyinit useCyinit
    let out2 := evalCarry4 s0' s1' s2' s3' di0' di1' di2' di3' ci cyinit useCyinit
    sliceLowSum r out1 = sliceLowSum r out2 ∧
      sliceCarryTap r cin out1 = sliceCarryTap r cin out2 := by
  match r with
  | 0 =>
    simp [sliceLowSum, sliceCarryTap]
  | 1 =>
    obtain ⟨hs0, hdi0⟩ := h0 (by decide)
    subst hs0; subst hdi0
    simp [evalCarry4, sliceLowSum, sliceCarryTap]
  | 2 =>
    obtain ⟨hs0, hdi0⟩ := h0 (by decide)
    obtain ⟨hs1, hdi1⟩ := h1 (by decide)
    subst hs0; subst hdi0; subst hs1; subst hdi1
    simp [evalCarry4, sliceLowSum, sliceCarryTap]
  | 3 =>
    obtain ⟨hs0, hdi0⟩ := h0 (by decide)
    obtain ⟨hs1, hdi1⟩ := h1 (by decide)
    obtain ⟨hs2, hdi2⟩ := h2 (by decide)
    subst hs0; subst hdi0; subst hs1; subst hdi1; subst hs2; subst hdi2
    simp [evalCarry4, sliceLowSum, sliceCarryTap]
  | 4 =>
    obtain ⟨hs0, hdi0⟩ := h0 (by decide)
    obtain ⟨hs1, hdi1⟩ := h1 (by decide)
    obtain ⟨hs2, hdi2⟩ := h2 (by decide)
    obtain ⟨hs3, hdi3⟩ := h3 (by decide)
    subst hs0; subst hdi0; subst hs1; subst hdi1; subst hs2; subst hdi2; subst hs3; subst hdi3
    simp [evalCarry4, sliceLowSum, sliceCarryTap]
  | _ + 5 => omega

/-! ## 3. Multi-Slice Cascaded `CARRY4` Chain & `ceil(k / 4)` Synthesis -/

/-- Cascade `n` full Kintex-7 `CARRY4` slices (`4 * n` bits total).
    Slice `0` is driven via `CYINIT = cyinit`; every subsequent slice `j + 1`
    is driven via `CI = CO[3]` of slice `j` (`useCyinit = false`). -/
def carry4Chain : Nat → Nat → Nat → Bool → Nat × Bool
  | 0, _, _, cyinit => (0, cyinit)
  | n + 1, a, b, cyinit =>
    let (lowSum, midCarry) := carry4Chain n a b cyinit
    let shift := 2 ^ (4 * n)
    let isFirst := n == 0
    let out := evalCarry4AddSlice (a / shift) (b / shift) midCarry cyinit isFirst
    (lowSum + shift * sliceLowSum 4 out, out.co3)

/-- Helper: splitting `x % 2 ^ (m + d)` into low `m` bits and high `d` bits. -/
private theorem mod_pow2_add (x m d : Nat) :
    x % 2 ^ (m + d) = x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2 ^ d) := by
  rw [Nat.pow_add, Nat.mod_mul]

/-- Helper: combining a low `shift`-bounded value and a high `base`-bounded digit. -/
private theorem radix_combine_lt (low hi shift base : Nat)
    (hLow : low < shift) (hHi : hi < base) :
    low + shift * hi < shift * base := by
  have h1 : low + shift * hi < shift * (hi + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2 : shift * (hi + 1) ≤ shift * base :=
    Nat.mul_le_mul_left shift hHi
  omega

/-- Exactness and range bound of an `n`-slice cascaded `CARRY4` chain (`4 * n` bits). -/
theorem carry4Chain_exact (n a b : Nat) (cyinit : Bool) :
    let res := carry4Chain n a b cyinit
    res.1 < 2 ^ (4 * n) ∧
      res.1 + 2 ^ (4 * n) * boolNat res.2 =
        a % 2 ^ (4 * n) + b % 2 ^ (4 * n) + boolNat cyinit := by
  induction n with
  | zero =>
    simp [carry4Chain, Nat.mod_one]
  | succ m ih =>
    rcases ih with ⟨hLowLt, hLowEq⟩
    simp only [carry4Chain]
    have hCin : (if (m == 0) then cyinit else (carry4Chain m a b cyinit).2) =
        (carry4Chain m a b cyinit).2 := by
      cases m with
      | zero => simp [carry4Chain]
      | succ _ => simp
    have hSliceEq := evalCarry4AddSlice_full_exact
      (a / 2 ^ (4 * m)) (b / 2 ^ (4 * m)) (carry4Chain m a b cyinit).2 cyinit (m == 0)
    dsimp only at hSliceEq
    rw [hCin] at hSliceEq
    have hSliceLt :
        sliceLowSum 4
          (evalCarry4AddSlice (a / 2 ^ (4 * m)) (b / 2 ^ (4 * m))
            (carry4Chain m a b cyinit).2 cyinit (m == 0)) < 16 :=
      sliceLowSum_lt 4 (by decide) _
    have hPow : 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 := by
      have h1 : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [h1, Nat.pow_add]
    have hModA :
        a % 2 ^ (4 * (m + 1)) = a % 2 ^ (4 * m) + 2 ^ (4 * m) * ((a / 2 ^ (4 * m)) % 16) := by
      have h1 : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [h1]
      exact mod_pow2_add a (4 * m) 4
    have hModB :
        b % 2 ^ (4 * (m + 1)) = b % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b / 2 ^ (4 * m)) % 16) := by
      have h1 : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [h1]
      exact mod_pow2_add b (4 * m) 4
    constructor
    · rw [hPow]
      exact radix_combine_lt _ _ _ _ hLowLt hSliceLt
    · rw [hModA, hModB, hPow]
      have hMul := congrArg (2 ^ (4 * m) * ·) hSliceEq
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hMul
      have hAssoc :
          2 ^ (4 * m) * (16 * boolNat
            (evalCarry4AddSlice (a / 2 ^ (4 * m)) (b / 2 ^ (4 * m))
              (carry4Chain m a b cyinit).2 cyinit (m == 0)).co3) =
          2 ^ (4 * m) * 16 * boolNat
            (evalCarry4AddSlice (a / 2 ^ (4 * m)) (b / 2 ^ (4 * m))
              (carry4Chain m a b cyinit).2 cyinit (m == 0)).co3 :=
        (Nat.mul_assoc _ _ _).symm
      omega

/-- Exact `k`-bit adder synthesized onto `ceil(k / 4)` Kintex-7 `CARRY4` slices:
    - For `k = 0`: `0` slices.
    - For `k > 0`: `q = (k - 1) / 4` full lower slices cascaded via `CI/CO[3]` plus
      `1` top slice using the low `r = k - 4 * q ∈ {1, 2, 3, 4}` lanes and tapping `CO[r-1]`. -/
def synthCarry4Add (k a b : Nat) (cyinit : Bool) : Nat × Bool :=
  if k == 0 then
    (0, cyinit)
  else
    let q := (k - 1) / 4
    let r := k - 4 * q
    let (lowSum, midCarry) := carry4Chain q a b cyinit
    let shift := 2 ^ (4 * q)
    let isFirst := q == 0
    let topOut := evalCarry4AddSlice (a / shift) (b / shift) midCarry cyinit isFirst
    let sum := lowSum + shift * sliceLowSum r topOut
    let cout := sliceCarryTap r midCarry topOut
    (sum, cout)

/-- Exact count of `CARRY4` primitives instantiated by `synthCarry4Add k`. -/
def synthCarry4SliceCount (k : Nat) : Nat :=
  if k == 0 then 0 else (k - 1) / 4 + 1

/-- `synthCarry4Add k` instantiates strictly `ceil(k / 4)` `CARRY4` primitives. -/
theorem synthCarry4SliceCount_eq_ceil (k : Nat) :
    synthCarry4SliceCount k = carry4Count k := by
  unfold synthCarry4SliceCount carry4Count
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    omega

/-- Fundamental Bit-Exact `k`-bit `CARRY4` Synthesis Theorem:
    For every bit-width `k`, operands `a, b : Nat`, and initial carry `cyinit : Bool`,
    the `ceil(k / 4)`-slice Kintex-7 `CARRY4` adder produces `(sum, cout)` satisfying
    `sum < 2 ^ k` (so `sum ∈ int[0..=2^k - 1]`) and
    `sum + 2 ^ k * boolNat cout = a % 2 ^ k + b % 2 ^ k + boolNat cyinit`. -/
theorem synthCarry4Add_exact (k a b : Nat) (cyinit : Bool) :
    let res := synthCarry4Add k a b cyinit
    InUnsignedRange k res.1 ∧
      res.1 + 2 ^ k * boolNat res.2 =
        a % 2 ^ k + b % 2 ^ k + boolNat cyinit := by
  dsimp only
  rw [inUnsignedRange_iff_lt]
  cases k with
  | zero =>
    simp [synthCarry4Add, Nat.mod_one]
  | succ m =>
    have hk : 0 < m + 1 := Nat.succ_pos m
    have hdecomp := carry4Count_decomp hk
    simp only [synthCarry4Add, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    have hr4 : m + 1 - 4 * ((m + 1 - 1) / 4) ≤ 4 := hdecomp.2.1
    have hkr : m + 1 = 4 * ((m + 1 - 1) / 4) + (m + 1 - 4 * ((m + 1 - 1) / 4)) := hdecomp.2.2.1
    have hChain := carry4Chain_exact ((m + 1 - 1) / 4) a b cyinit
    rcases hChain with ⟨hLowLt, hLowEq⟩
    have hCin :
        (if ((m + 1 - 1) / 4 == 0) then cyinit else (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2) =
          (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2 := by
      cases hq : (m + 1 - 1) / 4 with
      | zero => simp [carry4Chain]
      | succ _ => simp
    have hTopEq := evalCarry4AddSlice_partial_exact
      (m + 1 - 4 * ((m + 1 - 1) / 4)) hr4
      (a / 2 ^ (4 * ((m + 1 - 1) / 4))) (b / 2 ^ (4 * ((m + 1 - 1) / 4)))
      (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2 cyinit ((m + 1 - 1) / 4 == 0)
    dsimp only at hTopEq
    rw [hCin] at hTopEq
    have hTopLt :
        sliceLowSum (m + 1 - 4 * ((m + 1 - 1) / 4))
          (evalCarry4AddSlice (a / 2 ^ (4 * ((m + 1 - 1) / 4))) (b / 2 ^ (4 * ((m + 1 - 1) / 4)))
            (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2 cyinit ((m + 1 - 1) / 4 == 0)) <
        2 ^ (m + 1 - 4 * ((m + 1 - 1) / 4)) :=
      sliceLowSum_lt _ hr4 _
    have hPow :
        2 ^ (m + 1) =
          2 ^ (4 * ((m + 1 - 1) / 4)) * 2 ^ (m + 1 - 4 * ((m + 1 - 1) / 4)) := by
      conv => lhs; rw [hkr]
      rw [Nat.pow_add]
    have hModA :
        a % 2 ^ (m + 1) =
          a % 2 ^ (4 * ((m + 1 - 1) / 4)) +
            2 ^ (4 * ((m + 1 - 1) / 4)) *
              ((a / 2 ^ (4 * ((m + 1 - 1) / 4))) % 2 ^ (m + 1 - 4 * ((m + 1 - 1) / 4))) := by
      conv => lhs; rw [hkr]
      exact mod_pow2_add a (4 * ((m + 1 - 1) / 4)) (m + 1 - 4 * ((m + 1 - 1) / 4))
    have hModB :
        b % 2 ^ (m + 1) =
          b % 2 ^ (4 * ((m + 1 - 1) / 4)) +
            2 ^ (4 * ((m + 1 - 1) / 4)) *
              ((b / 2 ^ (4 * ((m + 1 - 1) / 4))) % 2 ^ (m + 1 - 4 * ((m + 1 - 1) / 4))) := by
      conv => lhs; rw [hkr]
      exact mod_pow2_add b (4 * ((m + 1 - 1) / 4)) (m + 1 - 4 * ((m + 1 - 1) / 4))
    constructor
    · rw [hPow]
      exact radix_combine_lt _ _ _ _ hLowLt hTopLt
    · rw [hModA, hModB, hPow]
      have hMul := congrArg (2 ^ (4 * ((m + 1 - 1) / 4)) * ·) hTopEq
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hMul
      have hAssoc :
          2 ^ (4 * ((m + 1 - 1) / 4)) *
            (2 ^ (m + 1 - 4 * ((m + 1 - 1) / 4)) *
              boolNat (sliceCarryTap (m + 1 - 4 * ((m + 1 - 1) / 4))
                (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2
                (evalCarry4AddSlice (a / 2 ^ (4 * ((m + 1 - 1) / 4)))
                  (b / 2 ^ (4 * ((m + 1 - 1) / 4)))
                  (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2 cyinit
                  ((m + 1 - 1) / 4 == 0)))) =
          2 ^ (4 * ((m + 1 - 1) / 4)) * 2 ^ (m + 1 - 4 * ((m + 1 - 1) / 4)) *
            boolNat (sliceCarryTap (m + 1 - 4 * ((m + 1 - 1) / 4))
              (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2
              (evalCarry4AddSlice (a / 2 ^ (4 * ((m + 1 - 1) / 4)))
                (b / 2 ^ (4 * ((m + 1 - 1) / 4)))
                (carry4Chain ((m + 1 - 1) / 4) a b cyinit).2 cyinit
                ((m + 1 - 1) / 4 == 0))) :=
        (Nat.mul_assoc _ _ _).symm
      omega

/-! ## 4. Modular & Non-Overflowing Addition Soundness on `int[0..=2^k - 1]` -/

/-- Exact modular addition: for any `a, b ∈ int[0..=2^k - 1]`, the `k`-bit
    `CARRY4` sum output equals `(a + b) % 2^k` and the carry-out equals `(a + b) / 2^k`. -/
theorem synthCarry4Add_mod_exact
    (k a b : Nat) (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) :
    (synthCarry4Add k a b false).1 = (a + b) % 2 ^ k ∧
      boolNat (synthCarry4Add k a b false).2 = (a + b) / 2 ^ k := by
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  have hExact := synthCarry4Add_exact k a b false
  rcases hExact with ⟨hSumRange, hEq⟩
  have hSumLt : (synthCarry4Add k a b false).1 < 2 ^ k :=
    (inUnsignedRange_iff_lt k _).mp hSumRange
  rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt, boolNat_false, Nat.add_zero] at hEq
  have hMod : (a + b) % 2 ^ k = (synthCarry4Add k a b false).1 := by
    rw [← hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSumLt]
  have hDiv : (a + b) / 2 ^ k = boolNat (synthCarry4Add k a b false).2 := by
    have hp := pow2_pos k
    rw [← hEq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hSumLt, Nat.zero_add]
  exact ⟨hMod.symm, hDiv.symm⟩

/-- Exact overflow biconditional: carry-out `CO[r-1]` is asserted if and only if
    `a + b ≥ 2 ^ k` (overflows `int[0..=2^k - 1]`). -/
theorem synthCarry4Add_overflow_iff
    (k a b : Nat) (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) :
    (synthCarry4Add k a b false).2 = true ↔ 2 ^ k ≤ a + b := by
  have hExact := synthCarry4Add_exact k a b false
  rcases hExact with ⟨hSumRange, hEq⟩
  have hSumLt : (synthCarry4Add k a b false).1 < 2 ^ k :=
    (inUnsignedRange_iff_lt k _).mp hSumRange
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt, boolNat_false, Nat.add_zero] at hEq
  cases hc : (synthCarry4Add k a b false).2 with
  | false =>
    rw [hc, boolNat_false, Nat.mul_zero, Nat.add_zero] at hEq
    constructor
    · intro h; cases h
    · intro hGe; omega
  | true =>
    rw [hc, boolNat_true, Nat.mul_one] at hEq
    constructor
    · intro _; omega
    · intro _; rfl

/-- Exact non-overflowing integer addition: whenever `a, b ∈ int[0..=2^k - 1]` and
    `a + b ∈ int[0..=2^k - 1]` (no overflow), the `ceil(k / 4)`-slice `CARRY4`
    adder computes exact mathematical integer addition `a + b` with `cout = false`. -/
theorem synthCarry4Add_no_overflow
    (k a b : Nat)
    (ha : InUnsignedRange k a) (hb : InUnsignedRange k b)
    (hNoOv : InUnsignedRange k (a + b)) :
    (synthCarry4Add k a b false).1 = a + b ∧
      (synthCarry4Add k a b false).2 = false := by
  have hSumLt : a + b < 2 ^ k := (inUnsignedRange_iff_lt k (a + b)).mp hNoOv
  have hMod := synthCarry4Add_mod_exact k a b ha hb
  have hOv := synthCarry4Add_overflow_iff k a b ha hb
  constructor
  · rw [hMod.1, Nat.mod_eq_of_lt hSumLt]
  · cases hc : (synthCarry4Add k a b false).2 with
    | false => rfl
    | true =>
      have hGe : 2 ^ k ≤ a + b := hOv.mp hc
      omega

/-- Exact `(k + 1)`-bit lossless reconstruction: combining the `k`-bit sum with the
    top `CARRY4` carry-out tap yields the exact mathematical sum `a + b` in
    `int[0..=2^(k+1) - 1]` for all `a, b ∈ int[0..=2^k - 1]`. -/
theorem synthCarry4Add_widened_exact
    (k a b : Nat) (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) :
    let res := synthCarry4Add k a b false
    res.1 + 2 ^ k * boolNat res.2 = a + b ∧
      InUnsignedRange (k + 1) (res.1 + 2 ^ k * boolNat res.2) := by
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  have hExact := synthCarry4Add_exact k a b false
  rcases hExact with ⟨_, hEq⟩
  rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt, boolNat_false, Nat.add_zero] at hEq
  constructor
  · exact hEq
  · rw [hEq, inUnsignedRange_iff_lt, Nat.pow_succ]
    omega

/-! ## 5. Uniform `ceil(k / 4)`-Slice Chain Equivalence (Zero-Extended Operands) -/

/-- When `a, b ∈ int[0..=2^k - 1]` are zero-extended into the full `4 * ceil(k / 4)`-bit
    uniform `CARRY4` chain (all unused upper lanes receive `0`), its low `k` bits match
    exact modular addition `(a + b) % 2^k`. -/
theorem uniformCarry4Chain_matches_mod
    (k a b : Nat) (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) :
    (carry4Chain (carry4Count k) a b false).1 % 2 ^ k = (a + b) % 2 ^ k := by
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  have hCap : k ≤ 4 * carry4Count k := carry4Count_capacity k
  have hPowLe : 2 ^ k ≤ 2 ^ (4 * carry4Count k) := Nat.pow_le_pow_right (by decide) hCap
  have haCap : a < 2 ^ (4 * carry4Count k) := Nat.lt_of_lt_of_le haLt hPowLe
  have hbCap : b < 2 ^ (4 * carry4Count k) := Nat.lt_of_lt_of_le hbLt hPowLe
  have hChain := carry4Chain_exact (carry4Count k) a b false
  rcases hChain with ⟨_, hEq⟩
  rw [Nat.mod_eq_of_lt haCap, Nat.mod_eq_of_lt hbCap, boolNat_false, Nat.add_zero] at hEq
  have hDiv : 2 ^ (4 * carry4Count k) = 2 ^ k * 2 ^ (4 * carry4Count k - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [← hEq, hDiv, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Under non-overflowing addition (`a + b ∈ int[0..=2^k - 1]`), the unmasked
    `4 * ceil(k / 4)`-bit uniform `CARRY4` chain directly outputs `a + b` with
    top carry-out `false` (no trailing bit-mask required). -/
theorem uniformCarry4Chain_no_overflow_unmasked
    (k a b : Nat)
    (ha : InUnsignedRange k a) (hb : InUnsignedRange k b)
    (hNoOv : InUnsignedRange k (a + b)) :
    carry4Chain (carry4Count k) a b false = (a + b, false) := by
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  have hSumLt : a + b < 2 ^ k := (inUnsignedRange_iff_lt k (a + b)).mp hNoOv
  have hCap : k ≤ 4 * carry4Count k := carry4Count_capacity k
  have hPowLe : 2 ^ k ≤ 2 ^ (4 * carry4Count k) := Nat.pow_le_pow_right (by decide) hCap
  have haCap : a < 2 ^ (4 * carry4Count k) := Nat.lt_of_lt_of_le haLt hPowLe
  have hbCap : b < 2 ^ (4 * carry4Count k) := Nat.lt_of_lt_of_le hbLt hPowLe
  have hSumCap : a + b < 2 ^ (4 * carry4Count k) := Nat.lt_of_lt_of_le hSumLt hPowLe
  have hChain := carry4Chain_exact (carry4Count k) a b false
  rcases hChain with ⟨_, hEq⟩
  rw [Nat.mod_eq_of_lt haCap, Nat.mod_eq_of_lt hbCap, boolNat_false, Nat.add_zero] at hEq
  cases hRes : carry4Chain (carry4Count k) a b false with
  | mk s c =>
    rw [hRes] at hEq
    dsimp only at hEq
    cases c with
    | false =>
      rw [boolNat_false, Nat.mul_zero, Nat.add_zero] at hEq
      simp [hEq]
    | true =>
      rw [boolNat_true, Nat.mul_one] at hEq
      omega

/-! ## 6. Exact Two's-Complement Subtraction via `CYINIT = true` -/

/-- Exact `k`-bit subtraction on `ceil(k / 4)` `CARRY4` slices using `CYINIT = true`
    and `k`-bit bitwise complement `(2 ^ k - 1) - b`. -/
def synthCarry4Sub (k a b : Nat) : Nat × Bool :=
  synthCarry4Add k a ((2 ^ k - 1) - b) true

/-- Non-underflowing subtraction (`b ≤ a`): `synthCarry4Sub k a b = (a - b, true)`. -/
theorem synthCarry4Sub_exact_ge
    (k a b : Nat)
    (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) (hge : b ≤ a) :
    synthCarry4Sub k a b = (a - b, true) := by
  unfold synthCarry4Sub
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  have hInvLt : (2 ^ k - 1) - b < 2 ^ k := by omega
  have hExact := synthCarry4Add_exact k a ((2 ^ k - 1) - b) true
  rcases hExact with ⟨hSumRange, hEq⟩
  have hSumLt : (synthCarry4Add k a ((2 ^ k - 1) - b) true).1 < 2 ^ k :=
    (inUnsignedRange_iff_lt k _).mp hSumRange
  rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hInvLt, boolNat_true] at hEq
  cases hRes : synthCarry4Add k a ((2 ^ k - 1) - b) true with
  | mk s c =>
    rw [hRes] at hEq hSumLt
    dsimp only at hEq hSumLt
    cases c with
    | false =>
      rw [boolNat_false, Nat.mul_zero, Nat.add_zero] at hEq
      omega
    | true =>
      rw [boolNat_true, Nat.mul_one] at hEq
      have hs : s = a - b := by omega
      simp [hs]

/-- Underflowing subtraction (`a < b`): `cout = false` (borrow) and `sum = a + 2^k - b`. -/
theorem synthCarry4Sub_exact_lt
    (k a b : Nat)
    (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) (hlt : a < b) :
    synthCarry4Sub k a b = (a + 2 ^ k - b, false) := by
  unfold synthCarry4Sub
  have haLt : a < 2 ^ k := (inUnsignedRange_iff_lt k a).mp ha
  have hbLt : b < 2 ^ k := (inUnsignedRange_iff_lt k b).mp hb
  have hInvLt : (2 ^ k - 1) - b < 2 ^ k := by omega
  have hExact := synthCarry4Add_exact k a ((2 ^ k - 1) - b) true
  rcases hExact with ⟨hSumRange, hEq⟩
  have hSumLt : (synthCarry4Add k a ((2 ^ k - 1) - b) true).1 < 2 ^ k :=
    (inUnsignedRange_iff_lt k _).mp hSumRange
  rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hInvLt, boolNat_true] at hEq
  cases hRes : synthCarry4Add k a ((2 ^ k - 1) - b) true with
  | mk s c =>
    rw [hRes] at hEq hSumLt
    dsimp only at hEq hSumLt
    cases c with
    | false =>
      rw [boolNat_false, Nat.mul_zero, Nat.add_zero] at hEq
      have hs : s = a + 2 ^ k - b := by omega
      simp [hs]
    | true =>
      rw [boolNat_true, Nat.mul_one] at hEq
      omega

/-! ## 7. Algebraic Laws of Synthesized `k`-bit `CARRY4` Addition -/

/-- Commutativity of synthesized `k`-bit `CARRY4` addition (both sum and carry-out). -/
theorem synthCarry4Add_comm (k a b : Nat) (cyinit : Bool) :
    synthCarry4Add k a b cyinit = synthCarry4Add k b a cyinit := by
  have h1 := synthCarry4Add_exact k a b cyinit
  have h2 := synthCarry4Add_exact k b a cyinit
  rcases h1 with ⟨hr1, heq1⟩
  rcases h2 with ⟨hr2, heq2⟩
  have hlt1 : (synthCarry4Add k a b cyinit).1 < 2 ^ k := (inUnsignedRange_iff_lt k _).mp hr1
  have hlt2 : (synthCarry4Add k b a cyinit).1 < 2 ^ k := (inUnsignedRange_iff_lt k _).mp hr2
  cases hA : synthCarry4Add k a b cyinit with
  | mk s1 c1 =>
    cases hB : synthCarry4Add k b a cyinit with
    | mk s2 c2 =>
      rw [hA] at heq1 hlt1
      rw [hB] at heq2 hlt2
      dsimp only at heq1 heq2 hlt1 hlt2
      have hEqBoth : s1 + 2 ^ k * boolNat c1 = s2 + 2 ^ k * boolNat c2 := by omega
      cases c1 <;> cases c2
      · rw [boolNat_false, Nat.mul_zero, Nat.add_zero] at hEqBoth
        simp [hEqBoth]
      · rw [boolNat_false, boolNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hEqBoth
        omega
      · rw [boolNat_false, boolNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hEqBoth
        omega
      · rw [boolNat_true, Nat.mul_one] at hEqBoth
        have hs : s1 = s2 := by omega
        simp [hs]

/-- Additive right identity `a + 0 = a` with `cout = false` on `int[0..=2^k - 1]`. -/
theorem synthCarry4Add_zero_right (k a : Nat) (ha : InUnsignedRange k a) :
    synthCarry4Add k a 0 false = (a, false) := by
  have h0 : InUnsignedRange k 0 := by
    rw [inUnsignedRange_iff_lt]
    exact pow2_pos k
  have hNoOv : InUnsignedRange k (a + 0) := by
    simpa using ha
  have h := synthCarry4Add_no_overflow k a 0 ha h0 hNoOv
  cases hRes : synthCarry4Add k a 0 false with
  | mk s c =>
    rw [hRes] at h
    simp only [Nat.add_zero] at h
    simp [h.1, h.2]

/-- Associativity of modular `k`-bit `CARRY4` addition on `int[0..=2^k - 1]`. -/
theorem synthCarry4Add_assoc_mod
    (k a b c : Nat)
    (ha : InUnsignedRange k a) (hb : InUnsignedRange k b) (hc : InUnsignedRange k c) :
    (synthCarry4Add k (synthCarry4Add k a b false).1 c false).1 =
      (synthCarry4Add k a (synthCarry4Add k b c false).1 false).1 := by
  have habRange : InUnsignedRange k (synthCarry4Add k a b false).1 :=
    (synthCarry4Add_exact k a b false).1
  have hbcRange : InUnsignedRange k (synthCarry4Add k b c false).1 :=
    (synthCarry4Add_exact k b c false).1
  have hL := (synthCarry4Add_mod_exact k (synthCarry4Add k a b false).1 c habRange hc).1
  have hR := (synthCarry4Add_mod_exact k a (synthCarry4Add k b c false).1 ha hbcRange).1
  have hab := (synthCarry4Add_mod_exact k a b ha hb).1
  have hbc := (synthCarry4Add_mod_exact k b c hb hc).1
  rw [hL, hR, hab, hbc]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-! ## 8. Concrete Width Witnesses (`k ∈ {1, 3, 4, 5, 8, 13, 32, 64}`) -/

theorem carry4Count_witnesses :
    carry4Count 1 = 1 ∧
      carry4Count 3 = 1 ∧
      carry4Count 4 = 1 ∧
      carry4Count 5 = 2 ∧
      carry4Count 8 = 2 ∧
      carry4Count 13 = 4 ∧
      carry4Count 32 = 8 ∧
      carry4Count 64 = 16 := by
  decide

theorem witness_k3_no_overflow :
    synthCarry4Add 3 2 5 false = (7, false) := by
  decide

theorem witness_k3_overflow :
    synthCarry4Add 3 5 6 false = (3, true) := by
  decide

theorem witness_k5_cross_slice_carry :
    synthCarry4Add 5 15 1 false = (16, false) := by
  decide

theorem witness_k5_overflow :
    synthCarry4Add 5 20 15 false = (3, true) := by
  decide

/-! ## 9. Master End-to-End Soundness Theorem -/

/-- Master W104 Kintex-7 `CARRY4` Width Synthesis Soundness Theorem:
    For any bit-width `k : Nat`, synthesizing `int[0..=2^k - 1]` addition onto
    `CARRY4` primitives uses exactly and minimally `ceil(k / 4)` slices, preserves
    `int[0..=2^k - 1]`, matches exact modular addition `(a + b) % 2^k`, detects
    overflow iff `a + b ≥ 2^k`, computes exact non-overflowing integer addition
    `a + b` when `a + b ≤ 2^k - 1`, and agrees with the zero-extended uniform
    `ceil(k / 4)`-slice chain. -/
theorem w104_k7_carry4_width_sound (k : Nat) :
    synthCarry4SliceCount k = carry4Count k ∧
    (∀ m : Nat, k ≤ 4 * m → carry4Count k ≤ m) ∧
    (∀ a b : Nat, InUnsignedRange k a → InUnsignedRange k b →
      InUnsignedRange k (synthCarry4Add k a b false).1 ∧
      (synthCarry4Add k a b false).1 = (a + b) % 2 ^ k ∧
      ((synthCarry4Add k a b false).2 = true ↔ 2 ^ k ≤ a + b) ∧
      (InUnsignedRange k (a + b) →
        (synthCarry4Add k a b false).1 = a + b ∧
        (synthCarry4Add k a b false).2 = false ∧
        carry4Chain (carry4Count k) a b false = (a + b, false))) := by
  refine ⟨synthCarry4SliceCount_eq_ceil k, carry4Count_minimal k, ?_⟩
  intro a b ha hb
  refine ⟨(synthCarry4Add_exact k a b false).1,
    (synthCarry4Add_mod_exact k a b ha hb).1,
    synthCarry4Add_overflow_iff k a b ha hb, ?_⟩
  intro hNoOv
  have hNo := synthCarry4Add_no_overflow k a b ha hb hNoOv
  have hUni := uniformCarry4Chain_no_overflow_unmasked k a b ha hb hNoOv
  exact ⟨hNo.1, hNo.2, hUni⟩

end W104K7Carry4WidthSound
