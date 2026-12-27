/-!
# Kintex-7 Bit-Exact Integer Range Type `int[lo..=hi]` Minimal Width & Arithmetic Soundness

Standalone zero-trust Lean 4 formalization (zero imports, zero custom axioms, zero `sorry`)
proving that bit-exact Zed integer range types `int[lo..=hi]` lower to the minimal hardware
bit-width `w = ceil(log2(hi - lo + 1))` on Xilinx 7-Series Kintex-7 `LUT6`/`CARRY4` chains
(`ceil(w / 4)` slices, `w` `LUT6` primitives) and that biased offset-binary hardware addition,
subtraction, negation, and subrange widening are overflow-free and bit-exact equivalent to
mathematical integer (`Int`) arithmetic.
-/

namespace W105Kintex7BitExactWidthSound

/-! ## 1. Bit-Exact Integer Range Types `int[lo..=hi]` & Minimal Width `ceil(log2(hi - lo + 1))` -/

/-- Closed mathematical integer range type `int[lo..=hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- A range `int[lo..=hi]` is valid (non-empty) iff `lo ≤ hi`. -/
def IntRange.Valid (r : IntRange) : Prop :=
  r.lo ≤ r.hi

/-- Membership `x ∈ int[lo..=hi]`. -/
def IntRange.Contains (r : IntRange) (x : Int) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

/-- Non-negative span `hi - lo` of a range. -/
def IntRange.span (r : IntRange) : Nat :=
  (r.hi - r.lo).toNat

/-- Cardinality `hi - lo + 1` of a valid range `int[lo..=hi]`. -/
def IntRange.card (r : IntRange) : Nat :=
  r.span + 1

/-- Every power of two is strictly positive. -/
theorem pow2_pos (w : Nat) : 0 < 2 ^ w := by
  induction w with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Monotonicity of `2 ^ w`. -/
theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    omega

/-- Strict monotonicity of `2 ^ w`. -/
theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : a + 1 ≤ b := h
  have hle := pow2_le_pow2 h1
  rw [Nat.pow_succ] at hle
  have hp := pow2_pos a
  omega

/-- Structurally recursive helper for `bitWidthNat` (reduces cleanly in the kernel). -/
def bitWidthNatAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
    if m = 0 then 0 else 1 + bitWidthNatAux fuel (m / 2)

/-- Exact number of bits needed to represent all unsigned integers `0..=m`
    (equivalently `ceil(log2(m + 1))`). -/
def bitWidthNat (m : Nat) : Nat :=
  bitWidthNatAux m m

/-- Exact integer ceiling logarithm `ceil(log2(n))` for cardinality `n`.
    Returns `0` for `n ≤ 1` (single-value or empty domain requires 0 hardware bits). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else bitWidthNat (n - 1)

/-- Minimal hardware bit-width `w = ceil(log2(hi - lo + 1))` for `int[lo..=hi]`. -/
def minimalWidth (r : IntRange) : Nat :=
  ceilLog2 r.card

theorem bitWidthNatAux_zero_right (fuel : Nat) : bitWidthNatAux fuel 0 = 0 := by
  cases fuel <;> rfl

theorem bitWidthNatAux_eq_of_ge {f1 f2 m : Nat} (h1 : m ≤ f1) (h2 : m ≤ f2) :
    bitWidthNatAux f1 m = bitWidthNatAux f2 m := by
  induction f1 generalizing f2 m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rw [bitWidthNatAux_zero_right, bitWidthNatAux_zero_right]
  | succ f1' ih =>
    by_cases hm : m = 0
    · subst hm
      rw [bitWidthNatAux_zero_right, bitWidthNatAux_zero_right]
    · cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [bitWidthNatAux, hm, ↓reduceIte]
        have h1' : m / 2 ≤ f1' := by omega
        have h2' : m / 2 ≤ f2' := by omega
        rw [ih h1' h2']

theorem bitWidthNat_zero : bitWidthNat 0 = 0 := rfl

theorem bitWidthNat_eq_succ {m : Nat} (hm : m ≠ 0) :
    bitWidthNat m = 1 + bitWidthNat (m / 2) := by
  unfold bitWidthNat
  cases m with
  | zero => contradiction
  | succ k =>
    simp only [bitWidthNatAux, Nat.succ_ne_zero, ↓reduceIte]
    have h1 : (k + 1) / 2 ≤ k := by omega
    have h2 : (k + 1) / 2 ≤ (k + 1) / 2 := Nat.le_refl _
    rw [bitWidthNatAux_eq_of_ge h1 h2]

/-- Upper capacity bound: `m < 2 ^ bitWidthNat m` (i.e. `m + 1 ≤ 2 ^ bitWidthNat m`). -/
theorem lt_pow2_bitWidthNat (m : Nat) : m < 2 ^ bitWidthNat m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [bitWidthNat_zero]
    · rw [bitWidthNat_eq_succ h0]
      have hdiv : n / 2 < n := by omega
      have hrec := ih (n / 2) hdiv
      have hpow : 2 ^ (1 + bitWidthNat (n / 2)) = 2 * 2 ^ bitWidthNat (n / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

/-- Minimality of `bitWidthNat m`: any `w` with `m < 2 ^ w` satisfies `bitWidthNat m ≤ w`. -/
theorem bitWidthNat_le_of_lt_pow2 (m w : Nat) (h : m < 2 ^ w) : bitWidthNat m ≤ w := by
  induction m using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [bitWidthNat_zero]
    · rw [bitWidthNat_eq_succ h0]
      cases w with
      | zero =>
        simp at h
        omega
      | succ w' =>
        rw [Nat.pow_succ] at h
        have hdiv : n / 2 < n := by omega
        have hlt : n / 2 < 2 ^ w' := by omega
        have hrec := ih (n / 2) hdiv w' hlt
        omega

/-- Strict lower bound for `m > 0`: `2 ^ (bitWidthNat m - 1) ≤ m`. -/
theorem pow2_pred_bitWidthNat_le {m : Nat} (hm : 0 < m) :
    2 ^ (bitWidthNat m - 1) ≤ m := by
  have hne : m ≠ 0 := by omega
  have hpos : 1 ≤ bitWidthNat m := by
    rw [bitWidthNat_eq_succ hne]
    omega
  by_cases hlt : m < 2 ^ (bitWidthNat m - 1)
  · have hle := bitWidthNat_le_of_lt_pow2 m (bitWidthNat m - 1) hlt
    omega
  · omega

/-- Monotonicity of `bitWidthNat`. -/
theorem bitWidthNat_mono {a b : Nat} (h : a ≤ b) : bitWidthNat a ≤ bitWidthNat b := by
  have hlt : a < 2 ^ bitWidthNat b := Nat.lt_of_le_of_lt h (lt_pow2_bitWidthNat b)
  exact bitWidthNat_le_of_lt_pow2 a (bitWidthNat b) hlt

/-- `ceilLog2 (m + 1) = bitWidthNat m` for all `m : Nat`. -/
theorem ceilLog2_succ (m : Nat) : ceilLog2 (m + 1) = bitWidthNat m := by
  unfold ceilLog2
  cases m with
  | zero => simp [bitWidthNat_zero]
  | succ k =>
    have hnot : ¬ (k + 1 + 1 ≤ 1) := by omega
    simp [hnot]

/-- `minimalWidth r = bitWidthNat r.span`. -/
theorem minimalWidth_eq_bitWidthNat_span (r : IntRange) :
    minimalWidth r = bitWidthNat r.span := by
  unfold minimalWidth IntRange.card
  exact ceilLog2_succ r.span

/-- Capacity specification of `ceilLog2`: `n ≤ 2 ^ ceilLog2 n` for `n ≥ 1`. -/
theorem ceilLog2_spec_upper {n : Nat} (hn : 1 ≤ n) : n ≤ 2 ^ ceilLog2 n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [ceilLog2_succ]
    have h := lt_pow2_bitWidthNat m
    omega

/-- Minimality specification of `ceilLog2`: `n ≤ 2 ^ w → ceilLog2 n ≤ w`. -/
theorem ceilLog2_spec_minimal (n w : Nat) (h : n ≤ 2 ^ w) : ceilLog2 n ≤ w := by
  cases n with
  | zero => simp [ceilLog2]
  | succ m =>
    rw [ceilLog2_succ]
    exact bitWidthNat_le_of_lt_pow2 m w (by omega)

/-- Strict tightness of `ceilLog2`: for `n ≥ 2`, `2 ^ (ceilLog2 n - 1) < n`. -/
theorem ceilLog2_strict_lower {n : Nat} (hn : 2 ≤ n) :
    2 ^ (ceilLog2 n - 1) < n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [ceilLog2_succ]
    have hm : 0 < m := by omega
    have h := pow2_pred_bitWidthNat_le hm
    omega

/-- Uniqueness of `ceilLog2`: the unique minimal `w` with `n ≤ 2 ^ w`. -/
theorem ceilLog2_unique {n w : Nat} (hn : 1 ≤ n)
    (hCap : n ≤ 2 ^ w) (hMin : ∀ w', n ≤ 2 ^ w' → w ≤ w') :
    w = ceilLog2 n := by
  have h1 : ceilLog2 n ≤ w := ceilLog2_spec_minimal n w hCap
  have h2 : w ≤ ceilLog2 n := hMin (ceilLog2 n) (ceilLog2_spec_upper hn)
  omega

/-- Minimal width theorem for any `int[lo..=hi]`:
    `w = ceil(log2(hi - lo + 1))` covers all `card` values and is minimal. -/
theorem minimalWidth_tight (r : IntRange) :
    r.card ≤ 2 ^ minimalWidth r ∧
      (∀ w : Nat, r.card ≤ 2 ^ w → minimalWidth r ≤ w) := by
  have hcard : 1 ≤ r.card := by
    unfold IntRange.card
    omega
  exact ⟨ceilLog2_spec_upper hcard, fun w hw => ceilLog2_spec_minimal r.card w hw⟩

/-- Monotonicity of `minimalWidth` under range inclusion `r1 ⊆ r2`. -/
theorem minimalWidth_mono_subrange {r1 r2 : IntRange}
    (hLo : r2.lo ≤ r1.lo) (hHi : r1.hi ≤ r2.hi) :
    minimalWidth r1 ≤ minimalWidth r2 := by
  rw [minimalWidth_eq_bitWidthNat_span, minimalWidth_eq_bitWidthNat_span]
  apply bitWidthNat_mono
  unfold IntRange.span
  omega

/-! ## 2. Biased (Offset-Binary) Bit-Exact Encoding & Decoding -/

/-- Lower a mathematical integer `x ∈ int[lo..=hi]` to an unsigned `w`-bit hardware word
    via offset-binary encoding `u = (x - lo).toNat`. -/
def encodeRange (r : IntRange) (x : Int) : Nat :=
  (x - r.lo).toNat

/-- Lift an unsigned `w`-bit hardware word `u` back to a mathematical integer `lo + u`. -/
def decodeRange (r : IntRange) (u : Nat) : Int :=
  r.lo + (u : Int)

/-- Every value `x ∈ int[lo..=hi]` encodes to `u ≤ span < 2 ^ minimalWidth r`. -/
theorem encodeRange_bounds {r : IntRange} {x : Int} (hx : r.Contains x) :
    encodeRange r x ≤ r.span ∧ encodeRange r x < 2 ^ minimalWidth r := by
  rcases hx with ⟨hlo, hhi⟩
  have hle : encodeRange r x ≤ r.span := by
    unfold encodeRange IntRange.span
    omega
  have hlt : encodeRange r x < 2 ^ minimalWidth r := by
    rw [minimalWidth_eq_bitWidthNat_span]
    exact Nat.lt_of_le_of_lt hle (lt_pow2_bitWidthNat r.span)
  exact ⟨hle, hlt⟩

/-- Exact left-inverse: `decodeRange r (encodeRange r x) = x` for all `x ∈ int[lo..=hi]`. -/
theorem decodeRange_encodeRange {r : IntRange} {x : Int} (hx : r.Contains x) :
    decodeRange r (encodeRange r x) = x := by
  rcases hx with ⟨hlo, _⟩
  unfold decodeRange encodeRange
  omega

/-- Exact right-inverse: any hardware word `u ≤ r.span` decodes inside `int[lo..=hi]`
    and re-encodes identically to `u`. -/
theorem encodeRange_decodeRange {r : IntRange} {u : Nat} (hv : r.Valid) (hu : u ≤ r.span) :
    r.Contains (decodeRange r u) ∧ encodeRange r (decodeRange r u) = u := by
  unfold IntRange.Valid at hv
  unfold IntRange.Contains decodeRange encodeRange IntRange.span at *
  constructor <;> omega

/-- Injectivity of bit-exact encoding on `int[lo..=hi]`. -/
theorem encodeRange_injective {r : IntRange} {x y : Int}
    (hx : r.Contains x) (hy : r.Contains y)
    (heq : encodeRange r x = encodeRange r y) : x = y := by
  have h1 := decodeRange_encodeRange hx
  have h2 := decodeRange_encodeRange hy
  rw [← h1, ← h2, heq]

/-- Negative control (Pigeonhole Impossibility): any bit-width `w < minimalWidth r`
    strictly loses information — two distinct values in `int[lo..=hi]` collide modulo `2 ^ w`. -/
theorem narrower_width_pigeonhole_collision {r : IntRange} {w : Nat}
    (hv : r.Valid) (hw : w < minimalWidth r) :
    ∃ x y : Int,
      r.Contains x ∧ r.Contains y ∧ x ≠ y ∧
      encodeRange r x % 2 ^ w = encodeRange r y % 2 ^ w := by
  have hnot : ¬ (r.card ≤ 2 ^ w) := by
    intro hle
    have hmin := (minimalWidth_tight r).2 w hle
    omega
  have hspan : 2 ^ w ≤ r.span := by
    unfold IntRange.card at hnot
    omega
  have hp : 0 < 2 ^ w := pow2_pos w
  refine ⟨r.lo, r.lo + ((2 ^ w : Nat) : Int), ?_, ?_, ?_, ?_⟩
  · exact ⟨Int.le_refl r.lo, hv⟩
  · unfold IntRange.Contains IntRange.Valid IntRange.span at *
    omega
  · omega
  · unfold encodeRange
    have h1 : (r.lo - r.lo).toNat = 0 := by omega
    have h2 : (r.lo + ((2 ^ w : Nat) : Int) - r.lo).toNat = 2 ^ w := by omega
    rw [h1, h2, Nat.zero_mod, Nat.mod_self]

/-! ## 3. Xilinx 7-Series Kintex-7 `LUT6` + `CARRY4` Hardware Primitives (UG474) -/

/-- Convert a Boolean hardware logic level to `{0, 1}`. -/
def boolNat (b : Bool) : Nat :=
  if b then 1 else 0

theorem boolNat_false : boolNat false = 0 := rfl
theorem boolNat_true : boolNat true = 1 := rfl

theorem boolNat_le_one (b : Bool) : boolNat b ≤ 1 := by
  cases b <;> decide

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

/-- Kintex-7 `LUT6` O6 propagate configuration for addition (`S[i] = A[i] ⊕ B[i]`)
    and two's-complement subtraction (`S[i] = A[i] ⊕ ¬B[i]`). -/
def lut6Propagate (sub : Bool) (a b : Bool) : Bool :=
  xor a (if sub then !b else b)

/-- Kintex-7 `CARRY4` `XORCY` sum gate. -/
def xorcy (s cin : Bool) : Bool :=
  xor s cin

/-- Kintex-7 `CARRY4` `MUXCY` carry multiplexer. -/
def muxcy (s di cin : Bool) : Bool :=
  if s then cin else di

/-- Fundamental 1-bit `LUT6 + CARRY4` full-adder identity (`sub = false`). -/
theorem lut6_carry4_lane_add (a b cin : Bool) :
    boolNat (xorcy (lut6Propagate false a b) cin) +
      2 * boolNat (muxcy (lut6Propagate false a b) a cin) =
      boolNat a + boolNat b + boolNat cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Fundamental 1-bit `LUT6 + CARRY4` subtractor identity (`sub = true`, computing `a + (1 - b) + cin`). -/
theorem lut6_carry4_lane_sub (a b cin : Bool) :
    boolNat (xorcy (lut6Propagate true a b) cin) +
      2 * boolNat (muxcy (lut6Propagate true a b) a cin) =
      boolNat a + (1 - boolNat b) + boolNat cin := by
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

/-- Exact pin-level evaluation of one Xilinx 7-Series `CARRY4` primitive. -/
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

/-- Wire one 4-bit Kintex-7 `LUT6 + CARRY4` slice at bit offset 0 for mode `sub`. -/
def evalLut6Carry4Slice (sub : Bool) (a b : Nat) (ci cyinit : Bool) (useCyinit : Bool) : Carry4Out :=
  let a0 := bitAt a 0; let b0 := bitAt b 0
  let a1 := bitAt a 1; let b1 := bitAt b 1
  let a2 := bitAt a 2; let b2 := bitAt b 2
  let a3 := bitAt a 3; let b3 := bitAt b 3
  evalCarry4
    (lut6Propagate sub a0 b0) (lut6Propagate sub a1 b1)
    (lut6Propagate sub a2 b2) (lut6Propagate sub a3 b3)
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
def sliceLowCout (r : Nat) (cin : Bool) (out : Carry4Out) : Bool :=
  match r with
  | 0 => cin
  | 1 => out.co0
  | 2 => out.co1
  | 3 => out.co2
  | _ => out.co3

/-- Number of `CARRY4` primitives needed for a `w`-bit chain: `ceil(w / 4) = (w + 3) / 4`. -/
def carry4Count (w : Nat) : Nat :=
  (w + 3) / 4

theorem carry4Count_minimal (w m : Nat) (hm : w ≤ 4 * m) : carry4Count w ≤ m := by
  unfold carry4Count
  omega

theorem carry4Count_capacity (w : Nat) : w ≤ 4 * carry4Count w := by
  unfold carry4Count
  omega

private theorem mod_pow2_decompose_1 (x : Nat) :
    x % 2 = boolNat (bitAt x 0) := by
  rw [boolNat_bitAt]
  simp

private theorem mod_pow2_decompose_2 (x : Nat) :
    x % 4 = boolNat (bitAt x 0) + 2 * boolNat (bitAt x 1) := by
  rw [boolNat_bitAt, boolNat_bitAt]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  omega

private theorem mod_pow2_decompose_3 (x : Nat) :
    x % 8 = boolNat (bitAt x 0) + 2 * boolNat (bitAt x 1) + 4 * boolNat (bitAt x 2) := by
  rw [boolNat_bitAt, boolNat_bitAt, boolNat_bitAt]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  change x % 8 = x % 2 + 2 * ((x / 2) % 2) + 4 * ((x / 4) % 2)
  omega

private theorem mod_pow2_decompose_4 (x : Nat) :
    x % 16 = boolNat (bitAt x 0) + 2 * boolNat (bitAt x 1) +
      4 * boolNat (bitAt x 2) + 8 * boolNat (bitAt x 3) := by
  rw [boolNat_bitAt, boolNat_bitAt, boolNat_bitAt, boolNat_bitAt]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  change x % 16 = x % 2 + 2 * ((x / 2) % 2) + 4 * ((x / 4) % 2) + 8 * ((x / 8) % 2)
  omega

/-- Exact arithmetic theorem for a partial or full `r`-lane (`r ≤ 4`) Kintex-7 `LUT6 + CARRY4`
    addition slice (`sub = false`). -/
theorem evalLut6Carry4Slice_add_exact
    (r : Nat) (hr : r ≤ 4) (a b : Nat) (ci cyinit : Bool) (useCyinit : Bool) :
    let c0 := if useCyinit then cyinit else ci
    let out := evalLut6Carry4Slice false a b ci cyinit useCyinit
    sliceLowSum r out < 2 ^ r ∧
      sliceLowSum r out + 2 ^ r * boolNat (sliceLowCout r c0 out) =
        a % 2 ^ r + b % 2 ^ r + boolNat c0 := by
  intro c0 out
  have h0 : boolNat out.o0 + 2 * boolNat out.co0 =
      boolNat (bitAt a 0) + boolNat (bitAt b 0) + boolNat c0 :=
    lut6_carry4_lane_add (bitAt a 0) (bitAt b 0) c0
  have h1 : boolNat out.o1 + 2 * boolNat out.co1 =
      boolNat (bitAt a 1) + boolNat (bitAt b 1) + boolNat out.co0 :=
    lut6_carry4_lane_add (bitAt a 1) (bitAt b 1) out.co0
  have h2 : boolNat out.o2 + 2 * boolNat out.co2 =
      boolNat (bitAt a 2) + boolNat (bitAt b 2) + boolNat out.co1 :=
    lut6_carry4_lane_add (bitAt a 2) (bitAt b 2) out.co1
  have h3 : boolNat out.o3 + 2 * boolNat out.co3 =
      boolNat (bitAt a 3) + boolNat (bitAt b 3) + boolNat out.co2 :=
    lut6_carry4_lane_add (bitAt a 3) (bitAt b 3) out.co2
  have ho0 := boolNat_le_one out.o0
  have ho1 := boolNat_le_one out.o1
  have ho2 := boolNat_le_one out.o2
  have ho3 := boolNat_le_one out.o3
  match r with
  | 0 =>
    simp [sliceLowSum, sliceLowCout, Nat.mod_one]
  | 1 =>
    have ha := mod_pow2_decompose_1 a
    have hb := mod_pow2_decompose_1 b
    change boolNat out.o0 < 2 ∧ boolNat out.o0 + 2 * boolNat out.co0 = a % 2 + b % 2 + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | 2 =>
    have ha := mod_pow2_decompose_2 a
    have hb := mod_pow2_decompose_2 b
    change boolNat out.o0 + 2 * boolNat out.o1 < 4 ∧
      (boolNat out.o0 + 2 * boolNat out.o1) + 4 * boolNat out.co1 = a % 4 + b % 4 + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | 3 =>
    have ha := mod_pow2_decompose_3 a
    have hb := mod_pow2_decompose_3 b
    change boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 < 8 ∧
      (boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2) + 8 * boolNat out.co2 =
        a % 8 + b % 8 + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | 4 =>
    have ha := mod_pow2_decompose_4 a
    have hb := mod_pow2_decompose_4 b
    change boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 + 8 * boolNat out.o3 < 16 ∧
      (boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 + 8 * boolNat out.o3) +
        16 * boolNat out.co3 = a % 16 + b % 16 + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | n + 5 => omega

/-- Exact arithmetic theorem for a partial or full `r`-lane (`r ≤ 4`) Kintex-7 `LUT6 + CARRY4`
    subtraction slice (`sub = true`), computing `a % 2^r + (2^r - 1 - b % 2^r) + cin`. -/
theorem evalLut6Carry4Slice_sub_exact
    (r : Nat) (hr : r ≤ 4) (a b : Nat) (ci cyinit : Bool) (useCyinit : Bool) :
    let c0 := if useCyinit then cyinit else ci
    let out := evalLut6Carry4Slice true a b ci cyinit useCyinit
    sliceLowSum r out < 2 ^ r ∧
      sliceLowSum r out + 2 ^ r * boolNat (sliceLowCout r c0 out) =
        a % 2 ^ r + (2 ^ r - 1 - b % 2 ^ r) + boolNat c0 := by
  intro c0 out
  have h0 : boolNat out.o0 + 2 * boolNat out.co0 =
      boolNat (bitAt a 0) + (1 - boolNat (bitAt b 0)) + boolNat c0 :=
    lut6_carry4_lane_sub (bitAt a 0) (bitAt b 0) c0
  have h1 : boolNat out.o1 + 2 * boolNat out.co1 =
      boolNat (bitAt a 1) + (1 - boolNat (bitAt b 1)) + boolNat out.co0 :=
    lut6_carry4_lane_sub (bitAt a 1) (bitAt b 1) out.co0
  have h2 : boolNat out.o2 + 2 * boolNat out.co2 =
      boolNat (bitAt a 2) + (1 - boolNat (bitAt b 2)) + boolNat out.co1 :=
    lut6_carry4_lane_sub (bitAt a 2) (bitAt b 2) out.co1
  have h3 : boolNat out.o3 + 2 * boolNat out.co3 =
      boolNat (bitAt a 3) + (1 - boolNat (bitAt b 3)) + boolNat out.co2 :=
    lut6_carry4_lane_sub (bitAt a 3) (bitAt b 3) out.co2
  have ho0 := boolNat_le_one out.o0
  have ho1 := boolNat_le_one out.o1
  have ho2 := boolNat_le_one out.o2
  have ho3 := boolNat_le_one out.o3
  have hb0 := boolNat_le_one (bitAt b 0)
  have hb1 := boolNat_le_one (bitAt b 1)
  have hb2 := boolNat_le_one (bitAt b 2)
  have hb3 := boolNat_le_one (bitAt b 3)
  match r with
  | 0 =>
    simp [sliceLowSum, sliceLowCout, Nat.mod_one]
  | 1 =>
    have ha := mod_pow2_decompose_1 a
    have hb := mod_pow2_decompose_1 b
    change boolNat out.o0 < 2 ∧
      boolNat out.o0 + 2 * boolNat out.co0 = a % 2 + (1 - b % 2) + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | 2 =>
    have ha := mod_pow2_decompose_2 a
    have hb := mod_pow2_decompose_2 b
    change boolNat out.o0 + 2 * boolNat out.o1 < 4 ∧
      (boolNat out.o0 + 2 * boolNat out.o1) + 4 * boolNat out.co1 =
        a % 4 + (3 - b % 4) + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | 3 =>
    have ha := mod_pow2_decompose_3 a
    have hb := mod_pow2_decompose_3 b
    change boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 < 8 ∧
      (boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2) + 8 * boolNat out.co2 =
        a % 8 + (7 - b % 8) + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | 4 =>
    have ha := mod_pow2_decompose_4 a
    have hb := mod_pow2_decompose_4 b
    change boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 + 8 * boolNat out.o3 < 16 ∧
      (boolNat out.o0 + 2 * boolNat out.o1 + 4 * boolNat out.o2 + 8 * boolNat out.o3) +
        16 * boolNat out.co3 = a % 16 + (15 - b % 16) + boolNat c0
    rw [ha, hb]
    constructor <;> omega
  | n + 5 => omega

/-- Structurally recursive Kintex-7 `LUT6 + CARRY4` chain of width `w` (consuming 4 bits per
    `CARRY4` slice, with `CYINIT` on the bottom slice and `CI = prev.CO3` on upper slices). -/
def k7CarryChainFuel : Nat → Bool → Nat → Nat → Nat → Bool → Bool → Nat × Bool
  | 0, _, _, _, _, cin, _ => (0, cin)
  | fuel + 1, sub, w, a, b, cin, isBottom =>
    if w = 0 then
      (0, cin)
    else if w ≤ 4 then
      let out := evalLut6Carry4Slice sub a b cin cin isBottom
      (sliceLowSum w out, sliceLowCout w cin out)
    else
      let out := evalLut6Carry4Slice sub a b cin cin isBottom
      let lo := sliceLowSum 4 out
      let (hi, cout) := k7CarryChainFuel fuel sub (w - 4) (a / 16) (b / 16) out.co3 false
      (lo + 16 * hi, cout)

/-- Synthesized `w`-bit Kintex-7 `LUT6 + CARRY4` adder (`sub = false`). -/
def k7CarryAdd (w a b : Nat) (cyinit : Bool) : Nat × Bool :=
  k7CarryChainFuel w false w a b cyinit true

/-- Synthesized `w`-bit Kintex-7 `LUT6 + CARRY4` two's-complement subtractor (`sub = true`, `CYINIT = true`). -/
def k7CarrySub (w a b : Nat) : Nat × Bool :=
  k7CarryChainFuel w true w a b true true

/-- Structurally recursive helper counting `CARRY4` slices instantiated for width `w`. -/
def k7SliceCountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, w =>
    if w = 0 then 0
    else if w ≤ 4 then 1
    else 1 + k7SliceCountFuel fuel (w - 4)

/-- Exact count of `CARRY4` slices instantiated by `k7CarryAdd` / `k7CarrySub` for width `w`. -/
def k7SliceCount (w : Nat) : Nat :=
  k7SliceCountFuel w w

theorem k7SliceCountFuel_eq_ceil {fuel w : Nat} (hw : w ≤ fuel) :
    k7SliceCountFuel fuel w = carry4Count w := by
  induction fuel generalizing w with
  | zero =>
    have h0 : w = 0 := by omega
    subst h0
    rfl
  | succ f ih =>
    simp only [k7SliceCountFuel]
    by_cases h0 : w = 0
    · subst h0
      simp [carry4Count]
    · simp only [h0, ↓reduceIte]
      by_cases h4 : w ≤ 4
      · simp only [h4, ↓reduceIte]
        unfold carry4Count
        omega
      · simp only [h4, ↓reduceIte]
        have hsub : w - 4 ≤ f := by omega
        rw [ih hsub]
        unfold carry4Count
        omega

/-- `k7SliceCount w` equals `carry4Count w = ceil(w / 4)` for every width `w`. -/
theorem k7SliceCount_eq_ceil (w : Nat) : k7SliceCount w = carry4Count w :=
  k7SliceCountFuel_eq_ceil (Nat.le_refl w)

private theorem mod_pow2_split_four (x k : Nat) :
    x % 2 ^ (k + 4) = x % 16 + 16 * ((x / 16) % 2 ^ k) := by
  have hpow : 2 ^ (k + 4) = 16 * 2 ^ k := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  have hdiv := Nat.div_add_mod x 16
  have hlt16 : x % 16 < 16 := Nat.mod_lt x (by decide)
  have hq := Nat.div_add_mod (x / 16) (2 ^ k)
  have hltq : (x / 16) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow2_pos k)
  have h1 : x = 16 * 2 ^ k * (x / 16 / 2 ^ k) + (x % 16 + 16 * ((x / 16) % 2 ^ k)) := by
    rw [Nat.mul_assoc]
    omega
  have h2 : x % 16 + 16 * ((x / 16) % 2 ^ k) < 16 * 2 ^ k := by
    omega
  calc
    x % (16 * 2 ^ k)
      = (16 * 2 ^ k * (x / 16 / 2 ^ k) + (x % 16 + 16 * ((x / 16) % 2 ^ k))) % (16 * 2 ^ k) := by
        rw [← h1]
    _ = (x % 16 + 16 * ((x / 16) % 2 ^ k)) % (16 * 2 ^ k) := by
        rw [Nat.mul_add_mod]
    _ = x % 16 + 16 * ((x / 16) % 2 ^ k) := Nat.mod_eq_of_lt h2

/-- Exact arbitrary-width addition theorem for `k7CarryChainFuel`:
    whenever `w ≤ fuel`, the synthesized `ceil(w/4)`-slice chain satisfies
    `sum < 2 ^ w` and `sum + 2 ^ w * cout = a % 2 ^ w + b % 2 ^ w + cin`. -/
theorem k7CarryChainFuel_add_exact
    (fuel w a b : Nat) (cin isBottom : Bool) (hw : w ≤ fuel) :
    let res := k7CarryChainFuel fuel false w a b cin isBottom
    res.1 < 2 ^ w ∧
      res.1 + 2 ^ w * boolNat res.2 = a % 2 ^ w + b % 2 ^ w + boolNat cin := by
  induction fuel generalizing w a b cin isBottom with
  | zero =>
    have h0 : w = 0 := by omega
    subst h0
    simp [k7CarryChainFuel, Nat.mod_one]
  | succ f ih =>
    dsimp only [k7CarryChainFuel]
    by_cases h0 : w = 0
    · subst h0
      simp [Nat.mod_one]
    · simp only [h0, ↓reduceIte]
      by_cases h4 : w ≤ 4
      · simp only [h4, ↓reduceIte]
        have hslice := evalLut6Carry4Slice_add_exact w h4 a b cin cin isBottom
        have hite : (if isBottom then cin else cin) = cin := by cases isBottom <;> rfl
        simpa only [hite] using hslice
      · simp only [h4, ↓reduceIte]
        let out := evalLut6Carry4Slice false a b cin cin isBottom
        have hslice := evalLut6Carry4Slice_add_exact 4 (Nat.le_refl 4) a b cin cin isBottom
        have hite : (if isBottom then cin else cin) = cin := by cases isBottom <;> rfl
        simp only [hite] at hslice
        have hsub : w - 4 ≤ f := by omega
        have hrec := ih (w - 4) (a / 16) (b / 16) out.co3 false hsub
        have hwEq : w = (w - 4) + 4 := by omega
        have hpow : 2 ^ w = 16 * 2 ^ (w - 4) := by
          conv => lhs; rw [hwEq]
          rw [Nat.pow_add, Nat.mul_comm]
        have ha : a % 2 ^ w = a % 16 + 16 * ((a / 16) % 2 ^ (w - 4)) := by
          conv => lhs; rw [hwEq]
          exact mod_pow2_split_four a (w - 4)
        have hb : b % 2 ^ w = b % 16 + 16 * ((b / 16) % 2 ^ (w - 4)) := by
          conv => lhs; rw [hwEq]
          exact mod_pow2_split_four b (w - 4)
        rcases hslice with ⟨hloLt, hloEq⟩
        rcases hrec with ⟨hhiLt, hhiEq⟩
        have hco3 : sliceLowCout 4 cin out = out.co3 := rfl
        rw [hco3] at hloEq
        change sliceLowSum 4 out + 16 * (k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).1 < 2 ^ w ∧
          (sliceLowSum 4 out + 16 * (k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).1) +
            2 ^ w * boolNat (k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).2 =
            a % 2 ^ w + b % 2 ^ w + boolNat cin
        rw [ha, hb, hpow]
        have hloLt16 : sliceLowSum 4 out < 16 := hloLt
        have hloEq16 : sliceLowSum 4 out + 16 * boolNat out.co3 = a % 16 + b % 16 + boolNat cin := hloEq
        constructor
        · omega
        · calc
            sliceLowSum 4 out + 16 * (k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).1 +
              16 * 2 ^ (w - 4) * boolNat (k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).2
              = sliceLowSum 4 out + 16 * ((k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).1 +
                  2 ^ (w - 4) * boolNat (k7CarryChainFuel f false (w - 4) (a / 16) (b / 16) out.co3 false).2) := by
                rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
            _ = sliceLowSum 4 out + 16 * ((a / 16) % 2 ^ (w - 4) + (b / 16) % 2 ^ (w - 4) + boolNat out.co3) := by
                rw [hhiEq]
            _ = (sliceLowSum 4 out + 16 * boolNat out.co3) +
                  16 * ((a / 16) % 2 ^ (w - 4)) + 16 * ((b / 16) % 2 ^ (w - 4)) := by
                omega
            _ = a % 16 + 16 * ((a / 16) % 2 ^ (w - 4)) + (b % 16 + 16 * ((b / 16) % 2 ^ (w - 4))) + boolNat cin := by
                rw [hloEq16]
                omega

/-- Exact arbitrary-width two's-complement subtraction theorem for `k7CarryChainFuel`:
    whenever `w ≤ fuel`, `diff < 2 ^ w` and
    `diff + 2 ^ w * borrow_n = a % 2 ^ w + (2 ^ w - 1 - b % 2 ^ w) + cin`. -/
theorem k7CarryChainFuel_sub_exact
    (fuel w a b : Nat) (cin isBottom : Bool) (hw : w ≤ fuel) :
    let res := k7CarryChainFuel fuel true w a b cin isBottom
    res.1 < 2 ^ w ∧
      res.1 + 2 ^ w * boolNat res.2 = a % 2 ^ w + (2 ^ w - 1 - b % 2 ^ w) + boolNat cin := by
  induction fuel generalizing w a b cin isBottom with
  | zero =>
    have h0 : w = 0 := by omega
    subst h0
    simp [k7CarryChainFuel, Nat.mod_one]
  | succ f ih =>
    dsimp only [k7CarryChainFuel]
    by_cases h0 : w = 0
    · subst h0
      simp [Nat.mod_one]
    · simp only [h0, ↓reduceIte]
      by_cases h4 : w ≤ 4
      · simp only [h4, ↓reduceIte]
        have hslice := evalLut6Carry4Slice_sub_exact w h4 a b cin cin isBottom
        have hite : (if isBottom then cin else cin) = cin := by cases isBottom <;> rfl
        simpa only [hite] using hslice
      · simp only [h4, ↓reduceIte]
        let out := evalLut6Carry4Slice true a b cin cin isBottom
        have hslice := evalLut6Carry4Slice_sub_exact 4 (Nat.le_refl 4) a b cin cin isBottom
        have hite : (if isBottom then cin else cin) = cin := by cases isBottom <;> rfl
        simp only [hite] at hslice
        have hsub : w - 4 ≤ f := by omega
        have hrec := ih (w - 4) (a / 16) (b / 16) out.co3 false hsub
        have hwEq : w = (w - 4) + 4 := by omega
        have hpow : 2 ^ w = 16 * 2 ^ (w - 4) := by
          conv => lhs; rw [hwEq]
          rw [Nat.pow_add, Nat.mul_comm]
        have ha : a % 2 ^ w = a % 16 + 16 * ((a / 16) % 2 ^ (w - 4)) := by
          conv => lhs; rw [hwEq]
          exact mod_pow2_split_four a (w - 4)
        have hb : b % 2 ^ w = b % 16 + 16 * ((b / 16) % 2 ^ (w - 4)) := by
          conv => lhs; rw [hwEq]
          exact mod_pow2_split_four b (w - 4)
        rcases hslice with ⟨hloLt, hloEq⟩
        rcases hrec with ⟨hhiLt, hhiEq⟩
        have hco3 : sliceLowCout 4 cin out = out.co3 := rfl
        rw [hco3] at hloEq
        have hbp16 : b % 16 < 16 := Nat.mod_lt b (by decide)
        have hbphi : (b / 16) % 2 ^ (w - 4) < 2 ^ (w - 4) := Nat.mod_lt _ (pow2_pos (w - 4))
        have hcompSplit :
            2 ^ w - 1 - b % 2 ^ w =
              (15 - b % 16) + 16 * (2 ^ (w - 4) - 1 - (b / 16) % 2 ^ (w - 4)) := by
          rw [hb, hpow]
          omega
        change sliceLowSum 4 out + 16 * (k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).1 < 2 ^ w ∧
          (sliceLowSum 4 out + 16 * (k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).1) +
            2 ^ w * boolNat (k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).2 =
            a % 2 ^ w + (2 ^ w - 1 - b % 2 ^ w) + boolNat cin
        rw [hcompSplit, ha, hpow]
        have hloLt16 : sliceLowSum 4 out < 16 := hloLt
        have hloEq16 : sliceLowSum 4 out + 16 * boolNat out.co3 = a % 16 + (15 - b % 16) + boolNat cin := hloEq
        constructor
        · omega
        · calc
            sliceLowSum 4 out + 16 * (k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).1 +
              16 * 2 ^ (w - 4) * boolNat (k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).2
              = sliceLowSum 4 out + 16 * ((k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).1 +
                  2 ^ (w - 4) * boolNat (k7CarryChainFuel f true (w - 4) (a / 16) (b / 16) out.co3 false).2) := by
                rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
            _ = sliceLowSum 4 out + 16 * ((a / 16) % 2 ^ (w - 4) +
                  (2 ^ (w - 4) - 1 - (b / 16) % 2 ^ (w - 4)) + boolNat out.co3) := by
                rw [hhiEq]
            _ = (sliceLowSum 4 out + 16 * boolNat out.co3) +
                  16 * ((a / 16) % 2 ^ (w - 4)) + 16 * (2 ^ (w - 4) - 1 - (b / 16) % 2 ^ (w - 4)) := by
                omega
            _ = a % 16 + 16 * ((a / 16) % 2 ^ (w - 4)) +
                  (15 - b % 16 + 16 * (2 ^ (w - 4) - 1 - (b / 16) % 2 ^ (w - 4))) + boolNat cin := by
                rw [hloEq16]
                omega

/-- Overflow-free addition corollary for `k7CarryAdd`: if `a + b < 2 ^ w`,
    the chain returns `(a + b, false)` with zero carry-out. -/
theorem k7CarryAdd_no_overflow {w a b : Nat} (hsum : a + b < 2 ^ w) :
    k7CarryAdd w a b false = (a + b, false) := by
  unfold k7CarryAdd
  have hex := k7CarryChainFuel_add_exact w w a b false true (Nat.le_refl w)
  have ha : a % 2 ^ w = a := Nat.mod_eq_of_lt (by omega)
  have hb : b % 2 ^ w = b := Nat.mod_eq_of_lt (by omega)
  cases hres : k7CarryChainFuel w false w a b false true with
  | mk s c =>
    rw [hres] at hex
    rcases hex with ⟨hlt, heq⟩
    dsimp only at hlt heq
    rw [ha, hb, boolNat_false, Nat.add_zero] at heq
    cases c
    · rw [boolNat_false, Nat.mul_zero, Nat.add_zero] at heq
      simp [heq]
    · rw [boolNat_true, Nat.mul_one] at heq
      omega

/-- Underflow-free subtraction corollary for `k7CarrySub`: if `b ≤ a < 2 ^ w`,
    the chain returns `(a - b, true)` (`borrow_n = true`, exact unsigned difference). -/
theorem k7CarrySub_no_underflow {w a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ w) :
    k7CarrySub w a b = (a - b, true) := by
  unfold k7CarrySub
  have hex := k7CarryChainFuel_sub_exact w w a b true true (Nat.le_refl w)
  have ham : a % 2 ^ w = a := Nat.mod_eq_of_lt ha
  have hbm : b % 2 ^ w = b := Nat.mod_eq_of_lt (by omega)
  cases hres : k7CarryChainFuel w true w a b true true with
  | mk d bn =>
    rw [hres] at hex
    rcases hex with ⟨hlt, heq⟩
    dsimp only at hlt heq
    rw [ham, hbm, boolNat_true] at heq
    cases bn
    · rw [boolNat_false, Nat.mul_zero, Nat.add_zero] at heq
      omega
    · rw [boolNat_true, Nat.mul_one] at heq
      have hd : d = a - b := by omega
      simp [hd]

/-! ## 4. Interval Arithmetic Lowering & Overflow-Free Equivalence with `Int` -/

/-- Exact interval sum `int[lo1..=hi1] + int[lo2..=hi2] = int[lo1+lo2..=hi1+hi2]`. -/
def IntRange.add (r1 r2 : IntRange) : IntRange :=
  { lo := r1.lo + r2.lo, hi := r1.hi + r2.hi }

/-- Exact interval difference `int[lo1..=hi1] - int[lo2..=hi2] = int[lo1-hi2..=hi1-lo2]`. -/
def IntRange.sub (r1 r2 : IntRange) : IntRange :=
  { lo := r1.lo - r2.hi, hi := r1.hi - r2.lo }

/-- Exact interval negation `-int[lo..=hi] = int[-hi..=-lo]`. -/
def IntRange.neg (r : IntRange) : IntRange :=
  { lo := -r.hi, hi := -r.lo }

theorem IntRange.add_valid {r1 r2 : IntRange} (h1 : r1.Valid) (h2 : r2.Valid) :
    (r1.add r2).Valid := by
  unfold IntRange.Valid IntRange.add at *
  dsimp only
  omega

theorem IntRange.sub_valid {r1 r2 : IntRange} (h1 : r1.Valid) (h2 : r2.Valid) :
    (r1.sub r2).Valid := by
  unfold IntRange.Valid IntRange.sub at *
  dsimp only
  omega

theorem IntRange.neg_valid {r : IntRange} (h : r.Valid) : r.neg.Valid := by
  unfold IntRange.Valid IntRange.neg at *
  dsimp only
  omega

theorem IntRange.add_contains {r1 r2 : IntRange} {x y : Int}
    (hx : r1.Contains x) (hy : r2.Contains y) :
    (r1.add r2).Contains (x + y) := by
  unfold IntRange.Contains IntRange.add at *
  dsimp only
  omega

theorem IntRange.sub_contains {r1 r2 : IntRange} {x y : Int}
    (hx : r1.Contains x) (hy : r2.Contains y) :
    (r1.sub r2).Contains (x - y) := by
  unfold IntRange.Contains IntRange.sub at *
  dsimp only
  omega

theorem IntRange.neg_contains {r : IntRange} {x : Int} (hx : r.Contains x) :
    r.neg.Contains (-x) := by
  unfold IntRange.Contains IntRange.neg at *
  dsimp only
  omega

theorem IntRange.add_span {r1 r2 : IntRange} (h1 : r1.Valid) (h2 : r2.Valid) :
    (r1.add r2).span = r1.span + r2.span := by
  unfold IntRange.Valid IntRange.add IntRange.span at *
  dsimp only
  omega

theorem IntRange.sub_span {r1 r2 : IntRange} (h1 : r1.Valid) (h2 : r2.Valid) :
    (r1.sub r2).span = r1.span + r2.span := by
  unfold IntRange.Valid IntRange.sub IntRange.span at *
  dsimp only
  omega

theorem IntRange.neg_span (r : IntRange) : r.neg.span = r.span := by
  unfold IntRange.neg IntRange.span
  dsimp only
  omega

/-- Negation preserves minimal hardware bit-width exactly: `minimalWidth (-r) = minimalWidth r`. -/
theorem minimalWidth_neg (r : IntRange) : minimalWidth r.neg = minimalWidth r := by
  rw [minimalWidth_eq_bitWidthNat_span, minimalWidth_eq_bitWidthNat_span, IntRange.neg_span]

/-- Bit-width growth bound for interval addition:
    `minimalWidth (r1 + r2) ≤ max (minimalWidth r1) (minimalWidth r2) + 1`. -/
theorem minimalWidth_add_le_max_succ {r1 r2 : IntRange} (h1 : r1.Valid) (h2 : r2.Valid) :
    minimalWidth (r1.add r2) ≤ max (minimalWidth r1) (minimalWidth r2) + 1 := by
  rw [minimalWidth_eq_bitWidthNat_span, IntRange.add_span h1 h2]
  apply bitWidthNat_le_of_lt_pow2
  have hlt1 : r1.span < 2 ^ minimalWidth r1 := by
    rw [minimalWidth_eq_bitWidthNat_span]
    exact lt_pow2_bitWidthNat r1.span
  have hlt2 : r2.span < 2 ^ minimalWidth r2 := by
    rw [minimalWidth_eq_bitWidthNat_span]
    exact lt_pow2_bitWidthNat r2.span
  have hm1 : 2 ^ minimalWidth r1 ≤ 2 ^ max (minimalWidth r1) (minimalWidth r2) :=
    pow2_le_pow2 (Nat.le_max_left _ _)
  have hm2 : 2 ^ minimalWidth r2 ≤ 2 ^ max (minimalWidth r1) (minimalWidth r2) :=
    pow2_le_pow2 (Nat.le_max_right _ _)
  rw [Nat.pow_succ]
  omega

/-- Hardware lowering of `int[lo1..=hi1] + int[lo2..=hi2]` onto Kintex-7 `LUT6/CARRY4`:
    zero-extend both offset-binary operands to `w = minimalWidth (r1.add r2)` and add directly. -/
def k7RangeAdd (r1 r2 : IntRange) (u1 u2 : Nat) : Nat × Bool :=
  k7CarryAdd (minimalWidth (r1.add r2)) u1 u2 false

/-- Hardware lowering of `-int[lo..=hi]` onto Kintex-7 `LUT6/CARRY4`:
    compute `span - u` on a `minimalWidth r`-bit subtractor chain. -/
def k7RangeNeg (r : IntRange) (u : Nat) : Nat × Bool :=
  k7CarrySub (minimalWidth r) r.span u

/-- Hardware lowering of `int[lo1..=hi1] - int[lo2..=hi2]` onto Kintex-7 `LUT6/CARRY4`:
    complement `u2` to `r2.span - u2` on a `w`-bit `LUT6/CARRY4` subtractor chain, then add `u1`
    on a `w`-bit `LUT6/CARRY4` adder chain, where `w = minimalWidth (r1.sub r2)`. -/
def k7RangeSub (r1 r2 : IntRange) (u1 u2 : Nat) : Nat × Bool :=
  let w := minimalWidth (r1.sub r2)
  let (u2Comp, _) := k7CarrySub w r2.span u2
  k7CarryAdd w u1 u2Comp false

/-- Hardware lowering of subrange widening `r1 ⊆ r2` onto Kintex-7 `LUT6/CARRY4`:
    add constant bias offset `(r1.lo - r2.lo).toNat` on a `minimalWidth r2`-bit chain. -/
def k7RangeWiden (r1 r2 : IntRange) (u : Nat) : Nat × Bool :=
  k7CarryAdd (minimalWidth r2) u (r1.lo - r2.lo).toNat false

/-- **Overflow-Free Range Addition Equivalence**:
    Lowering `x ∈ r1` and `y ∈ r2` to `w = minimalWidth (r1.add r2)` bits on Kintex-7
    `LUT6/CARRY4` produces zero carry-out overflow (`cout = false`), stays in `r1.add r2`,
    and decodes to the exact mathematical integer sum `x + y`. -/
theorem k7RangeAdd_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.Contains x) (hy : r2.Contains y) :
    let res := k7RangeAdd r1 r2 (encodeRange r1 x) (encodeRange r2 y)
    res.2 = false ∧
      decodeRange (r1.add r2) res.1 = x + y ∧
      (r1.add r2).Contains (decodeRange (r1.add r2) res.1) := by
  have hxy : (r1.add r2).Contains (x + y) := IntRange.add_contains hx hy
  have hEncEq : encodeRange r1 x + encodeRange r2 y = encodeRange (r1.add r2) (x + y) := by
    unfold encodeRange IntRange.add IntRange.Contains at *
    dsimp only
    omega
  have hlt : encodeRange r1 x + encodeRange r2 y < 2 ^ minimalWidth (r1.add r2) := by
    rw [hEncEq]
    exact (encodeRange_bounds hxy).2
  have hNoOv : k7RangeAdd r1 r2 (encodeRange r1 x) (encodeRange r2 y) =
      (encodeRange r1 x + encodeRange r2 y, false) :=
    k7CarryAdd_no_overflow hlt
  dsimp only
  rw [hNoOv]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hEncEq]
    exact decodeRange_encodeRange hxy
  · rw [hEncEq, decodeRange_encodeRange hxy]
    exact hxy

/-- **Overflow-Free Range Negation Equivalence**:
    Lowering `-x` for `x ∈ r` onto a `minimalWidth r`-bit Kintex-7 `LUT6/CARRY4` subtractor
    has no underflow (`borrow_n = true`), stays in `r.neg`, and decodes to exact `-x`. -/
theorem k7RangeNeg_sound {r : IntRange} {x : Int} (hx : r.Contains x) :
    let res := k7RangeNeg r (encodeRange r x)
    res.2 = true ∧
      decodeRange r.neg res.1 = -x ∧
      r.neg.Contains (decodeRange r.neg res.1) := by
  have hnx : r.neg.Contains (-x) := IntRange.neg_contains hx
  have hle : encodeRange r x ≤ r.span := (encodeRange_bounds hx).1
  have hspanLt : r.span < 2 ^ minimalWidth r := by
    rw [minimalWidth_eq_bitWidthNat_span]
    exact lt_pow2_bitWidthNat r.span
  have hNoUnd : k7RangeNeg r (encodeRange r x) = (r.span - encodeRange r x, true) :=
    k7CarrySub_no_underflow hle hspanLt
  have hEncEq : r.span - encodeRange r x = encodeRange r.neg (-x) := by
    unfold IntRange.span encodeRange IntRange.neg IntRange.Contains at *
    dsimp only
    omega
  dsimp only
  rw [hNoUnd]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hEncEq]
    exact decodeRange_encodeRange hnx
  · rw [hEncEq, decodeRange_encodeRange hnx]
    exact hnx

/-- **Overflow-Free Range Subtraction Equivalence**:
    Lowering `x - y` for `x ∈ r1, y ∈ r2` onto `w = minimalWidth (r1.sub r2)` bits on Kintex-7
    `LUT6/CARRY4` has zero intermediate underflow (`borrow_n = true`), zero final overflow
    (`cout = false`), stays in `r1.sub r2`, and decodes to the exact integer difference `x - y`. -/
theorem k7RangeSub_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.Contains x) (hy : r2.Contains y) :
    let w := minimalWidth (r1.sub r2)
    let subStep := k7CarrySub w r2.span (encodeRange r2 y)
    let res := k7RangeSub r1 r2 (encodeRange r1 x) (encodeRange r2 y)
    subStep.2 = true ∧
      res.2 = false ∧
      decodeRange (r1.sub r2) res.1 = x - y ∧
      (r1.sub r2).Contains (decodeRange (r1.sub r2) res.1) := by
  have h1 : r1.Valid := by unfold IntRange.Valid IntRange.Contains at *; omega
  have h2 : r2.Valid := by unfold IntRange.Valid IntRange.Contains at *; omega
  have hxy : (r1.sub r2).Contains (x - y) := IntRange.sub_contains hx hy
  have hSpanEq : (r1.sub r2).span = r1.span + r2.span := IntRange.sub_span h1 h2
  have hSpanLt : (r1.sub r2).span < 2 ^ minimalWidth (r1.sub r2) := by
    rw [minimalWidth_eq_bitWidthNat_span]
    exact lt_pow2_bitWidthNat (r1.sub r2).span
  have hR2SpanLt : r2.span < 2 ^ minimalWidth (r1.sub r2) := by omega
  have hU2Le : encodeRange r2 y ≤ r2.span := (encodeRange_bounds hy).1
  have hSubExact : k7CarrySub (minimalWidth (r1.sub r2)) r2.span (encodeRange r2 y) =
      (r2.span - encodeRange r2 y, true) :=
    k7CarrySub_no_underflow hU2Le hR2SpanLt
  have hEncEq :
      encodeRange r1 x + (r2.span - encodeRange r2 y) = encodeRange (r1.sub r2) (x - y) := by
    unfold encodeRange IntRange.span IntRange.sub IntRange.Contains at *
    dsimp only
    omega
  have hSumLt :
      encodeRange r1 x + (r2.span - encodeRange r2 y) < 2 ^ minimalWidth (r1.sub r2) := by
    rw [hEncEq]
    exact (encodeRange_bounds hxy).2
  have hAddExact :
      k7CarryAdd (minimalWidth (r1.sub r2)) (encodeRange r1 x) (r2.span - encodeRange r2 y) false =
        (encodeRange r1 x + (r2.span - encodeRange r2 y), false) :=
    k7CarryAdd_no_overflow hSumLt
  dsimp only [k7RangeSub]
  rw [hSubExact]
  dsimp only
  rw [hAddExact]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [hEncEq]
    exact decodeRange_encodeRange hxy
  · rw [hEncEq, decodeRange_encodeRange hxy]
    exact hxy

/-- **Overflow-Free Subrange Widening Equivalence**:
    Widening `x ∈ r1` to any enclosing super-range `r2` (`r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi`)
    via `k7RangeWiden` has zero overflow (`cout = false`) and preserves `x` identically. -/
theorem k7RangeWiden_sound {r1 r2 : IntRange} {x : Int}
    (hLo : r2.lo ≤ r1.lo) (hHi : r1.hi ≤ r2.hi) (hx : r1.Contains x) :
    let res := k7RangeWiden r1 r2 (encodeRange r1 x)
    res.2 = false ∧
      decodeRange r2 res.1 = x ∧
      r2.Contains (decodeRange r2 res.1) := by
  have hx2 : r2.Contains x := by
    unfold IntRange.Contains at *
    omega
  have hEncEq : encodeRange r1 x + (r1.lo - r2.lo).toNat = encodeRange r2 x := by
    unfold encodeRange IntRange.Contains at *
    omega
  have hlt : encodeRange r1 x + (r1.lo - r2.lo).toNat < 2 ^ minimalWidth r2 := by
    rw [hEncEq]
    exact (encodeRange_bounds hx2).2
  have hNoOv : k7RangeWiden r1 r2 (encodeRange r1 x) =
      (encodeRange r1 x + (r1.lo - r2.lo).toNat, false) :=
    k7CarryAdd_no_overflow hlt
  dsimp only
  rw [hNoOv]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hEncEq]
    exact decodeRange_encodeRange hx2
  · rw [hEncEq, decodeRange_encodeRange hx2]
    exact hx2

/-! ## 5. Concrete Witnesses & Negative Overflow Counterexample -/

theorem ceilLog2_and_minimalWidth_witnesses :
    minimalWidth { lo := 0, hi := 0 } = 0 ∧
      minimalWidth { lo := 100, hi := 107 } = 3 ∧
      minimalWidth { lo := -5, hi := 10 } = 4 ∧
      minimalWidth { lo := -10, hi := 20 } = 5 ∧
      minimalWidth { lo := -128, hi := 127 } = 8 ∧
      k7SliceCount (minimalWidth { lo := -10, hi := 20 }) = 2 ∧
      k7SliceCount (minimalWidth { lo := -128, hi := 127 }) = 2 := by
  decide

/-- Positive witness: `int[-5..=10] + int[-5..=10]` lowers to 5 bits (`2` `CARRY4` slices)
    and computes `10 + 10 = 20` with `cout = false`. -/
theorem witness_signed_range_add_exact :
    let r : IntRange := { lo := -5, hi := 10 }
    let res := k7RangeAdd r r (encodeRange r 10) (encodeRange r 10)
    res = (30, false) ∧ decodeRange (r.add r) res.1 = 20 := by
  decide

/-- Positive witness: `int[-5..=10] - int[2..=7]` lowers to `int[-12..=8]` (21 values, 5 bits)
    and computes `(-3) - 6 = -9` with `cout = false`. -/
theorem witness_signed_range_sub_exact :
    let r1 : IntRange := { lo := -5, hi := 10 }
    let r2 : IntRange := { lo := 2, hi := 7 }
    let res := k7RangeSub r1 r2 (encodeRange r1 (-3)) (encodeRange r2 6)
    res = (3, false) ∧ decodeRange (r1.sub r2) res.1 = -9 := by
  decide

/-- Negative control witness: lowering `int[-5..=10] + int[-5..=10]` to 4 bits (1 bit too narrow)
    overflows (`cout = true`) and decodes to `4 ≠ 20`! -/
theorem witness_narrow_4bit_overflow_counterexample :
    let r : IntRange := { lo := -5, hi := 10 }
    let bad := k7CarryAdd 4 (encodeRange r 10) (encodeRange r 10) false
    bad = (14, true) ∧ decodeRange (r.add r) bad.1 ≠ 20 := by
  decide

/-! ## 6. Master End-to-End Soundness Theorem & Zero-Trust Axiom Audit -/

/-- **Master W105 Kintex-7 Bit-Exact Width & Arithmetic Soundness Theorem**:
    For any valid integer ranges `r1 = int[lo1..=hi1]` and `r2 = int[lo2..=hi2]`:
    1. Minimal width `w = ceil(log2(hi - lo + 1))` covers all values and is minimal.
    2. Kintex-7 `LUT6/CARRY4` lowering uses `ceil(w / 4)` slices, which is minimal.
    3. Biased offset-binary encoding is an exact bijection on `int[lo..=hi]`.
    4. Hardware addition on `minimalWidth (r1.add r2)` bits is overflow-free and equals `x + y`.
    5. Hardware subtraction on `minimalWidth (r1.sub r2)` bits is underflow/overflow-free and equals `x - y`.
    6. Hardware negation on `minimalWidth r1` bits is underflow-free and equals `-x`. -/
theorem w105_kintex7_bit_exact_width_sound (r1 r2 : IntRange)
    (h1 : r1.Valid) (h2 : r2.Valid) :
    (r1.card ≤ 2 ^ minimalWidth r1 ∧ ∀ w, r1.card ≤ 2 ^ w → minimalWidth r1 ≤ w) ∧
    (k7SliceCount (minimalWidth (r1.add r2)) = carry4Count (minimalWidth (r1.add r2)) ∧
      ∀ m, minimalWidth (r1.add r2) ≤ 4 * m → carry4Count (minimalWidth (r1.add r2)) ≤ m) ∧
    (minimalWidth (r1.add r2) ≤ max (minimalWidth r1) (minimalWidth r2) + 1) ∧
    (∀ x y : Int, r1.Contains x → r2.Contains y →
      decodeRange r1 (encodeRange r1 x) = x ∧
      (k7RangeAdd r1 r2 (encodeRange r1 x) (encodeRange r2 y)).2 = false ∧
      decodeRange (r1.add r2) (k7RangeAdd r1 r2 (encodeRange r1 x) (encodeRange r2 y)).1 = x + y ∧
      (k7RangeSub r1 r2 (encodeRange r1 x) (encodeRange r2 y)).2 = false ∧
      decodeRange (r1.sub r2) (k7RangeSub r1 r2 (encodeRange r1 x) (encodeRange r2 y)).1 = x - y ∧
      (k7RangeNeg r1 (encodeRange r1 x)).2 = true ∧
      decodeRange r1.neg (k7RangeNeg r1 (encodeRange r1 x)).1 = -x) := by
  refine ⟨minimalWidth_tight r1,
    ⟨k7SliceCount_eq_ceil _, carry4Count_minimal _⟩,
    minimalWidth_add_le_max_succ h1 h2, ?_⟩
  intro x y hx hy
  have hAdd := k7RangeAdd_sound hx hy
  have hSub := k7RangeSub_sound hx hy
  have hNeg := k7RangeNeg_sound hx
  exact ⟨decodeRange_encodeRange hx, hAdd.1, hAdd.2.1, hSub.2.1, hSub.2.2.1, hNeg.1, hNeg.2.1⟩

/-- info: 'W105Kintex7BitExactWidthSound.minimalWidth_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms minimalWidth_tight

/--
info: 'W105Kintex7BitExactWidthSound.narrower_width_pigeonhole_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms narrower_width_pigeonhole_collision

/-- info: 'W105Kintex7BitExactWidthSound.k7RangeAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k7RangeAdd_sound

/-- info: 'W105Kintex7BitExactWidthSound.k7RangeSub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k7RangeSub_sound

/-- info: 'W105Kintex7BitExactWidthSound.k7RangeWiden_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k7RangeWiden_sound

/--
info: 'W105Kintex7BitExactWidthSound.w105_kintex7_bit_exact_width_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms w105_kintex7_bit_exact_width_sound

end W105Kintex7BitExactWidthSound
