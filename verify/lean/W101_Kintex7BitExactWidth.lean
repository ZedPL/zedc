/-!
# Kintex-7 Exact Bit-Width Synthesis for Zed Integer Range Types (`int[lo..=hi]`)

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero axioms)
proving exact bit-width synthesis `bits(lo, hi)` for Zed integer range types
`int[lo..=hi]`, Kintex-7 `CARRY4` primitive count `ceil(w / 4)`, zero overflow
within `[lo, hi]`, exact minimality (tightness), and range-preserving arithmetic.
-/

namespace W101Kintex7BitExactWidth

/-! ## 1. Unsigned Natural Bit-Width Function -/

/-- Structurally recursive helper computing the exact unsigned bit-width of `n`
    with fuel `fuel ≥ n`. -/
def natBitsAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => 1 + natBitsAux fuel ((n + 1) / 2)

/-- Exact minimum number of unsigned bits needed to represent all values in `0..=n`. -/
def natBits (n : Nat) : Nat := natBitsAux n n

/-- Soundness of `natBitsAux` whenever `n ≤ fuel`. -/
private theorem natBitsAux_sound : ∀ fuel n : Nat, n ≤ fuel → n < 2 ^ natBitsAux fuel n
  | 0, n, h => by
    have hn : n = 0 := by omega
    subst hn
    simp [natBitsAux]
  | fuel + 1, 0, _ => by
    simp [natBitsAux]
  | fuel + 1, m + 1, h => by
    have hdiv_le : (m + 1) / 2 ≤ fuel := by omega
    have hsub : (m + 1) / 2 < 2 ^ natBitsAux fuel ((m + 1) / 2) :=
      natBitsAux_sound fuel ((m + 1) / 2) hdiv_le
    rw [natBitsAux, Nat.pow_add, Nat.pow_one]
    omega

/-- Minimality of `natBitsAux` whenever `n ≤ fuel`. -/
private theorem natBitsAux_minimal :
    ∀ fuel n w : Nat, n ≤ fuel → n < 2 ^ w → natBitsAux fuel n ≤ w
  | 0, n, _, h, _ => by
    have hn : n = 0 := by omega
    subst hn
    simp [natBitsAux]
  | _ + 1, 0, _, _, _ => by
    simp [natBitsAux]
  | fuel + 1, m + 1, 0, _, hw => by
    simp at hw
  | fuel + 1, m + 1, k + 1, h, hw => by
    have hdiv_le : (m + 1) / 2 ≤ fuel := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_lt : (m + 1) / 2 < 2 ^ k := by omega
    have hsub : natBitsAux fuel ((m + 1) / 2) ≤ k :=
      natBitsAux_minimal fuel ((m + 1) / 2) k hdiv_le hdiv_lt
    rw [natBitsAux]
    omega

/-- Every natural number `n` is strictly bounded by `2 ^ natBits n`. -/
theorem natBits_sound (n : Nat) : n < 2 ^ natBits n :=
  natBitsAux_sound n n (Nat.le_refl n)

/-- Exact tightness: any unsigned bit-width `w` that holds `n` is at least `natBits n`. -/
theorem natBits_minimal (n w : Nat) (hw : n < 2 ^ w) : natBits n ≤ w :=
  natBitsAux_minimal n n w (Nat.le_refl n) hw

/-- Monotonicity of `natBits`: larger upper bounds require at least as many bits. -/
theorem natBits_mono {a b : Nat} (h : a ≤ b) : natBits a ≤ natBits b :=
  natBits_minimal a (natBits b) (Nat.lt_of_le_of_lt h (natBits_sound b))

/-- Exact characterization of `natBits` on powers of two minus one: `natBits (2^k - 1) = k`. -/
theorem natBits_pow_pred (k : Nat) : natBits (2 ^ k - 1) = k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hle : natBits (2 ^ k - 1) ≤ k := natBits_minimal (2 ^ k - 1) k (by omega)
  cases k with
  | zero =>
    simp [natBits, natBitsAux]
  | succ j =>
    have hge : j + 1 ≤ natBits (2 ^ (j + 1) - 1) := by
      apply Nat.le_of_not_lt
      intro hlt
      have hle_j : natBits (2 ^ (j + 1) - 1) ≤ j := by omega
      have hpow_le : 2 ^ natBits (2 ^ (j + 1) - 1) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by decide) hle_j
      have hlt_pow : 2 ^ (j + 1) - 1 < 2 ^ natBits (2 ^ (j + 1) - 1) := natBits_sound _
      have hpow_succ : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos_j : 0 < 2 ^ j := Nat.two_pow_pos j
      omega
    omega

/-! ## 2. Exact Bit-Width Synthesis `bits(lo, hi)` for `int[lo..=hi]` -/

/-- Whether range `[lo, hi]` requires signed two's-complement representation. -/
def isSignedRange (lo : Int) : Bool := lo < 0

/--
Exact minimum bit-width `bits(lo, hi)` synthesized for Zed range type `int[lo..=hi]`:
- If `hi < lo` (empty range), `0` bits.
- If `0 ≤ lo` (unsigned range), `natBits hi.toNat`.
- If `lo < 0` (signed two's-complement range), `1 + max (natBits (-lo - 1).toNat) (natBits hi.toNat)`.
-/
def bits (lo hi : Int) : Nat :=
  if hi < lo then
    0
  else if lo < 0 then
    1 + max (natBits (-lo - 1).toNat) (natBits hi.toNat)
  else
    natBits hi.toNat

/-- Concrete theorem: `bits(0, 7) = 3` for `int[0..=7]`. -/
theorem bits_0_7 : bits 0 7 = 3 := by decide

/-- Concrete theorem: `bits(0, 255) = 8` for `int[0..=255]`. -/
theorem bits_0_255 : bits 0 255 = 8 := by decide

/-- Additional canonical Zed range widths (unsigned and signed). -/
theorem bits_canonical_examples :
    bits 0 0 = 0 ∧
    bits 0 1 = 1 ∧
    bits 0 15 = 4 ∧
    bits 0 16 = 5 ∧
    bits 0 65535 = 16 ∧
    bits (-1) 0 = 1 ∧
    bits (-8) 7 = 4 ∧
    bits (-128) 127 = 8 ∧
    bits (-129) 127 = 9 := by
  decide

/-- Any non-empty signed range synthesizes at least 1 bit (the sign bit). -/
theorem bits_signed_pos {lo hi : Int} (hlo : lo < 0) (hle : lo ≤ hi) : 1 ≤ bits lo hi := by
  unfold bits
  have hnot : ¬ (hi < lo) := by omega
  simp [hnot, hlo]

/-! ## 3. Zero-Overflow Representation & Wraparound-Free Encoding -/

/-- Representability of integer `x` in `w` unsigned bits: `0 ≤ x < 2^w`. -/
def fitsUnsigned (w : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ x < (2 ^ w : Int)

/-- Representability of integer `x` in `w` signed two's-complement bits (`w ≥ 1`):
    `-2^(w - 1) ≤ x < 2^(w - 1)`. -/
def fitsSigned (w : Nat) (x : Int) : Prop :=
  1 ≤ w ∧ -((2 ^ (w - 1) : Nat) : Int) ≤ x ∧ x < ((2 ^ (w - 1) : Nat) : Int)

/-- Unified representability predicate matching the synthesized signedness of `[lo, hi]`. -/
def fitsRangeWidth (lo : Int) (w : Nat) (x : Int) : Prop :=
  if lo < 0 then fitsSigned w x else fitsUnsigned w x

/-- Unsigned `w`-bit modular hardware encoding (`x mod 2^w`). -/
def encodeUnsigned (w : Nat) (x : Int) : Nat :=
  x.toNat % 2 ^ w

/-- Unsigned `w`-bit hardware decoding back to `Int`. -/
def decodeUnsigned (u : Nat) : Int :=
  (u : Int)

/-- Signed `w`-bit two's-complement hardware encoding (`x mod 2^w` in `0..2^w - 1`). -/
def encodeSigned (w : Nat) (x : Int) : Nat :=
  (x % (2 ^ w : Int)).toNat

/-- Signed `w`-bit two's-complement hardware decoding back to `Int`. -/
def decodeSigned (w : Nat) (u : Nat) : Int :=
  if u < 2 ^ (w - 1) then
    (u : Int)
  else
    (u : Int) - ((2 ^ w : Nat) : Int)

/-- Zero overflow for unsigned ranges: every `x ∈ [lo, hi]` with `0 ≤ lo` fits in `bits lo hi` bits. -/
theorem zero_overflow_unsigned {lo hi x : Int}
    (hlo : 0 ≤ lo) (hlo_x : lo ≤ x) (hx_hi : x ≤ hi) :
    fitsUnsigned (bits lo hi) x := by
  have hnot_lt : ¬ (hi < lo) := by omega
  have hnot_neg : ¬ (lo < 0) := by omega
  have hbits : bits lo hi = natBits hi.toNat := by
    unfold bits
    simp [hnot_lt, hnot_neg]
  rw [hbits]
  refine ⟨by omega, ?_⟩
  have hbound : hi.toNat < 2 ^ natBits hi.toNat := natBits_sound hi.toNat
  have hhi_nonneg : 0 ≤ hi := by omega
  have hhi_eq : (hi.toNat : Int) = hi := Int.toNat_of_nonneg hhi_nonneg
  have hcast : ((2 ^ natBits hi.toNat : Nat) : Int) = (2 ^ natBits hi.toNat : Int) := by
    simp
  omega

/-- Zero wraparound for unsigned hardware encoding within `[lo, hi]`. -/
theorem encode_decode_unsigned_exact {lo hi x : Int}
    (hlo : 0 ≤ lo) (hlo_x : lo ≤ x) (hx_hi : x ≤ hi) :
    decodeUnsigned (encodeUnsigned (bits lo hi) x) = x := by
  have hfit := zero_overflow_unsigned hlo hlo_x hx_hi
  rcases hfit with ⟨hx0, hxlt⟩
  unfold decodeUnsigned encodeUnsigned
  have hx_eq : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
  have hlt_nat : x.toNat < 2 ^ bits lo hi := by
    have hcast : ((2 ^ bits lo hi : Nat) : Int) = (2 ^ bits lo hi : Int) := by simp
    omega
  rw [Nat.mod_eq_of_lt hlt_nat]
  exact hx_eq

/-- Zero overflow for signed ranges: every `x ∈ [lo, hi]` with `lo < 0` fits in `bits lo hi` bits. -/
theorem zero_overflow_signed {lo hi x : Int}
    (hlo : lo < 0) (hlo_x : lo ≤ x) (hx_hi : x ≤ hi) :
    fitsSigned (bits lo hi) x := by
  have hnot_lt : ¬ (hi < lo) := by omega
  have hbits : bits lo hi = 1 + max (natBits (-lo - 1).toNat) (natBits hi.toNat) := by
    unfold bits
    simp [hnot_lt, hlo]
  rw [hbits]
  let k := max (natBits (-lo - 1).toNat) (natBits hi.toNat)
  change fitsSigned (1 + k) x
  refine ⟨by omega, ?_, ?_⟩
  · have hsub_eq : 1 + k - 1 = k := by omega
    rw [hsub_eq]
    have hlo_nat : (-lo - 1).toNat < 2 ^ natBits (-lo - 1).toNat := natBits_sound _
    have hpow_le : 2 ^ natBits (-lo - 1).toNat ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hlo_nonneg : 0 ≤ -lo - 1 := by omega
    have hlo_eq : ((-lo - 1).toNat : Int) = -lo - 1 := Int.toNat_of_nonneg hlo_nonneg
    omega
  · have hsub_eq : 1 + k - 1 = k := by omega
    rw [hsub_eq]
    by_cases hhi0 : 0 ≤ hi
    · have hhi_nat : hi.toNat < 2 ^ natBits hi.toNat := natBits_sound _
      have hpow_le : 2 ^ natBits hi.toNat ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      have hhi_eq : (hi.toNat : Int) = hi := Int.toNat_of_nonneg hhi0
      omega
    · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega

/-- Signed `w`-bit two's-complement encode/decode is exact for any value satisfying `fitsSigned w x`. -/
theorem decodeSigned_encodeSigned_of_fits {w : Nat} {x : Int} (hfit : fitsSigned w x) :
    decodeSigned w (encodeSigned w x) = x := by
  rcases hfit with ⟨hw1, hlow, hhigh⟩
  have hpow_split : 2 ^ w = 2 * 2 ^ (w - 1) := by
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
      _ = 2 ^ (w - 1) * 2 := Nat.pow_succ 2 (w - 1)
      _ = 2 * 2 ^ (w - 1) := Nat.mul_comm _ _
  have hcast_w : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  have hpow_int : (2 ^ w : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    rw [← hcast_w, hpow_split]
    omega
  unfold decodeSigned encodeSigned
  by_cases hx0 : 0 ≤ x
  · have hmod : x % (2 ^ w : Int) = x := by
      apply Int.emod_eq_of_lt hx0
      omega
    rw [hmod]
    have hx_eq : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
    have hlt_half : x.toNat < 2 ^ (w - 1) := by omega
    simp [hlt_half, hx_eq]
  · have hshift_nonneg : 0 ≤ x + (2 ^ w : Int) := by omega
    have hshift_lt : x + (2 ^ w : Int) < (2 ^ w : Int) := by omega
    have hmod : x % (2 ^ w : Int) = x + (2 ^ w : Int) := by
      have h1 : (x + (2 ^ w : Int)) % (2 ^ w : Int) = x % (2 ^ w : Int) :=
        Int.add_emod_right x (2 ^ w : Int)
      rw [← h1]
      exact Int.emod_eq_of_lt hshift_nonneg hshift_lt
    rw [hmod]
    have hto_eq : ((x + (2 ^ w : Int)).toNat : Int) = x + (2 ^ w : Int) :=
      Int.toNat_of_nonneg hshift_nonneg
    have hge_half : ¬ ((x + (2 ^ w : Int)).toNat < 2 ^ (w - 1)) := by omega
    simp [hge_half, hto_eq, hcast_w]

/-- Zero wraparound for signed two's-complement hardware encoding within `[lo, hi]`. -/
theorem encode_decode_signed_exact {lo hi x : Int}
    (hlo : lo < 0) (hlo_x : lo ≤ x) (hx_hi : x ≤ hi) :
    decodeSigned (bits lo hi) (encodeSigned (bits lo hi) x) = x :=
  decodeSigned_encodeSigned_of_fits (zero_overflow_signed hlo hlo_x hx_hi)

/-- Master zero-overflow theorem: every `x ∈ [lo, hi]` fits in `bits lo hi` with zero overflow. -/
theorem zero_overflow_in_range {lo hi x : Int} (hlo_x : lo ≤ x) (hx_hi : x ≤ hi) :
    fitsRangeWidth lo (bits lo hi) x := by
  unfold fitsRangeWidth
  by_cases hneg : lo < 0
  · simp [hneg]
    exact zero_overflow_signed hneg hlo_x hx_hi
  · simp [hneg]
    exact zero_overflow_unsigned (by omega) hlo_x hx_hi

/-! ## 4. Exact Tightness (Minimality) of `bits(lo, hi)` -/

/-- No smaller unsigned width `w < bits lo hi` can represent all of `[lo, hi]` when `0 ≤ lo ≤ hi`. -/
theorem bits_tight_unsigned {lo hi : Int} {w : Nat}
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hfit : ∀ x : Int, lo ≤ x → x ≤ hi → fitsUnsigned w x) :
    bits lo hi ≤ w := by
  have hnot_lt : ¬ (hi < lo) := by omega
  have hnot_neg : ¬ (lo < 0) := by omega
  have hbits : bits lo hi = natBits hi.toNat := by
    unfold bits
    simp [hnot_lt, hnot_neg]
  rw [hbits]
  have hhi_fit := hfit hi hle (Int.le_refl hi)
  have hhi_nonneg : 0 ≤ hi := by omega
  have hhi_eq : (hi.toNat : Int) = hi := Int.toNat_of_nonneg hhi_nonneg
  have hcast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  have hlt_nat : hi.toNat < 2 ^ w := by
    rcases hhi_fit with ⟨_, hlt⟩
    omega
  exact natBits_minimal hi.toNat w hlt_nat

/-- No smaller signed width `w < bits lo hi` can represent all of `[lo, hi]` when `lo < 0 ∧ lo ≤ hi`. -/
theorem bits_tight_signed {lo hi : Int} {w : Nat}
    (hlo : lo < 0) (hle : lo ≤ hi) (hfit : ∀ x : Int, lo ≤ x → x ≤ hi → fitsSigned w x) :
    bits lo hi ≤ w := by
  have hnot_lt : ¬ (hi < lo) := by omega
  have hbits : bits lo hi = 1 + max (natBits (-lo - 1).toNat) (natBits hi.toNat) := by
    unfold bits
    simp [hnot_lt, hlo]
  rw [hbits]
  have hlo_fit := hfit lo (Int.le_refl lo) hle
  have hhi_fit := hfit hi hle (Int.le_refl hi)
  rcases hlo_fit with ⟨hw1, hlo_bound, _⟩
  rcases hhi_fit with ⟨_, _, hhi_bound⟩
  have hlo_nonneg : 0 ≤ -lo - 1 := by omega
  have hlo_eq : ((-lo - 1).toNat : Int) = -lo - 1 := Int.toNat_of_nonneg hlo_nonneg
  have hlo_nat : (-lo - 1).toNat < 2 ^ (w - 1) := by omega
  have h1 : natBits (-lo - 1).toNat ≤ w - 1 := natBits_minimal _ (w - 1) hlo_nat
  have h2 : natBits hi.toNat ≤ w - 1 := by
    by_cases hhi0 : 0 ≤ hi
    · have hhi_eq : (hi.toNat : Int) = hi := Int.toNat_of_nonneg hhi0
      have hhi_nat : hi.toNat < 2 ^ (w - 1) := by omega
      exact natBits_minimal hi.toNat (w - 1) hhi_nat
    · have hzero : hi.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      simp [hzero, natBits, natBitsAux]
  omega

/-- Master exactness theorem: `bits lo hi` is the exact minimum width for `[lo, hi]`. -/
theorem bits_minimal {lo hi : Int} {w : Nat}
    (hle : lo ≤ hi) (hfit : ∀ x : Int, lo ≤ x → x ≤ hi → fitsRangeWidth lo w x) :
    bits lo hi ≤ w := by
  by_cases hneg : lo < 0
  · apply bits_tight_signed hneg hle
    intro x hx1 hx2
    have h := hfit x hx1 hx2
    unfold fitsRangeWidth at h
    simpa [hneg] using h
  · apply bits_tight_unsigned (by omega) hle
    intro x hx1 hx2
    have h := hfit x hx1 hx2
    unfold fitsRangeWidth at h
    simpa [hneg] using h

/-! ## 5. Kintex-7 `CARRY4` Primitive Count `ceil(w / 4)` -/

/-- Exact Kintex-7 `CARRY4` primitive count for a `w`-bit adder/subtractor: `ceil(w / 4)`. -/
def carry4Count (w : Nat) : Nat := (w + 3) / 4

/-- Zero width uses zero `CARRY4` primitives. -/
theorem carry4Count_zero : carry4Count 0 = 0 := by decide

/-- Positive width requires at least one `CARRY4` primitive. -/
theorem carry4Count_pos_iff (w : Nat) : 0 < carry4Count w ↔ 0 < w := by
  unfold carry4Count
  omega

/-- Coverage: `carry4Count w` Kintex-7 `CARRY4` primitives provide at least `w` carry lanes. -/
theorem carry4Count_covers (w : Nat) : w ≤ 4 * carry4Count w := by
  unfold carry4Count
  omega

/-- Tightness: `carry4Count w` leaves strictly fewer than 4 unused lanes (no redundant `CARRY4`). -/
theorem carry4Count_tight (w : Nat) : 4 * carry4Count w < w + 4 := by
  unfold carry4Count
  omega

/-- Exact ceiling optimality: any `k` `CARRY4` slices covering `w` bits satisfy `carry4Count w ≤ k`. -/
theorem carry4Count_minimal (w k : Nat) (h : w ≤ 4 * k) : carry4Count w ≤ k := by
  unfold carry4Count
  omega

/-- Monotonicity of `carry4Count` in bit-width `w`. -/
theorem carry4Count_mono {w1 w2 : Nat} (h : w1 ≤ w2) : carry4Count w1 ≤ carry4Count w2 := by
  unfold carry4Count
  omega

/-- Exact `CARRY4` counts for `int[0..=7]`, `int[0..=255]`, and key width boundaries. -/
theorem carry4Count_examples :
    carry4Count (bits 0 7) = 1 ∧
    carry4Count (bits 0 255) = 2 ∧
    carry4Count (bits (-128) 127) = 2 ∧
    carry4Count (bits 0 15) = 1 ∧
    carry4Count (bits 0 16) = 2 ∧
    carry4Count (bits 0 65535) = 4 ∧
    carry4Count 64 = 16 := by
  decide

/-- Kintex-7 `CARRY4` savings vs naive 64-bit widening for `int[0..=7]` and `int[0..=255]`. -/
theorem carry4Count_savings_vs_64bit :
    carry4Count 64 - carry4Count (bits 0 7) = 15 ∧
    carry4Count 64 - carry4Count (bits 0 255) = 14 := by
  decide

/-! ## 6. Range-Synthesized Arithmetic Soundness (Zero Overflow) -/

/-- Addition over Zed range types `int[lo1..=hi1] + int[lo2..=hi2]` never overflows
    its synthesized bit-width `bits (lo1 + lo2) (hi1 + hi2)`. -/
theorem add_zero_overflow {lo1 hi1 lo2 hi2 a b : Int}
    (ha1 : lo1 ≤ a) (ha2 : a ≤ hi1) (hb1 : lo2 ≤ b) (hb2 : b ≤ hi2) :
    fitsRangeWidth (lo1 + lo2) (bits (lo1 + lo2) (hi1 + hi2)) (a + b) :=
  zero_overflow_in_range (by omega) (by omega)

/-- Unsigned sum width growth bound: adding two unsigned ranges increases width by at most 1 bit. -/
theorem bits_add_unsigned_le {lo1 hi1 lo2 hi2 : Int}
    (hlo1 : 0 ≤ lo1) (hle1 : lo1 ≤ hi1) (hlo2 : 0 ≤ lo2) (hle2 : lo2 ≤ hi2) :
    bits (lo1 + lo2) (hi1 + hi2) ≤ max (bits lo1 hi1) (bits lo2 hi2) + 1 := by
  have h1 : bits lo1 hi1 = natBits hi1.toNat := by
    unfold bits; simp [show ¬ (hi1 < lo1) by omega, show ¬ (lo1 < 0) by omega]
  have h2 : bits lo2 hi2 = natBits hi2.toNat := by
    unfold bits; simp [show ¬ (hi2 < lo2) by omega, show ¬ (lo2 < 0) by omega]
  have h12 : bits (lo1 + lo2) (hi1 + hi2) = natBits (hi1 + hi2).toNat := by
    unfold bits; simp [show ¬ (hi1 + hi2 < lo1 + lo2) by omega, show ¬ (lo1 + lo2 < 0) by omega]
  rw [h1, h2, h12]
  let w := max (natBits hi1.toNat) (natBits hi2.toNat)
  change natBits (hi1 + hi2).toNat ≤ w + 1
  apply natBits_minimal
  have hb1 : hi1.toNat < 2 ^ natBits hi1.toNat := natBits_sound hi1.toNat
  have hb2 : hi2.toNat < 2 ^ natBits hi2.toNat := natBits_sound hi2.toNat
  have hp1 : 2 ^ natBits hi1.toNat ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hp2 : 2 ^ natBits hi2.toNat ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  have hsum_nat : (hi1 + hi2).toNat = hi1.toNat + hi2.toNat := by
    have hhi1 : 0 ≤ hi1 := by omega
    have hhi2 : 0 ≤ hi2 := by omega
    omega
  have hpow_succ : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by
    rw [Nat.pow_succ]
    omega
  omega

/-- Complete end-to-end synthesis certificate for `int[lo..=hi]` on Kintex-7. -/
theorem kintex7_exact_width_certificate {lo hi : Int} (hle : lo ≤ hi) :
    (∀ x : Int, lo ≤ x → x ≤ hi → fitsRangeWidth lo (bits lo hi) x) ∧
    (∀ w : Nat, (∀ x : Int, lo ≤ x → x ≤ hi → fitsRangeWidth lo w x) → bits lo hi ≤ w) ∧
    (bits lo hi ≤ 4 * carry4Count (bits lo hi)) ∧
    (4 * carry4Count (bits lo hi) < bits lo hi + 4) :=
  ⟨fun _ h1 h2 => zero_overflow_in_range h1 h2,
   fun _ hfit => bits_minimal hle hfit,
   carry4Count_covers (bits lo hi),
   carry4Count_tight (bits lo hi)⟩

end W101Kintex7BitExactWidth
