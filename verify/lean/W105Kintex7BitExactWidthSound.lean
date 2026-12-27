/-!
# Kintex-7 Bit-Exact Integer Range Type `int[lo..=hi]` Value-Based Width & Encoding Soundness

Standalone zero-trust Lean 4.36.0 formalization (zero imports, zero custom axioms, zero `sorry`)
matching `zed/backend/fpga_kintex7/kintex7_carry4_arbwidth.zed` (`carry4_width_for_range`,
`c4_unsigned_bits_for_max`, `c4_signed_bits_for_range`) and `verify/lean/W101_Kintex7BitExactWidth.lean`.
Proves value-based minimal bit-width (with minimum 1 bit for `int[0..=0]`), explicit unsigned vs.
two's-complement encoding (`BitEncoding`), bit-exact `encode`/`decode` round-trip, tightness,
`CARRY4` chain count `ceil(w / 4)`, and overflow-free range arithmetic (`add`, `sub`, `widen`).
-/

namespace W105Kintex7BitExactWidthSound

/-! ## 1. Unsigned Bit-Width `natBits` -/

def natBitsAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => 1 + natBitsAux fuel ((n + 1) / 2)

def natBits (n : Nat) : Nat := natBitsAux n n

private theorem natBitsAux_sound : ∀ fuel n : Nat, n ≤ fuel → n < 2 ^ natBitsAux fuel n
  | 0, n, h => by
      have hn : n = 0 := by omega
      subst hn; simp [natBitsAux]
  | _ + 1, 0, _ => by simp [natBitsAux]
  | fuel + 1, m + 1, h => by
      have hsub := natBitsAux_sound fuel ((m + 1) / 2) (by omega)
      rw [natBitsAux, Nat.pow_add, Nat.pow_one]; omega

private theorem natBitsAux_minimal :
    ∀ fuel n w : Nat, n ≤ fuel → n < 2 ^ w → natBitsAux fuel n ≤ w
  | 0, n, _, h, _ => by
      have hn : n = 0 := by omega
      subst hn; simp [natBitsAux]
  | _ + 1, 0, _, _, _ => by simp [natBitsAux]
  | _ + 1, _ + 1, 0, _, hw => by simp at hw
  | fuel + 1, m + 1, k + 1, h, hw => by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub := natBitsAux_minimal fuel ((m + 1) / 2) k (by omega) (by omega)
      rw [natBitsAux]; omega

theorem natBits_sound (n : Nat) : n < 2 ^ natBits n := natBitsAux_sound n n (Nat.le_refl n)
theorem natBits_minimal (n w : Nat) (hw : n < 2 ^ w) : natBits n ≤ w :=
  natBitsAux_minimal n n w (Nat.le_refl n) hw
theorem natBits_mono {a b : Nat} (h : a ≤ b) : natBits a ≤ natBits b :=
  natBits_minimal a (natBits b) (Nat.lt_of_le_of_lt h (natBits_sound b))

/-! ## 2. Range Types, Explicit `BitEncoding`, and Value-Based `minimalWidth` -/

structure IntRange where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def IntRange.Valid (r : IntRange) : Prop := r.lo ≤ r.hi
def IntRange.Contains (r : IntRange) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi

/-- Wire representation encoding paired with every synthesized bit-width. -/
inductive BitEncoding where
  | unsigned
  | signedTwosComp
  deriving Repr, DecidableEq

/-- Compiler encoding choice: signed two's complement iff `lo < 0`, else unsigned. -/
def rangeEncoding (r : IntRange) : BitEncoding :=
  if r.lo < 0 then .signedTwosComp else .unsigned

/-- Value-based minimal wire width matching `carry4_width_for_range` (`width ≥ 1` for all valid ranges,
    including `int[0..=0]` → 1 unsigned bit and `int[-1..=0]` → 1 signed bit). -/
def minimalWidth (r : IntRange) : Nat :=
  if r.lo < 0 then
    1 + max (natBits (-r.lo - 1).toNat) (natBits r.hi.toNat)
  else
    max 1 (natBits r.hi.toNat)

/-- Hardware specification pairing exact width with its required bit encoding. -/
def widthAndEncoding (r : IntRange) : Nat × BitEncoding :=
  (minimalWidth r, rangeEncoding r)

theorem minimalWidth_pos (r : IntRange) : 1 ≤ minimalWidth r := by
  unfold minimalWidth; split <;> omega

/-- Representability of integer `x` in `w ≥ 1` bits under explicit `BitEncoding`. -/
def fits (enc : BitEncoding) (w : Nat) (x : Int) : Prop :=
  match enc with
  | .unsigned => 1 ≤ w ∧ 0 ≤ x ∧ x < ((2 ^ w : Nat) : Int)
  | .signedTwosComp => 1 ≤ w ∧ -((2 ^ (w - 1) : Nat) : Int) ≤ x ∧ x < ((2 ^ (w - 1) : Nat) : Int)

/-- Modular `w`-bit hardware encoding (`x mod 2^w`). -/
def encode (enc : BitEncoding) (w : Nat) (x : Int) : Nat :=
  match enc with
  | .unsigned => x.toNat % 2 ^ w
  | .signedTwosComp => (x % ((2 ^ w : Nat) : Int)).toNat

/-- Hardware decoding back to `Int`, parameterized by `BitEncoding`. -/
def decode (enc : BitEncoding) (w : Nat) (u : Nat) : Int :=
  match enc with
  | .unsigned => (u : Int)
  | .signedTwosComp =>
      if u < 2 ^ (w - 1) then (u : Int) else (u : Int) - ((2 ^ w : Nat) : Int)

theorem encode_lt_pow2 (enc : BitEncoding) (w : Nat) (x : Int) :
    encode enc w x < 2 ^ w := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  cases enc with
  | unsigned => exact Nat.mod_lt _ hpos
  | signedTwosComp =>
      simp only [encode]
      have h1 : 0 ≤ x % ((2 ^ w : Nat) : Int) := Int.emod_nonneg x (by omega)
      have h2 : x % ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.emod_lt_of_pos x (by omega)
      omega

theorem decode_encode_of_fits {enc : BitEncoding} {w : Nat} {x : Int}
    (hf : fits enc w x) : decode enc w (encode enc w x) = x := by
  cases enc with
  | unsigned =>
      rcases hf with ⟨_, h0, hlt⟩
      simp only [encode, decode]
      have hmod : x.toNat % 2 ^ w = x.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
  | signedTwosComp =>
      rcases hf with ⟨hw1, hlo, hhi⟩
      have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
        cases w with
        | zero => omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      simp only [encode, decode]
      by_cases hx : 0 ≤ x
      · have hmod : x % ((2 ^ w : Nat) : Int) = x := Int.emod_eq_of_lt hx (by omega)
        simp only [hmod]
        have hlt : x.toNat < 2 ^ (w - 1) := by omega
        simp [hlt]; omega
      · have hmod : x % ((2 ^ w : Nat) : Int) = x + ((2 ^ w : Nat) : Int) := by
          have h1 : (x + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) = x % ((2 ^ w : Nat) : Int) :=
            Int.add_emod_right x ((2 ^ w : Nat) : Int)
          rw [← h1]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        simp only [hmod]
        have hge : ¬ (x + ((2 ^ w : Nat) : Int)).toNat < 2 ^ (w - 1) := by omega
        simp only [hge, ↓reduceIte]; omega

/-! ## 3. Soundness & Tightness of `minimalWidth` with Explicit `rangeEncoding` -/

theorem minimalWidth_fits {r : IntRange} (_hv : r.Valid) {x : Int} (hx : r.Contains x) :
    fits (rangeEncoding r) (minimalWidth r) x := by
  rcases hx with ⟨hlo, hhi⟩
  unfold rangeEncoding minimalWidth
  split
  · next hneg =>
      refine ⟨by omega, ?_, ?_⟩
      · have h1 := natBits_sound (-r.lo - 1).toNat
        have hle : natBits (-r.lo - 1).toNat ≤ max (natBits (-r.lo - 1).toNat) (natBits r.hi.toNat) :=
          Nat.le_max_left _ _
        have hp : 2 ^ natBits (-r.lo - 1).toNat ≤ 2 ^ max (natBits (-r.lo - 1).toNat) (natBits r.hi.toNat) :=
          Nat.pow_le_pow_right (by decide) hle
        simp only [Nat.add_sub_cancel_left]; omega
      · have h2 := natBits_sound r.hi.toNat
        have hle : natBits r.hi.toNat ≤ max (natBits (-r.lo - 1).toNat) (natBits r.hi.toNat) :=
          Nat.le_max_right _ _
        have hp : 2 ^ natBits r.hi.toNat ≤ 2 ^ max (natBits (-r.lo - 1).toNat) (natBits r.hi.toNat) :=
          Nat.pow_le_pow_right (by decide) hle
        simp only [Nat.add_sub_cancel_left]; omega
  · next hnn =>
      have h1 := natBits_sound r.hi.toNat
      have hp : 2 ^ natBits r.hi.toNat ≤ 2 ^ max 1 (natBits r.hi.toNat) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right 1 _)
      refine ⟨Nat.le_max_left 1 _, by omega, by omega⟩

theorem minimalWidth_roundtrip {r : IntRange} (hv : r.Valid) {x : Int} (hx : r.Contains x) :
    decode (rangeEncoding r) (minimalWidth r) (encode (rangeEncoding r) (minimalWidth r) x) = x :=
  decode_encode_of_fits (minimalWidth_fits hv hx)

/-- Tightness: any valid width `w ≥ 1` representing every `x ∈ r` under `rangeEncoding r`
    must satisfy `minimalWidth r ≤ w`. -/
theorem minimalWidth_tight {r : IntRange} (hv : r.Valid) (w : Nat)
    (hAll : ∀ x, r.Contains x → fits (rangeEncoding r) w x) :
    minimalWidth r ≤ w := by
  have hloFit := hAll r.lo ⟨Int.le_refl _, hv⟩
  have hhiFit := hAll r.hi ⟨hv, Int.le_refl _⟩
  unfold rangeEncoding minimalWidth at *
  by_cases hneg : r.lo < 0
  · simp only [hneg, ↓reduceIte] at hloFit hhiFit ⊢
    rcases hloFit with ⟨hw1, hloB, _⟩
    rcases hhiFit with ⟨_, _, hhiB⟩
    have hb1 : natBits (-r.lo - 1).toNat ≤ w - 1 := natBits_minimal _ (w - 1) (by omega)
    have hb2 : natBits r.hi.toNat ≤ w - 1 := natBits_minimal _ (w - 1) (by omega)
    omega
  · simp only [hneg, ↓reduceIte] at hloFit hhiFit ⊢
    rcases hhiFit with ⟨hw1, _, hhiB⟩
    have hb : natBits r.hi.toNat ≤ w := natBits_minimal _ w (by omega)
    omega

/-! ## 4. `CARRY4` Chain Count & Overflow-Free Range Arithmetic (`add`, `sub`, `widen`) -/

def carry4Count (w : Nat) : Nat := (w + 3) / 4

theorem carry4Count_covers (w : Nat) : w ≤ 4 * carry4Count w := by unfold carry4Count; omega
theorem carry4Count_minimal (w k : Nat) (hk : w ≤ 4 * k) : carry4Count w ≤ k := by
  unfold carry4Count; omega

def addRange (r1 r2 : IntRange) : IntRange := ⟨r1.lo + r2.lo, r1.hi + r2.hi⟩
def subRange (r1 r2 : IntRange) : IntRange := ⟨r1.lo - r2.hi, r1.hi - r2.lo⟩

theorem k7RangeAdd_sound {r1 r2 : IntRange} (hv1 : r1.Valid) (hv2 : r2.Valid)
    {a b : Int} (ha : r1.Contains a) (hb : r2.Contains b) :
    let ro := addRange r1 r2
    ro.Contains (a + b) ∧
    decode (rangeEncoding ro) (minimalWidth ro) (encode (rangeEncoding ro) (minimalWidth ro) (a + b)) = a + b := by
  have hvo : (addRange r1 r2).Valid := by simp only [IntRange.Valid, addRange] at hv1 hv2 ⊢; omega
  have hmem : (addRange r1 r2).Contains (a + b) := by
    simp only [IntRange.Contains, addRange] at ha hb ⊢; omega
  exact ⟨hmem, minimalWidth_roundtrip hvo hmem⟩

theorem k7RangeSub_sound {r1 r2 : IntRange} (hv1 : r1.Valid) (hv2 : r2.Valid)
    {a b : Int} (ha : r1.Contains a) (hb : r2.Contains b) :
    let ro := subRange r1 r2
    ro.Contains (a - b) ∧
    decode (rangeEncoding ro) (minimalWidth ro) (encode (rangeEncoding ro) (minimalWidth ro) (a - b)) = a - b := by
  have hvo : (subRange r1 r2).Valid := by simp only [IntRange.Valid, subRange] at hv1 hv2 ⊢; omega
  have hmem : (subRange r1 r2).Contains (a - b) := by
    simp only [IntRange.Contains, subRange] at ha hb ⊢; omega
  exact ⟨hmem, minimalWidth_roundtrip hvo hmem⟩

theorem k7RangeWiden_sound {r1 r2 : IntRange} (hv2 : r2.Valid)
    (hsub : r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi) {x : Int} (hx : r1.Contains x) :
    r2.Contains x ∧
    decode (rangeEncoding r2) (minimalWidth r2) (encode (rangeEncoding r2) (minimalWidth r2) x) = x := by
  have hmem : r2.Contains x := by unfold IntRange.Contains at *; omega
  exact ⟨hmem, minimalWidth_roundtrip hv2 hmem⟩

/-! ## 5. Concrete Witnesses (L36) & Constructive Negative Controls -/

/-- Exact compiler-parity witnesses matching `carry4_width_for_range` in `kintex7_carry4_arbwidth.zed`. -/
theorem minimalWidth_witnesses :
    widthAndEncoding ⟨100, 101⟩ = (7, .unsigned) ∧
    widthAndEncoding ⟨0, 0⟩ = (1, .unsigned) ∧
    widthAndEncoding ⟨-1, 0⟩ = (1, .signedTwosComp) ∧
    widthAndEncoding ⟨-1, 2⟩ = (3, .signedTwosComp) ∧
    widthAndEncoding ⟨0, 255⟩ = (8, .unsigned) ∧
    widthAndEncoding ⟨-128, 127⟩ = (8, .signedTwosComp) ∧
    carry4Count (minimalWidth ⟨100, 101⟩) = 2 ∧
    carry4Count (minimalWidth ⟨-1, 2⟩) = 1 := by
  decide

/-- Encoding disambiguation: width 1 alone is ambiguous because bit `1` decodes to `1` unsigned
    (for `int[0..=0]` / `int[0..=1]`) and `-1` in two's complement (for `int[-1..=0]`). -/
theorem encoding_disambiguates_width_one :
    minimalWidth ⟨0, 0⟩ = minimalWidth ⟨-1, 0⟩ ∧
    rangeEncoding ⟨0, 0⟩ ≠ rangeEncoding ⟨-1, 0⟩ ∧
    decode .unsigned 1 1 = 1 ∧
    decode .signedTwosComp 1 1 = -1 := by
  decide

/-- Negative control: narrower offset-only widths fail value-based round-trip. -/
theorem neg_narrower_width_overflows :
    decode .unsigned 1 (encode .unsigned 1 100) ≠ 100 ∧
    decode .signedTwosComp 2 (encode .signedTwosComp 2 2) ≠ 2 := by
  decide

theorem w105_kintex7_bit_exact_width_sound :
    (∀ r : IntRange, r.Valid → ∀ x, r.Contains x →
      decode (rangeEncoding r) (minimalWidth r) (encode (rangeEncoding r) (minimalWidth r) x) = x) ∧
    (∀ r : IntRange, r.Valid → ∀ w, (∀ x, r.Contains x → fits (rangeEncoding r) w x) → minimalWidth r ≤ w) ∧
    (∀ w, w ≤ 4 * carry4Count w) :=
  ⟨fun _ hv _ hx => minimalWidth_roundtrip hv hx,
   fun _ hv w h => minimalWidth_tight hv w h,
   carry4Count_covers⟩

/--
info: 'W105Kintex7BitExactWidthSound.w105_kintex7_bit_exact_width_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms w105_kintex7_bit_exact_width_sound
/--
info: 'W105Kintex7BitExactWidthSound.minimalWidth_witnesses' does not depend on any axioms
-/
#guard_msgs in #print axioms minimalWidth_witnesses
/--
info: 'W105Kintex7BitExactWidthSound.encoding_disambiguates_width_one' does not depend on any axioms
-/
#guard_msgs in #print axioms encoding_disambiguates_width_one

end W105Kintex7BitExactWidthSound
