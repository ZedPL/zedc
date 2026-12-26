/-!
# Kintex-7 Bit-Exact Range Synthesis Soundness (`int[0..=2^k - 1]` → `k`-bit Hardware Wires)

ZedPL v0.9.1 — Pure Lean 4 Core (`Init` only, no Mathlib).
Zero-trust: verified with `lean --trust=0 -DwarningAsError=true` with zero warnings,
no unverified postulates, and no compiler/reducer escape hatches.

Proves that any refined unsigned integer range `int[0..=2^k - 1]` synthesizes losslessly
onto `k`-bit hardware wires (`k = 3`, `k = 8`, and arbitrary `k : Nat`) with:
- Exact encode/decode roundtrip (zero wraparound distortion) on both `BitVec k` and
  explicit `Fin k → Bool` physical wire bundles (`WireBus k`),
- Bijection (injectivity + surjectivity) between `int[0..=2^k - 1]` and `k`-bit wire states,
- Exact order preservation and zero-extension invariance to wider buses (e.g., 64-bit),
- Wraparound-free hardware addition, subtraction, and multiplication within range,
- Sharp bitwidth minimality (`k - 1` bits distorts `2^k - 1` for all `k ≥ 1`), and
- Sharp upper-boundary negative controls (`2^k` wraps to `0` on `k`-bit wires).
-/

namespace K7BitwidthExactProof

/-! ## Section 1: Refined Integer Range & Hardware Wire Models -/

/-- Inclusive unsigned integer range `int[lo..=hi]` with `lo ≤ hi`. -/
structure IntRange where
  lo    : Nat
  hi    : Nat
  valid : lo ≤ hi
  deriving DecidableEq, Repr

/-- Membership predicate `x ∈ int[r.lo..=r.hi]`. -/
def InRange (r : IntRange) (x : Nat) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

/-- Exact `k`-bit unsigned range `int[0..=2^k - 1]`. -/
def pow2Range (k : Nat) : IntRange :=
  ⟨0, 2 ^ k - 1, Nat.zero_le _⟩

/-- Specification of a synthesized `k`-bit hardware wire bus. -/
structure WireSpec where
  width : Nat
  deriving DecidableEq, Repr

/-- Number of distinct bit patterns carried by a wire bus of width `w.width`. -/
def WireSpec.capacity (w : WireSpec) : Nat :=
  2 ^ w.width

/-- Physical `k`-bit hardware wire bundle indexed LSB-first by `Fin k`. -/
structure WireBus (k : Nat) where
  bits : Fin k → Bool

/-- Verdict produced by the bit-exact range synthesizer when targeting `width`-bit wires. -/
inductive SynthVerdict where
  | lossless (width : Nat)
  | truncated (width : Nat) (requiredStates : Nat)
  deriving DecidableEq, Repr

/-- Range-synthesis width check: lossless iff `r.hi < 2^width`. -/
def synthesizeWire (r : IntRange) (width : Nat) : SynthVerdict :=
  if r.hi < 2 ^ width then
    .lossless width
  else
    .truncated width (r.hi + 1)

/-- Convert a Boolean wire logic level to `{0, 1}`. -/
def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- Extract bit `i` (0-indexed from LSB) of natural number `x`. -/
def extractBit (x i : Nat) : Bool :=
  (x / 2 ^ i) % 2 == 1

/-- Encode a natural number onto a `k`-bit `BitVec` hardware wire. -/
def encodeWire (k : Nat) (x : Nat) : BitVec k :=
  BitVec.ofNat k x

/-- Decode a `k`-bit `BitVec` hardware wire back to its unsigned natural value. -/
def decodeWire (k : Nat) (v : BitVec k) : Nat :=
  v.toNat

/-- Encode a natural number onto a physical `k`-bit `WireBus`. -/
def encodeBus (k : Nat) (x : Nat) : WireBus k :=
  ⟨fun i => extractBit x i.val⟩

/-- LSB-first weighted sum of the first `n` wire bits. -/
def decodeBusAux : (n : Nat) → (Nat → Bool) → Nat
  | 0, _     => 0
  | m + 1, f => decodeBusAux m f + 2 ^ m * boolToNat (f m)

/-- Decode a physical `k`-bit `WireBus` to its unsigned natural value. -/
def decodeBus {k : Nat} (bus : WireBus k) : Nat :=
  decodeBusAux k (fun i => if h : i < k then bus.bits ⟨i, h⟩ else false)

/-! ## Section 2: Bit-Level Arithmetic & Physical Wire Bundle Equivalence -/

theorem boolToNat_le_one (b : Bool) : boolToNat b ≤ 1 := by
  cases b <;> decide

theorem extractBit_boolToNat (x i : Nat) : boolToNat (extractBit x i) = (x / 2 ^ i) % 2 := by
  unfold extractBit boolToNat
  have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (x / 2 ^ i) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    rfl

theorem decodeBusAux_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i < n, f i = g i) :
    decodeBusAux n f = decodeBusAux n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [decodeBusAux]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem decodeBusAux_lt (n : Nat) (f : Nat → Bool) :
    decodeBusAux n f < 2 ^ n := by
  induction n with
  | zero => simp [decodeBusAux]
  | succ m ih =>
    simp only [decodeBusAux, Nat.pow_succ]
    have hb : boolToNat (f m) ≤ 1 := boolToNat_le_one (f m)
    have hmul : 2 ^ m * boolToNat (f m) ≤ 2 ^ m := by
      calc
        2 ^ m * boolToNat (f m) ≤ 2 ^ m * 1 := Nat.mul_le_mul_left (2 ^ m) hb
        _ = 2 ^ m := Nat.mul_one (2 ^ m)
    omega

theorem mod_pow2_succ (x m : Nat) :
    x % 2 ^ (m + 1) = x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2) := by
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  have h1 : 2 ^ m * (x / 2 ^ m) + x % 2 ^ m = x := Nat.div_add_mod x (2 ^ m)
  have h2 : 2 * ((x / 2 ^ m) / 2) + (x / 2 ^ m) % 2 = x / 2 ^ m := Nat.div_add_mod (x / 2 ^ m) 2
  have hmod1 : x % 2 ^ m < 2 ^ m := Nat.mod_lt x hpos
  have hmod2 : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt (x / 2 ^ m) (by decide)
  have hrem_lt : x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2) < 2 ^ m * 2 := by
    have hle : (x / 2 ^ m) % 2 ≤ 1 := by omega
    have hmul : 2 ^ m * ((x / 2 ^ m) % 2) ≤ 2 ^ m := by
      calc
        2 ^ m * ((x / 2 ^ m) % 2) ≤ 2 ^ m * 1 := Nat.mul_le_mul_left (2 ^ m) hle
        _ = 2 ^ m := Nat.mul_one (2 ^ m)
    omega
  have hdecomp : x = (2 ^ m * 2) * ((x / 2 ^ m) / 2) + (x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2)) := by
    calc
      x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := h1.symm
      _ = 2 ^ m * (2 * ((x / 2 ^ m) / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by rw [h2]
      _ = (2 ^ m * 2) * ((x / 2 ^ m) / 2) + 2 ^ m * ((x / 2 ^ m) % 2) + x % 2 ^ m := by
          rw [Nat.mul_add, Nat.mul_assoc]
      _ = (2 ^ m * 2) * ((x / 2 ^ m) / 2) + (x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2)) := by omega
  rw [hpow]
  conv => lhs; rw [hdecomp]
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hrem_lt

theorem decodeBusAux_extractBit (k x : Nat) :
    decodeBusAux k (extractBit x) = x % 2 ^ k := by
  induction k with
  | zero =>
    simp [decodeBusAux, Nat.mod_one]
  | succ m ih =>
    simp only [decodeBusAux]
    rw [ih, extractBit_boolToNat, mod_pow2_succ]

/-- Theorem 1: Decoding a `WireBus k` always yields a value strictly below `2^k`. -/
theorem decodeBus_lt (k : Nat) (bus : WireBus k) : decodeBus bus < 2 ^ k :=
  decodeBusAux_lt k _

/-- Theorem 2: Encoding onto a physical `k`-bit `WireBus` and decoding computes exact `x % 2^k`. -/
theorem decodeBus_encodeBus (k x : Nat) : decodeBus (encodeBus k x) = x % 2 ^ k := by
  unfold decodeBus encodeBus
  rw [decodeBusAux_congr k _ (extractBit x) (fun i hi => by simp [hi])]
  exact decodeBusAux_extractBit k x

/-- Theorem 3: Physical `WireBus k` encoding/decoding is bit-identical to `BitVec k` wires. -/
theorem wireBus_bitVec_equiv (k x : Nat) :
    decodeBus (encodeBus k x) = decodeWire k (encodeWire k x) := by
  rw [decodeBus_encodeBus]
  simp [decodeWire, encodeWire]

/-! ## Section 3: Arbitrary-`k` Bit-Exact Range Synthesis Soundness -/

theorem pow2_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide : 0 < 2)

/-- Theorem 4: Membership in `int[0..=2^k - 1]` is equivalent to `x < 2^k`. -/
theorem in_pow2Range_iff_lt (k x : Nat) :
    InRange (pow2Range k) x ↔ x < 2 ^ k := by
  dsimp [InRange, pow2Range]
  have hpos : 0 < 2 ^ k := pow2_pos k
  omega

/-- Theorem 5: Arbitrary-`k` lossless roundtrip on `BitVec k` wires (zero wraparound distortion). -/
theorem wire_roundtrip_lossless (k x : Nat) (hx : InRange (pow2Range k) x) :
    decodeWire k (encodeWire k x) = x := by
  have hlt : x < 2 ^ k := (in_pow2Range_iff_lt k x).mp hx
  simp only [decodeWire, encodeWire, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

/-- Theorem 6: Arbitrary-`k` lossless roundtrip on physical `WireBus k` wire bundles. -/
theorem bus_roundtrip_lossless (k x : Nat) (hx : InRange (pow2Range k) x) :
    decodeBus (encodeBus k x) = x := by
  rw [wireBus_bitVec_equiv]
  exact wire_roundtrip_lossless k x hx

/-- Theorem 7: `k`-bit wire encoding is injective on `int[0..=2^k - 1]` (zero aliasing). -/
theorem wire_encoding_injective (k x y : Nat)
    (hx : InRange (pow2Range k) x) (hy : InRange (pow2Range k) y)
    (heq : encodeWire k x = encodeWire k y) :
    x = y := by
  have hx' := wire_roundtrip_lossless k x hx
  have hy' := wire_roundtrip_lossless k y hy
  rw [← hx', ← hy']
  exact congrArg (decodeWire k) heq

/-- Theorem 8: Every `k`-bit wire state decodes into `int[0..=2^k - 1]` and re-encodes identically. -/
theorem wire_decoding_surjective_bijection (k : Nat) (v : BitVec k) :
    InRange (pow2Range k) (decodeWire k v) ∧ encodeWire k (decodeWire k v) = v := by
  constructor
  · exact (in_pow2Range_iff_lt k (decodeWire k v)).mpr v.isLt
  · simp [encodeWire, decodeWire]

/-- Theorem 9: Unsigned hardware comparisons on `k`-bit wires preserve exact integer order. -/
theorem wire_order_preserving (k x y : Nat)
    (hx : InRange (pow2Range k) x) (hy : InRange (pow2Range k) y) :
    (x ≤ y ↔ encodeWire k x ≤ encodeWire k y) ∧
    (x < y ↔ encodeWire k x < encodeWire k y) := by
  have hx' : (encodeWire k x).toNat = x := wire_roundtrip_lossless k x hx
  have hy' : (encodeWire k y).toNat = y := wire_roundtrip_lossless k y hy
  constructor
  · simp only [BitVec.le_def, hx', hy']
  · simp only [BitVec.lt_def, hx', hy']

/-- Theorem 10: Zero-extending a `k`-bit wire to any wider `m`-bit bus (`k ≤ m`) is lossless. -/
theorem wire_zeroExtend_lossless (k m x : Nat) (hkm : k ≤ m)
    (hx : InRange (pow2Range k) x) :
    decodeWire m (BitVec.zeroExtend m (encodeWire k x)) = x := by
  have hlt_k : x < 2 ^ k := (in_pow2Range_iff_lt k x).mp hx
  have hpow : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hkm
  have hlt_m : x < 2 ^ m := Nat.lt_of_lt_of_le hlt_k hpow
  simp only [decodeWire, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hrt : (encodeWire k x).toNat = x := wire_roundtrip_lossless k x hx
  rw [hrt]
  exact Nat.mod_eq_of_lt hlt_m

/-- Theorem 11: Hardware `k`-bit addition has zero wraparound whenever `x + y ∈ int[0..=2^k - 1]`. -/
theorem wire_add_no_wraparound (k x y : Nat)
    (hsum : InRange (pow2Range k) (x + y)) :
    decodeWire k (encodeWire k x + encodeWire k y) = x + y := by
  have hlt : x + y < 2 ^ k := (in_pow2Range_iff_lt k (x + y)).mp hsum
  have hx : x < 2 ^ k := by omega
  have hy : y < 2 ^ k := by omega
  simp only [decodeWire, encodeWire, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hlt]

/-- Theorem 12: Hardware `k`-bit subtraction has zero underflow whenever `y ≤ x` in `int[0..=2^k - 1]`. -/
theorem wire_sub_no_underflow (k x y : Nat)
    (hx : InRange (pow2Range k) x) (hyx : y ≤ x) :
    decodeWire k (encodeWire k x - encodeWire k y) = x - y := by
  have hlt_x : x < 2 ^ k := (in_pow2Range_iff_lt k x).mp hx
  have hlt_y : y < 2 ^ k := Nat.lt_of_le_of_lt hyx hlt_x
  simp only [decodeWire, encodeWire, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y]
  have hrew : (2 ^ k - y + x) % 2 ^ k = (2 ^ k + (x - y)) % 2 ^ k := by
    congr 1; omega
  rw [hrew, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Theorem 13: Hardware `k`-bit multiplication has zero wraparound whenever `x * y ∈ int[0..=2^k - 1]`. -/
theorem wire_mul_no_wraparound (k x y : Nat)
    (hx : InRange (pow2Range k) x) (hy : InRange (pow2Range k) y)
    (hprod : InRange (pow2Range k) (x * y)) :
    decodeWire k (encodeWire k x * encodeWire k y) = x * y := by
  have hlt_x : x < 2 ^ k := (in_pow2Range_iff_lt k x).mp hx
  have hlt_y : y < 2 ^ k := (in_pow2Range_iff_lt k y).mp hy
  have hlt_p : x * y < 2 ^ k := (in_pow2Range_iff_lt k (x * y)).mp hprod
  simp only [decodeWire, encodeWire, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y, Nat.mod_eq_of_lt hlt_p]

/-- Theorem 14: Bitwidth minimality — for every `k ≥ 1`, `k - 1` bits distorts `2^k - 1`. -/
theorem wire_width_minimal (k : Nat) (hk : 1 ≤ k) :
    decodeWire (k - 1) (encodeWire (k - 1) (2 ^ k - 1)) ≠ 2 ^ k - 1 := by
  cases k with
  | zero => omega
  | succ n =>
    change decodeWire n (encodeWire n (2 ^ (n + 1) - 1)) ≠ 2 ^ (n + 1) - 1
    have hpow_pos : 0 < 2 ^ n := pow2_pos n
    have hpow_succ : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hlt : decodeWire n (encodeWire n (2 ^ (n + 1) - 1)) < 2 ^ n :=
      (encodeWire n (2 ^ (n + 1) - 1)).isLt
    omega

/-! ## Section 4: Range Synthesizer Soundness -/

/-- Theorem 15: `synthesizeWire` accepts `int[0..=2^k - 1]` on `m`-bit wires iff `k ≤ m`. -/
theorem synthesizeWire_pow2Range_lossless_iff (k m : Nat) :
    synthesizeWire (pow2Range k) m = .lossless m ↔ k ≤ m := by
  dsimp [synthesizeWire, pow2Range]
  have hpos_k : 0 < 2 ^ k := pow2_pos k
  have hpos_m : 0 < 2 ^ m := pow2_pos m
  constructor
  · intro h
    split at h
    · rename_i hlt
      if hle : k ≤ m then
        exact hle
      else
        have hmk : m + 1 ≤ k := by omega
        have hpow : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hmk
        rw [Nat.pow_succ] at hpow
        omega
    · cases h
  · intro hkm
    have hpow : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hkm
    have hlt : 2 ^ k - 1 < 2 ^ m := by omega
    simp [hlt]

/-- Theorem 16: Whenever `synthesizeWire r m = .lossless m`, every `x ∈ r` fits losslessly
on `m`-bit hardware wires with zero wraparound distortion. -/
theorem synthesizeWire_sound (r : IntRange) (m : Nat)
    (hs : synthesizeWire r m = .lossless m) :
    ∀ x, InRange r x →
      decodeWire m (encodeWire m x) = x ∧ decodeBus (encodeBus m x) = x := by
  unfold synthesizeWire at hs
  split at hs
  · rename_i hhi
    intro x hx
    have hlt : x < 2 ^ m := Nat.lt_of_le_of_lt hx.2 hhi
    have hrange : InRange (pow2Range m) x := (in_pow2Range_iff_lt m x).mpr hlt
    exact ⟨wire_roundtrip_lossless m x hrange, bus_roundtrip_lossless m x hrange⟩
  · cases hs

/-! ## Section 5: Concrete Hardware Specializations (`k = 3` and `k = 8`) -/

/-- Theorem 17: Concrete `k = 3` (`int[0..=7]`) soundness on 3-bit Kintex-7 hardware wires. -/
theorem k3_int0_7_lossless_exact (x : Nat) (hx : x ≤ 7) :
    InRange (pow2Range 3) x ∧
    decodeWire 3 (encodeWire 3 x) = x ∧
    decodeBus (encodeBus 3 x) = x ∧
    decodeWire 64 (BitVec.zeroExtend 64 (encodeWire 3 x)) = x ∧
    synthesizeWire (pow2Range 3) 3 = .lossless 3 := by
  have hr : InRange (pow2Range 3) x := ⟨Nat.zero_le x, hx⟩
  refine ⟨hr,
    wire_roundtrip_lossless 3 x hr,
    bus_roundtrip_lossless 3 x hr,
    wire_zeroExtend_lossless 3 64 x (by decide) hr,
    (synthesizeWire_pow2Range_lossless_iff 3 3).mpr (Nat.le_refl 3)⟩

/-- Theorem 18: Concrete `k = 8` (`int[0..=255]`) soundness on 8-bit hardware wires. -/
theorem k8_int0_255_lossless_exact (x : Nat) (hx : x ≤ 255) :
    InRange (pow2Range 8) x ∧
    decodeWire 8 (encodeWire 8 x) = x ∧
    decodeBus (encodeBus 8 x) = x ∧
    decodeWire 64 (BitVec.zeroExtend 64 (encodeWire 8 x)) = x ∧
    synthesizeWire (pow2Range 8) 8 = .lossless 8 := by
  have hr : InRange (pow2Range 8) x := ⟨Nat.zero_le x, hx⟩
  refine ⟨hr,
    wire_roundtrip_lossless 8 x hr,
    bus_roundtrip_lossless 8 x hr,
    wire_zeroExtend_lossless 8 64 x (by decide) hr,
    (synthesizeWire_pow2Range_lossless_iff 8 8).mpr (Nat.le_refl 8)⟩

/-! ## Section 6: Sharp Boundary & Negative-Control Counterexample Theorems -/

/-- Negative control 1: On `k = 3` (`int[0..=7]`), `x = 8` wraps around to `0 ≠ 8`. -/
theorem neg_ctrl_k3_wraparound_at_8 :
    decodeWire 3 (encodeWire 3 8) = 0 ∧ decodeWire 3 (encodeWire 3 8) ≠ 8 := by
  decide

/-- Negative control 2: On `k = 8` (`int[0..=255]`), `x = 256` wraps around to `0 ≠ 256`. -/
theorem neg_ctrl_k8_wraparound_at_256 :
    decodeWire 8 (encodeWire 8 256) = 0 ∧ decodeWire 8 (encodeWire 8 256) ≠ 256 := by
  decide

/-- Negative control 3: For arbitrary `k`, `x = 2^k` wraps to `0 ≠ 2^k` on `k`-bit wires. -/
theorem neg_ctrl_arbitrary_k_wraparound_at_pow2 (k : Nat) :
    decodeWire k (encodeWire k (2 ^ k)) = 0 ∧ decodeWire k (encodeWire k (2 ^ k)) ≠ 2 ^ k := by
  have hpos : 0 < 2 ^ k := pow2_pos k
  have hzero : decodeWire k (encodeWire k (2 ^ k)) = 0 := by
    simp [decodeWire, encodeWire]
  exact ⟨hzero, by omega⟩

/-- Negative control 4: Truncating `int[0..=7]` to 2-bit wires distorts `7` to `3 ≠ 7`,
and `synthesizeWire` rejects it as `.truncated 2 8`. -/
theorem neg_ctrl_k3_too_narrow_2bit :
    decodeWire 2 (encodeWire 2 7) = 3 ∧
    decodeWire 2 (encodeWire 2 7) ≠ 7 ∧
    synthesizeWire (pow2Range 3) 2 = .truncated 2 8 := by
  decide

/-- Negative control 5: Truncating `int[0..=255]` to 7-bit wires distorts `255` to `127 ≠ 255`,
and `synthesizeWire` rejects it as `.truncated 7 256`. -/
theorem neg_ctrl_k8_too_narrow_7bit :
    decodeWire 7 (encodeWire 7 255) = 127 ∧
    decodeWire 7 (encodeWire 7 255) ≠ 255 ∧
    synthesizeWire (pow2Range 8) 7 = .truncated 7 256 := by
  decide

/-- Negative control 6: Out-of-range 3-bit hardware addition `5 + 4` wraps to `1 ≠ 9`. -/
theorem neg_ctrl_k3_add_overflow :
    decodeWire 3 (encodeWire 3 5 + encodeWire 3 4) = 1 ∧
    decodeWire 3 (encodeWire 3 5 + encodeWire 3 4) ≠ 9 := by
  decide

/-! ## Section 7: Master Soundness Theorem & Zero-Trust Kernel Audit -/

/-- Master Theorem: Complete bit-exact range synthesis soundness for arbitrary `k`,
combining lossless roundtrip on `BitVec k` and `WireBus k`, injectivity, surjectivity,
order preservation, zero-extension invariance, overflow-free arithmetic, minimality,
and synthesizer soundness. -/
theorem k7_bitwidth_exact_master (k : Nat) :
    (∀ x, InRange (pow2Range k) x →
      decodeWire k (encodeWire k x) = x ∧ decodeBus (encodeBus k x) = x) ∧
    (∀ x y, InRange (pow2Range k) x → InRange (pow2Range k) y →
      encodeWire k x = encodeWire k y → x = y) ∧
    (∀ v : BitVec k, InRange (pow2Range k) (decodeWire k v) ∧ encodeWire k (decodeWire k v) = v) ∧
    (∀ x y, InRange (pow2Range k) x → InRange (pow2Range k) y →
      (x ≤ y ↔ encodeWire k x ≤ encodeWire k y)) ∧
    (∀ m x, k ≤ m → InRange (pow2Range k) x →
      decodeWire m (BitVec.zeroExtend m (encodeWire k x)) = x) ∧
    (∀ x y, InRange (pow2Range k) (x + y) →
      decodeWire k (encodeWire k x + encodeWire k y) = x + y) ∧
    (1 ≤ k → decodeWire (k - 1) (encodeWire (k - 1) (2 ^ k - 1)) ≠ 2 ^ k - 1) ∧
    (synthesizeWire (pow2Range k) k = .lossless k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨wire_roundtrip_lossless k x hx, bus_roundtrip_lossless k x hx⟩
  · intro x y hx hy heq
    exact wire_encoding_injective k x y hx hy heq
  · intro v
    exact wire_decoding_surjective_bijection k v
  · intro x y hx hy
    exact (wire_order_preserving k x y hx hy).1
  · intro m x hkm hx
    exact wire_zeroExtend_lossless k m x hkm hx
  · intro x y hsum
    exact wire_add_no_wraparound k x y hsum
  · intro hk
    exact wire_width_minimal k hk
  · exact (synthesizeWire_pow2Range_lossless_iff k k).mpr (Nat.le_refl k)

/--
info: 'K7BitwidthExactProof.k7_bitwidth_exact_master' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms k7_bitwidth_exact_master

/--
info: 'K7BitwidthExactProof.k3_int0_7_lossless_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms k3_int0_7_lossless_exact

/--
info: 'K7BitwidthExactProof.k8_int0_255_lossless_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms k8_int0_255_lossless_exact

/--
info: 'K7BitwidthExactProof.synthesizeWire_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthesizeWire_sound

/--
info: 'K7BitwidthExactProof.neg_ctrl_arbitrary_k_wraparound_at_pow2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms neg_ctrl_arbitrary_k_wraparound_at_pow2

end K7BitwidthExactProof
