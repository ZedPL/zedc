/-!
# FIPS 180-4 SHA-256 Merkle-Damgård Padding: Injectivity & Block Alignment

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero custom
axioms) of FIPS 180-4 §5.1.1 SHA-256 byte-oriented message padding:

  `pad msg = msg ++ [0x80] ++ List.replicate (zeroCount msg.length) 0x00 ++ encodeBE64 (8 * msg.length)`

Proves:
1. **Block alignment**: `(pad msg).length % 64 = 0`, `64 ∣ (pad msg).length`,
   `64 ≤ (pad msg).length`, and exact bit-level FIPS 180-4 §5.1.1 congruence
   `(8 * msg.length + 1 + (7 + 8 * zeroCount msg.length)) % 512 = 448`.
2. **Strict injectivity (unconditional)**: `pad m1 = pad m2 → m1 = m2` for all
   byte lists `m1 m2 : List UInt8` (even without a message-length cap).
3. **Big-endian 64-bit length round-trip**: `decodeBE64 (encodeBE64 n) = n % 2 ^ 64`
   and exact recovery of `8 * msg.length` for all FIPS-valid messages (`msg.length < 2 ^ 61`).
4. **Merkle-Damgård strengthening (suffix-freeness)**: for FIPS-valid messages,
   `pad m1` is never a proper suffix of `pad m2`.
5. **Executable inverse (`unpad`)**: `m.length < 2 ^ 61 → unpad (pad m) = some m`.
6. **Negative / necessity controls**: omitting the `0x80` delimiter breaks
   injectivity, and omitting the 64-bit length trailer breaks suffix-freeness.
-/

namespace W102Sha256PaddingInjective

/-! ## 1. Big-Endian 64-Bit Length Encoding & Decoding -/

/-- Encode a natural number `n` as 8 big-endian bytes (`n % 2^64`). -/
def encodeBE64 (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n / 2 ^ 56)
  , UInt8.ofNat (n / 2 ^ 48)
  , UInt8.ofNat (n / 2 ^ 40)
  , UInt8.ofNat (n / 2 ^ 32)
  , UInt8.ofNat (n / 2 ^ 24)
  , UInt8.ofNat (n / 2 ^ 16)
  , UInt8.ofNat (n / 2 ^ 8)
  , UInt8.ofNat n ]

/-- Decode 8 big-endian bytes into a natural number in `[0, 2^64)`. -/
def decodeBE64 : List UInt8 → Nat
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      b0.toNat * 2 ^ 56 + b1.toNat * 2 ^ 48 + b2.toNat * 2 ^ 40 + b3.toNat * 2 ^ 32 +
      b4.toNat * 2 ^ 24 + b5.toNat * 2 ^ 16 + b6.toNat * 2 ^ 8  + b7.toNat
  | _ => 0

theorem encodeBE64_length (n : Nat) : (encodeBE64 n).length = 8 := rfl

private theorem uint8_toNat_ofNat (x : Nat) : (UInt8.ofNat x).toNat = x % 256 := by
  simp [UInt8.toNat, UInt8.ofNat]

theorem decodeBE64_encodeBE64 (n : Nat) :
    decodeBE64 (encodeBE64 n) = n % 2 ^ 64 := by
  simp only [encodeBE64, decodeBE64, uint8_toNat_ofNat]
  omega

theorem decodeBE64_encodeBE64_lt {n : Nat} (h : n < 2 ^ 64) :
    decodeBE64 (encodeBE64 n) = n := by
  rw [decodeBE64_encodeBE64, Nat.mod_eq_of_lt h]

theorem encodeBE64_injective_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : encodeBE64 a = encodeBE64 b) : a = b := by
  have h := congrArg decodeBE64 heq
  rw [decodeBE64_encodeBE64_lt ha, decodeBE64_encodeBE64_lt hb] at h
  exact h

/-! ## 2. FIPS 180-4 §5.1.1 Padding Definition & Block Alignment -/

/-- Number of `0x00` padding bytes so that `n + 1 + zeroCount n + 8` is a
    multiple of 64. Uses `119 - n % 64` to avoid `Nat` subtraction underflow. -/
def zeroCount (n : Nat) : Nat := (119 - n % 64) % 64

/-- FIPS 180-4 SHA-256 byte-oriented message padding:
    `msg ++ [0x80] ++ zeros ++ len64`. -/
def pad (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate (zeroCount msg.length) 0x00 ++ encodeBE64 (8 * msg.length)

/-- Number of 64-byte (512-bit) SHA-256 message blocks after padding. -/
def blockCount (msg : List UInt8) : Nat := (pad msg).length / 64

theorem zeroCount_lt_64 (n : Nat) : zeroCount n < 64 := by
  unfold zeroCount
  omega

theorem zeroCount_mod_64 (n : Nat) : (n + 1 + zeroCount n + 8) % 64 = 0 := by
  unfold zeroCount
  omega

/-- `zeroCount n` is the minimal non-negative zero-byte count achieving 64-byte alignment. -/
theorem zeroCount_minimal (n k : Nat) (hk : k < zeroCount n) :
    (n + 1 + k + 8) % 64 ≠ 0 := by
  unfold zeroCount at hk
  omega

/-- Exact FIPS 180-4 §5.1.1 bit-level congruence:
    appending bit `1` (`0x80` MSB) + `7 + 8 * zeroCount n` zero bits yields `≡ 448 (mod 512)`. -/
theorem fips180_4_bit_congruence (n : Nat) :
    (8 * n + 1 + (7 + 8 * zeroCount n)) % 512 = 448 := by
  unfold zeroCount
  omega

theorem pad_length (msg : List UInt8) :
    (pad msg).length = msg.length + 1 + zeroCount msg.length + 8 := by
  simp only [pad, List.length_append, List.length_singleton, List.length_replicate,
    encodeBE64_length]

/-- Output length of `pad msg` is always a multiple of 64 bytes (`% 64 = 0`). -/
theorem pad_length_mod_64 (msg : List UInt8) : (pad msg).length % 64 = 0 := by
  rw [pad_length]
  exact zeroCount_mod_64 msg.length

/-- Output length of `pad msg` is always divisible by 64 bytes (`64 ∣ (pad msg).length`). -/
theorem pad_length_dvd_64 (msg : List UInt8) : 64 ∣ (pad msg).length :=
  Nat.dvd_of_mod_eq_zero (pad_length_mod_64 msg)

/-- Padded output is always at least one full 64-byte block. -/
theorem pad_length_ge_64 (msg : List UInt8) : 64 ≤ (pad msg).length := by
  have hmod := pad_length_mod_64 msg
  have hlen := pad_length msg
  omega

/-- Exact block-count factorization `(pad msg).length = 64 * blockCount msg`. -/
theorem pad_length_eq_64_mul_blocks (msg : List UInt8) :
    (pad msg).length = 64 * blockCount msg := by
  unfold blockCount
  have hmod := pad_length_mod_64 msg
  omega

theorem blockCount_pos (msg : List UInt8) : 1 ≤ blockCount msg := by
  have hge := pad_length_ge_64 msg
  have hmul := pad_length_eq_64_mul_blocks msg
  omega

/-- Tight padding overhead bounds: between 9 and 72 bytes are added. -/
theorem pad_overhead_bounds (msg : List UInt8) :
    msg.length + 9 ≤ (pad msg).length ∧ (pad msg).length ≤ msg.length + 72 := by
  have hlen := pad_length msg
  have hzc := zeroCount_lt_64 msg.length
  omega

/-! ## 3. Unconditional Strict Injectivity of `pad` -/

private theorem getElem?_msg_delim_zeros_at_len (m : List UInt8) (k : Nat) :
    (m ++ [0x80] ++ List.replicate k 0x00)[m.length]? = some 0x80 := by
  have h1 : m.length < (m ++ [0x80]).length := by simp
  rw [List.getElem?_append_left h1]
  rw [List.getElem?_append_right (Nat.le_refl m.length)]
  simp

private theorem getElem?_msg_delim_zeros_after_len (m : List UInt8) (k i : Nat)
    (hi : m.length < i) (hlt : i < (m ++ [0x80] ++ List.replicate k 0x00).length) :
    (m ++ [0x80] ++ List.replicate k 0x00)[i]? = some 0x00 := by
  have hle : (m ++ [0x80]).length ≤ i := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [List.getElem?_append_right hle]
  simp only [List.length_append, List.length_singleton]
  have hlt' : i - (m.length + 1) < k := by
    simp only [List.length_append, List.length_singleton, List.length_replicate] at hlt
    omega
  simp [hlt']

/-- The delimited body `m ++ [0x80] ++ zeros` is unconditionally injective in `m`
    (independent of the zero count `k1, k2`), because `0x80 ≠ 0x00` uniquely
    marks the exact boundary index `m.length`. -/
theorem body_injective {m1 m2 : List UInt8} {k1 k2 : Nat}
    (heq : m1 ++ [0x80] ++ List.replicate k1 0x00 = m2 ++ [0x80] ++ List.replicate k2 0x00) :
    m1 = m2 ∧ k1 = k2 := by
  have hlen_eq : m1.length = m2.length := by
    by_cases hlt : m1.length < m2.length
    · have hb2 : m2.length < (m2 ++ [0x80] ++ List.replicate k2 0x00).length := by simp
      have hb1 : m2.length < (m1 ++ [0x80] ++ List.replicate k1 0x00).length := by
        rw [heq]; exact hb2
      have h0 := getElem?_msg_delim_zeros_after_len m1 k1 m2.length hlt hb1
      have h80 := getElem?_msg_delim_zeros_at_len m2 k2
      have hidx := congrArg (fun l => l[m2.length]?) heq
      rw [h0, h80] at hidx
      exact absurd hidx (by decide)
    · by_cases hgt : m2.length < m1.length
      · have hb1 : m1.length < (m1 ++ [0x80] ++ List.replicate k1 0x00).length := by simp
        have hb2 : m1.length < (m2 ++ [0x80] ++ List.replicate k2 0x00).length := by
          rw [← heq]; exact hb1
        have h80 := getElem?_msg_delim_zeros_at_len m1 k1
        have h0 := getElem?_msg_delim_zeros_after_len m2 k2 m1.length hgt hb2
        have hidx := congrArg (fun l => l[m1.length]?) heq
        rw [h80, h0] at hidx
        exact absurd hidx (by decide)
      · omega
  have htake := congrArg (List.take m1.length) heq
  rw [List.append_assoc, List.take_left] at htake
  rw [List.append_assoc, hlen_eq, List.take_left] at htake
  have htot := congrArg List.length heq
  simp only [List.length_append, List.length_singleton, List.length_replicate] at htot
  exact ⟨htake, by omega⟩

/-- **Main Theorem**: FIPS 180-4 SHA-256 padding is strictly injective for all byte
    messages `m1, m2 : List UInt8`. -/
theorem pad_injective {m1 m2 : List UInt8} (h : pad m1 = pad m2) : m1 = m2 := by
  unfold pad at h
  have hlen_tail : (encodeBE64 (8 * m1.length)).length = (encodeBE64 (8 * m2.length)).length := by
    simp [encodeBE64_length]
  have hbody : m1 ++ [0x80] ++ List.replicate (zeroCount m1.length) 0x00 =
               m2 ++ [0x80] ++ List.replicate (zeroCount m2.length) 0x00 :=
    List.append_inj_left' h hlen_tail
  exact (body_injective hbody).1

/-! ## 4. Merkle-Damgård Strengthening (Suffix-Freeness) -/

/-- Trailing 8 bytes of `pad msg` equal `encodeBE64 (8 * msg.length)`. -/
theorem pad_drop_tail (msg : List UInt8) :
    (pad msg).drop ((pad msg).length - 8) = encodeBE64 (8 * msg.length) := by
  have hsub : (pad msg).length - 8 =
      (msg ++ [0x80] ++ List.replicate (zeroCount msg.length) 0x00).length := by
    simp only [pad, List.length_append, List.length_singleton, List.length_replicate,
      encodeBE64_length]
    omega
  rw [hsub]
  unfold pad
  exact List.drop_left

private theorem drop_append_suffix {p xs : List UInt8} (k : Nat) (hk : k ≤ xs.length) :
    (p ++ xs).drop ((p ++ xs).length - k) = xs.drop (xs.length - k) := by
  rw [List.length_append, List.drop_append]
  have h1 : p.length + xs.length - k ≥ p.length := by omega
  have hdrop : p.drop (p.length + xs.length - k) = [] := List.drop_eq_nil_of_le h1
  have hsub : p.length + xs.length - k - p.length = xs.length - k := by omega
  rw [hdrop, List.nil_append, hsub]

/-- **Merkle-Damgård Strengthening (Suffix-Freeness)**:
    For FIPS-valid messages (`length < 2 ^ 61`, i.e., bit length `< 2 ^ 64`),
    `pad m1` cannot be a proper suffix of `pad m2`: if `pad m2 = p ++ pad m1`,
    then `p = []` and `m1 = m2`. -/
theorem pad_suffix_free {m1 m2 p : List UInt8}
    (h1 : m1.length < 2 ^ 61) (h2 : m2.length < 2 ^ 61)
    (hsuf : pad m2 = p ++ pad m1) : p = [] ∧ m1 = m2 := by
  have hge1 : 8 ≤ (pad m1).length := by
    have := pad_length_ge_64 m1; omega
  have htail : (pad m2).drop ((pad m2).length - 8) =
      (p ++ pad m1).drop ((p ++ pad m1).length - 8) :=
    congrArg (fun bs => bs.drop (bs.length - 8)) hsuf
  rw [pad_drop_tail m2, drop_append_suffix 8 hge1, pad_drop_tail m1] at htail
  have hbit1 : 8 * m1.length < 2 ^ 64 := by omega
  have hbit2 : 8 * m2.length < 2 ^ 64 := by omega
  have hbit_eq : 8 * m2.length = 8 * m1.length :=
    encodeBE64_injective_lt hbit2 hbit1 htail
  have hlen_eq : m2.length = m1.length := by omega
  have hpad_len : (pad m2).length = (pad m1).length := by
    rw [pad_length, pad_length, hlen_eq]
  have hp_len : p.length = 0 := by
    have h := congrArg List.length hsuf
    rw [List.length_append, hpad_len] at h
    omega
  have hp_nil : p = [] := List.eq_nil_of_length_eq_zero hp_len
  rw [hp_nil, List.nil_append] at hsuf
  exact ⟨hp_nil, (pad_injective hsuf).symm⟩

/-! ## 5. Executable Inverse (`unpad`) & Exact Round-Trip -/

/-- Executable FIPS 180-4 SHA-256 unpadder: recovers `some msg` iff `bs` is a
    canonically padded byte sequence for `msg` with `msg.length < 2 ^ 61`. -/
def unpad (bs : List UInt8) : Option (List UInt8) :=
  if bs.length ≥ 64 && bs.length % 64 == 0 then
    let bitLen := decodeBE64 (bs.drop (bs.length - 8))
    if bitLen % 8 == 0 then
      let msgLen := bitLen / 8
      let candidate := bs.take msgLen
      if pad candidate == bs then some candidate else none
    else none
  else none

/-- Exact left-inverse round-trip for every FIPS-valid message (`msg.length < 2 ^ 61`). -/
theorem unpad_pad {msg : List UInt8} (hbound : msg.length < 2 ^ 61) :
    unpad (pad msg) = some msg := by
  have hge : 64 ≤ (pad msg).length := pad_length_ge_64 msg
  have hmod : (pad msg).length % 64 = 0 := pad_length_mod_64 msg
  have hbit : 8 * msg.length < 2 ^ 64 := by omega
  have hdec : decodeBE64 ((pad msg).drop ((pad msg).length - 8)) = 8 * msg.length := by
    rw [pad_drop_tail, decodeBE64_encodeBE64_lt hbit]
  have htake : (pad msg).take msg.length = msg := by
    unfold pad
    rw [List.append_assoc, List.append_assoc, List.take_left]
  unfold unpad
  simp [hge, hmod, hdec, htake]

/-- Soundness of `unpad`: whenever `unpad bs = some msg`, `bs` is literally `pad msg`. -/
theorem unpad_sound {bs msg : List UInt8} (h : unpad bs = some msg) : pad msg = bs := by
  unfold unpad at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rename_i hpad
        simp only [Option.some.injEq] at h
        rw [← h]
        exact beq_iff_eq.mp hpad
      · simp at h
    · simp at h
  · simp at h

/-! ## 6. Negative Controls & Necessity Proofs -/

/-- Counterexample 1: zero-only padding without the `0x80` delimiter is NOT injective. -/
def zeroOnlyPad (msg : List UInt8) : List UInt8 :=
  msg ++ List.replicate ((64 - msg.length % 64) % 64) 0x00

theorem zeroOnlyPad_not_injective :
    ∃ m1 m2 : List UInt8, m1 ≠ m2 ∧ zeroOnlyPad m1 = zeroOnlyPad m2 := by
  refine ⟨[0x00], [0x00, 0x00], by decide, ?_⟩
  decide

/-- Counterexample 2: omitting the 64-bit length trailer breaks suffix-freeness
    (enabling length-extension suffix collisions). -/
def padWithoutLen (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate ((63 - msg.length % 64) % 64) 0x00

theorem padWithoutLen_not_suffix_free :
    ∃ m1 m2 p : List UInt8, p ≠ [] ∧ padWithoutLen m2 = p ++ padWithoutLen m1 := by
  refine ⟨[], List.replicate 64 0x01, List.replicate 64 0x01, by decide, ?_⟩
  simp [padWithoutLen]

/-! ## 7. Concrete FIPS 180-4 Boundary & Test Vector Verification -/

theorem test_empty_len : (pad []).length = 64 := by
  rw [pad_length]; simp [zeroCount]

theorem test_empty_delim : (pad [])[0]? = some 0x80 := by decide

theorem test_empty_bitlen : decodeBE64 ((pad []).drop 56) = 0 := by
  have h := pad_drop_tail []
  rw [test_empty_len] at h
  rw [h, decodeBE64_encodeBE64_lt (by decide)]
  rfl

theorem test_abc_len : (pad [0x61, 0x62, 0x63]).length = 64 := by
  rw [pad_length]; simp [zeroCount]

theorem test_abc_delim : (pad [0x61, 0x62, 0x63])[3]? = some 0x80 := by decide

theorem test_abc_bitlen : decodeBE64 ((pad [0x61, 0x62, 0x63]).drop 56) = 24 := by
  have h := pad_drop_tail [0x61, 0x62, 0x63]
  rw [test_abc_len] at h
  rw [h, decodeBE64_encodeBE64_lt (by decide)]
  rfl

theorem test_55_bytes_one_block : (pad (List.replicate 55 0x61)).length = 64 := by
  rw [pad_length]; simp [zeroCount]

theorem test_55_bytes_zero_count : zeroCount 55 = 0 := by decide

theorem test_56_bytes_two_blocks : (pad (List.replicate 56 0x61)).length = 128 := by
  rw [pad_length]; simp [zeroCount]

theorem test_56_bytes_zero_count : zeroCount 56 = 63 := by decide

/-! ## 8. End-to-End Certificate -/

/-- Complete FIPS 180-4 SHA-256 Merkle-Damgård padding certificate. -/
theorem fips180_4_padding_certificate :
    (∀ m1 m2 : List UInt8, pad m1 = pad m2 → m1 = m2) ∧
    (∀ m : List UInt8, 64 ∣ (pad m).length ∧ 64 ≤ (pad m).length) ∧
    (∀ m1 m2 p : List UInt8,
      m1.length < 2 ^ 61 → m2.length < 2 ^ 61 →
      pad m2 = p ++ pad m1 → p = [] ∧ m1 = m2) ∧
    (∀ m : List UInt8, m.length < 2 ^ 61 → unpad (pad m) = some m) :=
  ⟨fun _ _ h => pad_injective h,
   fun m => ⟨pad_length_dvd_64 m, pad_length_ge_64 m⟩,
   fun _ _ _ h1 h2 hs => pad_suffix_free h1 h2 hs,
   fun _ hb => unpad_pad hb⟩

/-! ## 9. Zero-Trust Axiom Audit -/

/-- info: 'W102Sha256PaddingInjective.pad_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pad_injective

/-- info: 'W102Sha256PaddingInjective.pad_length_mod_64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pad_length_mod_64

/-- info: 'W102Sha256PaddingInjective.pad_length_dvd_64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pad_length_dvd_64

/-- info: 'W102Sha256PaddingInjective.pad_suffix_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pad_suffix_free

/-- info: 'W102Sha256PaddingInjective.unpad_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unpad_pad

/-- info: 'W102Sha256PaddingInjective.fips180_4_padding_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fips180_4_padding_certificate

end W102Sha256PaddingInjective
