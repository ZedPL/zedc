/-!
# FIPS 180-4 SHA-256 Message Padding Soundness (`zed.lib.crypto.sha256_pad`)

Standalone zero-trust Lean 4 formalization (zero `import`, zero `sorry`, zero `admit`,
zero custom `axiom`, zero `#eval`, zero warnings) of FIPS 180-4 §5.1.1 SHA-256
byte-oriented message padding as implemented in `zed/lib/crypto.zed`:

  `sha256Pad msg = msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00 ++ encodeU64BE (8 * msg.length)`

Main theorems proved:
1. **Positive multiple of 64 bytes**:
   - `sha256Pad_length_pos_multiple_64`: `∃ k : Nat, 0 < k ∧ (sha256Pad msg).length = 64 * k`
   - `sha256Pad_length_ge_64`: `64 ≤ (sha256Pad msg).length`
   - `sha256Pad_length_mod_64`: `(sha256Pad msg).length % 64 = 0`
   - `sha256Pad_length_dvd_64`: `64 ∣ (sha256Pad msg).length`
   - `sha256Pad_fips_bit_congruence`: `(8 * msg.length + 1 + (7 + 8 * zeroPadBytes msg.length)) % 512 = 448`
   - Exact block-count closed form and boundary behavior (`0`, `55`, `56`, `63`, `64`, `119`, `120`).
2. **Exact equivalence with Zed's indexed loop implementation (`zed/lib/crypto.zed`)**:
   - `sha256PadIndexed_eq_sha256Pad`: `sha256PadIndexed msg = sha256Pad msg`.
3. **Unconditional injectivity over ALL byte sequences**:
   - `sha256Pad_injective`: `∀ m1 m2 : List UInt8, sha256Pad m1 = sha256Pad m2 → m1 = m2`
   - Holds for every `m1 m2 : List UInt8` with no length cap (via the `0x80` delimiter
     disjointness from `0x00` zero-padding bytes).
4. **Big-endian 64-bit bit-length trailer round-trip & Merkle-Damgård suffix-freeness**:
   - `decodeU64BE_encodeU64BE`: `decodeU64BE (encodeU64BE n) = n % 2 ^ 64`
   - `sha256Pad_suffix_free`: for FIPS-valid messages (`m1.length < 2 ^ 61`, `m2.length < 2 ^ 61`),
     `pfx ++ sha256Pad m1 = sha256Pad m2 → pfx = [] ∧ m1 = m2`.
5. **Executable inverse (`sha256Unpad`) & delimiter-based unbounded inverse (`sha256UnpadUnbounded`)**:
   - `sha256Unpad_sha256Pad`: `m.length < 2 ^ 61 → sha256Unpad (sha256Pad m) = some m`
   - `sha256UnpadUnbounded_sha256Pad`: `∀ m : List UInt8, sha256UnpadUnbounded (sha256Pad m) = some m`.
6. **Necessity counterexamples** showing that dropping either the `0x80` delimiter or
   the 64-bit length trailer breaks injectivity or suffix-freeness.
-/

namespace W104CuSha256PadSound

/-! ## 1. Big-Endian 64-Bit Length Encoding & Decoding -/

/-- Encode a natural number `n` as 8 big-endian bytes (`n mod 2^64`). -/
def encodeU64BE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n / 2 ^ 56)
  , UInt8.ofNat (n / 2 ^ 48)
  , UInt8.ofNat (n / 2 ^ 40)
  , UInt8.ofNat (n / 2 ^ 32)
  , UInt8.ofNat (n / 2 ^ 24)
  , UInt8.ofNat (n / 2 ^ 16)
  , UInt8.ofNat (n / 2 ^ 8)
  , UInt8.ofNat n ]

/-- Decode an 8-byte big-endian sequence into a natural number in `[0, 2^64)`. -/
def decodeU64BE : List UInt8 → Nat
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      b0.toNat * 2 ^ 56 + b1.toNat * 2 ^ 48 + b2.toNat * 2 ^ 40 + b3.toNat * 2 ^ 32 +
      b4.toNat * 2 ^ 24 + b5.toNat * 2 ^ 16 + b6.toNat * 2 ^ 8  + b7.toNat
  | _ => 0

theorem encodeU64BE_length (n : Nat) : (encodeU64BE n).length = 8 := rfl

private theorem uint8_toNat_ofNat (x : Nat) : (UInt8.ofNat x).toNat = x % 256 := by
  simp [UInt8.toNat, UInt8.ofNat]

theorem decodeU64BE_encodeU64BE (n : Nat) :
    decodeU64BE (encodeU64BE n) = n % 2 ^ 64 := by
  simp only [encodeU64BE, decodeU64BE, uint8_toNat_ofNat]
  omega

theorem decodeU64BE_encodeU64BE_lt {n : Nat} (hn : n < 2 ^ 64) :
    decodeU64BE (encodeU64BE n) = n := by
  rw [decodeU64BE_encodeU64BE, Nat.mod_eq_of_lt hn]

theorem encodeU64BE_injective_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : encodeU64BE a = encodeU64BE b) : a = b := by
  have h := congrArg decodeU64BE heq
  rw [decodeU64BE_encodeU64BE_lt ha, decodeU64BE_encodeU64BE_lt hb] at h
  exact h

theorem encodeU64BE_getElem (n : Nat) (k : Nat) (hk : k < 8) :
    (encodeU64BE n)[k]'(by simp [encodeU64BE_length]; exact hk) =
      UInt8.ofNat (n / 2 ^ ((7 - k) * 8)) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => simp [encodeU64BE]
  | k + 8 => omega

/-! ## 2. FIPS 180-4 §5.1.1 Padding Geometry & Positive Multiple of 64 Bytes -/

/-- Exact `zed/lib/crypto.zed` zero-padding byte count:
    `rem = (mlen + 1) % 64; if rem <= 56 then 56 - rem else 120 - rem`. -/
def zeroPadBytes (mlen : Nat) : Nat :=
  if (mlen + 1) % 64 ≤ 56 then
    56 - (mlen + 1) % 64
  else
    120 - (mlen + 1) % 64

/-- Total padded byte length for a message of `mlen` bytes. -/
def totalPaddedLen (mlen : Nat) : Nat :=
  mlen + 1 + zeroPadBytes mlen + 8

/-- Number of 64-byte (512-bit) SHA-256 blocks produced for a message of `mlen` bytes. -/
def blockCount (mlen : Nat) : Nat :=
  totalPaddedLen mlen / 64

/-- The body prefix before the 8-byte big-endian bit-length trailer:
    `msg ++ [0x80] ++ replicate (zeroPadBytes msg.length) 0x00`. -/
def sha256PadBody (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00

/-- FIPS 180-4 §5.1.1 byte-oriented SHA-256 message padding:
    `msg ++ [0x80] ++ 0x00^(zeroPadBytes msg.length) ++ encodeU64BE (8 * msg.length)`. -/
def sha256Pad (msg : List UInt8) : List UInt8 :=
  sha256PadBody msg ++ encodeU64BE (8 * msg.length)

theorem zeroPadBytes_eq_mod (mlen : Nat) :
    zeroPadBytes mlen = (119 - mlen % 64) % 64 := by
  unfold zeroPadBytes
  split <;> omega

theorem zeroPadBytes_lt_64 (mlen : Nat) : zeroPadBytes mlen < 64 := by
  rw [zeroPadBytes_eq_mod]
  omega

theorem totalPaddedLen_mod_64 (mlen : Nat) : totalPaddedLen mlen % 64 = 0 := by
  unfold totalPaddedLen
  rw [zeroPadBytes_eq_mod]
  omega

theorem totalPaddedLen_ge_64 (mlen : Nat) : 64 ≤ totalPaddedLen mlen := by
  unfold totalPaddedLen
  rw [zeroPadBytes_eq_mod]
  omega

theorem totalPaddedLen_pos (mlen : Nat) : 0 < totalPaddedLen mlen := by
  have h := totalPaddedLen_ge_64 mlen
  omega

theorem blockCount_pos (mlen : Nat) : 0 < blockCount mlen := by
  unfold blockCount
  have h := totalPaddedLen_ge_64 mlen
  omega

theorem blockCount_closed_form (mlen : Nat) :
    blockCount mlen = mlen / 64 + (if mlen % 64 < 56 then 1 else 2) := by
  unfold blockCount totalPaddedLen
  rw [zeroPadBytes_eq_mod]
  split <;> omega

theorem totalPaddedLen_eq_64_mul_blockCount (mlen : Nat) :
    totalPaddedLen mlen = 64 * blockCount mlen := by
  unfold blockCount
  have hmod := totalPaddedLen_mod_64 mlen
  omega

theorem sha256PadBody_length (msg : List UInt8) :
    (sha256PadBody msg).length = msg.length + 1 + zeroPadBytes msg.length := by
  simp [sha256PadBody]
  omega

theorem sha256Pad_length (msg : List UInt8) :
    (sha256Pad msg).length = totalPaddedLen msg.length := by
  simp [sha256Pad, sha256PadBody, encodeU64BE_length, totalPaddedLen]
  omega

/-- Core alignment property: `(sha256Pad msg).length` is always a positive multiple of 64. -/
theorem sha256Pad_length_pos_multiple_64 (msg : List UInt8) :
    ∃ k : Nat, 0 < k ∧ (sha256Pad msg).length = 64 * k := by
  refine ⟨blockCount msg.length, blockCount_pos msg.length, ?_⟩
  rw [sha256Pad_length, totalPaddedLen_eq_64_mul_blockCount]

theorem sha256Pad_length_mod_64 (msg : List UInt8) :
    (sha256Pad msg).length % 64 = 0 := by
  rw [sha256Pad_length]
  exact totalPaddedLen_mod_64 msg.length

theorem sha256Pad_length_dvd_64 (msg : List UInt8) :
    64 ∣ (sha256Pad msg).length := by
  refine ⟨blockCount msg.length, ?_⟩
  rw [sha256Pad_length, totalPaddedLen_eq_64_mul_blockCount]

theorem sha256Pad_length_ge_64 (msg : List UInt8) :
    64 ≤ (sha256Pad msg).length := by
  rw [sha256Pad_length]
  exact totalPaddedLen_ge_64 msg.length

theorem sha256Pad_length_pos (msg : List UInt8) :
    0 < (sha256Pad msg).length := by
  have h := sha256Pad_length_ge_64 msg
  omega

theorem sha256Pad_length_tight_bounds (msg : List UInt8) :
    msg.length + 9 ≤ (sha256Pad msg).length ∧ (sha256Pad msg).length ≤ msg.length + 72 := by
  rw [sha256Pad_length]
  unfold totalPaddedLen
  have hz := zeroPadBytes_lt_64 msg.length
  omega

/-- Exact FIPS 180-4 §5.1.1 bit-level congruence:
    `l + 1 + k ≡ 448 (mod 512)`, where `l = 8 * msg.length` and `k = 7 + 8 * zeroPadBytes msg.length`. -/
theorem sha256Pad_fips_bit_congruence (msg : List UInt8) :
    (8 * msg.length + 1 + (7 + 8 * zeroPadBytes msg.length)) % 512 = 448 := by
  rw [zeroPadBytes_eq_mod]
  omega

/-- Total padded bit length is a positive multiple of 512 bits. -/
theorem sha256Pad_bit_length_pos_multiple_512 (msg : List UInt8) :
    ∃ k : Nat, 0 < k ∧ 8 * (sha256Pad msg).length = 512 * k := by
  rcases sha256Pad_length_pos_multiple_64 msg with ⟨k, hkpos, hlen⟩
  refine ⟨k, hkpos, ?_⟩
  omega

/-- Boundary length checks at key 64-byte block transitions. -/
theorem totalPaddedLen_boundaries :
    totalPaddedLen 0 = 64 ∧
    totalPaddedLen 55 = 64 ∧
    totalPaddedLen 56 = 128 ∧
    totalPaddedLen 63 = 128 ∧
    totalPaddedLen 64 = 128 ∧
    totalPaddedLen 119 = 128 ∧
    totalPaddedLen 120 = 192 := by
  decide

/-! ## 3. Equivalence with `zed/lib/crypto.zed` Indexed Loop Construction -/

/-- Exact byte-at-index function matching the `for i in 0..<total` loop in `zed/lib/crypto.zed`. -/
def sha256PadByteAt (msg : List UInt8) (i : Nat) : UInt8 :=
  let mlen := msg.length
  let zpad := zeroPadBytes mlen
  if h : i < mlen then
    msg[i]
  else if i = mlen then
    0x80
  else if i < mlen + 1 + zpad then
    0x00
  else
    let bIdx := (i - (mlen + 1 + zpad)) % 8
    UInt8.ofNat ((8 * mlen) / 2 ^ ((7 - bIdx) * 8))

/-- Indexed loop construction mirroring `sha256_pad` in `zed/lib/crypto.zed`. -/
def sha256PadIndexed (msg : List UInt8) : List UInt8 :=
  (List.range (totalPaddedLen msg.length)).map (sha256PadByteAt msg)

theorem sha256PadIndexed_length (msg : List UInt8) :
    (sha256PadIndexed msg).length = totalPaddedLen msg.length := by
  simp [sha256PadIndexed]

theorem sha256PadIndexed_eq_sha256Pad (msg : List UInt8) :
    sha256PadIndexed msg = sha256Pad msg := by
  apply List.ext_getElem
  · rw [sha256PadIndexed_length, sha256Pad_length]
  · intro i hi1 hi2
    have hi : i < totalPaddedLen msg.length := by
      simpa [sha256PadIndexed_length] using hi1
    simp only [sha256PadIndexed, List.getElem_map, List.getElem_range]
    unfold sha256PadByteAt
    simp only [sha256Pad, sha256PadBody]
    by_cases h1 : i < msg.length
    · rw [dite_eq_left h1]
      have hbody : i < (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length := by
        simp; omega
      rw [List.getElem_append_left hbody]
      have hprefix : i < (msg ++ [0x80]).length := by
        simp; omega
      rw [List.getElem_append_left hprefix]
      rw [List.getElem_append_left h1]
    · rw [dite_eq_right h1]
      by_cases h2 : i = msg.length
      · rw [ite_eq_left h2]
        have hbody : i < (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length := by
          simp; omega
        rw [List.getElem_append_left hbody]
        have hprefix : i < (msg ++ [0x80]).length := by
          simp; omega
        rw [List.getElem_append_left hprefix]
        rw [List.getElem_append_right (by omega)]
        simp [h2]
      · rw [ite_eq_right h2]
        by_cases h3 : i < msg.length + 1 + zeroPadBytes msg.length
        · rw [ite_eq_left h3]
          have hbody : i < (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length := by
            simp; omega
          rw [List.getElem_append_left hbody]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        · rw [ite_eq_right h3]
          have hbodyLen : (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length =
              msg.length + 1 + zeroPadBytes msg.length := by
            simp; omega
          have hge : (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length ≤ i := by
            omega
          rw [List.getElem_append_right hge]
          have hk : i - (msg.length + 1 + zeroPadBytes msg.length) < 8 := by
            unfold totalPaddedLen at hi
            omega
          have hmod : (i - (msg.length + 1 + zeroPadBytes msg.length)) % 8 =
              i - (msg.length + 1 + zeroPadBytes msg.length) := Nat.mod_eq_of_lt hk
          rw [hmod]
          have hidx : i - (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length =
              i - (msg.length + 1 + zeroPadBytes msg.length) := by
            omega
          have hEq := (encodeU64BE_getElem (8 * msg.length)
            (i - (msg.length + 1 + zeroPadBytes msg.length)) hk).symm
          have hStep : (encodeU64BE (8 * msg.length))[i - (msg.length + 1 + zeroPadBytes msg.length)]'(by
              simp [encodeU64BE_length]; exact hk) =
            (encodeU64BE (8 * msg.length))[i - (msg ++ [0x80] ++ List.replicate (zeroPadBytes msg.length) 0x00).length]'(by
              simp [encodeU64BE_length]; omega) := by
            congr 1
            exact hidx.symm
          exact hEq.trans hStep

/-! ## 4. Unconditional Injectivity Over All Byte Sequences -/

private theorem padBody_getElem_delim (msg : List UInt8) :
    (sha256PadBody msg)[msg.length]'(by simp [sha256PadBody_length]; omega) = 0x80 := by
  simp only [sha256PadBody]
  have h1 : msg.length < (msg ++ [0x80]).length := by simp
  rw [List.getElem_append_left h1]
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem padBody_getElem_zero (msg : List UInt8) (j : Nat)
    (hj1 : msg.length + 1 ≤ j) (hj2 : j < (sha256PadBody msg).length) :
    (sha256PadBody msg)[j]'hj2 = 0x00 := by
  simp only [sha256PadBody]
  have hge : (msg ++ [0x80]).length ≤ j := by simp; omega
  rw [List.getElem_append_right hge]
  simp

/-- Unconditional injectivity of the padding body `msg ++ [0x80] ++ 0x00^z`:
    even without knowing `z1` or `z2` (and without any length cap), the `0x80`
    delimiter strictly separates `msg` from trailing `0x00` bytes. -/
theorem sha256PadBody_injective (m1 m2 : List UInt8)
    (h : sha256PadBody m1 = sha256PadBody m2) : m1 = m2 := by
  have hlenEq : (sha256PadBody m1).length = (sha256PadBody m2).length :=
    congrArg List.length h
  have hmLenEq : m1.length = m2.length := by
    by_cases hlt : m1.length < m2.length
    · exfalso
      have hidx2 : m2.length < (sha256PadBody m2).length := by
        rw [sha256PadBody_length]; omega
      have hidx1 : m2.length < (sha256PadBody m1).length := by
        omega
      have hget : (sha256PadBody m1)[m2.length]'hidx1 = (sha256PadBody m2)[m2.length]'hidx2 := by
        simp only [h]
      have hzero : (sha256PadBody m1)[m2.length]'hidx1 = 0x00 :=
        padBody_getElem_zero m1 m2.length (by omega) hidx1
      have hdelim : (sha256PadBody m2)[m2.length]'hidx2 = 0x80 :=
        padBody_getElem_delim m2
      rw [hzero, hdelim] at hget
      exact absurd hget (by decide)
    · by_cases hgt : m2.length < m1.length
      · exfalso
        have hidx1 : m1.length < (sha256PadBody m1).length := by
          rw [sha256PadBody_length]; omega
        have hidx2 : m1.length < (sha256PadBody m2).length := by
          omega
        have hget : (sha256PadBody m1)[m1.length]'hidx1 = (sha256PadBody m2)[m1.length]'hidx2 := by
          simp only [h]
        have hdelim : (sha256PadBody m1)[m1.length]'hidx1 = 0x80 :=
          padBody_getElem_delim m1
        have hzero : (sha256PadBody m2)[m1.length]'hidx2 = 0x00 :=
          padBody_getElem_zero m2 m1.length (by omega) hidx2
        rw [hdelim, hzero] at hget
        exact absurd hget (by decide)
      · omega
  have htake := congrArg (List.take m1.length) h
  simp only [sha256PadBody, List.append_assoc] at htake
  rw [List.take_left' rfl] at htake
  rw [hmLenEq, List.take_left' rfl] at htake
  exact htake

/-- Taking the prefix of length `L - 8` recovers `sha256PadBody msg` from `sha256Pad msg`. -/
theorem sha256Pad_take_body (msg : List UInt8) :
    (sha256Pad msg).take ((sha256Pad msg).length - 8) = sha256PadBody msg := by
  have hlen : (sha256Pad msg).length - 8 = (sha256PadBody msg).length := by
    simp [sha256Pad, encodeU64BE_length]
  rw [hlen, sha256Pad, List.take_left' rfl]

/-- Dropping `L - 8` bytes recovers the 8-byte big-endian bit-length trailer. -/
theorem sha256Pad_drop_trailer (msg : List UInt8) :
    (sha256Pad msg).drop ((sha256Pad msg).length - 8) = encodeU64BE (8 * msg.length) := by
  have hlen : (sha256Pad msg).length - 8 = (sha256PadBody msg).length := by
    simp [sha256Pad, encodeU64BE_length]
  rw [hlen, sha256Pad, List.drop_left' rfl]

/-- **Main Injectivity Theorem**: FIPS 180-4 SHA-256 message padding is unconditionally
    injective over ALL byte sequences `List UInt8`. -/
theorem sha256Pad_injective (m1 m2 : List UInt8)
    (h : sha256Pad m1 = sha256Pad m2) : m1 = m2 := by
  have hbody : sha256PadBody m1 = sha256PadBody m2 := by
    rw [← sha256Pad_take_body m1, ← sha256Pad_take_body m2, h]
  exact sha256PadBody_injective m1 m2 hbody

/-- Injectivity also holds directly for Zed's indexed implementation `sha256PadIndexed`. -/
theorem sha256PadIndexed_injective (m1 m2 : List UInt8)
    (h : sha256PadIndexed m1 = sha256PadIndexed m2) : m1 = m2 := by
  rw [sha256PadIndexed_eq_sha256Pad, sha256PadIndexed_eq_sha256Pad] at h
  exact sha256Pad_injective m1 m2 h

/-- Distinct byte sequences always produce distinct padded outputs. -/
theorem sha256Pad_ne_of_ne {m1 m2 : List UInt8} (hne : m1 ≠ m2) :
    sha256Pad m1 ≠ sha256Pad m2 :=
  fun heq => hne (sha256Pad_injective m1 m2 heq)

/-! ## 5. Merkle-Damgård Strengthening (Suffix-Freeness) -/

/-- For FIPS-valid messages (`length < 2^61` bytes, i.e. bit-length `< 2^64`),
    decoding the last 8 bytes of `sha256Pad msg` recovers `8 * msg.length` exactly. -/
theorem sha256Pad_recover_bit_length (msg : List UInt8) (hvalid : msg.length < 2 ^ 61) :
    decodeU64BE ((sha256Pad msg).drop ((sha256Pad msg).length - 8)) = 8 * msg.length := by
  rw [sha256Pad_drop_trailer]
  apply decodeU64BE_encodeU64BE_lt
  omega

/-- Merkle-Damgård strengthening: for FIPS-valid messages (`< 2^61` bytes),
    no padded message can be a proper suffix of another padded message. -/
theorem sha256Pad_suffix_free (pfx m1 m2 : List UInt8)
    (h1 : m1.length < 2 ^ 61) (h2 : m2.length < 2 ^ 61)
    (hsuf : pfx ++ sha256Pad m1 = sha256Pad m2) :
    pfx = [] ∧ m1 = m2 := by
  have hlen2 : (sha256Pad m2).length = pfx.length + (sha256Pad m1).length := by
    rw [← hsuf, List.length_append]
  have hge8 : 8 ≤ (sha256Pad m1).length := by
    have h64 := sha256Pad_length_ge_64 m1
    omega
  have hdrop : (sha256Pad m2).drop ((sha256Pad m2).length - 8) =
      (sha256Pad m1).drop ((sha256Pad m1).length - 8) := by
    rw [← hsuf]
    have hsplit : (pfx ++ sha256Pad m1).length - 8 =
        pfx.length + ((sha256Pad m1).length - 8) := by
      rw [List.length_append]
      omega
    rw [hsplit, List.drop_append]
    simp [Nat.add_sub_cancel_left]
  have hbits : 8 * m2.length = 8 * m1.length := by
    rw [← sha256Pad_recover_bit_length m2 h2, ← sha256Pad_recover_bit_length m1 h1, hdrop]
  have hmlen : m1.length = m2.length := by omega
  have hpadlen : (sha256Pad m1).length = (sha256Pad m2).length := by
    rw [sha256Pad_length, sha256Pad_length, hmlen]
  have hpfxLen : pfx.length = 0 := by omega
  have hpfxNil : pfx = [] := List.eq_nil_of_length_eq_zero hpfxLen
  rw [hpfxNil, List.nil_append] at hsuf
  exact ⟨hpfxNil, sha256Pad_injective m1 m2 hsuf⟩

/-! ## 6. Executable Inverses (`sha256Unpad` and `sha256UnpadUnbounded`) -/

/-- FIPS-valid executable inverse using the 8-byte length trailer and verifying
    block alignment, delimiter byte `0x80`, zero padding, and exact length. -/
def sha256Unpad (padded : List UInt8) : Option (List UInt8) :=
  if padded.length < 64 || padded.length % 64 != 0 then
    none
  else
    let trailer := padded.drop (padded.length - 8)
    let bitLen := decodeU64BE trailer
    if bitLen % 8 != 0 then
      none
    else
      let mlen := bitLen / 8
      if padded.length != totalPaddedLen mlen then
        none
      else
        let candidate := padded.take mlen
        if sha256Pad candidate == padded then
          some candidate
        else
          none

theorem sha256Unpad_sha256Pad (msg : List UInt8) (hvalid : msg.length < 2 ^ 61) :
    sha256Unpad (sha256Pad msg) = some msg := by
  unfold sha256Unpad
  dsimp only
  have hbit : decodeU64BE ((sha256Pad msg).drop ((sha256Pad msg).length - 8)) = 8 * msg.length :=
    sha256Pad_recover_bit_length msg hvalid
  have hdiv : (8 * msg.length) / 8 = msg.length := by omega
  have htake : (sha256Pad msg).take msg.length = msg := by
    simp only [sha256Pad, sha256PadBody, List.append_assoc]
    exact List.take_left' rfl
  rw [hbit, hdiv, htake]
  simp [sha256Pad_length, totalPaddedLen_ge_64, totalPaddedLen_mod_64]

/-- Strip trailing `0x00` bytes from a reversed byte list, then consume a single `0x80`. -/
def stripRevZeroAndDelim : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest =>
    if b == 0x00 then
      stripRevZeroAndDelim rest
    else if b == 0x80 then
      some rest.reverse
    else
      none

/-- Length-unbounded executable inverse that works for EVERY `msg : List UInt8`,
    regardless of `msg.length`, by scanning past trailing `0x00` bytes to the `0x80` delimiter. -/
def sha256UnpadUnbounded (padded : List UInt8) : Option (List UInt8) :=
  if padded.length < 64 || padded.length % 64 != 0 then
    none
  else
    let body := padded.take (padded.length - 8)
    stripRevZeroAndDelim body.reverse

private theorem stripRevZeroAndDelim_replicate_zero (z : Nat) (rest : List UInt8) :
    stripRevZeroAndDelim (List.replicate z 0x00 ++ rest) = stripRevZeroAndDelim rest := by
  induction z with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, stripRevZeroAndDelim, ih]

theorem sha256UnpadUnbounded_sha256Pad (msg : List UInt8) :
    sha256UnpadUnbounded (sha256Pad msg) = some msg := by
  unfold sha256UnpadUnbounded
  have hge : ¬ ((sha256Pad msg).length < 64) := by
    have h := sha256Pad_length_ge_64 msg; omega
  have hmod : (sha256Pad msg).length % 64 = 0 := sha256Pad_length_mod_64 msg
  simp only [hge, hmod, bne_self_eq_false, Bool.false_or, decide_false]
  rw [sha256Pad_take_body]
  simp only [sha256PadBody, List.reverse_append, List.reverse_replicate, List.reverse_singleton]
  rw [stripRevZeroAndDelim_replicate_zero]
  simp [stripRevZeroAndDelim]

/-! ## 7. Necessity Counterexamples (Why `0x80` and the 64-Bit Trailer Are Required) -/

/-- Broken padding omitting the `0x80` delimiter byte. -/
def padWithoutDelim (msg : List UInt8) : List UInt8 :=
  let z := (56 - msg.length % 64) % 64
  msg ++ List.replicate z 0x00

/-- Without `0x80`, `[0x00]` and `[]` collide! -/
theorem padWithoutDelim_not_injective :
    ∃ m1 m2 : List UInt8, m1 ≠ m2 ∧ padWithoutDelim m1 = padWithoutDelim m2 := by
  refine ⟨[], [0x00], by decide, ?_⟩
  decide

/-- Broken padding with `0x80` + zeros to a 64-byte boundary but omitting the 64-bit length trailer. -/
def padWithoutLength (msg : List UInt8) : List UInt8 :=
  let z := (63 - msg.length % 64) % 64
  msg ++ [0x80] ++ List.replicate z 0x00

/-- Without the 64-bit length trailer, `padWithoutLength []` is a proper suffix of
    `padWithoutLength (List.replicate 64 0x00)`, breaking Merkle-Damgård strengthening. -/
theorem padWithoutLength_not_suffix_free :
    ∃ pfx m1 m2 : List UInt8,
      pfx ≠ [] ∧ pfx ++ padWithoutLength m1 = padWithoutLength m2 := by
  refine ⟨List.replicate 64 0x00, [], List.replicate 64 0x00, by decide, ?_⟩
  decide

/-! ## 8. FIPS 180-4 Concrete Vector Verification -/

/-- Empty message `""` pads to 64 bytes: `0x80` followed by 63 zero bytes. -/
theorem fips_vector_empty :
    sha256Pad [] = [0x80] ++ List.replicate 63 0x00 := by
  decide

/-- `"abc"` (`[0x61, 0x62, 0x63]`, 24 bits = `0x18`) pads to 64 bytes with trailer `0x18`. -/
theorem fips_vector_abc :
    sha256Pad [0x61, 0x62, 0x63] =
      [0x61, 0x62, 0x63, 0x80] ++ List.replicate 59 0x00 ++ [0x18] := by
  decide

/-- 55-byte message fits in exactly 1 block (64 bytes); 56-byte message spills to 2 blocks (128 bytes). -/
theorem fips_vector_55_56_transition :
    (sha256Pad (List.replicate 55 0x61)).length = 64 ∧
    (sha256Pad (List.replicate 56 0x61)).length = 128 := by
  simp [sha256Pad_length, totalPaddedLen, zeroPadBytes]

/-! ## 9. Master Soundness Certificate -/

/-- Combined soundness theorem for FIPS 180-4 SHA-256 message padding (`zed/lib/crypto.zed`):
    1. For every byte sequence, padded length is a positive multiple of 64 bytes.
    2. Zed's indexed loop implementation is bit-for-bit equal to the FIPS 180-4 specification.
    3. Padding is unconditionally injective over all byte sequences `List UInt8`.
    4. For FIPS-valid messages (`length < 2^61`), padding is suffix-free and `sha256Unpad`
       is an exact left-inverse; `sha256UnpadUnbounded` is an exact left-inverse for all messages. -/
theorem w104_cu_sha256_pad_sound :
    (∀ msg : List UInt8, ∃ k : Nat, 0 < k ∧ (sha256Pad msg).length = 64 * k) ∧
    (∀ msg : List UInt8, sha256PadIndexed msg = sha256Pad msg) ∧
    (∀ m1 m2 : List UInt8, sha256Pad m1 = sha256Pad m2 → m1 = m2) ∧
    (∀ pfx m1 m2 : List UInt8, m1.length < 2 ^ 61 → m2.length < 2 ^ 61 →
      pfx ++ sha256Pad m1 = sha256Pad m2 → pfx = [] ∧ m1 = m2) ∧
    (∀ msg : List UInt8, msg.length < 2 ^ 61 → sha256Unpad (sha256Pad msg) = some msg) ∧
    (∀ msg : List UInt8, sha256UnpadUnbounded (sha256Pad msg) = some msg) :=
  ⟨ sha256Pad_length_pos_multiple_64
  , sha256PadIndexed_eq_sha256Pad
  , sha256Pad_injective
  , sha256Pad_suffix_free
  , sha256Unpad_sha256Pad
  , sha256UnpadUnbounded_sha256Pad ⟩

end W104CuSha256PadSound
