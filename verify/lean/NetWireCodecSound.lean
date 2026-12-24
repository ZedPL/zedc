/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CleverNet Network Wire-Codec Laws
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/NetWireCodecSound.lean

  Complete zero-trust, zero-import formal proofs covering four network wire-codec
  pillars plus two explicit fail-closed negative-control counterexample theorems:

    Part 1 — QUIC RFC 9000 Variable-Length Integer (`varint`, 1/2/4/8-byte)
      - Positive:
          * `quic_varint_encode_decode_roundtrip`
          * `quic_varint_encode_canonical`
          * `quic_varint_decode_encode_canonical`
          * `quic_varint_encode_injective`
          * `quic_varint_decode_lt_pow62`

    Part 2 — HTTP/2 9-Byte Frame Header (RFC 9113 §4.1)
      - Positive:
          * `h2_header_encode_length`
          * `h2_header_encode_decode_roundtrip`
          * `h2_header_decode_ignores_rbit`
          * `h2_header_decode_well_formed`
          * `h2_header_decode_encode_canonical`

    Part 3 — HPACK Prefix-Integer Codec (RFC 7541 §5.1, N ∈ {4, 5, 6, 7})
      - Positive:
          * `hpack_int_encode_decode_roundtrip`
          * `hpack_int_encode_canonical`
          * `hpack_int_decode_encode_canonical`
          * `hpack_int_encode_injective`

    Part 4 — TLS 1.3 Record Plaintext Fragment Cap <= 16384 (RFC 8446 §5.1)
      - Positive:
          * `tls13_parse_enforces_plaintext_cap`
          * `tls13_parse_rejects_overflow`
          * `tls13_encode_decode_roundtrip`
          * `tls13_fragment_all_capped`
          * `tls13_fragment_reassemble_exact`

    Part 5 — Negative Controls (Fail-Closed & Corruption Witnesses)
      - Negative Control 1:
          * `neg_quic_varint_truncated_prefix_fails`
      - Negative Control 2:
          * `neg_h2_unmasked_rbit_corrupts_stream_id`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/NetWireCodecSound.lean
-/

namespace ZedVerify.NetWireCodecSound

/-! ============================================================================
    Helper Lemmas for UInt8 Byte Arithmetic
    ============================================================================ -/

private theorem uint8_toNat_ofNat_lt (n : Nat) (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  have ha : UInt8.ofNat a.toNat = a := UInt8.ofNat_toNat
  have hb : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [← ha, ← hb, h]

private theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.ofNat_toNat

private theorem uint8_toNat_lt_256 (b : UInt8) : b.toNat < 256 :=
  b.toBitVec.isLt

private theorem nat_recomb_16 (x : Nat) :
    x / 256 * 256 + x % 256 = x := by omega

private theorem nat_recomb_24 (x : Nat) (_hx : x < 16777216) :
    x / 65536 * 65536 + (x / 256) % 256 * 256 + x % 256 = x := by omega

private theorem nat_recomb_31_r0 (x : Nat) (hx : x < 2147483648) :
    (0 + x / 16777216) % 128 * 16777216 +
    (x / 65536) % 256 * 65536 + (x / 256) % 256 * 256 + x % 256 = x := by omega

private theorem nat_recomb_31_r1 (x : Nat) (hx : x < 2147483648) :
    (128 + x / 16777216) % 128 * 16777216 +
    (x / 65536) % 256 * 65536 + (x / 256) % 256 * 256 + x % 256 = x := by omega

private theorem nat_recomb_31_unmasked (x : Nat) (_hx : x < 2147483648) :
    (128 + x / 16777216) * 16777216 +
    (x / 65536) % 256 * 65536 + (x / 256) % 256 * 256 + x % 256 = x + 2147483648 := by omega

/-! ============================================================================
    Part 1: QUIC RFC 9000 Variable-Length Integer (1/2/4/8-byte varint)
    ============================================================================ -/

/-- RFC 9000 §16 maximum representable varint bound: `2^62 = 4611686018427387904`. -/
def QUIC_VARINT_MAX : Nat := 4611686018427387904

/-- Canonical encoded byte length of a QUIC varint `n < 2^62`. -/
def quicVarintLen (n : Nat) : Nat :=
  if n < 64 then 1
  else if n < 16384 then 2
  else if n < 1073741824 then 4
  else 8

/-- Encode a QUIC RFC 9000 variable-length integer `n < 2^62` in minimal
    1, 2, 4, or 8 big-endian bytes with 2-bit length prefix tag.
    Returns `none` if `n ≥ 2^62`. -/
def quicVarintEncode (n : Nat) : Option (List UInt8) :=
  if n < 64 then
    some [UInt8.ofNat n]
  else if n < 16384 then
    some [
      UInt8.ofNat (64 + n / 256),
      UInt8.ofNat (n % 256)
    ]
  else if n < 1073741824 then
    some [
      UInt8.ofNat (128 + n / 16777216),
      UInt8.ofNat ((n / 65536) % 256),
      UInt8.ofNat ((n / 256) % 256),
      UInt8.ofNat (n % 256)
    ]
  else if n < QUIC_VARINT_MAX then
    some [
      UInt8.ofNat (192 + n / 72057594037927936),
      UInt8.ofNat ((n / 281474976710656) % 256),
      UInt8.ofNat ((n / 1099511627776) % 256),
      UInt8.ofNat ((n / 4294967296) % 256),
      UInt8.ofNat ((n / 16777216) % 256),
      UInt8.ofNat ((n / 65536) % 256),
      UInt8.ofNat ((n / 256) % 256),
      UInt8.ofNat (n % 256)
    ]
  else
    none

/-- Decode a QUIC RFC 9000 variable-length integer from the head of `buf`,
    returning `(decoded_value, remaining_bytes)` or `none` on empty/truncated input. -/
def quicVarintDecode (buf : List UInt8) : Option (Nat × List UInt8) :=
  match buf with
  | [] => none
  | b0 :: rest =>
    let tag := b0.toNat / 64
    let v0  := b0.toNat % 64
    if tag == 0 then
      some (v0, rest)
    else if tag == 1 then
      match rest with
      | b1 :: tail =>
        some (v0 * 256 + b1.toNat, tail)
      | _ => none
    else if tag == 2 then
      match rest with
      | b1 :: b2 :: b3 :: tail =>
        some (v0 * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat, tail)
      | _ => none
    else
      match rest with
      | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
        some (
          v0 * 72057594037927936 +
          b1.toNat * 281474976710656 +
          b2.toNat * 1099511627776 +
          b3.toNat * 4294967296 +
          b4.toNat * 16777216 +
          b5.toNat * 65536 +
          b6.toNat * 256 +
          b7.toNat,
          tail)
      | _ => none

/-- Predicate characterizing canonical (minimal-length, exact-width) QUIC varint
    byte sequences for the bijection converse. -/
def quicVarintCanonical : List UInt8 → Prop
  | [b0] => b0.toNat / 64 = 0
  | [b0, b1] =>
    b0.toNat / 64 = 1 ∧ 64 ≤ (b0.toNat % 64) * 256 + b1.toNat
  | [b0, b1, b2, b3] =>
    b0.toNat / 64 = 2 ∧
    16384 ≤ (b0.toNat % 64) * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    b0.toNat / 64 = 3 ∧
    1073741824 ≤
      (b0.toNat % 64) * 72057594037927936 +
      b1.toNat * 281474976710656 +
      b2.toNat * 1099511627776 +
      b3.toNat * 4294967296 +
      b4.toNat * 16777216 +
      b5.toNat * 65536 +
      b6.toNat * 256 +
      b7.toNat
  | _ => False

/-- Theorem 1.1: Exact encode/decode round-trip for all `n < 2^62` with arbitrary
    trailing bytes `tail`. -/
theorem quic_varint_encode_decode_roundtrip (n : Nat) (hn : n < QUIC_VARINT_MAX)
    (tail : List UInt8) :
    ∃ bytes,
      quicVarintEncode n = some bytes ∧
      bytes.length = quicVarintLen n ∧
      quicVarintDecode (bytes ++ tail) = some (n, tail) := by
  unfold quicVarintEncode quicVarintLen QUIC_VARINT_MAX at *
  split
  · refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.cons_append, List.nil_append, quicVarintDecode]
    have h0 : (UInt8.ofNat n).toNat = n := uint8_toNat_ofNat_lt n (by omega)
    rw [h0]
    have htag : n / 64 = 0 := by omega
    have hmod : n % 64 = n := by omega
    simp only [htag, hmod, beq_self_eq_true, ↓reduceIte]
  · split
    · refine ⟨_, rfl, rfl, ?_⟩
      simp only [List.cons_append, List.nil_append, quicVarintDecode]
      have h0 : (UInt8.ofNat (64 + n / 256)).toNat = 64 + n / 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have h1 : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      rw [h0, h1]
      have htag : (64 + n / 256) / 64 = 1 := by omega
      have hval : (64 + n / 256) % 64 * 256 + n % 256 = n := by omega
      simp only [htag, show (1 == 0) = false from rfl, beq_self_eq_true,
                 Bool.false_eq_true, ↓reduceIte]
      rw [hval]
    · split
      · refine ⟨_, rfl, rfl, ?_⟩
        simp only [List.cons_append, List.nil_append, quicVarintDecode]
        have h0 : (UInt8.ofNat (128 + n / 16777216)).toNat = 128 + n / 16777216 :=
          uint8_toNat_ofNat_lt _ (by omega)
        have h1 : (UInt8.ofNat ((n / 65536) % 256)).toNat = (n / 65536) % 256 :=
          uint8_toNat_ofNat_lt _ (by omega)
        have h2 : (UInt8.ofNat ((n / 256) % 256)).toNat = (n / 256) % 256 :=
          uint8_toNat_ofNat_lt _ (by omega)
        have h3 : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
          uint8_toNat_ofNat_lt _ (by omega)
        rw [h0, h1, h2, h3]
        have htag : (128 + n / 16777216) / 64 = 2 := by omega
        have hval :
            (128 + n / 16777216) % 64 * 16777216 +
            (n / 65536) % 256 * 65536 +
            (n / 256) % 256 * 256 +
            n % 256 = n := by omega
        simp only [htag, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
                   beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        rw [hval]
      · refine ⟨_, rfl, rfl, ?_⟩
        simp only [List.cons_append, List.nil_append, quicVarintDecode]
        have h0 : (UInt8.ofNat (192 + n / 72057594037927936)).toNat =
            192 + n / 72057594037927936 := uint8_toNat_ofNat_lt _ (by omega)
        have h1 : (UInt8.ofNat ((n / 281474976710656) % 256)).toNat =
            (n / 281474976710656) % 256 := uint8_toNat_ofNat_lt _ (by omega)
        have h2 : (UInt8.ofNat ((n / 1099511627776) % 256)).toNat =
            (n / 1099511627776) % 256 := uint8_toNat_ofNat_lt _ (by omega)
        have h3 : (UInt8.ofNat ((n / 4294967296) % 256)).toNat =
            (n / 4294967296) % 256 := uint8_toNat_ofNat_lt _ (by omega)
        have h4 : (UInt8.ofNat ((n / 16777216) % 256)).toNat =
            (n / 16777216) % 256 := uint8_toNat_ofNat_lt _ (by omega)
        have h5 : (UInt8.ofNat ((n / 65536) % 256)).toNat =
            (n / 65536) % 256 := uint8_toNat_ofNat_lt _ (by omega)
        have h6 : (UInt8.ofNat ((n / 256) % 256)).toNat =
            (n / 256) % 256 := uint8_toNat_ofNat_lt _ (by omega)
        have h7 : (UInt8.ofNat (n % 256)).toNat =
            n % 256 := uint8_toNat_ofNat_lt _ (by omega)
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
        have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
        have hval :
            (192 + n / 72057594037927936) % 64 * 72057594037927936 +
            (n / 281474976710656) % 256 * 281474976710656 +
            (n / 1099511627776) % 256 * 1099511627776 +
            (n / 4294967296) % 256 * 4294967296 +
            (n / 16777216) % 256 * 16777216 +
            (n / 65536) % 256 * 65536 +
            (n / 256) % 256 * 256 +
            n % 256 = n := by omega
        simp only [htag, show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
                   show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [hval]

/-- Theorem 1.2: Every encoded QUIC varint is canonical. -/
theorem quic_varint_encode_canonical (n : Nat) (bytes : List UInt8)
    (h : quicVarintEncode n = some bytes) : quicVarintCanonical bytes := by
  unfold quicVarintEncode QUIC_VARINT_MAX at h
  split at h
  · cases h
    simp only [quicVarintCanonical]
    rw [uint8_toNat_ofNat_lt n (by omega)]
    omega
  · split at h
    · cases h
      simp only [quicVarintCanonical]
      have h0 : (UInt8.ofNat (64 + n / 256)).toNat = 64 + n / 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have h1 : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      rw [h0, h1]
      omega
    · split at h
      · cases h
        simp only [quicVarintCanonical]
        have h0 : (UInt8.ofNat (128 + n / 16777216)).toNat = 128 + n / 16777216 :=
          uint8_toNat_ofNat_lt _ (by omega)
        have h1 : (UInt8.ofNat ((n / 65536) % 256)).toNat = (n / 65536) % 256 :=
          uint8_toNat_ofNat_lt _ (by omega)
        have h2 : (UInt8.ofNat ((n / 256) % 256)).toNat = (n / 256) % 256 :=
          uint8_toNat_ofNat_lt _ (by omega)
        have h3 : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
          uint8_toNat_ofNat_lt _ (by omega)
        rw [h0, h1, h2, h3]
        omega
      · split at h
        · cases h
          simp only [quicVarintCanonical]
          have h0 : (UInt8.ofNat (192 + n / 72057594037927936)).toNat =
              192 + n / 72057594037927936 := uint8_toNat_ofNat_lt _ (by omega)
          have h1 : (UInt8.ofNat ((n / 281474976710656) % 256)).toNat =
              (n / 281474976710656) % 256 := uint8_toNat_ofNat_lt _ (by omega)
          have h2 : (UInt8.ofNat ((n / 1099511627776) % 256)).toNat =
              (n / 1099511627776) % 256 := uint8_toNat_ofNat_lt _ (by omega)
          have h3 : (UInt8.ofNat ((n / 4294967296) % 256)).toNat =
              (n / 4294967296) % 256 := uint8_toNat_ofNat_lt _ (by omega)
          have h4 : (UInt8.ofNat ((n / 16777216) % 256)).toNat =
              (n / 16777216) % 256 := uint8_toNat_ofNat_lt _ (by omega)
          have h5 : (UInt8.ofNat ((n / 65536) % 256)).toNat =
              (n / 65536) % 256 := uint8_toNat_ofNat_lt _ (by omega)
          have h6 : (UInt8.ofNat ((n / 256) % 256)).toNat =
              (n / 256) % 256 := uint8_toNat_ofNat_lt _ (by omega)
          have h7 : (UInt8.ofNat (n % 256)).toNat =
              n % 256 := uint8_toNat_ofNat_lt _ (by omega)
          rw [h0, h1, h2, h3, h4, h5, h6, h7]
          omega
        · contradiction

/-- Theorem 1.3: Bijection converse — decoding a canonical QUIC varint and
    re-encoding reproduces the exact original bytes. -/
theorem quic_varint_decode_encode_canonical (bytes : List UInt8) (n : Nat)
    (hcan : quicVarintCanonical bytes)
    (hdec : quicVarintDecode bytes = some (n, [])) :
    n < QUIC_VARINT_MAX ∧ quicVarintEncode n = some bytes := by
  match bytes with
  | [b0] =>
    simp only [quicVarintCanonical] at hcan
    have hb0 := uint8_toNat_lt_256 b0
    simp only [quicVarintDecode, hcan, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
               Prod.mk.injEq, and_true] at hdec
    subst hdec
    have hlt64 : b0.toNat % 64 < 64 := by omega
    refine ⟨by unfold QUIC_VARINT_MAX; omega, ?_⟩
    unfold quicVarintEncode
    simp only [hlt64, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    apply uint8_eq_of_toNat_eq
    rw [uint8_toNat_ofNat_lt _ (by omega)]
    omega
  | [b0, b1] =>
    simp only [quicVarintCanonical] at hcan
    rcases hcan with ⟨htag, hmin⟩
    have hb0 := uint8_toNat_lt_256 b0
    have hb1 := uint8_toNat_lt_256 b1
    simp only [quicVarintDecode, htag, show (1 == 0) = false from rfl, beq_self_eq_true,
               Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
               and_true] at hdec
    subst hdec
    refine ⟨by unfold QUIC_VARINT_MAX; omega, ?_⟩
    unfold quicVarintEncode
    have hge64 : ¬ (b0.toNat % 64 * 256 + b1.toNat < 64) := by omega
    have hlt16k : b0.toNat % 64 * 256 + b1.toNat < 16384 := by omega
    simp only [hge64, hlt16k, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    constructor
    · apply uint8_eq_of_toNat_eq
      rw [uint8_toNat_ofNat_lt _ (by omega)]
      omega
    · apply uint8_eq_of_toNat_eq
      rw [uint8_toNat_ofNat_lt _ (by omega)]
      omega
  | [b0, b1, b2, b3] =>
    simp only [quicVarintCanonical] at hcan
    rcases hcan with ⟨htag, hmin⟩
    have hb0 := uint8_toNat_lt_256 b0
    have hb1 := uint8_toNat_lt_256 b1
    have hb2 := uint8_toNat_lt_256 b2
    have hb3 := uint8_toNat_lt_256 b3
    simp only [quicVarintDecode, htag, show (2 == 0) = false from rfl,
               show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
               ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hdec
    subst hdec
    let v := b0.toNat % 64 * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat
    change v < QUIC_VARINT_MAX ∧ quicVarintEncode v = some [b0, b1, b2, b3]
    refine ⟨by unfold QUIC_VARINT_MAX; omega, ?_⟩
    unfold quicVarintEncode
    have h1 : ¬ (v < 64) := by omega
    have h2 : ¬ (v < 16384) := by omega
    have h3 : v < 1073741824 := by omega
    simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    simp only [quicVarintCanonical] at hcan
    rcases hcan with ⟨htag, hmin⟩
    have hb0 := uint8_toNat_lt_256 b0
    have hb1 := uint8_toNat_lt_256 b1
    have hb2 := uint8_toNat_lt_256 b2
    have hb3 := uint8_toNat_lt_256 b3
    have hb4 := uint8_toNat_lt_256 b4
    have hb5 := uint8_toNat_lt_256 b5
    have hb6 := uint8_toNat_lt_256 b6
    have hb7 := uint8_toNat_lt_256 b7
    simp only [quicVarintDecode, htag, show (3 == 0) = false from rfl,
               show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
               Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
               and_true] at hdec
    subst hdec
    let v := b0.toNat % 64 * 72057594037927936 +
             b1.toNat * 281474976710656 +
             b2.toNat * 1099511627776 +
             b3.toNat * 4294967296 +
             b4.toNat * 16777216 +
             b5.toNat * 65536 +
             b6.toNat * 256 +
             b7.toNat
    change v < QUIC_VARINT_MAX ∧ quicVarintEncode v = some [b0, b1, b2, b3, b4, b5, b6, b7]
    have hlt62 : v < QUIC_VARINT_MAX := by unfold QUIC_VARINT_MAX; omega
    refine ⟨hlt62, ?_⟩
    unfold quicVarintEncode
    have h1 : ¬ (v < 64) := by omega
    have h2 : ¬ (v < 16384) := by omega
    have h3 : ¬ (v < 1073741824) := by omega
    simp only [h1, h2, h3, hlt62, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    have hv_lt : v < 4611686018427387904 := hlt62
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
    · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  | [] | [_, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact False.elim hcan

/-- Theorem 1.4: Injectivity of `quicVarintEncode` on `[0, 2^62)`. -/
theorem quic_varint_encode_injective (n1 n2 : Nat)
    (h1 : n1 < QUIC_VARINT_MAX) (h2 : n2 < QUIC_VARINT_MAX)
    (heq : quicVarintEncode n1 = quicVarintEncode n2) : n1 = n2 := by
  rcases quic_varint_encode_decode_roundtrip n1 h1 [] with ⟨b1, he1, _, hd1⟩
  rcases quic_varint_encode_decode_roundtrip n2 h2 [] with ⟨b2, he2, _, hd2⟩
  rw [he1, he2, Option.some.injEq] at heq
  subst heq
  rw [List.append_nil] at hd1 hd2
  rw [hd1] at hd2
  cases hd2
  rfl

/-- Theorem 1.5: Every successfully decoded QUIC varint is strictly below `2^62`. -/
theorem quic_varint_decode_lt_pow62 (buf : List UInt8) (n : Nat) (rest : List UInt8)
    (h : quicVarintDecode buf = some (n, rest)) : n < QUIC_VARINT_MAX := by
  unfold QUIC_VARINT_MAX
  match buf with
  | [] => simp [quicVarintDecode] at h
  | b0 :: tail =>
    have hb0 := uint8_toNat_lt_256 b0
    unfold quicVarintDecode at h
    dsimp only at h
    split at h
    · cases h; omega
    · split at h
      · match tail with
        | [] => simp at h
        | b1 :: t1 =>
          have hb1 := uint8_toNat_lt_256 b1
          simp at h; rcases h with ⟨rfl, _⟩; omega
      · split at h
        · match tail with
          | b1 :: b2 :: b3 :: t3 =>
            have hb1 := uint8_toNat_lt_256 b1
            have hb2 := uint8_toNat_lt_256 b2
            have hb3 := uint8_toNat_lt_256 b3
            simp at h; rcases h with ⟨rfl, _⟩; omega
          | [] | [_] | [_, _] => simp at h
        · match tail with
          | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: t7 =>
            have hb1 := uint8_toNat_lt_256 b1
            have hb2 := uint8_toNat_lt_256 b2
            have hb3 := uint8_toNat_lt_256 b3
            have hb4 := uint8_toNat_lt_256 b4
            have hb5 := uint8_toNat_lt_256 b5
            have hb6 := uint8_toNat_lt_256 b6
            have hb7 := uint8_toNat_lt_256 b7
            simp at h; rcases h with ⟨rfl, _⟩; omega
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
          | [_, _, _, _, _] | [_, _, _, _, _, _] => simp at h

/-! ============================================================================
    Part 2: HTTP/2 9-Byte Frame Header (RFC 9113 §4.1)
    ============================================================================ -/

/-- HTTP/2 9-byte frame header fields (RFC 9113 §4.1):
    `length` (24-bit), `ftype` (8-bit), `flags` (8-bit), `streamId` (31-bit). -/
structure H2FrameHeader where
  length   : Nat
  ftype    : UInt8
  flags    : UInt8
  streamId : Nat
  deriving DecidableEq, Repr

/-- Well-formedness bounds for HTTP/2 frame header bit-widths:
    `length < 2^24` and `streamId < 2^31`. -/
def H2FrameHeader.WellFormed (h : H2FrameHeader) : Prop :=
  h.length < 16777216 ∧ h.streamId < 2147483648

/-- Encode an HTTP/2 frame header into 9 big-endian bytes with explicit reserved
    R-bit (RFC 9113 §4.1 requires encoders to set `rBit = false`). -/
def h2HeaderEncodeWithR (h : H2FrameHeader) (rBit : Bool) : List UInt8 :=
  let rMask : Nat := if rBit then 128 else 0
  [
    UInt8.ofNat (h.length / 65536),
    UInt8.ofNat ((h.length / 256) % 256),
    UInt8.ofNat (h.length % 256),
    h.ftype,
    h.flags,
    UInt8.ofNat (rMask + h.streamId / 16777216),
    UInt8.ofNat ((h.streamId / 65536) % 256),
    UInt8.ofNat ((h.streamId / 256) % 256),
    UInt8.ofNat (h.streamId % 256)
  ]

/-- Canonical HTTP/2 9-byte frame header encoder (R-bit cleared to 0). -/
def h2HeaderEncode (h : H2FrameHeader) : List UInt8 :=
  h2HeaderEncodeWithR h false

/-- Decode an HTTP/2 9-byte frame header from the head of `buf`, masking out
    the reserved high bit (R-bit) of byte 5 (`b5.toNat % 128`). -/
def h2HeaderDecode (buf : List UInt8) : Option (H2FrameHeader × List UInt8) :=
  match buf with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest =>
    let len := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
    let sid := (b5.toNat % 128) * 16777216 + b6.toNat * 65536 + b7.toNat * 256 + b8.toNat
    some ({ length := len, ftype := b3, flags := b4, streamId := sid }, rest)
  | _ => none

/-- Theorem 2.1: Every encoded HTTP/2 frame header is exactly 9 bytes. -/
theorem h2_header_encode_length (h : H2FrameHeader) :
    (h2HeaderEncode h).length = 9 := rfl

/-- Theorem 2.2: Exact round-trip ignoring the reserved R-bit (for both `rBit = false`
    and `rBit = true`) with arbitrary trailing payload `tail`. -/
theorem h2_header_decode_ignores_rbit (h : H2FrameHeader) (hwf : h.WellFormed)
    (rBit : Bool) (tail : List UInt8) :
    h2HeaderDecode (h2HeaderEncodeWithR h rBit ++ tail) = some (h, tail) := by
  rcases hwf with ⟨hlen, hsid⟩
  cases h with
  | mk len ftype flags sid =>
    dsimp only at hlen hsid
    simp only [h2HeaderEncodeWithR, List.cons_append, List.nil_append, h2HeaderDecode]
    have hb0 : (UInt8.ofNat (len / 65536)).toNat = len / 65536 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hb1 : (UInt8.ofNat ((len / 256) % 256)).toNat = (len / 256) % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hb2 : (UInt8.ofNat (len % 256)).toNat = len % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hb6 : (UInt8.ofNat ((sid / 65536) % 256)).toNat = (sid / 65536) % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hb7 : (UInt8.ofNat ((sid / 256) % 256)).toNat = (sid / 256) % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hb8 : (UInt8.ofNat (sid % 256)).toNat = sid % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    cases rBit <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hb5 : (UInt8.ofNat (0 + sid / 16777216)).toNat = 0 + sid / 16777216 :=
        uint8_toNat_ofNat_lt _ (by omega)
      rw [hb0, hb1, hb2, hb5, hb6, hb7, hb8]
      rw [nat_recomb_24 len hlen, nat_recomb_31_r0 sid hsid]
    · have hb5 : (UInt8.ofNat (128 + sid / 16777216)).toNat = 128 + sid / 16777216 :=
        uint8_toNat_ofNat_lt _ (by omega)
      rw [hb0, hb1, hb2, hb5, hb6, hb7, hb8]
      rw [nat_recomb_24 len hlen, nat_recomb_31_r1 sid hsid]

/-- Theorem 2.3: Exact HTTP/2 9-byte frame header encode/decode round-trip. -/
theorem h2_header_encode_decode_roundtrip (h : H2FrameHeader) (hwf : h.WellFormed)
    (tail : List UInt8) :
    h2HeaderDecode (h2HeaderEncode h ++ tail) = some (h, tail) :=
  h2_header_decode_ignores_rbit h hwf false tail

/-- Theorem 2.4: Every decoded HTTP/2 frame header satisfies 24-bit length and
    31-bit stream ID bounds. -/
theorem h2_header_decode_well_formed (buf : List UInt8) (h : H2FrameHeader)
    (rest : List UInt8) (hd : h2HeaderDecode buf = some (h, rest)) :
    h.WellFormed := by
  match buf with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: tail =>
    have hb0 := uint8_toNat_lt_256 b0
    have hb1 := uint8_toNat_lt_256 b1
    have hb2 := uint8_toNat_lt_256 b2
    have hb6 := uint8_toNat_lt_256 b6
    have hb7 := uint8_toNat_lt_256 b7
    have hb8 := uint8_toNat_lt_256 b8
    simp only [h2HeaderDecode, Option.some.injEq, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, _⟩
    unfold H2FrameHeader.WellFormed
    dsimp only
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _] =>
    simp [h2HeaderDecode] at hd

/-- Theorem 2.5: Bijection converse on canonical 9-byte HTTP/2 headers (R-bit = 0). -/
theorem h2_header_decode_encode_canonical (b0 b1 b2 b3 b4 b5 b6 b7 b8 : UInt8)
    (hr : b5.toNat < 128) (h : H2FrameHeader)
    (hd : h2HeaderDecode [b0, b1, b2, b3, b4, b5, b6, b7, b8] = some (h, [])) :
    h2HeaderEncode h = [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
  have hb0 := uint8_toNat_lt_256 b0
  have hb1 := uint8_toNat_lt_256 b1
  have hb2 := uint8_toNat_lt_256 b2
  have hb6 := uint8_toNat_lt_256 b6
  have hb7 := uint8_toNat_lt_256 b7
  have hb8 := uint8_toNat_lt_256 b8
  simp only [h2HeaderDecode, Option.some.injEq, Prod.mk.injEq, and_true] at hd
  subst hd
  simp only [h2HeaderEncode, h2HeaderEncodeWithR, Bool.false_eq_true, ↓reduceIte,
             List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, trivial, trivial, ?_, ?_, ?_, ?_⟩
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
  · apply uint8_eq_of_toNat_eq; rw [uint8_toNat_ofNat_lt _ (by omega)]; omega

/-! ============================================================================
    Part 3: HPACK Prefix-Integer Codec (RFC 7541 §5.1, N ∈ {4, 5, 6, 7})
    ============================================================================ -/

/-- Supported HPACK prefix widths `N ∈ {4, 5, 6, 7}` (RFC 7541 §5.1). -/
def ValidHpackPrefix (n : Nat) : Prop :=
  n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7

private theorem hpack_pow_bounds {n : Nat} (hn : ValidHpackPrefix n) :
    16 ≤ 2 ^ n ∧ 2 ^ n ≤ 128 ∧ 2 ^ n * 2 ^ (8 - n) = 256 := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide

/-- Encode the base-128 little-endian continuation bytes of `rem = val - (2^N - 1)`. -/
def hpackEncodeCont (rem : Nat) : List UInt8 :=
  if _ : rem < 128 then
    [UInt8.ofNat rem]
  else
    UInt8.ofNat (128 + rem % 128) :: hpackEncodeCont (rem / 128)
termination_by rem
decreasing_by omega

/-- Decode base-128 little-endian continuation bytes into `acc + decoded * mult`. -/
def hpackDecodeCont (acc mult : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      some (acc + b.toNat * mult, rest)
    else
      hpackDecodeCont (acc + (b.toNat - 128) * mult) (mult * 128) rest

/-- Encode an HPACK prefix integer with prefix width `N`, upper `(8 - N)` tag bits `hi`,
    and integer value `val`. -/
def hpackIntEncode (n hi val : Nat) : List UInt8 :=
  let pmax := 2 ^ n - 1
  if val < pmax then
    [UInt8.ofNat (hi * 2 ^ n + val)]
  else
    UInt8.ofNat (hi * 2 ^ n + pmax) :: hpackEncodeCont (val - pmax)

/-- Decode an HPACK prefix integer with prefix width `N` from the head of `buf`,
    returning `(hi_tag_bits, decoded_val, remaining_bytes)`. -/
def hpackIntDecode (n : Nat) (buf : List UInt8) : Option (Nat × Nat × List UInt8) :=
  match buf with
  | [] => none
  | b0 :: rest =>
    let pmax := 2 ^ n - 1
    let hi   := b0.toNat / 2 ^ n
    let low  := b0.toNat % 2 ^ n
    if low < pmax then
      some (hi, low, rest)
    else
      match hpackDecodeCont pmax 1 rest with
      | none => none
      | some (val, tail) => some (hi, val, tail)

/-- Canonicality predicate for HPACK base-128 continuation bytes:
    every non-final byte has MSB = 1, the final byte has MSB = 0, and
    multi-byte continuations have a non-zero final byte (no redundant zero padding). -/
def HpackContCanonical : List UInt8 → Prop
  | [b] => b.toNat < 128
  | b :: b' :: rest =>
    128 ≤ b.toNat ∧ HpackContCanonical (b' :: rest) ∧
    (match rest with
     | [] => 0 < b'.toNat
     | _ :: _ => True)
  | [] => False

/-- Canonicality predicate for a complete HPACK prefix-integer encoding. -/
def HpackIntCanonical (n : Nat) : List UInt8 → Prop
  | [b0] => b0.toNat % 2 ^ n < 2 ^ n - 1
  | b0 :: b1 :: rest =>
    b0.toNat % 2 ^ n = 2 ^ n - 1 ∧ HpackContCanonical (b1 :: rest)
  | [] => False

private theorem hpack_cont_roundtrip (rem acc mult : Nat) (tail : List UInt8) :
    hpackDecodeCont acc mult (hpackEncodeCont rem ++ tail) = some (acc + rem * mult, tail) := by
  unfold hpackEncodeCont
  split
  · rename_i hlt
    simp only [List.cons_append, List.nil_append, hpackDecodeCont]
    rw [uint8_toNat_ofNat_lt rem (by omega)]
    simp only [hlt, ↓reduceIte]
  · rename_i hge
    simp only [List.cons_append, hpackDecodeCont]
    rw [uint8_toNat_ofNat_lt (128 + rem % 128) (by omega)]
    have hnotlt : ¬ (128 + rem % 128 < 128) := by omega
    simp only [hnotlt, ↓reduceIte]
    have hsub : 128 + rem % 128 - 128 = rem % 128 := by omega
    rw [hsub]
    have hrecomb :
        acc + rem % 128 * mult + (rem / 128) * (mult * 128) = acc + rem * mult := by
      have h1 : (rem / 128) * (mult * 128) = (rem / 128 * 128) * mult := by
        rw [Nat.mul_comm mult 128, ← Nat.mul_assoc]
      rw [h1, Nat.add_assoc, ← Nat.add_mul]
      have h2 : rem % 128 + rem / 128 * 128 = rem := by omega
      rw [h2]
    rw [hpack_cont_roundtrip (rem / 128) (acc + rem % 128 * mult) (mult * 128) tail, hrecomb]
termination_by rem
decreasing_by omega

/-- Theorem 3.1: Exact HPACK prefix-integer encode/decode round-trip for all
    `N ∈ {4, 5, 6, 7}`, all valid upper tag bits `hi < 2^(8 - N)`, all `val : Nat`,
    and any trailing bytes `tail`. -/
theorem hpack_int_encode_decode_roundtrip (n hi val : Nat)
    (hn : ValidHpackPrefix n) (hhi : hi < 2 ^ (8 - n)) (tail : List UInt8) :
    hpackIntDecode n (hpackIntEncode n hi val ++ tail) = some (hi, val, tail) := by
  have ⟨hpow_lo, _, hpow_prod⟩ := hpack_pow_bounds hn
  unfold hpackIntEncode
  dsimp only
  split
  · rename_i hlt
    simp only [List.cons_append, List.nil_append, hpackIntDecode]
    have hbyte_lt : hi * 2 ^ n + val < 256 := by
      have h1 : (hi + 1) * 2 ^ n ≤ 2 ^ (8 - n) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hhi
      have h2 : 2 ^ (8 - n) * 2 ^ n = 256 := by rw [Nat.mul_comm]; exact hpow_prod
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [uint8_toNat_ofNat_lt _ hbyte_lt]
    have hdiv : (hi * 2 ^ n + val) / 2 ^ n = hi := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
    have hmod : (hi * 2 ^ n + val) % 2 ^ n = val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hdiv, hmod, hlt, ↓reduceIte]
  · rename_i hge
    simp only [List.cons_append, hpackIntDecode]
    have hbyte_lt : hi * 2 ^ n + (2 ^ n - 1) < 256 := by
      have h1 : (hi + 1) * 2 ^ n ≤ 2 ^ (8 - n) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hhi
      have h2 : 2 ^ (8 - n) * 2 ^ n = 256 := by rw [Nat.mul_comm]; exact hpow_prod
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [uint8_toNat_ofNat_lt _ hbyte_lt]
    have hdiv : (hi * 2 ^ n + (2 ^ n - 1)) / 2 ^ n = hi := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
    have hmod : (hi * 2 ^ n + (2 ^ n - 1)) % 2 ^ n = 2 ^ n - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hnotlt : ¬ (2 ^ n - 1 < 2 ^ n - 1) := Nat.lt_irrefl _
    simp only [hdiv, hmod, hnotlt, ↓reduceIte]
    rw [hpack_cont_roundtrip (val - (2 ^ n - 1)) (2 ^ n - 1) 1 tail]
    simp only [Nat.mul_one]
    have hre : 2 ^ n - 1 + (val - (2 ^ n - 1)) = val := by omega
    rw [hre]

private theorem hpack_encode_cont_canonical_aux (rem : Nat) :
    HpackContCanonical (hpackEncodeCont rem) ∧
    (0 < rem → match hpackEncodeCont rem with
      | [b] => 0 < b.toNat
      | _ => True) := by
  unfold hpackEncodeCont
  split
  · rename_i hlt
    constructor
    · simp only [HpackContCanonical]
      rw [uint8_toNat_ofNat_lt rem (by omega)]
      exact hlt
    · intro hpos
      simp only
      rw [uint8_toNat_ofNat_lt rem (by omega)]
      exact hpos
  · rename_i hge
    have hdiv_pos : 0 < rem / 128 := by omega
    rcases hpack_encode_cont_canonical_aux (rem / 128) with ⟨hcan_tail, hpos_tail⟩
    have hpos_head := hpos_tail hdiv_pos
    cases htail : hpackEncodeCont (rem / 128) with
    | nil =>
      rw [htail] at hcan_tail
      exact False.elim hcan_tail
    | cons b' rest =>
      rw [htail] at hcan_tail hpos_head
      constructor
      · simp only [HpackContCanonical]
        refine ⟨?_, hcan_tail, ?_⟩
        · rw [uint8_toNat_ofNat_lt _ (by omega)]; omega
        · cases rest with
          | nil => exact hpos_head
          | cons _ _ => trivial
      · intro _; trivial
termination_by rem
decreasing_by omega

/-- Theorem 3.2: Every HPACK prefix-integer encoding is canonical. -/
theorem hpack_int_encode_canonical (n hi val : Nat)
    (hn : ValidHpackPrefix n) (hhi : hi < 2 ^ (8 - n)) :
    HpackIntCanonical n (hpackIntEncode n hi val) := by
  have ⟨hpow_lo, _, hpow_prod⟩ := hpack_pow_bounds hn
  unfold hpackIntEncode
  dsimp only
  split
  · rename_i hlt
    simp only [HpackIntCanonical]
    have hbyte_lt : hi * 2 ^ n + val < 256 := by
      have h1 : (hi + 1) * 2 ^ n ≤ 2 ^ (8 - n) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hhi
      have h2 : 2 ^ (8 - n) * 2 ^ n = 256 := by rw [Nat.mul_comm]; exact hpow_prod
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [uint8_toNat_ofNat_lt _ hbyte_lt]
    have hmod : (hi * 2 ^ n + val) % 2 ^ n = val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    exact hlt
  · rename_i hge
    have hcan := (hpack_encode_cont_canonical_aux (val - (2 ^ n - 1))).1
    cases hcont : hpackEncodeCont (val - (2 ^ n - 1)) with
    | nil =>
      rw [hcont] at hcan
      exact False.elim hcan
    | cons b1 rest =>
      rw [hcont] at hcan
      simp only [HpackIntCanonical]
      refine ⟨?_, hcan⟩
      have hbyte_lt : hi * 2 ^ n + (2 ^ n - 1) < 256 := by
        have h1 : (hi + 1) * 2 ^ n ≤ 2 ^ (8 - n) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hhi
        have h2 : 2 ^ (8 - n) * 2 ^ n = 256 := by rw [Nat.mul_comm]; exact hpow_prod
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      rw [uint8_toNat_ofNat_lt _ hbyte_lt]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem hpack_decode_cont_shift (acc mult : Nat) (bs : List UInt8) :
    match hpackDecodeCont 0 1 bs with
    | none => hpackDecodeCont acc mult bs = none
    | some (v, rest) => hpackDecodeCont acc mult bs = some (acc + v * mult, rest) := by
  induction bs generalizing acc mult with
  | nil => simp [hpackDecodeCont]
  | cons b rest ih =>
    simp only [hpackDecodeCont]
    by_cases hb : b.toNat < 128
    · simp only [hb, ↓reduceIte, Nat.zero_add, Nat.mul_one]
    · simp only [hb, ↓reduceIte, Nat.zero_add, Nat.mul_one]
      have ih1 := ih (b.toNat - 128) 128
      have ih2 := ih (acc + (b.toNat - 128) * mult) (mult * 128)
      cases h0 : hpackDecodeCont 0 1 rest with
      | none =>
        rw [h0] at ih1 ih2
        rw [ih1, ih2]
      | some p =>
        rcases p with ⟨v, tl⟩
        rw [h0] at ih1 ih2
        rw [ih1, ih2]
        congr 2
        have h1 : (b.toNat - 128 + v * 128) * mult =
            (b.toNat - 128) * mult + v * (mult * 128) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 128 mult]
        rw [h1, Nat.add_assoc]

private theorem hpack_decode_cont_encode_canonical (bs : List UInt8) (v : Nat)
    (hcan : HpackContCanonical bs)
    (hdec : hpackDecodeCont 0 1 bs = some (v, [])) :
    hpackEncodeCont v = bs := by
  induction bs generalizing v with
  | nil => exact False.elim hcan
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [HpackContCanonical] at hcan
      simp only [hpackDecodeCont, hcan, ↓reduceIte, Nat.zero_add, Nat.mul_one,
                 Option.some.injEq, Prod.mk.injEq, and_true] at hdec
      subst hdec
      unfold hpackEncodeCont
      simp only [hcan, ↓reduceDIte, List.cons.injEq, and_true]
      exact uint8_ofNat_toNat_eq b
    | cons b' tail =>
      simp only [HpackContCanonical] at hcan
      rcases hcan with ⟨hb_ge, hcan_tail, hnz⟩
      have hb_lt256 := uint8_toNat_lt_256 b
      have hnotlt : ¬ (b.toNat < 128) := by omega
      rw [hpackDecodeCont] at hdec
      simp only [hnotlt, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hdec
      have hshift := hpack_decode_cont_shift (b.toNat - 128) 128 (b' :: tail)
      cases h0 : hpackDecodeCont 0 1 (b' :: tail) with
      | none =>
        rw [h0] at hshift
        rw [hshift] at hdec
        contradiction
      | some p =>
        rcases p with ⟨v', tl⟩
        rw [h0] at hshift
        rw [hshift] at hdec
        simp only [Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨hv, rfl⟩
        have hv'_pos : 0 < v' := by
          cases tail with
          | nil =>
            simp only [HpackContCanonical] at hcan_tail
            simp only [hpackDecodeCont, hcan_tail, ↓reduceIte, Nat.zero_add, Nat.mul_one,
                       Option.some.injEq, Prod.mk.injEq, and_true] at h0
            omega
          | cons b'' tail2 =>
            have hrec := ih v' hcan_tail h0
            cases hv'0 : v' with
            | zero =>
              rw [hv'0] at hrec
              unfold hpackEncodeCont at hrec
              simp at hrec
            | succ k => omega
        have hv_ge : ¬ (v < 128) := by omega
        have hv_div : v / 128 = v' := by omega
        have hv_mod : v % 128 = b.toNat - 128 := by omega
        unfold hpackEncodeCont
        simp only [hv_ge, ↓reduceDIte, hv_div, hv_mod, List.cons.injEq]
        constructor
        · apply uint8_eq_of_toNat_eq
          rw [uint8_toNat_ofNat_lt _ (by omega)]
          omega
        · exact ih v' hcan_tail h0

/-- Theorem 3.3: Bijection converse — decoding a canonical HPACK prefix-integer
    encoding and re-encoding reproduces the exact original bytes. -/
theorem hpack_int_decode_encode_canonical (n : Nat) (bytes : List UInt8)
    (hi val : Nat) (hn : ValidHpackPrefix n)
    (hcan : HpackIntCanonical n bytes)
    (hdec : hpackIntDecode n bytes = some (hi, val, [])) :
    hi < 2 ^ (8 - n) ∧ hpackIntEncode n hi val = bytes := by
  have ⟨hpow_lo, _, hpow_prod⟩ := hpack_pow_bounds hn
  match bytes with
  | [] => exact False.elim hcan
  | [b0] =>
    simp only [HpackIntCanonical] at hcan
    have hb0 := uint8_toNat_lt_256 b0
    simp only [hpackIntDecode, hcan, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
               and_true] at hdec
    rcases hdec with ⟨rfl, rfl⟩
    have hhi_lt : b0.toNat / 2 ^ n < 2 ^ (8 - n) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [Nat.mul_comm, hpow_prod]
      exact hb0
    refine ⟨hhi_lt, ?_⟩
    unfold hpackIntEncode
    simp only [hcan, ↓reduceIte, List.cons.injEq, and_true]
    apply uint8_eq_of_toNat_eq
    have hre : b0.toNat / 2 ^ n * 2 ^ n + b0.toNat % 2 ^ n = b0.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod b0.toNat (2 ^ n)
    rw [hre]
    exact uint8_toNat_ofNat_lt _ hb0
  | b0 :: b1 :: rest =>
    simp only [HpackIntCanonical] at hcan
    rcases hcan with ⟨hmod, hcan_cont⟩
    have hb0 := uint8_toNat_lt_256 b0
    have hhi_lt : b0.toNat / 2 ^ n < 2 ^ (8 - n) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [Nat.mul_comm, hpow_prod]
      exact hb0
    have hnotlt : ¬ (b0.toNat % 2 ^ n < 2 ^ n - 1) := by omega
    simp only [hpackIntDecode, hnotlt, ↓reduceIte] at hdec
    have hshift := hpack_decode_cont_shift (2 ^ n - 1) 1 (b1 :: rest)
    cases h0 : hpackDecodeCont 0 1 (b1 :: rest) with
    | none =>
      rw [h0] at hshift
      rw [hshift] at hdec
      contradiction
    | some p =>
      rcases p with ⟨v', tl⟩
      rw [h0] at hshift
      rw [hshift] at hdec
      simp only [Nat.mul_one, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl, rfl⟩
      refine ⟨hhi_lt, ?_⟩
      unfold hpackIntEncode
      have hge : ¬ (2 ^ n - 1 + v' < 2 ^ n - 1) := by omega
      simp only [hge, ↓reduceIte, List.cons.injEq]
      constructor
      · apply uint8_eq_of_toNat_eq
        have hre : b0.toNat / 2 ^ n * 2 ^ n + (2 ^ n - 1) = b0.toNat := by
          rw [← hmod, Nat.mul_comm]; exact Nat.div_add_mod b0.toNat (2 ^ n)
        rw [hre]
        exact uint8_toNat_ofNat_lt _ hb0
      · have hsub : 2 ^ n - 1 + v' - (2 ^ n - 1) = v' := by omega
        rw [hsub]
        exact hpack_decode_cont_encode_canonical (b1 :: rest) v' hcan_cont h0

/-- Theorem 3.4: Injectivity of `hpackIntEncode` for all `N ∈ {4, 5, 6, 7}`. -/
theorem hpack_int_encode_injective (n hi1 hi2 v1 v2 : Nat)
    (hn : ValidHpackPrefix n)
    (h1 : hi1 < 2 ^ (8 - n)) (h2 : hi2 < 2 ^ (8 - n))
    (heq : hpackIntEncode n hi1 v1 = hpackIntEncode n hi2 v2) :
    hi1 = hi2 ∧ v1 = v2 := by
  have hr1 := hpack_int_encode_decode_roundtrip n hi1 v1 hn h1 []
  have hr2 := hpack_int_encode_decode_roundtrip n hi2 v2 hn h2 []
  rw [List.append_nil] at hr1 hr2
  rw [heq] at hr1
  rw [hr1] at hr2
  cases hr2
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 4: TLS 1.3 Record Plaintext Fragment Cap <= 16384 (RFC 8446 §5.1)
    ============================================================================ -/

/-- RFC 8446 §5.1 maximum TLSPlaintext fragment length: `2^14 = 16384` bytes. -/
def TLS13_MAX_PLAINTEXT_LEN : Nat := 16384

/-- TLS 1.3 `TLSPlaintext` record structure (RFC 8446 §5.1). -/
structure Tls13PlaintextRecord where
  contentType   : UInt8
  legacyVersion : Nat
  fragment      : List UInt8
  deriving DecidableEq, Repr

/-- Explicit fail-closed error codes for TLS 1.3 record parsing. -/
inductive Tls13RecordError where
  | truncatedHeader
  | recordOverflow
  | truncatedFragment
  deriving DecidableEq, Repr

/-- Encode a TLS 1.3 `TLSPlaintext` record (5-byte header + fragment). -/
def tls13EncodePlaintextRecord (r : Tls13PlaintextRecord) : List UInt8 :=
  let len := r.fragment.length
  [
    r.contentType,
    UInt8.ofNat (r.legacyVersion / 256),
    UInt8.ofNat (r.legacyVersion % 256),
    UInt8.ofNat (len / 256),
    UInt8.ofNat (len % 256)
  ] ++ r.fragment

/-- Parse a TLS 1.3 `TLSPlaintext` record from `buf`, enforcing the RFC 8446 §5.1
    cap `length ≤ 16384` (returning `.error .recordOverflow` on any violation). -/
def tls13ParsePlaintextRecord (buf : List UInt8) :
    Except Tls13RecordError (Tls13PlaintextRecord × List UInt8) :=
  match buf with
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let ver := b1.toNat * 256 + b2.toNat
    let len := b3.toNat * 256 + b4.toNat
    if len > TLS13_MAX_PLAINTEXT_LEN then
      .error .recordOverflow
    else if rest.length < len then
      .error .truncatedFragment
    else
      .ok ({ contentType := b0, legacyVersion := ver, fragment := rest.take len },
           rest.drop len)
  | _ => .error .truncatedHeader

/-- Fragment an arbitrary plaintext payload into TLS 1.3 `TLSPlaintext` records,
    each capped at `≤ 16384` bytes (`legacyVersion = 0x0303`). -/
def tls13FragmentPlaintext (ctype : UInt8) (payload : List UInt8) :
    List Tls13PlaintextRecord :=
  match payload with
  | [] => []
  | b :: bs =>
    let chunk := (b :: bs).take TLS13_MAX_PLAINTEXT_LEN
    let rem   := (b :: bs).drop TLS13_MAX_PLAINTEXT_LEN
    { contentType := ctype, legacyVersion := 0x0303, fragment := chunk } ::
      tls13FragmentPlaintext ctype rem
termination_by payload.length
decreasing_by
  simp only [List.length_drop, List.length_cons, TLS13_MAX_PLAINTEXT_LEN]
  omega

/-- Theorem 4.1: Every TLS 1.3 record accepted by `tls13ParsePlaintextRecord`
    satisfies `fragment.length ≤ 16384`. -/
theorem tls13_parse_enforces_plaintext_cap (buf : List UInt8)
    (r : Tls13PlaintextRecord) (rest : List UInt8)
    (h : tls13ParsePlaintextRecord buf = .ok (r, rest)) :
    r.fragment.length ≤ TLS13_MAX_PLAINTEXT_LEN := by
  match buf with
  | b0 :: b1 :: b2 :: b3 :: b4 :: tail =>
    unfold tls13ParsePlaintextRecord at h
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases h
        simp only [List.length_take]
        omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
    simp [tls13ParsePlaintextRecord] at h

/-- Theorem 4.2: Any TLS 1.3 record header declaring `length > 16384` is
    unconditionally rejected with `.error .recordOverflow`. -/
theorem tls13_parse_rejects_overflow (b0 b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (hovf : b3.toNat * 256 + b4.toNat > TLS13_MAX_PLAINTEXT_LEN) :
    tls13ParsePlaintextRecord (b0 :: b1 :: b2 :: b3 :: b4 :: rest) =
      .error .recordOverflow := by
  simp [tls13ParsePlaintextRecord, hovf]

/-- Theorem 4.3: Exact TLS 1.3 record encode/decode round-trip for all records
    within the 16384-byte plaintext cap and 16-bit legacy version bound. -/
theorem tls13_encode_decode_roundtrip (r : Tls13PlaintextRecord)
    (hver : r.legacyVersion < 65536)
    (hcap : r.fragment.length ≤ TLS13_MAX_PLAINTEXT_LEN)
    (tail : List UInt8) :
    tls13ParsePlaintextRecord (tls13EncodePlaintextRecord r ++ tail) = .ok (r, tail) := by
  cases r with
  | mk ctype ver frag =>
    dsimp only at hver hcap
    unfold TLS13_MAX_PLAINTEXT_LEN at hcap
    simp only [tls13EncodePlaintextRecord, List.cons_append, List.nil_append,
               tls13ParsePlaintextRecord, TLS13_MAX_PLAINTEXT_LEN]
    have hv1 : (UInt8.ofNat (ver / 256)).toNat = ver / 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hv2 : (UInt8.ofNat (ver % 256)).toNat = ver % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hl1 : (UInt8.ofNat (frag.length / 256)).toNat = frag.length / 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    have hl2 : (UInt8.ofNat (frag.length % 256)).toNat = frag.length % 256 :=
      uint8_toNat_ofNat_lt _ (by omega)
    rw [hv1, hv2, hl1, hl2]
    rw [nat_recomb_16 ver, nat_recomb_16 frag.length]
    have hnotgt : ¬ (frag.length > 16384) := by omega
    have hnotlt : ¬ ((frag ++ tail).length < frag.length) := by
      simp only [List.length_append]; omega
    simp only [hnotgt, hnotlt, ↓reduceIte]
    have htake : (frag ++ tail).take frag.length = frag := by
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hdrop : (frag ++ tail).drop frag.length = tail := by
      rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    rw [htake, hdrop]

/-- Theorem 4.4: Every record produced by `tls13FragmentPlaintext` respects the
    RFC 8446 §5.1 plaintext fragment cap `≤ 16384`. -/
theorem tls13_fragment_all_capped (ctype : UInt8) (payload : List UInt8) :
    ∀ r ∈ tls13FragmentPlaintext ctype payload,
      r.fragment.length ≤ TLS13_MAX_PLAINTEXT_LEN := by
  cases payload with
  | nil =>
    intro r hr
    simp [tls13FragmentPlaintext] at hr
  | cons b bs =>
    intro r hr
    unfold tls13FragmentPlaintext at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · simp only [List.length_take]
      exact Nat.min_le_left _ _
    · exact tls13_fragment_all_capped ctype ((b :: bs).drop TLS13_MAX_PLAINTEXT_LEN) r hmem
termination_by payload.length
decreasing_by
  simp only [List.length_drop, List.length_cons, TLS13_MAX_PLAINTEXT_LEN]
  omega

/-- Theorem 4.5: Reassembling all fragments produced by `tls13FragmentPlaintext`
    recovers the exact original plaintext payload. -/
theorem tls13_fragment_reassemble_exact (ctype : UInt8) (payload : List UInt8) :
    (tls13FragmentPlaintext ctype payload).flatMap (fun r => r.fragment) = payload := by
  cases payload with
  | nil => simp [tls13FragmentPlaintext]
  | cons b bs =>
    unfold tls13FragmentPlaintext
    simp only [List.flatMap_cons]
    rw [tls13_fragment_reassemble_exact ctype ((b :: bs).drop TLS13_MAX_PLAINTEXT_LEN)]
    exact List.take_append_drop TLS13_MAX_PLAINTEXT_LEN (b :: bs)
termination_by payload.length
decreasing_by
  simp only [List.length_drop, List.length_cons, TLS13_MAX_PLAINTEXT_LEN]
  omega

/-! ============================================================================
    Part 5: Negative Controls (Fail-Closed & Corruption Counterexamples)
    ============================================================================ -/

/-- Negative Control 1 (Truncated QUIC varint buffer):
    For EVERY valid `n < 2^62` and EVERY strict prefix `k < bytes.length` of its
    QUIC varint encoding, `quicVarintDecode (bytes.take k)` MUST fail closed
    (`none`) rather than silently returning a corrupted value. -/
theorem neg_quic_varint_truncated_prefix_fails (n k : Nat)
    (bytes : List UInt8)
    (he : quicVarintEncode n = some bytes)
    (hk : k < bytes.length) :
    quicVarintDecode (bytes.take k) = none := by
  unfold quicVarintEncode QUIC_VARINT_MAX at he
  split at he
  · cases he
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    rfl
  · split at he
    · cases he
      have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk_cases with rfl | rfl
      · rfl
      · simp only [List.take, quicVarintDecode]
        rw [uint8_toNat_ofNat_lt _ (by omega)]
        have htag : (64 + n / 256) / 64 = 1 := by omega
        simp [htag]
    · split at he
      · cases he
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        · rfl
        · simp only [List.take, quicVarintDecode]
          rw [uint8_toNat_ofNat_lt _ (by omega)]
          have htag : (128 + n / 16777216) / 64 = 2 := by omega
          simp [htag]
        · simp only [List.take, quicVarintDecode]
          rw [uint8_toNat_ofNat_lt _ (by omega)]
          have htag : (128 + n / 16777216) / 64 = 2 := by omega
          simp [htag]
        · simp only [List.take, quicVarintDecode]
          rw [uint8_toNat_ofNat_lt _ (by omega)]
          have htag : (128 + n / 16777216) / 64 = 2 := by omega
          simp [htag]
      · split at he
        · cases he
          have hk_cases :
              k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
            simp at hk; omega
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
          · simp only [List.take, quicVarintDecode]
            rw [uint8_toNat_ofNat_lt _ (by omega)]
            have htag : (192 + n / 72057594037927936) / 64 = 3 := by omega
            simp [htag]
        · contradiction

/-- Buggy HTTP/2 frame header decoder that omits masking the reserved R-bit
    on byte 5 (reading all 32 bits as `streamId`). -/
def h2HeaderDecodeUnmasked (buf : List UInt8) : Option (H2FrameHeader × List UInt8) :=
  match buf with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest =>
    let len := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
    let sid := b5.toNat * 16777216 + b6.toNat * 65536 + b7.toNat * 256 + b8.toNat
    some ({ length := len, ftype := b3, flags := b4, streamId := sid }, rest)
  | _ => none

/-- Negative Control 2 (Unmasked HTTP/2 R-bit stream-ID corruption):
    When the reserved R-bit is set (`rBit = true`), omitting the 31-bit mask
    corrupts `streamId` to `h.streamId + 2^31`, strictly breaking both round-trip
    equality (`h'.streamId ≠ h.streamId`) and the 31-bit bound (`¬ h'.WellFormed`),
    whereas the masked decoder `h2HeaderDecode` recovers `h` exactly. -/
theorem neg_h2_unmasked_rbit_corrupts_stream_id (h : H2FrameHeader)
    (hwf : h.WellFormed) (tail : List UInt8) :
    ∃ h',
      h2HeaderDecodeUnmasked (h2HeaderEncodeWithR h true ++ tail) = some (h', tail) ∧
      h'.streamId = h.streamId + 2147483648 ∧
      h'.streamId ≠ h.streamId ∧
      ¬ h'.WellFormed ∧
      h2HeaderDecode (h2HeaderEncodeWithR h true ++ tail) = some (h, tail) := by
  have hgood := h2_header_decode_ignores_rbit h hwf true tail
  rcases hwf with ⟨hlen, hsid⟩
  cases h with
  | mk len ftype flags sid =>
    dsimp only at hlen hsid
    refine ⟨{ length := len, ftype := ftype, flags := flags, streamId := sid + 2147483648 },
            ?_, rfl, ?_, ?_, hgood⟩
    · simp only [h2HeaderEncodeWithR, ↓reduceIte, List.cons_append, List.nil_append,
                 h2HeaderDecodeUnmasked]
      have hb0 : (UInt8.ofNat (len / 65536)).toNat = len / 65536 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have hb1 : (UInt8.ofNat ((len / 256) % 256)).toNat = (len / 256) % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have hb2 : (UInt8.ofNat (len % 256)).toNat = len % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have hb5 : (UInt8.ofNat (128 + sid / 16777216)).toNat = 128 + sid / 16777216 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have hb6 : (UInt8.ofNat ((sid / 65536) % 256)).toNat = (sid / 65536) % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have hb7 : (UInt8.ofNat ((sid / 256) % 256)).toNat = (sid / 256) % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      have hb8 : (UInt8.ofNat (sid % 256)).toNat = sid % 256 :=
        uint8_toNat_ofNat_lt _ (by omega)
      rw [hb0, hb1, hb2, hb5, hb6, hb7, hb8]
      rw [nat_recomb_24 len hlen, nat_recomb_31_unmasked sid hsid]
    · dsimp only; omega
    · unfold H2FrameHeader.WellFormed; dsimp only; omega

/-! ============================================================================
    Zero-Trust Axiom Verification Gates (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.NetWireCodecSound.quic_varint_encode_decode_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.quic_varint_encode_decode_roundtrip

/--
info: 'ZedVerify.NetWireCodecSound.quic_varint_encode_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.quic_varint_encode_canonical

/--
info: 'ZedVerify.NetWireCodecSound.quic_varint_decode_encode_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.quic_varint_decode_encode_canonical

/--
info: 'ZedVerify.NetWireCodecSound.quic_varint_encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.quic_varint_encode_injective

/--
info: 'ZedVerify.NetWireCodecSound.quic_varint_decode_lt_pow62' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.quic_varint_decode_lt_pow62

/--
info: 'ZedVerify.NetWireCodecSound.h2_header_encode_length' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.h2_header_encode_length

/--
info: 'ZedVerify.NetWireCodecSound.h2_header_decode_ignores_rbit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.h2_header_decode_ignores_rbit

/--
info: 'ZedVerify.NetWireCodecSound.h2_header_encode_decode_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.h2_header_encode_decode_roundtrip

/--
info: 'ZedVerify.NetWireCodecSound.h2_header_decode_well_formed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.h2_header_decode_well_formed

/--
info: 'ZedVerify.NetWireCodecSound.h2_header_decode_encode_canonical' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.h2_header_decode_encode_canonical

/--
info: 'ZedVerify.NetWireCodecSound.hpack_int_encode_decode_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.hpack_int_encode_decode_roundtrip

/--
info: 'ZedVerify.NetWireCodecSound.hpack_int_encode_canonical' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.hpack_int_encode_canonical

/--
info: 'ZedVerify.NetWireCodecSound.hpack_int_decode_encode_canonical' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.hpack_int_decode_encode_canonical

/--
info: 'ZedVerify.NetWireCodecSound.hpack_int_encode_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.hpack_int_encode_injective

/--
info: 'ZedVerify.NetWireCodecSound.tls13_parse_enforces_plaintext_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.tls13_parse_enforces_plaintext_cap

/--
info: 'ZedVerify.NetWireCodecSound.tls13_parse_rejects_overflow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.tls13_parse_rejects_overflow

/--
info: 'ZedVerify.NetWireCodecSound.tls13_encode_decode_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.tls13_encode_decode_roundtrip

/--
info: 'ZedVerify.NetWireCodecSound.tls13_fragment_all_capped' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.tls13_fragment_all_capped

/--
info: 'ZedVerify.NetWireCodecSound.tls13_fragment_reassemble_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.tls13_fragment_reassemble_exact

/--
info: 'ZedVerify.NetWireCodecSound.neg_quic_varint_truncated_prefix_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.neg_quic_varint_truncated_prefix_fails

/--
info: 'ZedVerify.NetWireCodecSound.neg_h2_unmasked_rbit_corrupts_stream_id' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NetWireCodecSound.neg_h2_unmasked_rbit_corrupts_stream_id

end ZedVerify.NetWireCodecSound
