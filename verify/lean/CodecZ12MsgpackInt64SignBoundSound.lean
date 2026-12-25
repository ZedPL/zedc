/-
  Wave 40 — Codec Z12 MessagePack 64-Bit Signed Integer (`0xD3`) Sign-Bound
  Encoding/Decoding Soundness Proofs (`w40_lean_codecz12msgpackint64signboundsou`).

  Models:
  1. `zed/lib/codec/msgpack.zed` (`pow2`, `be_bytes`, `read_be_u`, `enc_int`, `dec_num`, `dec_val`)
     and `zed/lib/codec/cbor_msgpack.zed` (`pow2`, `be_bytes`, `read_be_u`, `mp_enc_int`,
     `mp_dec_num`, `mp_dec_val`) — Audit Z12:
     - Previously, `pow2(n)` restricted its shift domain to `int[0..=62]`, returning fallback `1`
       for `n = 63`. When decoding MessagePack `int64` (`0xD3`, width `w = 8`), `dec_num` computes
       `half = pow2(w * 8 - 1) = pow2(63)` and `if u >= half { u - shl(half, 1) } else { u }`.
       With `pow2(63) = 1`, `half = 1` and `shl(half, 1) = 2`, corrupting EVERY non-zero `0xD3`
       value (all `2^64 - 1` non-zero signed 64-bit integers) by subtracting `2` instead of `2^64`!
     - Extending `pow2` to domain `int[0..=63]` yields exact `pow2(63) = shl(1, 63) = 2^63` and
       `shl(half, 1) = 2^64`, restoring exact two's-complement decoding across the entire signed
       64-bit domain `[-2^63, 2^63 - 1]`.
  2. Big-Endian Byte Serialization & Arbitrary-Precision Two's-Complement Modular Arithmetic:
     - Proves `beBytes` produces `w` valid bytes (`< 256`) and `readBeU` recovers the exact
       unsigned residue `v mod 2^(8*w)` for every `v : Int` and every width `w : Nat`,
       including when embedded at any offset `pre.length` inside `pre ++ beBytes v w ++ suf`.
     - Proves byte-level injectivity (`beBytes (readBeU bs 0 w) w = bs`) for all valid `w`-byte
       payloads.
  3. Universal Two's-Complement Bijection & MessagePack Codec Soundness:
     - Proves `decodeInt64D3 (encodeInt64D3 x) = x` universally for all `x ∈ [-2^63, 2^63 - 1]`.
     - Proves exact byte-level bijection on all 9-byte `0xD3` wire frames and sign-bit
       classification (`MSB < 0x80 ↔ x ≥ 0`, `MSB ≥ 0x80 ↔ x < 0`).
     - Proves full canonical MessagePack integer encoding/decoding (`fixint`, `uint8..64`,
       `int8..64`) satisfies `mpDecodeIntExact (mpEncodeInt x) = .ok x` across the entire
       signed 64-bit domain `[-2^63, 2^63 - 1]` and full MessagePack integer domain
       `[-2^63, 2^64 - 1]`, with fail-closed rejection of out-of-range values, truncation,
       `0xC1`, and trailing bytes.
     - Proves multi-value stream framing round-trip over arbitrary lists of signed 64-bit ints.
  4. Concrete Positive Vectors & Adversarial Negative-Control Counterexamples:
     - Verifies exact wire vectors (`INT64_MIN`, `INT64_MAX`, `INT32_MIN - 1`, `-5`, `-1`, `0`, `1`).
     - Constructively proves that the pre-Z12 `int[0..=62]` domain cap corrupts `INT64_MIN`,
       `INT32_MIN - 1`, `-5`, `+1`, `INT64_MAX`, and universally corrupts EVERY `x ≠ 0` in
       `[-2^63, 2^63 - 1]`, while violating the signed 64-bit output bound on negative values.

  Standalone zero-trust Lean 4.36 proof (zero external imports, standard core foundations only).
-/

namespace ZedVerify.CodecZ12MsgpackInt64SignBoundSound

/-! ============================================================================
    PART 1: EXACT POWER-OF-TWO SHIFT DOMAIN (`int[0..=63]`) & WIDTH CONSTANTS
    ============================================================================ -/

/-- Exact power of two as `Nat`: `2^n`. -/
def pow2Nat (n : Nat) : Nat := 2 ^ n

/-- Exact power of two as `Int`: `(2^n : Int)`. -/
def pow2Int (n : Nat) : Int := ((2 ^ n : Nat) : Int)

/-- Models Zed `shl(1, n)` on arbitrary-precision signed `int` for non-negative `n`. -/
def shlOne (n : Nat) : Int := ((2 ^ n : Nat) : Int)

/-- Models Zed `shl(x, 1)` on arbitrary-precision signed `int`. -/
def shlByOne (x : Int) : Int := 2 * x

/-- Z12 FIXED `pow2(n)` with domain `int[0..=63]` (`if n >= 0 && n <= 63 { shl(1, n) } else { 1 }`). -/
def pow2Z12 (n : Int) : Int :=
  if 0 ≤ n ∧ n ≤ 63 then shlOne n.toNat else 1

/-- Pre-Z12 BUGGY `pow2(n)` capped at `int[0..=62]` (`if n >= 0 && n <= 62 { shl(1, n) } else { 1 }`). -/
def pow2Buggy62 (n : Int) : Int :=
  if 0 ≤ n ∧ n ≤ 62 then shlOne n.toNat else 1

/-- Exact power-of-two width constants for 8/16/32/64-bit MessagePack integers. -/
def TWO_7  : Nat := 128
def TWO_8  : Nat := 256
def TWO_15 : Nat := 32768
def TWO_16 : Nat := 65536
def TWO_31 : Nat := 2147483648
def TWO_32 : Nat := 4294967296
def TWO_63 : Nat := 2 ^ 63
def TWO_64 : Nat := 2 ^ 64

/-- Exact signed/unsigned 64-bit range endpoints (`[-2^63, 2^63 - 1]` and `[0, 2^64 - 1]`). -/
def I64_MIN : Int := - (TWO_63 : Int)
def I64_MAX : Int := (TWO_63 : Int) - 1
def U64_MAX : Int := (TWO_64 : Int) - 1

/-- MessagePack integer range thresholds matching `LIM` in `msgpack.zed` and `cbor_msgpack.zed`. -/
def POS_FIX_MAX : Int := 127
def NEG_FIX_MIN : Int := -32
def U8_MAX      : Int := 255
def U16_MAX     : Int := 65535
def U32_MAX     : Int := 4294967295
def I8_MIN      : Int := -128
def I16_MIN     : Int := -32768
def I32_MIN     : Int := -2147483648

/-- MessagePack format tags for integers and reserved `0xC1`. -/
def TAG_NEVER_USED : Nat := 0xC1
def TAG_UINT8      : Nat := 0xCC
def TAG_UINT16     : Nat := 0xCD
def TAG_UINT32     : Nat := 0xCE
def TAG_UINT64     : Nat := 0xCF
def TAG_INT8       : Nat := 0xD0
def TAG_INT16      : Nat := 0xD1
def TAG_INT32      : Nat := 0xD2
def TAG_INT64      : Nat := 0xD3

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_int_pos (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have h := pow2_pos n
  omega

theorem two63_val : TWO_63 = 9223372036854775808 := by decide

theorem two64_val : TWO_64 = 18446744073709551616 := by decide

theorem two64_eq_two_mul_two63 : TWO_64 = 2 * TWO_63 := by decide

theorem i64_min_val : I64_MIN = -9223372036854775808 := by decide

theorem i64_max_val : I64_MAX = 9223372036854775807 := by decide

theorem u64_max_val : U64_MAX = 18446744073709551615 := by decide

theorem pow2Z12_eq_exact (n : Nat) (hn : n ≤ 63) :
    pow2Z12 (n : Int) = ((2 ^ n : Nat) : Int) := by
  unfold pow2Z12 shlOne
  have hcond : (0 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 63 := by omega
  simp only [hcond, and_self, ↓reduceIte]
  simp

theorem pow2Z12_63_exact : pow2Z12 63 = (TWO_63 : Int) := by
  have h := pow2Z12_eq_exact 63 (by decide)
  simpa [TWO_63] using h

theorem shlByOne_pow2Z12_63_exact : shlByOne (pow2Z12 63) = (TWO_64 : Int) := by
  rw [pow2Z12_63_exact]
  unfold shlByOne
  have h := two64_eq_two_mul_two63
  omega

theorem pow2Buggy62_63_collapses_to_one : pow2Buggy62 63 = 1 := by
  decide

theorem shlByOne_pow2Buggy62_63_collapses_to_two : shlByOne (pow2Buggy62 63) = 2 := by
  decide

theorem pow2Z12_matches_buggy62_up_to_62 (n : Nat) (hn : n ≤ 62) :
    pow2Z12 (n : Int) = pow2Buggy62 (n : Int) := by
  unfold pow2Z12 pow2Buggy62
  have h1 : (0 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 63 := by omega
  have h2 : (0 : Int) ≤ (n : Int) ∧ (n : Int) ≤ 62 := by omega
  simp only [h1, h2, and_self, ↓reduceIte]

theorem pow2Z12_signed_width_halves :
    pow2Z12 (1 * 8 - 1) = (TWO_7 : Int) ∧
    pow2Z12 (2 * 8 - 1) = (TWO_15 : Int) ∧
    pow2Z12 (4 * 8 - 1) = (TWO_31 : Int) ∧
    pow2Z12 (8 * 8 - 1) = (TWO_63 : Int) := by
  decide

theorem pow2Z12_width_dispatch :
    pow2Z12 ((TAG_INT8  - 0xD0 : Nat) : Int) = 1 ∧
    pow2Z12 ((TAG_INT16 - 0xD0 : Nat) : Int) = 2 ∧
    pow2Z12 ((TAG_INT32 - 0xD0 : Nat) : Int) = 4 ∧
    pow2Z12 ((TAG_INT64 - 0xD0 : Nat) : Int) = 8 := by
  decide

/-! ============================================================================
    PART 2: BIG-ENDIAN BYTE SERIALIZATION (`be_bytes` & `read_be_u`)
    ============================================================================ -/

/-- A byte value is valid iff it lies in `[0, 255]`. -/
def ValidByte (b : Nat) : Prop := b < 256

/-- Every element in a byte buffer lies in `[0, 255]`. -/
def ValidBytes (bs : List Nat) : Prop := ∀ b ∈ bs, b < 256

theorem validBytes_nil : ValidBytes [] := by
  intro b hb
  cases hb

theorem validBytes_cons {b : Nat} {bs : List Nat} (hb : b < 256) (hbs : ValidBytes bs) :
    ValidBytes (b :: bs) := by
  intro x hx
  cases hx with
  | head => exact hb
  | tail _ hmem => exact hbs x hmem

theorem validBytes_append {xs ys : List Nat} (hx : ValidBytes xs) (hy : ValidBytes ys) :
    ValidBytes (xs ++ ys) := by
  intro b hb
  rw [List.mem_append] at hb
  cases hb with
  | inl h => exact hx b h
  | inr h => exact hy b h

/-- Helper: nested Euclidean division by positive integers `a`, `b` equals division by `a * b`. -/
theorem int_ediv_ediv_pos (v : Int) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (v / (a : Int)) / (b : Int) = v / ((a * b : Nat) : Int) := by
  let q1 : Int := v / (a : Int)
  let r1 : Int := v % (a : Int)
  let q2 : Int := q1 / (b : Int)
  let r2 : Int := q1 % (b : Int)
  have hdiv1 : (a : Int) * q1 + r1 = v := Int.mul_ediv_add_emod v (a : Int)
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg v (by omega)
  have hr1_lt : r1 < (a : Int) := Int.emod_lt_of_pos v (by omega)
  have hdiv2 : (b : Int) * q2 + r2 = q1 := Int.mul_ediv_add_emod q1 (b : Int)
  have hr2_nn : 0 ≤ r2 := Int.emod_nonneg q1 (by omega)
  have hr2_lt : r2 < (b : Int) := Int.emod_lt_of_pos q1 (by omega)
  have hab_pos : (0 : Int) < ((a * b : Nat) : Int) := by
    have : 0 < a * b := Nat.mul_pos ha hb
    omega
  have hrem_nn : 0 ≤ (a : Int) * r2 + r1 := by
    have h1 : 0 ≤ (a : Int) * r2 := Int.mul_nonneg (by omega) hr2_nn
    omega
  have hrem_lt : (a : Int) * r2 + r1 < ((a * b : Nat) : Int) := by
    have hcast : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by simp
    rw [hcast]
    have h1 : (a : Int) * (r2 + 1) ≤ (a : Int) * (b : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : (a : Int) * (r2 + 1) = (a : Int) * r2 + (a : Int) := by
      rw [Int.mul_add, Int.mul_one]
    omega
  have hv_eq : v = ((a * b : Nat) : Int) * q2 + ((a : Int) * r2 + r1) := by
    have hcast : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by simp
    rw [hcast, ← hdiv1, ← hdiv2, Int.mul_add, Int.mul_assoc]
    omega
  have hdiv_eq : v / ((a * b : Nat) : Int) = q2 := by
    calc v / ((a * b : Nat) : Int)
        = (((a * b : Nat) : Int) * q2 + ((a : Int) * r2 + r1)) / ((a * b : Nat) : Int) := by rw [← hv_eq]
      _ = (((a : Int) * r2 + r1) + ((a * b : Nat) : Int) * q2) / ((a * b : Nat) : Int) := by rw [Int.add_comm]
      _ = ((a : Int) * r2 + r1) / ((a * b : Nat) : Int) + q2 := Int.add_mul_ediv_left _ _ (by omega)
      _ = 0 + q2 := by rw [Int.ediv_eq_zero_of_lt hrem_nn hrem_lt]
      _ = q2 := by omega
  exact hdiv_eq.symm

/-- Models Zed `to_u8(bitAnd(shr(v, sh), 255))` on arbitrary-precision signed `int`:
    arithmetic right shift `shr(v, sh)` is Euclidean floor division by `2^sh`,
    and `bitAnd(_, 255)` is the Euclidean remainder modulo `256`. -/
def extractByte (v : Int) (sh : Nat) : Nat :=
  ((v / ((2 ^ sh : Nat) : Int)) % 256).toNat

theorem extractByte_lt_256 (v : Int) (sh : Nat) : extractByte v sh < 256 := by
  unfold extractByte
  have hmod_nonneg : 0 ≤ (v / ((2 ^ sh : Nat) : Int)) % 256 :=
    Int.emod_nonneg _ (by decide)
  have hmod_lt : (v / ((2 ^ sh : Nat) : Int)) % 256 < 256 :=
    Int.emod_lt_of_pos _ (by decide)
  omega

/-- Big-endian byte serializer matching `be_bytes(v, w)` in `msgpack.zed:54-59`:
    emits `w` bytes from MSB (`sh = (w - 1) * 8`) down to LSB (`sh = 0`). -/
def beBytes (v : Int) : Nat → List Nat
  | 0     => []
  | w + 1 => beBytes (v / 256) w ++ [extractByte v 0]

/-- Direct indexed form of `be_bytes(v, w)` matching the loop `i = 0 .. w - 1`
    with `sh = (w - 1 - i) * 8`. -/
def beBytesLoop (v : Int) (w : Nat) : List Nat :=
  (List.range w).map (fun i => extractByte v ((w - 1 - i) * 8))

theorem extractByte_ediv_256 (v : Int) (sh : Nat) :
    extractByte (v / 256) sh = extractByte v (sh + 8) := by
  unfold extractByte
  have h256 : (256 : Int) = ((2 ^ 8 : Nat) : Int) := rfl
  rw [h256]
  rw [int_ediv_ediv_pos v (2 ^ 8) (2 ^ sh) (pow2_pos 8) (pow2_pos sh)]
  rw [← Nat.pow_add]
  have hcomm : 8 + sh = sh + 8 := Nat.add_comm 8 sh
  rw [hcomm]

/-- Proves our structural recursion `beBytes` is bit-for-bit identical to the
    exact indexed loop `beBytesLoop` from `msgpack.zed:54-59`! -/
theorem beBytes_eq_beBytesLoop (v : Int) (w : Nat) : beBytes v w = beBytesLoop v w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    unfold beBytes beBytesLoop
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hlast : (w + 1 - 1 - w) * 8 = 0 := by omega
    rw [hlast]
    congr 1
    rw [ih (v / 256)]
    unfold beBytesLoop
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [extractByte_ediv_256]
    have hsh : (w - 1 - i) * 8 + 8 = (w + 1 - 1 - i) * 8 := by omega
    rw [hsh]

theorem beBytes_length (v : Int) (w : Nat) : (beBytes v w).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    simp [beBytes, ih]

theorem beBytes_valid (v : Int) (w : Nat) : ValidBytes (beBytes v w) := by
  induction w generalizing v with
  | zero => exact validBytes_nil
  | succ w ih =>
    unfold beBytes
    apply validBytes_append (ih (v / 256))
    exact validBytes_cons (extractByte_lt_256 v 0) validBytes_nil

/-- Byte lookup matching `b_at(bs, i)` in `msgpack.zed:52` (sentinel `0` out of bounds). -/
def bAt (bs : List Nat) (i : Nat) : Nat :=
  bs.getD i 0

/-- Big-endian unsigned integer reader matching `read_be_u(buf, pos, w)` in `msgpack.zed:61-65`. -/
def readBeUAcc (buf : List Nat) (pos : Nat) : Nat → Nat → Nat
  | 0,     acc => acc
  | w + 1, acc => readBeUAcc buf (pos + 1) w (acc * 256 + bAt buf pos)

/-- Top-level `read_be_u(buf, pos, w)` starting with `acc = 0`. -/
def readBeU (buf : List Nat) (pos : Nat) (w : Nat) : Nat :=
  readBeUAcc buf pos w 0

theorem readBeUAcc_shift (buf : List Nat) (pos w acc : Nat) :
    readBeUAcc buf pos w acc = acc * 2 ^ (8 * w) + readBeUAcc buf pos w 0 := by
  induction w generalizing pos acc with
  | zero =>
    simp [readBeUAcc]
  | succ w ih =>
    simp only [readBeUAcc]
    rw [ih (pos + 1) (acc * 256 + bAt buf pos)]
    rw [ih (pos + 1) (0 * 256 + bAt buf pos)]
    have hpow : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      have hexp : 8 * (w + 1) = 8 + 8 * w := by omega
      rw [hexp, Nat.pow_add]
    rw [hpow]
    have h1 : (acc * 256 + bAt buf pos) * 2 ^ (8 * w) =
              acc * (256 * 2 ^ (8 * w)) + bAt buf pos * 2 ^ (8 * w) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    simp only [Nat.zero_mul, Nat.zero_add]
    omega

theorem readBeU_succ_left (buf : List Nat) (pos w : Nat) :
    readBeU buf pos (w + 1) = bAt buf pos * 2 ^ (8 * w) + readBeU buf (pos + 1) w := by
  unfold readBeU
  simp only [readBeUAcc, Nat.zero_mul, Nat.zero_add]
  exact readBeUAcc_shift buf (pos + 1) w (bAt buf pos)

theorem readBeU_succ_right (buf : List Nat) (pos w : Nat) :
    readBeU buf pos (w + 1) = readBeU buf pos w * 256 + bAt buf (pos + w) := by
  induction w generalizing pos with
  | zero =>
    simp [readBeU, readBeUAcc]
  | succ w ih =>
    rw [readBeU_succ_left buf pos (w + 1)]
    rw [ih (pos + 1)]
    rw [readBeU_succ_left buf pos w]
    have hpow : 2 ^ (8 * (w + 1)) = 2 ^ (8 * w) * 256 := by
      have hexp : 8 * (w + 1) = 8 * w + 8 := by omega
      rw [hexp, Nat.pow_add]
    rw [hpow]
    have hpos : pos + 1 + w = pos + (w + 1) := by omega
    rw [hpos]
    have hmul : (bAt buf pos * 2 ^ (8 * w) + readBeU buf (pos + 1) w) * 256 =
                bAt buf pos * (2 ^ (8 * w) * 256) + readBeU buf (pos + 1) w * 256 := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

theorem bAt_append_middle (pre mid suf : List Nat) (i : Nat) (hi : i < mid.length) :
    bAt (pre ++ mid ++ suf) (pre.length + i) = bAt mid i := by
  unfold bAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  have hsub : pre.length + i - pre.length = i := by omega
  rw [hsub]
  rw [List.getElem?_append_left hi]

theorem readBeU_congr (buf1 buf2 : List Nat) (pos1 pos2 w : Nat)
    (h : ∀ i, i < w → bAt buf1 (pos1 + i) = bAt buf2 (pos2 + i)) :
    readBeU buf1 pos1 w = readBeU buf2 pos2 w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [readBeU_succ_right, readBeU_succ_right]
    rw [ih (fun i hi => h i (by omega))]
    rw [h w (by omega)]

theorem readBeU_append_middle (pre mid suf : List Nat) :
    readBeU (pre ++ mid ++ suf) pre.length mid.length = readBeU mid 0 mid.length := by
  apply readBeU_congr
  intro i hi
  simp only [Nat.zero_add]
  exact bAt_append_middle pre mid suf i hi

theorem bAt_lt_256_of_valid {bs : List Nat} (h : ValidBytes bs) (i : Nat) :
    bAt bs i < 256 := by
  unfold bAt
  simp only [List.getD_eq_getElem?_getD]
  cases hget : bs[i]? with
  | none => decide
  | some b =>
    have hmem : b ∈ bs := List.mem_of_getElem? hget
    exact h b hmem

theorem readBeU_lt_pow2 (buf : List Nat) (pos w : Nat) (h : ValidBytes buf) :
    readBeU buf pos w < 2 ^ (8 * w) := by
  induction w with
  | zero =>
    simp [readBeU, readBeUAcc]
  | succ w ih =>
    rw [readBeU_succ_right]
    have hb : bAt buf (pos + w) < 256 := bAt_lt_256_of_valid h (pos + w)
    have hpow : 2 ^ (8 * (w + 1)) = 2 ^ (8 * w) * 256 := by
      have hexp : 8 * (w + 1) = 8 * w + 8 := by omega
      rw [hexp, Nat.pow_add]
    rw [hpow]
    omega

/-- Fundamental Euclidean residue lemma linking `v mod 2^(8*(w+1))` to
    `((v / 256) mod 2^(8*w)) * 256 + (v mod 256)`. -/
theorem int_emod_pow2_succ_byte (v : Int) (w : Nat) :
    (v % ((2 ^ (8 * (w + 1)) : Nat) : Int)).toNat =
    ((v / 256) % ((2 ^ (8 * w) : Nat) : Int)).toNat * 256 +
    (v % 256).toNat := by
  have hpow_nat : 2 ^ (8 * (w + 1)) = 2 ^ (8 * w) * 256 := by
    have hexp : 8 * (w + 1) = 8 * w + 8 := by omega
    rw [hexp, Nat.pow_add]
  let M : Nat := 2 ^ (8 * w)
  have hM_pos : 0 < M := pow2_pos (8 * w)
  have h256_pos : (0 : Int) < 256 := by decide
  have hM_int_pos : (0 : Int) < (M : Int) := by omega
  let q1 : Int := v / 256
  let r1 : Int := v % 256
  let q2 : Int := q1 / (M : Int)
  let r2 : Int := q1 % (M : Int)
  have hdiv1 : 256 * q1 + r1 = v := Int.mul_ediv_add_emod v 256
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg v (by decide)
  have hr1_lt : r1 < 256 := Int.emod_lt_of_pos v h256_pos
  have hdiv2 : (M : Int) * q2 + r2 = q1 := Int.mul_ediv_add_emod q1 (M : Int)
  have hr2_nn : 0 ≤ r2 := Int.emod_nonneg q1 (by omega)
  have hr2_lt : r2 < (M : Int) := Int.emod_lt_of_pos q1 hM_int_pos
  have hcast : ((M * 256 : Nat) : Int) = (M : Int) * 256 := by simp
  have hv_eq : v = ((M * 256 : Nat) : Int) * q2 + (r2 * 256 + r1) := by
    rw [hcast]
    have hsub : 256 * ((M : Int) * q2 + r2) + r1 = v := by
      rw [hdiv2]; exact hdiv1
    have hring : (M : Int) * 256 * q2 + (r2 * 256 + r1) =
                 256 * ((M : Int) * q2 + r2) + r1 := by
      have ha : (M : Int) * 256 * q2 = 256 * ((M : Int) * q2) := by
        rw [Int.mul_assoc, Int.mul_comm 256 q2, ← Int.mul_assoc, Int.mul_comm ((M : Int) * q2) 256]
      have hb : r2 * 256 = 256 * r2 := Int.mul_comm r2 256
      rw [Int.mul_add, ha, hb]
      omega
    omega
  have hrem_nn : 0 ≤ r2 * 256 + r1 := by omega
  have hrem_lt : r2 * 256 + r1 < ((M * 256 : Nat) : Int) := by
    rw [hcast]
    have h1 : (r2 + 1) * 256 ≤ (M : Int) * 256 :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    omega
  have hmod_eq : v % ((M * 256 : Nat) : Int) = r2 * 256 + r1 := by
    calc v % ((M * 256 : Nat) : Int)
        = (((M * 256 : Nat) : Int) * q2 + (r2 * 256 + r1)) % ((M * 256 : Nat) : Int) := by rw [← hv_eq]
      _ = ((r2 * 256 + r1) + ((M * 256 : Nat) : Int) * q2) % ((M * 256 : Nat) : Int) := by rw [Int.add_comm]
      _ = (r2 * 256 + r1) % ((M * 256 : Nat) : Int) := Int.add_mul_emod_self_left _ _ _
      _ = r2 * 256 + r1 := Int.emod_eq_of_lt hrem_nn hrem_lt
  rw [hpow_nat]
  change (v % ((M * 256 : Nat) : Int)).toNat = r2.toNat * 256 + r1.toNat
  rw [hmod_eq]
  omega

/-- **Core Big-Endian Round-Trip Theorem**: for ANY integer `v : Int` and ANY byte width `w : Nat`,
    `readBeU (beBytes v w) 0 w` recovers the exact unsigned residue `(v mod 2^(8*w)).toNat`! -/
theorem readBeU_beBytes_mod (v : Int) (w : Nat) :
    readBeU (beBytes v w) 0 w = (v % ((2 ^ (8 * w) : Nat) : Int)).toNat := by
  induction w generalizing v with
  | zero =>
    simp only [readBeU, readBeUAcc, Nat.mul_zero, Nat.pow_zero]
    have h1 : v % (1 : Int) = 0 := Int.emod_one v
    change 0 = (v % (1 : Int)).toNat
    rw [h1]
    rfl
  | succ w ih =>
    unfold beBytes
    rw [readBeU_succ_right]
    have hlen : (beBytes (v / 256) w).length = w := beBytes_length _ w
    have hprefix : readBeU (beBytes (v / 256) w ++ [extractByte v 0]) 0 w =
                   readBeU (beBytes (v / 256) w) 0 w := by
      apply readBeU_congr
      intro i hi
      simp only [Nat.zero_add, bAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    have hlast : bAt (beBytes (v / 256) w ++ [extractByte v 0]) (0 + w) =
                 extractByte v 0 := by
      simp only [Nat.zero_add, bAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]
    rw [hprefix, hlast, ih (v / 256)]
    have hext : extractByte v 0 = (v % 256).toNat := by
      unfold extractByte
      have hdiv1 : v / ((2 ^ 0 : Nat) : Int) = v := Int.ediv_one v
      rw [hdiv1]
    rw [hext]
    rw [int_emod_pow2_succ_byte v w]

/-- Embedded framing theorem: `readBeU` at offset `pre.length` inside `pre ++ beBytes v w ++ suf`
    recovers the exact unsigned residue `(v mod 2^(8*w)).toNat`. -/
theorem readBeU_beBytes_embedded (pre suf : List Nat) (v : Int) (w : Nat) :
    readBeU (pre ++ beBytes v w ++ suf) pre.length w =
    (v % ((2 ^ (8 * w) : Nat) : Int)).toNat := by
  have hlen : (beBytes v w).length = w := beBytes_length v w
  have hemb := readBeU_append_middle pre (beBytes v w) suf
  rw [hlen] at hemb
  rw [hemb]
  exact readBeU_beBytes_mod v w

/-- Helper: every non-empty list splits into `init ++ [last]`. -/
private theorem list_split_last {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: ys, _ => by
    obtain ⟨init, last, heq⟩ := list_split_last (y :: ys) (by simp)
    exact ⟨x :: init, last, by simp [heq]⟩

/-- Exact byte-level inverse: serializing `readBeU bs 0 w` back to `w` big-endian bytes
    reproduces `bs` verbatim for every valid `w`-byte buffer `bs`! -/
theorem beBytes_readBeU_inv (bs : List Nat) (w : Nat)
    (hlen : bs.length = w) (hval : ValidBytes bs) :
    beBytes ((readBeU bs 0 w : Nat) : Int) w = bs := by
  induction w generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ w ih =>
    have hne : bs ≠ [] := by
      intro h; subst h; simp at hlen
    obtain ⟨init, last, hsplit⟩ := list_split_last bs hne
    have hinit_len : init.length = w := by
      rw [hsplit] at hlen
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    have hinit_val : ValidBytes init := by
      intro b hb
      apply hval b
      rw [hsplit, List.mem_append]
      exact Or.inl hb
    have hlast_lt : last < 256 := by
      apply hval last
      rw [hsplit, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have hread_eq : readBeU bs 0 (w + 1) = readBeU init 0 w * 256 + last := by
      rw [readBeU_succ_right]
      have h1 : readBeU bs 0 w = readBeU init 0 w := by
        apply readBeU_congr
        intro i hi
        simp only [Nat.zero_add, bAt, List.getD_eq_getElem?_getD]
        rw [hsplit, List.getElem?_append_left (by omega)]
      have h2 : bAt bs (0 + w) = last := by
        simp only [Nat.zero_add, bAt, List.getD_eq_getElem?_getD]
        rw [hsplit, List.getElem?_append_right (by omega)]
        simp [hinit_len]
      rw [h1, h2]
    unfold beBytes
    rw [hread_eq]
    have hediv : ((readBeU init 0 w * 256 + last : Nat) : Int) / 256 =
                 ((readBeU init 0 w : Nat) : Int) := by
      have hnat : (readBeU init 0 w * 256 + last) / 256 = readBeU init 0 w := by omega
      change (((readBeU init 0 w * 256 + last) / 256 : Nat) : Int) = ((readBeU init 0 w : Nat) : Int)
      rw [hnat]
    have hext : extractByte ((readBeU init 0 w * 256 + last : Nat) : Int) 0 = last := by
      unfold extractByte
      have hdiv1 : ((readBeU init 0 w * 256 + last : Nat) : Int) / ((2 ^ 0 : Nat) : Int) =
                   ((readBeU init 0 w * 256 + last : Nat) : Int) := Int.ediv_one _
      rw [hdiv1]
      have hnat : (readBeU init 0 w * 256 + last) % 256 = last := by omega
      change (((readBeU init 0 w * 256 + last) % 256 : Nat) : Int).toNat = last
      rw [hnat]
      rfl
    rw [hediv, hext, ih init hinit_len hinit_val]
    exact hsplit.symm

/-! ============================================================================
    PART 3: UNIVERSAL TWO'S-COMPLEMENT SIGN-EXTENSION & BIJECTION
    ============================================================================ -/

/-- Exact signed range predicate for `bits`-bit two's-complement integers:
    `[-2^(bits - 1), 2^(bits - 1) - 1]`. -/
def InSignedRange (bits : Nat) (x : Int) : Prop :=
  - ((2 ^ (bits - 1) : Nat) : Int) ≤ x ∧ x ≤ ((2 ^ (bits - 1) : Nat) : Int) - 1

/-- Two's-complement sign-extension step matching `dec_num` / `mp_dec_num`:
    `if u >= half { u - shl(half, 1) } else { u }`. -/
def twosCompSignExtend (half : Int) (u : Nat) : Int :=
  if (u : Int) ≥ half then (u : Int) - shlByOne half else (u : Int)

theorem pow2_double_pred (bits : Nat) (hb : 1 ≤ bits) :
    2 ^ bits = 2 * 2 ^ (bits - 1) := by
  have hsplit : bits = (bits - 1) + 1 := by omega
  calc 2 ^ bits
      = 2 ^ ((bits - 1) + 1) := by rw [← hsplit]
    _ = 2 ^ (bits - 1) * 2 := Nat.pow_succ _ _
    _ = 2 * 2 ^ (bits - 1) := Nat.mul_comm _ _

/-- **Universal Two's-Complement Round-Trip Theorem**:
    for ANY bit width `bits ≥ 1` and ANY `x ∈ [-2^(bits-1), 2^(bits-1) - 1]`,
    taking the unsigned residue `u = (x mod 2^bits).toNat` and applying
    `twosCompSignExtend (2^(bits-1)) u` recovers `x` identically! -/
theorem twosCompSignExtend_roundtrip (bits : Nat) (hb : 1 ≤ bits) (x : Int)
    (hx : InSignedRange bits x) :
    twosCompSignExtend ((2 ^ (bits - 1) : Nat) : Int)
      (x % ((2 ^ bits : Nat) : Int)).toNat = x := by
  have hpow : 2 ^ bits = 2 * 2 ^ (bits - 1) := pow2_double_pred bits hb
  unfold InSignedRange at hx
  unfold twosCompSignExtend shlByOne
  by_cases hnonneg : 0 ≤ x
  · have hmod : x % ((2 ^ bits : Nat) : Int) = x := by
      apply Int.emod_eq_of_lt hnonneg
      rw [hpow]; omega
    rw [hmod]
    have hlt : ¬ (((x.toNat : Nat) : Int) ≥ ((2 ^ (bits - 1) : Nat) : Int)) := by omega
    simp only [hlt, ↓reduceIte]
    omega
  · have hneg : x < 0 := by omega
    have hx_add_nn : 0 ≤ x + ((2 ^ bits : Nat) : Int) := by rw [hpow]; omega
    have hx_add_lt : x + ((2 ^ bits : Nat) : Int) < ((2 ^ bits : Nat) : Int) := by omega
    have hmod : x % ((2 ^ bits : Nat) : Int) = x + ((2 ^ bits : Nat) : Int) := by
      have h1 : x % ((2 ^ bits : Nat) : Int) =
                (x + ((2 ^ bits : Nat) : Int)) % ((2 ^ bits : Nat) : Int) := by
        rw [Int.add_emod_right]
      rw [h1]
      exact Int.emod_eq_of_lt hx_add_nn hx_add_lt
    rw [hmod]
    have hge : (((x + ((2 ^ bits : Nat) : Int)).toNat : Nat) : Int) ≥ ((2 ^ (bits - 1) : Nat) : Int) := by
      rw [hpow]; omega
    simp only [hge, ↓reduceIte]
    rw [hpow]
    omega

/-- **Universal Two's-Complement Range Theorem**:
    for ANY `bits ≥ 1` and ANY unsigned `u < 2^bits`, `twosCompSignExtend (2^(bits-1)) u`
    always lands inside `[-2^(bits-1), 2^(bits-1) - 1]`. -/
theorem twosCompSignExtend_in_range (bits : Nat) (hb : 1 ≤ bits) (u : Nat)
    (hu : u < 2 ^ bits) :
    InSignedRange bits (twosCompSignExtend ((2 ^ (bits - 1) : Nat) : Int) u) := by
  have hpow : 2 ^ bits = 2 * 2 ^ (bits - 1) := pow2_double_pred bits hb
  unfold InSignedRange twosCompSignExtend shlByOne
  by_cases hge : (u : Int) ≥ ((2 ^ (bits - 1) : Nat) : Int)
  · simp only [hge, ↓reduceIte]; rw [hpow] at hu; omega
  · simp only [hge, ↓reduceIte]; omega

/-- **Universal Two's-Complement Converse (Unsigned Residue Inverse)**:
    for ANY `bits ≥ 1` and ANY unsigned `u < 2^bits`, re-taking `mod 2^bits` after
    `twosCompSignExtend (2^(bits-1)) u` recovers `u` identically! -/
theorem twosCompSignExtend_mod_inv (bits : Nat) (hb : 1 ≤ bits) (u : Nat)
    (hu : u < 2 ^ bits) :
    ((twosCompSignExtend ((2 ^ (bits - 1) : Nat) : Int) u) %
      ((2 ^ bits : Nat) : Int)).toNat = u := by
  have hpow : 2 ^ bits = 2 * 2 ^ (bits - 1) := pow2_double_pred bits hb
  unfold twosCompSignExtend shlByOne
  by_cases hge : (u : Int) ≥ ((2 ^ (bits - 1) : Nat) : Int)
  · simp only [hge, ↓reduceIte]
    have h2 : 2 * ((2 ^ (bits - 1) : Nat) : Int) = ((2 ^ bits : Nat) : Int) := by
      rw [hpow]; omega
    rw [h2]
    have hsub : ((u : Int) - ((2 ^ bits : Nat) : Int)) % ((2 ^ bits : Nat) : Int) =
                (u : Int) % ((2 ^ bits : Nat) : Int) := by
      have : (u : Int) - ((2 ^ bits : Nat) : Int) = (u : Int) + (-1) * ((2 ^ bits : Nat) : Int) := by omega
      rw [this, Int.add_mul_emod_self_right]
    rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  · simp only [hge, ↓reduceIte]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rfl

/-- Exact 64-bit specialization using `pow2Z12 63`:
    `twosCompSignExtend (pow2Z12 63) (readBeU (beBytes x 8) 0 8) = x` for all `x ∈ [-2^63, 2^63 - 1]`. -/
theorem int64_beBytes_twosComp_roundtrip (x : Int) (hmin : I64_MIN ≤ x) (hmax : x ≤ I64_MAX) :
    twosCompSignExtend (pow2Z12 63) (readBeU (beBytes x 8) 0 8) = x := by
  rw [pow2Z12_63_exact, readBeU_beBytes_mod x 8]
  have hrange : InSignedRange 64 x := by
    unfold InSignedRange
    exact ⟨hmin, hmax⟩
  exact twosCompSignExtend_roundtrip 64 (by decide) x hrange

/-- Sign-bit classification for 64-bit two's-complement payloads:
    the decoded signed integer is non-negative iff `u < 2^63`. -/
theorem int64_sign_classification (u : Nat) (hu : u < TWO_64) :
    (0 ≤ twosCompSignExtend (pow2Z12 63) u ↔ u < TWO_63) ∧
    (twosCompSignExtend (pow2Z12 63) u < 0 ↔ TWO_63 ≤ u) := by
  rw [pow2Z12_63_exact]
  unfold twosCompSignExtend shlByOne
  have h2 := two64_eq_two_mul_two63
  by_cases hge : (u : Int) ≥ (TWO_63 : Int)
  · simp only [hge, ↓reduceIte]; omega
  · simp only [hge, ↓reduceIte]; omega

/-- MSB byte (`buf[0]`) determines the sign of a valid 8-byte big-endian `int64` payload:
    `buf[0] ≥ 0x80 ↔ readBeU buf 0 8 ≥ 2^63`. -/
theorem int64_msb_iff_ge_two63 (bs : List Nat) (hval : ValidBytes bs) :
    128 ≤ bAt bs 0 ↔ TWO_63 ≤ readBeU bs 0 8 := by
  rw [readBeU_succ_left bs 0 7]
  have hrest_lt : readBeU bs (0 + 1) 7 < 2 ^ (8 * 7) := readBeU_lt_pow2 bs 1 7 hval
  have hpow56 : 2 ^ (8 * 7) = 72057594037927936 := by decide
  have htwo63 : TWO_63 = 128 * 72057594037927936 := by decide
  rw [hpow56] at hrest_lt ⊢
  rw [htwo63]
  omega

/-! ============================================================================
    PART 4: EXECUTABLE MESSAGEPACK INTEGER CODEC (`msgpack.zed` & `cbor_msgpack.zed`)
    ============================================================================ -/

/-- Fail-closed MessagePack decode errors matching `MpErr` / `BinErr`. -/
inductive MpErr where
  | truncated (pos : Nat)
  | malformed (pos : Nat)
  | trailingBytes (pos : Nat)
  deriving DecidableEq, Repr

/-- Encoding outcome matching `Bytes | #unsupportedValue`. -/
inductive MpEncResult where
  | ok (bytes : List Nat)
  | unsupportedValue
  deriving DecidableEq, Repr

/-- Single-value decoding outcome matching `(MpVal, int) | MpErr` for integer values. -/
inductive MpDecResult where
  | ok (val : Int) (nextPos : Nat)
  | err (e : MpErr)
  deriving DecidableEq, Repr

/-- Whole-buffer decoding outcome matching `mp_decode` / `msgpack_decode`. -/
inductive MpExactResult where
  | ok (val : Int)
  | err (e : MpErr)
  deriving DecidableEq, Repr

/-- Stream decoding outcome matching `mp_decode_stream`. -/
inductive MpStreamResult where
  | ok (vals : List Int)
  | err (e : MpErr)
  deriving DecidableEq, Repr

/-- Direct MessagePack `0xD3` (`int64`) encoder: accepts every `x ∈ [-2^63, 2^63 - 1]`
    (including non-canonical encodings of smaller values) and emits `0xD3 :: beBytes x 8`. -/
def encodeInt64D3 (x : Int) : MpEncResult :=
  if I64_MIN ≤ x ∧ x ≤ I64_MAX then
    .ok (TAG_INT64 :: beBytes x 8)
  else
    .unsupportedValue

/-- Direct MessagePack `0xD3` (`int64`) decoder parameterized by `pow2Fn` (allowing direct
    comparison of Z12 `pow2Z12` vs pre-Z12 `pow2Buggy62`).
    Mirrors `dec_num` (`msgpack.zed:230-235`) and `mp_dec_num` (`cbor_msgpack.zed:389-394`). -/
def decodeInt64D3With (pow2Fn : Int → Int) (buf : List Nat) (pos : Nat) : MpDecResult :=
  if pos ≥ buf.length then
    .err (.truncated pos)
  else if bAt buf pos ≠ TAG_INT64 then
    .err (.malformed pos)
  else
    let w := (pow2Fn ((TAG_INT64 - 0xD0 : Nat) : Int)).toNat
    if pos + 1 + w > buf.length then
      .err (.truncated pos)
    else
      let u := readBeU buf (pos + 1) w
      let half := pow2Fn ((w * 8 - 1 : Nat) : Int)
      .ok (twosCompSignExtend half u) (pos + 1 + w)

/-- Z12 fixed `0xD3` decoder (uses `pow2Z12` with domain `int[0..=63]`). -/
def decodeInt64D3 (buf : List Nat) (pos : Nat) : MpDecResult :=
  decodeInt64D3With pow2Z12 buf pos

/-- Pre-Z12 buggy `0xD3` decoder (uses `pow2Buggy62` capped at `int[0..=62]`). -/
def decodeInt64D3Buggy62 (buf : List Nat) (pos : Nat) : MpDecResult :=
  decodeInt64D3With pow2Buggy62 buf pos

/-- Canonical MessagePack integer encoder mirroring `enc_int` (`msgpack.zed:67-76`)
    and `mp_enc_int` (`cbor_msgpack.zed:303-313`). -/
def mpEncodeInt (n : Int) : MpEncResult :=
  if n ≥ 0 then
    if n ≤ POS_FIX_MAX then
      .ok [n.toNat]
    else if n ≤ U8_MAX then
      .ok [TAG_UINT8, n.toNat]
    else if n ≤ U16_MAX then
      .ok (TAG_UINT16 :: beBytes n 2)
    else if n ≤ U32_MAX then
      .ok (TAG_UINT32 :: beBytes n 4)
    else if n ≤ U64_MAX then
      .ok (TAG_UINT64 :: beBytes n 8)
    else
      .unsupportedValue
  else if n ≥ NEG_FIX_MIN then
    .ok [(256 + n).toNat]
  else if n ≥ I8_MIN then
    .ok [TAG_INT8, (n % 256).toNat]
  else if n ≥ I16_MIN then
    .ok (TAG_INT16 :: beBytes n 2)
  else if n ≥ I32_MIN then
    .ok (TAG_INT32 :: beBytes n 4)
  else if n ≥ I64_MIN then
    .ok (TAG_INT64 :: beBytes n 8)
  else
    .unsupportedValue

/-- MessagePack integer decoder parameterized by `pow2Fn`, mirroring `dec_val` + `dec_num`
    (`msgpack.zed:220-237, 320-328`) and `mp_dec_val` + `mp_dec_num`
    (`cbor_msgpack.zed:379-419`). -/
def mpDecodeIntWith (pow2Fn : Int → Int) (buf : List Nat) (pos : Nat) : MpDecResult :=
  if pos ≥ buf.length then
    .err (.truncated pos)
  else
    let ib := bAt buf pos
    if ib ≤ 0x7F then
      .ok (ib : Int) (pos + 1)
    else if ib ≥ 0xE0 ∧ ib ≤ 0xFF then
      .ok ((ib : Int) - 256) (pos + 1)
    else if ib ≥ TAG_UINT8 ∧ ib ≤ TAG_UINT64 then
      let w := (pow2Fn ((ib - TAG_UINT8 : Nat) : Int)).toNat
      if pos + 1 + w > buf.length then
        .err (.truncated pos)
      else
        .ok (readBeU buf (pos + 1) w : Int) (pos + 1 + w)
    else if ib ≥ TAG_INT8 ∧ ib ≤ TAG_INT64 then
      let w := (pow2Fn ((ib - TAG_INT8 : Nat) : Int)).toNat
      if pos + 1 + w > buf.length then
        .err (.truncated pos)
      else
        let u := readBeU buf (pos + 1) w
        let half := pow2Fn ((w * 8 - 1 : Nat) : Int)
        .ok (twosCompSignExtend half u) (pos + 1 + w)
    else
      .err (.malformed pos)

/-- Whole-buffer MessagePack integer decoder rejecting trailing bytes (`#trailingBytes(np)`). -/
def mpDecodeIntExactWith (pow2Fn : Int → Int) (buf : List Nat) : MpExactResult :=
  match mpDecodeIntWith pow2Fn buf 0 with
  | .err e => .err e
  | .ok v np =>
    if np ≠ buf.length then .err (.trailingBytes np) else .ok v

/-- Z12 fixed single-value MessagePack integer decoder. -/
def mpDecodeInt (buf : List Nat) (pos : Nat) : MpDecResult :=
  mpDecodeIntWith pow2Z12 buf pos

/-- Z12 fixed whole-buffer MessagePack integer decoder. -/
def mpDecodeIntExact (buf : List Nat) : MpExactResult :=
  mpDecodeIntExactWith pow2Z12 buf

/-- Pre-Z12 buggy whole-buffer MessagePack integer decoder. -/
def mpDecodeIntExactBuggy62 (buf : List Nat) : MpExactResult :=
  mpDecodeIntExactWith pow2Buggy62 buf

/-- Stream encoder concatenating canonical encodings of all integers in `xs`. -/
def mpEncodeIntStream : List Int → MpEncResult
  | [] => .ok []
  | x :: xs =>
    match mpEncodeInt x, mpEncodeIntStream xs with
    | .ok bs, .ok rest => .ok (bs ++ rest)
    | _, _ => .unsupportedValue

/-- Structurally terminating stream decoder driven by fuel `rem` (remaining bytes `buf.length - pos`). -/
def mpDecodeIntStreamAux (pow2Fn : Int → Int) (buf : List Nat) : Nat → Nat → MpStreamResult
  | 0, pos =>
    if pos = buf.length then .ok [] else .err (.malformed pos)
  | fuel + 1, pos =>
    if pos = buf.length then
      .ok []
    else
      match mpDecodeIntWith pow2Fn buf pos with
      | .err e => .err e
      | .ok v np =>
        if np > pos ∧ np ≤ buf.length then
          match mpDecodeIntStreamAux pow2Fn buf fuel np with
          | .err e => .err e
          | .ok vs => .ok (v :: vs)
        else
          .err (.malformed pos)

/-- Top-level Z12 MessagePack integer stream decoder. -/
def mpDecodeIntStream (buf : List Nat) : MpStreamResult :=
  mpDecodeIntStreamAux pow2Z12 buf buf.length 0

/-! ============================================================================
    PART 5: UNIVERSAL SOUNDNESS, BIJECTION, & STREAM FRAMING THEOREMS
    ============================================================================ -/

/-- Exact length of any `0xD3` encoded frame is `9` bytes (`1` tag + `8` payload bytes). -/
theorem encodeInt64D3_length {x : Int} {bs : List Nat} (h : encodeInt64D3 x = .ok bs) :
    bs.length = 9 := by
  unfold encodeInt64D3 at h
  split at h
  · cases h
    simp [beBytes_length]
  · cases h

/-- Every byte produced by `encodeInt64D3` is a valid byte (`< 256`). -/
theorem encodeInt64D3_valid {x : Int} {bs : List Nat} (h : encodeInt64D3 x = .ok bs) :
    ValidBytes bs := by
  unfold encodeInt64D3 at h
  split at h
  · cases h
    exact validBytes_cons (by decide) (beBytes_valid x 8)
  · cases h

/-- **Main Theorem 1 (Embedded `0xD3` Round-Trip Across Entire Signed 64-Bit Domain)**:
    for EVERY `x ∈ [-2^63, 2^63 - 1]` and arbitrary prefix/suffix byte buffers `pre`, `suf`,
    decoding `pre ++ (0xD3 :: beBytes x 8) ++ suf` at offset `pre.length` under Z12 (`pow2Z12`)
    recovers `x` exactly and advances the cursor by `9` bytes! -/
theorem z12_int64_d3_roundtrip_embedded (pre suf : List Nat) (x : Int)
    (hmin : I64_MIN ≤ x) (hmax : x ≤ I64_MAX) :
    decodeInt64D3 (pre ++ (TAG_INT64 :: beBytes x 8) ++ suf) pre.length =
      .ok x (pre.length + 9) := by
  unfold decodeInt64D3 decodeInt64D3With
  have hblen : (beBytes x 8).length = 8 := beBytes_length x 8
  have htotlen : (pre ++ (TAG_INT64 :: beBytes x 8) ++ suf).length =
                 pre.length + 9 + suf.length := by
    simp [hblen]; omega
  have hnot_ge : ¬ (pre.length ≥ (pre ++ (TAG_INT64 :: beBytes x 8) ++ suf).length) := by
    rw [htotlen]; omega
  have htag : bAt (pre ++ (TAG_INT64 :: beBytes x 8) ++ suf) pre.length = TAG_INT64 := by
    have h1 := bAt_append_middle pre (TAG_INT64 :: beBytes x 8) suf 0 (by simp)
    simp only [Nat.add_zero] at h1
    exact h1
  have hw : (pow2Z12 ((TAG_INT64 - 0xD0 : Nat) : Int)).toNat = 8 := by decide
  have hnot_trunc : ¬ (pre.length + 1 + 8 > (pre ++ (TAG_INT64 :: beBytes x 8) ++ suf).length) := by
    rw [htotlen]; omega
  simp only [hnot_ge, ↓reduceIte]
  simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte, hw, hnot_trunc]
  have hbuf_eq : pre ++ (TAG_INT64 :: beBytes x 8) ++ suf =
                 (pre ++ [TAG_INT64]) ++ beBytes x 8 ++ suf := by
    simp [List.append_assoc]
  have hpos_eq : pre.length + 1 = (pre ++ [TAG_INT64]).length := by simp
  have hread : readBeU (pre ++ (TAG_INT64 :: beBytes x 8) ++ suf) (pre.length + 1) 8 =
               readBeU (beBytes x 8) 0 8 := by
    rw [hbuf_eq, hpos_eq]
    have hemb := readBeU_append_middle (pre ++ [TAG_INT64]) (beBytes x 8) suf
    simpa [hblen] using hemb
  rw [hread]
  have h63 : ((8 * 8 - 1 : Nat) : Int) = 63 := by decide
  rw [h63, int64_beBytes_twosComp_roundtrip x hmin hmax]

/-- Helper lemma: decoding an embedded unsigned width `w ∈ {1, 2, 4, 8}` frame
    (`0xCC`..`0xCF`) recovers `n` whenever `0 ≤ n < 2^(8*w)`. -/
private theorem mpDecodeInt_uint_embedded (pre suf : List Nat) (tag : Nat) (w : Nat) (n : Int)
    (htag_lo : TAG_UINT8 ≤ tag) (htag_hi : tag ≤ TAG_UINT64)
    (hw_eq : (pow2Z12 ((tag - TAG_UINT8 : Nat) : Int)).toNat = w)
    (hn_nn : 0 ≤ n) (hn_lt : n < ((2 ^ (8 * w) : Nat) : Int)) :
    mpDecodeInt (pre ++ (tag :: beBytes n w) ++ suf) pre.length =
      .ok n (pre.length + 1 + w) := by
  unfold mpDecodeInt mpDecodeIntWith
  have hblen : (beBytes n w).length = w := beBytes_length n w
  have htot : (pre ++ (tag :: beBytes n w) ++ suf).length = pre.length + 1 + w + suf.length := by
    simp [hblen]; omega
  have hnot_ge : ¬ (pre.length ≥ (pre ++ (tag :: beBytes n w) ++ suf).length) := by
    rw [htot]; omega
  have htag_at : bAt (pre ++ (tag :: beBytes n w) ++ suf) pre.length = tag := by
    have h := bAt_append_middle pre (tag :: beBytes n w) suf 0 (by simp)
    simp only [Nat.add_zero] at h
    exact h
  have hc1 : ¬ (tag ≤ 0x7F) := by unfold TAG_UINT8 at htag_lo; omega
  have hc2 : ¬ (tag ≥ 0xE0 ∧ tag ≤ 0xFF) := by unfold TAG_UINT64 at htag_hi; omega
  have hc3 : tag ≥ TAG_UINT8 ∧ tag ≤ TAG_UINT64 := ⟨htag_lo, htag_hi⟩
  have hnot_tr : ¬ (pre.length + 1 + w > (pre ++ (tag :: beBytes n w) ++ suf).length) := by
    rw [htot]; omega
  simp only [hnot_ge, ↓reduceIte]
  simp only [htag_at]
  simp only [hc1, hc2, hc3, and_self, ↓reduceIte]
  simp only [hw_eq]
  simp only [hnot_tr, ↓reduceIte]
  have hbuf_eq : pre ++ (tag :: beBytes n w) ++ suf = (pre ++ [tag]) ++ beBytes n w ++ suf := by
    simp [List.append_assoc]
  have hpos_eq : pre.length + 1 = (pre ++ [tag]).length := by simp
  have hread : readBeU (pre ++ (tag :: beBytes n w) ++ suf) (pre.length + 1) w =
               (n % ((2 ^ (8 * w) : Nat) : Int)).toNat := by
    rw [hbuf_eq, hpos_eq]
    exact readBeU_beBytes_embedded (pre ++ [tag]) suf n w
  rw [hread, Int.emod_eq_of_lt hn_nn hn_lt]
  have hcast : ((n.toNat : Nat) : Int) = n := by omega
  rw [hcast]

/-- Helper lemma: decoding an embedded signed width `w ∈ {1, 2, 4, 8}` frame
    (`0xD0`..`0xD3`) under Z12 `pow2Z12` recovers `n` whenever `InSignedRange (8 * w) n`. -/
private theorem mpDecodeInt_sint_embedded (pre suf : List Nat) (tag : Nat) (w : Nat) (n : Int)
    (htag_lo : TAG_INT8 ≤ tag) (htag_hi : tag ≤ TAG_INT64)
    (hw_eq : (pow2Z12 ((tag - TAG_INT8 : Nat) : Int)).toNat = w)
    (hw_pos : 1 ≤ w) (hw_le8 : w ≤ 8)
    (hn_range : InSignedRange (8 * w) n) :
    mpDecodeInt (pre ++ (tag :: beBytes n w) ++ suf) pre.length =
      .ok n (pre.length + 1 + w) := by
  unfold mpDecodeInt mpDecodeIntWith
  have hblen : (beBytes n w).length = w := beBytes_length n w
  have htot : (pre ++ (tag :: beBytes n w) ++ suf).length = pre.length + 1 + w + suf.length := by
    simp [hblen]; omega
  have hnot_ge : ¬ (pre.length ≥ (pre ++ (tag :: beBytes n w) ++ suf).length) := by
    rw [htot]; omega
  have htag_at : bAt (pre ++ (tag :: beBytes n w) ++ suf) pre.length = tag := by
    have h := bAt_append_middle pre (tag :: beBytes n w) suf 0 (by simp)
    simp only [Nat.add_zero] at h
    exact h
  have hc1 : ¬ (tag ≤ 0x7F) := by unfold TAG_INT8 at htag_lo; omega
  have hc2 : ¬ (tag ≥ 0xE0 ∧ tag ≤ 0xFF) := by unfold TAG_INT64 at htag_hi; omega
  have hc3 : ¬ (tag ≥ TAG_UINT8 ∧ tag ≤ TAG_UINT64) := by
    unfold TAG_UINT64 TAG_INT8 at *; omega
  have hc4 : tag ≥ TAG_INT8 ∧ tag ≤ TAG_INT64 := ⟨htag_lo, htag_hi⟩
  have hnot_tr : ¬ (pre.length + 1 + w > (pre ++ (tag :: beBytes n w) ++ suf).length) := by
    rw [htot]; omega
  simp only [hnot_ge, ↓reduceIte]
  simp only [htag_at]
  simp only [hc1, hc2, hc3, hc4, and_self, ↓reduceIte]
  simp only [hw_eq]
  simp only [hnot_tr, ↓reduceIte]
  have hbuf_eq : pre ++ (tag :: beBytes n w) ++ suf = (pre ++ [tag]) ++ beBytes n w ++ suf := by
    simp [List.append_assoc]
  have hpos_eq : pre.length + 1 = (pre ++ [tag]).length := by simp
  have hread : readBeU (pre ++ (tag :: beBytes n w) ++ suf) (pre.length + 1) w =
               (n % ((2 ^ (8 * w) : Nat) : Int)).toNat := by
    rw [hbuf_eq, hpos_eq]
    exact readBeU_beBytes_embedded (pre ++ [tag]) suf n w
  rw [hread]
  have hbits_le63 : w * 8 - 1 ≤ 63 := by omega
  rw [pow2Z12_eq_exact (w * 8 - 1) hbits_le63]
  have hcomm : w * 8 = 8 * w := Nat.mul_comm w 8
  rw [hcomm]
  rw [twosCompSignExtend_roundtrip (8 * w) (by omega) n hn_range]

/-- **Main Theorem 2 (Direct `0xD3` Round-Trip Across Entire Signed 64-Bit Domain `[-2^63, 2^63 - 1]`)**:
    for EVERY `x ∈ [-2^63, 2^63 - 1]`, `encodeInt64D3 x` succeeds with a 9-byte buffer `bs`,
    `decodeInt64D3 bs 0 = .ok x 9`, and `mpDecodeIntExact bs = .ok x`! -/
theorem z12_int64_d3_roundtrip_all (x : Int) (hmin : I64_MIN ≤ x) (hmax : x ≤ I64_MAX) :
    ∃ bs, encodeInt64D3 x = .ok bs ∧
          bs.length = 9 ∧
          ValidBytes bs ∧
          decodeInt64D3 bs 0 = .ok x 9 ∧
          mpDecodeInt bs 0 = .ok x 9 ∧
          mpDecodeIntExact bs = .ok x := by
  have hr64 : InSignedRange (8 * 8) x := by
    unfold InSignedRange
    exact ⟨hmin, hmax⟩
  have hmp : mpDecodeInt (TAG_INT64 :: beBytes x 8) 0 = .ok x 9 := by
    have h := mpDecodeInt_sint_embedded [] [] TAG_INT64 8 x
      (by decide) (by decide) (by decide) (by decide) (by decide) hr64
    simpa using h
  refine ⟨TAG_INT64 :: beBytes x 8, ?_, ?_, ?_, ?_, hmp, ?_⟩
  · unfold encodeInt64D3
    simp only [hmin, hmax, and_self, ↓reduceIte]
  · simp [beBytes_length]
  · exact validBytes_cons (by decide) (beBytes_valid x 8)
  · have h := z12_int64_d3_roundtrip_embedded [] [] x hmin hmax
    simpa using h
  · unfold mpDecodeIntExact mpDecodeIntExactWith
    unfold mpDecodeInt at hmp
    rw [hmp]
    have hlen : (TAG_INT64 :: beBytes x 8).length = 9 := by simp [beBytes_length]
    simp [hlen]

/-- **Main Theorem 3 (`0xD3` Exact Byte-Level Bijection)**:
    every valid 9-byte `0xD3` frame decodes to an `x ∈ [-2^63, 2^63 - 1]` whose
    re-encoding via `encodeInt64D3 x` reproduces the exact 9-byte frame bit-for-bit! -/
theorem z12_int64_d3_byte_bijection (payload : List Nat)
    (hlen : payload.length = 8) (hval : ValidBytes payload) :
    ∃ x, I64_MIN ≤ x ∧ x ≤ I64_MAX ∧
         decodeInt64D3 (TAG_INT64 :: payload) 0 = .ok x 9 ∧
         encodeInt64D3 x = .ok (TAG_INT64 :: payload) := by
  let u := readBeU payload 0 8
  have hu_lt : u < TWO_64 := by
    have h := readBeU_lt_pow2 payload 0 8 hval
    simpa [TWO_64] using h
  let x := twosCompSignExtend (pow2Z12 63) u
  have hrange : InSignedRange 64 x := by
    change InSignedRange 64 (twosCompSignExtend (pow2Z12 63) u)
    rw [pow2Z12_63_exact]
    exact twosCompSignExtend_in_range 64 (by decide) u hu_lt
  have hmin : I64_MIN ≤ x := hrange.1
  have hmax : x ≤ I64_MAX := hrange.2
  refine ⟨x, hmin, hmax, ?_, ?_⟩
  · unfold decodeInt64D3 decodeInt64D3With
    have hlen9 : (TAG_INT64 :: payload).length = 9 := by simp [hlen]
    have hb0 : bAt (TAG_INT64 :: payload) 0 = TAG_INT64 := rfl
    have hw : (pow2Z12 ((TAG_INT64 - 0xD0 : Nat) : Int)).toNat = 8 := by decide
    have h1 : ¬ (0 ≥ (TAG_INT64 :: payload).length) := by omega
    have h2 : ¬ (0 + 1 + 8 > (TAG_INT64 :: payload).length) := by omega
    simp only [h1, ↓reduceIte]
    simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, hw, h2]
    have hread : readBeU (TAG_INT64 :: payload) 1 8 = u := by
      have h := readBeU_append_middle [TAG_INT64] payload []
      simpa [hlen] using h
    rw [hread]
    have h63 : ((8 * 8 - 1 : Nat) : Int) = 63 := by decide
    rw [h63]
  · unfold encodeInt64D3
    simp only [hmin, hmax, and_self, ↓reduceIte]
    congr 2
    have hmod_eq : (x % ((2 ^ 64 : Nat) : Int)).toNat = u := by
      change ((twosCompSignExtend (pow2Z12 63) u) % ((2 ^ 64 : Nat) : Int)).toNat = u
      rw [pow2Z12_63_exact]
      exact twosCompSignExtend_mod_inv 64 (by decide) u hu_lt
    have hread_x : readBeU (beBytes x 8) 0 8 = u := by
      rw [readBeU_beBytes_mod x 8]
      exact hmod_eq
    have hinv_x : beBytes ((readBeU (beBytes x 8) 0 8 : Nat) : Int) 8 = beBytes x 8 :=
      beBytes_readBeU_inv (beBytes x 8) 8 (beBytes_length x 8) (beBytes_valid x 8)
    have hinv_p : beBytes ((u : Nat) : Int) 8 = payload :=
      beBytes_readBeU_inv payload 8 hlen hval
    rw [hread_x] at hinv_x
    rw [← hinv_x, hinv_p]

/-- **Injectivity of `encodeInt64D3`**: distinct signed 64-bit integers never collide on wire bytes. -/
theorem z12_int64_d3_encode_injective {x y : Int} {bs : List Nat}
    (hx : encodeInt64D3 x = .ok bs) (hy : encodeInt64D3 y = .ok bs) : x = y := by
  unfold encodeInt64D3 at hx hy
  split at hx
  · rename_i hbx
    split at hy
    · rename_i hby
      injection hx with hbsx
      injection hy with hbsy
      have hrt_x := z12_int64_d3_roundtrip_embedded [] [] x hbx.1 hbx.2
      have hrt_y := z12_int64_d3_roundtrip_embedded [] [] y hby.1 hby.2
      simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hrt_x hrt_y
      rw [hbsx] at hrt_x
      rw [hbsy] at hrt_y
      rw [hrt_x] at hrt_y
      injection hrt_y
    · cases hy
  · cases hx

/-! ============================================================================
    PART 5B: FULL CANONICAL MESSAGEPACK INTEGER ROUND-TRIP (`[-2^63, 2^64 - 1]`)
    ============================================================================ -/

/-- **Main Theorem 4 (Canonical MessagePack Embedded Round-Trip Over Full Domain `[-2^63, 2^64 - 1]`)**:
    for EVERY `n ∈ [-2^63, 2^64 - 1]`, `mpEncodeInt n` succeeds with a non-empty valid byte slice `bs`,
    and decoding `pre ++ bs ++ suf` at `pre.length` recovers `n` and advances by `bs.length`! -/
theorem z12_canonical_mp_roundtrip_embedded (pre suf : List Nat) (n : Int)
    (hmin : I64_MIN ≤ n) (hmax : n ≤ U64_MAX) :
    ∃ bs, mpEncodeInt n = .ok bs ∧
          0 < bs.length ∧
          ValidBytes bs ∧
          mpDecodeInt (pre ++ bs ++ suf) pre.length = .ok n (pre.length + bs.length) := by
  unfold mpEncodeInt
  by_cases hnn : n ≥ 0
  · simp only [hnn, ↓reduceIte]
    by_cases h1 : n ≤ POS_FIX_MAX
    · -- Positive fixint `[0..127]`
      simp only [h1, ↓reduceIte]
      refine ⟨[n.toNat], rfl, by simp, ?_, ?_⟩
      · exact validBytes_cons (by unfold POS_FIX_MAX at h1; omega) validBytes_nil
      · unfold mpDecodeInt mpDecodeIntWith
        have htot : (pre ++ [n.toNat] ++ suf).length = pre.length + 1 + suf.length := by simp; omega
        have hnot_ge : ¬ (pre.length ≥ (pre ++ [n.toNat] ++ suf).length) := by rw [htot]; omega
        have hb : bAt (pre ++ [n.toNat] ++ suf) pre.length = n.toNat := by
          have h := bAt_append_middle pre [n.toNat] suf 0 (by simp)
          simp only [Nat.add_zero] at h
          exact h
        have hle : n.toNat ≤ 0x7F := by unfold POS_FIX_MAX at h1; omega
        simp only [hnot_ge, ↓reduceIte]
        simp only [hb, List.length_singleton]
        simp only [hle, ↓reduceIte]
        have hcast : ((n.toNat : Nat) : Int) = n := by omega
        rw [hcast]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n ≤ U8_MAX
      · -- `uint8` (`0xCC`)
        simp only [h2, ↓reduceIte]
        have hbe1 : beBytes n 1 = [n.toNat] := by
          unfold beBytes extractByte
          have hdiv1 : n / ((2 ^ 0 : Nat) : Int) = n := Int.ediv_one n
          rw [hdiv1]
          have hmod : n % 256 = n := Int.emod_eq_of_lt (by omega) (by unfold U8_MAX at h2; omega)
          rw [hmod]
          rfl
        refine ⟨[TAG_UINT8, n.toNat], rfl, by simp, ?_, ?_⟩
        · exact validBytes_cons (by decide) (validBytes_cons (by unfold U8_MAX at h2; omega) validBytes_nil)
        · have hframe : [TAG_UINT8, n.toNat] = TAG_UINT8 :: beBytes n 1 := by rw [hbe1]
          rw [hframe]
          have hlt8 : n < ((2 ^ (8 * 1) : Nat) : Int) := by
            have : 2 ^ (8 * 1) = 256 := by decide
            rw [this]; unfold U8_MAX at h2; omega
          have hdec := mpDecodeInt_uint_embedded pre suf TAG_UINT8 1 n
            (by decide) (by decide) (by decide) (by omega) hlt8
          simpa [beBytes_length] using hdec
      · simp only [h2, ↓reduceIte]
        by_cases h3 : n ≤ U16_MAX
        · -- `uint16` (`0xCD`)
          simp only [h3, ↓reduceIte]
          refine ⟨TAG_UINT16 :: beBytes n 2, rfl, by simp [beBytes_length],
                  validBytes_cons (by decide) (beBytes_valid n 2), ?_⟩
          have hlt16 : n < ((2 ^ (8 * 2) : Nat) : Int) := by
            have : 2 ^ (8 * 2) = 65536 := by decide
            rw [this]; unfold U16_MAX at h3; omega
          have hdec := mpDecodeInt_uint_embedded pre suf TAG_UINT16 2 n
            (by decide) (by decide) (by decide) (by omega) hlt16
          simpa [beBytes_length] using hdec
        · simp only [h3, ↓reduceIte]
          by_cases h4 : n ≤ U32_MAX
          · -- `uint32` (`0xCE`)
            simp only [h4, ↓reduceIte]
            refine ⟨TAG_UINT32 :: beBytes n 4, rfl, by simp [beBytes_length],
                    validBytes_cons (by decide) (beBytes_valid n 4), ?_⟩
            have hlt32 : n < ((2 ^ (8 * 4) : Nat) : Int) := by
              have : 2 ^ (8 * 4) = 4294967296 := by decide
              rw [this]; unfold U32_MAX at h4; omega
            have hdec := mpDecodeInt_uint_embedded pre suf TAG_UINT32 4 n
              (by decide) (by decide) (by decide) (by omega) hlt32
            simpa [beBytes_length] using hdec
          · -- `uint64` (`0xCF`)
            simp only [h4, hmax, ↓reduceIte]
            refine ⟨TAG_UINT64 :: beBytes n 8, rfl, by simp [beBytes_length],
                    validBytes_cons (by decide) (beBytes_valid n 8), ?_⟩
            have hlt64 : n < ((2 ^ (8 * 8) : Nat) : Int) := by
              unfold U64_MAX TWO_64 at hmax; omega
            have hdec := mpDecodeInt_uint_embedded pre suf TAG_UINT64 8 n
              (by decide) (by decide) (by decide) (by omega) hlt64
            simpa [beBytes_length] using hdec
  · -- Negative integers `n < 0`
    simp only [hnn, ↓reduceIte]
    by_cases hneg1 : n ≥ NEG_FIX_MIN
    · -- Negative fixint `[-32..-1]` -> `[0xE0..0xFF]`
      simp only [hneg1, ↓reduceIte]
      refine ⟨[(256 + n).toNat], rfl, by simp, ?_, ?_⟩
      · exact validBytes_cons (by unfold NEG_FIX_MIN at hneg1; omega) validBytes_nil
      · unfold mpDecodeInt mpDecodeIntWith
        have htot : (pre ++ [(256 + n).toNat] ++ suf).length = pre.length + 1 + suf.length := by
          simp; omega
        have hnot_ge : ¬ (pre.length ≥ (pre ++ [(256 + n).toNat] ++ suf).length) := by
          rw [htot]; omega
        have hb : bAt (pre ++ [(256 + n).toNat] ++ suf) pre.length = (256 + n).toNat := by
          have h := bAt_append_middle pre [(256 + n).toNat] suf 0 (by simp)
          simp only [Nat.add_zero] at h
          exact h
        have hc1 : ¬ ((256 + n).toNat ≤ 0x7F) := by unfold NEG_FIX_MIN at hneg1; omega
        have hc2 : (256 + n).toNat ≥ 0xE0 ∧ (256 + n).toNat ≤ 0xFF := by
          unfold NEG_FIX_MIN at hneg1; omega
        simp only [hnot_ge, ↓reduceIte]
        simp only [hb, List.length_singleton]
        simp only [hc1, hc2, and_self, ↓reduceIte]
        have hval : (((256 + n).toNat : Nat) : Int) - 256 = n := by
          unfold NEG_FIX_MIN at hneg1; omega
        rw [hval]
    · simp only [hneg1, ↓reduceIte]
      by_cases hneg2 : n ≥ I8_MIN
      · -- `int8` (`0xD0`)
        simp only [hneg2, ↓reduceIte]
        have hbe1 : beBytes n 1 = [(n % 256).toNat] := by
          unfold beBytes extractByte
          have hdiv1 : n / ((2 ^ 0 : Nat) : Int) = n := Int.ediv_one n
          rw [hdiv1]
          rfl
        have hmod_lt : (n % 256).toNat < 256 := by
          have h1 := Int.emod_nonneg n (by decide : (256 : Int) ≠ 0)
          have h2 := Int.emod_lt_of_pos n (by decide : (0 : Int) < 256)
          omega
        refine ⟨[TAG_INT8, (n % 256).toNat], rfl, by simp, ?_, ?_⟩
        · exact validBytes_cons (by decide) (validBytes_cons hmod_lt validBytes_nil)
        · have hframe : [TAG_INT8, (n % 256).toNat] = TAG_INT8 :: beBytes n 1 := by rw [hbe1]
          rw [hframe]
          have hr : InSignedRange (8 * 1) n := by
            unfold InSignedRange
            have h7 : 2 ^ (8 * 1 - 1) = 128 := by decide
            rw [h7]; unfold I8_MIN at hneg2; omega
          have hdec := mpDecodeInt_sint_embedded pre suf TAG_INT8 1 n
            (by decide) (by decide) (by decide) (by decide) (by decide) hr
          simpa [beBytes_length] using hdec
      · simp only [hneg2, ↓reduceIte]
        by_cases hneg3 : n ≥ I16_MIN
        · -- `int16` (`0xD1`)
          simp only [hneg3, ↓reduceIte]
          refine ⟨TAG_INT16 :: beBytes n 2, rfl, by simp [beBytes_length],
                  validBytes_cons (by decide) (beBytes_valid n 2), ?_⟩
          have hr : InSignedRange (8 * 2) n := by
            unfold InSignedRange
            have h15 : 2 ^ (8 * 2 - 1) = 32768 := by decide
            rw [h15]; unfold I16_MIN at hneg3; omega
          have hdec := mpDecodeInt_sint_embedded pre suf TAG_INT16 2 n
            (by decide) (by decide) (by decide) (by decide) (by decide) hr
          simpa [beBytes_length] using hdec
        · simp only [hneg3, ↓reduceIte]
          by_cases hneg4 : n ≥ I32_MIN
          · -- `int32` (`0xD2`)
            simp only [hneg4, ↓reduceIte]
            refine ⟨TAG_INT32 :: beBytes n 4, rfl, by simp [beBytes_length],
                    validBytes_cons (by decide) (beBytes_valid n 4), ?_⟩
            have hr : InSignedRange (8 * 4) n := by
              unfold InSignedRange
              have h31 : 2 ^ (8 * 4 - 1) = 2147483648 := by decide
              rw [h31]; unfold I32_MIN at hneg4; omega
            have hdec := mpDecodeInt_sint_embedded pre suf TAG_INT32 4 n
              (by decide) (by decide) (by decide) (by decide) (by decide) hr
            simpa [beBytes_length] using hdec
          · -- `int64` (`0xD3`)
            simp only [hneg4, hmin, ↓reduceIte]
            refine ⟨TAG_INT64 :: beBytes n 8, rfl, by simp [beBytes_length],
                    validBytes_cons (by decide) (beBytes_valid n 8), ?_⟩
            have hr : InSignedRange (8 * 8) n := by
              unfold InSignedRange
              have h63 : 2 ^ (8 * 8 - 1) = TWO_63 := rfl
              rw [h63]
              unfold I64_MIN at hmin
              have hpos := pow2_pos 63
              unfold TWO_63 at hpos ⊢
              omega
            have hdec := mpDecodeInt_sint_embedded pre suf TAG_INT64 8 n
              (by decide) (by decide) (by decide) (by decide) (by decide) hr
            simpa [beBytes_length] using hdec

/-- **Main Theorem 5 (Canonical MessagePack Exact Round-Trip Across Entire Signed 64-Bit Domain)**:
    for EVERY `x ∈ [-2^63, 2^63 - 1]`, `mpEncodeInt x` followed by `mpDecodeIntExact` recovers `x`! -/
theorem z12_canonical_mp_roundtrip_signed64 (x : Int) (hmin : I64_MIN ≤ x) (hmax : x ≤ I64_MAX) :
    ∃ bs, mpEncodeInt x = .ok bs ∧ mpDecodeIntExact bs = .ok x := by
  have hu64 : x ≤ U64_MAX := by
    unfold I64_MAX U64_MAX at *; have h := two64_eq_two_mul_two63; omega
  obtain ⟨bs, henc, _, _, hdec⟩ := z12_canonical_mp_roundtrip_embedded [] [] x hmin hu64
  refine ⟨bs, henc, ?_⟩
  unfold mpDecodeIntExact mpDecodeIntExactWith
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hdec
  unfold mpDecodeInt at hdec
  rw [hdec]
  simp

/-- **Main Theorem 6 (Canonical MessagePack Exact Round-Trip Over Full `[-2^63, 2^64 - 1]`)**. -/
theorem z12_canonical_mp_roundtrip_full_domain (x : Int) (hmin : I64_MIN ≤ x) (hmax : x ≤ U64_MAX) :
    ∃ bs, mpEncodeInt x = .ok bs ∧ mpDecodeIntExact bs = .ok x := by
  obtain ⟨bs, henc, _, _, hdec⟩ := z12_canonical_mp_roundtrip_embedded [] [] x hmin hmax
  refine ⟨bs, henc, ?_⟩
  unfold mpDecodeIntExact mpDecodeIntExactWith
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hdec
  unfold mpDecodeInt at hdec
  rw [hdec]
  simp

/-- **Fail-Closed Out-of-Range Rejection**: `mpEncodeInt` rejects every integer outside
    `[-2^63, 2^64 - 1]` with `.unsupportedValue`. -/
theorem z12_canonical_mp_rejects_out_of_range (x : Int) (h : x < I64_MIN ∨ x > U64_MAX) :
    mpEncodeInt x = .unsupportedValue := by
  unfold mpEncodeInt
  cases h with
  | inl hlo =>
    have h1 : ¬ (x ≥ 0) := by unfold I64_MIN at hlo; have := pow2_pos 63; unfold TWO_63 at hlo; omega
    have h2 : ¬ (x ≥ NEG_FIX_MIN) := by unfold I64_MIN NEG_FIX_MIN at *; have := two63_val; omega
    have h3 : ¬ (x ≥ I8_MIN) := by unfold I64_MIN I8_MIN at *; have := two63_val; omega
    have h4 : ¬ (x ≥ I16_MIN) := by unfold I64_MIN I16_MIN at *; have := two63_val; omega
    have h5 : ¬ (x ≥ I32_MIN) := by unfold I64_MIN I32_MIN at *; have := two63_val; omega
    have h6 : ¬ (x ≥ I64_MIN) := by omega
    simp [h1, h2, h3, h4, h5, h6]
  | inr hhi =>
    have h1 : x ≥ 0 := by unfold U64_MAX at hhi; have := two64_val; omega
    have h2 : ¬ (x ≤ POS_FIX_MAX) := by unfold U64_MAX POS_FIX_MAX at *; have := two64_val; omega
    have h3 : ¬ (x ≤ U8_MAX) := by unfold U64_MAX U8_MAX at *; have := two64_val; omega
    have h4 : ¬ (x ≤ U16_MAX) := by unfold U64_MAX U16_MAX at *; have := two64_val; omega
    have h5 : ¬ (x ≤ U32_MAX) := by unfold U64_MAX U32_MAX at *; have := two64_val; omega
    have h6 : ¬ (x ≤ U64_MAX) := by omega
    simp [h1, h2, h3, h4, h5, h6]

/-- **Fail-Closed `0xD3` Truncation Theorem**: any buffer with `0xD3` at `pos` and fewer than
    `9` remaining bytes (`pos + 9 > buf.length`) fails closed with `.err (.truncated pos)`. -/
theorem z12_d3_truncation_fail_closed (buf : List Nat) (pos : Nat)
    (hpos : pos < buf.length) (htag : bAt buf pos = TAG_INT64) (htrunc : pos + 9 > buf.length) :
    decodeInt64D3 buf pos = .err (.truncated pos) ∧
    mpDecodeInt buf pos = .err (.truncated pos) := by
  have hnot_ge : ¬ (pos ≥ buf.length) := by omega
  have hw : (pow2Z12 ((TAG_INT64 - 0xD0 : Nat) : Int)).toNat = 8 := by decide
  have htr' : pos + 1 + 8 > buf.length := by omega
  constructor
  · unfold decodeInt64D3 decodeInt64D3With
    simp only [hnot_ge, ↓reduceIte]
    simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte, hw]
    simp only [htr', ↓reduceIte]
  · unfold mpDecodeInt mpDecodeIntWith
    have hc1 : ¬ (TAG_INT64 ≤ 0x7F) := by decide
    have hc2 : ¬ (TAG_INT64 ≥ 0xE0 ∧ TAG_INT64 ≤ 0xFF) := by decide
    have hc3 : ¬ (TAG_INT64 ≥ TAG_UINT8 ∧ TAG_INT64 ≤ TAG_UINT64) := by decide
    have hc4 : TAG_INT64 ≥ TAG_INT8 ∧ TAG_INT64 ≤ TAG_INT64 := by decide
    have hw' : (pow2Z12 ((TAG_INT64 - TAG_INT8 : Nat) : Int)).toNat = 8 := by decide
    simp only [hnot_ge, ↓reduceIte]
    simp only [htag]
    simp only [hc1, hc2, hc3, hc4, and_self, ↓reduceIte]
    simp only [hw']
    simp only [htr', ↓reduceIte]

/-- **Stream Framing Round-Trip Theorem**: any list of integers in `[-2^63, 2^63 - 1]`
    encoded back-to-back via `mpEncodeIntStream` decodes identically via `mpDecodeIntStream`! -/
private theorem mpDecodeIntStreamAux_append (pre : List Nat) (xs : List Int) (bs : List Nat)
    (hxs : ∀ x ∈ xs, I64_MIN ≤ x ∧ x ≤ U64_MAX)
    (henc : mpEncodeIntStream xs = .ok bs)
    (fuel : Nat) (hfuel : bs.length ≤ fuel) :
    mpDecodeIntStreamAux pow2Z12 (pre ++ bs) fuel pre.length = .ok xs := by
  induction xs generalizing pre bs fuel with
  | nil =>
    unfold mpEncodeIntStream at henc
    cases henc
    cases fuel with
    | zero => simp [mpDecodeIntStreamAux]
    | succ f => simp [mpDecodeIntStreamAux]
  | cons x rest ih =>
    unfold mpEncodeIntStream at henc
    have hx_bounds := hxs x (List.mem_cons_self ..)
    have hrest_bounds : ∀ y ∈ rest, I64_MIN ≤ y ∧ y ≤ U64_MAX :=
      fun y hy => hxs y (List.mem_cons_of_mem x hy)
    obtain ⟨bx, henc_x, hbx_pos, _, _⟩ :=
      z12_canonical_mp_roundtrip_embedded pre [] x hx_bounds.1 hx_bounds.2
    rw [henc_x] at henc
    cases hrest_enc : mpEncodeIntStream rest with
    | unsupportedValue =>
      rw [hrest_enc] at henc; cases henc
    | ok brest =>
      rw [hrest_enc] at henc
      cases henc
      cases fuel with
      | zero =>
        simp only [List.length_append] at hfuel
        omega
      | succ f =>
        unfold mpDecodeIntStreamAux
        have hne_end : ¬ (pre.length = (pre ++ (bx ++ brest)).length) := by
          simp only [List.length_append]; omega
        simp only [hne_end, ↓reduceIte]
        obtain ⟨bx', henc_x', _, _, hdec_x_full⟩ :=
          z12_canonical_mp_roundtrip_embedded pre brest x hx_bounds.1 hx_bounds.2
        rw [henc_x] at henc_x'
        cases henc_x'
        have hbuf_assoc : pre ++ (bx ++ brest) = pre ++ bx ++ brest := by
          simp [List.append_assoc]
        rw [hbuf_assoc]
        unfold mpDecodeInt at hdec_x_full
        rw [hdec_x_full]
        simp only
        have hstep_ok : pre.length + bx.length > pre.length ∧
                        pre.length + bx.length ≤ (pre ++ bx ++ brest).length := by
          simp only [List.length_append]; omega
        simp only [hstep_ok, and_self, ↓reduceIte]
        have hpre_len : pre.length + bx.length = (pre ++ bx).length := by simp
        rw [hpre_len]
        have hfuel' : brest.length ≤ f := by
          simp only [List.length_append] at hfuel; omega
        rw [ih (pre ++ bx) brest hrest_bounds hrest_enc f hfuel']

theorem z12_canonical_stream_roundtrip (xs : List Int)
    (hxs : ∀ x ∈ xs, I64_MIN ≤ x ∧ x ≤ I64_MAX) :
    ∃ bs, mpEncodeIntStream xs = .ok bs ∧ mpDecodeIntStream bs = .ok xs := by
  have hxs_u64 : ∀ x ∈ xs, I64_MIN ≤ x ∧ x ≤ U64_MAX := by
    intro x hx
    have ⟨hlo, hhi⟩ := hxs x hx
    refine ⟨hlo, ?_⟩
    unfold I64_MAX U64_MAX at *; have := two64_eq_two_mul_two63; omega
  have hex : ∃ bs, mpEncodeIntStream xs = .ok bs := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x rest ih =>
      have hx := hxs_u64 x (List.mem_cons_self ..)
      obtain ⟨bx, hbx, _, _, _⟩ := z12_canonical_mp_roundtrip_embedded [] [] x hx.1 hx.2
      obtain ⟨br, hbr⟩ := ih
        (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        (fun y hy => hxs_u64 y (List.mem_cons_of_mem x hy))
      refine ⟨bx ++ br, ?_⟩
      simp [mpEncodeIntStream, hbx, hbr]
  obtain ⟨bs, henc⟩ := hex
  refine ⟨bs, henc, ?_⟩
  unfold mpDecodeIntStream
  have h := mpDecodeIntStreamAux_append [] xs bs hxs_u64 henc bs.length (Nat.le_refl _)
  simpa using h

/-! ============================================================================
    PART 6: CONCRETE POSITIVE VECTORS & ADVERSARIAL NEGATIVE CONTROLS
    ============================================================================ -/

/-- **Positive Vector 1 (`INT64_MIN`)**:
    `-9223372036854775808` encodes canonically and directly to
    `[0xD3, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]` and decodes back cleanly. -/
theorem pos_vec_i64_min :
    let want : List Nat := [0xD3, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    encodeInt64D3 I64_MIN = .ok want ∧
    mpEncodeInt I64_MIN = .ok want ∧
    decodeInt64D3 want 0 = .ok I64_MIN 9 ∧
    mpDecodeIntExact want = .ok I64_MIN := by
  decide

/-- **Positive Vector 2 (`INT64_MAX`)**:
    `9223372036854775807` in `0xD3` encodes to
    `[0xD3, 0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]` and decodes back cleanly,
    and canonical `0xCF` encoding also round-trips cleanly. -/
theorem pos_vec_i64_max :
    let wantD3 : List Nat := [0xD3, 0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
    let wantCF : List Nat := [0xCF, 0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
    encodeInt64D3 I64_MAX = .ok wantD3 ∧
    decodeInt64D3 wantD3 0 = .ok I64_MAX 9 ∧
    mpDecodeIntExact wantD3 = .ok I64_MAX ∧
    mpEncodeInt I64_MAX = .ok wantCF ∧
    mpDecodeIntExact wantCF = .ok I64_MAX := by
  decide

/-- **Positive Vector 3 (`INT32_MIN - 1 = -2147483649`)**:
    Exact threshold where canonical `enc_int` switches from `0xD2` (`int32`) to `0xD3` (`int64`)
    (matches `zed/lib/codec/tests/msgpack_tests.zed:126`). -/
theorem pos_vec_i32_min_minus_1 :
    let v : Int := -2147483649
    let want : List Nat := [0xD3, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0xFF, 0xFF, 0xFF]
    encodeInt64D3 v = .ok want ∧
    mpEncodeInt v = .ok want ∧
    decodeInt64D3 want 0 = .ok v 9 ∧
    mpDecodeIntExact want = .ok v := by
  decide

/-- **Positive Vector 4 (Non-canonical `-5` and `-1` in `0xD3`)**:
    Matches `zed/lib/codec/tests/msgpack_tests.zed:134` (`[0xD3, 0xFF, ..., 0xFB] -> -5`). -/
theorem pos_vec_noncanonical_neg_d3 :
    let wireNeg5 : List Nat := [0xD3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFB]
    let wireNeg1 : List Nat := [0xD3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
    encodeInt64D3 (-5) = .ok wireNeg5 ∧
    mpDecodeIntExact wireNeg5 = .ok (-5) ∧
    encodeInt64D3 (-1) = .ok wireNeg1 ∧
    mpDecodeIntExact wireNeg1 = .ok (-1) := by
  decide

/-- **Positive Vector 5 (`0` and `+1` in `0xD3`)**:
    Both `0` and `+1` round-trip through `0xD3` cleanly under Z12 `pow2Z12`. -/
theorem pos_vec_zero_and_one_d3 :
    let wire0 : List Nat := [0xD3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    let wire1 : List Nat := [0xD3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]
    encodeInt64D3 0 = .ok wire0 ∧
    mpDecodeIntExact wire0 = .ok 0 ∧
    encodeInt64D3 1 = .ok wire1 ∧
    mpDecodeIntExact wire1 = .ok 1 := by
  decide

/-- **Positive Vector 6 (All Signed Width Boundaries `0xD0`/`0xD1`/`0xD2`/`0xD3` + `U64_MAX`)**. -/
theorem pos_vec_all_width_boundaries :
    mpDecodeIntExact [0xD0, 0x80] = .ok (-128) ∧
    mpDecodeIntExact [0xD0, 0x7F] = .ok 127 ∧
    mpDecodeIntExact [0xD1, 0x80, 0x00] = .ok (-32768) ∧
    mpDecodeIntExact [0xD1, 0x7F, 0xFF] = .ok 32767 ∧
    mpDecodeIntExact [0xD2, 0x80, 0x00, 0x00, 0x00] = .ok (-2147483648) ∧
    mpDecodeIntExact [0xD2, 0x7F, 0xFF, 0xFF, 0xFF] = .ok 2147483647 ∧
    mpDecodeIntExact [0xCF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] = .ok U64_MAX := by
  decide

/-- **Positive Vector 7 (Multi-Value Stream Mixing All Widths Including `INT64_MIN` & `INT64_MAX`)**. -/
theorem pos_vec_mixed_stream :
    let xs : List Int := [I64_MIN, -2147483649, -2147483648, -32769, -129, -32, -1, 0, 127, 255, I64_MAX]
    ∃ bs, mpEncodeIntStream xs = .ok bs ∧ mpDecodeIntStream bs = .ok xs :=
  z12_canonical_stream_roundtrip
    [I64_MIN, -2147483649, -2147483648, -32769, -129, -32, -1, 0, 127, 255, I64_MAX]
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-! --- ADVERSARIAL NEGATIVE-CONTROL COUNTEREXAMPLES --- -/

/-- **Negative Control 1 (`neg_buggy62_corrupts_i64_min`)**:
    Under the pre-Z12 `pow2` capped at `int[0..=62]`, decoding `INT64_MIN` (`0xD3 80 00...00`)
    yields `+9223372036854775806` (`2^63 - 2`) instead of `-9223372036854775808`! -/
theorem neg_buggy62_corrupts_i64_min :
    let wire : List Nat := [0xD3, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    decodeInt64D3Buggy62 wire 0 = .ok 9223372036854775806 9 ∧
    mpDecodeIntExactBuggy62 wire = .ok 9223372036854775806 ∧
    mpDecodeIntExactBuggy62 wire ≠ .ok I64_MIN := by
  decide

/-- **Negative Control 2 (`neg_buggy62_corrupts_i32_min_minus_1`)**:
    Under `pow2Buggy62`, canonical encoding of `-2147483649` (`INT32_MIN - 1`) decodes to
    `18446744071562067965` (far above `I64_MAX`) instead of `-2147483649`! -/
theorem neg_buggy62_corrupts_i32_min_minus_1 :
    let wire : List Nat := [0xD3, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0xFF, 0xFF, 0xFF]
    mpEncodeInt (-2147483649) = .ok wire ∧
    mpDecodeIntExactBuggy62 wire = .ok 18446744071562067965 ∧
    mpDecodeIntExactBuggy62 wire ≠ .ok (-2147483649) := by
  decide

/-- **Negative Control 3 (`neg_buggy62_corrupts_neg_five_d3`)**:
    Under `pow2Buggy62`, `[0xD3, 0xFF, ..., 0xFB]` (`-5`) decodes to
    `18446744073709551609` instead of `-5`! -/
theorem neg_buggy62_corrupts_neg_five_d3 :
    let wire : List Nat := [0xD3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFB]
    mpDecodeIntExactBuggy62 wire = .ok 18446744073709551609 ∧
    mpDecodeIntExactBuggy62 wire ≠ .ok (-5) := by
  decide

/-- **Negative Control 4 (`neg_buggy62_corrupts_positive_one_d3`)**:
    Under `pow2Buggy62`, even positive `+1` encoded as `0xD3` is corrupted to `-1` (`1 - 2`)! -/
theorem neg_buggy62_corrupts_positive_one_d3 :
    let wire : List Nat := [0xD3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]
    decodeInt64D3Buggy62 wire 0 = .ok (-1) 9 ∧
    mpDecodeIntExactBuggy62 wire = .ok (-1) ∧
    mpDecodeIntExactBuggy62 wire ≠ .ok 1 := by
  decide

/-- **Negative Control 5 (`neg_buggy62_corrupts_i64_max_d3`)**:
    Under `pow2Buggy62`, `INT64_MAX` encoded as `0xD3` is corrupted to `INT64_MAX - 2`! -/
theorem neg_buggy62_corrupts_i64_max_d3 :
    let wire : List Nat := [0xD3, 0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
    decodeInt64D3Buggy62 wire 0 = .ok (I64_MAX - 2) 9 ∧
    mpDecodeIntExactBuggy62 wire ≠ .ok I64_MAX := by
  decide

/-- **Negative Control 6 (`neg_buggy62_universal_corruption_all_nonzero`)**:
    UNIVERSAL negative theorem: under `pow2Buggy62` (domain `int[0..=62]`), EVERY non-zero
    integer `x ∈ [-2^63, 2^63 - 1]` (`2^64 - 1` out of `2^64` values!) fails `0xD3` round-trip!
    Specifically, `decodeInt64D3Buggy62` returns `(x mod 2^64) - 2 ≠ x` for every `x ≠ 0`. -/
theorem neg_buggy62_universal_corruption_all_nonzero (x : Int)
    (hmin : I64_MIN ≤ x) (hmax : x ≤ I64_MAX) (hnz : x ≠ 0) :
    decodeInt64D3Buggy62 (TAG_INT64 :: beBytes x 8) 0 ≠ .ok x 9 := by
  unfold decodeInt64D3Buggy62 decodeInt64D3With
  have hblen : (beBytes x 8).length = 8 := beBytes_length x 8
  have hlen9 : (TAG_INT64 :: beBytes x 8).length = 9 := by simp [hblen]
  have hb0 : bAt (TAG_INT64 :: beBytes x 8) 0 = TAG_INT64 := rfl
  have hw : (pow2Buggy62 ((TAG_INT64 - 0xD0 : Nat) : Int)).toNat = 8 := by decide
  have h1 : ¬ (0 ≥ (TAG_INT64 :: beBytes x 8).length) := by omega
  have h2 : ¬ (0 + 1 + 8 > (TAG_INT64 :: beBytes x 8).length) := by omega
  simp only [h1, ↓reduceIte]
  simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, hw, h2]
  have hread : readBeU (TAG_INT64 :: beBytes x 8) 1 8 = readBeU (beBytes x 8) 0 8 := by
    have h := readBeU_append_middle [TAG_INT64] (beBytes x 8) []
    simpa [hblen] using h
  rw [hread, readBeU_beBytes_mod x 8]
  have h63 : ((8 * 8 - 1 : Nat) : Int) = 63 := by decide
  rw [h63, pow2Buggy62_63_collapses_to_one]
  unfold twosCompSignExtend shlByOne
  intro heq
  injection heq with hval _
  let u : Nat := (x % ((2 ^ (8 * 8) : Nat) : Int)).toNat
  have hpow64 : 2 ^ (8 * 8) = TWO_64 := rfl
  have hu_pos : 1 ≤ u := by
    change 1 ≤ (x % ((2 ^ (8 * 8) : Nat) : Int)).toNat
    rw [hpow64]
    by_cases hpos : 0 < x
    · have hmod : x % (TWO_64 : Int) = x := by
        apply Int.emod_eq_of_lt (by omega)
        unfold I64_MAX at hmax; have := two64_eq_two_mul_two63; omega
      rw [hmod]; omega
    · have hneg : x < 0 := by omega
      have hmod : x % (TWO_64 : Int) = x + (TWO_64 : Int) := by
        rw [← Int.add_emod_right]
        apply Int.emod_eq_of_lt
        · unfold I64_MIN at hmin; have := two64_eq_two_mul_two63; omega
        · omega
      rw [hmod]
      unfold I64_MIN at hmin; have := two63_val; have := two64_val; omega
  have hge1 : (u : Int) ≥ 1 := by omega
  change (if (u : Int) ≥ 1 then (u : Int) - 2 * 1 else (u : Int)) = x at hval
  simp only [hge1, ↓reduceIte] at hval
  by_cases hpos : 0 < x
  · have hmod : x % ((2 ^ (8 * 8) : Nat) : Int) = x := by
      rw [hpow64]
      apply Int.emod_eq_of_lt (by omega)
      unfold I64_MAX at hmax; have := two64_eq_two_mul_two63; omega
    have hu_eq : (u : Int) = x := by
      change ((x % ((2 ^ (8 * 8) : Nat) : Int)).toNat : Int) = x
      rw [hmod]; omega
    omega
  · have hneg : x < 0 := by omega
    have hmod : x % ((2 ^ (8 * 8) : Nat) : Int) = x + (TWO_64 : Int) := by
      rw [hpow64, ← Int.add_emod_right]
      apply Int.emod_eq_of_lt
      · unfold I64_MIN at hmin; have := two64_eq_two_mul_two63; omega
      · omega
    have hu_eq : (u : Int) = x + (TWO_64 : Int) := by
      change ((x % ((2 ^ (8 * 8) : Nat) : Int)).toNat : Int) = x + (TWO_64 : Int)
      rw [hmod]
      unfold I64_MIN at hmin; have := two64_eq_two_mul_two63; omega
    have := two64_val
    omega

/-- **Negative Control 7 (`neg_buggy62_violates_i64_max_bound`)**:
    Under `pow2Buggy62`, decoding `-1` in `0xD3` produces `2^64 - 3 > I64_MAX`, violating the
    signed 64-bit output bound. -/
theorem neg_buggy62_violates_i64_max_bound :
    let wire : List Nat := [0xD3, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
    ∃ bad, mpDecodeIntExactBuggy62 wire = .ok bad ∧ bad > I64_MAX := by
  refine ⟨18446744073709551613, by decide, by decide⟩

/-- **Negative Control 8 (`neg_d3_truncated_rejected`)**:
    Truncated `0xD3` frame `[0xD3, 0x00, 0x01]` (from `cbor_msgpack_tests.zed:331` and
    `msgpack_tests.zed:347`) fails closed with `.err (.truncated 0)`. -/
theorem neg_d3_truncated_rejected :
    decodeInt64D3 [0xD3, 0x00, 0x01] 0 = .err (.truncated 0) ∧
    mpDecodeIntExact [0xD3, 0x00, 0x01] = .err (.truncated 0) := by
  decide

/-- **Negative Control 9 (`neg_d3_trailing_byte_rejected`)**:
    Valid 9-byte `0xD3` frame followed by 1 trailing byte fails closed with `.err (.trailingBytes 9)`. -/
theorem neg_d3_trailing_byte_rejected :
    mpDecodeIntExact [0xD3, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] =
      .err (.trailingBytes 9) := by
  decide

/-- **Negative Control 10 (`neg_out_of_range_i64_min_minus_1_rejected`)**:
    `I64_MIN - 1` (`-2^63 - 1`) is strictly below signed 64-bit range and fails closed with
    `.unsupportedValue` under both `encodeInt64D3` and `mpEncodeInt`. -/
theorem neg_out_of_range_i64_min_minus_1_rejected :
    encodeInt64D3 (I64_MIN - 1) = .unsupportedValue ∧
    mpEncodeInt (I64_MIN - 1) = .unsupportedValue ∧
    encodeInt64D3 (I64_MAX + 1) = .unsupportedValue ∧
    mpEncodeInt (U64_MAX + 1) = .unsupportedValue := by
  decide

/-- **Negative Control 11 (`neg_never_used_0xC1_malformed`)**:
    Reserved MessagePack byte `0xC1` fails closed with `.err (.malformed 0)`. -/
theorem neg_never_used_0xC1_malformed :
    mpDecodeIntExact [0xC1] = .err (.malformed 0) ∧
    decodeInt64D3 [0xC1, 0, 0, 0, 0, 0, 0, 0, 0] 0 = .err (.malformed 0) := by
  decide

/-! ============================================================================
    PART 7: UNIFIED MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Unified Master Theorem (`master_z12_msgpack_int64_sign_bound_sound`)**:
    Certifies the complete Z12 MessagePack `0xD3` (`int64`) sign-bound soundness guarantee:
    1. `pow2Z12 63 = 2^63` and `shlByOne (pow2Z12 63) = 2^64` (exact domain `int[0..=63]`).
    2. Direct `0xD3` round-trip `decodeInt64D3 (encodeInt64D3 x) = x` and
       `mpDecodeIntExact (encodeInt64D3 x) = .ok x` across ALL `x ∈ [-2^63, 2^63 - 1]`.
    3. Exact 9-byte `0xD3` wire bijection on all valid 8-byte payloads.
    4. Full canonical MessagePack integer round-trip across ALL `x ∈ [-2^63, 2^63 - 1]`
       (and full `[-2^63, 2^64 - 1]`).
    5. Stream framing round-trip over arbitrary lists of signed 64-bit integers.
    6. Fail-closed truncation on short `0xD3` frames.
    7. Universal negative-control separation: pre-Z12 `pow2Buggy62` corrupts every non-zero `x`. -/
theorem master_z12_msgpack_int64_sign_bound_sound :
    (pow2Z12 63 = (TWO_63 : Int) ∧ shlByOne (pow2Z12 63) = (TWO_64 : Int)) ∧
    (∀ x : Int, I64_MIN ≤ x → x ≤ I64_MAX →
      ∃ bs, encodeInt64D3 x = .ok bs ∧
            bs.length = 9 ∧
            ValidBytes bs ∧
            decodeInt64D3 bs 0 = .ok x 9 ∧
            mpDecodeInt bs 0 = .ok x 9 ∧
            mpDecodeIntExact bs = .ok x) ∧
    (∀ payload : List Nat, payload.length = 8 → ValidBytes payload →
      ∃ x, I64_MIN ≤ x ∧ x ≤ I64_MAX ∧
           decodeInt64D3 (TAG_INT64 :: payload) 0 = .ok x 9 ∧
           encodeInt64D3 x = .ok (TAG_INT64 :: payload)) ∧
    (∀ x : Int, I64_MIN ≤ x → x ≤ I64_MAX →
      ∃ bs, mpEncodeInt x = .ok bs ∧ mpDecodeIntExact bs = .ok x) ∧
    (∀ xs : List Int, (∀ x ∈ xs, I64_MIN ≤ x ∧ x ≤ I64_MAX) →
      ∃ bs, mpEncodeIntStream xs = .ok bs ∧ mpDecodeIntStream bs = .ok xs) ∧
    (∀ buf pos, pos < buf.length → bAt buf pos = TAG_INT64 → pos + 9 > buf.length →
      decodeInt64D3 buf pos = .err (.truncated pos) ∧
      mpDecodeInt buf pos = .err (.truncated pos)) ∧
    (∀ x : Int, I64_MIN ≤ x → x ≤ I64_MAX → x ≠ 0 →
      decodeInt64D3Buggy62 (TAG_INT64 :: beBytes x 8) 0 ≠ .ok x 9) := by
  exact ⟨⟨pow2Z12_63_exact, shlByOne_pow2Z12_63_exact⟩,
         z12_int64_d3_roundtrip_all,
         z12_int64_d3_byte_bijection,
         z12_canonical_mp_roundtrip_signed64,
         z12_canonical_stream_roundtrip,
         z12_d3_truncation_fail_closed,
         neg_buggy62_universal_corruption_all_nonzero⟩

/-! ============================================================================
    PART 8: ZERO-TRUST KERNEL VERIFICATION (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pow2Z12_63_exact
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.shlByOne_pow2Z12_63_exact
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.beBytes_eq_beBytesLoop
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.readBeU_beBytes_mod
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.beBytes_readBeU_inv
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.twosCompSignExtend_roundtrip
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.twosCompSignExtend_in_range
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.twosCompSignExtend_mod_inv
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.int64_beBytes_twosComp_roundtrip
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.int64_sign_classification
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.int64_msb_iff_ge_two63
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_int64_d3_roundtrip_embedded
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_int64_d3_roundtrip_all
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_int64_d3_byte_bijection
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_int64_d3_encode_injective
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_canonical_mp_roundtrip_embedded
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_canonical_mp_roundtrip_signed64
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_canonical_mp_roundtrip_full_domain
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_canonical_mp_rejects_out_of_range
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_d3_truncation_fail_closed
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.z12_canonical_stream_roundtrip
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_i64_min
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_i64_max
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_i32_min_minus_1
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_noncanonical_neg_d3
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_zero_and_one_d3
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_all_width_boundaries
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.pos_vec_mixed_stream
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_corrupts_i64_min
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_corrupts_i32_min_minus_1
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_corrupts_neg_five_d3
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_corrupts_positive_one_d3
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_corrupts_i64_max_d3
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_universal_corruption_all_nonzero
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_buggy62_violates_i64_max_bound
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_d3_truncated_rejected
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_d3_trailing_byte_rejected
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_out_of_range_i64_min_minus_1_rejected
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.neg_never_used_0xC1_malformed
#print axioms ZedVerify.CodecZ12MsgpackInt64SignBoundSound.master_z12_msgpack_int64_sign_bound_sound

end ZedVerify.CodecZ12MsgpackInt64SignBoundSound
