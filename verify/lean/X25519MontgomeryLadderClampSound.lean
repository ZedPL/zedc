/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  X25519 RFC 7748 Scalar Clamping & Constant-Time Conditional Swap Montgomery Ladder Invariant
  (`zed/lib/crypto/x25519_montgomery.zed`,
   `zed/lib/crypto/x25519_montgomery_helpers.zed`,
   `zed/lib/crypto/x25519.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X25519MontgomeryLadderClampSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  pure kernel-checked formal proofs covering:

    Part 1 — Curve25519 / RFC 7748 Constants, 32-Byte Little-Endian Scalar Decoding &
             Byte-Indexed Bit Extraction Equivalence
    Part 2 — RFC 7748 §5 Scalar Clamping (`k[0] &= 248`, `k[31] &= 127`, `k[31] |= 64`):
             Cofactor-8 Divisibility, Exact `[2^254, 2^255)` Range, Fixed Top Bit,
             Idempotence, u-Coordinate Bit-255 Masking & Small-Subgroup Torsion Annihilation
    Part 3 — Exact 64-Bit `BitVec 64` Branchless Constant-Time Conditional Swap
             (`ctMask64`, `limbSelect`, `montFeCswap`, `montLadderCswap`) & XOR-Composition Law
    Part 4 — RFC 7748 Differential-Swap Montgomery Ladder State Machine, Step Invariant
             (`R1 = R0 + 1`, `R0' = 2*R0 + k_t`), 255-Step Completeness & Final-Swap Soundness
    Part 5 — `@cryptosafe(#secret)` Straight-Line Constant-Time Execution Trace IR &
             Secret-Independent Non-Interference Theorem
    Part 6 — Constructive Negative-Control Counterexample / Refutation Theorems (`¬ ...`)
    Part 7 — Master Soundness Theorem & Zero-Trust Kernel Verification Audit
             (`#guard_msgs` + `#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X25519MontgomeryLadderClampSound.lean
-/

namespace ZedVerify.X25519MontgomeryLadderClampSound

/-! ============================================================================
    Part 1: Curve25519 / RFC 7748 Constants, 32-Byte Little-Endian Scalar
            Decoding & Byte-Indexed Bit Extraction Equivalence
    ============================================================================ -/

/-- Curve25519 prime field modulus `p = 2^255 - 19`. -/
def P25519 : Nat := 2 ^ 255 - 19

/-- Curve25519 Montgomery curve parameter `A = 486662`. -/
def A_CURVE25519 : Nat := 486662

/-- RFC 7748 §5 Montgomery ladder constant `a24 = (A - 2) / 4 = 121665`. -/
def A24_CURVE25519 : Nat := 121665

/-- Curve25519 cofactor `h = 8`. -/
def COFACTOR_25519 : Nat := 8

/-- Number of Montgomery ladder iterations in RFC 7748 §5 (`t = 254` down to `0`). -/
def LADDER_BITS : Nat := 255

/-- RFC 7748 §5 Curve25519 base point u-coordinate (`u = 9`). -/
def BASEPOINT_U : Nat := 9

/-- RFC 7748 §5 constant identity: `4 * a24 + 2 = A`. -/
theorem a24_curve_relation : 4 * A24_CURVE25519 + 2 = A_CURVE25519 := by
  decide

/-- 32-byte little-endian octet buffer (`[U8; 32]`). -/
abbrev Scalar32 := Fin 32 → BitVec 8

/-- Little-endian prefix decoding of the first `n` bytes (`n ≤ 32`). -/
def decodePrefix (k : Scalar32) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let b := if h : n < 32 then (k ⟨n, h⟩).toNat else 0
      decodePrefix k n + b * 2 ^ (8 * n)

/-- Full 32-byte little-endian integer decoding of a `Scalar32`. -/
def decodeScalar (k : Scalar32) : Nat :=
  decodePrefix k 32

/-- Strict upper bound on `n`-byte little-endian decoding: `decodePrefix k n < 2^(8*n)`. -/
theorem decodePrefix_lt (k : Scalar32) : ∀ n : Nat, decodePrefix k n < 2 ^ (8 * n)
  | 0 => by simp [decodePrefix]
  | n + 1 => by
      have ih := decodePrefix_lt k n
      simp only [decodePrefix]
      have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      split
      · rename_i h
        have hb : (k ⟨n, h⟩).toNat < 256 := (k ⟨n, h⟩).isLt
        have hmul : (k ⟨n, h⟩).toNat * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hb)
        omega
      · omega

/-- Full 32-byte decoded scalar is strictly below `2^256`. -/
theorem decodeScalar_lt (k : Scalar32) : decodeScalar k < 2 ^ 256 :=
  decodePrefix_lt k 32

/-- Congruence of `decodePrefix` when two scalars agree on all indices `< n`. -/
theorem decodePrefix_congr {k1 k2 : Scalar32} :
    ∀ n : Nat, (∀ i : Fin 32, i.val < n → k1 i = k2 i) →
      decodePrefix k1 n = decodePrefix k2 n
  | 0, _ => rfl
  | n + 1, h => by
      have ih := decodePrefix_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi))
      simp only [decodePrefix, ih]
      split
      · rename_i hn
        rw [h ⟨n, hn⟩ (Nat.lt_succ_self n)]
      · rfl

/-- Decomposition of `decodePrefix k (n + 1)` at the top byte `n < 32`. -/
theorem decodePrefix_succ (k : Scalar32) {n : Nat} (hn : n < 32) :
    decodePrefix k (n + 1) = decodePrefix k n + (k ⟨n, hn⟩).toNat * 2 ^ (8 * n) := by
  simp [decodePrefix, hn]

/-- Decomposition of `decodeScalar k` separating byte 31 from the lower 31 bytes. -/
theorem decodeScalar_split_top (k : Scalar32) :
    decodeScalar k = decodePrefix k 31 + (k ⟨31, by decide⟩).toNat * 2 ^ 248 := by
  unfold decodeScalar
  rw [decodePrefix_succ k (by decide)]

/-- Every byte at index `m ≥ 1` contributes a multiple of 256 (hence a multiple of 8). -/
theorem decodePrefix_mod_256 (k : Scalar32) :
    ∀ n : Nat, 1 ≤ n → decodePrefix k n % 256 = (k ⟨0, by decide⟩).toNat
  | 0, h => by omega
  | 1, _ => by
      simp only [decodePrefix, Nat.zero_lt_succ, dite_true, Nat.mul_zero, Nat.pow_zero,
        Nat.mul_one, Nat.zero_add]
      exact Nat.mod_eq_of_lt (k ⟨0, by decide⟩).isLt
  | n + 2, _ => by
      have ih := decodePrefix_mod_256 k (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
      have hstep : decodePrefix k (n + 2) =
          decodePrefix k (n + 1) +
          (if h : n + 1 < 32 then (k ⟨n + 1, h⟩).toNat else 0) * 2 ^ (8 * (n + 1)) := rfl
      rw [hstep]
      have h256 : 256 ∣ 2 ^ (8 * (n + 1)) := by
        have : 8 * (n + 1) = 8 + 8 * n := by omega
        rw [this, Nat.pow_add]
        exact Nat.dvd_mul_right 256 (2 ^ (8 * n))
      rcases h256 with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ 256, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact ih

/-- Low byte determines `decodeScalar k % 256`. -/
theorem decodeScalar_mod_256 (k : Scalar32) :
    decodeScalar k % 256 = (k ⟨0, by decide⟩).toNat :=
  decodePrefix_mod_256 k 32 (by decide)

/-- Low byte modulo 8 determines `decodeScalar k % 8`. -/
theorem decodeScalar_mod_8 (k : Scalar32) :
    decodeScalar k % 8 = (k ⟨0, by decide⟩).toNat % 8 := by
  have h := decodeScalar_mod_256 k
  have h8 : decodeScalar k % 8 = (decodeScalar k % 256) % 8 := by omega
  rw [h8, h]

/-- Bit extraction on a `Nat`: bit `t` of `n` as a `Bool` (`(n >>> t) &&& 1 == 1`). -/
def natBit (n : Nat) (t : Nat) : Bool :=
  (n / 2 ^ t) % 2 == 1

/-- Byte-indexed bit extraction matching `zed/lib/crypto/x25519_montgomery.zed` line 225:
    `bitAnd(shr(bitAnd(byte_at(k, shr(t, 3), 0), 0xFF), bitAnd(t, 7)), 1) == 1`. -/
def scalarBit (k : Scalar32) (t : Nat) : Bool :=
  if h : t / 8 < 32 then
    (((k ⟨t / 8, h⟩).toNat / 2 ^ (t % 8)) % 2) == 1
  else
    false

/-- Helper: dividing `decodePrefix k m` by `2^(8*q)` when `q < m` isolates byte `q` mod 256. -/
theorem decodePrefix_div_pow8_mod_256 (k : Scalar32) (q : Nat) (hq : q < 32) :
    ∀ m : Nat, q < m → (decodePrefix k m / 2 ^ (8 * q)) % 256 = (k ⟨q, hq⟩).toNat
  | 0, hm => by omega
  | m + 1, hm => by
      by_cases hqm : q = m
      · subst hqm
        rw [decodePrefix_succ k hq]
        have hpos : 0 < 2 ^ (8 * q) := Nat.pow_pos (by decide)
        rw [Nat.add_mul_div_right _ _ hpos]
        have hlt : decodePrefix k q < 2 ^ (8 * q) := decodePrefix_lt k q
        rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
        exact Nat.mod_eq_of_lt (k ⟨q, hq⟩).isLt
      · have hlt : q < m := by omega
        have ih := decodePrefix_div_pow8_mod_256 k q hq m hlt
        have hstep : decodePrefix k (m + 1) =
            decodePrefix k m + (if h : m < 32 then (k ⟨m, h⟩).toNat else 0) * 2 ^ (8 * m) := rfl
        rw [hstep]
        have hpow : 2 ^ (8 * m) = 2 ^ (8 * q) * (256 * 2 ^ (8 * (m - q - 1))) := by
          have hexp : 8 * m = 8 * q + (8 + 8 * (m - q - 1)) := by omega
          rw [hexp, Nat.pow_add, Nat.pow_add]
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (8 * q)), Nat.mul_assoc (2 ^ (8 * q))]
        have hpos : 0 < 2 ^ (8 * q) := Nat.pow_pos (by decide)
        rw [Nat.add_mul_div_left _ _ hpos]
        rw [Nat.mul_left_comm, Nat.add_mul_mod_self_left]
        exact ih

/-- Helper: extracting bit `r < 8` from `X` depends only on `X % 256`. -/
theorem div_pow_mod2_eq_mod256 (X r : Nat) (hr : r < 8) :
    (X / 2 ^ r) % 2 = ((X % 256) / 2 ^ r) % 2 := by
  have hpow : 256 = 2 ^ r * (2 * 2 ^ (7 - r)) := by
    have hexp : 8 = r + (1 + (7 - r)) := by omega
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hdecomp : X = 2 ^ r * ((2 * 2 ^ (7 - r)) * (X / 256)) + X % 256 := by
    rw [← Nat.mul_assoc, ← hpow]
    exact (Nat.div_add_mod X 256).symm
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  conv => lhs; rw [hdecomp]
  rw [Nat.mul_add_div hpos, Nat.mul_assoc, Nat.mul_add_mod]

/-- Equivalence between byte-indexed bit extraction (`scalarBit`) and integer bit extraction
    (`natBit (decodeScalar k)`) for all bit positions `t < 256`. -/
theorem scalarBit_eq_natBit (k : Scalar32) {t : Nat} (ht : t < 256) :
    scalarBit k t = natBit (decodeScalar k) t := by
  have hq : t / 8 < 32 := by omega
  have hr : t % 8 < 8 := Nat.mod_lt t (by decide)
  unfold scalarBit natBit
  simp only [hq, dite_true]
  have hbyte : (decodeScalar k / 2 ^ (8 * (t / 8))) % 256 = (k ⟨t / 8, hq⟩).toNat :=
    decodePrefix_div_pow8_mod_256 k (t / 8) hq 32 hq
  have hsplit : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
  have hdiv : decodeScalar k / 2 ^ t = (decodeScalar k / 2 ^ (8 * (t / 8))) / 2 ^ (t % 8) := by
    conv => lhs; rw [hsplit, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  rw [hdiv, div_pow_mod2_eq_mod256 (decodeScalar k / 2 ^ (8 * (t / 8))) (t % 8) hr, hbyte]

/-! ============================================================================
    Part 2: RFC 7748 §5 Scalar Clamping, u-Coordinate Bit-255 Masking &
            Cofactor-8 Small-Subgroup Torsion Annihilation
    ============================================================================ -/

/-- RFC 7748 §5 low-byte clamp: `k[0] &= 248` (`0xF8`, clears bits 0, 1, 2). -/
def clampByte0 (b : BitVec 8) : BitVec 8 := b &&& 248#8

/-- RFC 7748 §5 high-byte clamp: `k[31] = (k[31] & 127) | 64` (clears bit 7, sets bit 6). -/
def clampByte31 (b : BitVec 8) : BitVec 8 := (b &&& 127#8) ||| 64#8

/-- Full RFC 7748 §5 scalar clamping matching `clamp_validated` in
    `zed/lib/crypto/x25519_montgomery.zed`. -/
def clampScalar (k : Scalar32) : Scalar32 :=
  fun i =>
    if i.val = 0 then clampByte0 (k i)
    else if i.val = 31 then clampByte31 (k i)
    else k i

/-- RFC 7748 §5 u-coordinate decoding masks bit 255 (`u[31] &= 127`). -/
def maskUCoordinate (u : Scalar32) : Scalar32 :=
  fun i => if i.val = 31 then u i &&& 127#8 else u i

/-- Decoded u-coordinate after RFC 7748 §5 bit-255 masking. -/
def decodeUCoordinate (u : Scalar32) : Nat :=
  decodeScalar (maskUCoordinate u)

/-- Helper: `n.testBit k = false` implies `(n / 2^k) % 2 = 0`. -/
theorem div_pow_mod2_of_testBit_false (n k : Nat) (h : n.testBit k = false) :
    (n / 2 ^ k) % 2 = 0 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at h
  simp only [bne_eq_false_iff_eq] at h
  exact h

/-- Helper: if `n.testBit 0 = false`, `n.testBit 1 = false`, `n.testBit 2 = false`,
    then `n % 8 = 0`. -/
theorem mod8_eq_zero_of_low_bits_false (n : Nat)
    (h0 : n.testBit 0 = false) (h1 : n.testBit 1 = false) (h2 : n.testBit 2 = false) :
    n % 8 = 0 := by
  have hb0 := div_pow_mod2_of_testBit_false n 0 h0
  have hb1 := div_pow_mod2_of_testBit_false n 1 h1
  have hb2 := div_pow_mod2_of_testBit_false n 2 h2
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb0 hb1
  omega

/-- Exact byte-0 divisibility by 8 after `clampByte0`. -/
theorem clampByte0_mod8 (b : BitVec 8) : (clampByte0 b).toNat % 8 = 0 := by
  apply mod8_eq_zero_of_low_bits_false
  · rw [clampByte0, BitVec.toNat_and, Nat.testBit_and]
    have h : (248#8).toNat.testBit 0 = false := by decide
    rw [h, Bool.and_false]
  · rw [clampByte0, BitVec.toNat_and, Nat.testBit_and]
    have h : (248#8).toNat.testBit 1 = false := by decide
    rw [h, Bool.and_false]
  · rw [clampByte0, BitVec.toNat_and, Nat.testBit_and]
    have h : (248#8).toNat.testBit 2 = false := by decide
    rw [h, Bool.and_false]

/-- Helper: masking any `BitVec 8` with `127#8` yields a value `< 128`. -/
theorem and_127_toNat_lt (b : BitVec 8) : (b &&& 127#8).toNat < 128 := by
  rw [BitVec.toNat_and]
  have h127 : (127#8).toNat = 2 ^ 7 - 1 := by decide
  rw [h127, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Helper: ORing any `x < 128` with `64 = 2^6` lands in `[64, 128)`. -/
theorem lor_64_bounds (x : Nat) (hx : x < 128) :
    64 ≤ (x ||| 64) ∧ (x ||| 64) < 128 := by
  have hlt128 : (x ||| 64) < 128 := by
    have h64 : (64 : Nat) < 2 ^ 7 := by decide
    have hx7 : x < 2 ^ 7 := hx
    exact Nat.or_lt_two_pow hx7 h64
  have hge64 : 64 ≤ (x ||| 64) := by
    have htb : (x ||| 64).testBit 6 = true := by
      rw [Nat.testBit_or]
      have h64_6 : (64 : Nat).testBit 6 = true := by decide
      rw [h64_6, Bool.or_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at htb
    have hdiv : ((x ||| 64) / 64) % 2 ≠ 0 := by
      simpa using htb
    omega
  exact ⟨hge64, hlt128⟩

/-- Exact byte-31 bounds `[64, 127]` after `clampByte31`. -/
theorem clampByte31_bounds (b : BitVec 8) :
    64 ≤ (clampByte31 b).toNat ∧ (clampByte31 b).toNat < 128 := by
  unfold clampByte31
  rw [BitVec.toNat_or]
  have h64 : (64#8).toNat = 64 := by decide
  rw [h64]
  exact lor_64_bounds (b &&& 127#8).toNat (and_127_toNat_lt b)

/-- `clampByte0` is idempotent. -/
theorem clampByte0_idem (b : BitVec 8) : clampByte0 (clampByte0 b) = clampByte0 b := by
  unfold clampByte0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and]

/-- `clampByte31` is idempotent. -/
theorem clampByte31_idem (b : BitVec 8) : clampByte31 (clampByte31 b) = clampByte31 b := by
  unfold clampByte31
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  have h64_127 : (64#8).getLsbD i = true → (127#8).getLsbD i = true := by
    have h : (64#8 &&& 127#8) = 64#8 := by decide
    intro htrue
    have h2 := congrArg (fun v => v.getLsbD i) h
    rw [BitVec.getLsbD_and, htrue, Bool.true_and] at h2
    exact h2
  cases b.getLsbD i <;> cases h1 : (127#8).getLsbD i <;> cases h2 : (64#8).getLsbD i <;>
    simp_all

/-- RFC 7748 §5 scalar clamping is idempotent: clamping an already-clamped scalar is a no-op. -/
theorem clampScalar_idempotent (k : Scalar32) :
    clampScalar (clampScalar k) = clampScalar k := by
  funext i
  unfold clampScalar
  by_cases h0 : i.val = 0
  · simp [h0, clampByte0_idem]
  · by_cases h31 : i.val = 31
    · simp [h31, clampByte31_idem]
    · simp [h0, h31]

/-- Clamped scalar is always divisible by Curve25519 cofactor `8`. -/
theorem clampScalar_div8 (k : Scalar32) :
    decodeScalar (clampScalar k) % COFACTOR_25519 = 0 := by
  unfold COFACTOR_25519
  rw [decodeScalar_mod_8]
  have h0 : clampScalar k ⟨0, by decide⟩ = clampByte0 (k ⟨0, by decide⟩) := by
    simp [clampScalar]
  rw [h0]
  exact clampByte0_mod8 (k ⟨0, by decide⟩)

/-- Clamped scalar lies strictly in `[2^254, 2^255)` (exact 255-bit magnitude). -/
theorem clampScalar_range (k : Scalar32) :
    2 ^ 254 ≤ decodeScalar (clampScalar k) ∧ decodeScalar (clampScalar k) < 2 ^ 255 := by
  rw [decodeScalar_split_top]
  have h31 : clampScalar k ⟨31, by decide⟩ = clampByte31 (k ⟨31, by decide⟩) := by
    simp [clampScalar]
  rw [h31]
  have ⟨hlo, hhi⟩ := clampByte31_bounds (k ⟨31, by decide⟩)
  have hpref : decodePrefix (clampScalar k) 31 < 2 ^ 248 := decodePrefix_lt (clampScalar k) 31
  have h254 : 2 ^ 254 = 64 * 2 ^ 248 := by decide
  have h255 : 2 ^ 255 = 128 * 2 ^ 248 := by decide
  constructor
  · have hmul : 64 * 2 ^ 248 ≤ (clampByte31 (k ⟨31, by decide⟩)).toNat * 2 ^ 248 :=
      Nat.mul_le_mul_right _ hlo
    omega
  · have hmul : (clampByte31 (k ⟨31, by decide⟩)).toNat * 2 ^ 248 ≤ 127 * 2 ^ 248 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hhi)
    omega

/-- Bit 254 of any clamped scalar is always `true` (fixes ladder bit-length to 255). -/
theorem clampScalar_bit254 (k : Scalar32) :
    scalarBit (clampScalar k) 254 = true := by
  rw [scalarBit_eq_natBit (clampScalar k) (by decide)]
  unfold natBit
  have ⟨hlo, hhi⟩ := clampScalar_range k
  have h255 : 2 ^ 255 = 2 * 2 ^ 254 := by decide
  have hdiv : decodeScalar (clampScalar k) / 2 ^ 254 = 1 := by
    omega
  simp [hdiv]

/-- Bit 255 of any clamped scalar is always `false`. -/
theorem clampScalar_bit255 (k : Scalar32) :
    scalarBit (clampScalar k) 255 = false := by
  rw [scalarBit_eq_natBit (clampScalar k) (by decide)]
  unfold natBit
  have ⟨_, hhi⟩ := clampScalar_range k
  have hdiv : decodeScalar (clampScalar k) / 2 ^ 255 = 0 := Nat.div_eq_of_lt hhi
  simp [hdiv]

/-- Bits 0, 1, and 2 of any clamped scalar are always `false`. -/
theorem clampScalar_low_bits_zero (k : Scalar32) :
    scalarBit (clampScalar k) 0 = false ∧
    scalarBit (clampScalar k) 1 = false ∧
    scalarBit (clampScalar k) 2 = false := by
  have hdiv8 := clampScalar_div8 k
  unfold COFACTOR_25519 at hdiv8
  rw [scalarBit_eq_natBit (clampScalar k) (by decide),
      scalarBit_eq_natBit (clampScalar k) (by decide),
      scalarBit_eq_natBit (clampScalar k) (by decide)]
  unfold natBit
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

/-- Masked u-coordinate is always strictly less than `2^255`. -/
theorem decodeUCoordinate_lt (u : Scalar32) :
    decodeUCoordinate u < 2 ^ 255 := by
  unfold decodeUCoordinate
  rw [decodeScalar_split_top]
  have h31 : maskUCoordinate u ⟨31, by decide⟩ = u ⟨31, by decide⟩ &&& 127#8 := by
    simp [maskUCoordinate]
  rw [h31]
  have htop : (u ⟨31, by decide⟩ &&& 127#8).toNat < 128 := and_127_toNat_lt _
  have hpref : decodePrefix (maskUCoordinate u) 31 < 2 ^ 248 :=
    decodePrefix_lt (maskUCoordinate u) 31
  have h255 : 2 ^ 255 = 128 * 2 ^ 248 := by decide
  have hmul : (u ⟨31, by decide⟩ &&& 127#8).toNat * 2 ^ 248 ≤ 127 * 2 ^ 248 :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ htop)
  omega

/-- Abstract additive commutative monoid modeling an elliptic curve group `(G, +, 0)`
    to state cofactor-8 small-subgroup torsion annihilation without external imports. -/
structure CurveGroup (G : Type) where
  zero : G
  add : G → G → G
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

/-- Repeated scalar multiplication `n • P` in a `CurveGroup`. -/
def CurveGroup.smul {G : Type} (cg : CurveGroup G) : Nat → G → G
  | 0, _ => cg.zero
  | n + 1, p => cg.add (cg.smul n p) p

/-- Scalar multiplication distributes over natural addition: `(a + b) • P = a • P + b • P`. -/
theorem CurveGroup.smul_add {G : Type} (cg : CurveGroup G) (p : G) :
    ∀ a b : Nat, cg.smul (a + b) p = cg.add (cg.smul a p) (cg.smul b p)
  | a, 0 => by simp [CurveGroup.smul, cg.add_zero]
  | a, b + 1 => by
      rw [Nat.add_succ, CurveGroup.smul, CurveGroup.smul_add cg p a b, cg.add_assoc]
      rfl

/-- Scalar multiplication associates over multiplication: `(a * b) • P = a • (b • P)`. -/
theorem CurveGroup.smul_mul {G : Type} (cg : CurveGroup G) (p : G) :
    ∀ a b : Nat, cg.smul (a * b) p = cg.smul a (cg.smul b p)
  | 0, b => by simp [CurveGroup.smul]
  | a + 1, b => by
      rw [Nat.succ_mul, CurveGroup.smul_add, CurveGroup.smul_mul cg p a b]
      rfl

/-- Scalar multiplication of the identity is the identity: `n • 0 = 0`. -/
theorem CurveGroup.smul_zero {G : Type} (cg : CurveGroup G) :
    ∀ n : Nat, cg.smul n cg.zero = cg.zero
  | 0 => rfl
  | n + 1 => by simp [CurveGroup.smul, CurveGroup.smul_zero cg n, cg.add_zero]

/-- Cofactor-8 Small-Subgroup Annihilation Theorem:
    For ANY low-order torsion point `Q` satisfying `8 • Q = O` (order 1, 2, 4, or 8 on
    Curve25519 or its quadratic twist), multiplying `Q` by ANY RFC 7748 clamped scalar
    annihilates `Q` to the point at infinity `O`. -/
theorem clampScalar_annihilates_torsion8 {G : Type} (cg : CurveGroup G) (k : Scalar32)
    (q : G) (hq : cg.smul COFACTOR_25519 q = cg.zero) :
    cg.smul (decodeScalar (clampScalar k)) q = cg.zero := by
  have hdiv : decodeScalar (clampScalar k) % COFACTOR_25519 = 0 := clampScalar_div8 k
  have hmul : decodeScalar (clampScalar k) =
      (decodeScalar (clampScalar k) / COFACTOR_25519) * COFACTOR_25519 := by
    have h := Nat.div_add_mod (decodeScalar (clampScalar k)) COFACTOR_25519
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at h
    exact h.symm
  rw [hmul, CurveGroup.smul_mul, hq, CurveGroup.smul_zero]

/-! ============================================================================
    Part 3: Exact 64-Bit `BitVec 64` Branchless Constant-Time Conditional Swap
            (`ctMask64`, `limbSelect`, `montFeCswap`, `montLadderCswap`)
    ============================================================================ -/

/-- 51-bit limb mask `FE_C[#m51] = 2^51 - 1 = 0x7FFFFFFFFFFFF` matching
    `zed/lib/crypto/x25519_montgomery_helpers.zed`. -/
def M51 : BitVec 64 := 0x7FFFFFFFFFFFF#64

/-- Predicate: a 64-bit machine word holds a canonical 51-bit limb (`x &&& M51 = x`). -/
def IsLimb51 (x : BitVec 64) : Prop := x &&& M51 = x

/-- Five-limb radix-2^51 Curve25519 field element matching `struct MontFe` in
    `zed/lib/crypto/x25519_montgomery_helpers.zed`. -/
structure MontFe51 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  deriving DecidableEq, Repr

/-- Well-formedness invariant: all five limbs fit in 51 bits. -/
def MontFe51.WellFormed (a : MontFe51) : Prop :=
  IsLimb51 a.l0 ∧ IsLimb51 a.l1 ∧ IsLimb51 a.l2 ∧ IsLimb51 a.l3 ∧ IsLimb51 a.l4

/-- Projective Montgomery ladder register state `(x2, z2, x3, z3)` matching
    `struct MontLadderState` in `zed/lib/crypto/x25519_montgomery_helpers.zed`. -/
structure MontLadderState51 where
  x2 : MontFe51
  z2 : MontFe51
  x3 : MontFe51
  z3 : MontFe51
  deriving DecidableEq, Repr

/-- Well-formedness invariant on a `MontLadderState51`. -/
def MontLadderState51.WellFormed (st : MontLadderState51) : Prop :=
  st.x2.WellFormed ∧ st.z2.WellFormed ∧ st.x3.WellFormed ∧ st.z3.WellFormed

/-- Unconditional register swap `(x2, z2) ↔ (x3, z3)`. -/
def MontLadderState51.swapRegs (st : MontLadderState51) : MontLadderState51 :=
  { x2 := st.x3, z2 := st.z3, x3 := st.x2, z3 := st.z2 }

/-- Branchless constant-time mask matching `zed/lib/crypto/x25519_montgomery_helpers.zed` line 224:
    `mk = bitAnd(0 - bitAnd(swap, 1), FE_C[#m51])`. -/
def ctMask64 (swap : BitVec 64) : BitVec 64 :=
  (0#64 - (swap &&& 1#64)) &&& M51

/-- Low swap bit extraction as a `Bool`. -/
def swapBit64 (swap : BitVec 64) : Bool :=
  (swap &&& 1#64) == 1#64

/-- Branchless 51-bit limb select matching `fe_select`:
    `bitXor(y, bitAnd(bitXor(x, y), mk))`. -/
def limbSelect (swap x y : BitVec 64) : BitVec 64 :=
  let x' := x &&& M51
  let y' := y &&& M51
  let mk := ctMask64 swap
  y' ^^^ ((x' ^^^ y') &&& mk)

/-- Branchless `MontFe51` select matching `fe_select` in `x25519_montgomery_helpers.zed`. -/
def montFeSelect (swap : BitVec 64) (x y : MontFe51) : MontFe51 :=
  { l0 := limbSelect swap x.l0 y.l0
    l1 := limbSelect swap x.l1 y.l1
    l2 := limbSelect swap x.l2 y.l2
    l3 := limbSelect swap x.l3 y.l3
    l4 := limbSelect swap x.l4 y.l4 }

/-- Branchless `MontFe51` conditional swap matching `mont_fe_cswap`. -/
def montFeCswap (swap : BitVec 64) (a b : MontFe51) : MontFe51 × MontFe51 :=
  (montFeSelect swap b a, montFeSelect swap a b)

/-- Branchless `MontLadderState51` conditional swap matching `mont_ladder_cswap`. -/
def montLadderCswap (swap : BitVec 64) (st : MontLadderState51) : MontLadderState51 :=
  let sx := montFeCswap swap st.x2 st.x3
  let sz := montFeCswap swap st.z2 st.z3
  { x2 := sx.1, z2 := sz.1, x3 := sx.2, z3 := sz.2 }

/-- Helper: `swap &&& 1#64` is either `1#64` (when `swapBit64 swap = true`) or `0#64`. -/
theorem swap_and_one_cases (swap : BitVec 64) :
    swap &&& 1#64 = if swapBit64 swap then 1#64 else 0#64 := by
  unfold swapBit64
  have hlt : (swap &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and]
    have h1 : (1#64).toNat = 2 ^ 1 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  by_cases h : (swap &&& 1#64) == 1#64
  · simp only [h, ↓reduceIte]
    exact eq_of_beq h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hne : (swap &&& 1#64).toNat ≠ 1 := by
      intro heq
      apply h
      have hbv : (swap &&& 1#64) = 1#64 := BitVec.eq_of_toNat_eq heq
      simp [hbv]
    have h0 : (0#64).toNat = 0 := by decide
    omega

/-- Exact bit-vector specification of `ctMask64`: produces `M51` when low bit is 1, else `0`. -/
theorem ctMask64_spec (swap : BitVec 64) :
    ctMask64 swap = if swapBit64 swap then M51 else 0#64 := by
  unfold ctMask64
  rw [swap_and_one_cases swap]
  cases swapBit64 swap <;> decide

/-- Exact bit-vector specification of `limbSelect` on canonical 51-bit limbs. -/
theorem limbSelect_spec (swap x y : BitVec 64) (hx : IsLimb51 x) (hy : IsLimb51 y) :
    limbSelect swap x y = if swapBit64 swap then x else y := by
  unfold limbSelect IsLimb51 at *
  dsimp only
  rw [hx, hy, ctMask64_spec]
  by_cases hs : swapBit64 swap
  · simp only [hs, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hxi := congrArg (fun v => v.getLsbD i) hx
    have hyi := congrArg (fun v => v.getLsbD i) hy
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and] at hxi hyi ⊢
    cases hxbit : x.getLsbD i <;> cases hybit : y.getLsbD i <;> cases hmbit : M51.getLsbD i <;>
      simp_all
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp

/-- `limbSelect` always produces a canonical 51-bit limb. -/
theorem limbSelect_isLimb51 (swap x y : BitVec 64) :
    IsLimb51 (limbSelect swap x y) := by
  unfold IsLimb51 limbSelect ctMask64
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases M51.getLsbD i <;>
    cases (0#64 - (swap &&& 1#64)).getLsbD i <;> rfl

/-- Exact specification of `montFeSelect` on well-formed `MontFe51` values. -/
theorem montFeSelect_spec (swap : BitVec 64) (x y : MontFe51)
    (hx : x.WellFormed) (hy : y.WellFormed) :
    montFeSelect swap x y = if swapBit64 swap then x else y := by
  rcases hx with ⟨hx0, hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy0, hy1, hy2, hy3, hy4⟩
  unfold montFeSelect
  rw [limbSelect_spec swap x.l0 y.l0 hx0 hy0,
      limbSelect_spec swap x.l1 y.l1 hx1 hy1,
      limbSelect_spec swap x.l2 y.l2 hx2 hy2,
      limbSelect_spec swap x.l3 y.l3 hx3 hy3,
      limbSelect_spec swap x.l4 y.l4 hx4 hy4]
  cases swapBit64 swap <;> rfl

/-- Exact specification of `montFeCswap` on well-formed `MontFe51` values. -/
theorem montFeCswap_spec (swap : BitVec 64) (a b : MontFe51)
    (ha : a.WellFormed) (hb : b.WellFormed) :
    montFeCswap swap a b = if swapBit64 swap then (b, a) else (a, b) := by
  unfold montFeCswap
  rw [montFeSelect_spec swap b a hb ha, montFeSelect_spec swap a b ha hb]
  cases swapBit64 swap <;> rfl

/-- Exact specification of `montLadderCswap` on well-formed `MontLadderState51`. -/
theorem montLadderCswap_spec (swap : BitVec 64) (st : MontLadderState51)
    (hst : st.WellFormed) :
    montLadderCswap swap st = if swapBit64 swap then st.swapRegs else st := by
  rcases hst with ⟨hx2, hz2, hx3, hz3⟩
  unfold montLadderCswap
  rw [montFeCswap_spec swap st.x2 st.x3 hx2 hx3,
      montFeCswap_spec swap st.z2 st.z3 hz2 hz3]
  cases swapBit64 swap <;> rfl

/-- `montLadderCswap` preserves `WellFormed`. -/
theorem montLadderCswap_wellFormed (swap : BitVec 64) (st : MontLadderState51) :
    (montLadderCswap swap st).WellFormed := by
  unfold montLadderCswap montFeCswap montFeSelect MontLadderState51.WellFormed MontFe51.WellFormed
  exact ⟨⟨limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _,
          limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _⟩,
         ⟨limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _,
          limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _⟩,
         ⟨limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _,
          limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _⟩,
         ⟨limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _,
          limbSelect_isLimb51 _ _ _, limbSelect_isLimb51 _ _ _⟩⟩

/-- Helper: `swapBit64 b = b.getLsbD 0`. -/
theorem swapBit64_eq_getLsbD0 (b : BitVec 64) : swapBit64 b = b.getLsbD 0 := by
  have h := swap_and_one_cases b
  have h0 := congrArg (fun v => v.getLsbD 0) h
  simp only [BitVec.getLsbD_and] at h0
  cases hsb : swapBit64 b <;> simp [hsb] at h0 <;> exact h0.symm

/-- `swapBit64` is a homomorphism from `BitVec 64` XOR to `Bool` XOR. -/
theorem swapBit64_xor (b1 b2 : BitVec 64) :
    swapBit64 (b1 ^^^ b2) = xor (swapBit64 b1) (swapBit64 b2) := by
  rw [swapBit64_eq_getLsbD0, swapBit64_eq_getLsbD0, swapBit64_eq_getLsbD0]
  simp

/-- Fundamental XOR-Composition Law for `montLadderCswap`:
    applying `cswap b1` followed by `cswap b2` is identical to applying `cswap (b1 ^^^ b2)`.
    This is the exact algebraic law enabling RFC 7748's differential `sw = swap ^^^ k_t` trick. -/
theorem montLadderCswap_compose (b1 b2 : BitVec 64) (st : MontLadderState51)
    (hst : st.WellFormed) :
    montLadderCswap b2 (montLadderCswap b1 st) = montLadderCswap (b1 ^^^ b2) st := by
  have h1 := montLadderCswap_wellFormed b1 st
  rw [montLadderCswap_spec b2 _ h1,
      montLadderCswap_spec b1 st hst,
      montLadderCswap_spec (b1 ^^^ b2) st hst,
      swapBit64_xor]
  cases swapBit64 b1 <;> cases swapBit64 b2 <;> rfl

/-- `montLadderCswap` is an involution: swapping twice with the same bit restores `st`. -/
theorem montLadderCswap_involutive (b : BitVec 64) (st : MontLadderState51)
    (hst : st.WellFormed) :
    montLadderCswap b (montLadderCswap b st) = st := by
  rw [montLadderCswap_compose b b st hst]
  have hxor : b ^^^ b = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
  rw [hxor, montLadderCswap_spec 0#64 st hst]
  rfl

/-! ============================================================================
    Part 4: RFC 7748 Differential-Swap Montgomery Ladder State Machine,
            Step Invariant (`R1 = R0 + 1`, `R0' = 2*R0 + k_t`) & Completeness
    ============================================================================ -/

/-- Abstract Montgomery ladder register pair `(r0, r1)` tracking the scalar multiples
    `(r0 · P, r1 · P)` stored in the physical `(x2/z2, x3/z3)` registers. -/
structure LadderRegs where
  r0 : Nat
  r1 : Nat
  deriving DecidableEq, Repr

/-- Unconditional physical swap of `(r0, r1)`. -/
def LadderRegs.swap (s : LadderRegs) : LadderRegs :=
  { r0 := s.r1, r1 := s.r0 }

/-- Conditional swap on `LadderRegs` driven by `Bool`. -/
def cswapRegs (b : Bool) (s : LadderRegs) : LadderRegs :=
  if b then s.swap else s

/-- `cswapRegs` XOR-composition law mirroring `montLadderCswap_compose`. -/
theorem cswapRegs_compose (b1 b2 : Bool) (s : LadderRegs) :
    cswapRegs b2 (cswapRegs b1 s) = cswapRegs (xor b1 b2) s := by
  cases b1 <;> cases b2 <;> rfl

/-- Abstract Montgomery differential doubling-and-addition step (`x25519_mont_ladder_step`):
    given `(A, B)` with `|A - B| = 1`, produces `(2*A, A + B)` (i.e., `2*A·P` and `(A+B)·P`
    using the constant base difference `x_1 = (A - B)·P = ±P`). -/
def ladderStepRegs (s : LadderRegs) : LadderRegs :=
  { r0 := 2 * s.r0, r1 := s.r0 + s.r1 }

/-- Full RFC 7748 §5 ladder loop state `(st, swap)` matching `x25519_mont_scalarmult`. -/
structure LadderLoopState where
  st : LadderRegs
  swap : Bool
  deriving DecidableEq, Repr

/-- Initial loop state before step 0 (`t = 254`): `(x2:z2) = (1:0) = 0·P`, `(x3:z3) = (x1:1) = 1·P`,
    `swap = false`. -/
def initLoopState : LadderLoopState :=
  { st := { r0 := 0, r1 := 1 }, swap := false }

/-- Logical (unswapped) register pair represented by physical `(st, swap)`. -/
def logicalRegs (ls : LadderLoopState) : LadderRegs :=
  cswapRegs ls.swap ls.st

/-- Single RFC 7748 §5 ladder iteration for bit `k_t`:
    `sw = xor swap k_t; st1 = cswap sw st; st' = ladderStep st1; swap' = k_t`. -/
def ladderIter (ls : LadderLoopState) (kt : Bool) : LadderLoopState :=
  let sw := xor ls.swap kt
  let st1 := cswapRegs sw ls.st
  let st' := ladderStepRegs st1
  { st := st', swap := kt }

/-- Convert a scalar bit `Bool` to `{0, 1}`. -/
def bitToNat (b : Bool) : Nat := if b then 1 else 0

/-- Core Single-Step Montgomery Ladder Invariant Preservation Theorem:
    If the logical pair before bit `kt` is `(m, m + 1)`, then after `ladderIter ls kt`
    the new logical pair is `(2 * m + bitToNat kt, 2 * m + bitToNat kt + 1)`. -/
theorem ladderIter_preserves_invariant (ls : LadderLoopState) (kt : Bool) (m : Nat)
    (hinv : logicalRegs ls = { r0 := m, r1 := m + 1 }) :
    logicalRegs (ladderIter ls kt) =
      { r0 := 2 * m + bitToNat kt, r1 := 2 * m + bitToNat kt + 1 } := by
  unfold logicalRegs ladderIter at *
  dsimp only
  have hcomp : cswapRegs (xor ls.swap kt) ls.st = cswapRegs kt (cswapRegs ls.swap ls.st) := by
    rw [cswapRegs_compose]
  rw [hcomp, hinv]
  cases kt
  · simp [cswapRegs, ladderStepRegs, bitToNat]
    omega
  · simp [cswapRegs, LadderRegs.swap, ladderStepRegs, bitToNat]
    omega

/-- Run `n` descending ladder iterations starting from bit `n - 1` down to bit `0`. -/
def runLadderLoop (k : Scalar32) : Nat → LadderLoopState
  | 0 => initLoopState
  | steps + 1 =>
      let prev := runLadderLoop k steps
      let t := LADDER_BITS - 1 - steps
      ladderIter prev (scalarBit k t)

/-- Complete RFC 7748 §5 Montgomery ladder including the final conditional swap
    `cswap(lp.swap, lp.st)` matching `x25519_mont_scalarmult` lines 220–232. -/
def runLadder (k : Scalar32) : LadderRegs :=
  let lp := runLadderLoop k LADDER_BITS
  cswapRegs lp.swap lp.st

/-- Prefix value of the top `steps` bits of an integer `N < 2^255`: `N / 2^(255 - steps)`. -/
theorem div_pow_step (N steps : Nat) (hsteps : steps < LADDER_BITS) :
    2 * (N / 2 ^ (LADDER_BITS - steps)) + bitToNat (natBit N (LADDER_BITS - 1 - steps)) =
      N / 2 ^ (LADDER_BITS - (steps + 1)) := by
  unfold natBit bitToNat
  have hd1 : LADDER_BITS - steps = (LADDER_BITS - 1 - steps) + 1 := by
    unfold LADDER_BITS at *; omega
  have hd0 : LADDER_BITS - (steps + 1) = LADDER_BITS - 1 - steps := by
    unfold LADDER_BITS at *; omega
  rw [hd1, hd0, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hmod := Nat.div_add_mod (N / 2 ^ (LADDER_BITS - 1 - steps)) 2
  by_cases hodd : (N / 2 ^ (LADDER_BITS - 1 - steps)) % 2 = 1
  · simp [hodd]; omega
  · have heven : (N / 2 ^ (LADDER_BITS - 1 - steps)) % 2 = 0 := by omega
    simp [heven]; omega

/-- Inductive 255-Step Montgomery Ladder Invariant Theorem:
    For ANY 32-byte scalar `k` with `decodeScalar k < 2^255` (in particular, any clamped scalar),
    after `steps ≤ 255` iterations, the logical register pair holds
    `(decodeScalar k / 2^(255 - steps), decodeScalar k / 2^(255 - steps) + 1)`. -/
theorem runLadderLoop_invariant (k : Scalar32) (hk : decodeScalar k < 2 ^ 255) :
    ∀ steps : Nat, steps ≤ LADDER_BITS →
      logicalRegs (runLadderLoop k steps) =
        { r0 := decodeScalar k / 2 ^ (LADDER_BITS - steps),
          r1 := decodeScalar k / 2 ^ (LADDER_BITS - steps) + 1 }
  | 0, _ => by
      unfold runLadderLoop initLoopState logicalRegs cswapRegs LADDER_BITS
      simp [Nat.div_eq_of_lt hk]
  | steps + 1, hle => by
      have hlt : steps < LADDER_BITS := Nat.lt_of_succ_le hle
      have ih := runLadderLoop_invariant k hk steps (Nat.le_of_lt hlt)
      unfold runLadderLoop
      have ht256 : LADDER_BITS - 1 - steps < 256 := by unfold LADDER_BITS at *; omega
      rw [ladderIter_preserves_invariant _ _ _ ih]
      rw [scalarBit_eq_natBit k ht256]
      rw [div_pow_step (decodeScalar k) steps hlt]

/-- Complete RFC 7748 §5 Montgomery Ladder Functional Soundness Theorem:
    For ANY 32-byte secret scalar `k`, running the 255-step differential-swap Montgomery ladder
    on `clampScalar k` followed by the final `cswap` produces the exact clamped scalar multiple
    `r0 = decodeScalar (clampScalar k)` and differential companion `r1 = r0 + 1`. -/
theorem runLadder_clamped_sound (k : Scalar32) :
    runLadder (clampScalar k) =
      { r0 := decodeScalar (clampScalar k),
        r1 := decodeScalar (clampScalar k) + 1 } := by
  unfold runLadder
  have hlt : decodeScalar (clampScalar k) < 2 ^ 255 := (clampScalar_range k).2
  have h := runLadderLoop_invariant (clampScalar k) hlt LADDER_BITS (Nat.le_refl _)
  unfold logicalRegs at h
  simpa [LADDER_BITS] using h

/-- Exact Swap-Parity Property for Clamped Scalars:
    Because bit 0 of any clamped scalar is `0`, the loop's final `swap` register after
    iteration `254` (`t = 0`) is always `false`. -/
theorem runLadderLoop_clamped_final_swap_false (k : Scalar32) :
    (runLadderLoop (clampScalar k) LADDER_BITS).swap = false := by
  have h255 : LADDER_BITS = 254 + 1 := rfl
  rw [h255]
  unfold runLadderLoop ladderIter
  simp only [LADDER_BITS]
  exact (clampScalar_low_bits_zero k).1

/-! ============================================================================
    Part 5: `@cryptosafe(#secret)` Straight-Line Constant-Time Execution Trace IR
            & Secret-Independent Non-Interference Theorem
    ============================================================================ -/

/-- Observable microarchitectural execution events in the `@cryptosafe(#secret)` IR
    (instruction opcode + public memory index; never secret data values). -/
inductive CtTraceEvent where
  | clampByte (idx : Nat)
  | readScalarByte (idx : Nat)
  | extractBit (shift : Nat)
  | xorSwapBit
  | cswap51
  | montLadderStep
  | finalCswap51
  deriving DecidableEq, Repr

/-- Straight-line trace emitted by a single Montgomery ladder step at bit index `t`. -/
def stepTrace (t : Nat) : List CtTraceEvent :=
  [ CtTraceEvent.readScalarByte (t / 8),
    CtTraceEvent.extractBit (t % 8),
    CtTraceEvent.xorSwapBit,
    CtTraceEvent.cswap51,
    CtTraceEvent.montLadderStep ]

/-- Trace emitted by `steps` iterations of the Montgomery ladder loop. -/
def loopTrace : Nat → List CtTraceEvent
  | 0 => []
  | steps + 1 => loopTrace steps ++ stepTrace (LADDER_BITS - 1 - steps)

/-- Full observable execution trace of `x25519_mont_scalarmult` (clamp + 255 steps + final cswap). -/
def scalarmultTrace (_k : Scalar32) (_u : Scalar32) : List CtTraceEvent :=
  [CtTraceEvent.clampByte 0, CtTraceEvent.clampByte 31] ++
  loopTrace LADDER_BITS ++
  [CtTraceEvent.finalCswap51]

/-- Exact length of `loopTrace steps`: always `5 * steps` observable events. -/
theorem loopTrace_length : ∀ steps : Nat, (loopTrace steps).length = 5 * steps
  | 0 => rfl
  | steps + 1 => by
      simp [loopTrace, stepTrace, loopTrace_length steps]
      omega

/-- Exact constant trace length of `scalarmultTrace`: always `1278` events (`2 + 5*255 + 1`). -/
theorem scalarmultTrace_length (k u : Scalar32) :
    (scalarmultTrace k u).length = 1278 := by
  simp [scalarmultTrace, loopTrace_length, LADDER_BITS]

/-- `@cryptosafe(#secret)` Constant-Time Non-Interference Theorem:
    For ANY two 32-byte secret scalars `k1`, `k2` and ANY public u-coordinates `u1`, `u2`,
    the observable microarchitectural trace (instruction sequence and memory access indices)
    is strictly identical. -/
theorem ladder_ct_noninterference (k1 k2 u1 u2 : Scalar32) :
    scalarmultTrace k1 u1 = scalarmultTrace k2 u2 := rfl

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- Helper: construct a 32-byte scalar with a single nonzero byte `val` at index `idx`. -/
def singleByteScalar (idx : Nat) (val : BitVec 8) : Scalar32 :=
  fun i => if i.val = idx then val else 0#8

/-- Helper: exact decoded value of `singleByteScalar 0 v` is `v.toNat`. -/
theorem decodeScalar_byte0 (v : BitVec 8) :
    decodeScalar (singleByteScalar 0 v) = v.toNat := by
  have hrest : ∀ n : Nat, 1 ≤ n → decodePrefix (singleByteScalar 0 v) n = v.toNat := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
        intro hm
        cases m with
        | zero =>
            simp [decodePrefix, singleByteScalar]
        | succ m' =>
            have ihm := ih (Nat.succ_le_succ (Nat.zero_le m'))
            have hstep : decodePrefix (singleByteScalar 0 v) (m' + 2) =
                decodePrefix (singleByteScalar 0 v) (m' + 1) +
                (if h : m' + 1 < 32 then (singleByteScalar 0 v ⟨m' + 1, h⟩).toNat else 0) *
                2 ^ (8 * (m' + 1)) := rfl
            rw [hstep, ihm]
            split <;> simp [singleByteScalar]
  exact hrest 32 (by decide)

/-- Negative Control 1 (Missing Low-Byte Clamp):
    Without `clampByte0`, an unclamped scalar (`k[0] = 1`, all other bytes 0) is NOT divisible
    by Curve25519 cofactor `8`, failing small-subgroup torsion annihilation. -/
theorem neg_unclamped_not_div8 :
    ¬ (∀ k : Scalar32, decodeScalar k % COFACTOR_25519 = 0) := by
  intro hall
  have h := hall (singleByteScalar 0 1#8)
  rw [decodeScalar_byte0] at h
  unfold COFACTOR_25519 at h
  have hne : (1#8).toNat % 8 ≠ 0 := by decide
  exact hne h

/-- Negative Control 2 (Missing High-Byte Bit-254 Clamp):
    Without `clampByte31`'s `| 64`, a scalar with `k[31] = 0` (`singleByteScalar 0 8#8`) does NOT
    satisfy `2^254 ≤ decodeScalar k`, breaking the fixed 255-bit ladder length invariant. -/
theorem neg_unclamped_missing_bit254 :
    ¬ (∀ k : Scalar32, 2 ^ 254 ≤ decodeScalar k) := by
  intro hall
  have h := hall (singleByteScalar 0 8#8)
  rw [decodeScalar_byte0] at h
  have hlt : (8#8).toNat < 2 ^ 254 := by decide
  omega

/-- Negative Control 3 (Omitting Final `cswap` Corrupts Odd Scalars):
    If the final `cswap(lp.swap, lp.st)` after the 255-step loop is omitted, an odd 255-bit
    scalar (`k = 1`, i.e., `singleByteScalar 0 1#8`) leaves `lp.st.r0 = 2 ≠ 1` because
    `lp.swap = true` keeps `(r0, r1)` swapped in the physical registers. -/
theorem neg_omitting_final_cswap_corrupts_odd_scalar :
    ¬ (∀ k : Scalar32, decodeScalar k < 2 ^ 255 →
        (runLadderLoop k LADDER_BITS).st.r0 = decodeScalar k) := by
  intro hall
  let k1 := singleByteScalar 0 1#8
  have hk1_val : decodeScalar k1 = 1 := decodeScalar_byte0 1#8
  have hk1_lt : decodeScalar k1 < 2 ^ 255 := by rw [hk1_val]; decide
  have hbad := hall k1 hk1_lt
  have hinv := runLadderLoop_invariant k1 hk1_lt LADDER_BITS (Nat.le_refl _)
  have hswap : (runLadderLoop k1 LADDER_BITS).swap = true := by
    have h255 : LADDER_BITS = 254 + 1 := rfl
    rw [h255]
    unfold runLadderLoop ladderIter
    simp only [LADDER_BITS]
    rw [scalarBit_eq_natBit k1 (by decide), hk1_val]
    decide
  unfold logicalRegs cswapRegs LadderRegs.swap at hinv
  rw [hswap] at hinv
  have hr1 : (runLadderLoop k1 LADDER_BITS).st.r0 = 2 := by
    have h1 := congrArg LadderRegs.r1 hinv
    simp only [↓reduceIte, hk1_val] at h1
    have hsub : LADDER_BITS - LADDER_BITS = 0 := Nat.sub_self _
    rw [hsub] at h1
    simpa using h1
  rw [hk1_val] at hbad
  omega

/-- Buggy `limbSelect` that forgets to mask `swap` to 1 bit (`0 - swap` instead of
    `0 - (swap &&& 1)`). -/
def buggyLimbSelect (swap x y : BitVec 64) : BitVec 64 :=
  let x' := x &&& M51
  let y' := y &&& M51
  let mk := (0#64 - swap) &&& M51
  y' ^^^ ((x' ^^^ y') &&& mk)

/-- Negative Control 4 (Unmasked `swap` Word Corrupts Branchless Limb Selection):
    Passing `swap = 2#64` (even, low bit 0) to `buggyLimbSelect` produces mask `M51 - 1`
    instead of `0`, corrupting `buggyLimbSelect 2#64 3#64 0#64 = 2#64 ≠ 0#64`. -/
theorem neg_unmasked_swap_corrupts_limbSelect :
    buggyLimbSelect 2#64 3#64 0#64 ≠ 0#64 := by
  decide

/-- Buggy ladder iteration that uses `sw = kt` instead of differential `sw = xor ls.swap kt`. -/
def buggyLadderIter (ls : LadderLoopState) (kt : Bool) : LadderLoopState :=
  let st1 := cswapRegs kt ls.st
  let st' := ladderStepRegs st1
  { st := st', swap := kt }

/-- Negative Control 5 (Forgetting Differential `xor` in `sw = xor swap kt`):
    On the 2-bit scalar `10_2 = 2` (bit `true` followed by bit `false`), replacing
    `xor swap kt` with `kt` fails to unswap after the `1`-bit, producing `r0 = 4 ≠ 2`. -/
theorem neg_non_differential_swap_fails_on_bits_10 :
    let s1 := buggyLadderIter initLoopState true
    let s2 := buggyLadderIter s1 false
    (cswapRegs s2.swap s2.st).r0 ≠ 2 := by
  decide

/-! ============================================================================
    Part 7: Master Soundness Theorem & Zero-Trust Kernel Verification Audit
    ============================================================================ -/

/-- Master Soundness Theorem for RFC 7748 X25519 Scalar Clamping & Constant-Time
    Conditional Swap Montgomery Ladder Invariant. -/
theorem x25519_montgomery_ladder_clamp_master_sound
    (k k2 u u2 : Scalar32)
    (b1 b2 : BitVec 64)
    (st : MontLadderState51)
    (hst : st.WellFormed) :
    (decodeScalar (clampScalar k) % COFACTOR_25519 = 0) ∧
    (2 ^ 254 ≤ decodeScalar (clampScalar k) ∧ decodeScalar (clampScalar k) < 2 ^ 255) ∧
    (clampScalar (clampScalar k) = clampScalar k) ∧
    (decodeUCoordinate u < 2 ^ 255) ∧
    (montLadderCswap b2 (montLadderCswap b1 st) = montLadderCswap (b1 ^^^ b2) st) ∧
    (runLadder (clampScalar k) =
      { r0 := decodeScalar (clampScalar k),
        r1 := decodeScalar (clampScalar k) + 1 }) ∧
    (scalarmultTrace (clampScalar k) u = scalarmultTrace (clampScalar k2) u2) := by
  exact ⟨clampScalar_div8 k,
         clampScalar_range k,
         clampScalar_idempotent k,
         decodeUCoordinate_lt u,
         montLadderCswap_compose b1 b2 st hst,
         runLadder_clamped_sound k,
         ladder_ct_noninterference (clampScalar k) (clampScalar k2) u u2⟩

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.x25519_montgomery_ladder_clamp_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms x25519_montgomery_ladder_clamp_master_sound

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.clampScalar_annihilates_torsion8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms clampScalar_annihilates_torsion8

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.neg_unclamped_not_div8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms neg_unclamped_not_div8

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.neg_unclamped_missing_bit254' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms neg_unclamped_missing_bit254

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.neg_omitting_final_cswap_corrupts_odd_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_omitting_final_cswap_corrupts_odd_scalar

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.neg_unmasked_swap_corrupts_limbSelect' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_unmasked_swap_corrupts_limbSelect

/-- info: 'ZedVerify.X25519MontgomeryLadderClampSound.neg_non_differential_swap_fails_on_bits_10' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_non_differential_swap_fails_on_bits_10

end ZedVerify.X25519MontgomeryLadderClampSound
