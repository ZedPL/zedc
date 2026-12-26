/-
  Xilinx Kintex-7 `RAMB36E1` 64-Bit Data + 8-Bit Hsiao Hamming SEC/DED Formal Soundness
  Aligned with Xilinx UG473 (`RAMB36E1` 512x72 SDP ECC, `SBITERR`/`DBITERR`, `INJECTSBITERR`/`INJECTDBITERR`)
  and Zed (`zed/lib/fpga/fpga_hamming_secded.zed` 8x72 minimum-odd-weight-column matrix `H = [P | I_8]`).
  Zero-trust: standalone core Lean 4 / `Init` only; ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`.
-/

namespace ZedK7Bram36EccSecded

/-! ## Section 1: Codeword Geometry & Hsiao (72,64) Parity-Check Matrix `H = [P | I_8]` -/

abbrev DataWord := BitVec 64
abbrev ParityByte := BitVec 8
abbrev BitIdx := Fin 72
abbrev DataIdx := Fin 64
abbrev ParityIdx := Fin 8

structure Codeword72 where
  data : DataWord
  parity : ParityByte
  deriving DecidableEq, Repr

/-- Exact 64-bit data-row masks of the 8x72 Hsiao matrix `H = [P | I_8]` from `fpga_hamming_secded.zed`. -/
def rowMask (r : ParityIdx) : DataWord :=
  match r.val with
  | 0 => 0x3e04225844b12cb7#64 | 1 => 0x7c0844a88952555b#64
  | 2 => 0xf810893112649a6d#64 | 3 => 0xf12111c22388e38e#64
  | 4 => 0xe3421e043c0f03f0#64 | 5 => 0xc783e007c00ffc00#64
  | 6 => 0x8ffc0007fff00000#64 | _ => 0x1ffffff800000000#64

def bit8 (b : Bool) (r : ParityIdx) : ParityByte := if b then 1#8 <<< r.val else 0#8

/-- Assemble an 8-bit `ParityByte` from a Boolean predicate on `Fin 8`. -/
def ofBits8 (f : ParityIdx → Bool) : ParityByte :=
  bit8 (f ⟨0, by decide⟩) ⟨0, by decide⟩ ||| bit8 (f ⟨1, by decide⟩) ⟨1, by decide⟩ |||
  bit8 (f ⟨2, by decide⟩) ⟨2, by decide⟩ ||| bit8 (f ⟨3, by decide⟩) ⟨3, by decide⟩ |||
  bit8 (f ⟨4, by decide⟩) ⟨4, by decide⟩ ||| bit8 (f ⟨5, by decide⟩) ⟨5, by decide⟩ |||
  bit8 (f ⟨6, by decide⟩) ⟨6, by decide⟩ ||| bit8 (f ⟨7, by decide⟩) ⟨7, by decide⟩

/-- XOR parity of the lowest `k` bits of a bitvector. -/
def parityPrefix {w : Nat} (v : BitVec w) : Nat → Bool
  | 0 => false
  | k + 1 => xor (parityPrefix v k) (v.getLsbD k)

def parity64 (v : DataWord) : Bool := parityPrefix v 64
def parity8 (v : ParityByte) : Bool := parityPrefix v 8

/-- Hamming weight (popcount) of the lowest `k` bits of a bitvector. -/
def popcountPrefix {w : Nat} (v : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => popcountPrefix v k + if v.getLsbD k then 1 else 0

def popcount8 (v : ParityByte) : Nat := popcountPrefix v 8
def popcount64 (v : DataWord) : Nat := popcountPrefix v 64

/-- Systematic 8-bit Hsiao parity byte `DIP[7:0]` computed from 64-bit data `DI[63:0]`. -/
def encodeParity (d : DataWord) : ParityByte :=
  ofBits8 (fun r : ParityIdx => parity64 (d &&& rowMask r))

/-- Systematic (72,64) encoder: appends 8-bit Hsiao parity to 64-bit payload. -/
def encode (d : DataWord) : Codeword72 := ⟨d, encodeParity d⟩

/-- 8-bit SEC/DED syndrome: `S = H * w^T = parity ^^^ encodeParity(data)`. -/
def syndrome (w : Codeword72) : ParityByte := w.parity ^^^ encodeParity w.data

def cwXor (a b : Codeword72) : Codeword72 := ⟨a.data ^^^ b.data, a.parity ^^^ b.parity⟩

/-- Standard basis vector `e_i` in `GF(2)^72` (`0..63` data bits, `64..71` parity bits). -/
def unitCw (i : BitIdx) : Codeword72 :=
  if i.val < 64 then ⟨1#64 <<< i.val, 0#8⟩ else ⟨0#64, 1#8 <<< (i.val - 64)⟩

def flipBit (w : Codeword72) (i : BitIdx) : Codeword72 := cwXor w (unitCw i)
def flipTwoBits (w : Codeword72) (i j : BitIdx) : Codeword72 := flipBit (flipBit w i) j

/-- Column `i` (`0..71`) of the 8x72 Hsiao parity-check matrix `H = [P | I_8]`. -/
def colVec (i : BitIdx) : ParityByte :=
  if i.val < 64 then ofBits8 (fun r : ParityIdx => (rowMask r).getLsbD i.val)
  else 1#8 <<< (i.val - 64)

def cwWeight (w : Codeword72) : Nat := popcount64 w.data + popcount8 w.parity

/-! ## Section 2: GF(2) Linearity of Parity, Encoding, and Syndrome -/

private theorem getLsbD_bit8 (b : Bool) (r : ParityIdx) (k : Nat) :
    (bit8 b r).getLsbD k = (r.val == k && b) := by
  cases b
  · simp [bit8]
  · by_cases heq : r.val = k
    · rw [← heq]; simp [bit8, r.isLt]
    · simp only [bit8, ↓reduceIte, BitVec.getLsbD_shiftLeft, Bool.and_true, beq_false_of_ne heq]
      by_cases hk : k < 8
      · by_cases hle : r.val ≤ k
        · have hnz : k - r.val ≠ 0 := by omega
          simp [hk, hnz]
        · simp [hk, hle]
      · simp [hk]

private theorem getLsbD_ofBits8 (f : ParityIdx → Bool) (r : Nat) (hr : r < 8) :
    (ofBits8 f).getLsbD r = f ⟨r, hr⟩ := by
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [ofBits8, BitVec.getLsbD_or, getLsbD_bit8]; simp

private theorem bv8_xor_eq_zero_iff (a b : ParityByte) : a ^^^ b = 0#8 ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · intro h; subst h; exact BitVec.xor_self

theorem flipBit_involutive (w : Codeword72) (i : BitIdx) : flipBit (flipBit w i) i = w := by
  cases w with | mk d p => simp only [flipBit, cwXor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem flipTwoBits_comm (w : Codeword72) (i j : BitIdx) :
    flipTwoBits w i j = flipTwoBits w j i := by
  cases w with
  | mk d p =>
    simp only [flipTwoBits, flipBit, cwXor]; congr 1
    · rw [BitVec.xor_assoc, BitVec.xor_comm (unitCw i).data (unitCw j).data, ← BitVec.xor_assoc]
    · rw [BitVec.xor_assoc, BitVec.xor_comm (unitCw i).parity (unitCw j).parity, ← BitVec.xor_assoc]

theorem parityPrefix_zero {w : Nat} (k : Nat) : parityPrefix (0#w) k = false := by
  induction k with | zero => rfl | succ n ih => simp [parityPrefix, ih]

theorem parityPrefix_xor {w : Nat} (a b : BitVec w) (k : Nat) :
    parityPrefix (a ^^^ b) k = xor (parityPrefix a k) (parityPrefix b k) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [parityPrefix, BitVec.getLsbD_xor, ih]
    cases parityPrefix a n <;> cases parityPrefix b n <;>
      cases a.getLsbD n <;> cases b.getLsbD n <;> rfl

theorem parity64_xor (a b : DataWord) :
    parity64 (a ^^^ b) = xor (parity64 a) (parity64 b) := parityPrefix_xor a b 64

theorem parity8_xor (a b : ParityByte) :
    parity8 (a ^^^ b) = xor (parity8 a) (parity8 b) := parityPrefix_xor a b 8

theorem parityPrefix_singleBit_lt {w : Nat} (m : BitVec w) (idx k : Nat)
    (hidx : idx < w) (hk : k ≤ idx) : parityPrefix ((1#w <<< idx) &&& m) k = false := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hlt : n < w := by omega
    have hge : ¬(idx ≤ n) := by omega
    have hbit : ((1#w <<< idx) &&& m).getLsbD n = false := by simp [hlt, hge]
    simp [parityPrefix, ih (by omega), hbit]

theorem parityPrefix_singleBit_ge {w : Nat} (m : BitVec w) (idx k : Nat)
    (hidx : idx < w) (hk : idx < k) (hkw : k ≤ w) :
    parityPrefix ((1#w <<< idx) &&& m) k = m.getLsbD idx := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases h : n = idx
    · subst h
      have hprev := parityPrefix_singleBit_lt m n n hidx (Nat.le_refl n)
      have hbit : ((1#w <<< n) &&& m).getLsbD n = m.getLsbD n := by simp [hidx]
      simp [parityPrefix, hprev, hbit]
    · have hgt : idx < n := by omega
      have hnw : n < w := by omega
      have hnz : n - idx ≠ 0 := by omega
      have hbit : ((1#w <<< idx) &&& m).getLsbD n = false := by simp [hnw, hnz]
      simp [parityPrefix, ih hgt (by omega), hbit]

theorem parity64_singleBit_and (m : DataWord) (idx : Nat) (hidx : idx < 64) :
    parity64 ((1#64 <<< idx) &&& m) = m.getLsbD idx :=
  parityPrefix_singleBit_ge m idx 64 hidx hidx (Nat.le_refl 64)

theorem encodeParity_zero : encodeParity 0#64 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp [encodeParity, getLsbD_ofBits8 _ r hr, parity64, parityPrefix_zero]

theorem encodeParity_xor (d1 d2 : DataWord) :
    encodeParity (d1 ^^^ d2) = encodeParity d1 ^^^ encodeParity d2 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  have hand : (d1 ^^^ d2) &&& rowMask ⟨r, hr⟩ =
      (d1 &&& rowMask ⟨r, hr⟩) ^^^ (d2 &&& rowMask ⟨r, hr⟩) := by
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases d1.getLsbD j <;> cases d2.getLsbD j <;> cases (rowMask ⟨r, hr⟩).getLsbD j <;> rfl
  simp [encodeParity, BitVec.getLsbD_xor, getLsbD_ofBits8 _ r hr, hand, parity64_xor]

theorem syndrome_xor (a b : Codeword72) : syndrome (cwXor a b) = syndrome a ^^^ syndrome b := by
  simp only [syndrome, cwXor, encodeParity_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
  cases a.parity.getLsbD i <;> cases b.parity.getLsbD i <;>
    cases (encodeParity a.data).getLsbD i <;> cases (encodeParity b.data).getLsbD i <;> rfl

/-- Zero syndrome holds for every encoded codeword. -/
theorem syndrome_encode (d : DataWord) : syndrome (encode d) = 0#8 := by
  simp [syndrome, encode, BitVec.xor_self]

/-- Zero syndrome iff valid codeword (no error): `syndrome w = 0 ↔ w = encode w.data`. -/
theorem syndrome_eq_zero_iff (w : Codeword72) : syndrome w = 0#8 ↔ w = encode w.data := by
  cases w with | mk d p =>
    simp only [syndrome, encode, Codeword72.mk.injEq, true_and]
    exact bv8_xor_eq_zero_iff p (encodeParity d)

theorem syndrome_encode_xor (d : DataWord) (e : Codeword72) :
    syndrome (cwXor (encode d) e) = syndrome e := by
  rw [syndrome_xor, syndrome_encode, BitVec.zero_xor]

theorem syndrome_unitCw (i : BitIdx) : syndrome (unitCw i) = colVec i := by
  unfold syndrome unitCw colVec; split
  · rename_i hlt; simp only [BitVec.zero_xor]
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    simp [encodeParity, getLsbD_ofBits8 _ r hr, parity64_singleBit_and _ i.val hlt]
  · simp [encodeParity_zero, BitVec.xor_zero]

theorem syndrome_flipBit (w : Codeword72) (i : BitIdx) :
    syndrome (flipBit w i) = syndrome w ^^^ colVec i := by
  rw [flipBit, syndrome_xor, syndrome_unitCw]

theorem syndrome_flipBit_valid (d : DataWord) (i : BitIdx) :
    syndrome (flipBit (encode d) i) = colVec i := by
  rw [syndrome_flipBit, syndrome_encode, BitVec.zero_xor]

theorem syndrome_flipTwoBits_valid (d : DataWord) (i j : BitIdx) :
    syndrome (flipTwoBits (encode d) i j) = colVec i ^^^ colVec j := by
  rw [flipTwoBits, syndrome_flipBit, syndrome_flipBit_valid]

/-! ## Section 3: O(1) Syndrome Inverse & Kernel-Verified Matrix Properties -/

/-- Direct O(1) inverse map from an 8-bit odd-weight syndrome to its unique `Fin 72` bit index. -/
def decodeSyndromeBit (s : ParityByte) : Option BitIdx :=
  match s.toNat with
  | 0x07 => some ⟨0, by decide⟩ | 0x0b => some ⟨1, by decide⟩ | 0x0d => some ⟨2, by decide⟩
  | 0x0e => some ⟨3, by decide⟩ | 0x13 => some ⟨4, by decide⟩ | 0x15 => some ⟨5, by decide⟩
  | 0x16 => some ⟨6, by decide⟩ | 0x19 => some ⟨7, by decide⟩ | 0x1a => some ⟨8, by decide⟩
  | 0x1c => some ⟨9, by decide⟩ | 0x23 => some ⟨10, by decide⟩ | 0x25 => some ⟨11, by decide⟩
  | 0x26 => some ⟨12, by decide⟩ | 0x29 => some ⟨13, by decide⟩ | 0x2a => some ⟨14, by decide⟩
  | 0x2c => some ⟨15, by decide⟩ | 0x31 => some ⟨16, by decide⟩ | 0x32 => some ⟨17, by decide⟩
  | 0x34 => some ⟨18, by decide⟩ | 0x38 => some ⟨19, by decide⟩ | 0x43 => some ⟨20, by decide⟩
  | 0x45 => some ⟨21, by decide⟩ | 0x46 => some ⟨22, by decide⟩ | 0x49 => some ⟨23, by decide⟩
  | 0x4a => some ⟨24, by decide⟩ | 0x4c => some ⟨25, by decide⟩ | 0x51 => some ⟨26, by decide⟩
  | 0x52 => some ⟨27, by decide⟩ | 0x54 => some ⟨28, by decide⟩ | 0x58 => some ⟨29, by decide⟩
  | 0x61 => some ⟨30, by decide⟩ | 0x62 => some ⟨31, by decide⟩ | 0x64 => some ⟨32, by decide⟩
  | 0x68 => some ⟨33, by decide⟩ | 0x70 => some ⟨34, by decide⟩ | 0x83 => some ⟨35, by decide⟩
  | 0x85 => some ⟨36, by decide⟩ | 0x86 => some ⟨37, by decide⟩ | 0x89 => some ⟨38, by decide⟩
  | 0x8a => some ⟨39, by decide⟩ | 0x8c => some ⟨40, by decide⟩ | 0x91 => some ⟨41, by decide⟩
  | 0x92 => some ⟨42, by decide⟩ | 0x94 => some ⟨43, by decide⟩ | 0x98 => some ⟨44, by decide⟩
  | 0xa1 => some ⟨45, by decide⟩ | 0xa2 => some ⟨46, by decide⟩ | 0xa4 => some ⟨47, by decide⟩
  | 0xa8 => some ⟨48, by decide⟩ | 0xb0 => some ⟨49, by decide⟩ | 0xc1 => some ⟨50, by decide⟩
  | 0xc2 => some ⟨51, by decide⟩ | 0xc4 => some ⟨52, by decide⟩ | 0xc8 => some ⟨53, by decide⟩
  | 0xd0 => some ⟨54, by decide⟩ | 0xe0 => some ⟨55, by decide⟩ | 0xf8 => some ⟨56, by decide⟩
  | 0xf1 => some ⟨57, by decide⟩ | 0xe3 => some ⟨58, by decide⟩ | 0xc7 => some ⟨59, by decide⟩
  | 0x8f => some ⟨60, by decide⟩ | 0x1f => some ⟨61, by decide⟩ | 0x3e => some ⟨62, by decide⟩
  | 0x7c => some ⟨63, by decide⟩ | 0x01 => some ⟨64, by decide⟩ | 0x02 => some ⟨65, by decide⟩
  | 0x04 => some ⟨66, by decide⟩ | 0x08 => some ⟨67, by decide⟩ | 0x10 => some ⟨68, by decide⟩
  | 0x20 => some ⟨69, by decide⟩ | 0x40 => some ⟨70, by decide⟩ | 0x80 => some ⟨71, by decide⟩
  | _ => none

theorem popcount8_mod2_eq_parity8 (v : ParityByte) :
    (popcount8 v % 2 == 1) = parity8 v := by revert v; decide

theorem popcount8_mod2_eq_one_iff (v : ParityByte) :
    popcount8 v % 2 = 1 ↔ parity8 v = true := by
  have h := popcount8_mod2_eq_parity8 v
  constructor
  · intro h1; rw [← h, h1]; rfl
  · intro h1; rw [h1] at h; exact beq_iff_eq.mp h

theorem popcount8_mod2_eq_zero_iff (v : ParityByte) :
    popcount8 v % 2 = 0 ↔ parity8 v = false := by
  have h := popcount8_mod2_eq_parity8 v
  have hlt : popcount8 v % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h0; rw [← h, h0]; rfl
  · intro h0; rw [h0] at h
    have hne : popcount8 v % 2 ≠ 1 := by intro h1; rw [h1] at h; contradiction
    omega

/-- Left-inverse witness: `decodeSyndromeBit (colVec i) = some i` for all 72 codeword bits. -/
theorem decodeSyndromeBit_colVec : ∀ i : BitIdx, decodeSyndromeBit (colVec i) = some i := by decide

/-- All 72 columns of `H = [P | I_8]` are pairwise distinct (derived from left inverse). -/
theorem colVec_injective (i j : BitIdx) (h : colVec i = colVec j) : i = j := by
  have hi := decodeSyndromeBit_colVec i
  have hj := decodeSyndromeBit_colVec j
  rw [h, hj] at hi; exact Option.some.inj hi.symm

/-- Every column of `H = [P | I_8]` is non-zero and has odd Hamming weight. -/
theorem colVec_ne_zero : ∀ i : BitIdx, colVec i ≠ 0#8 := by decide
theorem colVec_odd_parity : ∀ i : BitIdx, parity8 (colVec i) = true := by decide
theorem colVec_odd_weight (i : BitIdx) : popcount8 (colVec i) % 2 = 1 :=
  (popcount8_mod2_eq_one_iff (colVec i)).mpr (colVec_odd_parity i)

/-- Hsiao optimality: every parity row has weight 26 in `P` (27 total ones in `H`). -/
theorem rowMask_balanced_26 : ∀ r : ParityIdx, popcount64 (rowMask r) = 26 := by decide
theorem parity_col_weight_one : ∀ r : ParityIdx, popcount8 (colVec ⟨64 + r.val, by omega⟩) = 1 := by decide
theorem data_col_weight_ge_three : ∀ i : DataIdx, popcount8 (colVec ⟨i.val, by omega⟩) ≥ 3 := by decide

/-! ## Section 4: Core SEC/DED Syndrome & Minimum-Distance (`d_min = 4`) Theorems -/

theorem single_flip_syndrome_ne_zero (d : DataWord) (i : BitIdx) :
    syndrome (flipBit (encode d) i) ≠ 0#8 := by
  rw [syndrome_flipBit_valid]; exact colVec_ne_zero i

theorem single_flip_syndrome_odd_weight (d : DataWord) (i : BitIdx) :
    popcount8 (syndrome (flipBit (encode d) i)) % 2 = 1 := by
  rw [syndrome_flipBit_valid]; exact colVec_odd_weight i

theorem single_flip_syndrome_unique (d : DataWord) (i j : BitIdx)
    (h : syndrome (flipBit (encode d) i) = syndrome (flipBit (encode d) j)) : i = j := by
  rw [syndrome_flipBit_valid, syndrome_flipBit_valid] at h; exact colVec_injective i j h

theorem double_flip_syndrome_ne_zero (d : DataWord) (i j : BitIdx) (hne : i ≠ j) :
    syndrome (flipTwoBits (encode d) i j) ≠ 0#8 := by
  rw [syndrome_flipTwoBits_valid]; intro h
  exact hne (colVec_injective i j ((bv8_xor_eq_zero_iff (colVec i) (colVec j)).mp h))

theorem double_flip_syndrome_even_weight (d : DataWord) (i j : BitIdx) :
    popcount8 (syndrome (flipTwoBits (encode d) i j)) % 2 = 0 := by
  rw [syndrome_flipTwoBits_valid]; apply (popcount8_mod2_eq_zero_iff _).mpr
  rw [parity8_xor, colVec_odd_parity i, colVec_odd_parity j]; rfl

theorem double_flip_disjoint_from_single (d : DataWord) (i j k : BitIdx) :
    syndrome (flipTwoBits (encode d) i j) ≠ syndrome (flipBit (encode d) k) := by
  intro h
  have heven := double_flip_syndrome_even_weight d i j
  have hodd := single_flip_syndrome_odd_weight d k
  rw [h] at heven; omega

/-- No triple-bit flip yields zero syndrome (odd + odd + odd = odd ≠ 0), so `d_min ≥ 4`. -/
theorem triple_flip_syndrome_ne_zero (d : DataWord) (i j k : BitIdx) :
    syndrome (flipBit (flipTwoBits (encode d) i j) k) ≠ 0#8 := by
  rw [syndrome_flipBit, syndrome_flipTwoBits_valid]; intro h
  have hp := congrArg parity8 h
  rw [parity8_xor, parity8_xor, colVec_odd_parity i, colVec_odd_parity j, colVec_odd_parity k] at hp
  simp [parity8, parityPrefix] at hp

/-- Tightness witness for `d_min = 4`: `encode 1#64` has syndrome `0` and Hamming weight `4`. -/
theorem min_distance_tight_witness_4 :
    syndrome (encode 1#64) = 0#8 ∧ cwWeight (encode 1#64) = 4 := by
  refine ⟨syndrome_encode 1#64, ?_⟩
  have hpar : encodeParity 1#64 = colVec ⟨0, by decide⟩ := by
    have h := syndrome_unitCw ⟨0, by decide⟩
    simp only [syndrome, unitCw, show (0 : Nat) < 64 by decide, ↓reduceIte, BitVec.zero_xor] at h
    exact h
  simp only [cwWeight, encode, hpar]; decide

/-! ## Section 5: Verified SEC/DED Decoder (`SBITERR`/`DBITERR`) & UG473 Fault Injection -/

inductive EccStatus where
  | noError | singleDataError | singleParityError | doubleError | multiBitError
  deriving DecidableEq, Repr

structure DecodeResult where
  word : Codeword72
  status : EccStatus
  sbiterr : Bool
  dbiterr : Bool
  syn : ParityByte
  errBit : Option BitIdx
  deriving DecidableEq, Repr

/-- Full Hsiao (72,64) SEC/DED decoder mirroring `RAMB36E1` `SBITERR` / `DBITERR`. -/
def decode (w : Codeword72) : DecodeResult :=
  let s := syndrome w
  if s == 0#8 then ⟨w, .noError, false, false, 0#8, none⟩
  else if !(parity8 s) then ⟨w, .doubleError, false, true, s, none⟩
  else match decodeSyndromeBit s with
    | some i =>
      let st := if i.val < 64 then EccStatus.singleDataError else EccStatus.singleParityError
      ⟨flipBit w i, st, true, false, s, some i⟩
    | none => ⟨w, .multiBitError, false, true, s, none⟩

theorem decode_encode_no_error (d : DataWord) :
    decode (encode d) = ⟨encode d, .noError, false, false, 0#8, none⟩ := by
  simp [decode, syndrome_encode]

theorem decode_single_bit_exact_recovery (d : DataWord) (i : BitIdx) :
    let res := decode (flipBit (encode d) i)
    res.word = encode d ∧ res.sbiterr = true ∧ res.dbiterr = false ∧
    res.syn = colVec i ∧ res.errBit = some i ∧
    res.status = (if i.val < 64 then .singleDataError else .singleParityError) := by
  have hne : (colVec i == 0#8) = false := beq_false_of_ne (colVec_ne_zero i)
  simp [decode, syndrome_flipBit_valid, hne, colVec_odd_parity i, decodeSyndromeBit_colVec i,
    flipBit_involutive]

theorem decode_double_bit_detected (d : DataWord) (i j : BitIdx) (hne : i ≠ j) :
    let res := decode (flipTwoBits (encode d) i j)
    res.status = .doubleError ∧ res.sbiterr = false ∧ res.dbiterr = true ∧
    res.syn = colVec i ^^^ colVec j ∧ res.errBit = none := by
  have hsyn_ne : (colVec i ^^^ colVec j == 0#8) = false := by
    apply beq_false_of_ne; have h := double_flip_syndrome_ne_zero d i j hne
    rwa [syndrome_flipTwoBits_valid] at h
  have hpar : parity8 (colVec i ^^^ colVec j) = false := by
    rw [parity8_xor, colVec_odd_parity i, colVec_odd_parity j]; rfl
  simp [decode, syndrome_flipTwoBits_valid, hsyn_ne, hpar]

/-- Xilinx UG473 `RAMB36E1` `INJECTSBITERR` (`D[30]`) is always corrected back to `encode d`. -/
theorem ug473_inject_sbiterr_corrected (d : DataWord) :
    (decode (flipBit (encode d) ⟨30, by decide⟩)).word = encode d ∧
    (decode (flipBit (encode d) ⟨30, by decide⟩)).sbiterr = true ∧
    (decode (flipBit (encode d) ⟨30, by decide⟩)).dbiterr = false := by
  have h := decode_single_bit_exact_recovery d ⟨30, by decide⟩; exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Xilinx UG473 `RAMB36E1` `INJECTDBITERR` (`D[30]`, `D[62]`) is always flagged as `DBITERR`. -/
theorem ug473_inject_dbiterr_detected (d : DataWord) :
    (decode (flipTwoBits (encode d) ⟨30, by decide⟩ ⟨62, by decide⟩)).status = .doubleError ∧
    (decode (flipTwoBits (encode d) ⟨30, by decide⟩ ⟨62, by decide⟩)).sbiterr = false ∧
    (decode (flipTwoBits (encode d) ⟨30, by decide⟩ ⟨62, by decide⟩)).dbiterr = true := by
  have h := decode_double_bit_detected d ⟨30, by decide⟩ ⟨62, by decide⟩ (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## Section 6: Master Soundness Theorem & Zero-Trust Kernel Axiom Audit -/

/-- Master Kintex-7 `RAMB36E1` (72,64) Hsiao SEC/DED Parity-Check & Decoder Soundness Theorem. -/
theorem master_k7_bram36_ecc_secded_sound :
    (∀ w : Codeword72, syndrome w = 0#8 ↔ w = encode w.data) ∧
    (∀ d : DataWord, ∀ i : BitIdx,
      syndrome (flipBit (encode d) i) ≠ 0#8 ∧
      popcount8 (syndrome (flipBit (encode d) i)) % 2 = 1) ∧
    (∀ d : DataWord, ∀ i j : BitIdx,
      syndrome (flipBit (encode d) i) = syndrome (flipBit (encode d) j) → i = j) ∧
    (∀ d : DataWord, ∀ i j : BitIdx, i ≠ j →
      syndrome (flipTwoBits (encode d) i j) ≠ 0#8 ∧
      popcount8 (syndrome (flipTwoBits (encode d) i j)) % 2 = 0) ∧
    (∀ d : DataWord, ∀ i : BitIdx,
      (decode (flipBit (encode d) i)).word = encode d ∧
      (decode (flipBit (encode d) i)).sbiterr = true ∧
      (decode (flipBit (encode d) i)).dbiterr = false) ∧
    (∀ d : DataWord, ∀ i j : BitIdx, i ≠ j →
      (decode (flipTwoBits (encode d) i j)).status = .doubleError ∧
      (decode (flipTwoBits (encode d) i j)).dbiterr = true) := by
  refine ⟨syndrome_eq_zero_iff, ?_, single_flip_syndrome_unique, ?_, ?_, ?_⟩
  · intro d i; exact ⟨single_flip_syndrome_ne_zero d i, single_flip_syndrome_odd_weight d i⟩
  · intro d i j hne; exact ⟨double_flip_syndrome_ne_zero d i j hne, double_flip_syndrome_even_weight d i j⟩
  · intro d i; have h := decode_single_bit_exact_recovery d i; exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro d i j hne; have h := decode_double_bit_detected d i j hne; exact ⟨h.1, h.2.2.1⟩

/--
info: 'ZedK7Bram36EccSecded.master_k7_bram36_ecc_secded_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms master_k7_bram36_ecc_secded_sound

end ZedK7Bram36EccSecded
