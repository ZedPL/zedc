/-!
# Kintex-7 Frame Word-50 13-Bit Hamming SECDED ECC: Syndrome Linearity & Soundness

Standalone, zero-trust Lean 4 formal proof (`Init` only, zero imports, zero
escape hatches, zero warnings under `lean --trust=0 -DwarningAsError=true`)
of the Xilinx 7-Series (Kintex-7, UG470 / `prjxray` `icap_ecc`) Word-50
13-bit Hamming SECDED code used by ZedPL's Kintex-7 bitstream emitter and
verifier (`zed/backend/fpga_kintex7/kintex7_silicon_bit_format_helpers.zed`).

## Main Results
1. **GF(2) Linearity**: `frameEcc`, `storedEcc`, and `syndrome` are exact
   GF(2)-linear maps over the 3,232-bit configuration frame (`101 × 32` bits).
2. **Exact Single-Bit Impulse Response**: Flipping any bit `p : FramePos`
   (whether one of the 3,219 data/HCLK bits or one of the 13 Word-50 ECC bits)
   XORs the syndrome by `unitSyndrome p`.
3. **Syndrome Injectivity & Odd Parity**: Every `unitSyndrome p` is non-zero,
   has odd 13-bit parity (`parity13 (unitSyndrome p) = true`), and uniquely
   identifies `p` across all 3,232 bit positions (no collision between data
   bits and power-of-two Hamming check bits).
4. **SEC-DED Soundness & Minimum Distance 4**:
   - Clean frames classify as `.clean`.
   - Any single-bit error is uniquely located by `decodeSyndrome` and
     restored bit-for-bit by `correctFrame`.
   - Any two-bit error is guaranteed to classify as `.doubleBitError` and is
     never misclassified or miscorrected.
   - No non-zero valid codeword has Hamming weight 1, 2, or 3 (`d_min ≥ 4`).
5. **Silicon Golden Vectors**: Kernel-verified agreement with `prjxray` /
   `kintex7_silicon_bit_format_helpers.zed` (`0x1320`, `0x0320`, `0x09AD`,
   `0x19AC`).
-/

namespace W104K7EccWord50Sound

/-! ## Section 1: Frame Geometry & GF(2) Vector Space Structure -/

/-- Number of 32-bit words per Xilinx 7-Series configuration frame. -/
def FRAME_WORDS : Nat := 101

/-- Word index holding the 13-bit Hamming SECDED ECC in bits `[12:0]`. -/
def WORD50_IDX : Fin 101 := ⟨50, by decide⟩

/-- Mask preserving HCLK data bits `[31:13]` of Word 50 and clearing ECC `[12:0]`. -/
def WORD50_DATA_MASK : BitVec 32 := 0xFFFFE000#32

/-- Bit 12 (`0x1000`) holds the overall even-parity extension bit. -/
def OVERALL_PARITY_BIT : BitVec 13 := 0x1000#13

/-- A bit coordinate inside a 101-word × 32-bit configuration frame (3,232 bits). -/
structure FramePos where
  word : Fin 101
  bit  : Fin 32
  deriving DecidableEq, Repr

theorem FramePos.ext {p q : FramePos} (hw : p.word = q.word) (hb : p.bit = q.bit) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact ⟨hw, hb⟩

/-- True iff `p` is one of the 13 stored ECC check bits (`word = 50`, `bit < 13`). -/
def isEccPos (p : FramePos) : Bool :=
  p.word.val == 50 && p.bit.val < 13

/-- True iff `p` is one of the 3,219 payload/HCLK data bits. -/
def isDataPos (p : FramePos) : Bool :=
  !(isEccPos p)

/-- A 101-word Xilinx 7-Series configuration frame. -/
structure Frame where
  words : Fin 101 → BitVec 32

theorem Frame.ext {f g : Frame} (h : ∀ w, f.words w = g.words w) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext w; exact h w

/-- All-zero configuration frame. -/
def zeroFrame : Frame := ⟨fun _ => 0#32⟩

/-- Pointwise GF(2) addition (bitwise XOR) on configuration frames. -/
def frameXor (f g : Frame) : Frame :=
  ⟨fun w => f.words w ^^^ g.words w⟩

/-- Single-bit 32-bit mask with bit `b` set. -/
def unitBit32 (b : Fin 32) : BitVec 32 :=
  1#32 <<< b.val

/-- Unit basis frame with exactly one bit set at position `p`. -/
def unitFrame (p : FramePos) : Frame :=
  ⟨fun w => if w = p.word then unitBit32 p.bit else 0#32⟩

/-- Flips a single bit at position `p` in frame `f`. -/
def flipBit (f : Frame) (p : FramePos) : Frame :=
  frameXor f (unitFrame p)

/-- Reads the Boolean value of bit `p` in frame `f`. -/
def getBit (f : Frame) (p : FramePos) : Bool :=
  (f.words p.word).getLsbD p.bit.val

theorem frameXor_zero_left (f : Frame) : frameXor zeroFrame f = f := by
  apply Frame.ext; intro w
  simp only [frameXor, zeroFrame, BitVec.zero_xor]

theorem frameXor_zero_right (f : Frame) : frameXor f zeroFrame = f := by
  apply Frame.ext; intro w
  simp only [frameXor, zeroFrame, BitVec.xor_zero]

theorem frameXor_self (f : Frame) : frameXor f f = zeroFrame := by
  apply Frame.ext; intro w
  simp only [frameXor, zeroFrame, BitVec.xor_self]

theorem frameXor_comm (f g : Frame) : frameXor f g = frameXor g f := by
  apply Frame.ext; intro w
  exact BitVec.xor_comm (f.words w) (g.words w)

theorem frameXor_assoc (f g h : Frame) :
    frameXor (frameXor f g) h = frameXor f (frameXor g h) := by
  apply Frame.ext; intro w
  exact BitVec.xor_assoc (f.words w) (g.words w) (h.words w)

theorem flipBit_involutive (f : Frame) (p : FramePos) :
    flipBit (flipBit f p) p = f := by
  rw [flipBit, flipBit, frameXor_assoc, frameXor_self, frameXor_zero_right]

theorem flipBit_comm (f : Frame) (p q : FramePos) :
    flipBit (flipBit f p) q = flipBit (flipBit f q) p := by
  rw [flipBit, flipBit, flipBit, flipBit, frameXor_assoc, frameXor_assoc,
      frameXor_comm (unitFrame p) (unitFrame q)]

private theorem one_bitvec_getLsbD (w i : Nat) :
    (1#w).getLsbD i = (decide (i < w) && decide (i = 0)) := by
  cases i with
  | zero =>
    by_cases hw : 0 < w
    · simp [hw]
    · simp [hw]
  | succ k =>
    simp only [BitVec.getLsbD_ofNat, Nat.succ_ne_zero, decide_false, Bool.and_false]
    have htb : Nat.testBit 1 (k + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have hpow : 1 < 2 ^ (k + 1) := by
        have h1 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdiv : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hpow
      rw [hdiv]; rfl
    rw [htb, Bool.and_false]

private theorem bitvec_getLsbD_ge {w : Nat} (v : BitVec w) (i : Nat) (h : w ≤ i) :
    v.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
  have hlt : v.toNat < 2 ^ i := Nat.lt_of_lt_of_le v.isLt hpow
  have hdiv : v.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
  rw [hdiv]; rfl

theorem unitBit32_getLsbD (b : Fin 32) (i : Nat) :
    (unitBit32 b).getLsbD i = (decide (i < 32) && decide (i = b.val)) := by
  simp only [unitBit32, BitVec.getLsbD_shiftLeft, one_bitvec_getLsbD]
  by_cases hi : i < 32
  · by_cases hge : b.val ≤ i
    · have hsublt : i - b.val < 32 := by omega
      by_cases heq : i = b.val
      · subst heq; simp [hi]
      · have hne : i - b.val ≠ 0 := by omega
        simp [hi, hsublt, heq, hne]
    · have hne : i ≠ b.val := by omega
      simp [hi, hge, hne]
  · simp [hi]

theorem getBit_flipBit_self (f : Frame) (p : FramePos) :
    getBit (flipBit f p) p = !(getBit f p) := by
  simp only [getBit, flipBit, frameXor, unitFrame, ite_true, BitVec.getLsbD_xor,
    unitBit32_getLsbD, p.bit.isLt, decide_true, Bool.and_self, Bool.xor_true]

theorem getBit_flipBit_ne (f : Frame) (p q : FramePos) (hne : p ≠ q) :
    getBit (flipBit f p) q = getBit f q := by
  simp only [getBit, flipBit, frameXor, unitFrame, BitVec.getLsbD_xor]
  by_cases hw : q.word = p.word
  · have hb : q.bit.val ≠ p.bit.val := by
      intro hbv
      apply hne
      exact FramePos.ext hw.symm (Fin.ext hbv.symm)
    simp only [hw, ite_true, unitBit32_getLsbD, hb, decide_false, Bool.and_false, Bool.xor_false]
  · simp [hw]

private theorem bitvec_and_xor_right {w : Nat} (a b c : BitVec w) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem word50_data_mask_lo (i : Nat) (h13 : i < 13) :
    WORD50_DATA_MASK.getLsbD i = false := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
         i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem word50_data_mask_hi (i : Nat) (hlo : 13 ≤ i) (hhi : i < 32) :
    WORD50_DATA_MASK.getLsbD i = true := by
  have : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
         i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
         i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Section 2: Xilinx Series-7 Word-50 13-Bit `icap_ecc` Encoder & GF(2) Linearity -/

/--
  Xilinx 7-Series `icap_ecc` per-word base offset (UG470 / `prjxray`).
  Skips `[1024..1055]` at word 7 and `[2048..2079]` at word 38 so data-bit
  syndromes never collide with the 12 power-of-two Hamming check-bit syndromes.
-/
def wordBaseOffset (w : Nat) : Nat :=
  if w > 37 then w * 32 + 4960
  else if w > 6 then w * 32 + 4928
  else w * 32 + 4896

/-- Natural-number 13-bit code assigned to frame word `w`, bit `b`. -/
def bitCodeNat (w b : Nat) : Nat :=
  wordBaseOffset w + b

/-- 13-bit code vector assigned to frame word `w`, bit `b`. -/
def bitCode13 (w b : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (bitCodeNat w b)

/-- Masks out ECC bits `[12:0]` on Word 50 while leaving all other words intact. -/
def maskWord50 (w : Fin 101) (data : BitVec 32) : BitVec 32 :=
  if w.val = 50 then data &&& WORD50_DATA_MASK else data

/-- Folds bits `0 .. k-1` of a masked 32-bit word into the 13-bit raw ECC accumulator. -/
def wordEccFold (w : Nat) (masked : BitVec 32) : Nat → BitVec 13
  | 0 => 0#13
  | b + 1 =>
    let acc := wordEccFold w masked b
    if masked.getLsbD b then acc ^^^ bitCode13 w b else acc

/-- 13-bit raw `icap_ecc` contribution of a single frame word `w`. -/
def wordEcc (w : Fin 101) (data : BitVec 32) : BitVec 13 :=
  wordEccFold w.val (maskWord50 w data) 32

/-- Folds words `0 .. n-1` of frame `f` into the 13-bit raw `icap_ecc` accumulator. -/
def rawFrameEccFold (f : Frame) : Nat → BitVec 13
  | 0 => 0#13
  | k + 1 =>
    let acc := rawFrameEccFold f k
    if h : k < 101 then acc ^^^ wordEcc ⟨k, h⟩ (f.words ⟨k, h⟩) else acc

/-- Unfinalized 13-bit raw `icap_ecc` XOR sum across all 101 frame words. -/
def rawFrameEcc (f : Frame) : BitVec 13 :=
  rawFrameEccFold f 101

/-- XOR parity of bits `0 .. n-1` of a 13-bit vector. -/
def parityBits (v : BitVec 13) : Nat → Bool
  | 0 => false
  | n + 1 => xor (parityBits v n) (v.getLsbD n)

/-- XOR parity of the 12 Hamming parity bits `[11:0]`. -/
def parity12 (v : BitVec 13) : Bool :=
  parityBits v 12

/-- Total XOR parity of all 13 bits `[12:0]` (odd iff single/odd-weight error). -/
def parity13 (v : BitVec 13) : Bool :=
  parityBits v 13

/-- Finalizes raw `icap_ecc` by XORing `parity12 raw` into bit 12 (`0x1000`). -/
def finalizeEcc (raw : BitVec 13) : BitVec 13 :=
  raw ^^^ (if parity12 raw then OVERALL_PARITY_BIT else 0#13)

/-- Final 13-bit Word-50 Hamming SECDED ECC for a 101-word frame. -/
def frameEcc (f : Frame) : BitVec 13 :=
  finalizeEcc (rawFrameEcc f)

/-- Stamps `frameEcc f` into Word 50 bits `[12:0]`, preserving all data/HCLK bits. -/
def stampEcc (f : Frame) : Frame :=
  ⟨fun w =>
    if w = WORD50_IDX then
      (f.words w &&& WORD50_DATA_MASK) ||| (frameEcc f).setWidth 32
    else
      f.words w⟩

theorem maskWord50_xor (w : Fin 101) (a b : BitVec 32) :
    maskWord50 w (a ^^^ b) = maskWord50 w a ^^^ maskWord50 w b := by
  simp only [maskWord50]
  split
  · exact bitvec_and_xor_right a b WORD50_DATA_MASK
  · rfl

theorem maskWord50_zero (w : Fin 101) : maskWord50 w 0#32 = 0#32 := by
  simp only [maskWord50]
  split
  · exact BitVec.zero_and
  · rfl

theorem wordEccFold_zero (w : Nat) : ∀ k, wordEccFold w 0#32 k = 0#13
  | 0 => rfl
  | b + 1 => by
    simp only [wordEccFold, wordEccFold_zero w b, BitVec.getLsbD_zero, Bool.false_eq_true,
      ite_false]

theorem wordEccFold_xor (w : Nat) (a b : BitVec 32) :
    ∀ k, wordEccFold w (a ^^^ b) k = wordEccFold w a k ^^^ wordEccFold w b k
  | 0 => by simp [wordEccFold]
  | k + 1 => by
    simp only [wordEccFold, wordEccFold_xor w a b k, BitVec.getLsbD_xor]
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k
    · simp
    · simp only [Bool.false_xor, Bool.false_eq_true, ite_false, ite_true]
      exact BitVec.xor_assoc _ _ _
    · simp only [Bool.xor_false, Bool.false_eq_true, ite_false, ite_true]
      rw [BitVec.xor_assoc, BitVec.xor_comm (wordEccFold w b k), ← BitVec.xor_assoc]
    · simp only [Bool.xor_self, Bool.false_eq_true, ite_false, ite_true]
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc (bitCode13 w k),
          BitVec.xor_comm (bitCode13 w k), BitVec.xor_assoc,
          BitVec.xor_self, BitVec.xor_zero]

theorem wordEcc_zero (w : Fin 101) : wordEcc w 0#32 = 0#13 := by
  simp only [wordEcc, maskWord50_zero, wordEccFold_zero]

theorem wordEcc_xor (w : Fin 101) (a b : BitVec 32) :
    wordEcc w (a ^^^ b) = wordEcc w a ^^^ wordEcc w b := by
  simp only [wordEcc, maskWord50_xor, wordEccFold_xor]

theorem rawFrameEccFold_zero : ∀ n, rawFrameEccFold zeroFrame n = 0#13
  | 0 => rfl
  | k + 1 => by
    simp only [rawFrameEccFold]
    rw [rawFrameEccFold_zero k]
    split
    · simp [zeroFrame, wordEcc_zero]
    · rfl

theorem rawFrameEccFold_xor (f g : Frame) :
    ∀ n, rawFrameEccFold (frameXor f g) n = rawFrameEccFold f n ^^^ rawFrameEccFold g n
  | 0 => by simp [rawFrameEccFold]
  | k + 1 => by
    simp only [rawFrameEccFold, rawFrameEccFold_xor f g k]
    split
    · simp only [frameXor, wordEcc_xor]
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc (rawFrameEccFold g k),
          BitVec.xor_comm (rawFrameEccFold g k), BitVec.xor_assoc, ← BitVec.xor_assoc]
    · rfl

theorem rawFrameEcc_zero : rawFrameEcc zeroFrame = 0#13 :=
  rawFrameEccFold_zero 101

theorem rawFrameEcc_xor (f g : Frame) :
    rawFrameEcc (frameXor f g) = rawFrameEcc f ^^^ rawFrameEcc g :=
  rawFrameEccFold_xor f g 101

theorem parityBits_zero : ∀ n, parityBits 0#13 n = false
  | 0 => rfl
  | n + 1 => by simp [parityBits, parityBits_zero n]

theorem parityBits_xor (a b : BitVec 13) :
    ∀ n, parityBits (a ^^^ b) n = xor (parityBits a n) (parityBits b n)
  | 0 => rfl
  | n + 1 => by
    simp only [parityBits, parityBits_xor a b n, BitVec.getLsbD_xor]
    cases parityBits a n <;> cases parityBits b n <;> cases a.getLsbD n <;> cases b.getLsbD n <;> rfl

theorem parity12_zero : parity12 0#13 = false := parityBits_zero 12
theorem parity13_zero : parity13 0#13 = false := parityBits_zero 13

theorem parity12_xor (a b : BitVec 13) :
    parity12 (a ^^^ b) = xor (parity12 a) (parity12 b) :=
  parityBits_xor a b 12

theorem parity13_xor (a b : BitVec 13) :
    parity13 (a ^^^ b) = xor (parity13 a) (parity13 b) :=
  parityBits_xor a b 13

theorem parity13_eq_parity12_xor_msb (v : BitVec 13) :
    parity13 v = xor (parity12 v) (v.getLsbD 12) := rfl

theorem finalizeEcc_zero : finalizeEcc 0#13 = 0#13 := by
  simp [finalizeEcc, parity12_zero]

theorem finalizeEcc_xor (a b : BitVec 13) :
    finalizeEcc (a ^^^ b) = finalizeEcc a ^^^ finalizeEcc b := by
  simp only [finalizeEcc, parity12_xor]
  cases parity12 a <;> cases parity12 b
  · simp
  · simp only [Bool.false_xor, Bool.false_eq_true, ite_false, ite_true, BitVec.xor_zero]
    exact BitVec.xor_assoc a b OVERALL_PARITY_BIT
  · simp only [Bool.xor_false, Bool.false_eq_true, ite_false, ite_true, BitVec.xor_zero]
    rw [BitVec.xor_assoc, BitVec.xor_comm b OVERALL_PARITY_BIT, ← BitVec.xor_assoc]
  · simp only [Bool.xor_self, Bool.false_eq_true, ite_false, ite_true, BitVec.xor_zero]
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc OVERALL_PARITY_BIT,
        BitVec.xor_comm OVERALL_PARITY_BIT, BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero]

/-- **Theorem (Encoder GF(2) Linearity)**: `frameEcc` is linear over frame XOR. -/
theorem frameEcc_xor (f g : Frame) :
    frameEcc (frameXor f g) = frameEcc f ^^^ frameEcc g := by
  simp only [frameEcc, rawFrameEcc_xor, finalizeEcc_xor]

theorem frameEcc_zero : frameEcc zeroFrame = 0#13 := by
  simp only [frameEcc, rawFrameEcc_zero, finalizeEcc_zero]

private theorem maskWord50_stamp (w : Fin 101) (data : BitVec 32) (e : BitVec 13) :
    maskWord50 w (if w = WORD50_IDX then (data &&& WORD50_DATA_MASK) ||| e.setWidth 32 else data) =
    maskWord50 w data := by
  by_cases hw : w = WORD50_IDX
  · subst hw
    simp only [maskWord50, WORD50_IDX, ite_true]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi,
      decide_true, Bool.true_and]
    by_cases h13 : i < 13
    · simp [word50_data_mask_lo i h13]
    · have hge : 13 ≤ i := by omega
      have he0 : e.getLsbD i = false := bitvec_getLsbD_ge e i hge
      simp [he0, word50_data_mask_hi i hge hi]
  · have hne : w.val ≠ 50 := fun h => hw (Fin.ext h)
    simp [maskWord50, hw, hne]

private theorem rawFrameEccFold_stampEcc (f : Frame) :
    ∀ n, rawFrameEccFold (stampEcc f) n = rawFrameEccFold f n
  | 0 => rfl
  | k + 1 => by
    simp only [rawFrameEccFold, rawFrameEccFold_stampEcc f k]
    split
    · simp only [stampEcc, wordEcc, maskWord50_stamp]
    · rfl

theorem frameEcc_stampEcc (f : Frame) : frameEcc (stampEcc f) = frameEcc f := by
  simp only [frameEcc, rawFrameEcc, rawFrameEccFold_stampEcc]

theorem stampEcc_idempotent (f : Frame) : stampEcc (stampEcc f) = stampEcc f := by
  apply Frame.ext; intro w
  have hecc := frameEcc_stampEcc f
  change (if w = WORD50_IDX then
      ((stampEcc f).words w &&& WORD50_DATA_MASK) ||| (frameEcc (stampEcc f)).setWidth 32
    else (stampEcc f).words w) = (stampEcc f).words w
  rw [hecc]
  simp only [stampEcc]
  by_cases hw : w = WORD50_IDX
  · subst hw
    simp only [ite_true]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
      decide_true, Bool.true_and]
    by_cases h13 : i < 13
    · simp [word50_data_mask_lo i h13]
    · have hge : 13 ≤ i := by omega
      have he0 : (frameEcc f).getLsbD i = false := bitvec_getLsbD_ge (frameEcc f) i hge
      simp [he0, word50_data_mask_hi i hge hi]
  · simp [hw]

theorem stampEcc_preserves_data (f : Frame) (p : FramePos) (hd : isDataPos p = true) :
    getBit (stampEcc f) p = getBit f p := by
  simp only [getBit, stampEcc]
  by_cases hw : p.word = WORD50_IDX
  · have hge13 : 13 ≤ p.bit.val := by
      simp only [isDataPos, isEccPos, hw, WORD50_IDX, beq_self_eq_true, Bool.true_and,
        Bool.not_eq_true', decide_eq_false_iff_not] at hd
      omega
    have hlt32 : p.bit.val < 32 := p.bit.isLt
    have hmask : WORD50_DATA_MASK.getLsbD p.bit.val = true :=
      word50_data_mask_hi p.bit.val hge13 hlt32
    have he0 : (frameEcc f).getLsbD p.bit.val = false :=
      bitvec_getLsbD_ge (frameEcc f) p.bit.val hge13
    simp only [hw, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hmask, he0, hlt32, decide_true, Bool.and_true, Bool.and_false, Bool.or_false]
  · simp [hw]

/-! ## Section 3: Syndrome Linearity & Exact Single-Bit Impulse Response -/

/-- Reads the stored 13-bit ECC field `frame[50][12:0]`. -/
def storedEcc (f : Frame) : BitVec 13 :=
  (f.words WORD50_IDX).setWidth 13

/-- 13-bit SECDED syndrome: XOR of stored Word-50 ECC and recomputed ECC. -/
def syndrome (f : Frame) : BitVec 13 :=
  storedEcc f ^^^ frameEcc f

/-- A frame is a valid codeword iff its 13-bit syndrome is zero. -/
def isValidCodeword (f : Frame) : Prop :=
  syndrome f = 0#13

theorem storedEcc_zero : storedEcc zeroFrame = 0#13 := rfl

theorem storedEcc_xor (f g : Frame) :
    storedEcc (frameXor f g) = storedEcc f ^^^ storedEcc g := by
  simp only [storedEcc, frameXor, BitVec.setWidth_xor]

theorem storedEcc_stampEcc (f : Frame) : storedEcc (stampEcc f) = frameEcc f := by
  simp only [storedEcc, stampEcc, ite_true]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi32 : i < 32 := by omega
  simp only [BitVec.getLsbD_setWidth, hi, hi32, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, word50_data_mask_lo i hi, Bool.and_false,
    Bool.false_or]

/-- **Theorem (Syndrome GF(2) Linearity)**: `syndrome (f ⊕ g) = syndrome f ⊕ syndrome g`. -/
theorem syndrome_xor (f g : Frame) :
    syndrome (frameXor f g) = syndrome f ^^^ syndrome g := by
  simp only [syndrome, storedEcc_xor, frameEcc_xor]
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc (storedEcc g),
      BitVec.xor_comm (storedEcc g), BitVec.xor_assoc, ← BitVec.xor_assoc]

theorem syndrome_zero : syndrome zeroFrame = 0#13 := by
  simp only [syndrome, storedEcc_zero, frameEcc_zero, BitVec.xor_self]

/-- **Theorem (Stamped Frame Validity)**: Stamping ECC always yields a zero-syndrome codeword. -/
theorem syndrome_stampEcc (f : Frame) : syndrome (stampEcc f) = 0#13 := by
  simp only [syndrome, storedEcc_stampEcc, frameEcc_stampEcc, BitVec.xor_self]

theorem stampEcc_isValid (f : Frame) : isValidCodeword (stampEcc f) :=
  syndrome_stampEcc f

/-- **Theorem (Single-Bit Flip Syndrome Superposition)**. -/
theorem syndrome_flipBit (f : Frame) (p : FramePos) :
    syndrome (flipBit f p) = syndrome f ^^^ syndrome (unitFrame p) :=
  syndrome_xor f (unitFrame p)

/-- **Theorem (Double-Bit Flip Syndrome Superposition)**. -/
theorem syndrome_flipBit_two (f : Frame) (p q : FramePos) :
    syndrome (flipBit (flipBit f p) q) =
      syndrome f ^^^ syndrome (unitFrame p) ^^^ syndrome (unitFrame q) := by
  rw [syndrome_flipBit, syndrome_flipBit]

/-- Closed-form 13-bit impulse syndrome for a single-bit error at position `p`. -/
def unitSyndrome (p : FramePos) : BitVec 13 :=
  if isEccPos p then
    1#13 <<< p.bit.val
  else
    finalizeEcc (bitCode13 p.word.val p.bit.val)

private theorem wordEccFold_unitBit32 (w : Nat) (b : Fin 32) :
    ∀ k, wordEccFold w (unitBit32 b) k = if b.val < k then bitCode13 w b.val else 0#13
  | 0 => by simp [wordEccFold]
  | k + 1 => by
    simp only [wordEccFold, wordEccFold_unitBit32 w b k, unitBit32_getLsbD]
    by_cases hlt : b.val < k
    · have hne : k ≠ b.val := by omega
      have hlt1 : b.val < k + 1 := by omega
      simp [hlt, hne, hlt1]
    · by_cases heq : k = b.val
      · simp [heq]
      · have hnot1 : ¬ (b.val < k + 1) := by omega
        simp [hlt, heq, hnot1]

private theorem maskWord50_unitBit32_ecc (p : FramePos) (he : isEccPos p = true) :
    maskWord50 p.word (unitBit32 p.bit) = 0#32 := by
  simp only [isEccPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  simp only [maskWord50, he.1, ite_true]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, unitBit32_getLsbD, BitVec.getLsbD_zero]
  by_cases h13 : i < 13
  · simp [word50_data_mask_lo i h13]
  · have hne : i ≠ p.bit.val := by omega
    simp [hne]

private theorem maskWord50_unitBit32_data (p : FramePos) (hd : isEccPos p = false) :
    maskWord50 p.word (unitBit32 p.bit) = unitBit32 p.bit := by
  simp only [maskWord50]
  split
  · rename_i hw50
    have hge13 : 13 ≤ p.bit.val := by
      simp only [isEccPos, hw50, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not] at hd
      omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, unitBit32_getLsbD]
    by_cases heq : i = p.bit.val
    · subst heq
      simp [hi, word50_data_mask_hi p.bit.val hge13 hi]
    · simp [heq]
  · rfl

private theorem rawFrameEccFold_unitFrame (p : FramePos) :
    ∀ n, rawFrameEccFold (unitFrame p) n =
      if p.word.val < n then wordEcc p.word (unitBit32 p.bit) else 0#13
  | 0 => by simp [rawFrameEccFold]
  | k + 1 => by
    simp only [rawFrameEccFold, rawFrameEccFold_unitFrame p k]
    split
    · rename_i hk
      simp only [unitFrame]
      by_cases hlt : p.word.val < k
      · have hne : (⟨k, hk⟩ : Fin 101) ≠ p.word := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hlt1 : p.word.val < k + 1 := by omega
        simp [hlt, hne, hlt1, wordEcc_zero]
      · by_cases heq : k = p.word.val
        · have hfin : (⟨k, hk⟩ : Fin 101) = p.word := Fin.ext heq
          have hlt1 : p.word.val < k + 1 := by omega
          simp [hlt, hfin, hlt1]
        · have hne : (⟨k, hk⟩ : Fin 101) ≠ p.word := fun h => heq (congrArg Fin.val h)
          have hnot1 : ¬ (p.word.val < k + 1) := by omega
          simp [hlt, hne, hnot1, wordEcc_zero]
    · rename_i hnk
      have hlt : p.word.val < k := by have := p.word.isLt; omega
      have hlt1 : p.word.val < k + 1 := by omega
      simp [hlt, hlt1]

private theorem rawFrameEcc_unitFrame (p : FramePos) :
    rawFrameEcc (unitFrame p) = wordEcc p.word (unitBit32 p.bit) := by
  simp only [rawFrameEcc, rawFrameEccFold_unitFrame p 101, p.word.isLt, ite_true]

private theorem setWidth13_unitBit32 (b : Fin 32) :
    (unitBit32 b).setWidth 13 = if b.val < 13 then (1#13 <<< b.val) else 0#13 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi32 : i < 32 := by omega
  simp only [BitVec.getLsbD_setWidth, hi, hi32, decide_true, Bool.true_and, unitBit32_getLsbD]
  by_cases hb13 : b.val < 13
  · simp only [hb13, ite_true, BitVec.getLsbD_shiftLeft, one_bitvec_getLsbD, hi, decide_true,
      Bool.true_and]
    by_cases hge : b.val ≤ i
    · have hsublt : i - b.val < 13 := by omega
      by_cases heq : i = b.val
      · subst heq; simp
      · have hne : i - b.val ≠ 0 := by omega
        simp [hsublt, heq, hne]
    · have hne : i ≠ b.val := by omega
      simp [hge, hne]
  · have hne : i ≠ b.val := by omega
    simp [hb13, hne]

/-- **Theorem (Exact Single-Bit Impulse Response)**:
    Every single-bit unit frame produces the exact closed-form `unitSyndrome p`. -/
theorem syndrome_unitFrame (p : FramePos) :
    syndrome (unitFrame p) = unitSyndrome p := by
  simp only [syndrome, storedEcc, frameEcc, rawFrameEcc_unitFrame, unitSyndrome]
  cases he : isEccPos p with
  | true =>
    have hp : p.word = WORD50_IDX ∧ p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
      exact ⟨Fin.ext he.1, he.2⟩
    have hwe : wordEcc p.word (unitBit32 p.bit) = 0#13 := by
      simp only [wordEcc, maskWord50_unitBit32_ecc p he, wordEccFold_zero]
    simp only [ite_true, unitFrame, hp.1, setWidth13_unitBit32, hp.2]
    rw [← hp.1, hwe, finalizeEcc_zero, BitVec.xor_zero]
  | false =>
    have hwe : wordEcc p.word (unitBit32 p.bit) = bitCode13 p.word.val p.bit.val := by
      simp only [wordEcc, maskWord50_unitBit32_data p he, wordEccFold_unitBit32,
        p.bit.isLt, ite_true]
    have hst : ((unitFrame p).words WORD50_IDX).setWidth 13 = 0#13 := by
      simp only [unitFrame]
      by_cases hw : WORD50_IDX = p.word
      · have hge13 : ¬ (p.bit.val < 13) := by
          have hw50 : p.word.val = 50 := by rw [← hw]; rfl
          simp only [isEccPos, hw50, beq_self_eq_true, Bool.true_and,
            decide_eq_false_iff_not] at he
          exact he
        simp [hw, setWidth13_unitBit32, hge13]
      · simp [hw]
    simp only [Bool.false_eq_true, ite_false]
    rw [hst, hwe, BitVec.zero_xor]

theorem syndrome_single_error (f : Frame) (p : FramePos) (hv : isValidCodeword f) :
    syndrome (flipBit f p) = unitSyndrome p := by
  rw [syndrome_flipBit, hv, BitVec.zero_xor, syndrome_unitFrame]

theorem syndrome_double_error (f : Frame) (p q : FramePos) (hv : isValidCodeword f) :
    syndrome (flipBit (flipBit f p) q) = unitSyndrome p ^^^ unitSyndrome q := by
  rw [syndrome_flipBit_two, hv, BitVec.zero_xor, syndrome_unitFrame, syndrome_unitFrame]

/-! ## Section 4: Algebraic Geometry of `bitCodeNat`, Odd Parity & Syndrome Injectivity -/

theorem bitCodeNat_bounds (p : FramePos) :
    4896 ≤ bitCodeNat p.word.val p.bit.val ∧ bitCodeNat p.word.val p.bit.val < 8192 := by
  have hw := p.word.isLt
  have hb := p.bit.isLt
  simp only [bitCodeNat, wordBaseOffset]
  split
  · omega
  · split <;> omega

theorem bitCode13_toNat (p : FramePos) :
    (bitCode13 p.word.val p.bit.val).toNat = bitCodeNat p.word.val p.bit.val := by
  have hlt := (bitCodeNat_bounds p).2
  simp only [bitCode13, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

theorem bitCode13_msb (p : FramePos) :
    (bitCode13 p.word.val p.bit.val).getLsbD 12 = true := by
  have hb := bitCodeNat_bounds p
  simp only [bitCode13, BitVec.getLsbD_ofNat, show (12 : Nat) < 13 by decide, decide_true,
    Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hdiv : bitCodeNat p.word.val p.bit.val / 2 ^ 12 = 1 := by omega
  rw [hdiv]; rfl

theorem bitCodeNat_low12_range (p : FramePos) :
    let s := bitCodeNat p.word.val p.bit.val % 4096
    (800 ≤ s ∧ s < 1024) ∨ (1056 ≤ s ∧ s < 2048) ∨ (2080 ≤ s ∧ s < 4096) := by
  have hw := p.word.isLt
  have hb := p.bit.isLt
  simp only [bitCodeNat, wordBaseOffset]
  split
  · right; right; omega
  · split
    · right; left; omega
    · left; omega

theorem bitCodeNat_low12_ne_zero (p : FramePos) :
    bitCodeNat p.word.val p.bit.val % 4096 ≠ 0 := by
  have hr := bitCodeNat_low12_range p
  omega

theorem bitCodeNat_low12_ne_pow2 (p : FramePos) (k : Fin 12) :
    bitCodeNat p.word.val p.bit.val % 4096 ≠ 2 ^ k.val := by
  have hr := bitCodeNat_low12_range p
  have hk := k.isLt
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
         k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega

theorem bitCodeNat_low12_injective (p q : FramePos)
    (h : bitCodeNat p.word.val p.bit.val % 4096 = bitCodeNat q.word.val q.bit.val % 4096) :
    p = q := by
  have hpw := p.word.isLt; have hpb := p.bit.isLt
  have hqw := q.word.isLt; have hqb := q.bit.isLt
  have hw_hb : p.word.val = q.word.val ∧ p.bit.val = q.bit.val := by
    by_cases hp37 : p.word.val > 37 <;> by_cases hp6 : p.word.val > 6 <;>
      by_cases hq37 : q.word.val > 37 <;> by_cases hq6 : q.word.val > 6 <;>
      simp only [bitCodeNat, wordBaseOffset, hp37, hp6, hq37, hq6, ite_true, ite_false] at h <;>
      omega
  exact FramePos.ext (Fin.ext hw_hb.1) (Fin.ext hw_hb.2)

private theorem parity12_overall_parity_bit : parity12 OVERALL_PARITY_BIT = false := by
  decide

theorem finalizeEcc_parity12 (raw : BitVec 13) :
    parity12 (finalizeEcc raw) = parity12 raw := by
  simp only [finalizeEcc, parity12_xor]
  cases parity12 raw
  · simp [parity12_zero]
  · simp [parity12_overall_parity_bit]

theorem finalizeEcc_parity13 (raw : BitVec 13) :
    parity13 (finalizeEcc raw) = raw.getLsbD 12 := by
  rw [parity13_eq_parity12_xor_msb, finalizeEcc_parity12]
  simp only [finalizeEcc, BitVec.getLsbD_xor]
  cases h : parity12 raw
  · simp
  · have hmsb : OVERALL_PARITY_BIT.getLsbD 12 = true := by decide
    simp only [ite_true, hmsb]
    cases raw.getLsbD 12 <;> rfl

private theorem parity13_unit13 (k : Fin 13) :
    parity13 (1#13 <<< k.val) = true := by
  have hk := k.isLt
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
         k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 ∨
         k.val = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **Theorem (Odd-Weight Single-Bit Syndrome Invariant)**:
    Every single-bit error in the 3,232-bit frame yields a syndrome with odd 13-bit parity. -/
theorem unitSyndrome_parity13 (p : FramePos) :
    parity13 (unitSyndrome p) = true := by
  simp only [unitSyndrome]
  cases he : isEccPos p with
  | true =>
    have hb : p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.2
    simp only [ite_true]
    exact parity13_unit13 ⟨p.bit.val, hb⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [finalizeEcc_parity13, bitCode13_msb]

/-- **Theorem (Non-Zero Single-Bit Syndrome)**:
    No single-bit error anywhere in the frame produces a zero syndrome. -/
theorem unitSyndrome_ne_zero (p : FramePos) : unitSyndrome p ≠ 0#13 := by
  intro h
  have hp := unitSyndrome_parity13 p
  rw [h, parity13_zero] at hp
  contradiction

private theorem finalizeEcc_setWidth12 (raw : BitVec 13) :
    (finalizeEcc raw).setWidth 12 = raw.setWidth 12 := by
  simp only [finalizeEcc, BitVec.setWidth_xor]
  cases parity12 raw
  · simp
  · have htr : OVERALL_PARITY_BIT.setWidth 12 = 0#12 := by decide
    simp [htr]

private theorem bitCode13_setWidth12_toNat (p : FramePos) :
    ((bitCode13 p.word.val p.bit.val).setWidth 12).toNat =
      bitCodeNat p.word.val p.bit.val % 4096 := by
  simp only [BitVec.toNat_setWidth, bitCode13_toNat]

private theorem unit13_setWidth12_toNat (k : Nat) (hk : k < 13) :
    ((1#13 <<< k).setWidth 12).toNat = if k < 12 then 2 ^ k else 0 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
         k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- **Theorem (Global Syndrome Injectivity)**:
    All 3,232 single-bit positions in a Kintex-7 frame have pairwise distinct
    13-bit syndromes. -/
theorem unitSyndrome_injective (p q : FramePos)
    (h : unitSyndrome p = unitSyndrome q) : p = q := by
  have htr : ((unitSyndrome p).setWidth 12).toNat = ((unitSyndrome q).setWidth 12).toNat := by
    rw [h]
  simp only [unitSyndrome] at h htr
  cases hp : isEccPos p <;> cases hq : isEccPos q
  · -- Both data bits
    simp only [hp, hq, Bool.false_eq_true, ite_false, finalizeEcc_setWidth12,
      bitCode13_setWidth12_toNat] at htr
    exact bitCodeNat_low12_injective p q htr
  · -- p data bit, q ECC bit: impossible (data low-12 is neither 0 nor a power of 2)
    exfalso
    have hqb : q.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2
    simp only [hp, hq, Bool.false_eq_true, ite_false, ite_true, finalizeEcc_setWidth12,
      bitCode13_setWidth12_toNat, unit13_setWidth12_toNat q.bit.val hqb] at htr
    split at htr
    · rename_i hq12
      exact bitCodeNat_low12_ne_pow2 p ⟨q.bit.val, hq12⟩ htr
    · exact bitCodeNat_low12_ne_zero p htr
  · -- p ECC bit, q data bit: symmetric contradiction
    exfalso
    have hpb : p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2
    simp only [hp, hq, Bool.false_eq_true, ite_false, ite_true, finalizeEcc_setWidth12,
      bitCode13_setWidth12_toNat, unit13_setWidth12_toNat p.bit.val hpb] at htr
    split at htr
    · rename_i hp12
      exact bitCodeNat_low12_ne_pow2 q ⟨p.bit.val, hp12⟩ htr.symm
    · exact bitCodeNat_low12_ne_zero q htr.symm
  · -- Both ECC bits: both are in Word 50 and `1#13 <<< b` is injective on `b < 13`
    simp only [isEccPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp hq
    simp only [hp.1, hp.2, hq.1, hq.2, isEccPos, beq_self_eq_true, decide_true,
      Bool.and_self, ite_true] at h
    have hpw : p.word = q.word := Fin.ext (hp.1.trans hq.1.symm)
    have hpb : p.bit.val = q.bit.val := by
      have hpv := hp.2; have hqv := hq.2
      have h1 : (1#13 <<< p.bit.val).toNat = 2 ^ p.bit.val := by
        have : p.bit.val = 0 ∨ p.bit.val = 1 ∨ p.bit.val = 2 ∨ p.bit.val = 3 ∨
               p.bit.val = 4 ∨ p.bit.val = 5 ∨ p.bit.val = 6 ∨ p.bit.val = 7 ∨
               p.bit.val = 8 ∨ p.bit.val = 9 ∨ p.bit.val = 10 ∨ p.bit.val = 11 ∨
               p.bit.val = 12 := by omega
        rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide
      have h2 : (1#13 <<< q.bit.val).toNat = 2 ^ q.bit.val := by
        have : q.bit.val = 0 ∨ q.bit.val = 1 ∨ q.bit.val = 2 ∨ q.bit.val = 3 ∨
               q.bit.val = 4 ∨ q.bit.val = 5 ∨ q.bit.val = 6 ∨ q.bit.val = 7 ∨
               q.bit.val = 8 ∨ q.bit.val = 9 ∨ q.bit.val = 10 ∨ q.bit.val = 11 ∨
               q.bit.val = 12 := by omega
        rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide
      have hpow : 2 ^ p.bit.val = 2 ^ q.bit.val := by
        rw [← h1, ← h2, h]
      have hpcases : p.bit.val = 0 ∨ p.bit.val = 1 ∨ p.bit.val = 2 ∨ p.bit.val = 3 ∨
             p.bit.val = 4 ∨ p.bit.val = 5 ∨ p.bit.val = 6 ∨ p.bit.val = 7 ∨
             p.bit.val = 8 ∨ p.bit.val = 9 ∨ p.bit.val = 10 ∨ p.bit.val = 11 ∨
             p.bit.val = 12 := by omega
      have hqcases : q.bit.val = 0 ∨ q.bit.val = 1 ∨ q.bit.val = 2 ∨ q.bit.val = 3 ∨
             q.bit.val = 4 ∨ q.bit.val = 5 ∨ q.bit.val = 6 ∨ q.bit.val = 7 ∨
             q.bit.val = 8 ∨ q.bit.val = 9 ∨ q.bit.val = 10 ∨ q.bit.val = 11 ∨
             q.bit.val = 12 := by omega
      rcases hpcases with ep | ep | ep | ep | ep | ep | ep | ep | ep | ep | ep | ep | ep <;>
        rcases hqcases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;>
        rw [ep, eq] at hpow ⊢ <;> first | rfl | omega
    exact FramePos.ext hpw (Fin.ext hpb)

/-! ## Section 5: O(1) Syndrome Decoder, SECDED Classifier & Correction Soundness -/

/-- Decodes a 12-bit power-of-two syndrome into the corresponding Word-50 ECC bit `0..11`. -/
def decodeEccPow2 (s12 : Nat) : Option (Fin 12) :=
  match s12 with
  | 1    => some ⟨0, by decide⟩
  | 2    => some ⟨1, by decide⟩
  | 4    => some ⟨2, by decide⟩
  | 8    => some ⟨3, by decide⟩
  | 16   => some ⟨4, by decide⟩
  | 32   => some ⟨5, by decide⟩
  | 64   => some ⟨6, by decide⟩
  | 128  => some ⟨7, by decide⟩
  | 256  => some ⟨8, by decide⟩
  | 512  => some ⟨9, by decide⟩
  | 1024 => some ⟨10, by decide⟩
  | 2048 => some ⟨11, by decide⟩
  | _    => none

/-- Decodes a non-zero 12-bit syndrome component into a `FramePos` (ECC bit `0..11` or data bit). -/
def decodeLow12 (s12 : Nat) : Option FramePos :=
  match decodeEccPow2 s12 with
  | some k => some ⟨WORD50_IDX, ⟨k.val, by omega⟩⟩
  | none =>
    if h1 : 800 ≤ s12 ∧ s12 < 1024 then
      let off := s12 - 800
      some ⟨⟨off / 32, by omega⟩, ⟨off % 32, by omega⟩⟩
    else if h2 : 1056 ≤ s12 ∧ s12 < 2048 then
      let off := s12 - 832
      some ⟨⟨off / 32, by omega⟩, ⟨off % 32, by omega⟩⟩
    else if h3 : 2080 ≤ s12 ∧ s12 < 4096 then
      let off := s12 - 864
      let w := off / 32
      let b := off % 32
      if w = 50 ∧ b < 13 then none
      else some ⟨⟨w, by omega⟩, ⟨b, by omega⟩⟩
    else
      none

/-- Full O(1) 13-bit SECDED syndrome decoder. -/
def decodeSyndrome (syn : BitVec 13) : Option FramePos :=
  if parity13 syn = false then
    none
  else
    let s12 := (syn.setWidth 12).toNat
    if s12 = 0 then
      some ⟨WORD50_IDX, ⟨12, by decide⟩⟩
    else
      decodeLow12 s12

/-- Outcome of SECDED syndrome classification. -/
inductive EccStatus where
  | clean
  | singleBitError (pos : FramePos)
  | doubleBitError
  | unmappedOddSyndrome
  deriving DecidableEq, Repr

/-- Classifies a 13-bit SECDED syndrome into clean / SEC / DED / unmapped odd. -/
def classifySyndrome (syn : BitVec 13) : EccStatus :=
  if syn = 0#13 then
    .clean
  else if parity13 syn = false then
    .doubleBitError
  else
    match decodeSyndrome syn with
    | some pos => .singleBitError pos
    | none => .unmappedOddSyndrome

/-- Single-bit error correction: flips the uniquely decoded bit on SEC, otherwise identity. -/
def correctFrame (f : Frame) : Frame :=
  match classifySyndrome (syndrome f) with
  | .singleBitError pos => flipBit f pos
  | _ => f

private theorem decodeEccPow2_pow2 (k : Fin 12) :
    decodeEccPow2 (2 ^ k.val) = some k := by
  have hk := k.isLt
  have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
         k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl
  · cases k; simp only at h; subst h; rfl

private theorem decodeEccPow2_eq_none_of_not_pow2 (s : Nat)
    (h : ∀ k : Fin 12, s ≠ 2 ^ k.val) : decodeEccPow2 s = none := by
  have h0  : s ≠ 1    := h ⟨0, by decide⟩
  have h1  : s ≠ 2    := h ⟨1, by decide⟩
  have h2  : s ≠ 4    := h ⟨2, by decide⟩
  have h3  : s ≠ 8    := h ⟨3, by decide⟩
  have h4  : s ≠ 16   := h ⟨4, by decide⟩
  have h5  : s ≠ 32   := h ⟨5, by decide⟩
  have h6  : s ≠ 64   := h ⟨6, by decide⟩
  have h7  : s ≠ 128  := h ⟨7, by decide⟩
  have h8  : s ≠ 256  := h ⟨8, by decide⟩
  have h9  : s ≠ 512  := h ⟨9, by decide⟩
  have h10 : s ≠ 1024 := h ⟨10, by decide⟩
  have h11 : s ≠ 2048 := h ⟨11, by decide⟩
  unfold decodeEccPow2
  split <;> first | rfl | contradiction

/-- **Theorem (Decoder Left-Inverse)**:
    `decodeSyndrome` recovers the exact bit position `p` from `unitSyndrome p`
    for all 3,232 positions in the frame. -/
theorem decodeSyndrome_unitSyndrome (p : FramePos) :
    decodeSyndrome (unitSyndrome p) = some p := by
  simp only [decodeSyndrome, unitSyndrome_parity13, Bool.true_eq_false, ite_false]
  cases he : isEccPos p with
  | true =>
    have hp : p.word = WORD50_IDX ∧ p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
      exact ⟨Fin.ext he.1, he.2⟩
    simp only [unitSyndrome, he, ite_true, unit13_setWidth12_toNat p.bit.val hp.2]
    by_cases hb12 : p.bit.val < 12
    · have hne0 : 2 ^ p.bit.val ≠ 0 := by
        have : p.bit.val = 0 ∨ p.bit.val = 1 ∨ p.bit.val = 2 ∨ p.bit.val = 3 ∨
               p.bit.val = 4 ∨ p.bit.val = 5 ∨ p.bit.val = 6 ∨ p.bit.val = 7 ∨
               p.bit.val = 8 ∨ p.bit.val = 9 ∨ p.bit.val = 10 ∨ p.bit.val = 11 := by omega
        rcases this with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide
      simp only [hb12, ite_true, hne0, ite_false, decodeLow12,
        decodeEccPow2_pow2 ⟨p.bit.val, hb12⟩]
      exact congrArg some (FramePos.ext hp.1.symm rfl)
    · have hb_eq : p.bit.val = 12 := by omega
      simp only [hb12, ite_false, ite_true]
      exact congrArg some (FramePos.ext hp.1.symm (Fin.ext hb_eq.symm))
  | false =>
    simp only [unitSyndrome, he, Bool.false_eq_true, ite_false, finalizeEcc_setWidth12,
      bitCode13_setWidth12_toNat, bitCodeNat_low12_ne_zero p, ite_false]
    have hnp := decodeEccPow2_eq_none_of_not_pow2 _ (bitCodeNat_low12_ne_pow2 p)
    have hpw := p.word.isLt; have hpb := p.bit.isLt
    by_cases hw37 : p.word.val > 37
    · have hs : bitCodeNat p.word.val p.bit.val % 4096 = p.word.val * 32 + p.bit.val + 864 := by
        simp only [bitCodeNat, wordBaseOffset, hw37, ite_true]; omega
      have hnotEcc : ¬ (p.word.val = 50 ∧ p.bit.val < 13) := by
        intro ⟨h50, h13⟩
        simp only [isEccPos, h50, beq_self_eq_true, h13, decide_true, Bool.and_self] at he
        contradiction
      generalize bitCodeNat p.word.val p.bit.val % 4096 = s at hs hnp ⊢
      have hdiv : (s - 864) / 32 = p.word.val := by omega
      have hmod : (s - 864) % 32 = p.bit.val := by omega
      simp only [decodeLow12, hnp]
      split
      · omega
      · split
        · omega
        · split
          · split
            · exfalso; rw [hdiv, hmod] at ‹_›; exact hnotEcc ‹_›
            · exact congrArg some (FramePos.ext (Fin.ext hdiv) (Fin.ext hmod))
          · omega
    · by_cases hw6 : p.word.val > 6
      · have hs : bitCodeNat p.word.val p.bit.val % 4096 = p.word.val * 32 + p.bit.val + 832 := by
          simp only [bitCodeNat, wordBaseOffset, hw37, ite_false, hw6, ite_true]; omega
        generalize bitCodeNat p.word.val p.bit.val % 4096 = s at hs hnp ⊢
        have hdiv : (s - 832) / 32 = p.word.val := by omega
        have hmod : (s - 832) % 32 = p.bit.val := by omega
        simp only [decodeLow12, hnp]
        split
        · omega
        · split
          · exact congrArg some (FramePos.ext (Fin.ext hdiv) (Fin.ext hmod))
          · omega
      · have hs : bitCodeNat p.word.val p.bit.val % 4096 = p.word.val * 32 + p.bit.val + 800 := by
          simp only [bitCodeNat, wordBaseOffset, hw37, ite_false, hw6]; omega
        generalize bitCodeNat p.word.val p.bit.val % 4096 = s at hs hnp ⊢
        have hdiv : (s - 800) / 32 = p.word.val := by omega
        have hmod : (s - 800) % 32 = p.bit.val := by omega
        simp only [decodeLow12, hnp]
        split
        · exact congrArg some (FramePos.ext (Fin.ext hdiv) (Fin.ext hmod))
        · omega

/-- **Theorem (Clean Frame Classification)**. -/
theorem clean_frame_classified_clean (f : Frame) (hv : isValidCodeword f) :
    classifySyndrome (syndrome f) = .clean := by
  rw [isValidCodeword] at hv
  simp only [classifySyndrome, hv, ite_true]

/-- **Theorem (Single-Bit Error Detection & Exact Localization)**:
    Any single-bit upset at `p` in a valid frame is detected as `.singleBitError p`. -/
theorem single_bit_error_detected (f : Frame) (p : FramePos) (hv : isValidCodeword f) :
    classifySyndrome (syndrome (flipBit f p)) = .singleBitError p := by
  rw [syndrome_single_error f p hv]
  simp only [classifySyndrome, unitSyndrome_ne_zero p, ite_false,
    unitSyndrome_parity13 p, Bool.true_eq_false, decodeSyndrome_unitSyndrome p]

/-- **Theorem (Single-Bit Error Correction Soundness)**:
    `correctFrame` restores any single-bit-corrupted valid frame bit-for-bit. -/
theorem single_bit_error_corrected (f : Frame) (p : FramePos) (hv : isValidCodeword f) :
    correctFrame (flipBit f p) = f := by
  simp only [correctFrame, single_bit_error_detected f p hv, flipBit_involutive]

/-- **Theorem (Post-Correction Validity)**. -/
theorem single_bit_error_restores_valid (f : Frame) (p : FramePos) (hv : isValidCodeword f) :
    isValidCodeword (correctFrame (flipBit f p)) := by
  rw [single_bit_error_corrected f p hv]
  exact hv

/-- **Theorem (Double-Bit Error Detection Soundness)**:
    Any two distinct bit flips `p ≠ q` in a valid frame produce a non-zero even-parity
    syndrome and are guaranteed to classify as `.doubleBitError`. -/
theorem double_bit_error_detected (f : Frame) (p q : FramePos)
    (hv : isValidCodeword f) (hne : p ≠ q) :
    classifySyndrome (syndrome (flipBit (flipBit f p) q)) = .doubleBitError := by
  rw [syndrome_double_error f p q hv]
  have hnz : unitSyndrome p ^^^ unitSyndrome q ≠ 0#13 := by
    intro h0
    have heq : unitSyndrome p = unitSyndrome q := by
      have := congrArg (· ^^^ unitSyndrome q) h0
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
      exact this
    exact hne (unitSyndrome_injective p q heq)
  have hpar : parity13 (unitSyndrome p ^^^ unitSyndrome q) = false := by
    rw [parity13_xor, unitSyndrome_parity13 p, unitSyndrome_parity13 q]
    rfl
  simp only [classifySyndrome, hnz, ite_false, hpar, ite_true]

/-- **Theorem (Double-Bit Error Non-Miscorrection)**:
    `correctFrame` never silently miscorrects a double-bit error. -/
theorem double_bit_error_not_miscorrected (f : Frame) (p q : FramePos)
    (hv : isValidCodeword f) (hne : p ≠ q) :
    correctFrame (flipBit (flipBit f p) q) = flipBit (flipBit f p) q := by
  simp only [correctFrame, double_bit_error_detected f p q hv hne]

/-! ## Section 6: Minimum Hamming Distance `d_min ≥ 4` -/

theorem no_weight1_codeword (p : FramePos) :
    ¬ isValidCodeword (unitFrame p) := by
  intro hv
  have h := syndrome_unitFrame p
  rw [hv] at h
  exact unitSyndrome_ne_zero p h.symm

theorem no_weight2_codeword (p q : FramePos) (hne : p ≠ q) :
    ¬ isValidCodeword (flipBit (unitFrame p) q) := by
  intro hv
  have h := syndrome_double_error zeroFrame p q syndrome_zero
  simp only [flipBit, frameXor_zero_left] at h
  rw [isValidCodeword, flipBit] at hv
  rw [hv] at h
  have heq : unitSyndrome p = unitSyndrome q := by
    have := congrArg (· ^^^ unitSyndrome q) h.symm
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
    exact this
  exact hne (unitSyndrome_injective p q heq)

theorem no_weight3_codeword (p q r : FramePos) :
    ¬ isValidCodeword (flipBit (flipBit (unitFrame p) q) r) := by
  intro hv
  have hs : syndrome (flipBit (flipBit (unitFrame p) q) r) =
      unitSyndrome p ^^^ unitSyndrome q ^^^ unitSyndrome r := by
    rw [syndrome_flipBit, syndrome_flipBit, syndrome_unitFrame, syndrome_unitFrame,
        syndrome_unitFrame]
  have hp : parity13 (syndrome (flipBit (flipBit (unitFrame p) q) r)) = true := by
    rw [hs, parity13_xor, parity13_xor, unitSyndrome_parity13, unitSyndrome_parity13,
        unitSyndrome_parity13]
    rfl
  rw [hv, parity13_zero] at hp
  contradiction

/-! ## Section 7: Silicon Golden Vector Verification (`prjxray` / UG470) -/

/-- Golden vector 1: `k7_icap_ecc(0, 1, 0) == 0x1320`. -/
theorem golden_word0_bit0_raw :
    rawFrameEcc (unitFrame ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩) = 0x1320#13 := by
  rw [rawFrameEcc_unitFrame]
  decide

/-- Golden vector 2: `k7_frame_ecc` for `f[0] = 1` equals `0x0320`. -/
theorem golden_word0_bit0_final :
    frameEcc (unitFrame ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩) = 0x0320#13 := by
  simp only [frameEcc, golden_word0_bit0_raw]
  decide

/-- Golden vector 3: `k7_frame_ecc` for `f[50] = 0x2000` (bit 13) equals `0x09AD`. -/
theorem golden_word50_bit13_final :
    frameEcc (unitFrame ⟨⟨50, by decide⟩, ⟨13, by decide⟩⟩) = 0x09AD#13 := by
  simp only [frameEcc, rawFrameEcc_unitFrame]
  decide

/-- Golden vector 4: `k7_icap_ecc(50, 0xFFFFFFFF, 0) == 0x19AC`. -/
theorem golden_word50_all_ones_raw :
    wordEcc WORD50_IDX 0xFFFFFFFF#32 = 0x19AC#13 := by
  decide

end W104K7EccWord50Sound
