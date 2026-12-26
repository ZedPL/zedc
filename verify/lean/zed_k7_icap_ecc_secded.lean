/-
  Xilinx Series-7 Word-50 13-Bit Hamming SEC/DED (`icap_ecc`) Formal Soundness
  Aligned with Xilinx UG470 (101-word frames, word-50 `[12:0]` `icap_ecc`) and Zed
  (`kintex7_silicon_bit_format_helpers.zed`, `k7_bitstream_verifier.zed`, `kintex7_bitstream_tlv_ecc.zed`).
  Zero-trust: pure core Lean 4 / `Init`; ZERO `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`.
-/

namespace ZedK7IcapEccSecded

/-! ## Section 1: Frame Geometry & Word-50 `icap_ecc` Specification -/
def WORD50_DATA_MASK : BitVec 32 := 0xFFFFE000#32
def ECC_PARITY12_BIT : BitVec 13 := 0x1000#13
abbrev WordIdx := Fin 101
abbrev BitIdx := Fin 32
abbrev BitPos := WordIdx × BitIdx
abbrev Frame := WordIdx → BitVec 32
def isEccBit (p : BitPos) : Bool := p.1.val == 50 && p.2.val < 13
def isDataBit (p : BitPos) : Bool := !(isEccBit p)
def frameXor (f g : Frame) : Frame := fun i => f i ^^^ g i
def unitWord (b : BitIdx) : BitVec 32 := 1#32 <<< b.val
def unitFrame (p : BitPos) : Frame := fun i => if i = p.1 then unitWord p.2 else 0#32
def flipBit (f : Frame) (p : BitPos) : Frame := frameXor f (unitFrame p)
theorem flipBit_involutive (f : Frame) (p : BitPos) : flipBit (flipBit f p) p = f := by
  funext i; simp only [flipBit, frameXor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
/-- Word base offset in `prjxray` / Series-7 `icap_ecc`: skips `[1024,1055]` and `[2048,2079]`. -/
def baseOffset (idx : Nat) : Nat :=
  if idx > 37 then idx * 32 + 4960 else if idx > 6 then idx * 32 + 4928 else idx * 32 + 4896
def bitCodeNat (idx b : Nat) : Nat := baseOffset idx + b
def bitCode (idx b : Nat) : BitVec 13 := BitVec.ofNat 13 (bitCodeNat idx b)
def maskWord (idx : WordIdx) (w : BitVec 32) : BitVec 32 :=
  if idx.val = 50 then w &&& WORD50_DATA_MASK else w
def wordEccFold (idx : Nat) (masked : BitVec 32) : Nat → BitVec 13
  | 0 => 0#13
  | b + 1 =>
    let prev := wordEccFold idx masked b
    if masked.getLsbD b then prev ^^^ bitCode idx b else prev
/-- Single-word `icap_ecc` step matching `k7_icap_ecc` / `k7_icap_ecc_word`. -/
def icapEccWord (idx : WordIdx) (w : BitVec 32) (acc : BitVec 13) : BitVec 13 :=
  acc ^^^ wordEccFold idx.val (maskWord idx w) 32
def parityPrefix (v : BitVec 13) : Nat → Bool
  | 0 => false
  | k + 1 => xor (parityPrefix v k) (v.getLsbD k)
def parity12 (v : BitVec 13) : Bool := parityPrefix v 12
def parity13 (v : BitVec 13) : Bool := parityPrefix v 13
def rawFrameEccFold (f : Frame) : Nat → BitVec 13
  | 0 => 0#13
  | n + 1 =>
    let prev := rawFrameEccFold f n
    if h : n < 101 then icapEccWord ⟨n, h⟩ (f ⟨n, h⟩) prev else prev
def rawFrameEcc (f : Frame) : BitVec 13 := rawFrameEccFold f 101
def finalizeEcc (raw : BitVec 13) : BitVec 13 :=
  if parity12 raw then raw ^^^ ECC_PARITY12_BIT else raw
def frameEcc (f : Frame) : BitVec 13 := finalizeEcc (rawFrameEcc f)
def storedEcc (f : Frame) : BitVec 13 := BitVec.setWidth 13 (f ⟨50, by decide⟩)
def stampEcc (f : Frame) : Frame :=
  let ecc32 := BitVec.setWidth 32 (frameEcc f)
  fun i => if i.val = 50 then (f i &&& WORD50_DATA_MASK) ||| ecc32 else f i
def syndrome (f : Frame) : BitVec 13 := frameEcc f ^^^ storedEcc f
def isValidFrame (f : Frame) : Prop := syndrome f = 0#13

/-! ## Section 2: GF(2) Linearity of `icap_ecc`, Parity, and Syndrome -/
private theorem bv13_xor_reassoc (a b c d : BitVec 13) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl
private theorem bv13_ite_xor (a b : Bool) (x y c : BitVec 13) :
    (if xor a b then (x ^^^ y) ^^^ c else x ^^^ y) =
      (if a then x ^^^ c else x) ^^^ (if b then y ^^^ c else y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  cases a <;> cases b <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor] <;>
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases c.getLsbD i <;> rfl
private theorem bv13_xor_eq_zero_iff (a b : BitVec 13) : a ^^^ b = 0#13 ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · intro h; subst h; exact BitVec.xor_self
theorem maskWord_xor (idx : WordIdx) (w1 w2 : BitVec 32) :
    maskWord idx (w1 ^^^ w2) = maskWord idx w1 ^^^ maskWord idx w2 := by
  unfold maskWord; split
  · apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases w1.getLsbD i <;> cases w2.getLsbD i <;> cases WORD50_DATA_MASK.getLsbD i <;> rfl
  · rfl
theorem wordEccFold_zero (idx k : Nat) : wordEccFold idx 0#32 k = 0#13 := by
  induction k with | zero => rfl | succ b ih => simp [wordEccFold, ih]
theorem wordEccFold_xor (idx : Nat) (w1 w2 : BitVec 32) (k : Nat) :
    wordEccFold idx (w1 ^^^ w2) k = wordEccFold idx w1 k ^^^ wordEccFold idx w2 k := by
  induction k with
  | zero => simp [wordEccFold]
  | succ b ih => simp only [wordEccFold, BitVec.getLsbD_xor, ih]; exact bv13_ite_xor _ _ _ _ _
theorem icapEccWord_xor (idx : WordIdx) (w1 w2 : BitVec 32) (a1 a2 : BitVec 13) :
    icapEccWord idx (w1 ^^^ w2) (a1 ^^^ a2) = icapEccWord idx w1 a1 ^^^ icapEccWord idx w2 a2 := by
  simp only [icapEccWord, maskWord_xor, wordEccFold_xor]; exact bv13_xor_reassoc a1 a2 _ _
theorem rawFrameEccFold_xor (f g : Frame) (n : Nat) :
    rawFrameEccFold (frameXor f g) n = rawFrameEccFold f n ^^^ rawFrameEccFold g n := by
  induction n with
  | zero => simp [rawFrameEccFold]
  | succ k ih =>
    simp only [rawFrameEccFold, frameXor, ih]; split
    · exact icapEccWord_xor _ _ _ _ _
    · rfl
theorem parityPrefix_xor (x y : BitVec 13) (k : Nat) :
    parityPrefix (x ^^^ y) k = xor (parityPrefix x k) (parityPrefix y k) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [parityPrefix, BitVec.getLsbD_xor, ih]
    cases parityPrefix x n <;> cases parityPrefix y n <;>
      cases x.getLsbD n <;> cases y.getLsbD n <;> rfl
theorem parity12_xor (x y : BitVec 13) : parity12 (x ^^^ y) = xor (parity12 x) (parity12 y) :=
  parityPrefix_xor x y 12
theorem parity13_xor (x y : BitVec 13) : parity13 (x ^^^ y) = xor (parity13 x) (parity13 y) :=
  parityPrefix_xor x y 13
theorem finalizeEcc_xor (x y : BitVec 13) : finalizeEcc (x ^^^ y) = finalizeEcc x ^^^ finalizeEcc y := by
  simp only [finalizeEcc, parity12_xor]; exact bv13_ite_xor _ _ _ _ _
theorem frameEcc_xor (f g : Frame) : frameEcc (frameXor f g) = frameEcc f ^^^ frameEcc g := by
  simp only [frameEcc, rawFrameEcc, rawFrameEccFold_xor, finalizeEcc_xor]
theorem storedEcc_xor (f g : Frame) : storedEcc (frameXor f g) = storedEcc f ^^^ storedEcc g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [storedEcc, frameXor, hi]
theorem syndrome_xor (f g : Frame) : syndrome (frameXor f g) = syndrome f ^^^ syndrome g := by
  simp only [syndrome, frameEcc_xor, storedEcc_xor]; exact bv13_xor_reassoc _ _ _ _

/-! ## Section 3: Stamping Validity, Unit-Frame Syndrome & Golden Vectors -/
private theorem maskWord_stampEcc (f : Frame) (idx : WordIdx) :
    maskWord idx (stampEcc f idx) = maskWord idx (f idx) := by
  simp only [maskWord, stampEcc]; split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h13 : i < 13
    · simp [(by decide : ∀ k : Fin 13, WORD50_DATA_MASK.getLsbD k.val = false) ⟨i, h13⟩]
    · simp [BitVec.getLsbD_of_ge (frameEcc f) i (by omega)]
  · rfl
private theorem rawFrameEccFold_stampEcc (f : Frame) (n : Nat) :
    rawFrameEccFold (stampEcc f) n = rawFrameEccFold f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rawFrameEccFold, ih]; split
    · simp only [icapEccWord, maskWord_stampEcc]
    · rfl
theorem stampEcc_valid (f : Frame) : isValidFrame (stampEcc f) := by
  have hfe : frameEcc (stampEcc f) = frameEcc f := by simp only [frameEcc, rawFrameEcc, rawFrameEccFold_stampEcc]
  have hse : storedEcc (stampEcc f) = frameEcc f := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm := (by decide : ∀ k : Fin 13, WORD50_DATA_MASK.getLsbD k.val = false) ⟨i, hi⟩
    have hi32 : i < 32 := by omega
    simp only [storedEcc, stampEcc, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, hi, hi32, decide_true, Bool.true_and, hm, Bool.and_false, Bool.false_or]
  simp only [isValidFrame, syndrome, hfe, hse, BitVec.xor_self]
/-- Closed-form 13-bit syndrome for flipping a single bit `p = (idx, b)` in any valid frame. -/
def singleBitSyndrome (p : BitPos) : BitVec 13 :=
  if isEccBit p then 1#13 <<< p.2.val else finalizeEcc (bitCode p.1.val p.2.val)
private theorem wordEccFold_unitWord (idx : Nat) (b : BitIdx) (k : Nat) (hk : k ≤ 32) :
    wordEccFold idx (unitWord b) k = if b.val < k then bitCode idx b.val else 0#13 := by
  induction k with
  | zero => simp [wordEccFold]
  | succ j ih =>
    have hbit : (unitWord b).getLsbD j = decide (j = b.val) :=
      (by decide : ∀ x y : Fin 32, (1#32 <<< x.val).getLsbD y.val = decide (y.val = x.val)) b ⟨j, by omega⟩
    simp only [wordEccFold, ih (by omega), hbit]
    by_cases hbj : b.val < j
    · have hne : j ≠ b.val := by omega
      simp [hbj, (by omega : b.val < j + 1), hne]
    · by_cases heq : j = b.val
      · simp [heq]
      · have hnot : ¬ (b.val < j + 1) := by omega
        simp [hbj, heq, hnot]
private theorem maskWord_unitWord_data (p : BitPos) (hd : isDataBit p = true) :
    maskWord p.1 (unitWord p.2) = unitWord p.2 := by
  simp only [maskWord, unitWord]; split
  · next h50 =>
    have hge : 13 ≤ p.2.val := by
      simp only [isDataBit, isEccBit, h50, beq_self_eq_true, Bool.true_and,
        Bool.not_eq_true', decide_eq_false_iff_not] at hd; omega
    exact (by decide : ∀ k : Fin 32, 13 ≤ k.val →
      (1#32 <<< k.val) &&& WORD50_DATA_MASK = 1#32 <<< k.val) p.2 hge
  · rfl
private theorem rawFrameEccFold_unitFrame (p : BitPos) (n : Nat) (hn : n ≤ 101) :
    rawFrameEccFold (unitFrame p) n =
      if p.1.val < n && isDataBit p then bitCode p.1.val p.2.val else 0#13 := by
  induction n with
  | zero => simp [rawFrameEccFold]
  | succ k ih =>
    have hk : k < 101 := by omega
    simp only [rawFrameEccFold, hk, ↓reduceDIte, ih (by omega), icapEccWord, unitFrame]
    by_cases hpk : p.1.val < k
    · have hne : (⟨k, hk⟩ : WordIdx) ≠ p.1 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, hpk, (by omega : p.1.val < k + 1), maskWord, wordEccFold_zero]
    · by_cases heq : k = p.1.val
      · rw [show (⟨k, hk⟩ : WordIdx) = p.1 from Fin.ext heq]
        simp only [↓reduceIte, hpk, decide_false, Bool.false_and, Bool.false_eq_true,
          BitVec.zero_xor, (by omega : p.1.val < k + 1), decide_true, Bool.true_and]
        cases hd : isDataBit p
        · have hecc : isEccBit p = true := by simp only [isDataBit, Bool.not_eq_false'] at hd; exact hd
          have h50 : p.1 = ⟨50, by decide⟩ := by simp only [isEccBit, Bool.and_eq_true, beq_iff_eq] at hecc; exact Fin.ext hecc.1
          have hb : p.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at hecc; exact of_decide_eq_true hecc.2
          have hm0 : maskWord ⟨50, by decide⟩ (unitWord p.2) = 0#32 := by
            simp only [maskWord, unitWord, ↓reduceIte]
            exact (by decide : ∀ b : Fin 32, b.val < 13 → (1#32 <<< b.val) &&& WORD50_DATA_MASK = 0#32) p.2 hb
          rw [h50, hm0, wordEccFold_zero]; rfl
        · rw [maskWord_unitWord_data p hd, wordEccFold_unitWord _ _ 32 (Nat.le_refl _)]; simp [p.2.isLt, heq]
      · have hne : (⟨k, hk⟩ : WordIdx) ≠ p.1 := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ (p.1.val < k + 1) := by omega
        simp [hne, hpk, hnot, maskWord, wordEccFold_zero]
theorem frameEcc_unitFrame (p : BitPos) :
    frameEcc (unitFrame p) = if isDataBit p then finalizeEcc (bitCode p.1.val p.2.val) else 0#13 := by
  simp only [frameEcc, rawFrameEcc, rawFrameEccFold_unitFrame p 101 (Nat.le_refl _),
    p.1.isLt, decide_true, Bool.true_and]
  cases isDataBit p <;> simp [finalizeEcc, parity12, parityPrefix]
theorem storedEcc_unitFrame (p : BitPos) :
    storedEcc (unitFrame p) = if isEccBit p then 1#13 <<< p.2.val else 0#13 := by
  simp only [storedEcc, unitFrame, unitWord, isEccBit]
  by_cases h50 : p.1.val = 50
  · rw [show (⟨50, by decide⟩ : WordIdx) = p.1 from Fin.ext h50.symm]
    simp only [↓reduceIte, h50, beq_self_eq_true, Bool.true_and]
    exact (by decide : ∀ b : Fin 32, BitVec.setWidth 13 (1#32 <<< b.val) =
      if decide (b.val < 13) then 1#13 <<< b.val else 0#13) p.2
  · have hne : (⟨50, by decide⟩ : WordIdx) ≠ p.1 := fun h => h50 (congrArg Fin.val h).symm
    simp only [hne, ↓reduceIte, beq_false_of_ne h50, Bool.false_and, Bool.false_eq_true]; rfl
theorem syndrome_unitFrame (p : BitPos) : syndrome (unitFrame p) = singleBitSyndrome p := by
  simp only [syndrome, frameEcc_unitFrame, storedEcc_unitFrame, singleBitSyndrome]
  cases he : isEccBit p <;> simp [isDataBit, he]
theorem syndrome_flipBit_valid (f : Frame) (hf : isValidFrame f) (p : BitPos) :
    syndrome (flipBit f p) = singleBitSyndrome p := by
  rw [flipBit, syndrome_xor, hf, BitVec.zero_xor, syndrome_unitFrame]
theorem syndrome_flipTwoBits_valid (f : Frame) (hf : isValidFrame f) (p q : BitPos) :
    syndrome (flipBit (flipBit f p) q) = singleBitSyndrome p ^^^ singleBitSyndrome q := by
  rw [flipBit, syndrome_xor, syndrome_flipBit_valid f hf p, syndrome_unitFrame]
-- Golden vectors aligned with `zedc` (`k7_icap_ecc` / `k7_frame_ecc`) and `prjxray`.
theorem golden_word0_bit0 : icapEccWord ⟨0, by decide⟩ 1#32 0#13 = 0x1320#13 := by decide
theorem golden_word7_bit0 : icapEccWord ⟨7, by decide⟩ 1#32 0#13 = 0x1420#13 := by decide
theorem golden_word38_bit0 : icapEccWord ⟨38, by decide⟩ 1#32 0#13 = 0x1820#13 := by decide
theorem golden_word50_allones : icapEccWord ⟨50, by decide⟩ 0xFFFFFFFF#32 0#13 = 0x19AC#13 := by decide
theorem golden_frame_word0_bit0 : frameEcc (unitFrame (⟨0, by decide⟩, ⟨0, by decide⟩)) = 0x0320#13 := by
  rw [frameEcc_unitFrame]; decide
theorem golden_frame_word50_bit13 : frameEcc (unitFrame (⟨50, by decide⟩, ⟨13, by decide⟩)) = 0x09AD#13 := by
  rw [frameEcc_unitFrame]; decide

/-! ## Section 4: Single-Bit Syndrome Odd Parity, Non-Zero & Injectivity (All 3232 Bits) -/
theorem bitCodeNat_bounds (idx : WordIdx) (b : BitIdx) :
    4896 ≤ bitCodeNat idx.val b.val ∧ bitCodeNat idx.val b.val < 8192 := by
  have hi := idx.isLt; have hb := b.isLt; unfold bitCodeNat baseOffset; split
  · omega
  · split <;> omega
theorem bitCode_msb_true (idx : WordIdx) (b : BitIdx) : (bitCode idx.val b.val).getLsbD 12 = true := by
  have ⟨hlo, hhi⟩ := bitCodeNat_bounds idx b
  simp only [bitCode, BitVec.getLsbD_ofNat, show (12 : Nat) < 13 by decide, decide_true,
    Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, (by omega : bitCodeNat idx.val b.val / 2 ^ 12 = 1)]
  rfl
theorem parity13_finalizeEcc (v : BitVec 13) : parity13 (finalizeEcc v) = v.getLsbD 12 := by
  have hp12 : parity12 (finalizeEcc v) = parity12 v := by
    unfold finalizeEcc; split
    · rw [parity12_xor, (by decide : parity12 ECC_PARITY12_BIT = false), Bool.xor_false]
    · rfl
  have h13 : parity13 (finalizeEcc v) = xor (parity12 (finalizeEcc v)) ((finalizeEcc v).getLsbD 12) := rfl
  rw [h13, hp12]; unfold finalizeEcc; cases hp : parity12 v <;> simp [ECC_PARITY12_BIT]
theorem singleBitSyndrome_odd_parity (p : BitPos) : parity13 (singleBitSyndrome p) = true := by
  unfold singleBitSyndrome; split
  · next he =>
    have hb : p.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at he; exact of_decide_eq_true he.2
    exact (by decide : ∀ k : Fin 13, parity13 (1#13 <<< k.val) = true) ⟨p.2.val, hb⟩
  · rw [parity13_finalizeEcc]; exact bitCode_msb_true p.1 p.2
theorem singleBitSyndrome_ne_zero (p : BitPos) : singleBitSyndrome p ≠ 0#13 := by
  intro h; have h1 := singleBitSyndrome_odd_parity p
  rw [h, (by decide : parity13 0#13 = false)] at h1; exact Bool.false_ne_true h1
def low12 (v : BitVec 13) : Nat := v.toNat % 4096
theorem low12_finalizeEcc (v : BitVec 13) : low12 (finalizeEcc v) = low12 v := by
  unfold finalizeEcc low12 ECC_PARITY12_BIT; split
  · have htr : (v ^^^ 0x1000#13).setWidth 12 = v.setWidth 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 := (by decide : ∀ k : Fin 12, (0x1000#13).getLsbD k.val = false) ⟨i, hi⟩
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_xor, h0, Bool.xor_false]
    have hnat := congrArg BitVec.toNat htr; simp only [BitVec.toNat_setWidth] at hnat; exact hnat
  · rfl
theorem low12_bitCode (idx : WordIdx) (b : BitIdx) :
    low12 (bitCode idx.val b.val) = bitCodeNat idx.val b.val - 4096 := by
  have ⟨hlo, hhi⟩ := bitCodeNat_bounds idx b; simp only [low12, bitCode, BitVec.toNat_ofNat]; omega
private theorem bitCodeNat_range (idx : WordIdx) (b : BitIdx) :
    (800 ≤ bitCodeNat idx.val b.val - 4096 ∧ bitCodeNat idx.val b.val - 4096 ≤ 1023) ∨
    (1056 ≤ bitCodeNat idx.val b.val - 4096 ∧ bitCodeNat idx.val b.val - 4096 ≤ 2047) ∨
    (2080 ≤ bitCodeNat idx.val b.val - 4096 ∧ bitCodeNat idx.val b.val - 4096 ≤ 4095) := by
  have hi := idx.isLt; have hb := b.isLt; unfold bitCodeNat baseOffset; split
  · right; right; omega
  · split
    · right; left; omega
    · left; omega
private theorem data_low12_not_ecc_low12 (idx : WordIdx) (b : BitIdx) (k : Fin 13) :
    low12 (bitCode idx.val b.val) ≠ low12 (1#13 <<< k.val) := by
  rw [low12_bitCode]; have hrange := bitCodeNat_range idx b
  have hecc : low12 (1#13 <<< k.val) < 800 ∨ low12 (1#13 <<< k.val) = 1024 ∨
      low12 (1#13 <<< k.val) = 2048 := by revert k; decide
  omega
theorem singleBitSyndrome_injective (p q : BitPos)
    (h : singleBitSyndrome p = singleBitSyndrome q) : p = q := by
  have hlo := congrArg low12 h; unfold singleBitSyndrome at h hlo
  cases hep : isEccBit p <;> cases heq : isEccBit q
  · simp only [hep, heq, Bool.false_eq_true, ↓reduceIte, low12_finalizeEcc, low12_bitCode] at hlo
    have ⟨hp1, _⟩ := bitCodeNat_bounds p.1 p.2; have ⟨hq1, _⟩ := bitCodeNat_bounds q.1 q.2
    have hp1' := p.1.isLt; have hp2' := p.2.isLt; have hq1' := q.1.isLt; have hq2' := q.2.isLt
    have hbn : bitCodeNat p.1.val p.2.val = bitCodeNat q.1.val q.2.val := by omega
    unfold bitCodeNat baseOffset at hbn
    have hvals : p.1.val = q.1.val ∧ p.2.val = q.2.val := by
      by_cases hp37 : p.1.val > 37 <;> by_cases hq37 : q.1.val > 37 <;>
        by_cases hp6 : p.1.val > 6 <;> by_cases hq6 : q.1.val > 6 <;>
        simp only [hp37, hq37, hp6, hq6, ↓reduceIte] at hbn <;> omega
    exact Prod.ext (Fin.ext hvals.1) (Fin.ext hvals.2)
  · simp only [hep, heq, Bool.false_eq_true, ↓reduceIte, low12_finalizeEcc] at hlo
    have hqb : q.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at heq; exact of_decide_eq_true heq.2
    exact False.elim (data_low12_not_ecc_low12 p.1 p.2 ⟨q.2.val, hqb⟩ hlo)
  · simp only [hep, heq, Bool.false_eq_true, ↓reduceIte, low12_finalizeEcc] at hlo
    have hpb : p.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at hep; exact of_decide_eq_true hep.2
    exact False.elim (data_low12_not_ecc_low12 q.1 q.2 ⟨p.2.val, hpb⟩ hlo.symm)
  · simp only [hep, heq, ↓reduceIte] at h
    have hp50 : p.1.val = 50 := by simp only [isEccBit, Bool.and_eq_true, beq_iff_eq] at hep; exact hep.1
    have hq50 : q.1.val = 50 := by simp only [isEccBit, Bool.and_eq_true, beq_iff_eq] at heq; exact heq.1
    have hpb : p.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at hep; exact of_decide_eq_true hep.2
    have hqb : q.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at heq; exact of_decide_eq_true heq.2
    have hpow : ∀ a b : Fin 13, (1#13 <<< a.val) = (1#13 <<< b.val) → a.val = b.val := by decide
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (hpow ⟨p.2.val, hpb⟩ ⟨q.2.val, hqb⟩ h))

/-! ## Section 5: Syndrome Decoder, SEC Recovery & DED Rejection -/
def decodeEccLow12Aux (lo : Nat) : Nat → Option BitPos
  | 0 => if lo = 0 then some (⟨50, by decide⟩, ⟨12, by decide⟩) else none
  | k + 1 => if h : k < 12 ∧ lo = 2 ^ k then some (⟨50, by decide⟩, ⟨k, by omega⟩) else decodeEccLow12Aux lo k
def decodeEccLow12 (lo : Nat) : Option BitPos := decodeEccLow12Aux lo 12
def decodeDataLow12 (lo : Nat) : Option BitPos :=
  if h1 : 800 ≤ lo ∧ lo ≤ 1023 then some (⟨(lo - 800) / 32, by omega⟩, ⟨(lo - 800) % 32, by omega⟩)
  else if h2 : 1056 ≤ lo ∧ lo ≤ 2047 then some (⟨(lo - 832) / 32, by omega⟩, ⟨(lo - 832) % 32, by omega⟩)
  else if h3 : 2080 ≤ lo ∧ lo ≤ 4095 then
    let idx := (lo - 864) / 32; let bit := (lo - 864) % 32
    if idx = 50 && bit < 13 then none else some (⟨idx, by omega⟩, ⟨bit, by omega⟩)
  else none
def decodeSyndrome (s : BitVec 13) : Option BitPos :=
  if s = 0#13 || !(parity13 s) then none
  else match decodeEccLow12 (low12 s) with | some p => some p | none => decodeDataLow12 (low12 s)
def correctFrame (f : Frame) : Option Frame :=
  let s := syndrome f
  if s = 0#13 then some f else match decodeSyndrome s with | some p => some (flipBit f p) | none => none
private theorem decodeEccLow12_none_of_data (lo : Nat)
    (h : (800 ≤ lo ∧ lo ≤ 1023) ∨ (1056 ≤ lo ∧ lo ≤ 2047) ∨ (2080 ≤ lo ∧ lo ≤ 4095)) :
    decodeEccLow12 lo = none := by
  have hpow : ∀ k : Fin 12, 2 ^ k.val < 800 ∨ 2 ^ k.val = 1024 ∨ 2 ^ k.val = 2048 := by decide
  have haux : ∀ n ≤ 12, decodeEccLow12Aux lo n = none := by
    intro n hn; induction n with
    | zero => unfold decodeEccLow12Aux; split <;> first | omega | rfl
    | succ k ih =>
      unfold decodeEccLow12Aux; split
      · next hk => have hpk := hpow ⟨k, hk.1⟩; dsimp at hpk; omega
      · exact ih (by omega)
  exact haux 12 (Nat.le_refl _)
private theorem decodeSyndrome_eccBits :
    ∀ k : Fin 13, decodeSyndrome (singleBitSyndrome (⟨50, by decide⟩, ⟨k.val, by omega⟩)) =
      some (⟨50, by decide⟩, ⟨k.val, by omega⟩) := by decide
private theorem decodeDataLow12_lo (p : BitPos) (lo : Nat)
    (hlo : lo = bitCodeNat p.1.val p.2.val - 4096) (he : isEccBit p = false) :
    decodeDataLow12 lo = some p := by
  have hnot_ecc : ¬ (p.1.val = 50 ∧ p.2.val < 13) := fun ⟨h50, hb⟩ => by simp [isEccBit, h50, hb] at he
  have hi := p.1.isLt; have hb := p.2.isLt; unfold bitCodeNat baseOffset at hlo; unfold decodeDataLow12
  by_cases h37 : p.1.val > 37
  · simp only [h37, ↓reduceIte] at hlo
    have h1 : ¬ (800 ≤ lo ∧ lo ≤ 1023) := by omega
    have h2 : ¬ (1056 ≤ lo ∧ lo ≤ 2047) := by omega
    have h3 : 2080 ≤ lo ∧ lo ≤ 4095 := by omega
    have hdiv : (lo - 864) / 32 = p.1.val := by omega
    have hmod : (lo - 864) % 32 = p.2.val := by omega
    have hguard : (decide ((lo - 864) / 32 = 50) && decide ((lo - 864) % 32 < 13)) = false := by
      rw [hdiv, hmod]; by_cases h50 : p.1.val = 50
      · simp [h50]; omega
      · simp [h50]
    simp only [h1, h2, h3, ↓reduceDIte, hguard, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
  · by_cases h6 : p.1.val > 6
    · simp only [h37, h6, ↓reduceIte] at hlo
      have h1 : ¬ (800 ≤ lo ∧ lo ≤ 1023) := by omega
      have h2 : 1056 ≤ lo ∧ lo ≤ 2047 := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · simp only [h37, h6, ↓reduceIte] at hlo
      have h1 : 800 ≤ lo ∧ lo ≤ 1023 := by omega
      simp only [h1]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
theorem decodeSyndrome_singleBit (p : BitPos) : decodeSyndrome (singleBitSyndrome p) = some p := by
  cases he : isEccBit p
  · have hne := singleBitSyndrome_ne_zero p; have hpar := singleBitSyndrome_odd_parity p
    have hlo : low12 (singleBitSyndrome p) = bitCodeNat p.1.val p.2.val - 4096 := by
      simp only [singleBitSyndrome, he, Bool.false_eq_true, ↓reduceIte, low12_finalizeEcc, low12_bitCode]
    unfold decodeSyndrome
    simp only [hne, decide_false, hpar, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlo]
    rw [decodeEccLow12_none_of_data _ (bitCodeNat_range p.1 p.2)]
    exact decodeDataLow12_lo p _ rfl he
  · have h50 : p.1 = ⟨50, by decide⟩ := by simp only [isEccBit, Bool.and_eq_true, beq_iff_eq] at he; exact Fin.ext he.1
    have hb : p.2.val < 13 := by simp only [isEccBit, Bool.and_eq_true] at he; exact of_decide_eq_true he.2
    rw [show p = (⟨50, by decide⟩, ⟨p.2.val, by omega⟩) from Prod.ext h50 rfl]
    exact decodeSyndrome_eccBits ⟨p.2.val, hb⟩

/-! ## Section 6: Main Xilinx Series-7 Word-50 SEC/DED Theorems -/
theorem sec_single_bit_nonzero (f : Frame) (hf : isValidFrame f) (p : BitPos) :
    syndrome (flipBit f p) ≠ 0#13 := by
  rw [syndrome_flipBit_valid f hf p]; exact singleBitSyndrome_ne_zero p
theorem sec_single_bit_odd_parity (f : Frame) (hf : isValidFrame f) (p : BitPos) :
    parity13 (syndrome (flipBit f p)) = true := by
  rw [syndrome_flipBit_valid f hf p]; exact singleBitSyndrome_odd_parity p
theorem sec_single_bit_unique_id (f : Frame) (hf : isValidFrame f) (p q : BitPos)
    (h : syndrome (flipBit f p) = syndrome (flipBit f q)) : p = q := by
  rw [syndrome_flipBit_valid f hf p, syndrome_flipBit_valid f hf q] at h
  exact singleBitSyndrome_injective p q h
theorem sec_corrects_any_single_bit_flip (f : Frame) (hf : isValidFrame f) (p : BitPos) :
    correctFrame (flipBit f p) = some f := by
  unfold correctFrame; rw [syndrome_flipBit_valid f hf p]
  simp only [singleBitSyndrome_ne_zero p, ↓reduceIte, decodeSyndrome_singleBit p, flipBit_involutive]
theorem ded_double_bit_even_parity (f : Frame) (hf : isValidFrame f) (p q : BitPos) :
    parity13 (syndrome (flipBit (flipBit f p) q)) = false := by
  rw [syndrome_flipTwoBits_valid f hf p q, parity13_xor,
    singleBitSyndrome_odd_parity p, singleBitSyndrome_odd_parity q]; rfl
theorem ded_double_bit_nonzero (f : Frame) (hf : isValidFrame f) (p q : BitPos) (hne : p ≠ q) :
    syndrome (flipBit (flipBit f p) q) ≠ 0#13 := by
  rw [syndrome_flipTwoBits_valid f hf p q]; intro h0
  exact hne (singleBitSyndrome_injective p q ((bv13_xor_eq_zero_iff _ _).mp h0))
theorem ded_double_bit_disjoint_from_single_bit (f : Frame) (hf : isValidFrame f)
    (p q r : BitPos) : syndrome (flipBit (flipBit f p) q) ≠ singleBitSyndrome r := by
  intro h; have h1 := ded_double_bit_even_parity f hf p q
  rw [h, singleBitSyndrome_odd_parity r] at h1; exact Bool.false_ne_true h1.symm
theorem ded_rejects_any_double_bit_flip (f : Frame) (hf : isValidFrame f)
    (p q : BitPos) (hne : p ≠ q) : correctFrame (flipBit (flipBit f p) q) = none := by
  unfold correctFrame
  simp only [ded_double_bit_nonzero f hf p q hne, ↓reduceIte, decodeSyndrome,
    ded_double_bit_even_parity f hf p q, Bool.not_false, Bool.or_true]
/-- Master SEC/DED theorem for Xilinx Series-7 101-word frames with word-50 `icap_ecc`. -/
theorem k7_icap_ecc_secded_sound (f : Frame) (hf : isValidFrame f) :
    (∀ p : BitPos,
      syndrome (flipBit f p) ≠ 0#13 ∧ parity13 (syndrome (flipBit f p)) = true ∧
      decodeSyndrome (syndrome (flipBit f p)) = some p ∧ correctFrame (flipBit f p) = some f) ∧
    (∀ p q : BitPos, syndrome (flipBit f p) = syndrome (flipBit f q) → p = q) ∧
    (∀ p q : BitPos, p ≠ q →
      syndrome (flipBit (flipBit f p) q) ≠ 0#13 ∧
      parity13 (syndrome (flipBit (flipBit f p) q)) = false ∧
      correctFrame (flipBit (flipBit f p) q) = none) :=
  ⟨fun p => ⟨sec_single_bit_nonzero f hf p, sec_single_bit_odd_parity f hf p,
     by rw [syndrome_flipBit_valid f hf p]; exact decodeSyndrome_singleBit p,
     sec_corrects_any_single_bit_flip f hf p⟩,
   fun p q h => sec_single_bit_unique_id f hf p q h,
   fun p q hne => ⟨ded_double_bit_nonzero f hf p q hne, ded_double_bit_even_parity f hf p q,
     ded_rejects_any_double_bit_flip f hf p q hne⟩⟩

end ZedK7IcapEccSecded
