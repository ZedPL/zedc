/-
  Xilinx 7-Series Kintex-7 Word-50 13-Bit Hamming SECDED ECC Formal Proof
  ZedPL v0.9.1 — Pure Lean 4 Core (`Init` only, no Mathlib)
  Zero-trust: verified with `lean --trust=0 -DwarningAsError=true` with zero warnings
  and no unverified postulates or escape hatches.
-/

namespace K7Word50SecdedEccProof

/-! ## Section 1: Frame Geometry, Inductive Types & Word-50 ECC Model -/

/-- Mask preserving HCLK bits `[31:13]` of Word 50 and clearing ECC bits `[12:0]`. -/
def WORD50_HCLK_MASK : BitVec 32 := 0xFFFFE000#32

/-- Bit 12 (`0x1000`) stores the overall even-parity extension bit of the 13-bit SECDED code. -/
def OVERALL_PARITY_BIT : BitVec 13 := 0x1000#13

/-- A bit position inside a 101-word × 32-bit Xilinx 7-Series configuration frame (3,232 bits). -/
structure FramePos where
  word : Fin 101
  bit  : Fin 32
  deriving DecidableEq, Repr

theorem FramePos.ext {p q : FramePos} (hw : p.word = q.word) (hb : p.bit = q.bit) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact ⟨hw, hb⟩

/-- Classification of a bit position as either a payload/HCLK data bit or one of the 13 Word-50 ECC bits. -/
inductive BitKind where
  | dataBit
  | eccCheckBit (idx : Fin 13)
  deriving DecidableEq, Repr

/-- Outcome of classifying a 13-bit SECDED syndrome. -/
inductive EccClassification where
  | noError
  | singleBitError (pos : FramePos)
  | doubleBitError
  | unmappedOddSyndrome
  deriving DecidableEq, Repr

/-- A 101-word Xilinx 7-Series configuration frame. -/
structure Frame7 where
  words : Fin 101 → BitVec 32

/-- Structured diagnostic report produced by checking a frame's Word-50 ECC. -/
structure SyndromeReport where
  syndrome       : BitVec 13
  overallParity  : Bool
  classification : EccClassification
  deriving DecidableEq, Repr

def classifyPos (p : FramePos) : BitKind :=
  if h : p.word.val = 50 ∧ p.bit.val < 13 then
    .eccCheckBit ⟨p.bit.val, h.2⟩
  else
    .dataBit

def isEccPos (p : FramePos) : Bool :=
  p.word.val == 50 && p.bit.val < 13

def isDataPos (p : FramePos) : Bool :=
  !(isEccPos p)

def frameXor (f g : Frame7) : Frame7 :=
  ⟨fun i => f.words i ^^^ g.words i⟩

def unitBit32 (b : Fin 32) : BitVec 32 :=
  1#32 <<< b.val

def unitFrame (p : FramePos) : Frame7 :=
  ⟨fun i => if i = p.word then unitBit32 p.bit else 0#32⟩

def flipBit (f : Frame7) (p : FramePos) : Frame7 :=
  frameXor f (unitFrame p)

def getBit (f : Frame7) (p : FramePos) : Bool :=
  (f.words p.word).getLsbD p.bit.val

theorem Frame7.ext {f g : Frame7} (h : ∀ i, f.words i = g.words i) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext i; exact h i

theorem flipBit_involutive (f : Frame7) (p : FramePos) :
    flipBit (flipBit f p) p = f := by
  apply Frame7.ext; intro i
  simp only [flipBit, frameXor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem flipBit_comm (f : Frame7) (p q : FramePos) :
    flipBit (flipBit f p) q = flipBit (flipBit f q) p := by
  apply Frame7.ext; intro i
  simp only [flipBit, frameXor, BitVec.xor_assoc]
  congr 1
  exact BitVec.xor_comm _ _

/--
  Xilinx 7-Series `icap_ecc` word base offset (UG470 / prjxray).
  Skips power-of-two syndrome positions `[1024..1055]` (at word 7) and `[2048..2079]` (at word 38)
  in the low 12 bits so data-bit syndromes never collide with the 12 Hamming parity-bit syndromes.
-/
def wordBaseOffset (w : Nat) : Nat :=
  if w > 37 then w * 32 + 4960
  else if w > 6 then w * 32 + 4928
  else w * 32 + 4896

def bitCodeNat (w b : Nat) : Nat :=
  wordBaseOffset w + b

def bitCode13 (w b : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (bitCodeNat w b)

def maskWord50 (w : Fin 101) (data : BitVec 32) : BitVec 32 :=
  if w.val = 50 then data &&& WORD50_HCLK_MASK else data

def wordEccFold (w : Nat) (masked : BitVec 32) : Nat → BitVec 13
  | 0 => 0#13
  | b + 1 =>
    let acc := wordEccFold w masked b
    if masked.getLsbD b then acc ^^^ bitCode13 w b else acc

def icapEccStep (w : Fin 101) (data : BitVec 32) (acc : BitVec 13) : BitVec 13 :=
  acc ^^^ wordEccFold w.val (maskWord50 w data) 32

def xorParityPrefix (v : BitVec 13) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorParityPrefix v k) (v.getLsbD k)

def parity12 (v : BitVec 13) : Bool := xorParityPrefix v 12
def parity13 (v : BitVec 13) : Bool := xorParityPrefix v 13

def rawFrameEccFold (f : Frame7) : Nat → BitVec 13
  | 0 => 0#13
  | n + 1 =>
    let prev := rawFrameEccFold f n
    if h : n < 101 then icapEccStep ⟨n, h⟩ (f.words ⟨n, h⟩) prev else prev

def rawFrameEcc (f : Frame7) : BitVec 13 :=
  rawFrameEccFold f 101

/-- Sets bit 12 so the full 13-bit codeword parity matches the UG470 `icap_ecc` finalization step. -/
def finalizeHamming13 (raw : BitVec 13) : BitVec 13 :=
  if parity12 raw then raw ^^^ OVERALL_PARITY_BIT else raw

def computeFrameEcc (f : Frame7) : BitVec 13 :=
  finalizeHamming13 (rawFrameEcc f)

def storedWord50Ecc (f : Frame7) : BitVec 13 :=
  BitVec.setWidth 13 (f.words ⟨50, by decide⟩)

/-- Stamps the computed 13-bit ECC into Word 50 bits `[12:0]`, preserving all 3,219 other bits. -/
def encodeFrame (f : Frame7) : Frame7 :=
  let ecc32 := BitVec.setWidth 32 (computeFrameEcc f)
  ⟨fun i => if i.val = 50 then (f.words i &&& WORD50_HCLK_MASK) ||| ecc32 else f.words i⟩

def frameSyndrome (f : Frame7) : BitVec 13 :=
  computeFrameEcc f ^^^ storedWord50Ecc f

def isValidFrame (f : Frame7) : Prop :=
  frameSyndrome f = 0#13

/-! ## Section 2: GF(2) Linearity of ECC, Parity & Syndrome -/

private theorem bv13_xor_reassoc (a b c d : BitVec 13) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem bv13_ite_xor (a b : Bool) (x y c : BitVec 13) :
    (if xor a b then (x ^^^ y) ^^^ c else x ^^^ y) =
      (if a then x ^^^ c else x) ^^^ (if b then y ^^^ c else y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  cases a <;> cases b <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor] <;>
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem bv13_xor_eq_zero_iff (a b : BitVec 13) : a ^^^ b = 0#13 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · intro h; subst h; exact BitVec.xor_self

theorem maskWord50_xor (w : Fin 101) (d1 d2 : BitVec 32) :
    maskWord50 w (d1 ^^^ d2) = maskWord50 w d1 ^^^ maskWord50 w d2 := by
  unfold maskWord50; split
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases d1.getLsbD i <;> cases d2.getLsbD i <;> cases WORD50_HCLK_MASK.getLsbD i <;> rfl
  · rfl

theorem wordEccFold_zero (w k : Nat) : wordEccFold w 0#32 k = 0#13 := by
  induction k with
  | zero => rfl
  | succ b ih => simp [wordEccFold, ih]

theorem wordEccFold_xor (w : Nat) (d1 d2 : BitVec 32) (k : Nat) :
    wordEccFold w (d1 ^^^ d2) k = wordEccFold w d1 k ^^^ wordEccFold w d2 k := by
  induction k with
  | zero => simp [wordEccFold]
  | succ b ih =>
    simp only [wordEccFold, BitVec.getLsbD_xor, ih]
    exact bv13_ite_xor _ _ _ _ _

theorem icapEccStep_xor (w : Fin 101) (d1 d2 : BitVec 32) (a1 a2 : BitVec 13) :
    icapEccStep w (d1 ^^^ d2) (a1 ^^^ a2) = icapEccStep w d1 a1 ^^^ icapEccStep w d2 a2 := by
  simp only [icapEccStep, maskWord50_xor, wordEccFold_xor]
  exact bv13_xor_reassoc a1 a2 _ _

theorem rawFrameEccFold_xor (f g : Frame7) (n : Nat) :
    rawFrameEccFold (frameXor f g) n = rawFrameEccFold f n ^^^ rawFrameEccFold g n := by
  induction n with
  | zero => simp [rawFrameEccFold]
  | succ k ih =>
    simp only [rawFrameEccFold, ih]
    split
    · simp only [frameXor]
      exact icapEccStep_xor _ _ _ _ _
    · rfl

theorem xorParityPrefix_xor (x y : BitVec 13) (k : Nat) :
    xorParityPrefix (x ^^^ y) k = xor (xorParityPrefix x k) (xorParityPrefix y k) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [xorParityPrefix, BitVec.getLsbD_xor, ih]
    cases xorParityPrefix x n <;> cases xorParityPrefix y n <;>
      cases x.getLsbD n <;> cases y.getLsbD n <;> rfl

theorem parity12_xor (x y : BitVec 13) : parity12 (x ^^^ y) = xor (parity12 x) (parity12 y) :=
  xorParityPrefix_xor x y 12

theorem parity13_xor (x y : BitVec 13) : parity13 (x ^^^ y) = xor (parity13 x) (parity13 y) :=
  xorParityPrefix_xor x y 13

theorem finalizeHamming13_xor (x y : BitVec 13) :
    finalizeHamming13 (x ^^^ y) = finalizeHamming13 x ^^^ finalizeHamming13 y := by
  simp only [finalizeHamming13, parity12_xor]
  exact bv13_ite_xor _ _ _ _ _

theorem computeFrameEcc_xor (f g : Frame7) :
    computeFrameEcc (frameXor f g) = computeFrameEcc f ^^^ computeFrameEcc g := by
  simp only [computeFrameEcc, rawFrameEcc, rawFrameEccFold_xor, finalizeHamming13_xor]

theorem storedWord50Ecc_xor (f g : Frame7) :
    storedWord50Ecc (frameXor f g) = storedWord50Ecc f ^^^ storedWord50Ecc g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [storedWord50Ecc, frameXor, hi]

/-- Theorem 1: The 13-bit frame syndrome is strictly linear over GF(2). -/
theorem frameSyndrome_xor (f g : Frame7) :
    frameSyndrome (frameXor f g) = frameSyndrome f ^^^ frameSyndrome g := by
  simp only [frameSyndrome, computeFrameEcc_xor, storedWord50Ecc_xor]
  exact bv13_xor_reassoc _ _ _ _

/-! ## Section 3: Encoding Validity, Idempotence & Data-Bit Preservation -/

private theorem maskWord50_encodeFrame (f : Frame7) (w : Fin 101) :
    maskWord50 w ((encodeFrame f).words w) = maskWord50 w (f.words w) := by
  simp only [maskWord50, encodeFrame]; split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h13 : i < 13
    · simp [(by decide : ∀ k : Fin 13, WORD50_HCLK_MASK.getLsbD k.val = false) ⟨i, h13⟩]
    · simp [BitVec.getLsbD_of_ge (computeFrameEcc f) i (by omega)]
  · rfl

private theorem rawFrameEccFold_encodeFrame (f : Frame7) (n : Nat) :
    rawFrameEccFold (encodeFrame f) n = rawFrameEccFold f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rawFrameEccFold, ih]; split
    · simp only [icapEccStep, maskWord50_encodeFrame]
    · rfl

theorem computeFrameEcc_encodeFrame (f : Frame7) :
    computeFrameEcc (encodeFrame f) = computeFrameEcc f := by
  simp only [computeFrameEcc, rawFrameEcc, rawFrameEccFold_encodeFrame]

theorem storedWord50Ecc_encodeFrame (f : Frame7) :
    storedWord50Ecc (encodeFrame f) = computeFrameEcc f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm := (by decide : ∀ k : Fin 13, WORD50_HCLK_MASK.getLsbD k.val = false) ⟨i, hi⟩
  have hi32 : i < 32 := by omega
  simp only [storedWord50Ecc, encodeFrame, ↓reduceIte, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, hi, hi32, decide_true, Bool.true_and,
    hm, Bool.and_false, Bool.false_or]

/-- Theorem 2: Any encoded frame has zero syndrome (`isValidFrame`). -/
theorem encodeFrame_syndrome_zero (f : Frame7) : isValidFrame (encodeFrame f) := by
  simp only [isValidFrame, frameSyndrome, computeFrameEcc_encodeFrame,
    storedWord50Ecc_encodeFrame, BitVec.xor_self]

/-- Theorem 3: A frame is valid iff its stored Word-50 ECC bits `[12:0]` equal its computed ECC. -/
theorem syndrome_zero_iff_ecc_matches (f : Frame7) :
    isValidFrame f ↔ computeFrameEcc f = storedWord50Ecc f :=
  bv13_xor_eq_zero_iff (computeFrameEcc f) (storedWord50Ecc f)

/-- Theorem 4: Encoding is idempotent (`encodeFrame (encodeFrame f) = encodeFrame f`). -/
theorem encodeFrame_idempotent (f : Frame7) :
    encodeFrame (encodeFrame f) = encodeFrame f := by
  apply Frame7.ext; intro w
  have hce : computeFrameEcc (encodeFrame f) = computeFrameEcc f := computeFrameEcc_encodeFrame f
  change (if w.val = 50 then ((encodeFrame f).words w &&& WORD50_HCLK_MASK) |||
      BitVec.setWidth 32 (computeFrameEcc (encodeFrame f)) else (encodeFrame f).words w) =
    (if w.val = 50 then (f.words w &&& WORD50_HCLK_MASK) |||
      BitVec.setWidth 32 (computeFrameEcc f) else f.words w)
  rw [hce]
  simp only [encodeFrame]
  split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h13 : i < 13
    · have hm := (by decide : ∀ k : Fin 13, WORD50_HCLK_MASK.getLsbD k.val = false) ⟨i, h13⟩
      simp [hm]
    · have hge := BitVec.getLsbD_of_ge (computeFrameEcc f) i (by omega)
      simp [hge]
  · rfl

/-- Theorem 5: Encoding preserves all 3,219 non-ECC data and HCLK bits verbatim. -/
theorem encodeFrame_preserves_data_bits (f : Frame7) (p : FramePos) (hd : isDataPos p = true) :
    getBit (encodeFrame f) p = getBit f p := by
  simp only [getBit, encodeFrame]
  split
  · next h50 =>
    have hge : 13 ≤ p.bit.val := by
      simp only [isDataPos, isEccPos, h50, beq_self_eq_true, Bool.true_and,
        Bool.not_eq_true', decide_eq_false_iff_not] at hd
      omega
    have hm : WORD50_HCLK_MASK.getLsbD p.bit.val = true :=
      (by decide : ∀ b : Fin 32, 13 ≤ b.val → WORD50_HCLK_MASK.getLsbD b.val = true) p.bit hge
    have he0 : (BitVec.setWidth 32 (computeFrameEcc f)).getLsbD p.bit.val = false := by
      simp only [BitVec.getLsbD_setWidth, p.bit.isLt, decide_true, Bool.true_and]
      exact BitVec.getLsbD_of_ge (computeFrameEcc f) p.bit.val hge
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hm, he0, Bool.and_true, Bool.or_false]
  · rfl

/-! ## Section 4: Closed-Form Unit-Bit Syndrome, Odd Parity & Injectivity -/

/-- Closed-form 13-bit syndrome induced by flipping bit `p` in any valid frame. -/
def singleBitSyndrome (p : FramePos) : BitVec 13 :=
  if isEccPos p then 1#13 <<< p.bit.val else finalizeHamming13 (bitCode13 p.word.val p.bit.val)

private theorem wordEccFold_unitBit (w : Nat) (b : Fin 32) (k : Nat) (hk : k ≤ 32) :
    wordEccFold w (unitBit32 b) k = if b.val < k then bitCode13 w b.val else 0#13 := by
  induction k with
  | zero => simp [wordEccFold]
  | succ j ih =>
    have hbit : (unitBit32 b).getLsbD j = decide (j = b.val) :=
      (by decide : ∀ x y : Fin 32, (1#32 <<< x.val).getLsbD y.val = decide (y.val = x.val))
        b ⟨j, by omega⟩
    simp only [wordEccFold, ih (by omega), hbit]
    by_cases hbj : b.val < j
    · have hne : j ≠ b.val := by omega
      simp [hbj, (by omega : b.val < j + 1), hne]
    · by_cases heq : j = b.val
      · simp [heq]
      · have hnot : ¬ (b.val < j + 1) := by omega
        simp [hbj, heq, hnot]

private theorem maskWord50_unitBit_data (p : FramePos) (hd : isDataPos p = true) :
    maskWord50 p.word (unitBit32 p.bit) = unitBit32 p.bit := by
  simp only [maskWord50, unitBit32]; split
  · next h50 =>
    have hge : 13 ≤ p.bit.val := by
      simp only [isDataPos, isEccPos, h50, beq_self_eq_true, Bool.true_and,
        Bool.not_eq_true', decide_eq_false_iff_not] at hd
      omega
    exact (by decide : ∀ b : Fin 32, 13 ≤ b.val →
      (1#32 <<< b.val) &&& WORD50_HCLK_MASK = 1#32 <<< b.val) p.bit hge
  · rfl

private theorem rawFrameEccFold_unitFrame (p : FramePos) (n : Nat) (hn : n ≤ 101) :
    rawFrameEccFold (unitFrame p) n =
      if p.word.val < n && isDataPos p then bitCode13 p.word.val p.bit.val else 0#13 := by
  induction n with
  | zero => simp [rawFrameEccFold]
  | succ k ih =>
    have hk : k < 101 := by omega
    simp only [rawFrameEccFold, hk, ↓reduceDIte, ih (by omega), icapEccStep]
    simp only [unitFrame]
    by_cases hpk : p.word.val < k
    · have hne : (⟨k, hk⟩ : Fin 101) ≠ p.word := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, hpk, (by omega : p.word.val < k + 1), maskWord50, wordEccFold_zero]
    · by_cases heq : k = p.word.val
      · rw [show (⟨k, hk⟩ : Fin 101) = p.word from Fin.ext heq]
        simp only [↓reduceIte, hpk, decide_false, Bool.false_and, Bool.false_eq_true,
          BitVec.zero_xor, (by omega : p.word.val < k + 1), decide_true, Bool.true_and]
        cases hd : isDataPos p
        · have hecc : isEccPos p = true := by
            simp only [isDataPos, Bool.not_eq_false'] at hd; exact hd
          have h50 : p.word = ⟨50, by decide⟩ := by
            simp only [isEccPos, Bool.and_eq_true, beq_iff_eq] at hecc; exact Fin.ext hecc.1
          have hb : p.bit.val < 13 := by
            simp only [isEccPos, Bool.and_eq_true] at hecc; exact of_decide_eq_true hecc.2
          have hm0 : maskWord50 ⟨50, by decide⟩ (unitBit32 p.bit) = 0#32 := by
            simp only [maskWord50, unitBit32, ↓reduceIte]
            exact (by decide : ∀ b : Fin 32, b.val < 13 →
              (1#32 <<< b.val) &&& WORD50_HCLK_MASK = 0#32) p.bit hb
          rw [h50, hm0, wordEccFold_zero]; rfl
        · rw [maskWord50_unitBit_data p hd, wordEccFold_unitBit _ _ 32 (Nat.le_refl _)]
          simp [p.bit.isLt, heq]
      · have hne : (⟨k, hk⟩ : Fin 101) ≠ p.word := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ (p.word.val < k + 1) := by omega
        simp [hne, hpk, hnot, maskWord50, wordEccFold_zero]

theorem computeFrameEcc_unitFrame (p : FramePos) :
    computeFrameEcc (unitFrame p) =
      if isDataPos p then finalizeHamming13 (bitCode13 p.word.val p.bit.val) else 0#13 := by
  simp only [computeFrameEcc, rawFrameEcc, rawFrameEccFold_unitFrame p 101 (Nat.le_refl _),
    p.word.isLt, decide_true, Bool.true_and]
  cases isDataPos p <;> simp [finalizeHamming13, parity12, xorParityPrefix]

theorem storedWord50Ecc_unitFrame (p : FramePos) :
    storedWord50Ecc (unitFrame p) =
      if isEccPos p then 1#13 <<< p.bit.val else 0#13 := by
  simp only [storedWord50Ecc, unitFrame, unitBit32, isEccPos]
  by_cases h50 : p.word.val = 50
  · rw [show (⟨50, by decide⟩ : Fin 101) = p.word from Fin.ext h50.symm]
    simp only [↓reduceIte, h50, beq_self_eq_true, Bool.true_and]
    exact (by decide : ∀ b : Fin 32, BitVec.setWidth 13 (1#32 <<< b.val) =
      if decide (b.val < 13) then 1#13 <<< b.val else 0#13) p.bit
  · have hne : (⟨50, by decide⟩ : Fin 101) ≠ p.word :=
      fun h => h50 (congrArg Fin.val h).symm
    simp only [hne, ↓reduceIte, beq_false_of_ne h50, Bool.false_and, Bool.false_eq_true]
    rfl

theorem frameSyndrome_unitFrame (p : FramePos) :
    frameSyndrome (unitFrame p) = singleBitSyndrome p := by
  simp only [frameSyndrome, computeFrameEcc_unitFrame, storedWord50Ecc_unitFrame, singleBitSyndrome]
  cases he : isEccPos p <;> simp [isDataPos, he]

theorem frameSyndrome_flipBit_valid (f : Frame7) (hf : isValidFrame f) (p : FramePos) :
    frameSyndrome (flipBit f p) = singleBitSyndrome p := by
  rw [flipBit, frameSyndrome_xor, hf, BitVec.zero_xor, frameSyndrome_unitFrame]

theorem frameSyndrome_flipTwoBits_valid (f : Frame7) (hf : isValidFrame f) (p q : FramePos) :
    frameSyndrome (flipBit (flipBit f p) q) = singleBitSyndrome p ^^^ singleBitSyndrome q := by
  rw [flipBit, frameSyndrome_xor, frameSyndrome_flipBit_valid f hf p, frameSyndrome_unitFrame]

theorem frameSyndrome_flipThreeBits_valid (f : Frame7) (hf : isValidFrame f) (p q r : FramePos) :
    frameSyndrome (flipBit (flipBit (flipBit f p) q) r) =
      singleBitSyndrome p ^^^ singleBitSyndrome q ^^^ singleBitSyndrome r := by
  rw [flipBit, frameSyndrome_xor, frameSyndrome_flipTwoBits_valid f hf p q, frameSyndrome_unitFrame]

theorem bitCodeNat_bounds (w : Fin 101) (b : Fin 32) :
    4896 ≤ bitCodeNat w.val b.val ∧ bitCodeNat w.val b.val < 8192 := by
  have hw := w.isLt; have hb := b.isLt
  unfold bitCodeNat wordBaseOffset; split
  · omega
  · split <;> omega

theorem bitCode13_msb_true (w : Fin 101) (b : Fin 32) :
    (bitCode13 w.val b.val).getLsbD 12 = true := by
  have ⟨hlo, hhi⟩ := bitCodeNat_bounds w b
  simp only [bitCode13, BitVec.getLsbD_ofNat, show (12 : Nat) < 13 by decide, decide_true,
    Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
    (by omega : bitCodeNat w.val b.val / 2 ^ 12 = 1)]
  rfl

theorem parity13_finalizeHamming13 (v : BitVec 13) :
    parity13 (finalizeHamming13 v) = v.getLsbD 12 := by
  have hp12 : parity12 (finalizeHamming13 v) = parity12 v := by
    unfold finalizeHamming13; split
    · rw [parity12_xor, (by decide : parity12 OVERALL_PARITY_BIT = false), Bool.xor_false]
    · rfl
  have h13 : parity13 (finalizeHamming13 v) =
      xor (parity12 (finalizeHamming13 v)) ((finalizeHamming13 v).getLsbD 12) := rfl
  rw [h13, hp12]; unfold finalizeHamming13
  cases hp : parity12 v <;> simp [OVERALL_PARITY_BIT]

theorem singleBitSyndrome_odd_parity (p : FramePos) :
    parity13 (singleBitSyndrome p) = true := by
  unfold singleBitSyndrome; split
  · next he =>
    have hb : p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true] at he; exact of_decide_eq_true he.2
    exact (by decide : ∀ k : Fin 13, parity13 (1#13 <<< k.val) = true) ⟨p.bit.val, hb⟩
  · rw [parity13_finalizeHamming13]; exact bitCode13_msb_true p.word p.bit

theorem singleBitSyndrome_ne_zero (p : FramePos) :
    singleBitSyndrome p ≠ 0#13 := by
  intro h
  have hp := singleBitSyndrome_odd_parity p
  rw [h, (by decide : parity13 0#13 = false)] at hp
  exact Bool.false_ne_true hp

def low12 (v : BitVec 13) : Nat := v.toNat % 4096

theorem low12_finalizeHamming13 (v : BitVec 13) :
    low12 (finalizeHamming13 v) = low12 v := by
  unfold finalizeHamming13 low12 OVERALL_PARITY_BIT; split
  · have htr : (v ^^^ 0x1000#13).setWidth 12 = v.setWidth 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 := (by decide : ∀ k : Fin 12, (0x1000#13).getLsbD k.val = false) ⟨i, hi⟩
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_xor, h0, Bool.xor_false]
    have hnat := congrArg BitVec.toNat htr
    simp only [BitVec.toNat_setWidth] at hnat
    exact hnat
  · rfl

theorem low12_bitCode13 (w : Fin 101) (b : Fin 32) :
    low12 (bitCode13 w.val b.val) = bitCodeNat w.val b.val - 4096 := by
  have ⟨hlo, hhi⟩ := bitCodeNat_bounds w b
  simp only [low12, bitCode13, BitVec.toNat_ofNat]; omega

private theorem bitCodeNat_low12_bands (w : Fin 101) (b : Fin 32) :
    (800 ≤ bitCodeNat w.val b.val - 4096 ∧ bitCodeNat w.val b.val - 4096 ≤ 1023) ∨
    (1056 ≤ bitCodeNat w.val b.val - 4096 ∧ bitCodeNat w.val b.val - 4096 ≤ 2047) ∨
    (2080 ≤ bitCodeNat w.val b.val - 4096 ∧ bitCodeNat w.val b.val - 4096 ≤ 4095) := by
  have hw := w.isLt; have hb := b.isLt
  unfold bitCodeNat wordBaseOffset; split
  · right; right; omega
  · split
    · right; left; omega
    · left; omega

private theorem data_low12_disjoint_ecc_low12 (w : Fin 101) (b : Fin 32) (k : Fin 13) :
    low12 (bitCode13 w.val b.val) ≠ low12 (1#13 <<< k.val) := by
  rw [low12_bitCode13]
  have hbands := bitCodeNat_low12_bands w b
  have hecc : low12 (1#13 <<< k.val) < 800 ∨ low12 (1#13 <<< k.val) = 1024 ∨
      low12 (1#13 <<< k.val) = 2048 := by revert k; decide
  omega

/-- Theorem 6: All 3,232 single-bit syndromes are pairwise distinct (injectivity). -/
theorem singleBitSyndrome_injective (p q : FramePos)
    (h : singleBitSyndrome p = singleBitSyndrome q) : p = q := by
  have hlo := congrArg low12 h
  unfold singleBitSyndrome at h hlo
  cases hep : isEccPos p <;> cases heq : isEccPos q
  · simp only [hep, heq, Bool.false_eq_true, ↓reduceIte, low12_finalizeHamming13,
      low12_bitCode13] at hlo
    have ⟨hp1, _⟩ := bitCodeNat_bounds p.word p.bit
    have ⟨hq1, _⟩ := bitCodeNat_bounds q.word q.bit
    have hpw := p.word.isLt; have hpb := p.bit.isLt
    have hqw := q.word.isLt; have hqb := q.bit.isLt
    have hbn : bitCodeNat p.word.val p.bit.val = bitCodeNat q.word.val q.bit.val := by omega
    unfold bitCodeNat wordBaseOffset at hbn
    have hvals : p.word.val = q.word.val ∧ p.bit.val = q.bit.val := by
      by_cases hp37 : p.word.val > 37 <;> by_cases hq37 : q.word.val > 37 <;>
        by_cases hp6 : p.word.val > 6 <;> by_cases hq6 : q.word.val > 6 <;>
        simp only [hp37, hq37, hp6, hq6, ↓reduceIte] at hbn <;> omega
    exact FramePos.ext (Fin.ext hvals.1) (Fin.ext hvals.2)
  · simp only [hep, heq, Bool.false_eq_true, ↓reduceIte, low12_finalizeHamming13] at hlo
    have hqb : q.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true] at heq; exact of_decide_eq_true heq.2
    exact False.elim (data_low12_disjoint_ecc_low12 p.word p.bit ⟨q.bit.val, hqb⟩ hlo)
  · simp only [hep, heq, Bool.false_eq_true, ↓reduceIte, low12_finalizeHamming13] at hlo
    have hpb : p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true] at hep; exact of_decide_eq_true hep.2
    exact False.elim (data_low12_disjoint_ecc_low12 q.word q.bit ⟨p.bit.val, hpb⟩ hlo.symm)
  · simp only [hep, heq, ↓reduceIte] at h
    have hp50 : p.word.val = 50 := by
      simp only [isEccPos, Bool.and_eq_true, beq_iff_eq] at hep; exact hep.1
    have hq50 : q.word.val = 50 := by
      simp only [isEccPos, Bool.and_eq_true, beq_iff_eq] at heq; exact heq.1
    have hpb : p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true] at hep; exact of_decide_eq_true hep.2
    have hqb : q.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true] at heq; exact of_decide_eq_true heq.2
    have hpow : ∀ a b : Fin 13, (1#13 <<< a.val) = (1#13 <<< b.val) → a.val = b.val := by decide
    have hbeq : p.bit.val = q.bit.val := hpow ⟨p.bit.val, hpb⟩ ⟨q.bit.val, hqb⟩ h
    exact FramePos.ext (Fin.ext (by omega)) (Fin.ext hbeq)

/-! ## Section 5: Syndrome Classifier & SECDED Decoder -/

def decodeEccBitLow12Aux (lo : Nat) : Nat → Option FramePos
  | 0 => if lo = 0 then some ⟨⟨50, by decide⟩, ⟨12, by decide⟩⟩ else none
  | k + 1 =>
    if h : k < 12 ∧ lo = 2 ^ k then some ⟨⟨50, by decide⟩, ⟨k, by omega⟩⟩
    else decodeEccBitLow12Aux lo k

def decodeEccBitLow12 (lo : Nat) : Option FramePos :=
  decodeEccBitLow12Aux lo 12

def decodeDataBitLow12 (lo : Nat) : Option FramePos :=
  if h1 : 800 ≤ lo ∧ lo ≤ 1023 then
    some ⟨⟨(lo - 800) / 32, by omega⟩, ⟨(lo - 800) % 32, by omega⟩⟩
  else if h2 : 1056 ≤ lo ∧ lo ≤ 2047 then
    some ⟨⟨(lo - 832) / 32, by omega⟩, ⟨(lo - 832) % 32, by omega⟩⟩
  else if h3 : 2080 ≤ lo ∧ lo ≤ 4095 then
    let w := (lo - 864) / 32
    let b := (lo - 864) % 32
    if w = 50 && b < 13 then none
    else some ⟨⟨w, by omega⟩, ⟨b, by omega⟩⟩
  else none

def classifySyndrome (s : BitVec 13) : EccClassification :=
  if s = 0#13 then
    .noError
  else if !(parity13 s) then
    .doubleBitError
  else
    match decodeEccBitLow12 (low12 s) with
    | some p => .singleBitError p
    | none =>
      match decodeDataBitLow12 (low12 s) with
      | some p => .singleBitError p
      | none   => .unmappedOddSyndrome

def inspectFrame (f : Frame7) : SyndromeReport :=
  let s := frameSyndrome f
  ⟨s, parity13 s, classifySyndrome s⟩

def secdedDecode (f : Frame7) : Option Frame7 :=
  match classifySyndrome (frameSyndrome f) with
  | .noError             => some f
  | .singleBitError p    => some (flipBit f p)
  | .doubleBitError      => none
  | .unmappedOddSyndrome => none

private theorem decodeEccBitLow12_none_of_bands (lo : Nat)
    (h : (800 ≤ lo ∧ lo ≤ 1023) ∨ (1056 ≤ lo ∧ lo ≤ 2047) ∨ (2080 ≤ lo ∧ lo ≤ 4095)) :
    decodeEccBitLow12 lo = none := by
  have hpow : ∀ k : Fin 12, 2 ^ k.val < 800 ∨ 2 ^ k.val = 1024 ∨ 2 ^ k.val = 2048 := by decide
  have haux : ∀ n ≤ 12, decodeEccBitLow12Aux lo n = none := by
    intro n hn; induction n with
    | zero => unfold decodeEccBitLow12Aux; split <;> first | omega | rfl
    | succ k ih =>
      unfold decodeEccBitLow12Aux; split
      · next hk => have hpk := hpow ⟨k, hk.1⟩; dsimp at hpk; omega
      · exact ih (by omega)
  exact haux 12 (Nat.le_refl _)

private theorem classifySyndrome_eccBits :
    ∀ k : Fin 13,
      classifySyndrome (singleBitSyndrome ⟨⟨50, by decide⟩, ⟨k.val, by omega⟩⟩) =
        .singleBitError ⟨⟨50, by decide⟩, ⟨k.val, by omega⟩⟩ := by
  decide

private theorem decodeDataBitLow12_exact (p : FramePos) (lo : Nat)
    (hlo : lo = bitCodeNat p.word.val p.bit.val - 4096) (he : isEccPos p = false) :
    decodeDataBitLow12 lo = some p := by
  have hnot_ecc : ¬ (p.word.val = 50 ∧ p.bit.val < 13) := fun ⟨h50, hb⟩ => by
    simp [isEccPos, h50, hb] at he
  have hw := p.word.isLt; have hb := p.bit.isLt
  unfold bitCodeNat wordBaseOffset at hlo; unfold decodeDataBitLow12
  by_cases h37 : p.word.val > 37
  · simp only [h37, ↓reduceIte] at hlo
    have h1 : ¬ (800 ≤ lo ∧ lo ≤ 1023) := by omega
    have h2 : ¬ (1056 ≤ lo ∧ lo ≤ 2047) := by omega
    have h3 : 2080 ≤ lo ∧ lo ≤ 4095 := by omega
    have hdiv : (lo - 864) / 32 = p.word.val := by omega
    have hmod : (lo - 864) % 32 = p.bit.val := by omega
    have hguard : (decide ((lo - 864) / 32 = 50) && decide ((lo - 864) % 32 < 13)) = false := by
      rw [hdiv, hmod]
      by_cases h50 : p.word.val = 50
      · simp [h50]; omega
      · simp [h50]
    simp only [h1, h2, h3, ↓reduceDIte, hguard, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (FramePos.ext (Fin.ext hdiv) (Fin.ext hmod))
  · by_cases h6 : p.word.val > 6
    · simp only [h37, h6, ↓reduceIte] at hlo
      have h1 : ¬ (800 ≤ lo ∧ lo ≤ 1023) := by omega
      have h2 : 1056 ≤ lo ∧ lo ≤ 2047 := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg some (FramePos.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · simp only [h37, h6, ↓reduceIte] at hlo
      have h1 : 800 ≤ lo ∧ lo ≤ 1023 := by omega
      simp only [h1]
      exact congrArg some (FramePos.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

theorem classifySyndrome_singleBit (p : FramePos) :
    classifySyndrome (singleBitSyndrome p) = .singleBitError p := by
  cases he : isEccPos p
  · have hne := singleBitSyndrome_ne_zero p
    have hpar := singleBitSyndrome_odd_parity p
    have hlo : low12 (singleBitSyndrome p) = bitCodeNat p.word.val p.bit.val - 4096 := by
      simp only [singleBitSyndrome, he, Bool.false_eq_true, ↓reduceIte,
        low12_finalizeHamming13, low12_bitCode13]
    unfold classifySyndrome
    simp only [hne, ↓reduceIte, hpar, Bool.not_true, Bool.false_eq_true, hlo]
    rw [decodeEccBitLow12_none_of_bands _ (bitCodeNat_low12_bands p.word p.bit),
      decodeDataBitLow12_exact p _ rfl he]
  · have h50 : p.word = ⟨50, by decide⟩ := by
      simp only [isEccPos, Bool.and_eq_true, beq_iff_eq] at he; exact Fin.ext he.1
    have hb : p.bit.val < 13 := by
      simp only [isEccPos, Bool.and_eq_true] at he; exact of_decide_eq_true he.2
    have hp : p = ⟨⟨50, by decide⟩, ⟨p.bit.val, by omega⟩⟩ :=
      FramePos.ext h50 rfl
    rw [hp]
    exact classifySyndrome_eccBits ⟨p.bit.val, hb⟩

/-! ## Section 6: Core SECDED Soundness Theorems & Minimum Distance -/

/-- Theorem 7: Any single-bit flip on a valid frame produces a non-zero syndrome. -/
theorem single_flip_syndrome_nonzero (f : Frame7) (hf : isValidFrame f) (p : FramePos) :
    frameSyndrome (flipBit f p) ≠ 0#13 := by
  rw [frameSyndrome_flipBit_valid f hf p]
  exact singleBitSyndrome_ne_zero p

/-- Theorem 8: Any single-bit flip on a valid frame produces odd 13-bit syndrome parity. -/
theorem single_flip_syndrome_odd_parity (f : Frame7) (hf : isValidFrame f) (p : FramePos) :
    parity13 (frameSyndrome (flipBit f p)) = true := by
  rw [frameSyndrome_flipBit_valid f hf p]
  exact singleBitSyndrome_odd_parity p

/-- Theorem 9: Distinct single-bit flips on a valid frame produce distinct syndromes. -/
theorem single_flip_syndrome_unique (f : Frame7) (hf : isValidFrame f) (p q : FramePos)
    (h : frameSyndrome (flipBit f p) = frameSyndrome (flipBit f q)) : p = q := by
  rw [frameSyndrome_flipBit_valid f hf p, frameSyndrome_flipBit_valid f hf q] at h
  exact singleBitSyndrome_injective p q h

/-- Theorem 10: Any double-bit flip on a valid frame produces even 13-bit syndrome parity. -/
theorem double_flip_syndrome_even_parity (f : Frame7) (hf : isValidFrame f) (p q : FramePos) :
    parity13 (frameSyndrome (flipBit (flipBit f p) q)) = false := by
  rw [frameSyndrome_flipTwoBits_valid f hf p q, parity13_xor,
    singleBitSyndrome_odd_parity p, singleBitSyndrome_odd_parity q]
  rfl

/-- Theorem 11: Any two distinct bit flips on a valid frame produce a non-zero syndrome. -/
theorem double_flip_syndrome_nonzero (f : Frame7) (hf : isValidFrame f) (p q : FramePos)
    (hne : p ≠ q) : frameSyndrome (flipBit (flipBit f p) q) ≠ 0#13 := by
  rw [frameSyndrome_flipTwoBits_valid f hf p q]
  intro h0
  exact hne (singleBitSyndrome_injective p q ((bv13_xor_eq_zero_iff _ _).mp h0))

/-- Theorem 12: Double-bit error syndromes are strictly disjoint from all single-bit syndromes. -/
theorem double_flip_disjoint_from_single_flip (f : Frame7) (hf : isValidFrame f)
    (p q r : FramePos) :
    frameSyndrome (flipBit (flipBit f p) q) ≠ frameSyndrome (flipBit f r) := by
  intro h
  have heven := double_flip_syndrome_even_parity f hf p q
  rw [h, single_flip_syndrome_odd_parity f hf r] at heven
  exact Bool.false_ne_true heven.symm

/-- Theorem 13: Any triple-bit flip on a valid frame has odd parity and therefore non-zero syndrome (d_min ≥ 4). -/
theorem triple_flip_syndrome_nonzero (f : Frame7) (hf : isValidFrame f) (p q r : FramePos) :
    frameSyndrome (flipBit (flipBit (flipBit f p) q) r) ≠ 0#13 := by
  intro h0
  have hp : parity13 (frameSyndrome (flipBit (flipBit (flipBit f p) q) r)) = true := by
    rw [frameSyndrome_flipThreeBits_valid f hf p q r, parity13_xor, parity13_xor,
      singleBitSyndrome_odd_parity p, singleBitSyndrome_odd_parity q,
      singleBitSyndrome_odd_parity r]
    rfl
  rw [h0, (by decide : parity13 0#13 = false)] at hp
  exact Bool.false_ne_true hp

/-- Theorem 14: Exact classification of valid, single-bit-flipped, and double-bit-flipped frames. -/
theorem classify_valid_frame (f : Frame7) (hf : isValidFrame f) :
    classifySyndrome (frameSyndrome f) = .noError := by
  unfold classifySyndrome; rw [hf]; rfl

theorem classify_single_flip (f : Frame7) (hf : isValidFrame f) (p : FramePos) :
    classifySyndrome (frameSyndrome (flipBit f p)) = .singleBitError p := by
  rw [frameSyndrome_flipBit_valid f hf p]
  exact classifySyndrome_singleBit p

theorem classify_double_flip (f : Frame7) (hf : isValidFrame f) (p q : FramePos) (hne : p ≠ q) :
    classifySyndrome (frameSyndrome (flipBit (flipBit f p) q)) = .doubleBitError := by
  unfold classifySyndrome
  simp only [double_flip_syndrome_nonzero f hf p q hne, ↓reduceIte,
    double_flip_syndrome_even_parity f hf p q, Bool.not_false]

/-- Theorem 15: SECDED decoder leaves valid frames untouched, corrects any 1-bit flip, and rejects any 2-bit flip. -/
theorem secded_valid_noop (f : Frame7) (hf : isValidFrame f) :
    secdedDecode f = some f := by
  unfold secdedDecode; rw [classify_valid_frame f hf]

theorem secded_corrects_single_flip (f : Frame7) (hf : isValidFrame f) (p : FramePos) :
    secdedDecode (flipBit f p) = some f := by
  unfold secdedDecode
  rw [classify_single_flip f hf p]
  dsimp only
  rw [flipBit_involutive]

theorem secded_rejects_double_flip (f : Frame7) (hf : isValidFrame f) (p q : FramePos)
    (hne : p ≠ q) :
    secdedDecode (flipBit (flipBit f p) q) = none := by
  unfold secdedDecode; rw [classify_double_flip f hf p q hne]

/-! ## Section 7: Golden Vector Verification & Master SECDED Theorem -/

theorem golden_word0_bit0_step : icapEccStep ⟨0, by decide⟩ 1#32 0#13 = 0x1320#13 := by decide
theorem golden_word7_bit0_step : icapEccStep ⟨7, by decide⟩ 1#32 0#13 = 0x1420#13 := by decide
theorem golden_word38_bit0_step : icapEccStep ⟨38, by decide⟩ 1#32 0#13 = 0x1820#13 := by decide
theorem golden_word50_allones_step :
    icapEccStep ⟨50, by decide⟩ 0xFFFFFFFF#32 0#13 = 0x19AC#13 := by decide

/-- Master Theorem: Complete Xilinx 7-Series Kintex-7 Word-50 13-bit Hamming SECDED soundness. -/
theorem k7_word50_secded_master (raw : Frame7) :
    let f := encodeFrame raw
    isValidFrame f ∧
    (∀ p : FramePos,
      frameSyndrome (flipBit f p) ≠ 0#13 ∧
      parity13 (frameSyndrome (flipBit f p)) = true ∧
      classifySyndrome (frameSyndrome (flipBit f p)) = .singleBitError p ∧
      secdedDecode (flipBit f p) = some f) ∧
    (∀ p q : FramePos,
      frameSyndrome (flipBit f p) = frameSyndrome (flipBit f q) → p = q) ∧
    (∀ p q : FramePos, p ≠ q →
      frameSyndrome (flipBit (flipBit f p) q) ≠ 0#13 ∧
      parity13 (frameSyndrome (flipBit (flipBit f p) q)) = false ∧
      classifySyndrome (frameSyndrome (flipBit (flipBit f p) q)) = .doubleBitError ∧
      secdedDecode (flipBit (flipBit f p) q) = none) ∧
    (∀ p q r : FramePos,
      frameSyndrome (flipBit (flipBit (flipBit f p) q) r) ≠ 0#13) := by
  have hf : isValidFrame (encodeFrame raw) := encodeFrame_syndrome_zero raw
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨single_flip_syndrome_nonzero _ hf p,
      single_flip_syndrome_odd_parity _ hf p,
      classify_single_flip _ hf p,
      secded_corrects_single_flip _ hf p⟩
  · intro p q h
    exact single_flip_syndrome_unique _ hf p q h
  · intro p q hne
    exact ⟨double_flip_syndrome_nonzero _ hf p q hne,
      double_flip_syndrome_even_parity _ hf p q,
      classify_double_flip _ hf p q hne,
      secded_rejects_double_flip _ hf p q hne⟩
  · intro p q r
    exact triple_flip_syndrome_nonzero _ hf p q r

end K7Word50SecdedEccProof
