/-
  Zero-Trust Lean 4 Formal Soundness Proofs:
  LUT6 Boolean Truth-Table Minimization Under Explicit Interval Don't-Care Sets
  (Semantic Preservation on Reachable Domain `[0..hi]` & General `[lo..hi]`,
   O(1) Bitwise Care-Mask Equivalence, Don't-Care Bit-Perturbation Characterization,
   Cofactor Folding & Pre-Projected Iterative Support Minimization,
   LUT-k Tier Upper Bounds, Network Compositionality, Executable Witnesses,
   and Negative Counterexamples)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w93/DontCareLut6TruthTableMinSound.lean
  Domain: FPGA / OpenXC7 Kintex-7 6-input LUT (`LUT6`, 64-bit `INIT`)
          truth-table minimization under explicit interval don't-care sets.

  Standalone (zero imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/w93/DontCareLut6TruthTableMinSound.lean
-/

namespace ZedVerify.W93.DontCareLut6TruthTableMinSound

/-! ============================================================================
    Part 1: 6-Input LUT6 Bit-Exact Semantics, Pin Addressing & Bit-Packing
    ============================================================================ -/

/-- Exact 64-bit LUT6 `INIT` configuration word (`BitVec 64` backed by `UInt64`). -/
abbrev Lut6Init := UInt64

/-- 6-bit LUT6 input index (`0..63`), where bit `p` is input pin `I_p`. -/
abbrev Lut6Idx := Fin 64

/-- Input pin index `0..5` (`I0` through `I5`) of a 6-input LUT6. -/
abbrev Lut6Pin := Fin 6

/-- Pack 6 Boolean input pin values `(i0, i1, i2, i3, i4, i5)` into a 6-bit
    LUT6 truth-table address in `0..63`. -/
def packInputs (i0 i1 i2 i3 i4 i5 : Bool) : Lut6Idx :=
  let b (v : Bool) (s : Nat) : Nat := if v then 1 <<< s else 0
  let n := b i0 0 + b i1 1 + b i2 2 + b i3 3 + b i4 4 + b i5 5
  ⟨n, by
    cases i0 <;> cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> decide⟩

/-- Read Boolean value of input pin `p` from 6-bit LUT6 address `x`. -/
def pinBit (x : Lut6Idx) (p : Lut6Pin) : Bool :=
  Nat.testBit x.val p.val

/-- Flip input pin `p` in 6-bit LUT6 address `x` (toggle bit `p`, preserving `< 64`). -/
def flipPin (x : Lut6Idx) (p : Lut6Pin) : Lut6Idx :=
  ⟨x.val ^^^ (1 <<< p.val), by revert x p; decide⟩

/-- Pin bit reading is exact after `packInputs`. -/
theorem pinBit_packInputs (i0 i1 i2 i3 i4 i5 : Bool) :
    pinBit (packInputs i0 i1 i2 i3 i4 i5) ⟨0, by omega⟩ = i0 ∧
    pinBit (packInputs i0 i1 i2 i3 i4 i5) ⟨1, by omega⟩ = i1 ∧
    pinBit (packInputs i0 i1 i2 i3 i4 i5) ⟨2, by omega⟩ = i2 ∧
    pinBit (packInputs i0 i1 i2 i3 i4 i5) ⟨3, by omega⟩ = i3 ∧
    pinBit (packInputs i0 i1 i2 i3 i4 i5) ⟨4, by omega⟩ = i4 ∧
    pinBit (packInputs i0 i1 i2 i3 i4 i5) ⟨5, by omega⟩ = i5 := by
  cases i0 <;> cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> decide

/-- Re-packing the 6 extracted pin bits recovers the original 6-bit index. -/
theorem packInputs_pinBit (x : Lut6Idx) :
    packInputs
      (pinBit x ⟨0, by omega⟩) (pinBit x ⟨1, by omega⟩) (pinBit x ⟨2, by omega⟩)
      (pinBit x ⟨3, by omega⟩) (pinBit x ⟨4, by omega⟩) (pinBit x ⟨5, by omega⟩) = x := by
  revert x; decide

/-- Flipping pin `p` twice is the identity on all 64 LUT6 addresses. -/
theorem flipPin_involutive (x : Lut6Idx) (p : Lut6Pin) :
    flipPin (flipPin x p) p = x := by
  revert x p; decide

/-- Flipping pin `p` negates pin `p`. -/
theorem pinBit_flipPin_self (x : Lut6Idx) (p : Lut6Pin) :
    pinBit (flipPin x p) p = !pinBit x p := by
  revert x p; decide

/-- Flipping pin `p` leaves every other pin `q ≠ p` unchanged. -/
theorem pinBit_flipPin_other (x : Lut6Idx) (p q : Lut6Pin) (h : p ≠ q) :
    pinBit (flipPin x p) q = pinBit x q := by
  revert x p q h; decide

/-- Flipping two pins `p` and `q` commutes on all 64 LUT6 addresses. -/
theorem flipPin_comm (x : Lut6Idx) (p q : Lut6Pin) :
    flipPin (flipPin x p) q = flipPin (flipPin x q) p := by
  revert x p q; decide

/-- Canonical LUT6 evaluation: reads bit `x` of the 64-bit `INIT` word. -/
def lut6Eval (init : Lut6Init) (x : Lut6Idx) : Bool :=
  init.toBitVec.getLsbD x.val

/-- Hardware shift-and-mask LUT6 evaluation: `((init >>> x) &&& 1) == 1`. -/
def lut6EvalHardware (init : Lut6Init) (x : Lut6Idx) : Bool :=
  ((init >>> UInt64.ofNat x.val) &&& 1) == 1

/-- Bit-exact equivalence between `lut6Eval` and hardware shift-and-mask evaluation. -/
theorem lut6Eval_eq_hardware (init : Lut6Init) (x : Lut6Idx) :
    lut6Eval init x = lut6EvalHardware init x := by
  unfold lut6Eval lut6EvalHardware
  have hx : x.val < 64 := x.isLt
  have hmod : x.val % 64 = x.val := Nat.mod_eq_of_lt hx
  have hshift : ((init >>> UInt64.ofNat x.val) &&& 1).toBitVec =
      (init.toBitVec >>> x.val) &&& (1 : BitVec 64) := by
    simp [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
      BitVec.toNat_ofNat, hmod]
  cases h : init.toBitVec.getLsbD x.val with
  | false =>
    symm
    rw [beq_eq_false_iff_ne]
    intro heq
    have hbv : ((init >>> UInt64.ofNat x.val) &&& 1).toBitVec = (1 : BitVec 64) := by
      simpa using congrArg UInt64.toBitVec heq
    rw [hshift] at hbv
    have h0 := congrArg (fun b : BitVec 64 => b.getLsbD 0) hbv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero] at h0
    have h' : init.toBitVec[x.val] = false := by
      simpa [BitVec.getLsbD_eq_getElem, hx] using h
    simp [h'] at h0
  | true =>
    symm
    rw [beq_iff_eq]
    apply UInt64.eq_of_toBitVec_eq
    rw [hshift]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    cases i with
    | zero => simp [h]
    | succ k => simp

/-- Extensionality for 64-bit LUT6 `INIT` words: two INITs agreeing on all 64
    inputs are bit-for-bit equal. -/
theorem lut6Eval_ext (a b : Lut6Init) (h : ∀ x : Lut6Idx, lut6Eval a x = lut6Eval b x) :
    a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

/-- Pointwise evaluation lemmas for bitwise operations on `Lut6Init`. -/
@[simp] theorem lut6Eval_zero (x : Lut6Idx) : lut6Eval 0 x = false := by
  simp [lut6Eval]

@[simp] theorem lut6Eval_allOnes (x : Lut6Idx) :
    lut6Eval 0xFFFFFFFFFFFFFFFF x = true := by
  unfold lut6Eval
  have hx : x.val < 64 := x.isLt
  have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  rw [h1, BitVec.getLsbD_allOnes]
  simp [hx]

@[simp] theorem lut6Eval_and (a b : Lut6Init) (x : Lut6Idx) :
    lut6Eval (a &&& b) x = (lut6Eval a x && lut6Eval b x) := by
  simp [lut6Eval, UInt64.toBitVec_and]

@[simp] theorem lut6Eval_or (a b : Lut6Init) (x : Lut6Idx) :
    lut6Eval (a ||| b) x = (lut6Eval a x || lut6Eval b x) := by
  simp [lut6Eval, UInt64.toBitVec_or]

@[simp] theorem lut6Eval_xor (a b : Lut6Init) (x : Lut6Idx) :
    lut6Eval (a ^^^ b) x = (lut6Eval a x ^^ lut6Eval b x) := by
  simp [lut6Eval, UInt64.toBitVec_xor]

@[simp] theorem lut6Eval_not (a : Lut6Init) (x : Lut6Idx) :
    lut6Eval (~~~a) x = !(lut6Eval a x) := by
  simp [lut6Eval, UInt64.toBitVec_not, x.isLt]

/-! ============================================================================
    Part 2: Explicit Interval Don't-Care Sets `[0..hi]` & General `[lo..hi]`
    ============================================================================ -/

/-- Explicit prefix interval care mask for reachable domain `[0..hi]`:
    bit `x` is `1` iff `x ≤ hi` (care), and `0` iff `x > hi` (don't-care). -/
def prefixCareMask (hi : Lut6Idx) : Lut6Init :=
  if hi.val = 63 then
    0xFFFFFFFFFFFFFFFF
  else
    ((1 : UInt64) <<< UInt64.ofNat (hi.val + 1)) - 1

/-- Bit-exact characterization of `prefixCareMask hi`: bit `x` is `true` iff `x ≤ hi`. -/
theorem lut6Eval_prefixCareMask (hi x : Lut6Idx) :
    lut6Eval (prefixCareMask hi) x = decide (x.val ≤ hi.val) := by
  revert hi x; decide

/-- General explicit interval `[lo..hi]` inside `[0..63]`. -/
structure IntervalDom where
  lo : Lut6Idx
  hi : Lut6Idx
  wf : lo.val ≤ hi.val
  deriving DecidableEq, Repr

/-- Canonical prefix interval `[0..hi]` as an `IntervalDom`. -/
def prefixInterval (hi : Lut6Idx) : IntervalDom :=
  ⟨⟨0, by omega⟩, hi, Nat.zero_le _⟩

/-- Care mask for a general interval `[lo..hi]`: bit `x` is `1` iff `lo ≤ x ≤ hi`. -/
def intervalCareMask (dom : IntervalDom) : Lut6Init :=
  prefixCareMask dom.hi &&& (if dom.lo.val = 0 then 0xFFFFFFFFFFFFFFFF
                             else ~~~(prefixCareMask ⟨dom.lo.val - 1, by omega⟩))

/-- Bit-exact characterization of `intervalCareMask`: bit `x` is `true` iff `lo ≤ x ≤ hi`. -/
theorem lut6Eval_intervalCareMask (dom : IntervalDom) (x : Lut6Idx) :
    lut6Eval (intervalCareMask dom) x = decide (dom.lo.val ≤ x.val ∧ x.val ≤ dom.hi.val) := by
  rcases dom with ⟨lo, hi, hwf⟩
  unfold intervalCareMask
  simp only [lut6Eval_and, lut6Eval_prefixCareMask]
  by_cases h0 : lo.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, lut6Eval_not, lut6Eval_prefixCareMask]
    by_cases h1 : x.val ≤ hi.val <;> by_cases h2 : lo.val ≤ x.val
    · have hlt : ¬ (x.val ≤ lo.val - 1) := by omega
      simp [h1, h2, hlt]
    · have hle : x.val ≤ lo.val - 1 := by omega
      simp [h1, h2, hle]
    · simp [h1]
    · simp [h1]

/-- `intervalCareMask (prefixInterval hi)` equals `prefixCareMask hi`. -/
theorem intervalCareMask_prefix (hi : Lut6Idx) :
    intervalCareMask (prefixInterval hi) = prefixCareMask hi := by
  apply lut6Eval_ext
  intro x
  rw [lut6Eval_intervalCareMask, lut6Eval_prefixCareMask]
  simp [prefixInterval]

/-- Semantic soundness predicate on reachable prefix domain `[0..hi]`:
    `minInit` computes the exact same Boolean output as `orig` on every `x ≤ hi`. -/
def AgreesOnPrefix (hi : Nat) (orig minInit : Lut6Init) : Prop :=
  ∀ x : Lut6Idx, x.val ≤ hi → lut6Eval minInit x = lut6Eval orig x

/-- Semantic soundness predicate on an arbitrary care bitmask `care`:
    `minInit` computes the exact same Boolean output as `orig` on every `x` with `care[x] = true`. -/
def AgreesOnCare (care orig minInit : Lut6Init) : Prop :=
  ∀ x : Lut6Idx, lut6Eval care x = true → lut6Eval minInit x = lut6Eval orig x

/-- Semantic soundness predicate on a general interval `[lo..hi]`. -/
def AgreesOnInterval (dom : IntervalDom) (orig minInit : Lut6Init) : Prop :=
  ∀ x : Lut6Idx, dom.lo.val ≤ x.val → x.val ≤ dom.hi.val →
    lut6Eval minInit x = lut6Eval orig x

/-- O(1) hardware/compiler bitwise check that `orig` and `minInit` agree on `care`. -/
def agreesOnMask (care orig minInit : Lut6Init) : Bool :=
  ((orig ^^^ minInit) &&& care) == 0

/-- Soundness & completeness of the O(1) bitwise check `agreesOnMask` for arbitrary `care`. -/
theorem agreesOnMask_iff_agreesOnCare (care orig minInit : Lut6Init) :
    agreesOnMask care orig minInit = true ↔ AgreesOnCare care orig minInit := by
  unfold agreesOnMask AgreesOnCare
  constructor
  · intro h x hcare
    have heq : ((orig ^^^ minInit) &&& care) = 0 := by
      simpa [beq_iff_eq] using h
    have hbit : lut6Eval ((orig ^^^ minInit) &&& care) x = lut6Eval 0 x := by
      rw [heq]
    simp only [lut6Eval_and, lut6Eval_xor, lut6Eval_zero, hcare, Bool.and_true] at hbit
    cases h1 : lut6Eval orig x <;> cases h2 : lut6Eval minInit x <;> simp_all
  · intro h
    rw [beq_iff_eq]
    apply lut6Eval_ext
    intro x
    simp only [lut6Eval_and, lut6Eval_xor, lut6Eval_zero]
    cases hc : lut6Eval care x with
    | false => simp
    | true =>
      have hx := h x hc
      rw [hx]
      cases lut6Eval orig x <;> rfl

/-- Soundness & completeness of `agreesOnMask (prefixCareMask hi)` for `[0..hi]`. -/
theorem agreesOnMask_iff_agreesOnPrefix (hi : Lut6Idx) (orig minInit : Lut6Init) :
    agreesOnMask (prefixCareMask hi) orig minInit = true ↔ AgreesOnPrefix hi.val orig minInit := by
  rw [agreesOnMask_iff_agreesOnCare]
  unfold AgreesOnCare AgreesOnPrefix
  constructor
  · intro h x hx
    exact h x (by rw [lut6Eval_prefixCareMask]; simp [hx])
  · intro h x hx
    rw [lut6Eval_prefixCareMask] at hx
    exact h x (by simpa using hx)

/-- Soundness & completeness of `agreesOnMask (intervalCareMask dom)` for `[lo..hi]`. -/
theorem agreesOnMask_iff_agreesOnInterval (dom : IntervalDom) (orig minInit : Lut6Init) :
    agreesOnMask (intervalCareMask dom) orig minInit = true ↔
      AgreesOnInterval dom orig minInit := by
  rw [agreesOnMask_iff_agreesOnCare]
  unfold AgreesOnCare AgreesOnInterval
  constructor
  · intro h x hlo hhi
    exact h x (by rw [lut6Eval_intervalCareMask]; simp [hlo, hhi])
  · intro h x hx
    rw [lut6Eval_intervalCareMask] at hx
    have ⟨hlo, hhi⟩ : dom.lo.val ≤ x.val ∧ x.val ≤ dom.hi.val := by simpa using hx
    exact h x hlo hhi

/-- Reflexivity, symmetry, transitivity, and domain-tightening monotonicity of `AgreesOnPrefix`. -/
theorem agreesOnPrefix_refl (hi : Nat) (a : Lut6Init) : AgreesOnPrefix hi a a :=
  fun _ _ => rfl

theorem agreesOnPrefix_symm (hi : Nat) {a b : Lut6Init} (h : AgreesOnPrefix hi a b) :
    AgreesOnPrefix hi b a :=
  fun x hx => (h x hx).symm

theorem agreesOnPrefix_trans (hi : Nat) {a b c : Lut6Init}
    (hab : AgreesOnPrefix hi a b) (hbc : AgreesOnPrefix hi b c) :
    AgreesOnPrefix hi a c :=
  fun x hx => (hbc x hx).trans (hab x hx)

theorem agreesOnPrefix_mono {hi₁ hi₂ : Nat} (hle : hi₁ ≤ hi₂) {a b : Lut6Init}
    (h : AgreesOnPrefix hi₂ a b) : AgreesOnPrefix hi₁ a b :=
  fun x hx => h x (Nat.le_trans hx hle)

/-- Don't-care bit-perturbation characterization:
    `minInit` agrees with `orig` on `[0..hi]` iff `minInit = orig ^^^ dcMask`
    for some don't-care perturbation `dcMask` disjoint from `prefixCareMask hi`. -/
theorem agreesOnPrefix_iff_dontCare_xor (hi : Lut6Idx) (orig minInit : Lut6Init) :
    AgreesOnPrefix hi.val orig minInit ↔
      ∃ dcMask : Lut6Init, (dcMask &&& prefixCareMask hi) = 0 ∧ minInit = orig ^^^ dcMask := by
  rw [← agreesOnMask_iff_agreesOnPrefix]
  unfold agreesOnMask
  constructor
  · intro h
    have hzero : ((orig ^^^ minInit) &&& prefixCareMask hi) = 0 := by
      simpa [beq_iff_eq] using h
    refine ⟨orig ^^^ minInit, hzero, ?_⟩
    apply lut6Eval_ext
    intro x
    simp only [lut6Eval_xor]
    cases lut6Eval orig x <;> cases lut6Eval minInit x <;> rfl
  · rintro ⟨dcMask, hdisj, rfl⟩
    rw [beq_iff_eq]
    apply lut6Eval_ext
    intro x
    have hd : lut6Eval (dcMask &&& prefixCareMask hi) x = false := by
      rw [hdisj]; exact lut6Eval_zero x
    simp only [lut6Eval_and, lut6Eval_xor, lut6Eval_zero] at hd ⊢
    cases h1 : lut6Eval orig x <;> cases h2 : lut6Eval dcMask x <;>
      cases h3 : lut6Eval (prefixCareMask hi) x <;> simp_all

/-! ============================================================================
    Part 3: Active Input Support, Pin Independence & Bitwise Cofactor Swapping
    ============================================================================ -/

/-- `init` is independent of input pin `p` iff flipping pin `p` never changes
    the LUT6 output on any of the 64 input combinations. -/
def PinIndependent (init : Lut6Init) (p : Lut6Pin) : Prop :=
  ∀ x : Lut6Idx, lut6Eval init (flipPin x p) = lut6Eval init x

/-- Pin `p` is in the active (essential) support of `init` iff some input vector
    changes the LUT6 output when pin `p` is flipped. -/
def PinActive (init : Lut6Init) (p : Lut6Pin) : Prop :=
  ∃ x : Lut6Idx, lut6Eval init (flipPin x p) ≠ lut6Eval init x

/-- Standard 64-bit LUT6 pin masks: bit `x` is `1` iff `pinBit x p = true`. -/
def pinMask (p : Lut6Pin) : Lut6Init :=
  match p.val with
  | 0 => 0xAAAAAAAAAAAAAAAA
  | 1 => 0xCCCCCCCCCCCCCCCC
  | 2 => 0xF0F0F0F0F0F0F0F0
  | 3 => 0xFF00FF00FF00FF00
  | 4 => 0xFFFF0000FFFF0000
  | _ => 0xFFFFFFFF00000000

/-- Bit-exact characterization of `pinMask p`: bit `x` is `pinBit x p`. -/
theorem lut6Eval_pinMask (p : Lut6Pin) (x : Lut6Idx) :
    lut6Eval (pinMask p) x = pinBit x p := by
  revert p x; decide

/-- Bitwise cofactor swap along pin `p`: swaps the `I_p = 0` and `I_p = 1`
    halves of a 64-bit LUT6 word in O(1) bitwise instructions. -/
def swapPinHalf (v : Lut6Init) (p : Lut6Pin) : Lut6Init :=
  let stride : UInt64 := UInt64.ofNat (1 <<< p.val)
  let hiMask : Lut6Init := pinMask p
  let loMask : Lut6Init := ~~~hiMask
  ((v &&& loMask) <<< stride) ||| ((v &&& hiMask) >>> stride)

/-- Helper: bit `x` of `v <<< s` for `s < 64`. -/
private theorem getLsbD_u64_shl (v : Lut6Init) (s : Nat) (hs : s < 64) (x : Lut6Idx) :
    lut6Eval (v <<< UInt64.ofNat s) x =
      if s ≤ x.val then lut6Eval v ⟨x.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩
      else false := by
  unfold lut6Eval
  have hmod : s % 64 = s := Nat.mod_eq_of_lt hs
  have hshl : (v <<< UInt64.ofNat s).toBitVec = v.toBitVec <<< s := by
    simp [UInt64.toBitVec_shiftLeft, BitVec.toNat_ofNat, hmod]
  rw [hshl, BitVec.getLsbD_shiftLeft]
  have hx : x.val < 64 := x.isLt
  by_cases hle : s ≤ x.val
  · have hlt : ¬ (x.val < s) := by omega
    simp [hle, hlt, hx]
  · have hlt : x.val < s := by omega
    simp [hle, hlt]

/-- Helper: bit `x` of `v >>> s` for `s < 64`. -/
private theorem getLsbD_u64_shr (v : Lut6Init) (s : Nat) (hs : s < 64) (x : Lut6Idx) :
    lut6Eval (v >>> UInt64.ofNat s) x =
      if h : x.val + s < 64 then lut6Eval v ⟨x.val + s, h⟩ else false := by
  unfold lut6Eval
  have hmod : s % 64 = s := Nat.mod_eq_of_lt hs
  have hshr : (v >>> UInt64.ofNat s).toBitVec = v.toBitVec >>> s := by
    simp [UInt64.toBitVec_shiftRight, BitVec.toNat_ofNat, hmod]
  rw [hshr, BitVec.getLsbD_ushiftRight]
  by_cases hlt : x.val + s < 64
  · have hlt' : s + x.val < 64 := by omega
    simp [hlt', Nat.add_comm]
  · have hge : 64 ≤ s + x.val := by omega
    have hlt_pow : v.toNat < 2 ^ (s + x.val) :=
      Nat.lt_of_lt_of_le v.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hge)
    simp [hlt, BitVec.getLsbD, Nat.testBit_lt_two_pow hlt_pow]

/-- Core bitwise identity: `swapPinHalf v p` evaluates at `x` to `v` at `flipPin x p`. -/
theorem lut6Eval_swapPinHalf (v : Lut6Init) (p : Lut6Pin) (x : Lut6Idx) :
    lut6Eval (swapPinHalf v p) x = lut6Eval v (flipPin x p) := by
  have hs : 1 <<< p.val < 64 := by revert p; decide
  have hsub_lt : x.val - (1 <<< p.val) < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt
  unfold swapPinHalf
  rw [lut6Eval_or, getLsbD_u64_shl _ _ hs, getLsbD_u64_shr _ _ hs]
  cases hb : pinBit x p with
  | true =>
    have hge : 1 <<< p.val ≤ x.val := by revert p x hb; decide
    have hflip_val : (flipPin x p).val = x.val - (1 <<< p.val) := by revert p x hb; decide
    have hpin_lo : pinBit ⟨x.val - (1 <<< p.val), hsub_lt⟩ p = false := by
      revert p x hb; decide
    have hright_false :
        (if h : x.val + (1 <<< p.val) < 64 then
          lut6Eval (v &&& pinMask p) ⟨x.val + (1 <<< p.val), h⟩ else false) = false := by
      by_cases hlt : x.val + (1 <<< p.val) < 64
      · simp only [hlt, ↓reduceDIte, lut6Eval_and, lut6Eval_pinMask]
        have hpin_hi : pinBit ⟨x.val + (1 <<< p.val), hlt⟩ p = false := by
          revert p x hb hlt; decide
        simp [hpin_hi]
      · simp [hlt]
    rw [hright_false, Bool.or_false]
    simp only [hge, ↓reduceIte, lut6Eval_and, lut6Eval_not, lut6Eval_pinMask, hpin_lo,
      Bool.not_false, Bool.and_true]
    have hfin : (⟨x.val - (1 <<< p.val), hsub_lt⟩ : Lut6Idx) = flipPin x p :=
      Fin.ext hflip_val.symm
    rw [hfin]
  | false =>
    have hlt : x.val + (1 <<< p.val) < 64 := by revert p x hb; decide
    have hflip_val : (flipPin x p).val = x.val + (1 <<< p.val) := by revert p x hb; decide
    have hpin_hi : pinBit ⟨x.val + (1 <<< p.val), hlt⟩ p = true := by
      revert p x hb hlt; decide
    have hleft_false :
        (if 1 <<< p.val ≤ x.val then
          lut6Eval (v &&& ~~~pinMask p) ⟨x.val - (1 <<< p.val), hsub_lt⟩ else false) = false := by
      by_cases hge : 1 <<< p.val ≤ x.val
      · simp only [hge, ↓reduceIte, lut6Eval_and, lut6Eval_not, lut6Eval_pinMask]
        have hpin_lo : pinBit ⟨x.val - (1 <<< p.val), hsub_lt⟩ p = true := by
          revert p x hb hge; decide
        simp [hpin_lo]
      · simp [hge]
    rw [hleft_false, Bool.false_or]
    simp only [hlt, ↓reduceDIte, lut6Eval_and, lut6Eval_pinMask, hpin_hi, Bool.and_true]
    have hfin : (⟨x.val + (1 <<< p.val), hlt⟩ : Lut6Idx) = flipPin x p :=
      Fin.ext hflip_val.symm
    rw [hfin]

/-- `swapPinHalf` is an involution. -/
theorem swapPinHalf_involutive (v : Lut6Init) (p : Lut6Pin) :
    swapPinHalf (swapPinHalf v p) p = v := by
  apply lut6Eval_ext
  intro x
  rw [lut6Eval_swapPinHalf, lut6Eval_swapPinHalf, flipPin_involutive]

/-- O(1) bitwise decision procedure for pin independence. -/
def isPinIndependent (init : Lut6Init) (p : Lut6Pin) : Bool :=
  init == swapPinHalf init p

/-- Soundness & completeness of `isPinIndependent`. -/
theorem isPinIndependent_iff (init : Lut6Init) (p : Lut6Pin) :
    isPinIndependent init p = true ↔ PinIndependent init p := by
  unfold isPinIndependent PinIndependent
  rw [beq_iff_eq]
  constructor
  · intro h x
    have hx := congrArg (fun w => lut6Eval w x) h
    rw [lut6Eval_swapPinHalf] at hx
    exact hx.symm
  · intro h
    apply lut6Eval_ext
    intro x
    rw [lut6Eval_swapPinHalf]
    exact (h x).symm

/-- Active pin characterization: `!isPinIndependent init p ↔ PinActive init p`. -/
theorem isPinActive_iff (init : Lut6Init) (p : Lut6Pin) :
    isPinIndependent init p = false ↔ PinActive init p := by
  unfold PinActive
  constructor
  · intro h
    by_cases hex : ∃ x : Lut6Idx, lut6Eval init (flipPin x p) ≠ lut6Eval init x
    · exact hex
    · exfalso
      have hall : PinIndependent init p := by
        intro x
        cases hcmp : (lut6Eval init (flipPin x p) == lut6Eval init x) with
        | true => exact beq_iff_eq.mp hcmp
        | false =>
          exfalso
          exact hex ⟨x, beq_eq_false_iff_ne.mp hcmp⟩
      have ht : isPinIndependent init p = true := (isPinIndependent_iff init p).mpr hall
      rw [h] at ht
      cases ht
  · rintro ⟨x, hx⟩
    cases h : isPinIndependent init p with
    | false => rfl
    | true =>
      exfalso
      exact hx ((isPinIndependent_iff init p).mp h x)

/-- Canonical ordered list of all 6 LUT6 input pins (MSB `I5` down to LSB `I0`). -/
def allPinsDesc : List Lut6Pin :=
  [⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]

/-- Count of active (essential) input pins of a 64-bit LUT6 `INIT` word (`0..6`). -/
def supportSize (init : Lut6Init) : Nat :=
  (allPinsDesc.filter (fun p => !isPinIndependent init p)).length

/-- Active support size is always at most 6. -/
theorem supportSize_le_six (init : Lut6Init) : supportSize init ≤ 6 := by
  unfold supportSize
  have h := List.length_filter_le (fun p => !isPinIndependent init p) allPinsDesc
  simpa [allPinsDesc] using h

/-- Helper: counting active pins in a list is monotone under implication of independence. -/
private theorem filter_length_le_of_imp {α : Type} (l : List α) (f g : α → Bool)
    (himp : ∀ a ∈ l, f a = true → g a = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    have htl := ih (fun b hb => himp b (List.mem_cons_of_mem a hb))
    cases hf : f a with
    | false =>
      cases hg : g a <;> simp <;> omega
    | true =>
      have hg : g a = true := himp a (List.mem_cons_self) hf
      simp [hg]
      omega

/-- Helper: strict length decrease when `f a = false` and `g a = true` for some `a ∈ l`. -/
private theorem filter_length_lt_of_imp_strict {α : Type} (l : List α) (f g : α → Bool)
    (himp : ∀ a ∈ l, f a = true → g a = true)
    (hex : ∃ a ∈ l, f a = false ∧ g a = true) :
    (l.filter f).length < (l.filter g).length := by
  induction l with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | cons a tl ih =>
    simp only [List.filter_cons]
    have himp_tl : ∀ b ∈ tl, f b = true → g b = true :=
      fun b hb => himp b (List.mem_cons_of_mem a hb)
    rcases hex with ⟨b, hmem, hfb, hgb⟩
    rcases List.mem_cons.mp hmem with rfl | hbtl
    · have hle := filter_length_le_of_imp tl f g himp_tl
      simp [hfb, hgb]
      omega
    · have hlt := ih himp_tl ⟨b, hbtl, hfb, hgb⟩
      cases hf : f a with
      | false =>
        cases hg : g a <;> simp <;> omega
      | true =>
        have hg : g a = true := himp a (List.mem_cons_self) hf
        simp [hg]
        omega

/-- If every pin independent in `a` is also independent in `b`, then `supportSize b ≤ supportSize a`. -/
theorem supportSize_le_of_indep_mono {a b : Lut6Init}
    (h : ∀ p : Lut6Pin, PinIndependent a p → PinIndependent b p) :
    supportSize b ≤ supportSize a := by
  unfold supportSize
  apply filter_length_le_of_imp
  intro p _ hact_b
  cases ha : isPinIndependent a p with
  | false => simp
  | true =>
    have hb : isPinIndependent b p = true :=
      (isPinIndependent_iff b p).mpr (h p ((isPinIndependent_iff a p).mp ha))
    simp [hb] at hact_b

/-- Strict support reduction: if `b` preserves all independent pins of `a` AND
    eliminates at least one previously active pin `p`, then `supportSize b < supportSize a`. -/
theorem supportSize_lt_of_indep_strict {a b : Lut6Init}
    (hmono : ∀ q : Lut6Pin, PinIndependent a q → PinIndependent b q)
    (p : Lut6Pin) (hact : PinActive a p) (hind : PinIndependent b p) :
    supportSize b < supportSize a := by
  unfold supportSize
  apply filter_length_lt_of_imp_strict
  · intro q _ hact_b
    cases ha : isPinIndependent a q with
    | false => simp
    | true =>
      have hb : isPinIndependent b q = true :=
        (isPinIndependent_iff b q).mpr (hmono q ((isPinIndependent_iff a q).mp ha))
      simp [hb] at hact_b
  · refine ⟨p, ?_, ?_, ?_⟩
    · rcases p with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [allPinsDesc]
    · have hb : isPinIndependent b p = true := (isPinIndependent_iff b p).mpr hind
      simp [hb]
    · have ha : isPinIndependent a p = false := (isPinActive_iff a p).mpr hact
      simp [ha]

/-- Helper: clearing a single pin `p` of `x`. -/
private def clearPin (x : Lut6Idx) (p : Lut6Pin) : Lut6Idx :=
  if pinBit x p then flipPin x p else x

/-- Helper: clearing all 6 pins of `x` yields `0`. -/
private theorem clearAllPins_eq_zero (x : Lut6Idx) :
    clearPin (clearPin (clearPin (clearPin (clearPin (clearPin x ⟨0, by omega⟩)
      ⟨1, by omega⟩) ⟨2, by omega⟩) ⟨3, by omega⟩) ⟨4, by omega⟩) ⟨5, by omega⟩ =
      ⟨0, by omega⟩ := by
  revert x; decide

/-- A LUT6 with `supportSize init = 0` is a constant `0` or `0xFFFFFFFFFFFFFFFF`. -/
theorem supportSize_zero_iff_const (init : Lut6Init) :
    supportSize init = 0 ↔ init = 0 ∨ init = 0xFFFFFFFFFFFFFFFF := by
  constructor
  · intro hsz
    have hall : ∀ p : Lut6Pin, PinIndependent init p := by
      intro p
      apply (isPinIndependent_iff init p).mp
      have hmem : p ∈ allPinsDesc := by
        rcases p with ⟨pv, hpv⟩
        match pv, hpv with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [allPinsDesc]
      cases hp : isPinIndependent init p with
      | true => rfl
      | false =>
        exfalso
        have hnil : allPinsDesc.filter (fun q => !isPinIndependent init q) = [] :=
          List.eq_nil_of_length_eq_zero hsz
        have hin : p ∈ allPinsDesc.filter (fun q => !isPinIndependent init q) := by
          rw [List.mem_filter]
          exact ⟨hmem, by simp [hp]⟩
        rw [hnil] at hin
        cases hin
    have hstep : ∀ (y : Lut6Idx) (p : Lut6Pin), lut6Eval init (clearPin y p) = lut6Eval init y := by
      intro y p
      unfold clearPin
      cases pinBit y p with
      | false => rfl
      | true => exact hall p y
    have hconst : ∀ x : Lut6Idx, lut6Eval init x = lut6Eval init ⟨0, by omega⟩ := by
      intro x
      have h0 := hstep x ⟨0, by omega⟩
      have h1 := hstep (clearPin x ⟨0, by omega⟩) ⟨1, by omega⟩
      have h2 := hstep (clearPin (clearPin x ⟨0, by omega⟩) ⟨1, by omega⟩) ⟨2, by omega⟩
      have h3 := hstep (clearPin (clearPin (clearPin x ⟨0, by omega⟩) ⟨1, by omega⟩)
        ⟨2, by omega⟩) ⟨3, by omega⟩
      have h4 := hstep (clearPin (clearPin (clearPin (clearPin x ⟨0, by omega⟩) ⟨1, by omega⟩)
        ⟨2, by omega⟩) ⟨3, by omega⟩) ⟨4, by omega⟩
      have h5 := hstep (clearPin (clearPin (clearPin (clearPin (clearPin x ⟨0, by omega⟩)
        ⟨1, by omega⟩) ⟨2, by omega⟩) ⟨3, by omega⟩) ⟨4, by omega⟩) ⟨5, by omega⟩
      rw [clearAllPins_eq_zero x] at h5
      rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    cases h0 : lut6Eval init ⟨0, by omega⟩ with
    | false =>
      left
      apply lut6Eval_ext
      intro x
      rw [hconst x, h0, lut6Eval_zero]
    | true =>
      right
      apply lut6Eval_ext
      intro x
      rw [hconst x, h0, lut6Eval_allOnes]
  · rintro (rfl | rfl) <;> decide

/-! ============================================================================
    Part 4: Don't-Care Pin Elimination, Care Projection & Iterative Minimizer
    ============================================================================ -/

/-- O(1) bitwise test: can input pin `p` be eliminated from `orig` under care mask `care`?
    True iff `orig` never disagrees across any care-pair `(x, flipPin x p)` where
    both `x` and `flipPin x p` lie in `care`. -/
def canEliminatePin (care orig : Lut6Init) (p : Lut6Pin) : Bool :=
  (((orig ^^^ swapPinHalf orig p) &&& care) &&& swapPinHalf care p) == 0

/-- Exact semantic characterization of `canEliminatePin`. -/
theorem canEliminatePin_iff (care orig : Lut6Init) (p : Lut6Pin) :
    canEliminatePin care orig p = true ↔
      ∀ x : Lut6Idx, lut6Eval care x = true → lut6Eval care (flipPin x p) = true →
        lut6Eval orig x = lut6Eval orig (flipPin x p) := by
  unfold canEliminatePin
  rw [beq_iff_eq]
  constructor
  · intro h x hx hfx
    have hbit : lut6Eval (((orig ^^^ swapPinHalf orig p) &&& care) &&& swapPinHalf care p) x =
        lut6Eval 0 x := by rw [h]
    simp only [lut6Eval_and, lut6Eval_xor, lut6Eval_swapPinHalf, lut6Eval_zero,
      hx, hfx, Bool.and_true] at hbit
    cases h1 : lut6Eval orig x <;> cases h2 : lut6Eval orig (flipPin x p) <;> simp_all
  · intro h
    apply lut6Eval_ext
    intro x
    simp only [lut6Eval_and, lut6Eval_xor, lut6Eval_swapPinHalf, lut6Eval_zero]
    cases hc1 : lut6Eval care x with
    | false => simp
    | true =>
      cases hc2 : lut6Eval care (flipPin x p) with
      | false => simp
      | true =>
        have heq := h x hc1 hc2
        rw [heq]
        cases lut6Eval orig (flipPin x p) <;> rfl

/-- O(1) bitwise single-pin don't-care elimination operator:
    - If `x ∈ care`, preserve `orig[x]`
    - Else if `flipPin x p ∈ care`, copy `orig[flipPin x p]`
    - Else (both halves don't-care), canonicalize to `false`. -/
def elimPinWithCare (care orig : Lut6Init) (p : Lut6Pin) : Lut6Init :=
  (orig &&& care) ||| ((swapPinHalf orig p &&& ~~~care) &&& swapPinHalf care p)

/-- Project care mask `care` along pin `p`: `x ∈ care'` iff `x ∈ care ∨ flipPin x p ∈ care`. -/
def projectCareAlongPin (care : Lut6Init) (p : Lut6Pin) : Lut6Init :=
  care ||| swapPinHalf care p

/-- `elimPinWithCare` ALWAYS preserves `orig` on every input in `care`. -/
theorem elimPinWithCare_sound (care orig : Lut6Init) (p : Lut6Pin) :
    AgreesOnCare care orig (elimPinWithCare care orig p) := by
  intro x hcare
  unfold elimPinWithCare
  simp [lut6Eval_or, lut6Eval_and, lut6Eval_not, hcare]

/-- Whenever `canEliminatePin care orig p = true`, `elimPinWithCare care orig p`
    is provably independent of pin `p` across all 64 inputs! -/
theorem elimPinWithCare_independent (care orig : Lut6Init) (p : Lut6Pin)
    (hcan : canEliminatePin care orig p = true) :
    PinIndependent (elimPinWithCare care orig p) p := by
  have hcompat := (canEliminatePin_iff care orig p).mp hcan
  intro x
  unfold elimPinWithCare
  simp only [lut6Eval_or, lut6Eval_and, lut6Eval_not, lut6Eval_swapPinHalf, flipPin_involutive]
  cases hc1 : lut6Eval care x <;> cases hc2 : lut6Eval care (flipPin x p)
  · simp
  · simp
  · simp
  · simp only [Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false]
    exact (hcompat x hc1 hc2).symm

/-- `projectCareAlongPin` is a superset of `care`. -/
theorem projectCareAlongPin_superset (care : Lut6Init) (p : Lut6Pin) (x : Lut6Idx)
    (h : lut6Eval care x = true) :
    lut6Eval (projectCareAlongPin care p) x = true := by
  unfold projectCareAlongPin
  simp [lut6Eval_or, h]

/-- `projectCareAlongPin care p` is symmetric (independent) along pin `p`. -/
theorem projectCareAlongPin_independent (care : Lut6Init) (p : Lut6Pin) :
    PinIndependent (projectCareAlongPin care p) p := by
  intro x
  unfold projectCareAlongPin
  simp only [lut6Eval_or, lut6Eval_swapPinHalf, flipPin_involutive]
  exact Bool.or_comm _ _

/-- `projectCareAlongPin care p` preserves symmetry along any other pin `q ≠ p`. -/
theorem projectCareAlongPin_preserves_independent (care : Lut6Init) (p q : Lut6Pin)
    (hcare : PinIndependent care q) :
    PinIndependent (projectCareAlongPin care p) q := by
  intro x
  unfold projectCareAlongPin
  simp only [lut6Eval_or, lut6Eval_swapPinHalf]
  rw [hcare x, flipPin_comm x q p, hcare (flipPin x p)]

/-- Key preservation lemma: if both `orig` and `care` are independent of pin `q`,
    then `elimPinWithCare care orig p` remains independent of pin `q`! -/
theorem elimPinWithCare_preserves_independent (care orig : Lut6Init) (p q : Lut6Pin)
    (horig : PinIndependent orig q) (hcare : PinIndependent care q) :
    PinIndependent (elimPinWithCare care orig p) q := by
  intro x
  unfold elimPinWithCare
  simp only [lut6Eval_or, lut6Eval_and, lut6Eval_not, lut6Eval_swapPinHalf]
  rw [horig x, hcare x, flipPin_comm x q p, horig (flipPin x p), hcare (flipPin x p)]

/-- Pre-project `care` along every pin `q` of which `orig` is already independent.
    This guarantees that every originally independent pin remains independent
    throughout all subsequent don't-care eliminations, ensuring strict
    `supportSize` monotonicity! -/
def preProjectCare (care orig : Lut6Init) : Lut6Init :=
  allPinsDesc.foldl
    (fun acc q => if isPinIndependent orig q then projectCareAlongPin acc q else acc)
    care

/-- Helper for `foldl` over `preProjectCare` step. -/
private theorem preProjectCare_aux_superset (pins : List Lut6Pin) (orig : Lut6Init) :
    ∀ (care : Lut6Init) (x : Lut6Idx),
      lut6Eval care x = true →
      lut6Eval (pins.foldl
        (fun acc q => if isPinIndependent orig q then projectCareAlongPin acc q else acc) care) x = true := by
  induction pins with
  | nil => intro care x hx; exact hx
  | cons p tl ih =>
    intro care x hx
    simp only [List.foldl_cons]
    apply ih
    cases isPinIndependent orig p with
    | false => exact hx
    | true => exact projectCareAlongPin_superset care p x hx

/-- `preProjectCare care orig` is a superset of `care`. -/
theorem preProjectCare_superset (care orig : Lut6Init) (x : Lut6Idx)
    (hx : lut6Eval care x = true) :
    lut6Eval (preProjectCare care orig) x = true :=
  preProjectCare_aux_superset allPinsDesc orig care x hx

/-- Helper: `preProjectCare` preserves existing care-independence and adds
    independence for every `q ∈ pins` with `PinIndependent orig q`. -/
private theorem preProjectCare_aux_indep (pins : List Lut6Pin) (orig : Lut6Init) :
    ∀ (care : Lut6Init) (q : Lut6Pin),
      (PinIndependent care q ∨ (q ∈ pins ∧ PinIndependent orig q)) →
      PinIndependent
        (pins.foldl
          (fun acc p => if isPinIndependent orig p then projectCareAlongPin acc p else acc) care) q := by
  induction pins with
  | nil =>
    intro care q h
    rcases h with hcare | ⟨hmem, _⟩
    · exact hcare
    · cases hmem
  | cons p tl ih =>
    intro care q h
    simp only [List.foldl_cons]
    apply ih
    rcases h with hcare | ⟨hmem, horig⟩
    · left
      cases isPinIndependent orig p with
      | false => exact hcare
      | true => exact projectCareAlongPin_preserves_independent care p q hcare
    · rcases List.mem_cons.mp hmem with rfl | hqtl
      · left
        have hp : isPinIndependent orig q = true := (isPinIndependent_iff orig q).mpr horig
        simp [hp]
        exact projectCareAlongPin_independent care q
      · right
        exact ⟨hqtl, horig⟩

/-- Every pin independent in `orig` is independent in `preProjectCare care orig`. -/
theorem preProjectCare_indep_of_orig (care orig : Lut6Init) (q : Lut6Pin)
    (hq : PinIndependent orig q) :
    PinIndependent (preProjectCare care orig) q := by
  unfold preProjectCare
  apply preProjectCare_aux_indep
  right
  refine ⟨?_, hq⟩
  rcases q with ⟨qv, hqv⟩
  match qv, hqv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [allPinsDesc]

/-- Single elimination pass step: if pin `p` can be eliminated under `care`,
    apply `elimPinWithCare` and project `care` along `p`; otherwise no-op. -/
def minStep (state : Lut6Init × Lut6Init) (p : Lut6Pin) : Lut6Init × Lut6Init :=
  let (cur, care) := state
  if canEliminatePin care cur p then
    (elimPinWithCare care cur p, projectCareAlongPin care p)
  else
    (cur, care)

/-- Iterative multi-pin don't-care LUT6 minimizer over an explicit pin order `pins`. -/
def minimizeLut6Loop (pins : List Lut6Pin) (cur care : Lut6Init) : Lut6Init × Lut6Init :=
  pins.foldl minStep (cur, care)

/-- Full don't-care LUT6 minimizer under an arbitrary 64-bit care mask `care`.
    First pre-projects `care` along already-independent pins of `orig`, then
    greedily eliminates pins from MSB `I5` down to LSB `I0`. -/
def minimizeLut6 (care orig : Lut6Init) : Lut6Init :=
  (minimizeLut6Loop allPinsDesc orig (preProjectCare care orig)).1

/-- Specialized don't-care LUT6 minimizer for explicit reachable prefix interval `[0..hi]`. -/
def minimizeLut6Prefix (hi : Lut6Idx) (orig : Lut6Init) : Lut6Init :=
  minimizeLut6 (prefixCareMask hi) orig

/-- Specialized don't-care LUT6 minimizer for general reachable interval `[lo..hi]`. -/
def minimizeLut6Interval (dom : IntervalDom) (orig : Lut6Init) : Lut6Init :=
  minimizeLut6 (intervalCareMask dom) orig

/-! ============================================================================
    Part 5: Master Soundness, Support-Monotonicity & LUT-k Bound Theorems
    ============================================================================ -/

/-- Loop invariant for `minimizeLut6Loop`:
    (1) Care mask only grows (`care ⊆ care'`),
    (2) Output agrees with `cur` on `care`,
    (3) Any pin jointly independent in `(cur, care)` remains jointly independent in `(cur', care')`. -/
private theorem minimizeLut6Loop_invariant (pins : List Lut6Pin) :
    ∀ (cur care : Lut6Init),
      let res := minimizeLut6Loop pins cur care
      (∀ x : Lut6Idx, lut6Eval care x = true → lut6Eval res.2 x = true) ∧
      AgreesOnCare care cur res.1 ∧
      (∀ q : Lut6Pin, PinIndependent cur q → PinIndependent care q →
        PinIndependent res.1 q ∧ PinIndependent res.2 q) := by
  induction pins with
  | nil =>
    intro cur care
    exact ⟨fun _ hx => hx, fun _ _ => rfl, fun _ h1 h2 => ⟨h1, h2⟩⟩
  | cons p tl ih =>
    intro cur care
    unfold minimizeLut6Loop
    simp only [List.foldl_cons]
    unfold minStep
    by_cases hcan : canEliminatePin care cur p = true
    · simp only [hcan, ↓reduceIte]
      have hih := ih (elimPinWithCare care cur p) (projectCareAlongPin care p)
      rcases hih with ⟨hsup, hagr, hind⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact hsup x (projectCareAlongPin_superset care p x hx)
      · intro x hx
        have h1 := hagr x (projectCareAlongPin_superset care p x hx)
        have h2 := elimPinWithCare_sound care cur p x hx
        exact h1.trans h2
      · intro q hcurq hcareq
        exact hind q
          (elimPinWithCare_preserves_independent care cur p q hcurq hcareq)
          (projectCareAlongPin_preserves_independent care p q hcareq)
    · simp only [hcan]
      exact ih cur care

/-- Master Soundness Theorem (Arbitrary Care Mask):
    For every `orig`, `care`, and input `x` in `care`, `minimizeLut6 care orig`
    computes the exact same Boolean output as `orig`. -/
theorem minimizeLut6_sound (care orig : Lut6Init) :
    AgreesOnCare care orig (minimizeLut6 care orig) := by
  have hinv := minimizeLut6Loop_invariant allPinsDesc orig (preProjectCare care orig)
  intro x hx
  exact hinv.2.1 x (preProjectCare_superset care orig x hx)

/-- Master Soundness Theorem (Explicit Prefix Interval `[0..hi]`):
    For every 64-bit `orig`, upper bound `hi : Fin 64`, and valid input `x ≤ hi`,
    `minimizeLut6Prefix hi orig` computes the exact same Boolean output as `orig`. -/
theorem minimizeLut6Prefix_sound (hi : Lut6Idx) (orig : Lut6Init) :
    AgreesOnPrefix hi.val orig (minimizeLut6Prefix hi orig) := by
  intro x hx
  apply minimizeLut6_sound (prefixCareMask hi) orig x
  rw [lut6Eval_prefixCareMask]
  simp [hx]

/-- Master Soundness Theorem (General Interval `[lo..hi]`):
    For every `orig`, interval `dom = [lo..hi]`, and valid input `lo ≤ x ≤ hi`,
    `minimizeLut6Interval dom orig` computes the exact same Boolean output as `orig`. -/
theorem minimizeLut6Interval_sound (dom : IntervalDom) (orig : Lut6Init) :
    AgreesOnInterval dom orig (minimizeLut6Interval dom orig) := by
  intro x hlo hhi
  apply minimizeLut6_sound (intervalCareMask dom) orig x
  rw [lut6Eval_intervalCareMask]
  simp [hlo, hhi]

/-- Master Independence Preservation Theorem:
    Every pin already independent in `orig` remains independent in `minimizeLut6 care orig`. -/
theorem minimizeLut6_preserves_independent (care orig : Lut6Init) (q : Lut6Pin)
    (hq : PinIndependent orig q) :
    PinIndependent (minimizeLut6 care orig) q := by
  have hinv := minimizeLut6Loop_invariant allPinsDesc orig (preProjectCare care orig)
  exact (hinv.2.2 q hq (preProjectCare_indep_of_orig care orig q hq)).1

/-- Master Support-Monotonicity Theorem:
    `minimizeLut6` NEVER increases active input support (`supportSize ≤ supportSize orig`). -/
theorem minimizeLut6_support_le (care orig : Lut6Init) :
    supportSize (minimizeLut6 care orig) ≤ supportSize orig :=
  supportSize_le_of_indep_mono (minimizeLut6_preserves_independent care orig)

/-- Corollary: `minimizeLut6Prefix` never increases active input support. -/
theorem minimizeLut6Prefix_support_le (hi : Lut6Idx) (orig : Lut6Init) :
    supportSize (minimizeLut6Prefix hi orig) ≤ supportSize orig :=
  minimizeLut6_support_le (prefixCareMask hi) orig

/-- Every high pin `p` with `hi < 2^p` has `pinBit x p = false` for all `x ≤ hi`,
    so `flipPin x p > hi` is ALWAYS outside `[0..hi]`. -/
theorem flipPin_gt_of_lt_pow2 (hi x : Lut6Idx) (p : Lut6Pin)
    (hhi : hi.val < 1 <<< p.val) (hx : x.val ≤ hi.val) :
    hi.val < (flipPin x p).val := by
  revert hi x p hhi hx; decide

/-- Direct upper-pin cofactor folding for `[0..hi]` when `hi < 2^k`:
    clears all pins `p ≥ k` by replicating the low `2^k` bits of `orig`
    across the 64-bit `INIT` word. -/
def foldPinLow (orig : Lut6Init) (p : Lut6Pin) : Lut6Init :=
  let stride : UInt64 := UInt64.ofNat (1 <<< p.val)
  let loMask : Lut6Init := ~~~(pinMask p)
  (orig &&& loMask) ||| ((orig &&& loMask) <<< stride)

/-- Fold all high pins `p ≥ k` via iterated `foldPinLow`. -/
def foldHighPins (k : Nat) (orig : Lut6Init) : Lut6Init :=
  allPinsDesc.foldl (fun acc p => if k ≤ p.val then foldPinLow acc p else acc) orig

/-- Exact evaluation semantics of `foldPinLow`: evaluates `orig` with pin `p` cleared. -/
theorem lut6Eval_foldPinLow (orig : Lut6Init) (p : Lut6Pin) (x : Lut6Idx) :
    lut6Eval (foldPinLow orig p) x =
      lut6Eval orig (if pinBit x p then flipPin x p else x) := by
  have hs : 1 <<< p.val < 64 := by revert p; decide
  have hsub_lt : x.val - (1 <<< p.val) < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt
  unfold foldPinLow
  rw [lut6Eval_or, getLsbD_u64_shl _ _ hs]
  cases hb : pinBit x p with
  | false =>
    have hleft : lut6Eval (orig &&& ~~~pinMask p) x = lut6Eval orig x := by
      simp [lut6Eval_and, lut6Eval_not, lut6Eval_pinMask, hb]
    have hright :
        (if 1 <<< p.val ≤ x.val then
          lut6Eval (orig &&& ~~~pinMask p) ⟨x.val - (1 <<< p.val), hsub_lt⟩ else false) = false := by
      by_cases hge : 1 <<< p.val ≤ x.val
      · simp only [hge, ↓reduceIte, lut6Eval_and, lut6Eval_not, lut6Eval_pinMask]
        have hpin : pinBit ⟨x.val - (1 <<< p.val), hsub_lt⟩ p = true := by
          clear hleft; revert p x hb hge; decide
        simp [hpin]
      · simp [hge]
    rw [hleft, hright, Bool.or_false]
    simp
  | true =>
    have hge : 1 <<< p.val ≤ x.val := by revert p x hb; decide
    have hflip_val : (flipPin x p).val = x.val - (1 <<< p.val) := by revert p x hb; decide
    have hpin_lo : pinBit ⟨x.val - (1 <<< p.val), hsub_lt⟩ p = false := by
      revert p x hb; decide
    have hleft : lut6Eval (orig &&& ~~~pinMask p) x = false := by
      simp [lut6Eval_and, lut6Eval_not, lut6Eval_pinMask, hb]
    rw [hleft, Bool.false_or]
    simp only [hge, ↓reduceIte, lut6Eval_and, lut6Eval_not, lut6Eval_pinMask, hpin_lo,
      Bool.not_false, Bool.and_true]
    have hfin : (⟨x.val - (1 <<< p.val), hsub_lt⟩ : Lut6Idx) = flipPin x p :=
      Fin.ext hflip_val.symm
    rw [hfin]

/-- `foldPinLow orig p` is always independent of pin `p`. -/
theorem foldPinLow_independent (orig : Lut6Init) (p : Lut6Pin) :
    PinIndependent (foldPinLow orig p) p := by
  intro x
  rw [lut6Eval_foldPinLow, lut6Eval_foldPinLow, pinBit_flipPin_self]
  cases hb : pinBit x p with
  | false => simp [flipPin_involutive]
  | true => simp

/-- `foldPinLow orig p` preserves independence of every pin `q` already independent in `orig`. -/
theorem foldPinLow_preserves_independent (orig : Lut6Init) (p q : Lut6Pin)
    (hq : PinIndependent orig q) :
    PinIndependent (foldPinLow orig p) q := by
  intro x
  rw [lut6Eval_foldPinLow, lut6Eval_foldPinLow]
  by_cases hpq : p = q
  · subst hpq
    rw [pinBit_flipPin_self]
    cases pinBit x p <;> simp [flipPin_involutive]
  · have hqp : q ≠ p := fun h => hpq h.symm
    rw [pinBit_flipPin_other x q p hqp]
    cases pinBit x p with
    | false => exact hq x
    | true =>
      rw [flipPin_comm x q p]
      exact hq (flipPin x p)

/-- Soundness of `foldPinLow` on `[0..hi]` whenever `hi < 2^p`. -/
theorem foldPinLow_sound_prefix (hi : Lut6Idx) (orig : Lut6Init) (p : Lut6Pin)
    (hhi : hi.val < 1 <<< p.val) :
    AgreesOnPrefix hi.val orig (foldPinLow orig p) := by
  intro x hx
  rw [lut6Eval_foldPinLow]
  have hbit : pinBit x p = false := by
    revert hi x p hhi hx; decide
  simp [hbit]

/-- Strict support reduction of `foldPinLow` whenever `p` was active in `orig`. -/
theorem foldPinLow_strict_support (orig : Lut6Init) (p : Lut6Pin) (hact : PinActive orig p) :
    supportSize (foldPinLow orig p) < supportSize orig :=
  supportSize_lt_of_indep_strict
    (foldPinLow_preserves_independent orig p) p hact (foldPinLow_independent orig p)

/-- Helper for `foldHighPins` soundness and independence. -/
private theorem foldHighPins_aux (pins : List Lut6Pin) (k : Nat) (hi : Lut6Idx)
    (hhi : hi.val < 1 <<< k) :
    ∀ orig : Lut6Init,
      let out := pins.foldl (fun acc p => if k ≤ p.val then foldPinLow acc p else acc) orig
      AgreesOnPrefix hi.val orig out ∧
      (∀ q : Lut6Pin, PinIndependent orig q → PinIndependent out q) ∧
      (∀ p ∈ pins, k ≤ p.val → PinIndependent out p) := by
  induction pins with
  | nil =>
    intro orig
    refine ⟨agreesOnPrefix_refl _ _, fun _ h => h, fun _ h _ => by cases h⟩
  | cons p tl ih =>
    intro orig
    simp only [List.foldl_cons]
    by_cases hkp : k ≤ p.val
    · simp only [hkp, ↓reduceIte]
      have hstep_hi : hi.val < 1 <<< p.val := by
        have hpow : 1 <<< k ≤ 1 <<< p.val := by
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_le_pow_right (by omega) hkp
        omega
      have hstep_sound := foldPinLow_sound_prefix hi orig p hstep_hi
      have hih := ih (foldPinLow orig p)
      rcases hih with ⟨hsound, hpres, helim⟩
      refine ⟨agreesOnPrefix_trans hi.val hstep_sound hsound, ?_, ?_⟩
      · intro q hq
        exact hpres q (foldPinLow_preserves_independent orig p q hq)
      · intro r hr hkr
        rcases List.mem_cons.mp hr with rfl | hrtl
        · exact hpres r (foldPinLow_independent orig r)
        · exact helim r hrtl hkr
    · simp only [hkp, ↓reduceIte]
      have hih := ih orig
      rcases hih with ⟨hsound, hpres, helim⟩
      refine ⟨hsound, hpres, ?_⟩
      intro r hr hkr
      rcases List.mem_cons.mp hr with rfl | hrtl
      · omega
      · exact helim r hrtl hkr

/-- Master Soundness Theorem for `foldHighPins`:
    Whenever `hi < 2^k`, `foldHighPins k orig` computes the EXACT same Boolean output
    as `orig` on every input `x ∈ [0..hi]`. -/
theorem foldHighPins_sound (hi : Lut6Idx) (k : Nat) (hhi : hi.val < 1 <<< k) (orig : Lut6Init) :
    AgreesOnPrefix hi.val orig (foldHighPins k orig) :=
  (foldHighPins_aux allPinsDesc k hi hhi orig).1

/-- Master Support-Bound Theorem for `foldHighPins`:
    Whenever `hi < 2^k` (for `k ≤ 6`), `foldHighPins k orig` eliminates ALL pins `p ≥ k`,
    bounding active input support by `supportSize (foldHighPins k orig) ≤ k`! -/
theorem foldHighPins_support_le_k (hi : Lut6Idx) (k : Nat) (hhi : hi.val < 1 <<< k)
    (orig : Lut6Init) :
    supportSize (foldHighPins k orig) ≤ k := by
  have hind := (foldHighPins_aux allPinsDesc k hi hhi orig).2.2
  have hsub : ∀ p ∈ allPinsDesc, !isPinIndependent (foldHighPins k orig) p = true → p.val < k := by
    intro p hmem hact
    by_cases hkp : k ≤ p.val
    · exfalso
      have hi_p : PinIndependent (foldHighPins k orig) p := hind p hmem hkp
      have hb : isPinIndependent (foldHighPins k orig) p = true :=
        (isPinIndependent_iff _ _).mpr hi_p
      simp [hb] at hact
    · omega
  unfold supportSize
  have hle : (allPinsDesc.filter (fun p => !isPinIndependent (foldHighPins k orig) p)).length ≤
      (allPinsDesc.filter (fun p => decide (p.val < k))).length := by
    apply filter_length_le_of_imp
    intro p hmem hact
    simp [hsub p hmem hact]
  have hcount : (allPinsDesc.filter (fun p => decide (p.val < k))).length ≤ k := by
    by_cases hk : k < 6
    · match k, hk with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | 5, _ => decide
    · have h6 : (allPinsDesc.filter (fun p : Lut6Pin => decide (p.val < k))).length ≤ 6 := by
        have h := List.length_filter_le (fun p : Lut6Pin => decide (p.val < k)) allPinsDesc
        simpa [allPinsDesc] using h
      omega
  exact Nat.le_trans hle hcount

/-- Minimum bit-width `k ∈ 0..6` such that `hi < 2^k`. -/
def minWidthForHi (hi : Lut6Idx) : Nat :=
  if hi.val = 0 then 0
  else if hi.val < 2 then 1
  else if hi.val < 4 then 2
  else if hi.val < 8 then 3
  else if hi.val < 16 then 4
  else if hi.val < 32 then 5
  else 6

/-- `hi.val < 2^(minWidthForHi hi)` holds for all `hi : Fin 64`. -/
theorem hi_lt_pow2_minWidth (hi : Lut6Idx) : hi.val < 1 <<< (minWidthForHi hi) := by
  revert hi; decide

/-- Combined two-stage prefix minimizer: guaranteed BOTH `supportSize ≤ minWidthForHi hi`
    AND `supportSize ≤ supportSize orig`, while preserving exact output on `[0..hi]`. -/
def minimizeLut6PrefixFull (hi : Lut6Idx) (orig : Lut6Init) : Lut6Init :=
  minimizeLut6Prefix hi (foldHighPins (minWidthForHi hi) orig)

/-- Master Theorem 1 (Exact Soundness of Two-Stage Minimizer on `[0..hi]`):
    Computes the exact same Boolean output as `orig` on every valid input `x ∈ [0..hi]`. -/
theorem minimizeLut6PrefixFull_sound (hi : Lut6Idx) (orig : Lut6Init) :
    AgreesOnPrefix hi.val orig (minimizeLut6PrefixFull hi orig) := by
  unfold minimizeLut6PrefixFull
  have h1 := foldHighPins_sound hi (minWidthForHi hi) (hi_lt_pow2_minWidth hi) orig
  have h2 := minimizeLut6Prefix_sound hi (foldHighPins (minWidthForHi hi) orig)
  exact agreesOnPrefix_trans hi.val h1 h2

/-- Master Theorem 2 (Guaranteed LUT-k Width Reduction):
    Active support never exceeds `minWidthForHi hi` (e.g. `hi ≤ 31 ⇒ LUT5`, `hi ≤ 15 ⇒ LUT4`,
    `hi ≤ 7 ⇒ LUT3`, `hi ≤ 3 ⇒ LUT2`, `hi ≤ 1 ⇒ LUT1`, `hi = 0 ⇒ constant`). -/
theorem minimizeLut6PrefixFull_support_le_width (hi : Lut6Idx) (orig : Lut6Init) :
    supportSize (minimizeLut6PrefixFull hi orig) ≤ minWidthForHi hi := by
  unfold minimizeLut6PrefixFull
  have h1 := minimizeLut6Prefix_support_le hi (foldHighPins (minWidthForHi hi) orig)
  have h2 := foldHighPins_support_le_k hi (minWidthForHi hi) (hi_lt_pow2_minWidth hi) orig
  exact Nat.le_trans h1 h2

/-- Master Theorem 3 (Non-Increasing Active Support):
    Active support never exceeds `supportSize orig`. -/
theorem minimizeLut6PrefixFull_support_le_orig (hi : Lut6Idx) (orig : Lut6Init) :
    supportSize (minimizeLut6PrefixFull hi orig) ≤ supportSize orig := by
  unfold minimizeLut6PrefixFull
  have h1 := minimizeLut6Prefix_support_le hi (foldHighPins (minWidthForHi hi) orig)
  have h2 : supportSize (foldHighPins (minWidthForHi hi) orig) ≤ supportSize orig :=
    supportSize_le_of_indep_mono
      (foldHighPins_aux allPinsDesc (minWidthForHi hi) hi (hi_lt_pow2_minWidth hi) orig).2.1
  exact Nat.le_trans h1 h2

/-- Explicit FPGA LUT-k target tier classification. -/
inductive LutTier where
  | const01
  | lut1
  | lut2
  | lut3
  | lut4
  | lut5
  | lut6
  deriving DecidableEq, Repr

/-- Classify a 64-bit `INIT` into its minimal FPGA LUT primitive tier. -/
def classifyLutTier (init : Lut6Init) : LutTier :=
  match supportSize init with
  | 0 => .const01
  | 1 => .lut1
  | 2 => .lut2
  | 3 => .lut3
  | 4 => .lut4
  | 5 => .lut5
  | _ => .lut6

/-- Tier-specific corollaries for standard FPGA LUT sizes. -/
theorem minimizeLut6PrefixFull_fits_lut5 (hi : Lut6Idx) (h : hi.val ≤ 31) (orig : Lut6Init) :
    supportSize (minimizeLut6PrefixFull hi orig) ≤ 5 := by
  have hw : minWidthForHi hi ≤ 5 := by revert hi h; decide
  exact Nat.le_trans (minimizeLut6PrefixFull_support_le_width hi orig) hw

theorem minimizeLut6PrefixFull_fits_lut4 (hi : Lut6Idx) (h : hi.val ≤ 15) (orig : Lut6Init) :
    supportSize (minimizeLut6PrefixFull hi orig) ≤ 4 := by
  have hw : minWidthForHi hi ≤ 4 := by revert hi h; decide
  exact Nat.le_trans (minimizeLut6PrefixFull_support_le_width hi orig) hw

theorem minimizeLut6PrefixFull_fits_lut3 (hi : Lut6Idx) (h : hi.val ≤ 7) (orig : Lut6Init) :
    supportSize (minimizeLut6PrefixFull hi orig) ≤ 3 := by
  have hw : minWidthForHi hi ≤ 3 := by revert hi h; decide
  exact Nat.le_trans (minimizeLut6PrefixFull_support_le_width hi orig) hw

theorem minimizeLut6PrefixFull_fits_const (orig : Lut6Init) :
    supportSize (minimizeLut6PrefixFull ⟨0, by omega⟩ orig) = 0 := by
  have h := minimizeLut6PrefixFull_support_le_width ⟨0, by omega⟩ orig
  have hw : minWidthForHi ⟨0, by omega⟩ = 0 := rfl
  omega

/-! ============================================================================
    Part 6: Compositional Soundness in a Two-Level LUT6 Combinational Network
    ============================================================================ -/

/-- A 2-level LUT6 combinational network: an upstream producer `prod : α → Lut6Idx`
    feeds a downstream 6-input LUT6 configured with `downstreamInit`. -/
def evalTwoLevelNet {α : Type} (prod : α → Lut6Idx) (downstreamInit : Lut6Init) (env : α) : Bool :=
  lut6Eval downstreamInit (prod env)

/-- Compositional Network Soundness:
    If the upstream producer always outputs values in `[0..hi]`, then replacing
    `downstreamInit` with ANY minimized `minInit` satisfying `AgreesOnPrefix hi orig minInit`
    (in particular `minimizeLut6PrefixFull hi orig`) preserves the network output
    on EVERY environment `env : α`. -/
theorem twoLevelNet_rewrite_sound {α : Type} (prod : α → Lut6Idx) (hi : Nat)
    (hbound : ∀ env : α, (prod env).val ≤ hi)
    (orig minInit : Lut6Init) (hagr : AgreesOnPrefix hi orig minInit) :
    ∀ env : α, evalTwoLevelNet prod minInit env = evalTwoLevelNet prod orig env := by
  intro env
  exact hagr (prod env) (hbound env)

/-- Instantiation with `minimizeLut6PrefixFull`: end-to-end compositional soundness. -/
theorem twoLevelNet_minimizeLut6PrefixFull_sound {α : Type} (prod : α → Lut6Idx) (hi : Lut6Idx)
    (hbound : ∀ env : α, (prod env).val ≤ hi.val) (orig : Lut6Init) :
    ∀ env : α,
      evalTwoLevelNet prod (minimizeLut6PrefixFull hi orig) env =
      evalTwoLevelNet prod orig env :=
  twoLevelNet_rewrite_sound prod hi.val hbound orig (minimizeLut6PrefixFull hi orig)
    (minimizeLut6PrefixFull_sound hi orig)

/-! ============================================================================
    Part 7: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Witness 1: BCD decimal digit classifier (`[0..9]`, `hi = 9`).
    Original 6-input INIT has full 6-pin active support (`supportSize = 6`),
    encoding odd-digit parity on `[0..9]` and complex non-trivial noise on `[10..63]`.
    Under `[0..9]`, minimization collapses support from 6 pins down to 1 pin (`LUT1`),
    matching `orig` on every valid BCD digit `0..9`! -/
def witnessBcdOrig : Lut6Init := 0x9669A55A3C3C02AA
def witnessBcdHi : Lut6Idx := ⟨9, by omega⟩
def witnessBcdMin : Lut6Init := minimizeLut6PrefixFull witnessBcdHi witnessBcdOrig

theorem witness1_bcd_minimization :
    supportSize witnessBcdOrig = 6 ∧
    supportSize witnessBcdMin = 1 ∧
    classifyLutTier witnessBcdMin = .lut1 ∧
    agreesOnMask (prefixCareMask witnessBcdHi) witnessBcdOrig witnessBcdMin = true ∧
    (∀ x : Lut6Idx, x.val ≤ 9 → lut6Eval witnessBcdMin x = lut6Eval witnessBcdOrig x) := by
  decide

/-- Witness 2: 3-bit opcode decoder (`[0..7]`, `hi = 7`).
    Original INIT uses all 6 pins (`supportSize = 6`); minimizing under `[0..7]`
    reduces it to `LUT3` (`supportSize = 3`) with bit-exact agreement on `0..7`. -/
def witnessOpcodeOrig : Lut6Init := 0xCAFEBABE123456E8
def witnessOpcodeHi : Lut6Idx := ⟨7, by omega⟩
def witnessOpcodeMin : Lut6Init := minimizeLut6PrefixFull witnessOpcodeHi witnessOpcodeOrig

theorem witness2_opcode_lut6_to_lut3 :
    supportSize witnessOpcodeOrig = 6 ∧
    supportSize witnessOpcodeMin = 3 ∧
    classifyLutTier witnessOpcodeMin = .lut3 ∧
    agreesOnMask (prefixCareMask witnessOpcodeHi) witnessOpcodeOrig witnessOpcodeMin = true ∧
    (∀ x : Lut6Idx, x.val ≤ 7 → lut6Eval witnessOpcodeMin x = lut6Eval witnessOpcodeOrig x) := by
  decide

/-- Witness 3: Complete constant folding under `[0..5]`.
    Original INIT has full 6-pin support (`supportSize = 6`), yet evaluates to `true`
    on every valid input in `[0..5]`. Minimization folds it all the way to constant
    `0xFFFFFFFFFFFFFFFF` (`supportSize = 0`, `.const01`). -/
def witnessConstOrig : Lut6Init := 0x123456789ABCDEFF
def witnessConstHi : Lut6Idx := ⟨5, by omega⟩
def witnessConstMin : Lut6Init := minimizeLut6PrefixFull witnessConstHi witnessConstOrig

theorem witness3_dontcare_constant_fold :
    supportSize witnessConstOrig = 6 ∧
    witnessConstMin = 0xFFFFFFFFFFFFFFFF ∧
    supportSize witnessConstMin = 0 ∧
    classifyLutTier witnessConstMin = .const01 ∧
    (∀ x : Lut6Idx, x.val ≤ 5 → lut6Eval witnessConstMin x = lut6Eval witnessConstOrig x) := by
  decide

/-- Witness 4: Non-power-of-two domain `[0..11]` with internal redundant pin `I2`.
    On `[0..11]`, `orig` computes `I0 && I1` (independent of `I2`, `I3`, `I4`, `I5`),
    while on `[12..63]` it uses all 6 pins. Minimization collapses 6 pins → 2 pins (`LUT2`)! -/
def witnessNonPow2Orig : Lut6Init := 0x71E2D3C4B5A68888
def witnessNonPow2Hi : Lut6Idx := ⟨11, by omega⟩
def witnessNonPow2Min : Lut6Init := minimizeLut6PrefixFull witnessNonPow2Hi witnessNonPow2Orig

theorem witness4_nonpow2_internal_pin_elim :
    supportSize witnessNonPow2Orig = 6 ∧
    supportSize witnessNonPow2Min = 2 ∧
    classifyLutTier witnessNonPow2Min = .lut2 ∧
    agreesOnMask (prefixCareMask witnessNonPow2Hi) witnessNonPow2Orig witnessNonPow2Min = true ∧
    (∀ x : Lut6Idx, x.val ≤ 11 → lut6Eval witnessNonPow2Min x = lut6Eval witnessNonPow2Orig x) := by
  decide

/-- Witness 5: General non-zero-based interval `[8..15]` (where `I3 = 1`, `I4 = 0`, `I5 = 0`).
    `minimizeLut6Interval` eliminates `I3`, `I4`, and `I5` simultaneously, reducing
    support from 6 pins to 3 pins (`LUT3`) while agreeing on all `x ∈ [8..15]`. -/
def witnessRangeDom : IntervalDom := ⟨⟨8, by omega⟩, ⟨15, by omega⟩, by decide⟩
def witnessRangeOrig : Lut6Init := 0xDEAD00BEEF12CA35
def witnessRangeMin : Lut6Init := minimizeLut6Interval witnessRangeDom witnessRangeOrig

theorem witness5_general_interval_8_to_15 :
    supportSize witnessRangeOrig = 6 ∧
    supportSize witnessRangeMin ≤ 3 ∧
    agreesOnMask (intervalCareMask witnessRangeDom) witnessRangeOrig witnessRangeMin = true ∧
    (∀ x : Lut6Idx, 8 ≤ x.val → x.val ≤ 15 →
      lut6Eval witnessRangeMin x = lut6Eval witnessRangeOrig x) := by
  decide

/-- Witness 6: Hardware evaluation parity on all 64 inputs for `witnessOpcodeOrig`. -/
theorem witness6_hardware_eval_parity :
    ∀ x : Lut6Idx, lut6Eval witnessOpcodeOrig x = lut6EvalHardware witnessOpcodeOrig x := by
  decide

/-- Witness 7: Pass idempotence on concrete minimized witnesses (`minimize` twice = once). -/
theorem witness7_idempotence :
    minimizeLut6PrefixFull witnessOpcodeHi witnessOpcodeMin = witnessOpcodeMin ∧
    minimizeLut6PrefixFull witnessBcdHi witnessBcdMin = witnessBcdMin := by
  decide

/-! ============================================================================
    Part 8: Negative Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1 (Out-of-Range Input Violation):
    Soundness holds ONLY on the reachable domain `[0..hi]`. Feeding an input `x > hi`
    (`x = 11` for `witnessBcdHi = 9`) causes `witnessBcdMin` and `witnessBcdOrig` to diverge! -/
theorem counterexample1_out_of_range_diverges :
    let xOut : Lut6Idx := ⟨11, by omega⟩
    witnessBcdHi.val < xOut.val ∧
    lut6Eval witnessBcdMin xOut ≠ lut6Eval witnessBcdOrig xOut := by
  decide

/-- Counterexample 2 (Over-Aggressive / Under-Approximated Don't-Care Interval):
    Minimizing `witnessOpcodeOrig` under `[0..7]` when `[0..9]` is actually reachable
    satisfies `AgreesOnPrefix 7` yet FAILS `AgreesOnPrefix 9` (diverges at `x = 9`). -/
theorem counterexample2_underapprox_hi_unsound :
    let badMin := minimizeLut6PrefixFull ⟨7, by omega⟩ witnessOpcodeOrig
    let x9 : Lut6Idx := ⟨9, by omega⟩
    agreesOnMask (prefixCareMask ⟨7, by omega⟩) witnessOpcodeOrig badMin = true ∧
    agreesOnMask (prefixCareMask ⟨9, by omega⟩) witnessOpcodeOrig badMin = false ∧
    x9.val ≤ 9 ∧
    lut6Eval badMin x9 ≠ lut6Eval witnessOpcodeOrig x9 := by
  decide

/-- Counterexample 3 (Un-Eliminable Essential Support Pin — Universal Impossibility):
    If `orig` outputs `I0` on `[0..3]`, then NO minimized 64-bit `INIT` agreeing with
    `orig` on `[0..3]` can ever be independent of pin `I0`! -/
theorem counterexample3_essential_pin_uneliminable :
    let orig : Lut6Init := 0x000000000000000A -- on [0..3]: bits 0=0, 1=1, 2=0, 3=1 (`I0`)
    ¬ ∃ minInit : Lut6Init,
        AgreesOnPrefix 3 orig minInit ∧ PinIndependent minInit ⟨0, by omega⟩ := by
  intro orig ⟨minInit, hagr, hind⟩
  have h0 : lut6Eval minInit ⟨0, by omega⟩ = lut6Eval orig ⟨0, by omega⟩ :=
    hagr ⟨0, by omega⟩ (by decide)
  have h1 : lut6Eval minInit ⟨1, by omega⟩ = lut6Eval orig ⟨1, by omega⟩ :=
    hagr ⟨1, by omega⟩ (by decide)
  have hflip : flipPin ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by decide
  have heq : lut6Eval minInit ⟨1, by omega⟩ = lut6Eval minInit ⟨0, by omega⟩ := by
    have := hind ⟨0, by omega⟩
    rwa [hflip] at this
  rw [h0, h1] at heq
  have hne : lut6Eval orig ⟨1, by omega⟩ ≠ lut6Eval orig ⟨0, by omega⟩ := by decide
  exact hne heq

/-- Counterexample 4 (Why `preProjectCare` Is Necessary for Support Monotonicity):
    If `orig` is already independent of `I0` (`orig = I1`, `supportSize = 1`),
    and `care = [0..2]` (asymmetric across `I0` because `2 ∈ care`, `3 ∉ care`),
    then running raw `elimPinWithCare care orig I1` WITHOUT `preProjectCare`
    destroys independence of `I0`! -/
theorem counterexample4_naive_elim_without_preproject_breaks_indep :
    let orig : Lut6Init := 0xCCCCCCCCCCCCCCCC -- pure `I1`: independent of `I0` (`supportSize = 1`)
    let care : Lut6Init := prefixCareMask ⟨2, by omega⟩ -- `[0..2]`: `0,1,2 ∈ care`, `3 ∉ care`
    let naive := elimPinWithCare care orig ⟨1, by omega⟩
    PinIndependent orig ⟨0, by omega⟩ ∧
    ¬ PinIndependent naive ⟨0, by omega⟩ := by
  intro orig care naive
  constructor
  · rw [← isPinIndependent_iff]; decide
  · intro h
    have hb : isPinIndependent naive ⟨0, by omega⟩ = true := (isPinIndependent_iff _ _).mpr h
    have hf : isPinIndependent naive ⟨0, by omega⟩ = false := by decide
    rw [hf] at hb
    cases hb

/-- Counterexample 5 (Single Care-Bit Perturbation Rejected by `agreesOnMask` & `AgreesOnPrefix`):
    Flipping bit `3` inside `[0..7]` breaks both the O(1) bitwise check and semantic agreement. -/
theorem counterexample5_single_care_bit_flip_unsound :
    let orig : Lut6Init := witnessOpcodeOrig
    let hi : Lut6Idx := ⟨7, by omega⟩
    let corrupted : Lut6Init := orig ^^^ ((1 : UInt64) <<< 3)
    agreesOnMask (prefixCareMask hi) orig corrupted = false ∧
    ¬ AgreesOnPrefix hi.val orig corrupted := by
  intro orig hi corrupted
  constructor
  · decide
  · intro h
    have h3 := h ⟨3, by omega⟩ (by decide)
    have hne : lut6Eval corrupted ⟨3, by omega⟩ ≠ lut6Eval orig ⟨3, by omega⟩ := by decide
    exact hne h3

end ZedVerify.W93.DontCareLut6TruthTableMinSound
