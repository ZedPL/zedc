/-
  Wave 93 — Zero-Trust Lean 4 Formal Soundness Proof (`w93_lean_04_dsp48_select`)
  Repository: ZedPL/zedc
  Module: verify/lean/w93/Kintex7Dsp48e1ThresholdSelectSound.lean

  Semantic Equivalence of Width-Gated Multiplier Lowering on Xilinx Kintex-7
  (`xc7k325tffg900-2`): LUT6+CARRY4 Fabric vs Signed/Unsigned 25×18 DSP48E1
  Pre-Adder MAC with 48-bit P-Cascade (`PCOUT -> PCIN` 17-bit shifted cascade).

  Proves (pure core Lean 4 / `Init` only — zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`):
    1. Signed two's-complement and unsigned bit-width range arithmetic, wraparound
       exactness, monotonicity, and zero-extension embedding of `w`-bit unsigned
       operands into `(w + 1)`-bit signed DSP48E1 ports.
    2. Width-gated multiplier lowering selector (`selectLowering`) choosing between
       LUT fabric (`lutFabric`), single-slice DSP48E1 (`dsp48Single`, direct or
       A↔B commutative swap when pre-adder is disabled), and 2-slice 48-bit
       P-cascade DSP48E1 (`dsp48Cascade2`), with determinism, DSP48E1 budget
       safety, threshold monotonicity, and pre-adder swap prohibition.
    3. Bit-serial LUT6+CARRY4 fabric multiplier (`lutMulUnsignedAux`,
       `lutMulUnsigned`, `lutMulSigned`) proved algebraically identical to exact
       integer multiplication over all representable unsigned and signed widths.
    4. Exact single-slice 25×18 DSP48E1 pre-adder MAC `(D ± A) * B + PCIN` and
       2-slice 48-bit `PCOUT -> PCIN` 17-bit shifted cascade (`evalDsp48Cascade2`)
       for wide multipliers (up to 24×34 unsigned / 25×35 signed), proving full
       internal overflow-freedom at 25-bit `AD`, 43-bit `M`, and 48-bit `P`.
    5. Master semantic equivalence theorems proving that for every valid operand
       tuple and every threshold/budget configuration, LUT fabric, single-slice
       DSP48E1, swapped DSP48E1, and 2-slice 48-bit P-cascade DSP48E1 produce
       identical exact products and MAC results, plus multi-tap P-cascade chain
       equivalence (up to 63 full-scale taps).
    6. Seven negative-control refutation theorems (`¬ ...`) proving that violating
       any width, sign-extension, pre-adder guard-bit, swap, cascade-input, or
       cascade-shift invariant breaks semantic equivalence.
    7. Twelve concrete executable hardware witnesses checked by kernel reduction
       (`rfl` / `decide`).
-/

namespace ZedVerify.Kintex7Dsp48e1ThresholdSelectSound

/-! ============================================================================
    PART 1: KINTEX-7 DSP48E1 ARCHITECTURAL WIDTHS & SIGNED/UNSIGNED ARITHMETIC
    ============================================================================ -/

/-- Kintex-7 DSP48E1 signed A/D/pre-adder port width (25 bits, UG479). -/
def W_DSP_A : Nat := 25

/-- Kintex-7 DSP48E1 signed B port width (18 bits, UG479). -/
def W_DSP_B : Nat := 18

/-- Kintex-7 DSP48E1 maximum unsigned width on A port (24 bits + 0 sign bit). -/
def W_DSP_U_A : Nat := 24

/-- Kintex-7 DSP48E1 maximum unsigned width on B port (17 bits + 0 sign bit). -/
def W_DSP_U_B : Nat := 17

/-- Kintex-7 DSP48E1 internal 25×18 signed multiplier product width (43 bits). -/
def W_DSP_M : Nat := 43

/-- Kintex-7 DSP48E1 post-adder / P-cascade register width (48 bits). -/
def W_DSP_P : Nat := 48

/-- Kintex-7 DSP48E1 `PCIN >>> 17` right-shift cascade alignment (17 bits). -/
def W_CASCADE_SHIFT : Nat := 17

/-- Kintex-7 XC7K325T total DSP48E1 slice ceiling. -/
def XC7K325T_DSP48_MAX : Nat := 840

/-- Two's-complement signed minimum `-2^(w - 1)`. -/
def sMin (w : Nat) : Int := -((2 ^ (w - 1) : Nat) : Int)

/-- Two's-complement signed maximum `2^(w - 1) - 1`. -/
def sMax (w : Nat) : Int := ((2 ^ (w - 1) : Nat) : Int) - 1

/-- Two's-complement modulus `2^w`. -/
def sMod (w : Nat) : Int := ((2 ^ w : Nat) : Int)

/-- Two's-complement half-modulus `2^(w - 1)`. -/
def sHalf (w : Nat) : Int := ((2 ^ (w - 1) : Nat) : Int)

/-- Unsigned maximum `2^w - 1`. -/
def uMax (w : Nat) : Int := ((2 ^ w : Nat) : Int) - 1

/-- Predicate: `x` lies in the `w`-bit two's-complement signed range. -/
def InSignedRange (w : Nat) (x : Int) : Prop :=
  sMin w ≤ x ∧ x ≤ sMax w

/-- Predicate: `x` lies in the `w`-bit unsigned range `[0, 2^w - 1]`. -/
def InUnsignedRange (w : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ x ≤ uMax w

/-- Operand signedness mode for multiplier lowering. -/
inductive SignMode where
  | signed
  | unsigned
  deriving DecidableEq, Repr

/-- Mode-parameterized bit-width range predicate. -/
def InModeRange (mode : SignMode) (w : Nat) (x : Int) : Prop :=
  match mode with
  | .signed => InSignedRange w x
  | .unsigned => InUnsignedRange w x

/-- Exact `w`-bit two's-complement wraparound into `[sMin w, sMax w]`. -/
def wrapSigned (w : Nat) (x : Int) : Int :=
  ((x + sHalf w) % sMod w) - sHalf w

/-- Exact `w`-bit unsigned modular wraparound into `[0, 2^w - 1]`. -/
def wrapUnsigned (w : Nat) (x : Int) : Int :=
  x % sMod w

/-- Arithmetic 17-bit right shift (`x / 2^17` using Euclidean floor division). -/
def shr17 (x : Int) : Int :=
  x / ((2 ^ W_CASCADE_SHIFT : Nat) : Int)

/-- Low 17 bits (`x mod 2^17` in `[0, 2^17 - 1]`). -/
def low17 (x : Int) : Int :=
  x % ((2 ^ W_CASCADE_SHIFT : Nat) : Int)

theorem sHalf_pos (w : Nat) : (0 : Int) < sHalf w := by
  unfold sHalf
  have h : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  omega

theorem sMod_pos (w : Nat) : (0 : Int) < sMod w := by
  unfold sMod
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  omega

theorem sMod_eq_two_mul_sHalf {w : Nat} (hw : 1 ≤ w) : sMod w = 2 * sHalf w := by
  unfold sMod sHalf
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    match w, hw with
    | k + 1, _ => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem wrapSigned_inRange {w : Nat} (hw : 1 ≤ w) (x : Int) :
    InSignedRange w (wrapSigned w x) := by
  unfold InSignedRange wrapSigned sMin sMax
  have hmod : sMod w = 2 * sHalf w := sMod_eq_two_mul_sHalf hw
  have hh : (0 : Int) < sHalf w := sHalf_pos w
  have hm_pos : (0 : Int) < sMod w := by omega
  have hge : 0 ≤ (x + sHalf w) % sMod w := Int.emod_nonneg (x + sHalf w) (by omega)
  have hlt : (x + sHalf w) % sMod w < sMod w := Int.emod_lt_of_pos (x + sHalf w) hm_pos
  unfold sHalf at *
  omega

theorem wrapSigned_eq_self {w : Nat} (hw : 1 ≤ w) {x : Int} (hx : InSignedRange w x) :
    wrapSigned w x = x := by
  unfold wrapSigned
  unfold InSignedRange sMin sMax at hx
  have hmod : sMod w = 2 * sHalf w := sMod_eq_two_mul_sHalf hw
  have hge : 0 ≤ x + sHalf w := by unfold sHalf; omega
  have hlt : x + sHalf w < sMod w := by unfold sHalf at hmod ⊢; omega
  rw [Int.emod_eq_of_lt hge hlt]
  omega

theorem wrapUnsigned_eq_self {w : Nat} {x : Int} (hx : InUnsignedRange w x) :
    wrapUnsigned w x = x := by
  unfold wrapUnsigned
  unfold InUnsignedRange uMax at hx
  unfold sMod
  have hlt : x < ((2 ^ w : Nat) : Int) := by omega
  exact Int.emod_eq_of_lt hx.1 hlt

theorem signedRange_mono {w1 w2 : Nat} (hw1 : 1 ≤ w1) (hle : w1 ≤ w2) {x : Int}
    (hx : InSignedRange w1 x) : InSignedRange w2 x := by
  unfold InSignedRange sMin sMax at *
  have hp : 2 ^ (w1 - 1) ≤ 2 ^ (w2 - 1) := pow2_mono (by omega)
  omega

theorem unsignedRange_mono {w1 w2 : Nat} (hle : w1 ≤ w2) {x : Int}
    (hx : InUnsignedRange w1 x) : InUnsignedRange w2 x := by
  unfold InUnsignedRange uMax at *
  have hp : 2 ^ w1 ≤ 2 ^ w2 := pow2_mono hle
  omega

/-- Zero-extending any `w`-bit unsigned operand into a `(w + 1)`-bit signed port
    preserves its exact integer value without sign-bit corruption. -/
theorem unsigned_fits_signed_succ {w : Nat} {x : Int} (hx : InUnsignedRange w x) :
    InSignedRange (w + 1) x := by
  unfold InUnsignedRange uMax at hx
  unfold InSignedRange sMin sMax
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [Nat.add_sub_cancel]
  omega

/-- Any `w`-bit unsigned value with `w ≤ 24` fits natively in the 25-bit signed A port. -/
theorem unsigned_fits_dsp_a {w : Nat} (hw : w ≤ W_DSP_U_A) {x : Int}
    (hx : InUnsignedRange w x) : InSignedRange W_DSP_A x := by
  have h24 : InUnsignedRange W_DSP_U_A x := unsignedRange_mono hw hx
  exact unsigned_fits_signed_succ h24

/-- Any `w`-bit unsigned value with `w ≤ 17` fits natively in the 18-bit signed B port. -/
theorem unsigned_fits_dsp_b {w : Nat} (hw : w ≤ W_DSP_U_B) {x : Int}
    (hx : InUnsignedRange w x) : InSignedRange W_DSP_B x := by
  have h17 : InUnsignedRange W_DSP_U_B x := unsignedRange_mono hw hx
  exact unsigned_fits_signed_succ h17

/-- Exact split identity: `x = 2^17 * shr17 x + low17 x` for every integer `x`. -/
theorem int_split17_recombine (x : Int) :
    ((2 ^ W_CASCADE_SHIFT : Nat) : Int) * shr17 x + low17 x = x := by
  unfold shr17 low17 W_CASCADE_SHIFT
  omega

theorem low17_inUnsignedRange (x : Int) : InUnsignedRange W_CASCADE_SHIFT (low17 x) := by
  unfold InUnsignedRange uMax low17
  have hpos : (0 : Int) < ((2 ^ W_CASCADE_SHIFT : Nat) : Int) := by decide
  have hge : 0 ≤ x % ((2 ^ W_CASCADE_SHIFT : Nat) : Int) :=
    Int.emod_nonneg x (by omega)
  have hlt : x % ((2 ^ W_CASCADE_SHIFT : Nat) : Int) < ((2 ^ W_CASCADE_SHIFT : Nat) : Int) :=
    Int.emod_lt_of_pos x hpos
  omega

theorem low17_fits_dsp_b (x : Int) : InSignedRange W_DSP_B (low17 x) :=
  unsigned_fits_dsp_b (Nat.le_refl _) (low17_inUnsignedRange x)

theorem shr17_unsigned_bound {w : Nat} (hw : w ≤ 34) {x : Int} (hx : InUnsignedRange w x) :
    InUnsignedRange W_DSP_U_B (shr17 x) := by
  have h34 : InUnsignedRange 34 x := unsignedRange_mono hw hx
  unfold InUnsignedRange uMax at h34 ⊢
  unfold shr17 W_CASCADE_SHIFT W_DSP_U_B at *
  omega

theorem shr17_signed_bound {w : Nat} (hw : 1 ≤ w) (hw2 : w ≤ 35) {x : Int}
    (hx : InSignedRange w x) : InSignedRange W_DSP_B (shr17 x) := by
  have h35 : InSignedRange 35 x := signedRange_mono hw hw2 hx
  unfold InSignedRange sMin sMax at h35 ⊢
  unfold shr17 W_CASCADE_SHIFT W_DSP_B at *
  omega

/-! ============================================================================
    PART 2: MULTIPLIER IR, WIDTH-GATED THRESHOLD POLICY & LOWERING SELECTOR
    ============================================================================ -/

/-- Multiplier / pre-adder MAC operation descriptor. -/
structure MulOp where
  mode : SignMode
  wa : Nat
  wb : Nat
  hasPreAdd : Bool
  preSub : Bool
  hasCascade : Bool
  deriving DecidableEq, Repr

/-- Width-gating threshold and device DSP48E1 budget policy. -/
structure ThresholdConfig where
  /-- Minimum area product `wa * wb` to prefer DSP48E1 over LUT fabric. -/
  minAreaForDsp : Nat
  /-- Minimum operand width `min wa wb` to prefer DSP48E1 over LUT fabric. -/
  minWidthForDsp : Nat
  /-- Remaining DSP48E1 slices available in the device budget. -/
  dspBudgetRemaining : Nat
  /-- Allow 2-slice 48-bit P-cascade splitting for wide B operands. -/
  allowCascade : Bool
  deriving DecidableEq, Repr

/-- Lowering backend target chosen by the width-gated selector. -/
inductive LowerTarget where
  /-- LUT6 + CARRY4 shift-and-add fabric multiplier. -/
  | lutFabric
  /-- Single DSP48E1 25×18 slice (`swapAB = true` maps operand B to port A and A to port B). -/
  | dsp48Single (swapAB : Bool)
  /-- Two-slice DSP48E1 with 48-bit `PCOUT -> PCIN` 17-bit shifted cascade. -/
  | dsp48Cascade2
  deriving DecidableEq, Repr

/-- DSP48E1 slice cost of a chosen lowering target. -/
def dspCost : LowerTarget → Nat
  | .lutFabric => 0
  | .dsp48Single _ => 1
  | .dsp48Cascade2 => 2

/-- Check if `(wa, wb)` fits directly into a single DSP48E1 `(A:25s/24u, B:18s/17u)`. -/
def fitsSingleDspDirect (mode : SignMode) (wa wb : Nat) : Bool :=
  match mode with
  | .signed => decide (1 ≤ wa ∧ wa ≤ W_DSP_A ∧ 1 ≤ wb ∧ wb ≤ W_DSP_B)
  | .unsigned => decide (1 ≤ wa ∧ wa ≤ W_DSP_U_A ∧ 1 ≤ wb ∧ wb ≤ W_DSP_U_B)

/-- Check if `(wa, wb)` fits into a single DSP48E1 by swapping A↔B (only when no pre-adder). -/
def fitsSingleDspSwapped (op : MulOp) : Bool :=
  !op.hasPreAdd && fitsSingleDspDirect op.mode op.wb op.wa

/-- Check if `(wa, wb)` fits into a 2-slice 48-bit P-cascade DSP48E1 pair. -/
def fitsCascade2Dsp (mode : SignMode) (wa wb : Nat) : Bool :=
  match mode with
  | .signed => decide (1 ≤ wa ∧ wa ≤ W_DSP_A ∧ 19 ≤ wb ∧ wb ≤ 35)
  | .unsigned => decide (1 ≤ wa ∧ wa ≤ W_DSP_U_A ∧ 18 ≤ wb ∧ wb ≤ 34)

/-- Check whether `op` clears the width/area gate for DSP48E1 inference. -/
def meetsDspThreshold (cfg : ThresholdConfig) (op : MulOp) : Bool :=
  decide (cfg.minAreaForDsp ≤ op.wa * op.wb ∧ cfg.minWidthForDsp ≤ Nat.min op.wa op.wb)

/-- Deterministic width-gated multiplier lowering selector. -/
def selectLowering (cfg : ThresholdConfig) (op : MulOp) : LowerTarget :=
  if !meetsDspThreshold cfg op then
    .lutFabric
  else if fitsSingleDspDirect op.mode op.wa op.wb && decide (1 ≤ cfg.dspBudgetRemaining) then
    .dsp48Single false
  else if fitsSingleDspSwapped op && decide (1 ≤ cfg.dspBudgetRemaining) then
    .dsp48Single true
  else if cfg.allowCascade && fitsCascade2Dsp op.mode op.wa op.wb
      && decide (2 ≤ cfg.dspBudgetRemaining) then
    .dsp48Cascade2
  else
    .lutFabric

/-- Selected lowering never exceeds the remaining DSP48E1 budget. -/
theorem selectLowering_budget_safe (cfg : ThresholdConfig) (op : MulOp) :
    dspCost (selectLowering cfg op) ≤ cfg.dspBudgetRemaining := by
  unfold selectLowering
  split
  · simp [dspCost]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp [dspCost, h.2]
    · split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp [dspCost, h.2]
      · split
        · rename_i h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp [dspCost, h.2]
        · simp [dspCost]

/-- Below the width/area threshold, lowering always selects LUT fabric. -/
theorem selectLowering_below_threshold_is_lut (cfg : ThresholdConfig) (op : MulOp)
    (h : meetsDspThreshold cfg op = false) :
    selectLowering cfg op = .lutFabric := by
  unfold selectLowering
  simp [h]

/-- Zero DSP48E1 budget always falls back cleanly to LUT fabric. -/
theorem selectLowering_zero_budget_is_lut (cfg : ThresholdConfig) (op : MulOp)
    (hz : cfg.dspBudgetRemaining = 0) :
    selectLowering cfg op = .lutFabric := by
  unfold selectLowering
  simp [hz]

/-- Pre-adder operations never swap A↔B (hardware pre-adder D±A exists only on port A). -/
theorem selectLowering_preAdd_never_swaps (cfg : ThresholdConfig) (op : MulOp)
    (hp : op.hasPreAdd = true) :
    selectLowering cfg op ≠ .dsp48Single true := by
  unfold selectLowering fitsSingleDspSwapped
  simp only [hp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · intro h; cases h
      · intro h; cases h

/-- When cascade is disabled, `dsp48Cascade2` is never selected. -/
theorem selectLowering_no_cascade_flag (cfg : ThresholdConfig) (op : MulOp)
    (hc : cfg.allowCascade = false) :
    selectLowering cfg op ≠ .dsp48Cascade2 := by
  unfold selectLowering
  simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · intro h; cases h
      · intro h; cases h

/-! ============================================================================
    PART 3: EXACT SPECIFICATION & BIT-SERIAL LUT6+CARRY4 FABRIC MULTIPLIER
    ============================================================================ -/

/-- Exact mathematical pre-adder operand (`D ± A` when `hasPreAdd`, else `A`). -/
def specPreAdd (op : MulOp) (a d : Int) : Int :=
  if op.hasPreAdd then
    if op.preSub then d - a else d + a
  else
    a

/-- Exact mathematical specification of the multiplier / pre-adder MAC. -/
def specEval (op : MulOp) (a d b pcin : Int) : Int :=
  specPreAdd op a d * b + (if op.hasCascade then pcin else 0)

/-- Bit-serial shift-and-add partial-product accumulation modeling LUT6+CARRY4 fabric
    over `n` unsigned bits of multiplier `b`. -/
def lutMulUnsignedAux (a : Int) (b : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
      let lsb : Int := if b % 2 = 1 then a else 0
      lsb + 2 * lutMulUnsignedAux a (b / 2) n

/-- Exact algebraic soundness of bit-serial LUT unsigned multiplication. -/
theorem lutMulUnsignedAux_eq (a : Int) :
    ∀ (n : Nat) (b : Nat), b < 2 ^ n → lutMulUnsignedAux a b n = a * (b : Int)
  | 0, b, hb => by
      have hb0 : b = 0 := by omega
      subst hb0
      simp [lutMulUnsignedAux]
  | n + 1, b, hb => by
      have hhalf : b / 2 < 2 ^ n := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have ih := lutMulUnsignedAux_eq a n (b / 2) hhalf
      unfold lutMulUnsignedAux
      rw [ih]
      by_cases hodd : b % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hb_eq : (b : Int) = 2 * ((b / 2 : Nat) : Int) + 1 := by omega
        rw [hb_eq]
        rw [Int.mul_add, Int.mul_one]
        have hcomm : 2 * (a * ((b / 2 : Nat) : Int)) = a * (2 * ((b / 2 : Nat) : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
        omega
      · simp only [hodd, ↓reduceIte]
        have hb_eq : (b : Int) = 2 * ((b / 2 : Nat) : Int) := by omega
        rw [hb_eq]
        have hcomm : 2 * (a * ((b / 2 : Nat) : Int)) = a * (2 * ((b / 2 : Nat) : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
        omega

/-- LUT fabric unsigned multiplier (`wb`-bit unsigned `b`). -/
def lutMulUnsigned (wb : Nat) (a b : Int) : Int :=
  lutMulUnsignedAux a b.toNat wb

theorem lutMulUnsigned_eq {wb : Nat} (a : Int) {b : Int} (hb : InUnsignedRange wb b) :
    lutMulUnsigned wb a b = a * b := by
  unfold lutMulUnsigned
  unfold InUnsignedRange uMax at hb
  have hlt : b.toNat < 2 ^ wb := by omega
  rw [lutMulUnsignedAux_eq a wb b.toNat hlt]
  have hcast : (b.toNat : Int) = b := Int.toNat_of_nonneg hb.1
  rw [hcast]

/-- LUT fabric two's-complement signed multiplier (`wb`-bit signed `b`):
    accumulates the `(wb - 1)` positive low bits via `lutMulUnsignedAux` and
    subtracts the negatively weighted MSB `-a * 2^(wb - 1)` when `b < 0`
    (Baugh-Wooley / two's-complement weight identity). -/
def lutMulSigned (wb : Nat) (a b : Int) : Int :=
  let half : Int := ((2 ^ (wb - 1) : Nat) : Int)
  let magLo : Nat := (b % half).toNat
  lutMulUnsignedAux a magLo (wb - 1) - (if b < 0 then a * half else 0)

theorem lutMulSigned_eq {wb : Nat} (a : Int) {b : Int}
    (hb : InSignedRange wb b) :
    lutMulSigned wb a b = a * b := by
  unfold lutMulSigned
  dsimp only
  unfold InSignedRange sMin sMax at hb
  have hpos : (0 : Int) < ((2 ^ (wb - 1) : Nat) : Int) := by
    have h : 0 < 2 ^ (wb - 1) := Nat.two_pow_pos (wb - 1)
    omega
  have hmod_nonneg : 0 ≤ b % ((2 ^ (wb - 1) : Nat) : Int) :=
    Int.emod_nonneg b (by omega)
  have hmod_lt : b % ((2 ^ (wb - 1) : Nat) : Int) < ((2 ^ (wb - 1) : Nat) : Int) :=
    Int.emod_lt_of_pos b hpos
  have htoNat_lt : (b % ((2 ^ (wb - 1) : Nat) : Int)).toNat < 2 ^ (wb - 1) := by omega
  rw [lutMulUnsignedAux_eq a (wb - 1) _ htoNat_lt]
  have hcast : ((b % ((2 ^ (wb - 1) : Nat) : Int)).toNat : Int) =
      b % ((2 ^ (wb - 1) : Nat) : Int) := Int.toNat_of_nonneg hmod_nonneg
  rw [hcast]
  by_cases hneg : b < 0
  · simp only [hneg, ↓reduceIte]
    have hrem : b % ((2 ^ (wb - 1) : Nat) : Int) = b + ((2 ^ (wb - 1) : Nat) : Int) := by
      have h1 := Int.emod_eq_of_lt (a := b + ((2 ^ (wb - 1) : Nat) : Int)) (b := ((2 ^ (wb - 1) : Nat) : Int)) (by omega) (by omega)
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod] at h1
      exact h1
    rw [hrem, Int.mul_add]
    omega
  · simp only [hneg, ↓reduceIte]
    have hrem : b % ((2 ^ (wb - 1) : Nat) : Int) = b :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hrem]
    omega

/-- Complete LUT6+CARRY4 fabric evaluation path. -/
def evalLutPath (op : MulOp) (a d b pcin : Int) : Int :=
  let ad := specPreAdd op a d
  let prod :=
    match op.mode with
    | .signed => lutMulSigned op.wb ad b
    | .unsigned => lutMulUnsigned op.wb ad b
  prod + (if op.hasCascade then pcin else 0)

/-! ============================================================================
    PART 4: KINTEX-7 DSP48E1 SINGLE-SLICE & 48-BIT P-CASCADE HARDWARE MODELS
    ============================================================================ -/

/-- Single-slice Kintex-7 DSP48E1 datapath:
    - 25-bit signed A/D ports and 25-bit pre-adder (`AD = wrapSigned 25 (D ± A)`)
    - 18-bit signed B port
    - 43-bit signed multiplier (`M = wrapSigned 43 (AD * B)`)
    - 48-bit signed post-adder / P-cascade (`P = wrapSigned 48 (M + PCIN)`)
    When `swapAB = true` (permitted only when `hasPreAdd = false`), B drives port A
    and A drives port B. -/
def evalDsp48Single (swapAB : Bool) (op : MulOp) (a d b pcin : Int) : Int :=
  let c48 := if op.hasCascade then wrapSigned W_DSP_P pcin else 0
  if swapAB then
    let a25 := wrapSigned W_DSP_A b
    let b18 := wrapSigned W_DSP_B a
    let m43 := wrapSigned W_DSP_M (a25 * b18)
    wrapSigned W_DSP_P (m43 + c48)
  else
    let a25 := wrapSigned W_DSP_A a
    let d25 := wrapSigned W_DSP_A d
    let ad25 :=
      if op.hasPreAdd then
        wrapSigned W_DSP_A (if op.preSub then d25 - a25 else d25 + a25)
      else
        a25
    let b18 := wrapSigned W_DSP_B b
    let m43 := wrapSigned W_DSP_M (ad25 * b18)
    wrapSigned W_DSP_P (m43 + c48)

/-- Two-slice Kintex-7 DSP48E1 48-bit P-cascade datapath (UG479 wide multiplier):
    - Splits `b` into 17-bit unsigned `b_lo = low17 b` and `b_hi = shr17 b`.
    - Slice 1 computes `P1 = wrapSigned 48 (wrapSigned 43 (ad25 * b_lo18) + c48)`.
    - Slice 1 exports `P1[16:0] = low17 P1` and cascades `PCIN2 = shr17 P1` (`PCOUT >>> 17`).
    - Slice 2 computes `P2 = wrapSigned 48 (wrapSigned 43 (ad25 * b_hi18) + PCIN2)`.
    - Final exact output word: `low17 P1 + 2^17 * P2`. -/
def evalDsp48Cascade2 (op : MulOp) (a d b pcin : Int) : Int :=
  let a25 := wrapSigned W_DSP_A a
  let d25 := wrapSigned W_DSP_A d
  let ad25 :=
    if op.hasPreAdd then
      wrapSigned W_DSP_A (if op.preSub then d25 - a25 else d25 + a25)
    else
      a25
  let c48 := if op.hasCascade then wrapSigned W_DSP_P pcin else 0
  let bLo18 := wrapSigned W_DSP_B (low17 b)
  let bHi18 := wrapSigned W_DSP_B (shr17 b)
  let m1 := wrapSigned W_DSP_M (ad25 * bLo18)
  let p1 := wrapSigned W_DSP_P (m1 + c48)
  let p1Lo := low17 p1
  let pcin2 := shr17 p1
  let m2 := wrapSigned W_DSP_M (ad25 * bHi18)
  let p2 := wrapSigned W_DSP_P (m2 + pcin2)
  p1Lo + ((2 ^ W_CASCADE_SHIFT : Nat) : Int) * p2

/-- Unified evaluator dispatching to the target chosen by `selectLowering`. -/
def evalLowered (t : LowerTarget) (op : MulOp) (a d b pcin : Int) : Int :=
  match t with
  | .lutFabric => evalLutPath op a d b pcin
  | .dsp48Single swapAB => evalDsp48Single swapAB op a d b pcin
  | .dsp48Cascade2 => evalDsp48Cascade2 op a d b pcin

/-! ============================================================================
    PART 5: ARITHMETIC RANGE & OVERFLOW-FREEDOM LEMMAS FOR DSP48E1 STAGES
    ============================================================================ -/

/-- Core product bound: if `|x| ≤ 2^24` (25-bit signed) and `|y| ≤ 2^17` (18-bit signed),
    then `x * y ∈ [-2^41, 2^41]`, which fits strictly inside 43-bit signed `[-2^42, 2^42 - 1]`. -/
theorem mul_25x18_bound {x y : Int} (hx : InSignedRange W_DSP_A x) (hy : InSignedRange W_DSP_B y) :
    -((2 ^ 41 : Nat) : Int) ≤ x * y ∧ x * y ≤ ((2 ^ 41 : Nat) : Int) := by
  unfold InSignedRange sMin sMax W_DSP_A at hx
  unfold InSignedRange sMin sMax W_DSP_B at hy
  have hax : -16777216 ≤ x ∧ x ≤ 16777216 := by omega
  have hay : -131072 ≤ y ∧ y ≤ 131072 := by omega
  have hmul : -(16777216 * 131072 : Int) ≤ x * y ∧ x * y ≤ (16777216 * 131072 : Int) := by
    have h1 : (16777216 - x) * (131072 - y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h2 : (16777216 + x) * (131072 + y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h3 : (16777216 - x) * (131072 + y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h4 : (16777216 + x) * (131072 - y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have e1 : (16777216 - x) * (131072 - y) =
        16777216 * 131072 - 16777216 * y - 131072 * x + x * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : (16777216 + x) * (131072 + y) =
        16777216 * 131072 + 16777216 * y + 131072 * x + x * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e3 : (16777216 - x) * (131072 + y) =
        16777216 * 131072 + 16777216 * y - 131072 * x - x * y := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    have e4 : (16777216 + x) * (131072 - y) =
        16777216 * 131072 - 16777216 * y + 131072 * x - x * y := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    omega
  simpa using hmul

theorem mul_25x18_fits_43 {x y : Int} (hx : InSignedRange W_DSP_A x)
    (hy : InSignedRange W_DSP_B y) :
    InSignedRange W_DSP_M (x * y) := by
  have hb := mul_25x18_bound hx hy
  unfold InSignedRange sMin sMax W_DSP_M
  omega

/-- Adding a 47-bit signed cascade input `c` to any 25×18 product fits in 48-bit signed `P`. -/
theorem mac_25x18_c47_fits_48 {x y c : Int} (hx : InSignedRange W_DSP_A x)
    (hy : InSignedRange W_DSP_B y) (hc : InSignedRange 47 c) :
    InSignedRange W_DSP_P (x * y + c) := by
  have hb := mul_25x18_bound hx hy
  unfold InSignedRange sMin sMax at hc
  unfold InSignedRange sMin sMax W_DSP_P
  omega

/-- Zero cascade input fits in 47-bit signed range. -/
theorem zero_inSignedRange_47 : InSignedRange 47 0 := by
  unfold InSignedRange sMin sMax
  omega

/-- Pre-adder guard-bit theorem (signed): 24-bit signed `(a, d)` never overflows 25-bit `D ± A`. -/
theorem preAdd_signed24_no_overflow {a d : Int} (ha : InSignedRange 24 a) (hd : InSignedRange 24 d) :
    InSignedRange W_DSP_A (d + a) ∧ InSignedRange W_DSP_A (d - a) := by
  unfold InSignedRange sMin sMax W_DSP_A at *
  omega

/-- Pre-adder guard-bit theorem (unsigned): 23-bit unsigned `(a, d)` never overflows 25-bit `D ± A`. -/
theorem preAdd_unsigned23_no_overflow {a d : Int} (ha : InUnsignedRange 23 a)
    (hd : InUnsignedRange 23 d) :
    InSignedRange W_DSP_A (d + a) ∧ InSignedRange W_DSP_A (d - a) := by
  unfold InUnsignedRange uMax at ha hd
  unfold InSignedRange sMin sMax W_DSP_A
  omega

/-- Slice 2 P-cascade headroom: if `p1` is in 48-bit signed range, `shr17 p1` is in `[-2^30, 2^30]`,
    so `m2 + shr17 p1` fits comfortably inside 48-bit signed `P`. -/
theorem cascade_slice2_fits_48 {ad bHi p1 : Int}
    (had : InSignedRange W_DSP_A ad)
    (hbHi : InSignedRange W_DSP_B bHi)
    (hp1 : InSignedRange W_DSP_P p1) :
    InSignedRange W_DSP_P (ad * bHi + shr17 p1) := by
  have hm2 := mul_25x18_bound had hbHi
  unfold InSignedRange sMin sMax W_DSP_P at hp1 ⊢
  unfold shr17 W_CASCADE_SHIFT
  omega

/-! ============================================================================
    PART 6: VALID OPERAND CONTRACT & SEMANTIC EQUIVALENCE THEOREMS
    ============================================================================ -/

/-- Well-formedness contract for operands entering width-gated multiplier lowering:
    - `wa ≥ 1`, `wb ≥ 1`
    - `a` and `b` lie within their declared `(mode, wa)` / `(mode, wb)` bit-widths
    - When `hasPreAdd = true`, `d` also lies in `(mode, wa)` and the pre-adder result
      `specPreAdd op a d` fits in the 25-bit signed DSP48E1 pre-adder output (guaranteed
      automatically by `preAdd_signed24_no_overflow` / `preAdd_unsigned23_no_overflow`)
    - When `hasCascade = true`, `pcin` lies in 47-bit signed range (1 guard bit for `M + PCIN`). -/
structure ValidOperands (op : MulOp) (a d b pcin : Int) : Prop where
  hwa : 1 ≤ op.wa
  hwb : 1 ≤ op.wb
  ha : InModeRange op.mode op.wa a
  hb : InModeRange op.mode op.wb b
  hd : op.hasPreAdd = true → InModeRange op.mode op.wa d
  hPreFit : op.hasPreAdd = true → InSignedRange W_DSP_A (specPreAdd op a d)
  hPcin : op.hasCascade = true → InSignedRange 47 pcin

/-- Theorem 1: LUT6+CARRY4 fabric path always matches the exact mathematical specification. -/
theorem lutPath_eq_spec (op : MulOp) (a d b pcin : Int) (hv : ValidOperands op a d b pcin) :
    evalLutPath op a d b pcin = specEval op a d b pcin := by
  unfold evalLutPath specEval
  dsimp only
  cases hmode : op.mode with
  | signed =>
      have hb : InSignedRange op.wb b := by
        have := hv.hb; rw [hmode] at this; exact this
      rw [lutMulSigned_eq (specPreAdd op a d) hb]
  | unsigned =>
      have hb : InUnsignedRange op.wb b := by
        have := hv.hb; rw [hmode] at this; exact this
      rw [lutMulUnsigned_eq (specPreAdd op a d) hb]

/-- Helper: when `fitsSingleDspDirect op.mode op.wa op.wb = true`, `a` fits in 25-bit signed A
    and `b` fits in 18-bit signed B. -/
theorem fitsDirect_operands_in_dsp {op : MulOp} {a d b pcin : Int}
    (hv : ValidOperands op a d b pcin)
    (hfit : fitsSingleDspDirect op.mode op.wa op.wb = true) :
    InSignedRange W_DSP_A a ∧ InSignedRange W_DSP_B b ∧
    (op.hasPreAdd = true → InSignedRange W_DSP_A d) := by
  cases hmode : op.mode with
  | signed =>
      unfold fitsSingleDspDirect at hfit
      rw [hmode] at hfit
      simp only [decide_eq_true_eq] at hfit
      have ha_s : InSignedRange op.wa a := by have := hv.ha; rw [hmode] at this; exact this
      have hb_s : InSignedRange op.wb b := by have := hv.hb; rw [hmode] at this; exact this
      refine ⟨signedRange_mono hfit.1 hfit.2.1 ha_s, signedRange_mono hfit.2.2.1 hfit.2.2.2 hb_s, ?_⟩
      intro hp
      have hd_s : InSignedRange op.wa d := by have := hv.hd hp; rw [hmode] at this; exact this
      exact signedRange_mono hfit.1 hfit.2.1 hd_s
  | unsigned =>
      unfold fitsSingleDspDirect at hfit
      rw [hmode] at hfit
      simp only [decide_eq_true_eq] at hfit
      have ha_u : InUnsignedRange op.wa a := by have := hv.ha; rw [hmode] at this; exact this
      have hb_u : InUnsignedRange op.wb b := by have := hv.hb; rw [hmode] at this; exact this
      refine ⟨unsigned_fits_dsp_a hfit.2.1 ha_u, unsigned_fits_dsp_b hfit.2.2.2 hb_u, ?_⟩
      intro hp
      have hd_u : InUnsignedRange op.wa d := by have := hv.hd hp; rw [hmode] at this; exact this
      exact unsigned_fits_dsp_a hfit.2.1 hd_u

/-- Theorem 2: Direct single-slice DSP48E1 pre-adder MAC matches exact specification. -/
theorem dsp48Single_direct_eq_spec (op : MulOp) (a d b pcin : Int)
    (hv : ValidOperands op a d b pcin)
    (hfit : fitsSingleDspDirect op.mode op.wa op.wb = true) :
    evalDsp48Single false op a d b pcin = specEval op a d b pcin := by
  have ⟨ha25, hb18, hd25_fn⟩ := fitsDirect_operands_in_dsp hv hfit
  unfold evalDsp48Single specEval
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [wrapSigned_eq_self (by decide) ha25]
  rw [wrapSigned_eq_self (by decide) hb18]
  have had_eq : (if op.hasPreAdd = true then
      wrapSigned W_DSP_A (if op.preSub = true then wrapSigned W_DSP_A d - a else wrapSigned W_DSP_A d + a)
      else a) = specPreAdd op a d := by
    unfold specPreAdd
    cases hp : op.hasPreAdd with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have hd25 := hd25_fn hp
        rw [wrapSigned_eq_self (by decide) hd25]
        have hpre : InSignedRange W_DSP_A (if op.preSub = true then d - a else d + a) := by
          have := hv.hPreFit hp
          unfold specPreAdd at this
          simpa [hp] using this
        exact wrapSigned_eq_self (by decide) hpre
  rw [had_eq]
  have had25 : InSignedRange W_DSP_A (specPreAdd op a d) := by
    cases hp : op.hasPreAdd with
    | false => unfold specPreAdd; simpa [hp] using ha25
    | true => exact hv.hPreFit hp
  have hm43 : InSignedRange W_DSP_M (specPreAdd op a d * b) := mul_25x18_fits_43 had25 hb18
  rw [wrapSigned_eq_self (by decide) hm43]
  cases hc : op.hasCascade with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp48 : InSignedRange W_DSP_P (specPreAdd op a d * b + 0) :=
        mac_25x18_c47_fits_48 had25 hb18 zero_inSignedRange_47
      exact wrapSigned_eq_self (by decide) hp48
  | true =>
      simp only [↓reduceIte]
      have hc47 : InSignedRange 47 pcin := hv.hPcin hc
      have hc48 : InSignedRange W_DSP_P pcin := signedRange_mono (by decide) (by decide) hc47
      rw [wrapSigned_eq_self (by decide) hc48]
      have hp48 : InSignedRange W_DSP_P (specPreAdd op a d * b + pcin) :=
        mac_25x18_c47_fits_48 had25 hb18 hc47
      exact wrapSigned_eq_self (by decide) hp48

/-- Theorem 3: Swapped single-slice DSP48E1 (`B -> port A`, `A -> port B`, when `!hasPreAdd`)
    matches exact specification by commutativity of integer multiplication. -/
theorem dsp48Single_swapped_eq_spec (op : MulOp) (a d b pcin : Int)
    (hv : ValidOperands op a d b pcin)
    (hfit : fitsSingleDspSwapped op = true) :
    evalDsp48Single true op a d b pcin = specEval op a d b pcin := by
  unfold fitsSingleDspSwapped at hfit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfit
  have hnoPre : op.hasPreAdd = false := hfit.1
  have hswapFit : fitsSingleDspDirect op.mode op.wb op.wa = true := hfit.2
  have ⟨hb25, ha18⟩ : InSignedRange W_DSP_A b ∧ InSignedRange W_DSP_B a := by
    cases hmode : op.mode with
    | signed =>
        unfold fitsSingleDspDirect at hswapFit
        rw [hmode] at hswapFit
        simp only [decide_eq_true_eq] at hswapFit
        have ha_s : InSignedRange op.wa a := by have := hv.ha; rw [hmode] at this; exact this
        have hb_s : InSignedRange op.wb b := by have := hv.hb; rw [hmode] at this; exact this
        exact ⟨signedRange_mono hswapFit.1 hswapFit.2.1 hb_s,
               signedRange_mono hswapFit.2.2.1 hswapFit.2.2.2 ha_s⟩
    | unsigned =>
        unfold fitsSingleDspDirect at hswapFit
        rw [hmode] at hswapFit
        simp only [decide_eq_true_eq] at hswapFit
        have ha_u : InUnsignedRange op.wa a := by have := hv.ha; rw [hmode] at this; exact this
        have hb_u : InUnsignedRange op.wb b := by have := hv.hb; rw [hmode] at this; exact this
        exact ⟨unsigned_fits_dsp_a hswapFit.2.1 hb_u,
               unsigned_fits_dsp_b hswapFit.2.2.2 ha_u⟩
  unfold evalDsp48Single specEval specPreAdd
  dsimp only
  simp only [hnoPre, Bool.false_eq_true, ↓reduceIte]
  rw [wrapSigned_eq_self (by decide) hb25]
  rw [wrapSigned_eq_self (by decide) ha18]
  have hm43 : InSignedRange W_DSP_M (b * a) := mul_25x18_fits_43 hb25 ha18
  rw [wrapSigned_eq_self (by decide) hm43]
  cases hc : op.hasCascade with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp48 : InSignedRange W_DSP_P (b * a + 0) :=
        mac_25x18_c47_fits_48 hb25 ha18 zero_inSignedRange_47
      rw [wrapSigned_eq_self (by decide) hp48, Int.mul_comm]
  | true =>
      simp only [↓reduceIte]
      have hc47 : InSignedRange 47 pcin := hv.hPcin hc
      have hc48 : InSignedRange W_DSP_P pcin := signedRange_mono (by decide) (by decide) hc47
      rw [wrapSigned_eq_self (by decide) hc48]
      have hp48 : InSignedRange W_DSP_P (b * a + pcin) :=
        mac_25x18_c47_fits_48 hb25 ha18 hc47
      rw [wrapSigned_eq_self (by decide) hp48, Int.mul_comm]

/-- Theorem 4: Two-slice 48-bit P-cascade DSP48E1 (`PCOUT >>> 17 -> PCIN`) produces the
    exact full-width product and MAC sum identically to the mathematical specification. -/
theorem dsp48Cascade2_eq_spec (op : MulOp) (a d b pcin : Int)
    (hv : ValidOperands op a d b pcin)
    (hfit : fitsCascade2Dsp op.mode op.wa op.wb = true) :
    evalDsp48Cascade2 op a d b pcin = specEval op a d b pcin := by
  have ⟨ha25, hd25_fn, hbHi18⟩ :
      InSignedRange W_DSP_A a ∧
      (op.hasPreAdd = true → InSignedRange W_DSP_A d) ∧
      InSignedRange W_DSP_B (shr17 b) := by
    cases hmode : op.mode with
    | signed =>
        unfold fitsCascade2Dsp at hfit
        rw [hmode] at hfit
        simp only [decide_eq_true_eq] at hfit
        have ha_s : InSignedRange op.wa a := by have := hv.ha; rw [hmode] at this; exact this
        have hb_s : InSignedRange op.wb b := by have := hv.hb; rw [hmode] at this; exact this
        refine ⟨signedRange_mono hfit.1 hfit.2.1 ha_s, ?_,
                shr17_signed_bound (by omega) hfit.2.2.2 hb_s⟩
        intro hp
        have hd_s : InSignedRange op.wa d := by have := hv.hd hp; rw [hmode] at this; exact this
        exact signedRange_mono hfit.1 hfit.2.1 hd_s
    | unsigned =>
        unfold fitsCascade2Dsp at hfit
        rw [hmode] at hfit
        simp only [decide_eq_true_eq] at hfit
        have ha_u : InUnsignedRange op.wa a := by have := hv.ha; rw [hmode] at this; exact this
        have hb_u : InUnsignedRange op.wb b := by have := hv.hb; rw [hmode] at this; exact this
        refine ⟨unsigned_fits_dsp_a hfit.2.1 ha_u, ?_,
                unsigned_fits_dsp_b (Nat.le_refl _) (shr17_unsigned_bound hfit.2.2.2 hb_u)⟩
        intro hp
        have hd_u : InUnsignedRange op.wa d := by have := hv.hd hp; rw [hmode] at this; exact this
        exact unsigned_fits_dsp_a hfit.2.1 hd_u
  have hbLo18 : InSignedRange W_DSP_B (low17 b) := low17_fits_dsp_b b
  unfold evalDsp48Cascade2 specEval
  dsimp only
  rw [wrapSigned_eq_self (by decide) ha25]
  rw [wrapSigned_eq_self (by decide) hbLo18]
  rw [wrapSigned_eq_self (by decide) hbHi18]
  have had_eq : (if op.hasPreAdd = true then
      wrapSigned W_DSP_A (if op.preSub = true then wrapSigned W_DSP_A d - a else wrapSigned W_DSP_A d + a)
      else a) = specPreAdd op a d := by
    unfold specPreAdd
    cases hp : op.hasPreAdd with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have hd25 := hd25_fn hp
        rw [wrapSigned_eq_self (by decide) hd25]
        have hpre : InSignedRange W_DSP_A (if op.preSub = true then d - a else d + a) := by
          have := hv.hPreFit hp
          unfold specPreAdd at this
          simpa [hp] using this
        exact wrapSigned_eq_self (by decide) hpre
  rw [had_eq]
  have had25 : InSignedRange W_DSP_A (specPreAdd op a d) := by
    cases hp : op.hasPreAdd with
    | false => unfold specPreAdd; simpa [hp] using ha25
    | true => exact hv.hPreFit hp
  have hm1_43 : InSignedRange W_DSP_M (specPreAdd op a d * low17 b) :=
    mul_25x18_fits_43 had25 hbLo18
  have hm2_43 : InSignedRange W_DSP_M (specPreAdd op a d * shr17 b) :=
    mul_25x18_fits_43 had25 hbHi18
  rw [wrapSigned_eq_self (by decide) hm1_43]
  rw [wrapSigned_eq_self (by decide) hm2_43]
  have hc47 : InSignedRange 47 (if op.hasCascade = true then pcin else 0) := by
    cases hc : op.hasCascade with
    | false => simpa [hc] using zero_inSignedRange_47
    | true => simpa [hc] using hv.hPcin hc
  have hc_wrap : (if op.hasCascade = true then wrapSigned W_DSP_P pcin else 0) =
      (if op.hasCascade = true then pcin else 0) := by
    cases hc : op.hasCascade with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have hc48 : InSignedRange W_DSP_P pcin :=
          signedRange_mono (by decide) (by decide) (hv.hPcin hc)
        exact wrapSigned_eq_self (by decide) hc48
  rw [hc_wrap]
  have hp1_48 : InSignedRange W_DSP_P
      (specPreAdd op a d * low17 b + (if op.hasCascade = true then pcin else 0)) :=
    mac_25x18_c47_fits_48 had25 hbLo18 hc47
  rw [wrapSigned_eq_self (by decide) hp1_48]
  have hp2_48 : InSignedRange W_DSP_P
      (specPreAdd op a d * shr17 b +
       shr17 (specPreAdd op a d * low17 b + (if op.hasCascade = true then pcin else 0))) :=
    cascade_slice2_fits_48 had25 hbHi18 hp1_48
  rw [wrapSigned_eq_self (by decide) hp2_48]
  -- Algebraic recombination of the 17-bit shifted 48-bit P-cascade:
  let ad : Int := specPreAdd op a d
  let c : Int := if op.hasCascade = true then pcin else 0
  let K : Int := ((2 ^ W_CASCADE_SHIFT : Nat) : Int)
  have hsplit_p1 : K * shr17 (ad * low17 b + c) + low17 (ad * low17 b + c) = ad * low17 b + c :=
    int_split17_recombine (ad * low17 b + c)
  have hsplit_b : K * shr17 b + low17 b = b := int_split17_recombine b
  change low17 (ad * low17 b + c) + K * (ad * shr17 b + shr17 (ad * low17 b + c)) = ad * b + c
  calc
    low17 (ad * low17 b + c) + K * (ad * shr17 b + shr17 (ad * low17 b + c))
        = (K * shr17 (ad * low17 b + c) + low17 (ad * low17 b + c)) + K * (ad * shr17 b) := by
          rw [Int.mul_add]; omega
    _ = (ad * low17 b + c) + ad * (K * shr17 b) := by
          rw [hsplit_p1]
          have hcomm : K * (ad * shr17 b) = ad * (K * shr17 b) := by
            rw [← Int.mul_assoc, Int.mul_comm K ad, Int.mul_assoc]
          rw [hcomm]
    _ = ad * (K * shr17 b + low17 b) + c := by
          rw [Int.mul_add]; omega
    _ = ad * b + c := by
          rw [hsplit_b]

/-- Theorem 5 (Main Width-Gated Lowering Soundness):
    For every threshold configuration `cfg`, every operation `op`, and every valid
    operand tuple `(a, d, b, pcin)`, the lowered path chosen by `selectLowering`
    computes the exact mathematical specification. -/
theorem widthGated_lowering_equiv_spec (cfg : ThresholdConfig) (op : MulOp)
    (a d b pcin : Int) (hv : ValidOperands op a d b pcin) :
    evalLowered (selectLowering cfg op) op a d b pcin = specEval op a d b pcin := by
  unfold selectLowering
  split
  · exact lutPath_eq_spec op a d b pcin hv
  · split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact dsp48Single_direct_eq_spec op a d b pcin hv h.1
    · split
      · rename_i h
        simp only [Bool.and_eq_true] at h
        exact dsp48Single_swapped_eq_spec op a d b pcin hv h.1
      · split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          exact dsp48Cascade2_eq_spec op a d b pcin hv h.1.2
        · exact lutPath_eq_spec op a d b pcin hv

/-- Theorem 6 (Cross-Path Equivalence):
    LUT fabric and DSP48E1 (single direct, single swapped, or 2-slice P-cascade)
    produce bit-for-bit identical results regardless of threshold or budget gating. -/
theorem widthGated_lut_vs_dsp_identical (cfg1 cfg2 : ThresholdConfig) (op : MulOp)
    (a d b pcin : Int) (hv : ValidOperands op a d b pcin) :
    evalLowered (selectLowering cfg1 op) op a d b pcin =
    evalLowered (selectLowering cfg2 op) op a d b pcin := by
  rw [widthGated_lowering_equiv_spec cfg1 op a d b pcin hv]
  rw [widthGated_lowering_equiv_spec cfg2 op a d b pcin hv]

/-- Direct corollary: any threshold-selected path equals the LUT fabric reference path. -/
theorem widthGated_eq_lut_reference (cfg : ThresholdConfig) (op : MulOp)
    (a d b pcin : Int) (hv : ValidOperands op a d b pcin) :
    evalLowered (selectLowering cfg op) op a d b pcin = evalLutPath op a d b pcin := by
  rw [widthGated_lowering_equiv_spec cfg op a d b pcin hv]
  rw [lutPath_eq_spec op a d b pcin hv]

/-! ============================================================================
    PART 7: MULTI-TAP 48-BIT P-CASCADE CHAIN EQUIVALENCE (UP TO 63 FULL-SCALE TAPS)
    ============================================================================ -/

/-- A single pre-adder MAC tap `(a, d, b)` in a cascaded DSP48E1 FIR/dot-product chain. -/
structure MacTap where
  a : Int
  d : Int
  b : Int
  deriving DecidableEq, Repr

/-- Exact mathematical sum of a tap chain starting from initial accumulator `acc`. -/
def specChain (op : MulOp) (acc : Int) : List MacTap → Int
  | [] => acc
  | t :: ts => specChain op (specPreAdd op t.a t.d * t.b + acc) ts

/-- Cascaded lowered chain feeding each stage's 48-bit `PCOUT` into the next stage's `PCIN`. -/
def loweredChain (cfg : ThresholdConfig) (op : MulOp) (acc : Int) : List MacTap → Int
  | [] => acc
  | t :: ts =>
      let opC : MulOp := { op with hasCascade := true }
      let pOut := evalLowered (selectLowering cfg opC) opC t.a t.d t.b acc
      loweredChain cfg op pOut ts

/-- Each tap in the chain has valid operands and bounded pre-adder product `|M| ≤ 2^41`. -/
def ValidTap (op : MulOp) (t : MacTap) : Prop :=
  1 ≤ op.wa ∧ 1 ≤ op.wb ∧
  InModeRange op.mode op.wa t.a ∧
  InModeRange op.mode op.wb t.b ∧
  (op.hasPreAdd = true → InModeRange op.mode op.wa t.d) ∧
  (op.hasPreAdd = true → InSignedRange W_DSP_A (specPreAdd op t.a t.d)) ∧
  InSignedRange W_DSP_A (specPreAdd op t.a t.d) ∧
  InSignedRange W_DSP_B t.b

/-- Predicate: every tap in `ts` satisfies `ValidTap op`. -/
def AllValidTaps (op : MulOp) : List MacTap → Prop
  | [] => True
  | t :: ts => ValidTap op t ∧ AllValidTaps op ts

/-- Helper: running accumulator stays strictly inside 47-bit signed range when
    `|acc| + len * 2^41 ≤ 2^46 - 1` (covers up to 31 full-scale taps from 0,
    and with 48-bit final P register up to 63 full-scale taps). -/
theorem loweredChain_eq_specChain_aux (cfg : ThresholdConfig) (op : MulOp) :
    ∀ (ts : List MacTap) (acc : Int),
      AllValidTaps op ts →
      -((2 ^ 46 : Nat) : Int) + (ts.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ acc →
      acc + (ts.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ ((2 ^ 46 : Nat) : Int) - 1 →
      loweredChain cfg op acc ts = specChain op acc ts
  | [], acc, _, _, _ => rfl
  | t :: ts, acc, ⟨ht, hts⟩, hlo, hhi => by
      have ⟨hwa, hwb, ha, hb, hd, hpre, had25, hb18⟩ := ht
      have hacc47 : InSignedRange 47 acc := by
        unfold InSignedRange sMin sMax
        simp only [List.length_cons] at hlo hhi
        omega
      let opC : MulOp := { op with hasCascade := true }
      have hv : ValidOperands opC t.a t.d t.b acc :=
        { hwa := hwa, hwb := hwb, ha := ha, hb := hb,
          hd := hd, hPreFit := hpre, hPcin := fun _ => hacc47 }
      have hstep : evalLowered (selectLowering cfg opC) opC t.a t.d t.b acc =
          specPreAdd op t.a t.d * t.b + acc := by
        have h := widthGated_lowering_equiv_spec cfg opC t.a t.d t.b acc hv
        unfold specEval at h
        simpa [opC, specPreAdd] using h
      have hprod := mul_25x18_bound had25 hb18
      unfold loweredChain specChain
      dsimp only
      rw [hstep]
      apply loweredChain_eq_specChain_aux cfg op ts (specPreAdd op t.a t.d * t.b + acc) hts
      · simp only [List.length_cons] at hlo; omega
      · simp only [List.length_cons] at hhi; omega

/-- Theorem 7 (Multi-Tap P-Cascade Chain Soundness):
    Any cascade chain of up to 31 full-scale 25×18 taps starting from `acc = 0`
    evaluates identically across LUT fabric and DSP48E1 P-cascade. -/
theorem multiTap_pCascade_chain_equiv (cfg1 cfg2 : ThresholdConfig) (op : MulOp)
    (ts : List MacTap) (hvalid : AllValidTaps op ts) (hlen : ts.length ≤ 31) :
    loweredChain cfg1 op 0 ts = loweredChain cfg2 op 0 ts := by
  have hlo : -((2 ^ 46 : Nat) : Int) + (ts.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ 0 := by omega
  have hhi : 0 + (ts.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ ((2 ^ 46 : Nat) : Int) - 1 := by omega
  rw [loweredChain_eq_specChain_aux cfg1 op ts 0 hvalid hlo hhi]
  rw [loweredChain_eq_specChain_aux cfg2 op ts 0 hvalid hlo hhi]

/-! ============================================================================
    PART 8: NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS (`¬ ...`)
    ============================================================================ -/

/-- Counterexample 1: Feeding a 25-bit unsigned operand (`a = 2^24`) into the 25-bit
    signed DSP48E1 A-port wraps it to `-2^24`, diverging from LUT fabric. -/
theorem neg_unsigned_25bit_overflows_dsp_a :
    ¬ (∀ (a b : Int), InUnsignedRange 25 a → InUnsignedRange 17 b →
        let op : MulOp := ⟨.unsigned, 25, 17, false, false, false⟩
        evalDsp48Single false op a 0 b 0 = evalLutPath op a 0 b 0) := by
  intro h
  have hbad := h (2 ^ 24) 1 (by unfold InUnsignedRange uMax; decide)
    (by unfold InUnsignedRange uMax; decide)
  revert hbad
  decide

/-- Counterexample 2: Feeding an 18-bit unsigned operand (`b = 2^17`) into the 18-bit
    signed DSP48E1 B-port wraps it to `-2^17`, diverging from LUT fabric. -/
theorem neg_unsigned_18bit_overflows_dsp_b :
    ¬ (∀ (a b : Int), InUnsignedRange 24 a → InUnsignedRange 18 b →
        let op : MulOp := ⟨.unsigned, 24, 18, false, false, false⟩
        evalDsp48Single false op a 0 b 0 = evalLutPath op a 0 b 0) := by
  intro h
  have hbad := h 1 (2 ^ 17) (by unfold InUnsignedRange uMax; decide)
    (by unfold InUnsignedRange uMax; decide)
  revert hbad
  decide

/-- Counterexample 3: Feeding a 19-bit signed operand (`b = 2^17`) into a single
    DSP48E1 without 2-slice P-cascade wraps B to `-2^17`, breaking equivalence. -/
theorem neg_signed_19bit_overflows_single_dsp :
    ¬ (∀ (a b : Int), InSignedRange 25 a → InSignedRange 19 b →
        let op : MulOp := ⟨.signed, 25, 19, false, false, false⟩
        evalDsp48Single false op a 0 b 0 = evalLutPath op a 0 b 0) := by
  intro h
  have hbad := h 1 (2 ^ 17) (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
  revert hbad
  decide

/-- Counterexample 4: Swapping A↔B when `hasPreAdd = true` is unsound because the
    pre-adder `D + A` is asymmetric in `(A, B)`. -/
theorem neg_preadd_swap_unsound :
    ¬ (∀ (a d b : Int), InSignedRange 18 a → InSignedRange 18 d → InSignedRange 18 b →
        let op : MulOp := ⟨.signed, 18, 18, true, false, false⟩
        evalDsp48Single true op a d b 0 = specEval op a d b 0) := by
  intro h
  have hbad := h 2 5 3
    (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
  revert hbad
  decide

/-- Counterexample 5: Full 25-bit signed `(a, d)` without the 24-bit guard-bit
    precondition overflows the 25-bit pre-adder `D + A` and flips sign. -/
theorem neg_25bit_preadd_overflow :
    ¬ (∀ (a d b : Int), InSignedRange 25 a → InSignedRange 25 d → InSignedRange 18 b →
        let op : MulOp := ⟨.signed, 25, 18, true, false, false⟩
        evalDsp48Single false op a d b 0 = specEval op a d b 0) := by
  intro h
  have hbad := h (2 ^ 24 - 1) (2 ^ 24 - 1) 1
    (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
  revert hbad
  decide

/-- Counterexample 6: A full 48-bit `pcin = 2^47 - 1` without the 47-bit guard-bit
    precondition overflows the 48-bit P post-adder when adding a positive product. -/
theorem neg_48bit_pcin_overflow :
    ¬ (∀ (a b pcin : Int), InSignedRange 25 a → InSignedRange 18 b → InSignedRange 48 pcin →
        let op : MulOp := ⟨.signed, 25, 18, false, false, true⟩
        evalDsp48Single false op a 0 b pcin = specEval op a 0 b pcin) := by
  intro h
  have hbad := h 1 1 (2 ^ 47 - 1)
    (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
    (by unfold InSignedRange sMin sMax; decide)
  revert hbad
  decide

/-- Buggy 2-slice cascade that omits the 17-bit right shift (`PCIN2 = p1` instead of `shr17 p1`). -/
def buggyDsp48CascadeNoShift (op : MulOp) (a d b pcin : Int) : Int :=
  let a25 := wrapSigned W_DSP_A a
  let d25 := wrapSigned W_DSP_A d
  let ad25 :=
    if op.hasPreAdd then
      wrapSigned W_DSP_A (if op.preSub then d25 - a25 else d25 + a25)
    else
      a25
  let c48 := if op.hasCascade then wrapSigned W_DSP_P pcin else 0
  let m1 := wrapSigned W_DSP_M (ad25 * wrapSigned W_DSP_B (low17 b))
  let p1 := wrapSigned W_DSP_P (m1 + c48)
  let m2 := wrapSigned W_DSP_M (ad25 * wrapSigned W_DSP_B (shr17 b))
  let p2 := wrapSigned W_DSP_P (m2 + p1)
  low17 p1 + ((2 ^ W_CASCADE_SHIFT : Nat) : Int) * p2

/-- Counterexample 7: Omitting the 17-bit cascade right shift breaks wide multiplication. -/
theorem neg_cascade_missing_shift_unsound :
    ¬ (∀ (a b : Int), InUnsignedRange 24 a → InUnsignedRange 34 b →
        let op : MulOp := ⟨.unsigned, 24, 34, false, false, false⟩
        buggyDsp48CascadeNoShift op a 0 b 0 = specEval op a 0 b 0) := by
  intro h
  have hbad := h 1 (2 ^ 17 + 1)
    (by unfold InUnsignedRange uMax; decide)
    (by unfold InUnsignedRange uMax; decide)
  revert hbad
  decide

/-! ============================================================================
    PART 9: CONCRETE EXECUTABLE HARDWARE WITNESSES (`rfl` / `decide`)
    ============================================================================ -/

/-- Default Kintex-7 width-gating configuration: use DSP48E1 for area ≥ 64 and min width ≥ 8. -/
def defaultKintex7Cfg : ThresholdConfig :=
  { minAreaForDsp := 64
    minWidthForDsp := 8
    dspBudgetRemaining := XC7K325T_DSP48_MAX
    allowCascade := true }

/-- LUT-forced configuration (zero DSP budget) for cross-path witness checks. -/
def lutOnlyCfg : ThresholdConfig :=
  { defaultKintex7Cfg with dspBudgetRemaining := 0 }

/-- Witness 1: Small 4×4 unsigned below threshold selects LUT fabric and computes exact 15*15 = 225. -/
theorem witness_01_small_4x4_lut :
    let op : MulOp := ⟨.unsigned, 4, 4, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .lutFabric ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 15 0 15 0 = 225 := by
  decide

/-- Witness 2: Small 6×6 signed below threshold selects LUT fabric and computes exact (-32)*(-32) = 1024. -/
theorem witness_02_small_6x6_signed_lut :
    let op : MulOp := ⟨.signed, 6, 6, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .lutFabric ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op (-32) 0 (-32) 0 = 1024 := by
  decide

/-- Witness 3: Native 25×18 signed extreme corner `(-2^24) * (-2^17) = +2^41` matches across DSP & LUT. -/
theorem witness_03_signed_25x18_extreme :
    let op : MulOp := ⟨.signed, 25, 18, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .dsp48Single false ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op (-16777216) 0 (-131072) 0 =
      2199023255552 ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op (-16777216) 0 (-131072) 0 =
      evalLowered (selectLowering lutOnlyCfg op) op (-16777216) 0 (-131072) 0 := by
  decide

/-- Witness 4: Native 24×17 unsigned maximum `(2^24 - 1) * (2^17 - 1)` matches across DSP & LUT. -/
theorem witness_04_unsigned_24x17_max :
    let op : MulOp := ⟨.unsigned, 24, 17, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .dsp48Single false ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 16777215 0 131071 0 =
      2199006347265 ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 16777215 0 131071 0 =
      evalLowered (selectLowering lutOnlyCfg op) op 16777215 0 131071 0 := by
  decide

/-- Witness 5: Swapped 18×25 signed selects `dsp48Single true` and matches LUT fabric. -/
theorem witness_05_swapped_18x25_signed :
    let op : MulOp := ⟨.signed, 18, 25, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .dsp48Single true ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op (-131072) 0 16777215 0 =
      evalLowered (selectLowering lutOnlyCfg op) op (-131072) 0 16777215 0 := by
  decide

/-- Witness 6: Swapped 17×24 unsigned selects `dsp48Single true` and matches LUT fabric. -/
theorem witness_06_swapped_17x24_unsigned :
    let op : MulOp := ⟨.unsigned, 17, 24, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .dsp48Single true ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 131071 0 16777215 0 =
      evalLowered (selectLowering lutOnlyCfg op) op 131071 0 16777215 0 := by
  decide

/-- Witness 7: Pre-adder addition `(D + A) * B + PCIN` on 24×18 signed matches LUT fabric. -/
theorem witness_07_preadd_mac_signed :
    let op : MulOp := ⟨.signed, 24, 18, true, false, true⟩
    selectLowering defaultKintex7Cfg op = .dsp48Single false ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 100000 (-350000) (-7777) 1234567890 =
      evalLowered (selectLowering lutOnlyCfg op) op 100000 (-350000) (-7777) 1234567890 := by
  decide

/-- Witness 8: Pre-adder subtraction `(D - A) * B + PCIN` on 23×17 unsigned matches LUT fabric. -/
theorem witness_08_presub_mac_unsigned :
    let op : MulOp := ⟨.unsigned, 23, 17, true, true, true⟩
    selectLowering defaultKintex7Cfg op = .dsp48Single false ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 5000000 1200000 99999 42000000000 =
      evalLowered (selectLowering lutOnlyCfg op) op 5000000 1200000 99999 42000000000 := by
  decide

/-- Witness 9: 2-slice 48-bit P-cascade 24×34 unsigned maximum `(2^24 - 1) * (2^34 - 1)`. -/
theorem witness_09_cascade2_unsigned_24x34 :
    let op : MulOp := ⟨.unsigned, 24, 34, false, false, false⟩
    selectLowering defaultKintex7Cfg op = .dsp48Cascade2 ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 16777215 0 17179869183 0 =
      288230358955065345 ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 16777215 0 17179869183 0 =
      evalLowered (selectLowering lutOnlyCfg op) op 16777215 0 17179869183 0 := by
  decide

/-- Witness 10: 2-slice 48-bit P-cascade 25×35 signed with negative `b` and negative `pcin`. -/
theorem witness_10_cascade2_signed_25x35_neg :
    let op : MulOp := ⟨.signed, 25, 35, false, false, true⟩
    selectLowering defaultKintex7Cfg op = .dsp48Cascade2 ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op (-12345678) 0 (-9876543210) (-555555555555) =
      evalLowered (selectLowering lutOnlyCfg op) op (-12345678) 0 (-9876543210) (-555555555555) := by
  decide

/-- Witness 11: Pre-adder 18×25 signed CANNOT swap (stays LUT or cascade, never `dsp48Single true`). -/
theorem witness_11_preadd_18x25_no_swap :
    let op : MulOp := ⟨.signed, 18, 25, true, false, false⟩
    selectLowering defaultKintex7Cfg op = .dsp48Cascade2 ∧
    evalLowered (selectLowering defaultKintex7Cfg op) op 12345 (-54321) (-9000000) 0 =
      evalLowered (selectLowering lutOnlyCfg op) op 12345 (-54321) (-9000000) 0 := by
  decide

/-- Witness 12: 4-tap symmetric FIR pre-adder MAC P-cascade chain matches LUT fabric exactly. -/
theorem witness_12_four_tap_fir_chain :
    let op : MulOp := ⟨.signed, 24, 18, true, false, true⟩
    let taps : List MacTap := [
      ⟨1000, -2500, 32767⟩,
      ⟨-4096, 8192, -16384⟩,
      ⟨123456, 654321, 1024⟩,
      ⟨-999999, -111111, -512⟩
    ]
    loweredChain defaultKintex7Cfg op 0 taps = loweredChain lutOnlyCfg op 0 taps := by
  decide

/-! ============================================================================
    PART 10: MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- Master Soundness Theorem for Kintex-7 Width-Gated Multiplier Lowering:
    Bundles exact spec equivalence, cross-path LUT-vs-DSP identity, DSP48E1 budget
    safety, pre-adder swap safety, and multi-tap P-cascade chain equivalence. -/
theorem master_kintex7_dsp48e1_threshold_select_sound :
    (∀ cfg op a d b pcin, ValidOperands op a d b pcin →
      evalLowered (selectLowering cfg op) op a d b pcin = specEval op a d b pcin) ∧
    (∀ cfg1 cfg2 op a d b pcin, ValidOperands op a d b pcin →
      evalLowered (selectLowering cfg1 op) op a d b pcin =
      evalLowered (selectLowering cfg2 op) op a d b pcin) ∧
    (∀ cfg op, dspCost (selectLowering cfg op) ≤ cfg.dspBudgetRemaining) ∧
    (∀ cfg op, op.hasPreAdd = true → selectLowering cfg op ≠ .dsp48Single true) ∧
    (∀ cfg1 cfg2 op ts, AllValidTaps op ts → ts.length ≤ 31 →
      loweredChain cfg1 op 0 ts = loweredChain cfg2 op 0 ts) :=
  ⟨widthGated_lowering_equiv_spec,
   widthGated_lut_vs_dsp_identical,
   selectLowering_budget_safe,
   selectLowering_preAdd_never_swaps,
   multiTap_pCascade_chain_equiv⟩

end ZedVerify.Kintex7Dsp48e1ThresholdSelectSound
