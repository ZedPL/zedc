/-
  Wave 87 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w87_lean_06_fpga_lut6_fasm`)
  Repository: ZedPL/zedc
  Module: verify/lean/OpenXc7Lut6Carry4FasmBitMapSound.lean

  OpenXC7 Kintex-7 LUT6 INIT-64 Truth-Table & CARRY4 Ripple-Chain FASM
  Feature-to-Bitstream Mapping Soundness:
  Formalizes and machine-proves the complete semantics and bitstream lowering
  soundness for Xilinx 7-Series (Kintex-7) SLICEL LUT6 / fracturable LUT6_2
  primitives, cascaded CARRY4 fast ripple-carry chains, and OpenXC7 / Project
  X-Ray FASM feature-to-CRAM frame-bit mapping:

    1. 6-Input LUT6 & 5-Input LUT5 Addressing Algebra (`Lut6In`, `Lut5In`):
         - Exact Xilinx UG474 LSB-first pin indexing (`I0` weight 1 .. `I5` weight 32).
         - Complete proved bijections `toIndex`/`ofIndex` on `Fin 64` and `Fin 32`.
         - Truth-table synthesis `synthLut6`, evaluation `evalLut6`, completeness,
           uniqueness, and extensionality on `BitVec 64`.
    2. Fracturable LUT6_2 (O5/O6) & Physical Pin-Swapping (`Perm6`):
         - Exact Shannon decomposition splitting `INIT[63:0]` into `INIT[31:0]`
           (`I5 = false`) and `INIT[63:32]` (`I5 = true`).
         - Simultaneous dual-output `O5`/`O6` packing (`packLut6_2`) and LUT5
           replication (`dupLut5`) independence of `I5`.
         - Group-action soundness for arbitrary `I0..I5` pin permutations
           (`evalLut6_permuteInit64_sound`, `permuteInit64_id`, `permuteInit64_comp`).
    3. Kintex-7 CARRY4 Fast Carry-Chain Semantics (`Carry4In`, `evalCarry4`):
         - Exact UG474 MUXCY (`CO[k] = if S[k] then C[k] else DI[k]`) and
           XORCY (`O[k] = S[k] ⊕ C[k]`) equations with `PRECYINIT` (`CIN`/`CYINIT`).
         - 4-bit ripple-carry addition (`carry4_add4_sound`, both `DI = A` and
           `DI = A ∧ B` encodings) and two's-complement subtraction (`carry4_sub4_sound`).
         - Arbitrary-width `n`-slice vertical cascade (`4*n`-bit ripple adder,
           `carry4Chain_add_sound`) and slice-boundary composition (`carry4Chain_compose`).
    4. End-to-End Physical SLICEL Integration (`SliceLConfig`, `evalSliceL`):
         - Connects all 4 BELs (`ALUT`, `BLUT`, `CLUT`, `DLUT`) in fracturable
           `LUT6_2` mode (`O5 → DI`, `O6 → S`, `I5 = true`) to the slice's `CARRY4`.
         - Proves `sliceL_adder_end_to_end_sound`: full physical SLICEL evaluation
           computes exact 4-bit binary addition with carry-out.
    5. OpenXC7 / Project X-Ray FASM Feature-to-CRAM Frame Mapping (`SegbitsDb`):
         - Canonical FASM feature AST (`FasmFeature`), physical `(frame, bit)`
           coordinates (`BitCoord`), active-high/active-low polarity tags, and
           collision-free Kintex-7 CLB frame bounds (`SegbitsDbValid`).
         - Concrete provably valid Kintex-7 `CLBLL_L` SLICEL database (`kintex7SliceLDb`).
         - Lossless round-trip (`fasm_sliceL_roundtrip`), single-bit frame isolation
           (`fasm_frame_isolation`), FASM line-order independence (`fasm_order_independence`),
           and end-to-end semantic preservation from SLICEL config through FASM and
           CRAM frames to hardware LUT6 + CARRY4 execution.
    6. Five Concrete Negative-Control Refutation Theorems:
         - `neg_lut6_msb_lsb_swap_unsound`
         - `neg_lut6_2_i5_low_corrupts_o6`
         - `neg_carry4_drop_cascade_cin_unsound`
         - `neg_segbits_collision_corrupts_lut_init`
         - `neg_missing_active_low_polarity_unsound`

  Zero Mathlib. Zero `sorry`, `axiom`, `admit`, `unsafe`, `implemented_by`, or
  `native_decide`. Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.OpenXc7Lut6Carry4FasmBitMapSound

/-! ## Section 1: Core Bit, BitVec Synthesis, & Pin-Index Primitives -/

/-- Convert a Boolean logic level to `{0, 1}`. -/
def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

@[simp] theorem boolToNat_false : boolToNat false = 0 := rfl
@[simp] theorem boolToNat_true : boolToNat true = 1 := rfl

theorem boolToNat_le_one (b : Bool) : boolToNat b ≤ 1 := by
  cases b <;> decide

theorem boolToNat_lt_two (b : Bool) : boolToNat b < 2 := by
  cases b <;> decide

/-- Extract bit `k` (0-indexed from LSB) of a natural number. -/
def natBit (n k : Nat) : Bool :=
  (n / (2 ^ k)) % 2 == 1

@[simp] theorem natBit_zero (k : Nat) : natBit 0 k = false := by
  simp [natBit]

/-- Exact arithmetic identity linking `boolToNat (natBit n k)` to `(n / 2^k) % 2`. -/
theorem boolToNat_natBit (n k : Nat) :
    boolToNat (natBit n k) = (n / (2 ^ k)) % 2 := by
  unfold natBit boolToNat
  have hlt : (n / (2 ^ k)) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / (2 ^ k)) % 2 with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m' => omega

/-- Helper: `natBit` of an explicit 5-bit binary weighted sum. -/
theorem natBit_sum5 (b0 b1 b2 b3 b4 : Bool) :
    let v := boolToNat b0 + 2 * boolToNat b1 + 4 * boolToNat b2 +
             8 * boolToNat b3 + 16 * boolToNat b4
    natBit v 0 = b0 ∧ natBit v 1 = b1 ∧ natBit v 2 = b2 ∧
    natBit v 3 = b3 ∧ natBit v 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Helper: `natBit` of an explicit 6-bit binary weighted sum. -/
theorem natBit_sum6 (b0 b1 b2 b3 b4 b5 : Bool) :
    let v := boolToNat b0 + 2 * boolToNat b1 + 4 * boolToNat b2 +
             8 * boolToNat b3 + 16 * boolToNat b4 + 32 * boolToNat b5
    natBit v 0 = b0 ∧ natBit v 1 = b1 ∧ natBit v 2 = b2 ∧
    natBit v 3 = b3 ∧ natBit v 4 = b4 ∧ natBit v 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Helper: reconstructing a `n < 32` value from its 5 bits. -/
theorem nat_reconstruct5 (n : Nat) (hn : n < 32) :
    boolToNat (natBit n 0) + 2 * boolToNat (natBit n 1) +
    4 * boolToNat (natBit n 2) + 8 * boolToNat (natBit n 3) +
    16 * boolToNat (natBit n 4) = n := by
  simp only [boolToNat_natBit]
  omega

/-- Helper: reconstructing a `n < 64` value from its 6 bits. -/
theorem nat_reconstruct6 (n : Nat) (hn : n < 64) :
    boolToNat (natBit n 0) + 2 * boolToNat (natBit n 1) +
    4 * boolToNat (natBit n 2) + 8 * boolToNat (natBit n 3) +
    16 * boolToNat (natBit n 4) + 32 * boolToNat (natBit n 5) = n := by
  simp only [boolToNat_natBit]
  omega

/-- Construct a `BitVec n` from a bit-index function `Fin n → Bool` (LSB-first). -/
def bitVecOfFn : (n : Nat) → (Fin n → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f =>
    BitVec.concat (bitVecOfFn n (fun i => f ⟨i.val + 1, by omega⟩)) (f ⟨0, by omega⟩)

/-- Exact bit-readout law for `bitVecOfFn`. -/
theorem getLsbD_bitVecOfFn (n : Nat) (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f ⟨i, hi⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [bitVecOfFn]
    cases i with
    | zero =>
      simp
    | succ j =>
      simp only [BitVec.getLsbD_concat, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun idx => f ⟨idx.val + 1, by omega⟩) j (by omega)

/-- 5-input vector `(I0, I1, I2, I3, I4)` for a Kintex-7 LUT5 / LUT6_2 lower half. -/
structure Lut5In where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  i3 : Bool
  i4 : Bool
  deriving DecidableEq, Repr

/-- 6-input vector `(I0, I1, I2, I3, I4, I5)` for a Kintex-7 LUT6 primitive. -/
structure Lut6In where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  i3 : Bool
  i4 : Bool
  i5 : Bool
  deriving DecidableEq, Repr

/-- Combine a 5-input LUT5 vector with the `I5` select pin into a 6-input LUT6 vector. -/
def Lut5In.withI5 (x : Lut5In) (i5 : Bool) : Lut6In :=
  { i0 := x.i0, i1 := x.i1, i2 := x.i2, i3 := x.i3, i4 := x.i4, i5 := i5 }

/-- Project the lower 5 pins `(I0..I4)` from a 6-input LUT6 vector. -/
def Lut6In.low5 (x : Lut6In) : Lut5In :=
  { i0 := x.i0, i1 := x.i1, i2 := x.i2, i3 := x.i3, i4 := x.i4 }

@[simp] theorem Lut5In.low5_withI5 (x : Lut5In) (i5 : Bool) :
    (x.withI5 i5).low5 = x := rfl

@[simp] theorem Lut6In.withI5_low5 (x : Lut6In) :
    x.low5.withI5 x.i5 = x := rfl

/-- Exact Xilinx UG474 LSB-first truth-table address for a 5-input LUT5 (`0..31`). -/
def Lut5In.toIndex (x : Lut5In) : Fin 32 :=
  ⟨boolToNat x.i0 + 2 * boolToNat x.i1 + 4 * boolToNat x.i2 +
   8 * boolToNat x.i3 + 16 * boolToNat x.i4, by
    have h0 := boolToNat_le_one x.i0
    have h1 := boolToNat_le_one x.i1
    have h2 := boolToNat_le_one x.i2
    have h3 := boolToNat_le_one x.i3
    have h4 := boolToNat_le_one x.i4
    omega⟩

/-- Decode a `Fin 32` LUT5 INIT bit index back to its 5-pin input assignment. -/
def Lut5In.ofIndex (idx : Fin 32) : Lut5In :=
  { i0 := natBit idx.val 0
    i1 := natBit idx.val 1
    i2 := natBit idx.val 2
    i3 := natBit idx.val 3
    i4 := natBit idx.val 4 }

theorem Lut5In.toIndex_ofIndex (idx : Fin 32) :
    (Lut5In.ofIndex idx).toIndex = idx := by
  apply Fin.ext
  exact nat_reconstruct5 idx.val idx.isLt

theorem Lut5In.ofIndex_toIndex (x : Lut5In) :
    Lut5In.ofIndex x.toIndex = x := by
  rcases x with ⟨b0, b1, b2, b3, b4⟩
  have h := natBit_sum5 b0 b1 b2 b3 b4
  simp only [Lut5In.ofIndex, Lut5In.toIndex]
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  simp [h0, h1, h2, h3, h4]

theorem Lut5In.toIndex_injective {x y : Lut5In} (h : x.toIndex = y.toIndex) : x = y := by
  have h1 := congrArg Lut5In.ofIndex h
  simpa [Lut5In.ofIndex_toIndex] using h1

/-- Exact Xilinx UG474 LSB-first truth-table address for a 6-input LUT6 (`0..63`). -/
def Lut6In.toIndex (x : Lut6In) : Fin 64 :=
  ⟨boolToNat x.i0 + 2 * boolToNat x.i1 + 4 * boolToNat x.i2 +
   8 * boolToNat x.i3 + 16 * boolToNat x.i4 + 32 * boolToNat x.i5, by
    have h0 := boolToNat_le_one x.i0
    have h1 := boolToNat_le_one x.i1
    have h2 := boolToNat_le_one x.i2
    have h3 := boolToNat_le_one x.i3
    have h4 := boolToNat_le_one x.i4
    have h5 := boolToNat_le_one x.i5
    omega⟩

/-- Decode a `Fin 64` LUT6 INIT bit index back to its 6-pin input assignment. -/
def Lut6In.ofIndex (idx : Fin 64) : Lut6In :=
  { i0 := natBit idx.val 0
    i1 := natBit idx.val 1
    i2 := natBit idx.val 2
    i3 := natBit idx.val 3
    i4 := natBit idx.val 4
    i5 := natBit idx.val 5 }

theorem Lut6In.toIndex_ofIndex (idx : Fin 64) :
    (Lut6In.ofIndex idx).toIndex = idx := by
  apply Fin.ext
  exact nat_reconstruct6 idx.val idx.isLt

theorem Lut6In.ofIndex_toIndex (x : Lut6In) :
    Lut6In.ofIndex x.toIndex = x := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5⟩
  have h := natBit_sum6 b0 b1 b2 b3 b4 b5
  simp only [Lut6In.ofIndex, Lut6In.toIndex]
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  simp [h0, h1, h2, h3, h4, h5]

theorem Lut6In.toIndex_injective {x y : Lut6In} (h : x.toIndex = y.toIndex) : x = y := by
  have h1 := congrArg Lut6In.ofIndex h
  simpa [Lut6In.ofIndex_toIndex] using h1

theorem Lut5In.toIndex_withI5_val (x : Lut5In) (i5 : Bool) :
    (x.withI5 i5).toIndex.val = x.toIndex.val + 32 * boolToNat i5 := by
  rfl

/-! ## Section 2: Kintex-7 LUT6 INIT-64, Fracturable LUT6_2, and Pin Permutation -/

/-- Evaluate a 5-input LUT5 given its `INIT[31:0]` bitvector and input vector. -/
def evalLut5 (init : BitVec 32) (x : Lut5In) : Bool :=
  init.getLsbD x.toIndex.val

/-- Synthesize the canonical `INIT[31:0]` bitvector for a 5-input Boolean function. -/
def synthLut5 (f : Lut5In → Bool) : BitVec 32 :=
  bitVecOfFn 32 (fun idx => f (Lut5In.ofIndex idx))

theorem evalLut5_synthLut5 (f : Lut5In → Bool) (x : Lut5In) :
    evalLut5 (synthLut5 f) x = f x := by
  unfold evalLut5 synthLut5
  rw [getLsbD_bitVecOfFn 32 _ x.toIndex.val x.toIndex.isLt]
  have h : (⟨x.toIndex.val, x.toIndex.isLt⟩ : Fin 32) = x.toIndex := rfl
  rw [h, Lut5In.ofIndex_toIndex]

theorem synthLut5_evalLut5 (init : BitVec 32) :
    synthLut5 (evalLut5 init) = init := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold synthLut5
  rw [getLsbD_bitVecOfFn 32 _ i hi]
  unfold evalLut5
  rw [Lut5In.toIndex_ofIndex]

/-- Evaluate a 6-input LUT6 given its `INIT[63:0]` bitvector and input vector. -/
def evalLut6 (init : BitVec 64) (x : Lut6In) : Bool :=
  init.getLsbD x.toIndex.val

/-- Synthesize the canonical `INIT[63:0]` bitvector for a 6-input Boolean function. -/
def synthLut6 (f : Lut6In → Bool) : BitVec 64 :=
  bitVecOfFn 64 (fun idx => f (Lut6In.ofIndex idx))

/-- Completeness: evaluating the synthesized `INIT[63:0]` reproduces `f` on all 64 inputs. -/
theorem evalLut6_synthLut6 (f : Lut6In → Bool) (x : Lut6In) :
    evalLut6 (synthLut6 f) x = f x := by
  unfold evalLut6 synthLut6
  rw [getLsbD_bitVecOfFn 64 _ x.toIndex.val x.toIndex.isLt]
  have h : (⟨x.toIndex.val, x.toIndex.isLt⟩ : Fin 64) = x.toIndex := rfl
  rw [h, Lut6In.ofIndex_toIndex]

/-- Uniqueness: re-synthesizing from `evalLut6 init` recovers `init` bit-for-bit. -/
theorem synthLut6_evalLut6 (init : BitVec 64) :
    synthLut6 (evalLut6 init) = init := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold synthLut6
  rw [getLsbD_bitVecOfFn 64 _ i hi]
  unfold evalLut6
  rw [Lut6In.toIndex_ofIndex]

/-- Extensionality: two `INIT[63:0]` tables are equal iff they agree on all 6-bit inputs. -/
theorem lut6_extensionality (init1 init2 : BitVec 64)
    (h : ∀ x : Lut6In, evalLut6 init1 x = evalLut6 init2 x) :
    init1 = init2 := by
  have h1 := synthLut6_evalLut6 init1
  have h2 := synthLut6_evalLut6 init2
  rw [← h1, ← h2]
  congr 1
  funext x
  exact h x

/-- Extract the lower 32 bits `INIT[31:0]` driving `O5` (and `O6` when `I5 = false`). -/
def lut6Low32 (init : BitVec 64) : BitVec 32 :=
  bitVecOfFn 32 (fun idx => init.getLsbD idx.val)

/-- Extract the upper 32 bits `INIT[63:32]` driving `O6` when `I5 = true`. -/
def lut6High32 (init : BitVec 64) : BitVec 32 :=
  bitVecOfFn 32 (fun idx => init.getLsbD (idx.val + 32))

/-- Pack two 5-input `INIT[31:0]` tables into a single fracturable `LUT6_2` `INIT[63:0]`. -/
def packLut6_2 (initO5 initO6 : BitVec 32) : BitVec 64 :=
  bitVecOfFn 64 (fun idx =>
    if idx.val < 32 then
      initO5.getLsbD idx.val
    else
      initO6.getLsbD (idx.val - 32))

/-- Replicate a 5-input `INIT[31:0]` into both halves of `INIT[63:0]` (making `I5` don't-care). -/
def dupLut5 (init5 : BitVec 32) : BitVec 64 :=
  packLut6_2 init5 init5

/-- Dual-output evaluation of a Kintex-7 fracturable `LUT6_2` primitive `(O5, O6)`. -/
def evalLut6_2 (init : BitVec 64) (x : Lut6In) : Bool × Bool :=
  (evalLut5 (lut6Low32 init) x.low5, evalLut6 init x)

theorem lut6Low32_packLut6_2 (lo hi : BitVec 32) :
    lut6Low32 (packLut6_2 lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  unfold lut6Low32 packLut6_2
  rw [getLsbD_bitVecOfFn 32 _ i hi_lt]
  rw [getLsbD_bitVecOfFn 64 _ i (by omega)]
  simp [hi_lt]

theorem lut6High32_packLut6_2 (lo hi : BitVec 32) :
    lut6High32 (packLut6_2 lo hi) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_lt
  unfold lut6High32 packLut6_2
  rw [getLsbD_bitVecOfFn 32 _ i hi_lt]
  rw [getLsbD_bitVecOfFn 64 _ (i + 32) (by omega)]
  have hnot : ¬ (i + 32 < 32) := by omega
  simp [hnot]

/-- Exact hardware Shannon decomposition of a Kintex-7 LUT6 along `I5`. -/
theorem lut6_shannon_decomp (init : BitVec 64) (x5 : Lut5In) (i5 : Bool) :
    evalLut6 init (x5.withI5 i5) =
      if i5 then evalLut5 (lut6High32 init) x5 else evalLut5 (lut6Low32 init) x5 := by
  cases i5
  · unfold evalLut6 evalLut5 lut6Low32
    rw [Lut5In.toIndex_withI5_val, getLsbD_bitVecOfFn 32 _ x5.toIndex.val x5.toIndex.isLt]
    simp
  · unfold evalLut6 evalLut5 lut6High32
    rw [Lut5In.toIndex_withI5_val, getLsbD_bitVecOfFn 32 _ x5.toIndex.val x5.toIndex.isLt]
    simp

/-- Fracturable `LUT6_2` dual-output soundness: with `I5 = true`, `O5 = f5(I0..I4)`
    and `O6 = f6(I0..I4)` simultaneously from one 6-LUT BEL. -/
theorem lut6_2_fracturable_dual_sound (f5 f6 : Lut5In → Bool) (x5 : Lut5In) :
    evalLut6_2 (packLut6_2 (synthLut5 f5) (synthLut5 f6)) (x5.withI5 true) =
      (f5 x5, f6 x5) := by
  simp only [evalLut6_2, Lut5In.low5_withI5, lut6Low32_packLut6_2, evalLut5_synthLut5]
  rw [lut6_shannon_decomp]
  simp [lut6High32_packLut6_2, evalLut5_synthLut5]

/-- Replicating a LUT5 into both halves makes `evalLut6` independent of `I5`. -/
theorem lut6_as_lut5_replicated (init5 : BitVec 32) (x5 : Lut5In) (i5 : Bool) :
    evalLut6 (dupLut5 init5) (x5.withI5 i5) = evalLut5 init5 x5 := by
  rw [lut6_shannon_decomp]
  cases i5 <;> simp [dupLut5, lut6Low32_packLut6_2, lut6High32_packLut6_2]

/-! ### Physical Pin-Permutation (Pin-Swapping) Group Action on LUT6 INIT-64 -/

/-- Bijection on the 6 physical LUT6 input pins `{I0, I1, I2, I3, I4, I5}`. -/
structure Perm6 where
  fwd : Fin 6 → Fin 6
  inv : Fin 6 → Fin 6
  left_inv : ∀ p, inv (fwd p) = p
  right_inv : ∀ p, fwd (inv p) = p

/-- Identity pin permutation. -/
def Perm6.id : Perm6 where
  fwd := fun p => p
  inv := fun p => p
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of two pin permutations (`(p2.comp p1).fwd i = p2.fwd (p1.fwd i)`). -/
def Perm6.comp (p2 p1 : Perm6) : Perm6 where
  fwd := fun p => p2.fwd (p1.fwd p)
  inv := fun p => p1.inv (p2.inv p)
  left_inv := fun p => by simp [p2.left_inv, p1.left_inv]
  right_inv := fun p => by simp [p1.right_inv, p2.right_inv]

/-- Read pin `k : Fin 6` from a `Lut6In`. -/
def Lut6In.getPin (x : Lut6In) (k : Fin 6) : Bool :=
  match k with
  | ⟨0, _⟩ => x.i0
  | ⟨1, _⟩ => x.i1
  | ⟨2, _⟩ => x.i2
  | ⟨3, _⟩ => x.i3
  | ⟨4, _⟩ => x.i4
  | ⟨5, _⟩ => x.i5

/-- Construct a `Lut6In` from a pin-valuation function `Fin 6 → Bool`. -/
def Lut6In.ofPins (g : Fin 6 → Bool) : Lut6In :=
  { i0 := g ⟨0, by decide⟩
    i1 := g ⟨1, by decide⟩
    i2 := g ⟨2, by decide⟩
    i3 := g ⟨3, by decide⟩
    i4 := g ⟨4, by decide⟩
    i5 := g ⟨5, by decide⟩ }

theorem Lut6In.getPin_ofPins (g : Fin 6 → Bool) (k : Fin 6) :
    (Lut6In.ofPins g).getPin k = g k := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

theorem Lut6In.ofPins_getPin (x : Lut6In) :
    Lut6In.ofPins x.getPin = x := by
  cases x
  rfl

/-- Permute physical input pins: logical pin `p` is routed to physical pin `π.fwd p`,
    so physical pin `q` carries logical input `x.getPin (π.inv q)`. -/
def permuteLut6In (π : Perm6) (x : Lut6In) : Lut6In :=
  Lut6In.ofPins (fun q => x.getPin (π.inv q))

/-- Inverse pin permutation on input vectors (recovers logical pins from physical pins). -/
def unpermuteLut6In (π : Perm6) (y : Lut6In) : Lut6In :=
  Lut6In.ofPins (fun p => y.getPin (π.fwd p))

theorem unpermute_permuteLut6In (π : Perm6) (x : Lut6In) :
    unpermuteLut6In π (permuteLut6In π x) = x := by
  simp only [unpermuteLut6In, permuteLut6In, Lut6In.getPin_ofPins, π.left_inv]
  exact Lut6In.ofPins_getPin x

theorem permute_unpermuteLut6In (π : Perm6) (y : Lut6In) :
    permuteLut6In π (unpermuteLut6In π y) = y := by
  simp only [unpermuteLut6In, permuteLut6In, Lut6In.getPin_ofPins, π.right_inv]
  exact Lut6In.ofPins_getPin y

/-- Re-index `INIT[63:0]` to compensate for routing pin permutation `π`. -/
def permuteInit64 (π : Perm6) (init : BitVec 64) : BitVec 64 :=
  synthLut6 (fun y => evalLut6 init (unpermuteLut6In π y))

/-- Exact pin-swapping soundness: evaluating the permuted `INIT[63:0]` on the permuted
    physical pin vector yields the identical Boolean result as the original LUT6. -/
theorem evalLut6_permuteInit64_sound (π : Perm6) (init : BitVec 64) (x : Lut6In) :
    evalLut6 (permuteInit64 π init) (permuteLut6In π x) = evalLut6 init x := by
  simp [permuteInit64, evalLut6_synthLut6, unpermute_permuteLut6In]

theorem permuteInit64_id (init : BitVec 64) :
    permuteInit64 Perm6.id init = init := by
  apply lut6_extensionality
  intro x
  have h : unpermuteLut6In Perm6.id x = x := by
    simp [unpermuteLut6In, Perm6.id, Lut6In.ofPins_getPin]
  simp [permuteInit64, evalLut6_synthLut6, h]

theorem permuteInit64_comp (π2 π1 : Perm6) (init : BitVec 64) :
    permuteInit64 (π2.comp π1) init = permuteInit64 π2 (permuteInit64 π1 init) := by
  apply lut6_extensionality
  intro y
  have h : unpermuteLut6In (π2.comp π1) y = unpermuteLut6In π1 (unpermuteLut6In π2 y) := by
    simp [unpermuteLut6In, Perm6.comp, Lut6In.getPin_ofPins]
  simp [permuteInit64, evalLut6_synthLut6, h]

/-! ## Section 3: Kintex-7 CARRY4 Fast Ripple-Carry Chain Semantics -/

/-- Inputs to a single Kintex-7 `CARRY4` primitive (UG474). -/
structure Carry4In where
  ci : Bool            -- Cascade carry-in from `CO[3]` of slice below
  cyinit : Bool        -- Initial carry-in (`PRECYINIT`) for bottom of chain
  useCyinit : Bool     -- Select `cyinit` (true) vs cascade `ci` (false)
  s0 : Bool            -- Propagate / XOR select for stage 0 (BEL A)
  s1 : Bool            -- Propagate / XOR select for stage 1 (BEL B)
  s2 : Bool            -- Propagate / XOR select for stage 2 (BEL C)
  s3 : Bool            -- Propagate / XOR select for stage 3 (BEL D)
  di0 : Bool           -- Generate / MUXCY 0-input for stage 0 (BEL A)
  di1 : Bool           -- Generate / MUXCY 0-input for stage 1 (BEL B)
  di2 : Bool           -- Generate / MUXCY 0-input for stage 2 (BEL C)
  di3 : Bool           -- Generate / MUXCY 0-input for stage 3 (BEL D)
  deriving DecidableEq, Repr

/-- Outputs of a single Kintex-7 `CARRY4` primitive: sum `O[3:0]` and carries `CO[3:0]`. -/
structure Carry4Out where
  o0 : Bool
  o1 : Bool
  o2 : Bool
  o3 : Bool
  co0 : Bool
  co1 : Bool
  co2 : Bool
  co3 : Bool
  deriving DecidableEq, Repr

/-- Single MUXCY + XORCY stage of a Kintex-7 `CARRY4`. -/
def carryStage (s di cin : Bool) : Bool × Bool :=
  (xor s cin, if s then cin else di)

/-- Exact UG474 combinational evaluation of a Kintex-7 `CARRY4` primitive. -/
def evalCarry4 (inp : Carry4In) : Carry4Out :=
  let c0 := if inp.useCyinit then inp.cyinit else inp.ci
  let (o0, co0) := carryStage inp.s0 inp.di0 c0
  let (o1, co1) := carryStage inp.s1 inp.di1 co0
  let (o2, co2) := carryStage inp.s2 inp.di2 co1
  let (o3, co3) := carryStage inp.s3 inp.di3 co2
  { o0, o1, o2, o3, co0, co1, co2, co3 }

/-- Numeric value of the 4-bit sum output `O[3:0]` of a `CARRY4`. -/
def Carry4Out.sumNat (out : Carry4Out) : Nat :=
  boolToNat out.o0 + 2 * boolToNat out.o1 + 4 * boolToNat out.o2 + 8 * boolToNat out.o3

theorem Carry4Out.sumNat_lt_16 (out : Carry4Out) : out.sumNat < 16 := by
  simp only [Carry4Out.sumNat]
  have h0 := boolToNat_le_one out.o0
  have h1 := boolToNat_le_one out.o1
  have h2 := boolToNat_le_one out.o2
  have h3 := boolToNat_le_one out.o3
  omega

/-- Single-bit full-adder identity for a `CARRY4` stage with `S = a ⊕ b`, `DI = a`. -/
theorem carryStage_add_diA (a b cin : Bool) :
    let (o, co) := carryStage (xor a b) a cin
    boolToNat o + 2 * boolToNat co = boolToNat a + boolToNat b + boolToNat cin := by
  cases a <;> cases b <;> cases cin <;> decide

/-- Single-bit full-adder identity for a `CARRY4` stage with `S = a ⊕ b`, `DI = a ∧ b`. -/
theorem carryStage_add_diAnd (a b cin : Bool) :
    let (o, co) := carryStage (xor a b) (a && b) cin
    boolToNat o + 2 * boolToNat co = boolToNat a + boolToNat b + boolToNat cin := by
  cases a <;> cases b <;> cases cin <;> decide

/-- Numeric value of a 4-bit operand encoded as `(b0, b1, b2, b3)`. -/
def bits4ToNat (b0 b1 b2 b3 : Bool) : Nat :=
  boolToNat b0 + 2 * boolToNat b1 + 4 * boolToNat b2 + 8 * boolToNat b3

/-- Construct `Carry4In` for 4-bit addition using standard UG474 `DI = A` encoding. -/
def makeCarry4AddIn (a0 a1 a2 a3 b0 b1 b2 b3 cin : Bool) (useCyinit : Bool := true) : Carry4In :=
  { ci := cin
    cyinit := cin
    useCyinit := useCyinit
    s0 := xor a0 b0, s1 := xor a1 b1, s2 := xor a2 b2, s3 := xor a3 b3
    di0 := a0, di1 := a1, di2 := a2, di3 := a3 }

/-- Construct `Carry4In` for 4-bit addition using explicit generate `DI = A ∧ B` encoding. -/
def makeCarry4AddInGen (a0 a1 a2 a3 b0 b1 b2 b3 cin : Bool) (useCyinit : Bool := true) : Carry4In :=
  { ci := cin
    cyinit := cin
    useCyinit := useCyinit
    s0 := xor a0 b0, s1 := xor a1 b1, s2 := xor a2 b2, s3 := xor a3 b3
    di0 := a0 && b0, di1 := a1 && b1, di2 := a2 && b2, di3 := a3 && b3 }

/-- Exact 4-bit ripple-carry addition soundness for a Kintex-7 `CARRY4` (`DI = A`). -/
theorem carry4_add4_sound (a0 a1 a2 a3 b0 b1 b2 b3 cin useCyinit : Bool) :
    let out := evalCarry4 (makeCarry4AddIn a0 a1 a2 a3 b0 b1 b2 b3 cin useCyinit)
    out.sumNat + 16 * boolToNat out.co3 =
      bits4ToNat a0 a1 a2 a3 + bits4ToNat b0 b1 b2 b3 + boolToNat cin := by
  have h0 := carryStage_add_diA a0 b0 cin
  have h1 := carryStage_add_diA a1 b1 (carryStage (xor a0 b0) a0 cin).2
  have h2 := carryStage_add_diA a2 b2
    (carryStage (xor a1 b1) a1 (carryStage (xor a0 b0) a0 cin).2).2
  have h3 := carryStage_add_diA a3 b3
    (carryStage (xor a2 b2) a2
      (carryStage (xor a1 b1) a1 (carryStage (xor a0 b0) a0 cin).2).2).2
  simp only at h0 h1 h2 h3
  cases useCyinit <;>
    simp only [evalCarry4, makeCarry4AddIn, Carry4Out.sumNat, bits4ToNat,
               ↓reduceIte, Bool.false_eq_true] <;>
    omega

/-- Exact 4-bit ripple-carry addition soundness for a Kintex-7 `CARRY4` (`DI = A ∧ B`). -/
theorem carry4_add4_gen_sound (a0 a1 a2 a3 b0 b1 b2 b3 cin useCyinit : Bool) :
    let out := evalCarry4 (makeCarry4AddInGen a0 a1 a2 a3 b0 b1 b2 b3 cin useCyinit)
    out.sumNat + 16 * boolToNat out.co3 =
      bits4ToNat a0 a1 a2 a3 + bits4ToNat b0 b1 b2 b3 + boolToNat cin := by
  have h0 := carryStage_add_diAnd a0 b0 cin
  have h1 := carryStage_add_diAnd a1 b1 (carryStage (xor a0 b0) (a0 && b0) cin).2
  have h2 := carryStage_add_diAnd a2 b2
    (carryStage (xor a1 b1) (a1 && b1) (carryStage (xor a0 b0) (a0 && b0) cin).2).2
  have h3 := carryStage_add_diAnd a3 b3
    (carryStage (xor a2 b2) (a2 && b2)
      (carryStage (xor a1 b1) (a1 && b1) (carryStage (xor a0 b0) (a0 && b0) cin).2).2).2
  simp only at h0 h1 h2 h3
  cases useCyinit <;>
    simp only [evalCarry4, makeCarry4AddInGen, Carry4Out.sumNat, bits4ToNat,
               ↓reduceIte, Bool.false_eq_true] <;>
    omega

/-- Exact 4-bit two's-complement subtraction soundness (`A + ~B + 1 = A + 16 - B`). -/
theorem carry4_sub4_sound (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    let out := evalCarry4 (makeCarry4AddIn a0 a1 a2 a3 (!b0) (!b1) (!b2) (!b3) true true)
    out.sumNat + 16 * boolToNat out.co3 =
      bits4ToNat a0 a1 a2 a3 + (15 - bits4ToNat b0 b1 b2 b3) + 1 := by
  have hadd := carry4_add4_sound a0 a1 a2 a3 (!b0) (!b1) (!b2) (!b3) true true
  have hcomp : bits4ToNat (!b0) (!b1) (!b2) (!b3) = 15 - bits4ToNat b0 b1 b2 b3 := by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  simpa [hcomp] using hadd

/-! ### Arbitrary-Width Cascaded `n`-Slice CARRY4 Chain (`4*n`-Bit Ripple Adder) -/

/-- Extract a 4-bit nibble from `x : Nat` starting at bit 0 and add via `CARRY4`. -/
def nibbleAddCarry4 (a b : Nat) (cin : Bool) (useCyinit : Bool) : Carry4Out :=
  evalCarry4 (makeCarry4AddIn
    (natBit a 0) (natBit a 1) (natBit a 2) (natBit a 3)
    (natBit b 0) (natBit b 1) (natBit b 2) (natBit b 3)
    cin useCyinit)

theorem bits4ToNat_natBits (x : Nat) :
    bits4ToNat (natBit x 0) (natBit x 1) (natBit x 2) (natBit x 3) = x % 16 := by
  simp only [bits4ToNat, boolToNat_natBit]
  omega

theorem nibbleAddCarry4_sound (a b : Nat) (cin useCyinit : Bool) :
    let out := nibbleAddCarry4 a b cin useCyinit
    out.sumNat + 16 * boolToNat out.co3 = a % 16 + b % 16 + boolToNat cin := by
  have h := carry4_add4_sound
    (natBit a 0) (natBit a 1) (natBit a 2) (natBit a 3)
    (natBit b 0) (natBit b 1) (natBit b 2) (natBit b 3)
    cin useCyinit
  simpa [nibbleAddCarry4, bits4ToNat_natBits] using h

/-- Vertically cascaded chain of `n` Kintex-7 `CARRY4` primitives (width `4*n` bits):
    returns `(sum_low_{4n}, final_carry_out)`.
    Slice 0 uses `CYINIT`; slices `j > 0` cascade `CIN := prev.CO[3]`. -/
def evalCarry4Chain : Nat → Nat → Nat → Bool → Bool → Nat × Bool
  | 0, _, _, cin, _ => (0, cin)
  | n + 1, a, b, cin, isBottom =>
    let out := nibbleAddCarry4 a b cin isBottom
    let (hiSum, finalCo) := evalCarry4Chain n (a / 16) (b / 16) out.co3 false
    (out.sumNat + 16 * hiSum, finalCo)

theorem pow2_four_mul (n : Nat) : 2 ^ (4 * n) = 16 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h1, Nat.pow_add, ih, Nat.pow_succ]
    rfl

theorem evalCarry4Chain_sum_lt (n a b : Nat) (cin isBottom : Bool) :
    (evalCarry4Chain n a b cin isBottom).1 < 16 ^ n := by
  induction n generalizing a b cin isBottom with
  | zero =>
    simp [evalCarry4Chain]
  | succ k ih =>
    simp only [evalCarry4Chain]
    have hlow := Carry4Out.sumNat_lt_16 (nibbleAddCarry4 a b cin isBottom)
    have hhi := ih (a / 16) (b / 16) (nibbleAddCarry4 a b cin isBottom).co3 false
    rw [Nat.pow_succ]
    omega

/-- Exact `4*n`-bit ripple-carry addition soundness for an arbitrary-length cascaded
    Kintex-7 `CARRY4` chain. -/
theorem carry4Chain_add_sound (n a b : Nat) (cin isBottom : Bool) :
    let res := evalCarry4Chain n a b cin isBottom
    res.1 + (2 ^ (4 * n)) * boolToNat res.2 =
      a % (2 ^ (4 * n)) + b % (2 ^ (4 * n)) + boolToNat cin := by
  rw [pow2_four_mul]
  induction n generalizing a b cin isBottom with
  | zero =>
    simp [evalCarry4Chain, Nat.mod_one]
  | succ k ih =>
    simp only [evalCarry4Chain]
    have hlow := nibbleAddCarry4_sound a b cin isBottom
    have hhi := ih (a / 16) (b / 16) (nibbleAddCarry4 a b cin isBottom).co3 false
    simp only at hlow hhi
    have hmod_a : a % 16 ^ (k + 1) = a % 16 + 16 * ((a / 16) % 16 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mod_mul]
    have hmod_b : b % 16 ^ (k + 1) = b % 16 + 16 * ((b / 16) % 16 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mod_mul]
    rw [hmod_a, hmod_b, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
    omega

/-- Slice-boundary composition law: cascading an `m`-slice chain into an `n`-slice
    chain is bit-exact with a single `(m + n)`-slice chain. -/
theorem carry4Chain_compose (m n a b : Nat) (cin isBottom : Bool) :
    let lo := evalCarry4Chain m a b cin isBottom
    let hi := evalCarry4Chain n (a / 16 ^ m) (b / 16 ^ m) lo.2 false
    evalCarry4Chain (m + n) a b cin isBottom =
      (lo.1 + 16 ^ m * hi.1, hi.2) := by
  induction m generalizing a b cin isBottom with
  | zero =>
    cases isBottom
    · simp [evalCarry4Chain]
    · induction n generalizing a b cin with
      | zero => simp [evalCarry4Chain]
      | succ k _ =>
        have hstep : nibbleAddCarry4 a b cin true = nibbleAddCarry4 a b cin false := by
          simp [nibbleAddCarry4, evalCarry4, makeCarry4AddIn]
        simp [evalCarry4Chain, hstep]
  | succ k ih =>
    have hadd : k + 1 + n = (k + n) + 1 := by omega
    rw [hadd]
    simp only [evalCarry4Chain]
    have hih := ih (a / 16) (b / 16) (nibbleAddCarry4 a b cin isBottom).co3 false
    simp only at hih
    have hdiv_a : a / 16 / 16 ^ k = a / 16 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16]
    have hdiv_b : b / 16 / 16 ^ k = b / 16 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16]
    rw [hih, hdiv_a, hdiv_b, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
    ext
    · omega
    · rfl

/-! ## Section 4: Physical Kintex-7 SLICEL Integration (4× LUT6_2 + CARRY4) -/

/-- The 4 LUT6 BEL positions inside a Kintex-7 SLICEL/SLICEM (`A`, `B`, `C`, `D`). -/
inductive BelId where
  | A | B | C | D
  deriving DecidableEq, Repr

/-- `CARRY4` `PRECYINIT` mux configuration (UG474 / Project X-Ray). -/
inductive PrecyinitMode where
  | cin     -- Cascade from `CO[3]` of slice below
  | cy0     -- Constant 0 (`PRECYINIT.C0`)
  | cy1     -- Constant 1 (`PRECYINIT.C1`)
  | axPin   -- Slice `AX` input pin (`PRECYINIT.AX`)
  deriving DecidableEq, Repr

/-- `CARRY4` `DI[k]` source mux (`CY0`): either LUT5 `O5` or slice `AX..DX` pin. -/
inductive DiSource where
  | o5
  | xPin
  deriving DecidableEq, Repr

/-- Complete configuration state of a Kintex-7 SLICEL's 4 LUT6s and `CARRY4`. -/
structure SliceLConfig where
  alut : BitVec 64
  blut : BitVec 64
  clut : BitVec 64
  dlut : BitVec 64
  precyinit : PrecyinitMode
  diA : DiSource
  diB : DiSource
  diC : DiSource
  diD : DiSource
  deriving DecidableEq, Repr

def SliceLConfig.getLut (cfg : SliceLConfig) : BelId → BitVec 64
  | .A => cfg.alut
  | .B => cfg.blut
  | .C => cfg.clut
  | .D => cfg.dlut

def SliceLConfig.getDiSource (cfg : SliceLConfig) : BelId → DiSource
  | .A => cfg.diA
  | .B => cfg.diB
  | .C => cfg.diC
  | .D => cfg.diD

/-- Runtime input signals arriving at a Kintex-7 SLICEL. -/
structure SliceLInputs where
  inA : Lut6In
  inB : Lut6In
  inC : Lut6In
  inD : Lut6In
  ax : Bool
  bx : Bool
  cx : Bool
  dx : Bool
  cin : Bool
  deriving DecidableEq, Repr

/-- Runtime outputs of a Kintex-7 SLICEL: 4× `(O5, O6)` plus `CARRY4` `(O[3:0], CO[3:0])`. -/
structure SliceLOutputs where
  lutA : Bool × Bool
  lutB : Bool × Bool
  lutC : Bool × Bool
  lutD : Bool × Bool
  carry : Carry4Out
  deriving DecidableEq, Repr

/-- Evaluate a physical Kintex-7 SLICEL: 4 fracturable `LUT6_2` BELs feeding `CARRY4`. -/
def evalSliceL (cfg : SliceLConfig) (inp : SliceLInputs) : SliceLOutputs :=
  let lutA := evalLut6_2 cfg.alut inp.inA
  let lutB := evalLut6_2 cfg.blut inp.inB
  let lutC := evalLut6_2 cfg.clut inp.inC
  let lutD := evalLut6_2 cfg.dlut inp.inD
  let (useCyinit, cyinitVal) :=
    match cfg.precyinit with
    | .cin   => (false, false)
    | .cy0   => (true, false)
    | .cy1   => (true, true)
    | .axPin => (true, inp.ax)
  let di0 := match cfg.diA with | .o5 => lutA.1 | .xPin => inp.ax
  let di1 := match cfg.diB with | .o5 => lutB.1 | .xPin => inp.bx
  let di2 := match cfg.diC with | .o5 => lutC.1 | .xPin => inp.cx
  let di3 := match cfg.diD with | .o5 => lutD.1 | .xPin => inp.dx
  let carry := evalCarry4
    { ci := inp.cin
      cyinit := cyinitVal
      useCyinit := useCyinit
      s0 := lutA.2, s1 := lutB.2, s2 := lutC.2, s3 := lutD.2
      di0, di1, di2, di3 }
  { lutA, lutB, lutC, lutD, carry }

/-- Synthesized `INIT[63:0]` for one bit of a Kintex-7 `LUT6_2` + `CARRY4` ripple adder:
    `O5 = I0` (operand `A`), `O6 = I0 ⊕ I1` (propagate `A ⊕ B`) when `I5 = true`. -/
def adderLut6_2Init : BitVec 64 :=
  packLut6_2
    (synthLut5 (fun x => x.i0))
    (synthLut5 (fun x => xor x.i0 x.i1))

/-- Complete SLICEL configuration for a 4-bit ripple-carry adder. -/
def adderSliceLConfig (mode : PrecyinitMode) : SliceLConfig :=
  { alut := adderLut6_2Init
    blut := adderLut6_2Init
    clut := adderLut6_2Init
    dlut := adderLut6_2Init
    precyinit := mode
    diA := .o5
    diB := .o5
    diC := .o5
    diD := .o5 }

/-- Construct `SliceLInputs` for 4-bit addition `a + b + cin` with `I5 = true`. -/
def mkAdderSliceLInputs (a0 a1 a2 a3 b0 b1 b2 b3 cin : Bool) : SliceLInputs :=
  { inA := { i0 := a0, i1 := b0, i2 := false, i3 := false, i4 := false, i5 := true }
    inB := { i0 := a1, i1 := b1, i2 := false, i3 := false, i4 := false, i5 := true }
    inC := { i0 := a2, i1 := b2, i2 := false, i3 := false, i4 := false, i5 := true }
    inD := { i0 := a3, i1 := b3, i2 := false, i3 := false, i4 := false, i5 := true }
    ax := cin, bx := false, cx := false, dx := false
    cin := cin }

theorem evalLut6_2_adderLut (a b i2 i3 i4 : Bool) :
    evalLut6_2 adderLut6_2Init
      { i0 := a, i1 := b, i2 := i2, i3 := i3, i4 := i4, i5 := true } =
      (a, xor a b) := by
  have h := lut6_2_fracturable_dual_sound
    (fun x : Lut5In => x.i0)
    (fun x : Lut5In => xor x.i0 x.i1)
    { i0 := a, i1 := b, i2 := i2, i3 := i3, i4 := i4 }
  simpa [adderLut6_2Init, Lut5In.withI5] using h

/-- End-to-end physical SLICEL soundness: evaluating 4 fracturable `LUT6_2` BELs
    wired into `CARRY4` computes exact 4-bit binary addition with carry-out. -/
theorem sliceL_adder_end_to_end_sound (a0 a1 a2 a3 b0 b1 b2 b3 cin : Bool) :
    let out := evalSliceL (adderSliceLConfig .cin)
      (mkAdderSliceLInputs a0 a1 a2 a3 b0 b1 b2 b3 cin)
    out.carry.sumNat + 16 * boolToNat out.carry.co3 =
      bits4ToNat a0 a1 a2 a3 + bits4ToNat b0 b1 b2 b3 + boolToNat cin := by
  simp only [evalSliceL, adderSliceLConfig, mkAdderSliceLInputs, evalLut6_2_adderLut]
  exact carry4_add4_sound a0 a1 a2 a3 b0 b1 b2 b3 cin false

/-! ## Section 5: OpenXC7 / Project X-Ray FASM Feature-to-CRAM Frame Mapping -/

/-- Canonical OpenXC7 / Project X-Ray FASM feature atoms for a Kintex-7 SLICEL. -/
inductive FasmFeature where
  | lutInit (bel : BelId) (idx : Fin 64)
  | precyinitC0
  | precyinitC1
  | precyinitAx
  | carry4DiO5 (bel : BelId)
  deriving DecidableEq, Repr

/-- Physical Kintex-7 CRAM bitstream bit address inside a CLB tile (`(frame, bit)`).
    In 7-Series Kintex-7 `CLBLL_L`, each CLB column has 36 frames × 3,232 bits/frame. -/
structure BitCoord where
  frame : Nat
  bit : Nat
  deriving DecidableEq, Repr

/-- Project X-Ray segbits entry: maps a FASM feature to a physical CRAM coordinate
    and polarity (`inverted = true` represents active-low `!frame_bit` in `segbits_*.db`). -/
structure SegbitEntry where
  coord : BitCoord
  inverted : Bool
  deriving DecidableEq, Repr

/-- A Project X-Ray segbits database for a Kintex-7 SLICEL tile. -/
structure SegbitsDb where
  lookup : FasmFeature → SegbitEntry

/-- Well-formedness of a Kintex-7 `CLBLL_L` segbits database:
    1. **Collision-free (injective)**: distinct FASM features map to distinct CRAM bits.
    2. **In-bounds**: every mapped bit lies within the 36-frame × 3,232-bit CLB region. -/
structure SegbitsDbValid (db : SegbitsDb) : Prop where
  injective : ∀ f1 f2 : FasmFeature,
    (db.lookup f1).coord = (db.lookup f2).coord → f1 = f2
  frame_bound : ∀ f : FasmFeature, (db.lookup f).coord.frame < 36
  bit_bound : ∀ f : FasmFeature, (db.lookup f).coord.bit < 3232

/-- Kintex-7 CRAM configuration frame memory: maps each physical `BitCoord` to its bit value. -/
abbrev FrameMem := BitCoord → Bool

/-- Empty zero-initialized CRAM frame memory. -/
def FrameMem.empty : FrameMem := fun _ => false

/-- Program a feature to Boolean state `active` in CRAM memory, respecting active-low polarity. -/
def writeFeature (db : SegbitsDb) (mem : FrameMem)
    (f : FasmFeature) (active : Bool) : FrameMem :=
  let e := db.lookup f
  fun c => if c == e.coord then (if active then !e.inverted else e.inverted) else mem c

/-- Hardware CRAM readout of whether FASM feature `f` is asserted in frame memory `mem`. -/
def readFeature (db : SegbitsDb) (mem : FrameMem) (f : FasmFeature) : Bool :=
  let e := db.lookup f
  if e.inverted then !(mem e.coord) else mem e.coord

theorem readFeature_writeFeature_same (db : SegbitsDb) (mem : FrameMem)
    (f : FasmFeature) (active : Bool) :
    readFeature db (writeFeature db mem f active) f = active := by
  unfold readFeature writeFeature
  simp only [beq_self_eq_true, ↓reduceIte]
  cases active <;> cases (db.lookup f).inverted <;> rfl

theorem readFeature_writeFeature_other (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (mem : FrameMem) (f1 f2 : FasmFeature) (active : Bool) (hne : f1 ≠ f2) :
    readFeature db (writeFeature db mem f1 active) f2 = readFeature db mem f2 := by
  have hcne : (db.lookup f2).coord ≠ (db.lookup f1).coord := by
    intro heq
    exact hne (hvalid.injective f1 f2 heq.symm)
  have hbeq : ((db.lookup f2).coord == (db.lookup f1).coord) = false := beq_false_of_ne hcne
  unfold readFeature writeFeature
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- A FASM feature assignment `(feature, enabled)` emitted by the OpenXC7 FASM emitter. -/
abbrev FasmLine := FasmFeature × Bool

/-- Complete ordered list of all `Fin 64` indices `0, 1, ..., 63`. -/
def allFin64 : List (Fin 64) :=
  List.finRange 64

/-- Emit all 64 `INIT[k]` FASM lines for one LUT6 BEL. -/
def emitBelLutFasm (bel : BelId) (init : BitVec 64) : List FasmLine :=
  allFin64.map (fun idx => (FasmFeature.lutInit bel idx, init.getLsbD idx.val))

/-- Emit the complete FASM feature stream for a Kintex-7 SLICEL (4× LUT6 + `CARRY4`). -/
def emitSliceFasm (cfg : SliceLConfig) : List FasmLine :=
  emitBelLutFasm .A cfg.alut ++
  emitBelLutFasm .B cfg.blut ++
  emitBelLutFasm .C cfg.clut ++
  emitBelLutFasm .D cfg.dlut ++
  [ (FasmFeature.precyinitC0, cfg.precyinit == .cy0),
    (FasmFeature.precyinitC1, cfg.precyinit == .cy1),
    (FasmFeature.precyinitAx, cfg.precyinit == .axPin),
    (FasmFeature.carry4DiO5 .A, cfg.diA == .o5),
    (FasmFeature.carry4DiO5 .B, cfg.diB == .o5),
    (FasmFeature.carry4DiO5 .C, cfg.diC == .o5),
    (FasmFeature.carry4DiO5 .D, cfg.diD == .o5) ]

/-- OpenXC7 `fasm2frames` lowering: fold emitted FASM lines into CRAM `FrameMem`. -/
def fasmToFrames (db : SegbitsDb) (lines : List FasmLine) (initMem : FrameMem) : FrameMem :=
  lines.foldl (fun mem (f, active) => writeFeature db mem f active) initMem

@[simp] theorem fasmToFrames_nil (db : SegbitsDb) (initMem : FrameMem) :
    fasmToFrames db [] initMem = initMem := rfl

@[simp] theorem fasmToFrames_cons (db : SegbitsDb) (hd : FasmLine) (tl : List FasmLine)
    (initMem : FrameMem) :
    fasmToFrames db (hd :: tl) initMem =
      fasmToFrames db tl (writeFeature db initMem hd.1 hd.2) := rfl

/-- Hardware CRAM readout: reconstruct a `SliceLConfig` directly from `FrameMem`. -/
def decodeFramesToSlice (db : SegbitsDb) (mem : FrameMem) : SliceLConfig :=
  let decLut (bel : BelId) : BitVec 64 :=
    bitVecOfFn 64 (fun idx => readFeature db mem (FasmFeature.lutInit bel idx))
  let precyinit :=
    if readFeature db mem .precyinitC0 then .cy0
    else if readFeature db mem .precyinitC1 then .cy1
    else if readFeature db mem .precyinitAx then .axPin
    else .cin
  let decDi (bel : BelId) : DiSource :=
    if readFeature db mem (FasmFeature.carry4DiO5 bel) then .o5 else .xPin
  { alut := decLut .A
    blut := decLut .B
    clut := decLut .C
    dlut := decLut .D
    precyinit := precyinit
    diA := decDi .A
    diB := decDi .B
    diC := decDi .C
    diD := decDi .D }

/-! ### Generic `fasmToFrames` Readout & Order-Independence Lemmas -/

/-- If `f` does not appear as a key in `lines`, `fasmToFrames` preserves `readFeature f`. -/
theorem readFeature_fasmToFrames_not_mem (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (lines : List FasmLine) (mem : FrameMem) (f : FasmFeature)
    (hnot : ∀ p ∈ lines, p.1 ≠ f) :
    readFeature db (fasmToFrames db lines mem) f = readFeature db mem f := by
  induction lines generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
    rw [fasmToFrames_cons]
    have hhd : hd.1 ≠ f := hnot hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 ≠ f := fun p hp => hnot p (List.mem_cons_of_mem hd hp)
    rw [ih (writeFeature db mem hd.1 hd.2) htl]
    exact readFeature_writeFeature_other db hvalid mem hd.1 f hd.2 hhd

/-- If `(f, v)` appears in `lines` and all feature keys in `lines` are distinct,
    then `fasmToFrames` sets `readFeature f = v`. -/
theorem readFeature_fasmToFrames_mem_unique (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (lines : List FasmLine) (mem : FrameMem) (f : FasmFeature) (v : Bool)
    (hmem : (f, v) ∈ lines) (hnodup : (lines.map Prod.fst).Nodup) :
    readFeature db (fasmToFrames db lines mem) f = v := by
  induction lines generalizing mem with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot_in_tl, hnodup_tl⟩
    rw [fasmToFrames_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have htl : ∀ p ∈ tl, p.1 ≠ f := by
        intro p hp hpf
        apply hnot_in_tl
        rw [← hpf]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [readFeature_fasmToFrames_not_mem db hvalid tl (writeFeature db mem f v) f htl]
      exact readFeature_writeFeature_same db mem f v
    | inr hmem_tl =>
      exact ih (writeFeature db mem hd.1 hd.2) hmem_tl hnodup_tl

/-- Commutativity of two `writeFeature` operations on distinct features in a valid DB. -/
theorem writeFeature_comm (db : SegbitsDb) (hvalid : SegbitsDbValid db) (mem : FrameMem)
    (f1 f2 : FasmFeature) (v1 v2 : Bool) (hne : f1 ≠ f2) :
    writeFeature db (writeFeature db mem f1 v1) f2 v2 =
    writeFeature db (writeFeature db mem f2 v2) f1 v1 := by
  funext c
  have hcne : (db.lookup f1).coord ≠ (db.lookup f2).coord := by
    intro heq
    exact hne (hvalid.injective f1 f2 heq)
  unfold writeFeature
  by_cases hc1 : c = (db.lookup f1).coord
  · subst hc1
    have h2 : ((db.lookup f1).coord == (db.lookup f2).coord) = false := beq_false_of_ne hcne
    simp [h2]
  · by_cases hc2 : c = (db.lookup f2).coord
    · subst hc2
      have h1 : ((db.lookup f2).coord == (db.lookup f1).coord) = false := beq_false_of_ne hcne.symm
      simp [h1]
    · have h1 : (c == (db.lookup f1).coord) = false := beq_false_of_ne hc1
      have h2 : (c == (db.lookup f2).coord) = false := beq_false_of_ne hc2
      simp [h1, h2]

/-- Order-independence: swapping any two adjacent distinct FASM lines yields the exact
    same CRAM `FrameMem`. -/
theorem fasm_order_independence (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (mem : FrameMem) (p1 p2 : FasmLine) (rest : List FasmLine) (hne : p1.1 ≠ p2.1) :
    fasmToFrames db (p1 :: p2 :: rest) mem = fasmToFrames db (p2 :: p1 :: rest) mem := by
  simp only [fasmToFrames_cons]
  rw [writeFeature_comm db hvalid mem p1.1 p2.1 p1.2 p2.2 hne]

/-! ### Exact FASM Readout & Round-Trip Soundness for `emitSliceFasm` -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hx, hxs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy : y = x := hinj y x hfy
    subst hxy
    exact hx hy

theorem emitBelLutFasm_keys (bel : BelId) (init : BitVec 64) :
    (emitBelLutFasm bel init).map Prod.fst = allFin64.map (FasmFeature.lutInit bel) := by
  simp [emitBelLutFasm, List.map_map, Function.comp]

theorem emitBelLutFasm_nodup (bel : BelId) (init : BitVec 64) :
    ((emitBelLutFasm bel init).map Prod.fst).Nodup := by
  rw [emitBelLutFasm_keys]
  apply nodup_map_of_inj
  · intro a b h
    injection h
  · exact List.nodup_finRange 64

theorem mem_emitBelLutFasm (bel : BelId) (init : BitVec 64) (idx : Fin 64) :
    (FasmFeature.lutInit bel idx, init.getLsbD idx.val) ∈ emitBelLutFasm bel init := by
  simp only [emitBelLutFasm, allFin64, List.mem_map]
  exact ⟨idx, List.mem_finRange idx, rfl⟩

/-- No duplicate feature keys exist anywhere in `emitSliceFasm cfg`. -/
theorem emitSliceFasm_nodup (cfg : SliceLConfig) :
    ((emitSliceFasm cfg).map Prod.fst).Nodup := by
  simp only [emitSliceFasm, List.map_append, List.map_cons, List.map_nil,
             emitBelLutFasm_keys]
  have hA : (allFin64.map (FasmFeature.lutInit .A)).Nodup := by
    simpa [emitBelLutFasm_keys] using emitBelLutFasm_nodup .A cfg.alut
  have hB : (allFin64.map (FasmFeature.lutInit .B)).Nodup := by
    simpa [emitBelLutFasm_keys] using emitBelLutFasm_nodup .B cfg.blut
  have hC : (allFin64.map (FasmFeature.lutInit .C)).Nodup := by
    simpa [emitBelLutFasm_keys] using emitBelLutFasm_nodup .C cfg.clut
  have hD : (allFin64.map (FasmFeature.lutInit .D)).Nodup := by
    simpa [emitBelLutFasm_keys] using emitBelLutFasm_nodup .D cfg.dlut
  have hCtrl : ([FasmFeature.precyinitC0, FasmFeature.precyinitC1, FasmFeature.precyinitAx,
                 FasmFeature.carry4DiO5 .A, FasmFeature.carry4DiO5 .B,
                 FasmFeature.carry4DiO5 .C, FasmFeature.carry4DiO5 .D]).Nodup := by
    decide
  have hdisj_bel : ∀ (b1 b2 : BelId), b1 ≠ b2 →
      ∀ x, x ∈ allFin64.map (FasmFeature.lutInit b1) →
           ∀ y, y ∈ allFin64.map (FasmFeature.lutInit b2) → x ≠ y := by
    intro b1 b2 hne x hx1 y hy2 hxy
    subst hxy
    rcases List.mem_map.mp hx1 with ⟨i1, _, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨i2, _, h2⟩
    injection h2 with hb _
    exact hne hb.symm
  have hdisj_ctrl : ∀ (b : BelId),
      ∀ x, x ∈ allFin64.map (FasmFeature.lutInit b) →
           ∀ y, y ∈ [FasmFeature.precyinitC0, FasmFeature.precyinitC1, FasmFeature.precyinitAx,
                     FasmFeature.carry4DiO5 .A, FasmFeature.carry4DiO5 .B,
                     FasmFeature.carry4DiO5 .C, FasmFeature.carry4DiO5 .D] → x ≠ y := by
    intro b x hx1 y hy2 hxy
    subst hxy
    rcases List.mem_map.mp hx1 with ⟨i, _, rfl⟩
    simp at hy2
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨⟨hA, hB, hdisj_bel .A .B (by decide)⟩, hC, ?_⟩, hD, ?_⟩, hCtrl, ?_⟩
  · intro x hxAB y hyC
    rcases List.mem_append.mp hxAB with hxA | hxB
    · exact hdisj_bel .A .C (by decide) x hxA y hyC
    · exact hdisj_bel .B .C (by decide) x hxB y hyC
  · intro x hxABC y hyD
    rcases List.mem_append.mp hxABC with hxAB | hxC
    · rcases List.mem_append.mp hxAB with hxA | hxB
      · exact hdisj_bel .A .D (by decide) x hxA y hyD
      · exact hdisj_bel .B .D (by decide) x hxB y hyD
    · exact hdisj_bel .C .D (by decide) x hxC y hyD
  · intro x hxABCD y hyCtrl
    rcases List.mem_append.mp hxABCD with hxABC | hxD
    · rcases List.mem_append.mp hxABC with hxAB | hxC
      · rcases List.mem_append.mp hxAB with hxA | hxB
        · exact hdisj_ctrl .A x hxA y hyCtrl
        · exact hdisj_ctrl .B x hxB y hyCtrl
      · exact hdisj_ctrl .C x hxC y hyCtrl
    · exact hdisj_ctrl .D x hxD y hyCtrl

/-- Exact LUT6 `INIT[idx]` bit recovery after FASM → CRAM frame lowering. -/
theorem fasm_lut6_bit_roundtrip (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (cfg : SliceLConfig) (bel : BelId) (idx : Fin 64) (initMem : FrameMem) :
    readFeature db (fasmToFrames db (emitSliceFasm cfg) initMem)
      (FasmFeature.lutInit bel idx) = (cfg.getLut bel).getLsbD idx.val := by
  apply readFeature_fasmToFrames_mem_unique db hvalid (emitSliceFasm cfg) initMem _ _ _
    (emitSliceFasm_nodup cfg)
  cases bel
  · simp only [emitSliceFasm, SliceLConfig.getLut, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (mem_emitBelLutFasm .A cfg.alut idx))))
  · simp only [emitSliceFasm, SliceLConfig.getLut, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (mem_emitBelLutFasm .B cfg.blut idx))))
  · simp only [emitSliceFasm, SliceLConfig.getLut, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (mem_emitBelLutFasm .C cfg.clut idx)))
  · simp only [emitSliceFasm, SliceLConfig.getLut, List.mem_append]
    exact Or.inl (Or.inr (mem_emitBelLutFasm .D cfg.dlut idx))

/-- Exact `PRECYINIT` and `CARRY4 DI` control-feature recovery after FASM → CRAM lowering. -/
theorem fasm_ctrl_roundtrip (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (cfg : SliceLConfig) (initMem : FrameMem) :
    let mem := fasmToFrames db (emitSliceFasm cfg) initMem
    readFeature db mem .precyinitC0 = (cfg.precyinit == .cy0) ∧
    readFeature db mem .precyinitC1 = (cfg.precyinit == .cy1) ∧
    readFeature db mem .precyinitAx = (cfg.precyinit == .axPin) ∧
    readFeature db mem (.carry4DiO5 .A) = (cfg.diA == .o5) ∧
    readFeature db mem (.carry4DiO5 .B) = (cfg.diB == .o5) ∧
    readFeature db mem (.carry4DiO5 .C) = (cfg.diC == .o5) ∧
    readFeature db mem (.carry4DiO5 .D) = (cfg.diD == .o5) := by
  have hnodup := emitSliceFasm_nodup cfg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup
  · exact readFeature_fasmToFrames_mem_unique db hvalid _ initMem _ _ (by simp [emitSliceFasm]) hnodup

/-- Full lossless SLICEL round-trip: `emitSliceFasm` → `fasmToFrames` → `decodeFramesToSlice`
    recovers the exact `SliceLConfig` for every valid Kintex-7 `SegbitsDb`. -/
theorem fasm_sliceL_roundtrip (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (cfg : SliceLConfig) (initMem : FrameMem) :
    decodeFramesToSlice db (fasmToFrames db (emitSliceFasm cfg) initMem) = cfg := by
  have hA := fasm_lut6_bit_roundtrip db hvalid cfg .A
  have hB := fasm_lut6_bit_roundtrip db hvalid cfg .B
  have hC := fasm_lut6_bit_roundtrip db hvalid cfg .C
  have hD := fasm_lut6_bit_roundtrip db hvalid cfg .D
  have hctrl := fasm_ctrl_roundtrip db hvalid cfg initMem
  rcases hctrl with ⟨hc0, hc1, hax, hdiA, hdiB, hdiC, hdiD⟩
  rcases cfg with ⟨alut, blut, clut, dlut, precyinit, diA, diB, diC, diD⟩
  simp only [decodeFramesToSlice]
  have eqA : bitVecOfFn 64 (fun idx =>
      readFeature db
        (fasmToFrames db (emitSliceFasm { alut, blut, clut, dlut, precyinit, diA, diB, diC, diD }) initMem)
        (FasmFeature.lutInit .A idx)) = alut := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bitVecOfFn 64 _ i hi]
    simpa [SliceLConfig.getLut] using hA ⟨i, hi⟩ initMem
  have eqB : bitVecOfFn 64 (fun idx =>
      readFeature db
        (fasmToFrames db (emitSliceFasm { alut, blut, clut, dlut, precyinit, diA, diB, diC, diD }) initMem)
        (FasmFeature.lutInit .B idx)) = blut := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bitVecOfFn 64 _ i hi]
    simpa [SliceLConfig.getLut] using hB ⟨i, hi⟩ initMem
  have eqC : bitVecOfFn 64 (fun idx =>
      readFeature db
        (fasmToFrames db (emitSliceFasm { alut, blut, clut, dlut, precyinit, diA, diB, diC, diD }) initMem)
        (FasmFeature.lutInit .C idx)) = clut := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bitVecOfFn 64 _ i hi]
    simpa [SliceLConfig.getLut] using hC ⟨i, hi⟩ initMem
  have eqD : bitVecOfFn 64 (fun idx =>
      readFeature db
        (fasmToFrames db (emitSliceFasm { alut, blut, clut, dlut, precyinit, diA, diB, diC, diD }) initMem)
        (FasmFeature.lutInit .D idx)) = dlut := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_bitVecOfFn 64 _ i hi]
    simpa [SliceLConfig.getLut] using hD ⟨i, hi⟩ initMem
  rw [eqA, eqB, eqC, eqD, hc0, hc1, hax, hdiA, hdiB, hdiC, hdiD]
  cases precyinit <;> cases diA <;> cases diB <;> cases diC <;> cases diD <;> rfl

/-- Single-bit CRAM frame isolation: toggling a single feature `f` in CRAM memory
    leaves every other physical `BitCoord` strictly unchanged. -/
theorem fasm_frame_isolation (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (mem : FrameMem) (f1 f2 : FasmFeature) (v : Bool) (hne : f1 ≠ f2) :
    writeFeature db mem f1 v (db.lookup f2).coord = mem (db.lookup f2).coord := by
  have hcne : (db.lookup f2).coord ≠ (db.lookup f1).coord := by
    intro heq
    exact hne (hvalid.injective f1 f2 heq.symm)
  have hbeq : ((db.lookup f2).coord == (db.lookup f1).coord) = false := beq_false_of_ne hcne
  unfold writeFeature
  simp [hbeq]

/-- End-to-end semantic preservation: lowering any `SliceLConfig` through FASM and
    CRAM frames and reading it back into hardware preserves exact `evalSliceL` behavior
    (all 4 `LUT6_2` `O5`/`O6` outputs and `CARRY4` `O[3:0]`/`CO[3:0]`). -/
theorem fasm_end_to_end_lut6_carry4_semantic_preservation
    (db : SegbitsDb) (hvalid : SegbitsDbValid db)
    (cfg : SliceLConfig) (inp : SliceLInputs) (initMem : FrameMem) :
    evalSliceL (decodeFramesToSlice db (fasmToFrames db (emitSliceFasm cfg) initMem)) inp =
      evalSliceL cfg inp := by
  rw [fasm_sliceL_roundtrip db hvalid cfg initMem]

/-! ### Concrete Kintex-7 `CLBLL_L` SLICEL Segbits Database Instance -/

/-- Concrete Kintex-7 `CLBLL_L` SLICEL segbits mapping:
    - `ALUT.INIT[0..63]` → frames `28..31`, bits `0..15` (4 frames × 16 bits, active-high)
    - `BLUT.INIT[0..63]` → frames `28..31`, bits `16..31` (active-high)
    - `CLUT.INIT[0..63]` → frames `28..31`, bits `32..47` (active-high)
    - `DLUT.INIT[0..63]` → frames `28..31`, bits `48..63` (active-high)
    - `PRECYINIT` (`C0`/`C1`/`AX`) → frame `26`, bits `10..12` (`C0` active-low `!26_10`)
    - `CARRY4.ACY0..DCY0` (`O5` select) → frame `27`, bits `0..3` (active-high) -/
def kintex7SliceLDb : SegbitsDb where
  lookup := fun f =>
    match f with
    | .lutInit .A idx =>
      { coord := { frame := 28 + idx.val / 16, bit := idx.val % 16 }, inverted := false }
    | .lutInit .B idx =>
      { coord := { frame := 28 + idx.val / 16, bit := 16 + idx.val % 16 }, inverted := false }
    | .lutInit .C idx =>
      { coord := { frame := 28 + idx.val / 16, bit := 32 + idx.val % 16 }, inverted := false }
    | .lutInit .D idx =>
      { coord := { frame := 28 + idx.val / 16, bit := 48 + idx.val % 16 }, inverted := false }
    | .precyinitC0 =>
      { coord := { frame := 26, bit := 10 }, inverted := true }
    | .precyinitC1 =>
      { coord := { frame := 26, bit := 11 }, inverted := false }
    | .precyinitAx =>
      { coord := { frame := 26, bit := 12 }, inverted := false }
    | .carry4DiO5 .A =>
      { coord := { frame := 27, bit := 0 }, inverted := false }
    | .carry4DiO5 .B =>
      { coord := { frame := 27, bit := 1 }, inverted := false }
    | .carry4DiO5 .C =>
      { coord := { frame := 27, bit := 2 }, inverted := false }
    | .carry4DiO5 .D =>
      { coord := { frame := 27, bit := 3 }, inverted := false }

/-- Proof that the concrete Kintex-7 `CLBLL_L` SLICEL segbits database is collision-free
    and within the 36-frame × 3,232-bit CLB tile bounds. -/
theorem kintex7SliceLDb_valid : SegbitsDbValid kintex7SliceLDb where
  injective := by
    intro f1 f2 h
    cases f1 with
    | lutInit b1 i1 =>
      cases f2 with
      | lutInit b2 i2 =>
        cases b1 <;> cases b2 <;> simp [kintex7SliceLDb] at h <;>
          try (rcases h with ⟨hfr, hbit⟩; omega)
        all_goals
          rcases h with ⟨hfr, hbit⟩
          have hi : i1.val = i2.val := by omega
          exact congrArg (FasmFeature.lutInit _) (Fin.ext hi)
      | precyinitC0 => cases b1 <;> simp [kintex7SliceLDb] at h <;> omega
      | precyinitC1 => cases b1 <;> simp [kintex7SliceLDb] at h <;> omega
      | precyinitAx => cases b1 <;> simp [kintex7SliceLDb] at h <;> omega
      | carry4DiO5 b2 => cases b1 <;> cases b2 <;> simp [kintex7SliceLDb] at h <;> omega
    | precyinitC0 =>
      cases f2 with
      | lutInit b2 i2 => cases b2 <;> simp [kintex7SliceLDb] at h <;> omega
      | precyinitC0 => rfl
      | precyinitC1 => simp [kintex7SliceLDb] at h
      | precyinitAx => simp [kintex7SliceLDb] at h
      | carry4DiO5 b2 => cases b2 <;> simp [kintex7SliceLDb] at h
    | precyinitC1 =>
      cases f2 with
      | lutInit b2 i2 => cases b2 <;> simp [kintex7SliceLDb] at h <;> omega
      | precyinitC0 => simp [kintex7SliceLDb] at h
      | precyinitC1 => rfl
      | precyinitAx => simp [kintex7SliceLDb] at h
      | carry4DiO5 b2 => cases b2 <;> simp [kintex7SliceLDb] at h
    | precyinitAx =>
      cases f2 with
      | lutInit b2 i2 => cases b2 <;> simp [kintex7SliceLDb] at h <;> omega
      | precyinitC0 => simp [kintex7SliceLDb] at h
      | precyinitC1 => simp [kintex7SliceLDb] at h
      | precyinitAx => rfl
      | carry4DiO5 b2 => cases b2 <;> simp [kintex7SliceLDb] at h
    | carry4DiO5 b1 =>
      cases f2 with
      | lutInit b2 i2 => cases b1 <;> cases b2 <;> simp [kintex7SliceLDb] at h <;> omega
      | precyinitC0 => cases b1 <;> simp [kintex7SliceLDb] at h
      | precyinitC1 => cases b1 <;> simp [kintex7SliceLDb] at h
      | precyinitAx => cases b1 <;> simp [kintex7SliceLDb] at h
      | carry4DiO5 b2 => cases b1 <;> cases b2 <;> simp [kintex7SliceLDb] at h <;> rfl
  frame_bound := by
    intro f
    cases f with
    | lutInit b i => cases b <;> simp [kintex7SliceLDb] <;> omega
    | precyinitC0 => simp [kintex7SliceLDb]
    | precyinitC1 => simp [kintex7SliceLDb]
    | precyinitAx => simp [kintex7SliceLDb]
    | carry4DiO5 b => cases b <;> simp [kintex7SliceLDb]
  bit_bound := by
    intro f
    cases f with
    | lutInit b i => cases b <;> simp [kintex7SliceLDb] <;> omega
    | precyinitC0 => simp [kintex7SliceLDb]
    | precyinitC1 => simp [kintex7SliceLDb]
    | precyinitAx => simp [kintex7SliceLDb]
    | carry4DiO5 b => cases b <;> simp [kintex7SliceLDb]

/-- Concrete end-to-end Kintex-7 bitstream-to-adder theorem: compiling `adderSliceLConfig`
    with `kintex7SliceLDb` into CRAM frames and executing the decoded hardware slice
    computes exact 4-bit binary addition with carry-out. -/
theorem kintex7_fasm_adder_end_to_end_sound (a0 a1 a2 a3 b0 b1 b2 b3 cin : Bool) :
    let frames := fasmToFrames kintex7SliceLDb (emitSliceFasm (adderSliceLConfig .cin)) FrameMem.empty
    let hwCfg := decodeFramesToSlice kintex7SliceLDb frames
    let out := evalSliceL hwCfg (mkAdderSliceLInputs a0 a1 a2 a3 b0 b1 b2 b3 cin)
    out.carry.sumNat + 16 * boolToNat out.carry.co3 =
      bits4ToNat a0 a1 a2 a3 + bits4ToNat b0 b1 b2 b3 + boolToNat cin := by
  simp only
  rw [fasm_sliceL_roundtrip kintex7SliceLDb kintex7SliceLDb_valid]
  exact sliceL_adder_end_to_end_sound a0 a1 a2 a3 b0 b1 b2 b3 cin

/-! ## Section 6: Five Concrete Negative-Control Refutation Theorems -/

/-- Buggy MSB-first LUT6 indexing (`I0` given weight 32 instead of weight 1). -/
def buggyMsbFirstIndex (x : Lut6In) : Fin 64 :=
  ⟨32 * boolToNat x.i0 + 16 * boolToNat x.i1 + 8 * boolToNat x.i2 +
   4 * boolToNat x.i3 + 2 * boolToNat x.i4 + boolToNat x.i5, by
    have h0 := boolToNat_le_one x.i0
    have h1 := boolToNat_le_one x.i1
    have h2 := boolToNat_le_one x.i2
    have h3 := boolToNat_le_one x.i3
    have h4 := boolToNat_le_one x.i4
    have h5 := boolToNat_le_one x.i5
    omega⟩

/-- Negative Control 1: Swapping `I0..I5` bit-ordering (MSB-first vs UG474 LSB-first)
    is unsound — evaluating a synthesized `I0` projection LUT yields `false` when `I0 = true`. -/
theorem neg_lut6_msb_lsb_swap_unsound :
    ∃ (f : Lut6In → Bool) (x : Lut6In),
      (synthLut6 f).getLsbD (buggyMsbFirstIndex x).val ≠ f x := by
  refine ⟨fun x => x.i0,
          { i0 := true, i1 := false, i2 := false, i3 := false, i4 := false, i5 := false },
          ?_⟩
  have hidx : (buggyMsbFirstIndex
      { i0 := true, i1 := false, i2 := false, i3 := false, i4 := false, i5 := false }).val = 32 := rfl
  rw [hidx]
  unfold synthLut6
  rw [getLsbD_bitVecOfFn 64 _ 32 (by decide)]
  decide

/-- Negative Control 2: In fracturable `LUT6_2` dual-output adder mode (`O5 = A`,
    `O6 = A ⊕ B`), tying `I5 = false` instead of `I5 = true` causes `O6` to read the
    lower 32-bit `O5` table instead of `A ⊕ B`, corrupting propagate `S` on `(A=1, B=1)`. -/
theorem neg_lut6_2_i5_low_corrupts_o6 :
    let x : Lut6In := { i0 := true, i1 := true, i2 := false, i3 := false, i4 := false, i5 := false }
    (evalLut6_2 adderLut6_2Init x).2 ≠ xor x.i0 x.i1 := by
  have hx : ({ i0 := true, i1 := true, i2 := false, i3 := false, i4 := false, i5 := false } : Lut6In) =
      ({ i0 := true, i1 := true, i2 := false, i3 := false, i4 := false } : Lut5In).withI5 false := rfl
  simp only [evalLut6_2]
  rw [hx, lut6_shannon_decomp]
  simp only [Bool.false_eq_true, ↓reduceIte, adderLut6_2Init, lut6Low32_packLut6_2, evalLut5_synthLut5]
  decide

/-- Buggy 2-slice (8-bit) CARRY4 chain that drops the inter-slice `CO[3] → CIN` cascade
    and ties the upper slice's carry-in to `false`. -/
def buggyDropCascadeAdd8 (a b : Nat) (cin : Bool) : Nat × Bool :=
  let lo := nibbleAddCarry4 a b cin true
  let hi := nibbleAddCarry4 (a / 16) (b / 16) false false
  (lo.sumNat + 16 * hi.sumNat, hi.co3)

/-- Negative Control 3: Dropping the inter-slice `CO[3] → CIN` cascade breaks 8-bit
    addition (`0x0F + 0x01 + 0` yields `0x00` instead of `0x10`). -/
theorem neg_carry4_drop_cascade_cin_unsound :
    let res := buggyDropCascadeAdd8 15 1 false
    res.1 + 256 * boolToNat res.2 ≠ (15 % 256) + (1 % 256) + 0 := by
  decide

/-- Buggy segbits database that aliases `ALUT.INIT[0]` and `BLUT.INIT[0]` to the same
    physical CRAM coordinate `(frame := 28, bit := 0)`. -/
def buggyAliasedDb : SegbitsDb where
  lookup := fun f =>
    match f with
    | .lutInit .B ⟨0, _⟩ => { coord := { frame := 28, bit := 0 }, inverted := false }
    | other => kintex7SliceLDb.lookup other

/-- Negative Control 4: A segbits bit-collision between `ALUT.INIT[0]` and `BLUT.INIT[0]`
    corrupts `ALUT.INIT[0]` during `fasmToFrames` and breaks lossless bitstream round-trip. -/
theorem fasmToFrames_append (db : SegbitsDb) (l1 l2 : List FasmLine) (mem : FrameMem) :
    fasmToFrames db (l1 ++ l2) mem = fasmToFrames db l2 (fasmToFrames db l1 mem) := by
  simp [fasmToFrames, List.foldl_append]

theorem fasmToFrames_coord_preserved (db : SegbitsDb) (lines : List FasmLine) (mem : FrameMem)
    (c : BitCoord) (hnot : ∀ p ∈ lines, (db.lookup p.1).coord ≠ c) :
    fasmToFrames db lines mem c = mem c := by
  induction lines generalizing mem with
  | nil => rfl
  | cons hd tl ih =>
    rw [fasmToFrames_cons]
    have hhd : (db.lookup hd.1).coord ≠ c := hnot hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, (db.lookup p.1).coord ≠ c := fun p hp => hnot p (List.mem_cons_of_mem hd hp)
    rw [ih (writeFeature db mem hd.1 hd.2) htl]
    have hbeq : (c == (db.lookup hd.1).coord) = false := beq_false_of_ne hhd.symm
    unfold writeFeature
    simp [hbeq]

theorem neg_segbits_collision_corrupts_lut_init :
    ∃ cfg : SliceLConfig,
      decodeFramesToSlice buggyAliasedDb
        (fasmToFrames buggyAliasedDb (emitSliceFasm cfg) FrameMem.empty) ≠ cfg := by
  let cfg : SliceLConfig :=
    { alut := 1#64
      blut := 0#64
      clut := 0#64
      dlut := 0#64
      precyinit := .cin
      diA := .xPin, diB := .xPin, diC := .xPin, diD := .xPin }
  refine ⟨cfg, ?_⟩
  intro heq
  have hbit := congrArg (fun c : SliceLConfig => c.alut.getLsbD 0) heq
  simp only [decodeFramesToSlice] at hbit
  rw [getLsbD_bitVecOfFn 64 _ 0 (by decide)] at hbit
  -- Evaluate `readFeature buggyAliasedDb mem (.lutInit .A 0)` = `mem {frame := 28, bit := 0}`
  have hmem_zero :
      fasmToFrames buggyAliasedDb (emitSliceFasm cfg) FrameMem.empty { frame := 28, bit := 0 } = false := by
    simp only [emitSliceFasm, fasmToFrames_append]
    -- Control lines, DLUT, CLUT do not touch (28, 0)
    rw [fasmToFrames_coord_preserved buggyAliasedDb _ _ { frame := 28, bit := 0 }]
    · rw [fasmToFrames_coord_preserved buggyAliasedDb (emitBelLutFasm .D cfg.dlut) _ { frame := 28, bit := 0 }]
      · rw [fasmToFrames_coord_preserved buggyAliasedDb (emitBelLutFasm .C cfg.clut) _ { frame := 28, bit := 0 }]
        · -- Now inside `emitBelLutFasm .B cfg.blut`, split head `idx = 0` from tail `idx > 0`
          have hBsplit : emitBelLutFasm .B cfg.blut =
              (FasmFeature.lutInit .B ⟨0, by decide⟩, false) ::
                (List.finRange 64).tail.map (fun idx => (FasmFeature.lutInit .B idx, cfg.blut.getLsbD idx.val)) := by
            have hfin : allFin64 = ⟨0, by decide⟩ :: (List.finRange 64).tail := rfl
            have hblut0 : cfg.blut.getLsbD 0 = false := by decide
            simp only [emitBelLutFasm, hfin, List.map_cons, hblut0]
          rw [hBsplit, fasmToFrames_cons]
          rw [fasmToFrames_coord_preserved buggyAliasedDb _ _ { frame := 28, bit := 0 }]
          · have hlkB0 : buggyAliasedDb.lookup (FasmFeature.lutInit .B ⟨0, by decide⟩) =
                { coord := { frame := 28, bit := 0 }, inverted := false } := rfl
            unfold writeFeature
            rw [hlkB0]
            rfl
          · intro p hp
            rcases List.mem_map.mp hp with ⟨idx, hidx, rfl⟩
            have hne0 : idx.val ≠ 0 := by
              have hnodup := List.nodup_finRange 64
              have hfin : List.finRange 64 = ⟨0, by decide⟩ :: (List.finRange 64).tail := rfl
              rw [hfin, List.nodup_cons] at hnodup
              intro h0
              apply hnodup.1
              have : idx = ⟨0, by decide⟩ := Fin.ext h0
              rwa [← this]
            cases idx with
            | mk iv ilt =>
              cases iv with
              | zero => exact False.elim (hne0 rfl)
              | succ j =>
                simp only [buggyAliasedDb, kintex7SliceLDb]
                intro hcoord
                have hbit_eq : 16 + (j + 1) % 16 = 0 := congrArg BitCoord.bit hcoord
                omega
        · intro p hp
          rcases List.mem_map.mp hp with ⟨idx, _, rfl⟩
          simp only [buggyAliasedDb, kintex7SliceLDb]
          intro hcoord
          have hbit_eq : 32 + idx.val % 16 = 0 := congrArg BitCoord.bit hcoord
          omega
      · intro p hp
        rcases List.mem_map.mp hp with ⟨idx, _, rfl⟩
        simp only [buggyAliasedDb, kintex7SliceLDb]
        intro hcoord
        have hbit_eq : 48 + idx.val % 16 = 0 := congrArg BitCoord.bit hcoord
        omega
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [buggyAliasedDb, kintex7SliceLDb]
  have hlkA0 : buggyAliasedDb.lookup (FasmFeature.lutInit .A ⟨0, by decide⟩) =
      { coord := { frame := 28, bit := 0 }, inverted := false } := rfl
  unfold readFeature at hbit
  rw [hlkA0] at hbit
  simp only [Bool.false_eq_true, ↓reduceIte] at hbit
  rw [hmem_zero] at hbit
  have h1 : cfg.alut.getLsbD 0 = true := by decide
  rw [h1] at hbit
  exact Bool.false_ne_true hbit

/-- Buggy CRAM readout that ignores active-low (`inverted = true`) segbit polarity tags. -/
def buggyReadFeatureNoInvert (db : SegbitsDb) (mem : FrameMem) (f : FasmFeature) : Bool :=
  mem (db.lookup f).coord

/-- Negative Control 5: Ignoring the active-low (`!frame_bit`) polarity tag on
    `PRECYINIT.C0` inverts the decoded feature state after FASM lowering. -/
theorem neg_missing_active_low_polarity_unsound :
    let cfg := adderSliceLConfig .cy0
    let mem := fasmToFrames kintex7SliceLDb (emitSliceFasm cfg) FrameMem.empty
    buggyReadFeatureNoInvert kintex7SliceLDb mem .precyinitC0 ≠ true := by
  have h := (fasm_ctrl_roundtrip kintex7SliceLDb kintex7SliceLDb_valid
    (adderSliceLConfig .cy0) FrameMem.empty).1
  simp only [readFeature, kintex7SliceLDb, adderSliceLConfig, beq_self_eq_true, ↓reduceIte] at h
  simp only [buggyReadFeatureNoInvert, kintex7SliceLDb, adderSliceLConfig]
  intro htrue
  rw [htrue] at h
  contradiction

/-! ## Section 7: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- Master Soundness Theorem for OpenXC7 Kintex-7 LUT6 INIT-64 Truth-Table &
    CARRY4 Ripple-Chain FASM Feature-to-Bitstream Mapping. -/
theorem master_openxc7_lut6_carry4_fasm_bitmap_soundness :
    -- (1) LUT6 INIT-64 synthesis completeness & uniqueness
    (∀ (f : Lut6In → Bool) (x : Lut6In), evalLut6 (synthLut6 f) x = f x) ∧
    (∀ (init : BitVec 64), synthLut6 (evalLut6 init) = init) ∧
    -- (2) Fracturable LUT6_2 Shannon decomposition & dual-output O5/O6 soundness
    (∀ (init : BitVec 64) (x5 : Lut5In) (i5 : Bool),
      evalLut6 init (x5.withI5 i5) =
        if i5 then evalLut5 (lut6High32 init) x5 else evalLut5 (lut6Low32 init) x5) ∧
    (∀ (f5 f6 : Lut5In → Bool) (x5 : Lut5In),
      evalLut6_2 (packLut6_2 (synthLut5 f5) (synthLut5 f6)) (x5.withI5 true) = (f5 x5, f6 x5)) ∧
    -- (3) Physical pin-swapping (Perm6) INIT-64 invariance
    (∀ (π : Perm6) (init : BitVec 64) (x : Lut6In),
      evalLut6 (permuteInit64 π init) (permuteLut6In π x) = evalLut6 init x) ∧
    -- (4) Single-CARRY4 4-bit addition & two's-complement subtraction soundness
    (∀ a0 a1 a2 a3 b0 b1 b2 b3 cin useCyinit : Bool,
      let out := evalCarry4 (makeCarry4AddIn a0 a1 a2 a3 b0 b1 b2 b3 cin useCyinit)
      out.sumNat + 16 * boolToNat out.co3 =
        bits4ToNat a0 a1 a2 a3 + bits4ToNat b0 b1 b2 b3 + boolToNat cin) ∧
    (∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      let out := evalCarry4 (makeCarry4AddIn a0 a1 a2 a3 (!b0) (!b1) (!b2) (!b3) true true)
      out.sumNat + 16 * boolToNat out.co3 =
        bits4ToNat a0 a1 a2 a3 + (15 - bits4ToNat b0 b1 b2 b3) + 1) ∧
    -- (5) Arbitrary-width n-slice cascaded CARRY4 chain (4*n-bit ripple adder) soundness
    (∀ (n a b : Nat) (cin isBottom : Bool),
      let res := evalCarry4Chain n a b cin isBottom
      res.1 + (2 ^ (4 * n)) * boolToNat res.2 =
        a % (2 ^ (4 * n)) + b % (2 ^ (4 * n)) + boolToNat cin) ∧
    -- (6) End-to-end physical SLICEL (4× LUT6_2 → CARRY4) adder soundness
    (∀ a0 a1 a2 a3 b0 b1 b2 b3 cin : Bool,
      let out := evalSliceL (adderSliceLConfig .cin)
        (mkAdderSliceLInputs a0 a1 a2 a3 b0 b1 b2 b3 cin)
      out.carry.sumNat + 16 * boolToNat out.carry.co3 =
        bits4ToNat a0 a1 a2 a3 + bits4ToNat b0 b1 b2 b3 + boolToNat cin) ∧
    -- (7) Valid Kintex-7 SegbitsDb, lossless FASM→CRAM round-trip, frame isolation,
    --     and end-to-end bitstream semantic preservation
    (SegbitsDbValid kintex7SliceLDb ∧
     (∀ (db : SegbitsDb), SegbitsDbValid db →
       ∀ (cfg : SliceLConfig) (initMem : FrameMem),
         decodeFramesToSlice db (fasmToFrames db (emitSliceFasm cfg) initMem) = cfg) ∧
     (∀ (db : SegbitsDb), SegbitsDbValid db →
       ∀ (mem : FrameMem) (f1 f2 : FasmFeature) (v : Bool), f1 ≠ f2 →
         writeFeature db mem f1 v (db.lookup f2).coord = mem (db.lookup f2).coord) ∧
     (∀ (db : SegbitsDb), SegbitsDbValid db →
       ∀ (cfg : SliceLConfig) (inp : SliceLInputs) (initMem : FrameMem),
         evalSliceL (decodeFramesToSlice db (fasmToFrames db (emitSliceFasm cfg) initMem)) inp =
           evalSliceL cfg inp)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalLut6_synthLut6
  · exact synthLut6_evalLut6
  · exact lut6_shannon_decomp
  · exact lut6_2_fracturable_dual_sound
  · exact evalLut6_permuteInit64_sound
  · exact carry4_add4_sound
  · exact carry4_sub4_sound
  · exact carry4Chain_add_sound
  · exact sliceL_adder_end_to_end_sound
  · refine ⟨kintex7SliceLDb_valid, ?_, ?_, ?_⟩
    · intro db hvalid cfg initMem
      exact fasm_sliceL_roundtrip db hvalid cfg initMem
    · intro db hvalid mem f1 f2 v hne
      exact fasm_frame_isolation db hvalid mem f1 f2 v hne
    · intro db hvalid cfg inp initMem
      exact fasm_end_to_end_lut6_carry4_semantic_preservation db hvalid cfg inp initMem

end ZedVerify.OpenXc7Lut6Carry4FasmBitMapSound

#print axioms ZedVerify.OpenXc7Lut6Carry4FasmBitMapSound.master_openxc7_lut6_carry4_fasm_bitmap_soundness
