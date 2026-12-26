/-
  Wave 93 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w93_lean_03_carry4_width`)
  Repository: ZedPL/zedc
  Module: verify/lean/w93/Kintex7Carry4ExactWidthSound.lean

  Kintex-7 `CARRY4` Exact-Width Arbitrary N-Bit Addition & Subtraction Soundness:
  Formalizes and machine-proves bit-exact correctness of arbitrary N-bit addition
  and subtraction lowered to `ceil(N / 4) = (N + 3) / 4` cascaded Xilinx Kintex-7
  `CARRY4` primitives (UG474: `S = A ^ B`, `DI = A`, `O = S ^ C`,
  `CO = mux(S, C, DI)`), proved universally for ALL bit widths `N : Nat` including
  non-multiples of 4 (1-, 2-, 3-, 5-, 6-, 7-, 9-, 13-bit, etc.).

  Contents:
    1. Exact-Width Slice Geometry (`numSlices`, `topSliceIdx`, `topLaneIdx`)
       and LSB-First Bit-Stream / `BitVec N` Valuation Algebra (`b2n`, `evalBits`,
       `ofBits`, complement identity).
    2. Kintex-7 `CARRY4` Primitive Semantics (`xorcy`, `muxcy`, `Carry4SliceIn`,
       `Carry4SliceOut`, `evalCarry4Slice`) with single-bit full-adder identity,
       `DI`-encoding equivalences, and per-lane slice prefix arithmetic.
    3. Multi-Slice Cascaded `CARRY4` Chain (`evalCarry4Chain`, `carryInAt`)
       with slice-boundary composition (`evalCarry4Chain_append`), universal
       bit-level recurrence (`evalCarry4Chain_bit_recurrence`), universal prefix
       arithmetic invariant (`evalCarry4Chain_prefix_arith`), and upper-lane
       padding non-interference (`evalCarry4Chain_pad_invariant`).
    4. Exact-Width N-Bit Lowering (`lowerCarry4Add`, `lowerCarry4Sub`,
       `lowerCarry4Arith`) and Full Soundness Theorems:
         - Unsigned exact arithmetic (`lowerCarry4Add_nat_exact`,
           `lowerCarry4Add_bv_exact`, `lowerCarry4Add_cout_iff`,
           `lowerCarry4Add_bit_exact`).
         - Two's-complement subtraction (`lowerCarry4Sub_nat_exact`,
           `lowerCarry4Sub_bv_exact`, `lowerCarry4Sub_noborrow_iff`,
           `lowerCarry4Sub_exact_nat_of_ge`).
         - Signed two's-complement values and hardware overflow flag
           `V = CO[N-1] ^ CO[N-2]` (`lowerCarry4Add_toInt_exact`,
           `lowerCarry4Sub_toInt_exact`, `lowerCarry4Add_signed_overflow_iff`,
           `lowerCarry4Sub_signed_overflow_iff`).
         - Non-multiple-of-4 top-slice tap theorem (`lowerCarry4Add_top_slice_tap`,
           `lowerCarry4Sub_top_slice_tap`), specialized corollaries for 3-bit,
           5-bit, and 7-bit widths, and exact analysis of 0-padded `CO[3]` kill
           (addition) vs. propagate (subtraction).
         - Algebraic laws (`lowerCarry4Add_comm`, `lowerCarry4Add_zero_right`,
           `lowerCarry4Sub_self`, `lowerCarry4Sub_add_cancel`).
    5. Eight Concrete Negative Counterexample Theorems (`¬ ...`) refuting
       broken `CARRY4` lowerings (tapping `CO[3]` on 3/5/7-bit adders, floor
       slice count `N / 4`, broken inter-slice `CO[3] -> CI` cascade, missing
       `CYINIT = 1` on subtraction, wrong `DI = S`, swapped `MUXCY` polarity).
    6. Executable Kernel-Reduced Witnesses (`decide` / `rfl`) including
       exhaustive 3-bit verification (all 128 add + 128 sub inputs) and concrete
       witnesses for 1-, 2-, 3-, 4-, 5-, 6-, 7-, 8-, 13-, 16-, and 32-bit widths.
    7. Master Soundness Theorem (`kintex7_carry4_exact_width_master_soundness`).

  ABSOLUTE ZERO-TRUST GUARANTEE:
    Pure core Lean 4 only. Zero external imports, zero `sorry`, zero `admit`,
    zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace Kintex7Carry4ExactWidthSound

-- ============================================================================
-- SECTION 1: EXACT-WIDTH SLICE GEOMETRY & BIT-VALUATION ALGEBRA
-- ============================================================================

/-- Boolean-to-natural bit value (`false ↦ 0`, `true ↦ 1`). -/
@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_false : b2n false = 0 := rfl
theorem b2n_true : b2n true = 1 := rfl

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

theorem b2n_lt_two (b : Bool) : b2n b < 2 := by
  cases b <;> decide

theorem b2n_not (b : Bool) : b2n (!b) = 1 - b2n b := by
  cases b <;> rfl

theorem b2n_add_not (b : Bool) : b2n b + b2n (!b) = 1 := by
  cases b <;> rfl

theorem b2n_eq_one_iff (b : Bool) : b2n b = 1 ↔ b = true := by
  cases b <;> simp [b2n]

theorem b2n_eq_zero_iff (b : Bool) : b2n b = 0 ↔ b = false := by
  cases b <;> simp [b2n]

/-- Number of Kintex-7 `CARRY4` slices required for an `n`-bit datapath: `ceil(n / 4)`. -/
@[inline] def numSlices (n : Nat) : Nat := (n + 3) / 4

/-- Index of the top (MSB) `CARRY4` slice for a non-zero width `n`. -/
@[inline] def topSliceIdx (n : Nat) : Nat := (n - 1) / 4

/-- Lane index (`0..3`) of the MSB inside the top `CARRY4` slice for `n > 0`. -/
@[inline] def topLaneIdx (n : Nat) : Nat := (n - 1) % 4

theorem numSlices_zero : numSlices 0 = 0 := rfl
theorem numSlices_one : numSlices 1 = 1 := rfl
theorem numSlices_two : numSlices 2 = 1 := rfl
theorem numSlices_three : numSlices 3 = 1 := rfl
theorem numSlices_four : numSlices 4 = 1 := rfl
theorem numSlices_five : numSlices 5 = 2 := rfl
theorem numSlices_six : numSlices 6 = 2 := rfl
theorem numSlices_seven : numSlices 7 = 2 := rfl
theorem numSlices_eight : numSlices 8 = 2 := rfl
theorem numSlices_nine : numSlices 9 = 3 := rfl
theorem numSlices_thirteen : numSlices 13 = 4 := rfl

theorem numSlices_ge_width (n : Nat) : n ≤ 4 * numSlices n := by
  unfold numSlices
  omega

theorem numSlices_minimal (n m : Nat) (h : n ≤ 4 * m) : numSlices n ≤ m := by
  unfold numSlices
  omega

theorem numSlices_pad_lt_four (n : Nat) : 4 * numSlices n - n < 4 := by
  unfold numSlices
  omega

theorem numSlices_pos_of_pos {n : Nat} (hn : 0 < n) : 0 < numSlices n := by
  unfold numSlices
  omega

theorem numSlices_mul4 (k : Nat) : numSlices (4 * k) = k := by
  unfold numSlices
  omega

theorem numSlices_mul4_add1 (k : Nat) : numSlices (4 * k + 1) = k + 1 := by
  unfold numSlices
  omega

theorem numSlices_mul4_add2 (k : Nat) : numSlices (4 * k + 2) = k + 1 := by
  unfold numSlices
  omega

theorem numSlices_mul4_add3 (k : Nat) : numSlices (4 * k + 3) = k + 1 := by
  unfold numSlices
  omega

theorem topSliceIdx_lt_numSlices {n : Nat} (hn : 0 < n) : topSliceIdx n < numSlices n := by
  unfold topSliceIdx numSlices
  omega

theorem topSliceIdx_eq_pred_numSlices {n : Nat} (hn : 0 < n) :
    topSliceIdx n + 1 = numSlices n := by
  unfold topSliceIdx numSlices
  omega

theorem topLaneIdx_lt_four (n : Nat) : topLaneIdx n < 4 := by
  unfold topLaneIdx
  omega

theorem topSlice_lane_decomp (n : Nat) :
    4 * topSliceIdx n + topLaneIdx n = n - 1 := by
  unfold topSliceIdx topLaneIdx
  omega

theorem topLaneIdx_lt_three_of_not_mul4 {n : Nat} (hmod : n % 4 ≠ 0) :
    topLaneIdx n < 3 := by
  unfold topLaneIdx
  omega

/-- Out-of-bounds `BitVec.getLsbD` is always `false`. -/
theorem bitVec_getLsbD_ge {n : Nat} (x : BitVec n) (i : Nat) (hi : n ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none hi]
  rfl

/-- LSB-first unsigned natural value of the first `k` bits of bit-stream `f`. -/
def evalBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => evalBits f k + 2 ^ k * b2n (f k)

theorem evalBits_zero (f : Nat → Bool) : evalBits f 0 = 0 := rfl

theorem evalBits_succ (f : Nat → Bool) (k : Nat) :
    evalBits f (k + 1) = evalBits f k + 2 ^ k * b2n (f k) := rfl

theorem evalBits_lt_pow (f : Nat → Bool) (k : Nat) : evalBits f k < 2 ^ k := by
  induction k with
  | zero => simp [evalBits]
  | succ k ih =>
    simp only [evalBits, Nat.pow_succ]
    have hmul : 2 ^ k * b2n (f k) ≤ 2 ^ k := by
      cases f k <;> simp [b2n]
    omega

theorem evalBits_eq_of_agree {f g : Nat → Bool} {k : Nat}
    (h : ∀ i, i < k → f i = g i) : evalBits f k = evalBits g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evalBits]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem evalBits_add_split (f : Nat → Bool) (k m : Nat) :
    evalBits f (k + m) = evalBits f k + 2 ^ k * evalBits (fun i => f (k + i)) m := by
  induction m with
  | zero => simp [evalBits]
  | succ m ih =>
    rw [← Nat.add_assoc, evalBits_succ, ih, evalBits_succ, Nat.mul_add]
    have hpow : 2 ^ (k + m) = 2 ^ k * 2 ^ m := Nat.pow_add 2 k m
    rw [hpow, Nat.mul_assoc, Nat.add_assoc]

theorem evalBits_zero_ext {f : Nat → Bool} {n m : Nat}
    (hzero : ∀ i, n ≤ i → f i = false) (hnm : n ≤ m) :
    evalBits f m = evalBits f n := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn
    rfl
  | succ m ih =>
    by_cases hlt : n ≤ m
    · rw [evalBits_succ, ih hlt, hzero m hlt, b2n_false, Nat.mul_zero, Nat.add_zero]
    · have heq : n = m + 1 := by omega
      subst heq
      rfl

/-- Exact bit extraction from `evalBits`: `((evalBits f k) / 2^i) % 2 = b2n (f i)` for `i < k`. -/
theorem evalBits_div_pow_mod2 (f : Nat → Bool) (k i : Nat) (hi : i < k) :
    (evalBits f k / 2 ^ i) % 2 = b2n (f i) := by
  have hsplit : k = i + (1 + (k - i - 1)) := by omega
  rw [hsplit, evalBits_add_split]
  have hlt : evalBits f i < 2 ^ i := evalBits_lt_pow f i
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [evalBits_add_split]
  simp only [evalBits, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  rw [Nat.pow_one]
  have hmod : (b2n (f i) + 2 * evalBits (fun j => f (i + (1 + j))) (k - i - 1)) % 2 =
      b2n (f i) % 2 := by
    omega
  rw [hmod]
  cases f i <;> rfl

/-- Reconstruction of a `BitVec n` from an LSB-first bit function. -/
def ofBits (f : Nat → Bool) (n : Nat) : BitVec n :=
  BitVec.ofNat n (evalBits f n)

theorem ofBits_toNat (f : Nat → Bool) (n : Nat) :
    (ofBits f n).toNat = evalBits f n := by
  unfold ofBits
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (evalBits_lt_pow f n)

theorem ofBits_getLsbD (f : Nat → Bool) (n i : Nat) :
    (ofBits f n).getLsbD i = if i < n then f i else false := by
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    rw [BitVec.getLsbD_eq_getElem?_getD]
    have htest : (ofBits f n).toNat.testBit i = f i := by
      rw [ofBits_toNat, Nat.testBit_eq_decide_div_mod_eq, evalBits_div_pow_mod2 f n i hi]
      cases f i <;> rfl
    rw [← htest, BitVec.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · simp only [hi, ↓reduceIte]
    exact bitVec_getLsbD_ge (ofBits f n) i (Nat.le_of_not_lt hi)

theorem evalBits_getLsbD_eq_toNat {n : Nat} (x : BitVec n) :
    evalBits (fun i => x.getLsbD i) n = x.toNat := by
  have hbv : ofBits (fun i => x.getLsbD i) n = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [ofBits_getLsbD]
    simp [hi]
  rw [← ofBits_toNat, hbv]

/-- Prefix bit valuation of a `BitVec n` equals `x.toNat % 2 ^ k` for all `k ≤ n`. -/
theorem evalBits_getLsbD_prefix {n : Nat} (x : BitVec n) (k : Nat) (hk : k ≤ n) :
    evalBits (fun i => x.getLsbD i) k = x.toNat % 2 ^ k := by
  have htot := evalBits_getLsbD_eq_toNat x
  have hsplit : evalBits (fun i => x.getLsbD i) n =
                evalBits (fun i => x.getLsbD i) (k + (n - k)) := by
    congr 1
    omega
  rw [hsplit, evalBits_add_split] at htot
  rw [← htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (evalBits_lt_pow _ k)]

theorem evalBits_not_add_self (f : Nat → Bool) (k : Nat) :
    evalBits (fun i => !(f i)) k + evalBits f k + 1 = 2 ^ k := by
  induction k with
  | zero => simp [evalBits]
  | succ k ih =>
    simp only [evalBits, Nat.pow_succ]
    have h1 : b2n (!(f k)) + b2n (f k) = 1 := by cases f k <;> rfl
    have hmul : 2 ^ k * b2n (!(f k)) + 2 ^ k * b2n (f k) = 2 ^ k := by
      rw [← Nat.mul_add, h1, Nat.mul_one]
    omega

theorem evalBits_bitVec_not_add {n : Nat} (x : BitVec n) :
    evalBits (fun i => !(x.getLsbD i)) n + x.toNat + 1 = 2 ^ n := by
  have h := evalBits_not_add_self (fun i => x.getLsbD i) n
  rw [evalBits_getLsbD_eq_toNat] at h
  exact h

theorem evalBits_bitVec_not_eq {n : Nat} (x : BitVec n) :
    evalBits (fun i => !(x.getLsbD i)) n = 2 ^ n - 1 - x.toNat := by
  have h := evalBits_bitVec_not_add x
  have hlt : x.toNat < 2 ^ n := x.isLt
  omega

-- ============================================================================
-- SECTION 2: KINTEX-7 CARRY4 PRIMITIVE SEMANTICS (UG474)
-- ============================================================================

/-- Xilinx 7-series `XORCY` gate: sum output `O = S ^ C`. -/
@[inline] def xorcy (s c : Bool) : Bool := xor s c

/-- Xilinx 7-series `MUXCY` gate: carry output `CO = mux(S, C, DI) = if S then C else DI`. -/
@[inline] def muxcy (s c di : Bool) : Bool := if s then c else di

/-- Fundamental single-bit full-adder identity for Kintex-7 `CARRY4` with `S = A ^ B`, `DI = A`. -/
theorem carry4_bit_arith (a b cin : Bool) :
    b2n (xorcy (xor a b) cin) + 2 * b2n (muxcy (xor a b) cin a) =
      b2n a + b2n b + b2n cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- `DI = B` produces the identical `MUXCY` carry bit as `DI = A` when `S = A ^ B`. -/
theorem muxcy_di_equiv_b (a b cin : Bool) :
    muxcy (xor a b) cin b = muxcy (xor a b) cin a := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- `DI = A ∧ B` produces the identical `MUXCY` carry bit as `DI = A` when `S = A ^ B`. -/
theorem muxcy_di_equiv_and (a b cin : Bool) :
    muxcy (xor a b) cin (a && b) = muxcy (xor a b) cin a := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Single-bit `CARRY4` subtraction identity (`S = A ^ !B`, `DI = A`). -/
theorem carry4_bit_sub_arith (a b cin : Bool) :
    b2n (xorcy (xor a (!b)) cin) + 2 * b2n (muxcy (xor a (!b)) cin a) =
      b2n a + b2n (!b) + b2n cin :=
  carry4_bit_arith a (!b) cin

/-- Input pins of one Xilinx Kintex-7 `CARRY4` primitive (UG474). -/
structure Carry4SliceIn where
  /-- Cascade carry input from previous slice's `CO[3]`. -/
  ci : Bool
  /-- Initial carry input for the bottom slice (`PRECYINIT = CYINIT`). -/
  cyinit : Bool
  /-- `PRECYINIT` mux select: `true` selects `CYINIT` (slice 0), `false` selects `CI` (slice ≥ 1). -/
  useCyinit : Bool
  /-- 4-bit data input bus `DI[3:0]` (generate term `DI = A`). -/
  di : Fin 4 → Bool
  /-- 4-bit select input bus `S[3:0]` (propagate term `S = A ^ B` or `A ^ ~B`). -/
  s : Fin 4 → Bool

/-- Output pins of one Xilinx Kintex-7 `CARRY4` primitive (UG474). -/
structure Carry4SliceOut where
  /-- 4-bit XOR sum output bus `O[3:0]`. -/
  o : Fin 4 → Bool
  /-- 4-bit MUXCY carry-out bus `CO[3:0]`. -/
  co : Fin 4 → Bool

/-- Effective carry-in at lane 0 of a `CARRY4` slice (`PRECYINIT` mux). -/
@[inline] def carry4SliceC0 (inp : Carry4SliceIn) : Bool :=
  if inp.useCyinit then inp.cyinit else inp.ci

/-- Exact combinational evaluation of one Kintex-7 `CARRY4` slice. -/
def evalCarry4Slice (inp : Carry4SliceIn) : Carry4SliceOut :=
  let c0  := carry4SliceC0 inp
  let o0  := xorcy (inp.s 0) c0
  let co0 := muxcy (inp.s 0) c0 (inp.di 0)
  let o1  := xorcy (inp.s 1) co0
  let co1 := muxcy (inp.s 1) co0 (inp.di 1)
  let o2  := xorcy (inp.s 2) co1
  let co2 := muxcy (inp.s 2) co1 (inp.di 2)
  let o3  := xorcy (inp.s 3) co2
  let co3 := muxcy (inp.s 3) co2 (inp.di 3)
  { o := fun j =>
      match j.val with
      | 0 => o0
      | 1 => o1
      | 2 => o2
      | _ => o3
    co := fun j =>
      match j.val with
      | 0 => co0
      | 1 => co1
      | 2 => co2
      | _ => co3 }

theorem evalCarry4Slice_o0 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).o 0 = xorcy (inp.s 0) (carry4SliceC0 inp) := rfl

theorem evalCarry4Slice_co0 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).co 0 = muxcy (inp.s 0) (carry4SliceC0 inp) (inp.di 0) := rfl

theorem evalCarry4Slice_o1 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).o 1 = xorcy (inp.s 1) ((evalCarry4Slice inp).co 0) := rfl

theorem evalCarry4Slice_co1 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).co 1 = muxcy (inp.s 1) ((evalCarry4Slice inp).co 0) (inp.di 1) := rfl

theorem evalCarry4Slice_o2 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).o 2 = xorcy (inp.s 2) ((evalCarry4Slice inp).co 1) := rfl

theorem evalCarry4Slice_co2 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).co 2 = muxcy (inp.s 2) ((evalCarry4Slice inp).co 1) (inp.di 2) := rfl

theorem evalCarry4Slice_o3 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).o 3 = xorcy (inp.s 3) ((evalCarry4Slice inp).co 2) := rfl

theorem evalCarry4Slice_co3 (inp : Carry4SliceIn) :
    (evalCarry4Slice inp).co 3 = muxcy (inp.s 3) ((evalCarry4Slice inp).co 2) (inp.di 3) := rfl

/-- Single-slice exact prefix arithmetic for any active lane count `k ∈ {1, 2, 3, 4}`.
    Crucial for non-multiple-of-4 top slices (e.g. 1, 2, or 3 active lanes). -/
theorem evalCarry4Slice_prefix_arith (inp : Carry4SliceIn) (a b : Nat → Bool)
    (k : Nat) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (hs : ∀ j : Fin 4, j.val < k → inp.s j = xor (a j.val) (b j.val))
    (hdi : ∀ j : Fin 4, j.val < k → inp.di j = a j.val) :
    let out := evalCarry4Slice inp
    evalBits (fun i => if h : i < 4 then out.o ⟨i, h⟩ else false) k +
      2 ^ k * b2n (out.co ⟨k - 1, by omega⟩) =
      evalBits a k + evalBits b k + b2n (carry4SliceC0 inp) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · -- k = 1
    dsimp only [evalBits]
    have h0 := carry4_bit_arith (a 0) (b 0) (carry4SliceC0 inp)
    have hs0 : inp.s 0 = xor (a 0) (b 0) := hs 0 (by decide)
    have hdi0 : inp.di 0 = a 0 := hdi 0 (by decide)
    change 0 + 1 * b2n (xorcy (inp.s 0) (carry4SliceC0 inp)) +
        2 * b2n (muxcy (inp.s 0) (carry4SliceC0 inp) (inp.di 0)) =
      0 + 1 * b2n (a 0) + (0 + 1 * b2n (b 0)) + b2n (carry4SliceC0 inp)
    rw [hs0, hdi0]
    omega
  · -- k = 2
    dsimp only [evalBits]
    have h0 := carry4_bit_arith (a 0) (b 0) (carry4SliceC0 inp)
    have h1 := carry4_bit_arith (a 1) (b 1) ((evalCarry4Slice inp).co 0)
    have hs0 : inp.s 0 = xor (a 0) (b 0) := hs 0 (by decide)
    have hdi0 : inp.di 0 = a 0 := hdi 0 (by decide)
    have hs1 : inp.s 1 = xor (a 1) (b 1) := hs 1 (by decide)
    have hdi1 : inp.di 1 = a 1 := hdi 1 (by decide)
    have hco0 : (evalCarry4Slice inp).co 0 = muxcy (xor (a 0) (b 0)) (carry4SliceC0 inp) (a 0) := by
      rw [evalCarry4Slice_co0, hs0, hdi0]
    change 0 + 1 * b2n (xorcy (inp.s 0) (carry4SliceC0 inp)) +
        2 * b2n (xorcy (inp.s 1) ((evalCarry4Slice inp).co 0)) +
        4 * b2n (muxcy (inp.s 1) ((evalCarry4Slice inp).co 0) (inp.di 1)) =
      0 + 1 * b2n (a 0) + 2 * b2n (a 1) + (0 + 1 * b2n (b 0) + 2 * b2n (b 1)) +
        b2n (carry4SliceC0 inp)
    rw [hs0, hs1, hdi1]
    rw [hco0] at h1 ⊢
    omega
  · -- k = 3
    dsimp only [evalBits]
    have h0 := carry4_bit_arith (a 0) (b 0) (carry4SliceC0 inp)
    have h1 := carry4_bit_arith (a 1) (b 1) ((evalCarry4Slice inp).co 0)
    have h2 := carry4_bit_arith (a 2) (b 2) ((evalCarry4Slice inp).co 1)
    have hs0 : inp.s 0 = xor (a 0) (b 0) := hs 0 (by decide)
    have hdi0 : inp.di 0 = a 0 := hdi 0 (by decide)
    have hs1 : inp.s 1 = xor (a 1) (b 1) := hs 1 (by decide)
    have hdi1 : inp.di 1 = a 1 := hdi 1 (by decide)
    have hs2 : inp.s 2 = xor (a 2) (b 2) := hs 2 (by decide)
    have hdi2 : inp.di 2 = a 2 := hdi 2 (by decide)
    have hco0 : (evalCarry4Slice inp).co 0 = muxcy (xor (a 0) (b 0)) (carry4SliceC0 inp) (a 0) := by
      rw [evalCarry4Slice_co0, hs0, hdi0]
    have hco1 : (evalCarry4Slice inp).co 1 =
        muxcy (xor (a 1) (b 1)) ((evalCarry4Slice inp).co 0) (a 1) := by
      rw [evalCarry4Slice_co1, hs1, hdi1]
    change 0 + 1 * b2n (xorcy (inp.s 0) (carry4SliceC0 inp)) +
        2 * b2n (xorcy (inp.s 1) ((evalCarry4Slice inp).co 0)) +
        4 * b2n (xorcy (inp.s 2) ((evalCarry4Slice inp).co 1)) +
        8 * b2n (muxcy (inp.s 2) ((evalCarry4Slice inp).co 1) (inp.di 2)) =
      0 + 1 * b2n (a 0) + 2 * b2n (a 1) + 4 * b2n (a 2) +
        (0 + 1 * b2n (b 0) + 2 * b2n (b 1) + 4 * b2n (b 2)) + b2n (carry4SliceC0 inp)
    rw [hs0, hs1, hs2, hdi2]
    rw [hco1] at h2 ⊢
    rw [hco0] at h1 h2 ⊢
    omega
  · -- k = 4
    dsimp only [evalBits]
    have h0 := carry4_bit_arith (a 0) (b 0) (carry4SliceC0 inp)
    have h1 := carry4_bit_arith (a 1) (b 1) ((evalCarry4Slice inp).co 0)
    have h2 := carry4_bit_arith (a 2) (b 2) ((evalCarry4Slice inp).co 1)
    have h3 := carry4_bit_arith (a 3) (b 3) ((evalCarry4Slice inp).co 2)
    have hs0 : inp.s 0 = xor (a 0) (b 0) := hs 0 (by decide)
    have hdi0 : inp.di 0 = a 0 := hdi 0 (by decide)
    have hs1 : inp.s 1 = xor (a 1) (b 1) := hs 1 (by decide)
    have hdi1 : inp.di 1 = a 1 := hdi 1 (by decide)
    have hs2 : inp.s 2 = xor (a 2) (b 2) := hs 2 (by decide)
    have hdi2 : inp.di 2 = a 2 := hdi 2 (by decide)
    have hs3 : inp.s 3 = xor (a 3) (b 3) := hs 3 (by decide)
    have hdi3 : inp.di 3 = a 3 := hdi 3 (by decide)
    have hco0 : (evalCarry4Slice inp).co 0 = muxcy (xor (a 0) (b 0)) (carry4SliceC0 inp) (a 0) := by
      rw [evalCarry4Slice_co0, hs0, hdi0]
    have hco1 : (evalCarry4Slice inp).co 1 =
        muxcy (xor (a 1) (b 1)) ((evalCarry4Slice inp).co 0) (a 1) := by
      rw [evalCarry4Slice_co1, hs1, hdi1]
    have hco2 : (evalCarry4Slice inp).co 2 =
        muxcy (xor (a 2) (b 2)) ((evalCarry4Slice inp).co 1) (a 2) := by
      rw [evalCarry4Slice_co2, hs2, hdi2]
    change 0 + 1 * b2n (xorcy (inp.s 0) (carry4SliceC0 inp)) +
        2 * b2n (xorcy (inp.s 1) ((evalCarry4Slice inp).co 0)) +
        4 * b2n (xorcy (inp.s 2) ((evalCarry4Slice inp).co 1)) +
        8 * b2n (xorcy (inp.s 3) ((evalCarry4Slice inp).co 2)) +
        16 * b2n (muxcy (inp.s 3) ((evalCarry4Slice inp).co 2) (inp.di 3)) =
      0 + 1 * b2n (a 0) + 2 * b2n (a 1) + 4 * b2n (a 2) + 8 * b2n (a 3) +
        (0 + 1 * b2n (b 0) + 2 * b2n (b 1) + 4 * b2n (b 2) + 8 * b2n (b 3)) +
        b2n (carry4SliceC0 inp)
    rw [hs0, hs1, hs2, hs3, hdi3]
    rw [hco2] at h3 ⊢
    rw [hco1] at h2 h3 ⊢
    rw [hco0] at h1 h2 h3 ⊢
    omega

-- ============================================================================
-- SECTION 3: CASCADED MULTI-SLICE CARRY4 CHAIN & UNIVERSAL PREFIX INVARIANT
-- ============================================================================

/-- Output state of a cascaded chain of `m` Kintex-7 `CARRY4` slices. -/
structure Carry4ChainOut where
  /-- Flat sum output bus across all `4 * m` lanes (`O[i]`). -/
  oBus : Nat → Bool
  /-- Flat carry output bus across all `4 * m` lanes (`CO[i]`). -/
  coBus : Nat → Bool
  /-- Cascade carry leaving the top slice (`CO[3]` of slice `m - 1`, or `cyinit` when `m = 0`). -/
  topCo3 : Bool

/-- Evaluate a single slice at index `idx` given incoming carry `cin`, using `CYINIT` iff `idx = 0`. -/
def makeSliceIn (sfn difn : Nat → Bool) (idx : Nat) (cin : Bool) : Carry4SliceIn :=
  { ci := cin
    cyinit := cin
    useCyinit := decide (idx = 0)
    di := fun j => difn (4 * idx + j.val)
    s := fun j => sfn (4 * idx + j.val) }

theorem carry4SliceC0_makeSliceIn (sfn difn : Nat → Bool) (idx : Nat) (cin : Bool) :
    carry4SliceC0 (makeSliceIn sfn difn idx cin) = cin := by
  unfold carry4SliceC0 makeSliceIn
  cases h : decide (idx = 0) <;> rfl

/-- Evaluate a cascaded chain of `m` Kintex-7 `CARRY4` slices, wiring `CO[3]` of
    slice `k` directly into `CI` of slice `k + 1`. -/
def evalCarry4Chain (m : Nat) (sfn difn : Nat → Bool) (cyinit : Bool) : Carry4ChainOut :=
  match m with
  | 0 =>
    { oBus := fun _ => false
      coBus := fun _ => false
      topCo3 := cyinit }
  | k + 1 =>
    let prev := evalCarry4Chain k sfn difn cyinit
    let sOut := evalCarry4Slice (makeSliceIn sfn difn k prev.topCo3)
    { oBus := fun i =>
        if _ : i / 4 = k then sOut.o ⟨i % 4, Nat.mod_lt i (by decide)⟩
        else prev.oBus i
      coBus := fun i =>
        if _ : i / 4 = k then sOut.co ⟨i % 4, Nat.mod_lt i (by decide)⟩
        else prev.coBus i
      topCo3 := sOut.co 3 }

/-- The carry entering bit position `i` of a `CARRY4` chain (`cyinit` at bit 0, `coBus (i - 1)` otherwise). -/
@[inline] def carryInAt (coBus : Nat → Bool) (cyinit : Bool) (i : Nat) : Bool :=
  match i with
  | 0 => cyinit
  | j + 1 => coBus j

/-- In a non-empty chain of `k + 1` slices, `topCo3` equals `coBus (4 * k + 3)`. -/
theorem evalCarry4Chain_topCo3_eq (k : Nat) (sfn difn : Nat → Bool) (cyinit : Bool) :
    (evalCarry4Chain (k + 1) sfn difn cyinit).topCo3 =
      (evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k + 3) := by
  have hdiv : (4 * k + 3) / 4 = k := by omega
  have hmod : (4 * k + 3) % 4 = 3 := by omega
  dsimp only [evalCarry4Chain]
  simp only [hdiv, ↓reduceDIte]
  congr 1
  apply Fin.ext
  exact hmod.symm

/-- Adding a slice `(k + 1)` preserves all `oBus` bits in earlier slices `i < 4 * k`. -/
theorem evalCarry4Chain_oBus_prefix (k : Nat) (sfn difn : Nat → Bool) (cyinit : Bool)
    (i : Nat) (hi : i < 4 * k) :
    (evalCarry4Chain (k + 1) sfn difn cyinit).oBus i =
      (evalCarry4Chain k sfn difn cyinit).oBus i := by
  have hne : i / 4 ≠ k := by omega
  dsimp only [evalCarry4Chain]
  simp [hne]

/-- Adding a slice `(k + 1)` preserves all `coBus` bits in earlier slices `i < 4 * k`. -/
theorem evalCarry4Chain_coBus_prefix (k : Nat) (sfn difn : Nat → Bool) (cyinit : Bool)
    (i : Nat) (hi : i < 4 * k) :
    (evalCarry4Chain (k + 1) sfn difn cyinit).coBus i =
      (evalCarry4Chain k sfn difn cyinit).coBus i := by
  have hne : i / 4 ≠ k := by omega
  dsimp only [evalCarry4Chain]
  simp [hne]

/-- Exact slice-lane readout: for `idx < m` and `lane : Fin 4`, `oBus (4*idx + lane)`
    and `coBus (4*idx + lane)` equal the outputs of slice `idx` at `lane`. -/
theorem evalCarry4Chain_slice_readout (m : Nat) (sfn difn : Nat → Bool) (cyinit : Bool)
    (idx : Nat) (hidx : idx < m) (lane : Fin 4) :
    let chain := evalCarry4Chain m sfn difn cyinit
    let cin := (evalCarry4Chain idx sfn difn cyinit).topCo3
    let sOut := evalCarry4Slice (makeSliceIn sfn difn idx cin)
    chain.oBus (4 * idx + lane.val) = sOut.o lane ∧
    chain.coBus (4 * idx + lane.val) = sOut.co lane := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero idx hidx)
  | succ k ih =>
    by_cases heq : idx = k
    · subst heq
      have hdiv : (4 * idx + lane.val) / 4 = idx := by omega
      have hmod : (4 * idx + lane.val) % 4 = lane.val := by omega
      have hfin : (⟨(4 * idx + lane.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = lane :=
        Fin.ext hmod
      constructor
      · dsimp only [evalCarry4Chain]
        simp only [hdiv, ↓reduceDIte, hfin]
      · dsimp only [evalCarry4Chain]
        simp only [hdiv, ↓reduceDIte, hfin]
    · have hlt : idx < k := by omega
      have hpos : 4 * idx + lane.val < 4 * k := by omega
      have hprev := ih hlt
      constructor
      · rw [evalCarry4Chain_oBus_prefix k sfn difn cyinit _ hpos]
        exact hprev.1
      · rw [evalCarry4Chain_coBus_prefix k sfn difn cyinit _ hpos]
        exact hprev.2

/-- Universal bit-level recurrence across all `4 * m` lanes of a cascaded `CARRY4` chain:
    every lane `i < 4 * m` satisfies `O[i] = xorcy(S[i], C[i])` and `CO[i] = muxcy(S[i], C[i], DI[i])`
    where `C[0] = cyinit` and `C[i+1] = CO[i]`. -/
theorem evalCarry4Chain_bit_recurrence (m : Nat) (sfn difn : Nat → Bool) (cyinit : Bool)
    (i : Nat) (hi : i < 4 * m) :
    let chain := evalCarry4Chain m sfn difn cyinit
    let cin := carryInAt chain.coBus cyinit i
    chain.oBus i = xorcy (sfn i) cin ∧
    chain.coBus i = muxcy (sfn i) cin (difn i) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    by_cases hlt : i < 4 * k
    · have hrec := ih hlt
      have ho := evalCarry4Chain_oBus_prefix k sfn difn cyinit i hlt
      have hco := evalCarry4Chain_coBus_prefix k sfn difn cyinit i hlt
      have hcin : carryInAt (evalCarry4Chain (k + 1) sfn difn cyinit).coBus cyinit i =
                  carryInAt (evalCarry4Chain k sfn difn cyinit).coBus cyinit i := by
        cases i with
        | zero => rfl
        | succ j =>
          exact evalCarry4Chain_coBus_prefix k sfn difn cyinit j (by omega)
      dsimp only
      rw [ho, hco, hcin]
      exact hrec
    · -- i is in slice k: 4*k ≤ i < 4*k + 4
      have hlane : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hlane with hm | hm | hm | hm
      · -- Lane 0 of slice k
        have hi_eq : i = 4 * k := by omega
        subst hi_eq
        have hcin : carryInAt (evalCarry4Chain (k + 1) sfn difn cyinit).coBus cyinit (4 * k) =
                    (evalCarry4Chain k sfn difn cyinit).topCo3 := by
          cases k with
          | zero => rfl
          | succ k' =>
            have hidx : 4 * (k' + 1) = (4 * k' + 3) + 1 := by omega
            rw [hidx]
            dsimp only [carryInAt]
            rw [evalCarry4Chain_coBus_prefix (k' + 1) sfn difn cyinit (4 * k' + 3) (by omega)]
            exact (evalCarry4Chain_topCo3_eq k' sfn difn cyinit).symm
        dsimp only
        rw [hcin]
        have hread := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨0, by decide⟩
        simp only [Nat.add_zero] at hread
        rw [hread.1, hread.2]
        change (evalCarry4Slice _).o 0 = _ ∧ (evalCarry4Slice _).co 0 = _
        rw [evalCarry4Slice_o0, evalCarry4Slice_co0, carry4SliceC0_makeSliceIn]
        exact ⟨rfl, rfl⟩
      · -- Lane 1 of slice k
        have hi_eq : i = 4 * k + 1 := by omega
        subst hi_eq
        have hread0 := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨0, by decide⟩
        have hread1 := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨1, by decide⟩
        simp only [Nat.add_zero] at hread0
        dsimp only at hread1 ⊢
        rw [hread1.1, hread1.2]
        change (evalCarry4Slice _).o 1 = xorcy (sfn (4 * k + 1)) ((evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k)) ∧
               (evalCarry4Slice _).co 1 = muxcy (sfn (4 * k + 1)) ((evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k)) (difn (4 * k + 1))
        rw [hread0.2, evalCarry4Slice_o1, evalCarry4Slice_co1]
        exact ⟨rfl, rfl⟩
      · -- Lane 2 of slice k
        have hi_eq : i = 4 * k + 2 := by omega
        subst hi_eq
        have hread1 := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨1, by decide⟩
        have hread2 := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨2, by decide⟩
        dsimp only at hread1 hread2 ⊢
        rw [hread2.1, hread2.2]
        change (evalCarry4Slice _).o 2 = xorcy (sfn (4 * k + 2)) ((evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k + 1)) ∧
               (evalCarry4Slice _).co 2 = muxcy (sfn (4 * k + 2)) ((evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k + 1)) (difn (4 * k + 2))
        rw [hread1.2, evalCarry4Slice_o2, evalCarry4Slice_co2]
        exact ⟨rfl, rfl⟩
      · -- Lane 3 of slice k
        have hi_eq : i = 4 * k + 3 := by omega
        subst hi_eq
        have hread2 := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨2, by decide⟩
        have hread3 := evalCarry4Chain_slice_readout (k + 1) sfn difn cyinit k (Nat.lt_succ_self k) ⟨3, by decide⟩
        dsimp only at hread2 hread3 ⊢
        rw [hread3.1, hread3.2]
        change (evalCarry4Slice _).o 3 = xorcy (sfn (4 * k + 3)) ((evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k + 2)) ∧
               (evalCarry4Slice _).co 3 = muxcy (sfn (4 * k + 3)) ((evalCarry4Chain (k + 1) sfn difn cyinit).coBus (4 * k + 2)) (difn (4 * k + 3))
        rw [hread2.2, evalCarry4Slice_o3, evalCarry4Slice_co3]
        exact ⟨rfl, rfl⟩

/-- Universal prefix arithmetic invariant for ANY `m` slices and ANY bit prefix `k ≤ 4 * m`:
    handles BOTH slice-aligned (`4*m`) and non-multiple-of-4 widths uniformly! -/
theorem evalCarry4Chain_prefix_arith (m k : Nat) (hkm : k ≤ 4 * m)
    (afn bfn sfn difn : Nat → Bool) (cyinit : Bool)
    (hs : ∀ i, i < k → sfn i = xor (afn i) (bfn i))
    (hdi : ∀ i, i < k → difn i = afn i) :
    let chain := evalCarry4Chain m sfn difn cyinit
    evalBits chain.oBus k + 2 ^ k * b2n (carryInAt chain.coBus cyinit k) =
      evalBits afn k + evalBits bfn k + b2n cyinit := by
  induction k with
  | zero =>
    simp [evalBits, carryInAt]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hkm)
      (fun i hi => hs i (Nat.lt_succ_of_lt hi))
      (fun i hi => hdi i (Nat.lt_succ_of_lt hi))
    have hrec := evalCarry4Chain_bit_recurrence m sfn difn cyinit k
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkm)
    dsimp only at ih' hrec ⊢
    have hbit := carry4_bit_arith (afn k) (bfn k)
      (carryInAt (evalCarry4Chain m sfn difn cyinit).coBus cyinit k)
    rw [hs k (Nat.lt_succ_self k), hdi k (Nat.lt_succ_self k)] at hrec
    rw [evalBits_succ (evalCarry4Chain m sfn difn cyinit).oBus k, evalBits_succ afn k, evalBits_succ bfn k]
    dsimp only [carryInAt]
    rw [hrec.1, hrec.2, Nat.pow_succ]
    have hmul_bit :
        2 ^ k * b2n (xorcy (xor (afn k) (bfn k)) (carryInAt (evalCarry4Chain m sfn difn cyinit).coBus cyinit k)) +
        2 ^ k * 2 * b2n (muxcy (xor (afn k) (bfn k)) (carryInAt (evalCarry4Chain m sfn difn cyinit).coBus cyinit k) (afn k)) =
        2 ^ k * (b2n (afn k) + b2n (bfn k) + b2n (carryInAt (evalCarry4Chain m sfn difn cyinit).coBus cyinit k)) := by
      rw [← hbit, Nat.mul_add, Nat.mul_assoc]
    have hmul_dist :
        2 ^ k * (b2n (afn k) + b2n (bfn k) + b2n (carryInAt (evalCarry4Chain m sfn difn cyinit).coBus cyinit k)) =
        2 ^ k * b2n (afn k) + 2 ^ k * b2n (bfn k) + 2 ^ k * b2n (carryInAt (evalCarry4Chain m sfn difn cyinit).coBus cyinit k) := by
      rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Upper-lane padding non-interference: any wiring of unused lanes `i ≥ n` in the top
    `CARRY4` slice cannot affect ANY active output bit `O[i]` or carry bit `CO[i]` for `i < n`. -/
theorem evalCarry4Chain_pad_invariant (m n : Nat) (hnm : n ≤ 4 * m)
    (sfn1 difn1 sfn2 difn2 : Nat → Bool) (cyinit : Bool)
    (hs : ∀ i, i < n → sfn1 i = sfn2 i)
    (hdi : ∀ i, i < n → difn1 i = difn2 i) :
    ∀ i, i < n →
      (evalCarry4Chain m sfn1 difn1 cyinit).oBus i = (evalCarry4Chain m sfn2 difn2 cyinit).oBus i ∧
      (evalCarry4Chain m sfn1 difn1 cyinit).coBus i = (evalCarry4Chain m sfn2 difn2 cyinit).coBus i := by
  intro i hi
  induction i with
  | zero =>
    have h1 := evalCarry4Chain_bit_recurrence m sfn1 difn1 cyinit 0 (Nat.lt_of_lt_of_le hi hnm)
    have h2 := evalCarry4Chain_bit_recurrence m sfn2 difn2 cyinit 0 (Nat.lt_of_lt_of_le hi hnm)
    dsimp only [carryInAt] at h1 h2 ⊢
    rw [h1.1, h2.1, h1.2, h2.2, hs 0 hi, hdi 0 hi]
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_lt hi
    have hprev := ih hj
    have h1 := evalCarry4Chain_bit_recurrence m sfn1 difn1 cyinit (j + 1) (Nat.lt_of_lt_of_le hi hnm)
    have h2 := evalCarry4Chain_bit_recurrence m sfn2 difn2 cyinit (j + 1) (Nat.lt_of_lt_of_le hi hnm)
    dsimp only [carryInAt] at h1 h2 ⊢
    rw [h1.1, h2.1, h1.2, h2.2, hprev.2, hs (j + 1) hi, hdi (j + 1) hi]
    exact ⟨rfl, rfl⟩

/-- Vertical slice-boundary composition: cascading `m1` slices into `m2` slices via
    `topCo3 -> cyinit` equals a single `(m1 + m2)`-slice chain. -/
theorem evalCarry4Chain_append (m1 m2 : Nat) (sfn difn : Nat → Bool) (cyinit : Bool) :
    let c1 := evalCarry4Chain m1 sfn difn cyinit
    let c2 := evalCarry4Chain m2 (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i)) c1.topCo3
    let cAll := evalCarry4Chain (m1 + m2) sfn difn cyinit
    cAll.topCo3 = c2.topCo3 ∧
    (∀ i, i < 4 * m1 → cAll.oBus i = c1.oBus i ∧ cAll.coBus i = c1.coBus i) ∧
    (∀ j, j < 4 * m2 → cAll.oBus (4 * m1 + j) = c2.oBus j ∧ cAll.coBus (4 * m1 + j) = c2.coBus j) := by
  induction m2 with
  | zero =>
    refine ⟨rfl, fun i _ => ⟨rfl, rfl⟩, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    rcases ih with ⟨htop, hlow, hhigh⟩
    have hms : m1 + (k + 1) = (m1 + k) + 1 := Nat.add_assoc m1 k 1
    have hslice_eq :
        evalCarry4Slice (makeSliceIn sfn difn (m1 + k) (evalCarry4Chain (m1 + k) sfn difn cyinit).topCo3) =
        evalCarry4Slice (makeSliceIn (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i)) k
          (evalCarry4Chain k (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i))
            (evalCarry4Chain m1 sfn difn cyinit).topCo3).topCo3) := by
      have hc0 : carry4SliceC0 (makeSliceIn sfn difn (m1 + k) (evalCarry4Chain (m1 + k) sfn difn cyinit).topCo3) =
                 carry4SliceC0 (makeSliceIn (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i)) k
                   (evalCarry4Chain k (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i))
                     (evalCarry4Chain m1 sfn difn cyinit).topCo3).topCo3) := by
        rw [carry4SliceC0_makeSliceIn, carry4SliceC0_makeSliceIn, htop]
      have hs_eq : ∀ j : Fin 4,
          (makeSliceIn sfn difn (m1 + k) (evalCarry4Chain (m1 + k) sfn difn cyinit).topCo3).s j =
          (makeSliceIn (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i)) k
            (evalCarry4Chain k (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i))
              (evalCarry4Chain m1 sfn difn cyinit).topCo3).topCo3).s j := by
        intro j
        dsimp only [makeSliceIn]
        have hidx : 4 * (m1 + k) + j.val = 4 * m1 + (4 * k + j.val) := by omega
        rw [hidx]
      have hdi_eq : ∀ j : Fin 4,
          (makeSliceIn sfn difn (m1 + k) (evalCarry4Chain (m1 + k) sfn difn cyinit).topCo3).di j =
          (makeSliceIn (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i)) k
            (evalCarry4Chain k (fun i => sfn (4 * m1 + i)) (fun i => difn (4 * m1 + i))
              (evalCarry4Chain m1 sfn difn cyinit).topCo3).topCo3).di j := by
        intro j
        dsimp only [makeSliceIn]
        have hidx : 4 * (m1 + k) + j.val = 4 * m1 + (4 * k + j.val) := by omega
        rw [hidx]
      unfold evalCarry4Slice
      simp only [hc0, hs_eq, hdi_eq]
    refine ⟨?_, ?_, ?_⟩
    · -- topCo3
      rw [hms]
      dsimp only [evalCarry4Chain]
      rw [hslice_eq]
    · -- low bits i < 4 * m1
      intro i hi
      rw [hms]
      rw [evalCarry4Chain_oBus_prefix (m1 + k) sfn difn cyinit i (by omega),
          evalCarry4Chain_coBus_prefix (m1 + k) sfn difn cyinit i (by omega)]
      exact hlow i hi
    · -- high bits j < 4 * (k + 1)
      intro j hj
      rw [hms]
      by_cases hjk : j < 4 * k
      · rw [evalCarry4Chain_oBus_prefix (m1 + k) sfn difn cyinit (4 * m1 + j) (by omega),
            evalCarry4Chain_coBus_prefix (m1 + k) sfn difn cyinit (4 * m1 + j) (by omega),
            evalCarry4Chain_oBus_prefix k _ _ _ j hjk,
            evalCarry4Chain_coBus_prefix k _ _ _ j hjk]
        exact hhigh j hjk
      · have hdiv1 : (4 * m1 + j) / 4 = m1 + k := by omega
        have hdiv2 : j / 4 = k := by omega
        have hmod : (4 * m1 + j) % 4 = j % 4 := by omega
        have hfin : (⟨(4 * m1 + j) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                    ⟨j % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
        dsimp only [evalCarry4Chain]
        simp only [hdiv1, hdiv2, ↓reduceDIte, hfin, hslice_eq, and_self]

-- ============================================================================
-- SECTION 4: EXACT-WIDTH N-BIT ADDITION & SUBTRACTION LOWERING AND SOUNDNESS
-- ============================================================================

/-- Lowered `CARRY4` chain for `n`-bit addition `a + b + cin` using `numSlices n = ceil(n / 4)` slices.
    Zero-pads lanes `i ≥ n` (`a.getLsbD i = false`, `b.getLsbD i = false`). -/
def carry4AddChain {n : Nat} (a b : BitVec n) (cin : Bool) : Carry4ChainOut :=
  evalCarry4Chain (numSlices n)
    (fun i => xor (a.getLsbD i) (b.getLsbD i))
    (fun i => a.getLsbD i)
    cin

/-- Lowered `CARRY4` chain for `n`-bit subtraction `a - b - bin` using `numSlices n = ceil(n / 4)` slices.
    Uses Kintex-7 two's-complement wiring: `S[i] = a[i] ^ !b[i]`, `DI[i] = a[i]`, `CYINIT = !bin`. -/
def carry4SubChain {n : Nat} (a b : BitVec n) (bin : Bool) : Carry4ChainOut :=
  evalCarry4Chain (numSlices n)
    (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
    (fun i => a.getLsbD i)
    (!bin)

/-- Exact `n`-bit addition result `(sum : BitVec n, cout : Bool)` from `ceil(n / 4)` `CARRY4` slices. -/
def lowerCarry4Add {n : Nat} (a b : BitVec n) (cin : Bool) : BitVec n × Bool :=
  let ch := carry4AddChain a b cin
  (ofBits ch.oBus n, carryInAt ch.coBus cin n)

/-- Exact `n`-bit subtraction result `(diff : BitVec n, noBorrow : Bool)` from `ceil(n / 4)` `CARRY4` slices.
    `noBorrow = true` iff `a.toNat ≥ b.toNat + b2n bin` (hardware `CO[n-1]`). -/
def lowerCarry4Sub {n : Nat} (a b : BitVec n) (bin : Bool) : BitVec n × Bool :=
  let ch := carry4SubChain a b bin
  (ofBits ch.oBus n, carryInAt ch.coBus (!bin) n)

/-- Unified arithmetic opcode for Kintex-7 `CARRY4` lowering. -/
inductive Carry4ArithOp where
  | add
  | sub
  deriving DecidableEq, Repr

/-- Unified exact-width `CARRY4` lowering for both addition and subtraction. -/
def lowerCarry4Arith {n : Nat} (op : Carry4ArithOp) (a b : BitVec n) (cflag : Bool) :
    BitVec n × Bool :=
  match op with
  | .add => lowerCarry4Add a b cflag
  | .sub => lowerCarry4Sub a b cflag

-- ----------------------------------------------------------------------------
-- 4A. Unsigned Addition Soundness (ALL N : Nat, including non-multiples of 4)
-- ----------------------------------------------------------------------------

/-- Master unsigned arithmetic theorem for arbitrary `N`-bit `CARRY4` addition. -/
theorem lowerCarry4Add_nat_exact {n : Nat} (a b : BitVec n) (cin : Bool) :
    (lowerCarry4Add a b cin).1.toNat + 2 ^ n * b2n (lowerCarry4Add a b cin).2 =
      a.toNat + b.toNat + b2n cin := by
  unfold lowerCarry4Add carry4AddChain
  dsimp only
  rw [ofBits_toNat]
  have h := evalCarry4Chain_prefix_arith (numSlices n) n (numSlices_ge_width n)
    (fun i => a.getLsbD i) (fun i => b.getLsbD i)
    (fun i => xor (a.getLsbD i) (b.getLsbD i))
    (fun i => a.getLsbD i) cin
    (fun _ _ => rfl) (fun _ _ => rfl)
  dsimp only at h
  rw [evalBits_getLsbD_eq_toNat, evalBits_getLsbD_eq_toNat] at h
  exact h

/-- Exact `BitVec n` modular equality for `lowerCarry4Add` with carry-in `cin`. -/
theorem lowerCarry4Add_bv_exact {n : Nat} (a b : BitVec n) (cin : Bool) :
    (lowerCarry4Add a b cin).1 = a + b + BitVec.ofNat n (b2n cin) := by
  apply BitVec.eq_of_toNat_eq
  have hnat := lowerCarry4Add_nat_exact a b cin
  have hlt : (lowerCarry4Add a b cin).1.toNat < 2 ^ n := (lowerCarry4Add a b cin).1.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hmod1 : ((a.toNat + b.toNat) % 2 ^ n + b2n cin % 2 ^ n) % 2 ^ n =
               (a.toNat + b.toNat + b2n cin) % 2 ^ n := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod1, ← hnat]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Exact `BitVec n` equality for `lowerCarry4Add` with `cin = false`. -/
theorem lowerCarry4Add_bv_zero_cin {n : Nat} (a b : BitVec n) :
    (lowerCarry4Add a b false).1 = a + b := by
  rw [lowerCarry4Add_bv_exact]
  simp [b2n]

/-- Exact bit-by-bit equality for every bit `i < n`. -/
theorem lowerCarry4Add_bit_exact {n : Nat} (a b : BitVec n) (cin : Bool) (i : Nat) :
    (lowerCarry4Add a b cin).1.getLsbD i = (a + b + BitVec.ofNat n (b2n cin)).getLsbD i := by
  rw [lowerCarry4Add_bv_exact]

/-- Exact carry-out characterization for arbitrary `N`-bit `CARRY4` addition. -/
theorem lowerCarry4Add_cout_iff {n : Nat} (a b : BitVec n) (cin : Bool) :
    (lowerCarry4Add a b cin).2 = true ↔ 2 ^ n ≤ a.toNat + b.toNat + b2n cin := by
  have hnat := lowerCarry4Add_nat_exact a b cin
  have hlt : (lowerCarry4Add a b cin).1.toNat < 2 ^ n := (lowerCarry4Add a b cin).1.isLt
  cases hc : (lowerCarry4Add a b cin).2
  · rw [hc, b2n_false, Nat.mul_zero, Nat.add_zero] at hnat
    constructor
    · intro h; exact False.elim (Bool.false_ne_true h)
    · intro hge; omega
  · rw [hc, b2n_true, Nat.mul_one] at hnat
    constructor
    · intro _; omega
    · intro _; rfl

/-- Exact per-bit carry-bus specification: for any `k ≤ n`, `C[k] = true ↔ 2^k ≤ (a % 2^k) + (b % 2^k) + cin`. -/
theorem carry4AddChain_carry_iff {n : Nat} (a b : BitVec n) (cin : Bool)
    (k : Nat) (hk : k ≤ n) :
    carryInAt (carry4AddChain a b cin).coBus cin k = true ↔
      2 ^ k ≤ a.toNat % 2 ^ k + b.toNat % 2 ^ k + b2n cin := by
  have h := evalCarry4Chain_prefix_arith (numSlices n) k (Nat.le_trans hk (numSlices_ge_width n))
    (fun i => a.getLsbD i) (fun i => b.getLsbD i)
    (fun i => xor (a.getLsbD i) (b.getLsbD i))
    (fun i => a.getLsbD i) cin
    (fun _ _ => rfl) (fun _ _ => rfl)
  dsimp only at h
  rw [evalBits_getLsbD_prefix a k hk, evalBits_getLsbD_prefix b k hk] at h
  have hlt : evalBits (evalCarry4Chain (numSlices n)
      (fun i => xor (a.getLsbD i) (b.getLsbD i)) (fun i => a.getLsbD i) cin).oBus k < 2 ^ k :=
    evalBits_lt_pow _ k
  unfold carry4AddChain
  cases hc : carryInAt (evalCarry4Chain (numSlices n) (fun i => xor (a.getLsbD i) (b.getLsbD i))
      (fun i => a.getLsbD i) cin).coBus cin k
  · rw [hc, b2n_false, Nat.mul_zero, Nat.add_zero] at h
    constructor
    · intro hf; exact False.elim (Bool.false_ne_true hf)
    · intro hge; omega
  · rw [hc, b2n_true, Nat.mul_one] at h
    constructor
    · intro _; omega
    · intro _; rfl

-- ----------------------------------------------------------------------------
-- 4B. Subtraction Soundness (ALL N : Nat, including non-multiples of 4)
-- ----------------------------------------------------------------------------

/-- Master unsigned arithmetic theorem for arbitrary `N`-bit `CARRY4` subtraction. -/
theorem lowerCarry4Sub_nat_exact {n : Nat} (a b : BitVec n) (bin : Bool) :
    (lowerCarry4Sub a b bin).1.toNat + 2 ^ n * b2n (lowerCarry4Sub a b bin).2 =
      a.toNat + (2 ^ n - 1 - b.toNat) + b2n (!bin) := by
  unfold lowerCarry4Sub carry4SubChain
  dsimp only
  rw [ofBits_toNat]
  have h := evalCarry4Chain_prefix_arith (numSlices n) n (numSlices_ge_width n)
    (fun i => a.getLsbD i) (fun i => !(b.getLsbD i))
    (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
    (fun i => a.getLsbD i) (!bin)
    (fun _ _ => rfl) (fun _ _ => rfl)
  dsimp only at h
  rw [evalBits_getLsbD_eq_toNat, evalBits_bitVec_not_eq] at h
  exact h

/-- Exact `BitVec n` modular equality for `lowerCarry4Sub` with borrow-in `bin`. -/
theorem lowerCarry4Sub_bv_exact {n : Nat} (a b : BitVec n) (bin : Bool) :
    (lowerCarry4Sub a b bin).1 = a - b - BitVec.ofNat n (b2n bin) := by
  apply BitVec.eq_of_toNat_eq
  have hnat := lowerCarry4Sub_nat_exact a b bin
  have hlt_out : (lowerCarry4Sub a b bin).1.toNat < 2 ^ n := (lowerCarry4Sub a b bin).1.isLt
  have hlt_b : b.toNat < 2 ^ n := b.isLt
  have hsub_toNat :
      (a - b - BitVec.ofNat n (b2n bin)).toNat =
        ((a.toNat + (2 ^ n - b.toNat)) % 2 ^ n + (2 ^ n - b2n bin % 2 ^ n)) % 2 ^ n := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.add_comm (2 ^ n - b.toNat) a.toNat]
    rw [Nat.add_comm (2 ^ n - b2n bin % 2 ^ n) _]
  rw [hsub_toNat]
  have hmod_clean :
      ((a.toNat + (2 ^ n - b.toNat)) % 2 ^ n + (2 ^ n - b2n bin % 2 ^ n)) % 2 ^ n =
        (a.toNat + (2 ^ n - 1 - b.toNat) + b2n (!bin)) % 2 ^ n := by
    cases bin
    · change ((a.toNat + (2 ^ n - b.toNat)) % 2 ^ n + (2 ^ n - 0 % 2 ^ n)) % 2 ^ n =
             (a.toNat + (2 ^ n - 1 - b.toNat) + 1) % 2 ^ n
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      congr 1
      omega
    · change ((a.toNat + (2 ^ n - b.toNat)) % 2 ^ n + (2 ^ n - 1 % 2 ^ n)) % 2 ^ n =
             (a.toNat + (2 ^ n - 1 - b.toNat) + 0) % 2 ^ n
      rw [Nat.add_zero]
      by_cases hn0 : n = 0
      · subst hn0
        simp [Nat.mod_one]
      · have h2n_ge2 : 2 ≤ 2 ^ n := by
          have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) h1
        have h1mod : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt h2n_ge2
        rw [h1mod]
        have hsum :
            ((a.toNat + (2 ^ n - b.toNat)) % 2 ^ n + (2 ^ n - 1)) % 2 ^ n =
              (a.toNat + (2 ^ n - b.toNat) + (2 ^ n - 1)) % 2 ^ n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hsum]
        have heq : a.toNat + (2 ^ n - b.toNat) + (2 ^ n - 1) =
                   (a.toNat + (2 ^ n - 1 - b.toNat)) + 2 ^ n := by omega
        rw [heq, Nat.add_mod_right]
  rw [hmod_clean, ← hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_out]

/-- Exact `BitVec n` equality for `lowerCarry4Sub` with `bin = false`. -/
theorem lowerCarry4Sub_bv_zero_bin {n : Nat} (a b : BitVec n) :
    (lowerCarry4Sub a b false).1 = a - b := by
  rw [lowerCarry4Sub_bv_exact]
  simp [b2n]

/-- Exact no-borrow flag characterization: `CO[n-1] = true ↔ b + bin ≤ a`. -/
theorem lowerCarry4Sub_noborrow_iff {n : Nat} (a b : BitVec n) (bin : Bool) :
    (lowerCarry4Sub a b bin).2 = true ↔ b.toNat + b2n bin ≤ a.toNat := by
  have hnat := lowerCarry4Sub_nat_exact a b bin
  have hlt_out : (lowerCarry4Sub a b bin).1.toNat < 2 ^ n := (lowerCarry4Sub a b bin).1.isLt
  have hlt_b : b.toNat < 2 ^ n := b.isLt
  have hbn : b2n bin + b2n (!bin) = 1 := b2n_add_not bin
  cases hc : (lowerCarry4Sub a b bin).2
  · rw [hc, b2n_false, Nat.mul_zero, Nat.add_zero] at hnat
    constructor
    · intro hf; exact False.elim (Bool.false_ne_true hf)
    · intro hle; omega
  · rw [hc, b2n_true, Nat.mul_one] at hnat
    constructor
    · intro _; omega
    · intro _; rfl

/-- When `b + bin ≤ a`, `CARRY4` subtraction produces the exact natural difference `a - b - bin`. -/
theorem lowerCarry4Sub_exact_nat_of_ge {n : Nat} (a b : BitVec n) (bin : Bool)
    (hge : b.toNat + b2n bin ≤ a.toNat) :
    (lowerCarry4Sub a b bin).1.toNat = a.toNat - b.toNat - b2n bin := by
  have hnat := lowerCarry4Sub_nat_exact a b bin
  have hnb : (lowerCarry4Sub a b bin).2 = true := (lowerCarry4Sub_noborrow_iff a b bin).2 hge
  have hlt_b : b.toNat < 2 ^ n := b.isLt
  have hbn : b2n bin + b2n (!bin) = 1 := b2n_add_not bin
  rw [hnb, b2n_true, Nat.mul_one] at hnat
  omega

-- ----------------------------------------------------------------------------
-- 4C. Signed Two's-Complement Arithmetic & Hardware Overflow Flag V = CO[n-1]^CO[n-2]
-- ----------------------------------------------------------------------------

theorem lowerCarry4Add_toInt_exact {n : Nat} (a b : BitVec n) :
    (lowerCarry4Add a b false).1.toInt = (a + b).toInt := by
  rw [lowerCarry4Add_bv_zero_cin]

theorem lowerCarry4Sub_toInt_exact {n : Nat} (a b : BitVec n) :
    (lowerCarry4Sub a b false).1.toInt = (a - b).toInt := by
  rw [lowerCarry4Sub_bv_zero_bin]

/-- Helper relating `x.toInt` to `x.toNat` and the MSB `x.getLsbD (n - 1)` for `n ≥ 1`. -/
theorem bitVec_toInt_eq_sub_msb {n : Nat} (x : BitVec n) :
    x.toInt = (x.toNat : Int) - ((2 ^ n : Nat) : Int) * (b2n (x.getLsbD (n - 1)) : Int) := by
  have hmsb : x.msb = x.getLsbD (n - 1) := BitVec.msb_eq_getLsbD_last x
  rw [BitVec.toInt_eq_msb_cond, hmsb]
  cases x.getLsbD (n - 1) <;> simp [b2n]

/-- Helper decomposing `x.toNat` into its lower `n - 1` bits plus `2^(n-1) * msb`. -/
theorem bitVec_toNat_split_msb {n : Nat} (hn : 1 ≤ n) (x : BitVec n) :
    x.toNat = x.toNat % 2 ^ (n - 1) + 2 ^ (n - 1) * b2n (x.getLsbD (n - 1)) := by
  have htot := evalBits_getLsbD_eq_toNat x
  have hsplit : evalBits (fun i => x.getLsbD i) n =
                evalBits (fun i => x.getLsbD i) ((n - 1) + 1) := by
    congr 1
    omega
  rw [hsplit, evalBits_succ, evalBits_getLsbD_prefix x (n - 1) (by omega)] at htot
  exact htot.symm

/-- Helper: `2 ^ n = 2 * 2 ^ (n - 1)` for `n ≥ 1`. -/
theorem pow2_eq_two_mul_pred {n : Nat} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  have h1 : 2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
  rw [h1, Nat.pow_succ, Nat.mul_comm]

/-- Signed two's-complement overflow flag `V = CO[n-1] ⊕ CO[n-2]` for `N`-bit `CARRY4` addition (`N ≥ 2`). -/
def carry4AddSignedOverflow {n : Nat} (a b : BitVec n) (cin : Bool) : Bool :=
  let ch := carry4AddChain a b cin
  xor (carryInAt ch.coBus cin n) (carryInAt ch.coBus cin (n - 1))

/-- Signed two's-complement overflow flag `V = CO[n-1] ⊕ CO[n-2]` for `N`-bit `CARRY4` subtraction (`N ≥ 2`). -/
def carry4SubSignedOverflow {n : Nat} (a b : BitVec n) (bin : Bool) : Bool :=
  let ch := carry4SubChain a b bin
  xor (carryInAt ch.coBus (!bin) n) (carryInAt ch.coBus (!bin) (n - 1))

theorem lowerCarry4Add_signed_overflow_iff {n : Nat} (hn : 2 ≤ n)
    (a b : BitVec n) (cin : Bool) :
    carry4AddSignedOverflow a b cin = true ↔
      (a.toInt + b.toInt + (b2n cin : Int) < -((2 ^ (n - 1) : Nat) : Int) ∨
       ((2 ^ (n - 1) : Nat) : Int) ≤ a.toInt + b.toInt + (b2n cin : Int)) := by
  unfold carry4AddSignedOverflow
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := pow2_eq_two_mul_pred hn1
  have ha_int := bitVec_toInt_eq_sub_msb a
  have hb_int := bitVec_toInt_eq_sub_msb b
  have ha_nat := bitVec_toNat_split_msb hn1 a
  have hb_nat := bitVec_toNat_split_msb hn1 b
  have ha_lo : a.toNat % 2 ^ (n - 1) < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hb_lo : b.toNat % 2 ^ (n - 1) < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hc_hi := carry4AddChain_carry_iff a b cin n (Nat.le_refl n)
  have hc_lo := carry4AddChain_carry_iff a b cin (n - 1) (by omega)
  have ha_lt : a.toNat < 2 ^ n := a.isLt
  have hb_lt : b.toNat < 2 ^ n := b.isLt
  have ha_mod_n : a.toNat % 2 ^ n = a.toNat := Nat.mod_eq_of_lt ha_lt
  have hb_mod_n : b.toNat % 2 ^ n = b.toNat := Nat.mod_eq_of_lt hb_lt
  rw [ha_mod_n, hb_mod_n] at hc_hi
  rw [ha_int, hb_int]
  cases h1 : carryInAt (carry4AddChain a b cin).coBus cin n <;>
    cases h2 : carryInAt (carry4AddChain a b cin).coBus cin (n - 1) <;>
    simp only [h1, h2, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, true_iff, false_iff] at hc_hi hc_lo ⊢ <;>
    cases ha : a.getLsbD (n - 1) <;> cases hb : b.getLsbD (n - 1) <;> cases cin <;>
    simp only [ha, hb, b2n, Bool.false_eq_true, ↓reduceIte,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Int.ofNat_zero, Int.ofNat_one, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.add_zero] at ha_nat hb_nat hc_hi hc_lo ⊢ <;>
    omega

theorem lowerCarry4Sub_signed_overflow_iff {n : Nat} (hn : 2 ≤ n)
    (a b : BitVec n) (bin : Bool) :
    carry4SubSignedOverflow a b bin = true ↔
      (a.toInt - b.toInt - (b2n bin : Int) < -((2 ^ (n - 1) : Nat) : Int) ∨
       ((2 ^ (n - 1) : Nat) : Int) ≤ a.toInt - b.toInt - (b2n bin : Int)) := by
  unfold carry4SubSignedOverflow
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := pow2_eq_two_mul_pred hn1
  have h2m_pos : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by decide : 0 < 2)
  have ha_int := bitVec_toInt_eq_sub_msb a
  have hb_int := bitVec_toInt_eq_sub_msb b
  have ha_nat := bitVec_toNat_split_msb hn1 a
  have hb_nat := bitVec_toNat_split_msb hn1 b
  have ha_lo : a.toNat % 2 ^ (n - 1) < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hb_lo : b.toNat % 2 ^ (n - 1) < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
  have hpre_hi := evalCarry4Chain_prefix_arith (numSlices n) n (numSlices_ge_width n)
    (fun i => a.getLsbD i) (fun i => !(b.getLsbD i))
    (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
    (fun i => a.getLsbD i) (!bin)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hpre_lo := evalCarry4Chain_prefix_arith (numSlices n) (n - 1)
    (Nat.le_trans (by omega) (numSlices_ge_width n))
    (fun i => a.getLsbD i) (fun i => !(b.getLsbD i))
    (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
    (fun i => a.getLsbD i) (!bin)
    (fun _ _ => rfl) (fun _ _ => rfl)
  dsimp only at hpre_hi hpre_lo
  rw [evalBits_getLsbD_eq_toNat, evalBits_bitVec_not_eq] at hpre_hi
  have hb_not_lo : evalBits (fun i => !(b.getLsbD i)) (n - 1) =
                   2 ^ (n - 1) - 1 - b.toNat % 2 ^ (n - 1) := by
    have h1 := evalBits_not_add_self (fun i => b.getLsbD i) (n - 1)
    rw [evalBits_getLsbD_prefix b (n - 1) (by omega)] at h1
    omega
  rw [evalBits_getLsbD_prefix a (n - 1) (by omega), hb_not_lo] at hpre_lo
  have hlt_o_hi : evalBits (evalCarry4Chain (numSlices n)
      (fun i => xor (a.getLsbD i) (!(b.getLsbD i))) (fun i => a.getLsbD i) (!bin)).oBus n < 2 ^ n :=
    evalBits_lt_pow _ n
  have hlt_o_lo : evalBits (evalCarry4Chain (numSlices n)
      (fun i => xor (a.getLsbD i) (!(b.getLsbD i))) (fun i => a.getLsbD i) (!bin)).oBus (n - 1) <
      2 ^ (n - 1) :=
    evalBits_lt_pow _ (n - 1)
  have ha_lt : a.toNat < 2 ^ n := a.isLt
  have hb_lt : b.toNat < 2 ^ n := b.isLt
  unfold carry4SubChain
  rw [ha_int, hb_int]
  cases h1 : carryInAt (evalCarry4Chain (numSlices n) (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
      (fun i => a.getLsbD i) (!bin)).coBus (!bin) n <;>
    cases h2 : carryInAt (evalCarry4Chain (numSlices n) (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
      (fun i => a.getLsbD i) (!bin)).coBus (!bin) (n - 1) <;>
    simp only [h1, h2, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, true_iff, false_iff] at hpre_hi hpre_lo ⊢ <;>
    cases ha : a.getLsbD (n - 1) <;> cases hb : b.getLsbD (n - 1) <;> cases bin <;>
    simp only [ha, hb, b2n, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Int.ofNat_zero, Int.ofNat_one, Int.mul_zero, Int.mul_one, Int.sub_zero] at ha_nat hb_nat hpre_hi hpre_lo hlt_o_hi hlt_o_lo ⊢ <;>
    omega

-- ----------------------------------------------------------------------------
-- 4D. Non-Multiple-of-4 Top-Slice Tap & 0-Padded CO[3] Kill/Propagate Analysis
-- ----------------------------------------------------------------------------

/-- Helper: `carryInAt coBus cyinit n = coBus (n - 1)` for `n > 0`. -/
theorem carryInAt_pos (coBus : Nat → Bool) (cyinit : Bool) {n : Nat} (hn : 0 < n) :
    carryInAt coBus cyinit n = coBus (n - 1) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => rfl

/-- For any `n > 0`, the exact `N`-bit carry-out of `lowerCarry4Add` is wired to
    `CO[topLaneIdx n]` of slice `topSliceIdx n` (NOT `CO[3]` when `n % 4 ≠ 0`!). -/
theorem lowerCarry4Add_top_slice_tap {n : Nat} (hn : 0 < n) (a b : BitVec n) (cin : Bool) :
    let sfn := fun i => xor (a.getLsbD i) (b.getLsbD i)
    let difn := fun i => a.getLsbD i
    let topCin := (evalCarry4Chain (topSliceIdx n) sfn difn cin).topCo3
    let topOut := evalCarry4Slice (makeSliceIn sfn difn (topSliceIdx n) topCin)
    (lowerCarry4Add a b cin).2 = topOut.co ⟨topLaneIdx n, topLaneIdx_lt_four n⟩ := by
  have hread := evalCarry4Chain_slice_readout (numSlices n)
    (fun i => xor (a.getLsbD i) (b.getLsbD i))
    (fun i => a.getLsbD i) cin (topSliceIdx n) (topSliceIdx_lt_numSlices hn)
    ⟨topLaneIdx n, topLaneIdx_lt_four n⟩
  have hidx : 4 * topSliceIdx n + topLaneIdx n = n - 1 := topSlice_lane_decomp n
  dsimp only [lowerCarry4Add, carry4AddChain] at hread ⊢
  rw [hidx] at hread
  rw [carryInAt_pos _ _ hn]
  exact hread.2

/-- Exact specialization for 3-bit addition: 1 `CARRY4` slice, carry-out tapped at `CO[2]`. -/
theorem carry4_3bit_add_exact (a b : BitVec 3) (cin : Bool) :
    numSlices 3 = 1 ∧
    (lowerCarry4Add a b cin).1 = a + b + BitVec.ofNat 3 (b2n cin) ∧
    (lowerCarry4Add a b cin).2 =
      (evalCarry4Slice (makeSliceIn (fun i => xor (a.getLsbD i) (b.getLsbD i))
        (fun i => a.getLsbD i) 0 cin)).co 2 := by
  refine ⟨rfl, lowerCarry4Add_bv_exact a b cin, ?_⟩
  exact lowerCarry4Add_top_slice_tap (by decide : 0 < 3) a b cin

/-- Exact specialization for 5-bit addition: 2 `CARRY4` slices, carry-out tapped at slice 1 `CO[0]`. -/
theorem carry4_5bit_add_exact (a b : BitVec 5) (cin : Bool) :
    numSlices 5 = 2 ∧
    (lowerCarry4Add a b cin).1 = a + b + BitVec.ofNat 5 (b2n cin) ∧
    (lowerCarry4Add a b cin).2 =
      (evalCarry4Slice (makeSliceIn (fun i => xor (a.getLsbD i) (b.getLsbD i))
        (fun i => a.getLsbD i) 1
        (evalCarry4Chain 1 (fun i => xor (a.getLsbD i) (b.getLsbD i))
          (fun i => a.getLsbD i) cin).topCo3)).co 0 := by
  refine ⟨rfl, lowerCarry4Add_bv_exact a b cin, ?_⟩
  exact lowerCarry4Add_top_slice_tap (by decide : 0 < 5) a b cin

/-- Exact specialization for 7-bit addition: 2 `CARRY4` slices, carry-out tapped at slice 1 `CO[2]`. -/
theorem carry4_7bit_add_exact (a b : BitVec 7) (cin : Bool) :
    numSlices 7 = 2 ∧
    (lowerCarry4Add a b cin).1 = a + b + BitVec.ofNat 7 (b2n cin) ∧
    (lowerCarry4Add a b cin).2 =
      (evalCarry4Slice (makeSliceIn (fun i => xor (a.getLsbD i) (b.getLsbD i))
        (fun i => a.getLsbD i) 1
        (evalCarry4Chain 1 (fun i => xor (a.getLsbD i) (b.getLsbD i))
          (fun i => a.getLsbD i) cin).topCo3)).co 2 := by
  refine ⟨rfl, lowerCarry4Add_bv_exact a b cin, ?_⟩
  exact lowerCarry4Add_top_slice_tap (by decide : 0 < 7) a b cin

/-- Why `CO[3]` of the top slice is ALWAYS `false` for 0-padded non-multiple-of-4 addition:
    lane `4 * numSlices n - 1 ≥ n` has `S = 0 ^ 0 = 0` and `DI = 0`, which KILLS the carry! -/
theorem carry4Add_topCo3_killed_when_not_mul4 {n : Nat} (hmod : n % 4 ≠ 0)
    (a b : BitVec n) (cin : Bool) :
    (carry4AddChain a b cin).topCo3 = false := by
  have hpos : 0 < numSlices n := by unfold numSlices; omega
  have hlast_ge : n ≤ 4 * numSlices n - 1 := by unfold numSlices; omega
  have hlt : 4 * numSlices n - 1 < 4 * numSlices n := by omega
  have htop_eq : (carry4AddChain a b cin).topCo3 =
                 (carry4AddChain a b cin).coBus (4 * numSlices n - 1) := by
    have hm : numSlices n = (numSlices n - 1) + 1 := by omega
    have hidx : 4 * numSlices n - 1 = 4 * (numSlices n - 1) + 3 := by omega
    unfold carry4AddChain
    rw [hidx, hm]
    exact evalCarry4Chain_topCo3_eq (numSlices n - 1) _ _ cin
  rw [htop_eq]
  have hrec := evalCarry4Chain_bit_recurrence (numSlices n)
    (fun i => xor (a.getLsbD i) (b.getLsbD i))
    (fun i => a.getLsbD i) cin (4 * numSlices n - 1) hlt
  dsimp only [carry4AddChain] at hrec ⊢
  rw [hrec.2]
  have ha0 : a.getLsbD (4 * numSlices n - 1) = false := bitVec_getLsbD_ge a _ hlast_ge
  have hb0 : b.getLsbD (4 * numSlices n - 1) = false := bitVec_getLsbD_ge b _ hlast_ge
  rw [ha0, hb0]
  rfl

/-- Dual hardware theorem for 0-padded subtraction: on unused lanes `i ≥ n`,
    `a[i] = 0, b[i] = 0` yields `S[i] = 0 ^ 1 = 1`, which PROPAGATES `CO[n-1]`
    unchanged all the way to `CO[3]` of the top slice! -/
theorem carry4Sub_topCo3_propagates_noborrow {n : Nat} (hn : 0 < n)
    (a b : BitVec n) (bin : Bool) :
    (carry4SubChain a b bin).topCo3 = (lowerCarry4Sub a b bin).2 := by
  have hpos : 0 < numSlices n := numSlices_pos_of_pos hn
  have htop_eq : (carry4SubChain a b bin).topCo3 =
                 (carry4SubChain a b bin).coBus (4 * numSlices n - 1) := by
    have hm : numSlices n = (numSlices n - 1) + 1 := by omega
    have hidx : 4 * numSlices n - 1 = 4 * (numSlices n - 1) + 3 := by omega
    unfold carry4SubChain
    rw [hidx, hm]
    exact evalCarry4Chain_topCo3_eq (numSlices n - 1) _ _ (!bin)
  rw [htop_eq]
  have hprop : ∀ k, n - 1 ≤ k → k < 4 * numSlices n →
      (carry4SubChain a b bin).coBus k = (carry4SubChain a b bin).coBus (n - 1) := by
    intro k hlo hhi
    induction k with
    | zero =>
      have : n - 1 = 0 := by omega
      rw [this]
    | succ j ih =>
      by_cases heq : j + 1 = n - 1
      · rw [heq]
      · have hj_ge : n - 1 ≤ j := by omega
        have hj1_ge_n : n ≤ j + 1 := by omega
        have hrec := evalCarry4Chain_bit_recurrence (numSlices n)
          (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
          (fun i => a.getLsbD i) (!bin) (j + 1) hhi
        dsimp only [carry4SubChain, carryInAt] at hrec ⊢
        rw [hrec.2]
        have ha0 : a.getLsbD (j + 1) = false := bitVec_getLsbD_ge a _ hj1_ge_n
        have hb0 : b.getLsbD (j + 1) = false := bitVec_getLsbD_ge b _ hj1_ge_n
        rw [ha0, hb0]
        exact ih hj_ge (by omega)
  have hge : n - 1 ≤ 4 * numSlices n - 1 := by
    have := numSlices_ge_width n; omega
  have hlt : 4 * numSlices n - 1 < 4 * numSlices n := by omega
  rw [hprop (4 * numSlices n - 1) hge hlt]
  unfold lowerCarry4Sub
  dsimp only
  rw [carryInAt_pos _ _ hn]

-- ----------------------------------------------------------------------------
-- 4E. Algebraic Laws on Lowered CARRY4 Arithmetic
-- ----------------------------------------------------------------------------

theorem lowerCarry4Add_comm {n : Nat} (a b : BitVec n) (cin : Bool) :
    lowerCarry4Add a b cin = lowerCarry4Add b a cin := by
  apply Prod.ext
  · rw [lowerCarry4Add_bv_exact, lowerCarry4Add_bv_exact, BitVec.add_comm a b]
  · apply Bool.eq_iff_iff.mpr
    rw [lowerCarry4Add_cout_iff, lowerCarry4Add_cout_iff, Nat.add_comm a.toNat b.toNat]

theorem lowerCarry4Add_zero_right {n : Nat} (a : BitVec n) :
    lowerCarry4Add a (0#n) false = (a, false) := by
  apply Prod.ext
  · rw [lowerCarry4Add_bv_zero_cin]
    simp
  · apply Bool.eq_false_iff.mpr
    intro h
    have hge := (lowerCarry4Add_cout_iff a (0#n) false).1 h
    simp [b2n] at hge
    exact Nat.not_le_of_gt a.isLt hge

theorem lowerCarry4Sub_self {n : Nat} (a : BitVec n) :
    lowerCarry4Sub a a false = (0#n, true) := by
  apply Prod.ext
  · rw [lowerCarry4Sub_bv_zero_bin]
    simp
  · exact (lowerCarry4Sub_noborrow_iff a a false).2 (by simp [b2n])

theorem lowerCarry4Sub_add_cancel {n : Nat} (a b : BitVec n) :
    (lowerCarry4Sub (lowerCarry4Add a b false).1 b false).1 = a := by
  rw [lowerCarry4Sub_bv_zero_bin, lowerCarry4Add_bv_zero_cin]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, Nat.add_comm (2 ^ n - b.toNat)]
  have hlt_a : a.toNat < 2 ^ n := a.isLt
  have hlt_b : b.toNat < 2 ^ n := b.isLt
  have hmod : ((a.toNat + b.toNat) % 2 ^ n + (2 ^ n - b.toNat)) % 2 ^ n =
              (a.toNat + b.toNat + (2 ^ n - b.toNat)) % 2 ^ n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod]
  have heq : a.toNat + b.toNat + (2 ^ n - b.toNat) = a.toNat + 2 ^ n := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_a]

-- ============================================================================
-- SECTION 5: NEGATIVE COUNTEREXAMPLE THEOREMS (BUGGY LOWERING REFUTATIONS)
-- ============================================================================

/-- Counterexample 1: Tapping `CO[3]` instead of `CO[2]` on a 0-padded 3-bit adder
    is UNSOUND — on `7 + 1` (overflow), `topCo3` is `false` instead of `true`. -/
theorem neg_tap_top_co3_for_3bit_add :
    ¬ (∀ (a b : BitVec 3) (cin : Bool),
        (carry4AddChain a b cin).topCo3 = true ↔ 8 ≤ a.toNat + b.toNat + b2n cin) := by
  intro h
  have h7 := (h (7#3) (1#3) false).2 (by decide)
  have hfalse : (carry4AddChain (7#3) (1#3) false).topCo3 = false := by decide
  rw [hfalse] at h7
  exact Bool.false_ne_true h7

/-- Counterexample 2: Tapping `CO[3]` instead of slice-1 `CO[0]` on a 0-padded 5-bit adder
    is UNSOUND — on `31 + 1`, `topCo3` is `false` instead of `true`. -/
theorem neg_tap_top_co3_for_5bit_add :
    ¬ (∀ (a b : BitVec 5) (cin : Bool),
        (carry4AddChain a b cin).topCo3 = true ↔ 32 ≤ a.toNat + b.toNat + b2n cin) := by
  intro h
  have h31 := (h (31#5) (1#5) false).2 (by decide)
  have hfalse : (carry4AddChain (31#5) (1#5) false).topCo3 = false := by decide
  rw [hfalse] at h31
  exact Bool.false_ne_true h31

/-- Counterexample 3: Tapping `CO[3]` instead of slice-1 `CO[2]` on a 0-padded 7-bit adder
    is UNSOUND — on `127 + 1`, `topCo3` is `false` instead of `true`. -/
theorem neg_tap_top_co3_for_7bit_add :
    ¬ (∀ (a b : BitVec 7) (cin : Bool),
        (carry4AddChain a b cin).topCo3 = true ↔ 128 ≤ a.toNat + b.toNat + b2n cin) := by
  intro h
  have h127 := (h (127#7) (1#7) false).2 (by decide)
  have hfalse : (carry4AddChain (127#7) (1#7) false).topCo3 = false := by decide
  rw [hfalse] at h127
  exact Bool.false_ne_true h127

/-- Counterexample 4: Using floor `n / 4` slices instead of `ceil(n / 4) = (n + 3) / 4`
    drops upper bits on a 5-bit adder (`16 + 0` evaluates to `0` instead of `16`). -/
theorem neg_floor_div_slices_insufficient_5bit :
    ¬ (∀ (a b : BitVec 5),
        ofBits (evalCarry4Chain (5 / 4)
          (fun i => xor (a.getLsbD i) (b.getLsbD i))
          (fun i => a.getLsbD i) false).oBus 5 = a + b) := by
  intro h
  have h16 := h (16#5) (0#5)
  have hne : ofBits (evalCarry4Chain (5 / 4)
      (fun i => xor ((16#5).getLsbD i) ((0#5).getLsbD i))
      (fun i => (16#5).getLsbD i) false).oBus 5 ≠ (16#5) + (0#5) := by decide
  exact hne h16

/-- Buggy 2-slice chain that forgets to wire `CO[3]` of slice 0 into `CI` of slice 1. -/
def brokenNoCascade2Slices (sfn difn : Nat → Bool) (cyinit : Bool) : Nat → Bool :=
  let s0 := evalCarry4Slice (makeSliceIn sfn difn 0 cyinit)
  let s1 := evalCarry4Slice (makeSliceIn sfn difn 1 false) -- BUG: ci tied to 0 instead of s0.co 3
  fun i =>
    if h : i < 4 then s0.o ⟨i, h⟩
    else if h2 : i < 8 then s1.o ⟨i - 4, by omega⟩
    else false

/-- Counterexample 5: Dropping the inter-slice `CO[3] → CI` cascade fails on 5-bit `15 + 1`. -/
theorem neg_drop_inter_slice_cascade_5bit :
    ¬ (∀ (a b : BitVec 5),
        ofBits (brokenNoCascade2Slices
          (fun i => xor (a.getLsbD i) (b.getLsbD i))
          (fun i => a.getLsbD i) false) 5 = a + b) := by
  intro h
  have h15 := h (15#5) (1#5)
  have hne : ofBits (brokenNoCascade2Slices
      (fun i => xor ((15#5).getLsbD i) ((1#5).getLsbD i))
      (fun i => (15#5).getLsbD i) false) 5 ≠ (15#5) + (1#5) := by decide
  exact hne h15

/-- Counterexample 6: Forgetting `CYINIT = 1` on 7-bit subtraction `a - b` produces `a - b - 1`. -/
theorem neg_sub_wrong_cyinit_false_7bit :
    ¬ (∀ (a b : BitVec 7),
        ofBits (evalCarry4Chain (numSlices 7)
          (fun i => xor (a.getLsbD i) (!(b.getLsbD i)))
          (fun i => a.getLsbD i) false).oBus 7 = a - b) := by
  intro h
  have h10 := h (10#7) (3#7)
  have hne : ofBits (evalCarry4Chain (numSlices 7)
      (fun i => xor ((10#7).getLsbD i) (!((3#7).getLsbD i)))
      (fun i => (10#7).getLsbD i) false).oBus 7 ≠ (10#7) - (3#7) := by decide
  exact hne h10

/-- Counterexample 7: Wiring `DI = S = A ^ B` instead of `DI = A` breaks 3-bit addition (`1 + 1`). -/
theorem neg_wrong_di_xor_unsound_3bit :
    ¬ (∀ (a b : BitVec 3),
        ofBits (evalCarry4Chain (numSlices 3)
          (fun i => xor (a.getLsbD i) (b.getLsbD i))
          (fun i => xor (a.getLsbD i) (b.getLsbD i)) false).oBus 3 = a + b) := by
  intro h
  have h1 := h (1#3) (1#3)
  have hne : ofBits (evalCarry4Chain (numSlices 3)
      (fun i => xor ((1#3).getLsbD i) ((1#3).getLsbD i))
      (fun i => xor ((1#3).getLsbD i) ((1#3).getLsbD i)) false).oBus 3 ≠ (1#3) + (1#3) := by
    decide
  exact hne h1

/-- Counterexample 8: Swapping `MUXCY` branch polarity (`if s then di else c`) breaks single-bit carry. -/
theorem neg_swap_muxcy_polarity_unsound :
    ¬ (∀ a b cin : Bool,
        b2n (xorcy (xor a b) cin) + 2 * b2n (if xor a b then a else cin) =
          b2n a + b2n b + b2n cin) := by
  intro h
  have h1 := h true true false
  revert h1
  decide

-- ============================================================================
-- SECTION 6: EXECUTABLE KERNEL-REDUCED WITNESSES (`decide` / `rfl`)
-- ============================================================================

-- Exhaustive 3-bit verification across all 8 × 8 × 2 = 128 addition & subtraction inputs!
theorem witness_3bit_add_exhaustive :
    ∀ (a b : BitVec 3) (cin : Bool),
      (lowerCarry4Add a b cin).1 = a + b + BitVec.ofNat 3 (b2n cin) ∧
      ((lowerCarry4Add a b cin).2 = true ↔ 8 ≤ a.toNat + b.toNat + b2n cin) := by
  decide

theorem witness_3bit_sub_exhaustive :
    ∀ (a b : BitVec 3) (bin : Bool),
      (lowerCarry4Sub a b bin).1 = a - b - BitVec.ofNat 3 (b2n bin) ∧
      ((lowerCarry4Sub a b bin).2 = true ↔ b.toNat + b2n bin ≤ a.toNat) := by
  decide

-- Concrete non-multiple-of-4 witnesses: 3-bit, 5-bit, 7-bit
theorem witness_3bit_add_overflow :
    lowerCarry4Add (5#3) (4#3) false = (1#3, true) := by decide

theorem witness_3bit_sub_borrow :
    lowerCarry4Sub (2#3) (5#3) false = (5#3, false) := by decide

theorem witness_5bit_add_cross_slice_carry :
    lowerCarry4Add (15#5) (1#5) false = (16#5, false) := by decide

theorem witness_5bit_add_full_ripple_overflow :
    lowerCarry4Add (31#5) (1#5) false = (0#5, true) := by decide

theorem witness_5bit_sub_cross_slice_borrow :
    lowerCarry4Sub (16#5) (1#5) false = (15#5, true) := by decide

theorem witness_5bit_sub_underflow :
    lowerCarry4Sub (0#5) (1#5) false = (31#5, false) := by decide

theorem witness_5bit_signed_overflow_pos :
    carry4AddSignedOverflow (15#5) (1#5) false = true := by decide

theorem witness_7bit_add_cross_slice :
    lowerCarry4Add (63#7) (1#7) false = (64#7, false) := by decide

theorem witness_7bit_add_full_ripple_overflow :
    lowerCarry4Add (127#7) (1#7) false = (0#7, true) := by decide

theorem witness_7bit_sub_exact :
    lowerCarry4Sub (100#7) (37#7) false = (63#7, true) := by decide

theorem witness_7bit_sub_borrow_in :
    lowerCarry4Sub (100#7) (37#7) true = (62#7, true) := by decide

theorem witness_7bit_signed_overflow_neg :
    carry4SubSignedOverflow (64#7) (1#7) false = true := by decide

-- Additional widths: 1-bit, 2-bit, 4-bit, 6-bit, 8-bit, 13-bit, 16-bit, 32-bit
theorem witness_1bit_add :
    lowerCarry4Add (1#1) (1#1) false = (0#1, true) := by decide

theorem witness_2bit_sub :
    lowerCarry4Sub (1#2) (2#2) false = (3#2, false) := by decide

theorem witness_6bit_add :
    lowerCarry4Add (47#6) (17#6) false = (0#6, true) := by decide

theorem witness_13bit_add_cross_4_slices :
    lowerCarry4Add (4095#13) (1#13) false = (4096#13, false) := by decide

theorem witness_13bit_sub_cross_4_slices :
    lowerCarry4Sub (4096#13) (1#13) false = (4095#13, true) := by decide

theorem witness_32bit_add_ripple :
    lowerCarry4Add (0xFFFFFFFF#32) (1#32) false = (0#32, true) := by decide

theorem witness_32bit_sub_ripple :
    lowerCarry4Sub (0x80000000#32) (1#32) false = (0x7FFFFFFF#32, true) := by decide

-- ============================================================================
-- SECTION 7: MASTER SOUNDNESS THEOREM
-- ============================================================================

/-- Master soundness theorem bundling arbitrary-N-bit Kintex-7 `CARRY4` slice geometry,
    unsigned addition, unsigned subtraction, carry/borrow flags, signed overflow,
    and upper-lane padding non-interference for all `N : Nat`. -/
theorem kintex7_carry4_exact_width_master_soundness :
    (∀ n : Nat, n ≤ 4 * numSlices n ∧ 4 * numSlices n - n < 4) ∧
    (∀ (n : Nat) (a b : BitVec n) (cin : Bool),
      (lowerCarry4Add a b cin).1 = a + b + BitVec.ofNat n (b2n cin) ∧
      ((lowerCarry4Add a b cin).2 = true ↔ 2 ^ n ≤ a.toNat + b.toNat + b2n cin)) ∧
    (∀ (n : Nat) (a b : BitVec n) (bin : Bool),
      (lowerCarry4Sub a b bin).1 = a - b - BitVec.ofNat n (b2n bin) ∧
      ((lowerCarry4Sub a b bin).2 = true ↔ b.toNat + b2n bin ≤ a.toNat)) ∧
    (∀ (n : Nat) (_ : 2 ≤ n) (a b : BitVec n) (cin : Bool),
      carry4AddSignedOverflow a b cin = true ↔
        (a.toInt + b.toInt + (b2n cin : Int) < -((2 ^ (n - 1) : Nat) : Int) ∨
         ((2 ^ (n - 1) : Nat) : Int) ≤ a.toInt + b.toInt + (b2n cin : Int))) ∧
    (∀ (n : Nat) (_ : 2 ≤ n) (a b : BitVec n) (bin : Bool),
      carry4SubSignedOverflow a b bin = true ↔
        (a.toInt - b.toInt - (b2n bin : Int) < -((2 ^ (n - 1) : Nat) : Int) ∨
         ((2 ^ (n - 1) : Nat) : Int) ≤ a.toInt - b.toInt - (b2n bin : Int))) := by
  refine ⟨fun n => ⟨numSlices_ge_width n, numSlices_pad_lt_four n⟩, ?_, ?_, ?_, ?_⟩
  · intro n a b cin
    exact ⟨lowerCarry4Add_bv_exact a b cin, lowerCarry4Add_cout_iff a b cin⟩
  · intro n a b bin
    exact ⟨lowerCarry4Sub_bv_exact a b bin, lowerCarry4Sub_noborrow_iff a b bin⟩
  · intro n hn a b cin
    exact lowerCarry4Add_signed_overflow_iff hn a b cin
  · intro n hn a b bin
    exact lowerCarry4Sub_signed_overflow_iff hn a b bin

end Kintex7Carry4ExactWidthSound
