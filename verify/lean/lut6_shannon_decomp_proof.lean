/-
  Xilinx 7-Series CLB LUT6 + MUXF7 + MUXF8 Shannon Decomposition Completeness Proof
  ZedPL v0.9.1 — Pure Lean 4 Core (`Init` only, no Mathlib)
  Zero-trust: verified with `lean --trust=0 -DwarningAsError=true` with zero warnings
  and no unverified postulates or escape hatches.
-/

namespace Lut6ShannonDecompProof

/-! ## Section 1: Hardware Primitives & Slice Tree Models -/

/-- 2:1 hardware multiplexer (`MUXF7` / `MUXF8` semantics): selects `i1` when `sel = true`, `i0` when `sel = false`. -/
def mux2 (sel i0 i1 : Bool) : Bool :=
  if sel then i1 else i0

/-- Xilinx 7-Series 6-input Look-Up Table (`LUT6`) configured by a 64-bit `INIT` truth table. -/
structure Lut6 where
  init : BitVec 64
  deriving DecidableEq, Repr

/-- Evaluates a `LUT6` on a 6-bit input vector `x : BitVec 6`. -/
def Lut6.eval (l : Lut6) (x : BitVec 6) : Bool :=
  l.init.getLsbD x.toNat

/-- Xilinx 7-Series `MUXF7` tree: two `LUT6` primitives combined by one `MUXF7` selector. -/
structure MuxF7Config where
  lut0 : Lut6
  lut1 : Lut6
  deriving DecidableEq, Repr

/-- Evaluates a `MuxF7Config` on selector `s` and 6 shared LUT inputs `x`. -/
def MuxF7Config.eval (c : MuxF7Config) (s : Bool) (x : BitVec 6) : Bool :=
  mux2 s (c.lut0.eval x) (c.lut1.eval x)

/-- Evaluates a `MuxF7Config` on a 7-bit input vector (bit 6 = `MUXF7.S`, bits `[5:0]` = shared `LUT6` inputs). -/
def MuxF7Config.evalVec7 (c : MuxF7Config) (v : BitVec 7) : Bool :=
  c.eval (v.getLsbD 6) (v.setWidth 6)

/-- Xilinx 7-Series `MUXF8` tree: four `LUT6` primitives, two `MUXF7`s, and one `MUXF8`. -/
structure MuxF8Config where
  mux0 : MuxF7Config
  mux1 : MuxF7Config
  deriving DecidableEq, Repr

/-- Evaluates a `MuxF8Config` on `MUXF8` selector `s7`, shared `MUXF7` selector `s6`, and 6 shared `LUT6` inputs `x`. -/
def MuxF8Config.eval (c : MuxF8Config) (s7 s6 : Bool) (x : BitVec 6) : Bool :=
  mux2 s7 (c.mux0.eval s6 x) (c.mux1.eval s6 x)

/-- Evaluates a `MuxF8Config` on an 8-bit input vector (bit 7 = `MUXF8.S`, bit 6 = `MUXF7.S`, bits `[5:0]` = `LUT6` inputs). -/
def MuxF8Config.evalVec8 (c : MuxF8Config) (v : BitVec 8) : Bool :=
  c.eval (v.getLsbD 7) (v.getLsbD 6) (v.setWidth 6)

/-- Inductive model of a Xilinx 7-Series CLB SLICE combinational mux-tree configuration. -/
inductive SliceTree where
  | lut6  (l : Lut6)
  | muxF7 (c : MuxF7Config)
  | muxF8 (c : MuxF8Config)
  deriving DecidableEq, Repr

/-- Resource footprint of a `SliceTree` inside one Xilinx 7-Series CLB SLICE (capacity: 4 LUT6, 2 MUXF7, 1 MUXF8). -/
structure SliceResources where
  lut6Count  : Nat
  muxF7Count : Nat
  muxF8Count : Nat
  deriving DecidableEq, Repr

/-- Computes the exact primitive counts used by a `SliceTree`. -/
def SliceTree.resources : SliceTree → SliceResources
  | .lut6 _  => { lut6Count := 1, muxF7Count := 0, muxF8Count := 0 }
  | .muxF7 _ => { lut6Count := 2, muxF7Count := 1, muxF8Count := 0 }
  | .muxF8 _ => { lut6Count := 4, muxF7Count := 2, muxF8Count := 1 }

/-- Input arity supported by a `SliceTree`. -/
def SliceTree.arity : SliceTree → Nat
  | .lut6 _  => 6
  | .muxF7 _ => 7
  | .muxF8 _ => 8

/-- Predicate asserting a resource footprint fits inside a single Xilinx 7-Series SLICE. -/
def SliceResources.fitsSingleSlice (r : SliceResources) : Prop :=
  r.lut6Count ≤ 4 ∧ r.muxF7Count ≤ 2 ∧ r.muxF8Count ≤ 1

/-! ## Section 2: Bit-Vector Packing Helpers & General Shannon Expansion -/

private theorem testBit_one_of_ne_zero {m : Nat} (hm : m ≠ 0) : Nat.testBit 1 m = false := by
  cases m with
  | zero => exact absurd rfl hm
  | succ k => simp [Nat.testBit_succ]

/-- Generic bit-packer constructing a `BitVec w` whose bit `i < n` equals `p i`. -/
def packBitsAux (w : Nat) (p : Nat → Bool) : Nat → BitVec w
  | 0 => BitVec.ofNat w 0
  | n + 1 =>
    let rest := packBitsAux w p n
    if p n then rest ||| (BitVec.ofNat w 1 <<< n) else rest

private theorem getLsbD_packBitsAux (w : Nat) (p : Nat → Bool) (n i : Nat) (hi : i < w) :
    (packBitsAux w p n).getLsbD i = if i < n then p i else false := by
  induction n with
  | zero => simp [packBitsAux]
  | succ k ih =>
    unfold packBitsAux
    by_cases hpk : p k = true
    · simp only [hpk, ite_true, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, hi,
                 decide_true, Bool.true_and]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · by_cases heq : i = k
        · subst heq; simp [hpk]; omega
        · have hnotlt : ¬ (i < k + 1) := by omega
          have hsub : i - k ≠ 0 := by omega
          have htb : Nat.testBit 1 (i - k) = false := testBit_one_of_ne_zero hsub
          simp [hlt, hnotlt, BitVec.getLsbD_ofNat, htb]
    · have hpkF : p k = false := Bool.eq_false_iff.mpr hpk
      simp only [hpkF, Bool.false_eq_true, ite_false, ih]
      by_cases hlt : i < k
      · have hlt' : i < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · by_cases heq : i = k
        · subst heq; simp [hpkF]
        · have hnotlt : ¬ (i < k + 1) := by omega
          simp [hlt, hnotlt]

/-- Builds a `BitVec w` from a bit predicate `p : Nat → Bool`. -/
def packBits (w : Nat) (p : Nat → Bool) : BitVec w :=
  packBitsAux w p w

theorem getLsbD_packBits (w : Nat) (p : Nat → Bool) (i : Nat) (hi : i < w) :
    (packBits w p).getLsbD i = p i := by
  unfold packBits
  rw [getLsbD_packBitsAux w p w i hi]
  simp [hi]

/-- Joins selector bit `s` (as bit 6) with 6-bit vector `x` (as bits `[5:0]`) into a `BitVec 7`. -/
def join7 (s : Bool) (x : BitVec 6) : BitVec 7 :=
  BitVec.ofNat 7 (x.toNat + if s then 64 else 0)

/-- Joins selector bits `s7` (bit 7), `s6` (bit 6), and `x` (bits `[5:0]`) into a `BitVec 8`. -/
def join8 (s7 s6 : Bool) (x : BitVec 6) : BitVec 8 :=
  BitVec.ofNat 8 (x.toNat + (if s6 then 64 else 0) + (if s7 then 128 else 0))

private theorem join7_toNat (s : Bool) (x : BitVec 6) :
    (join7 s x).toNat = x.toNat + if s then 64 else 0 := by
  have hx : x.toNat < 64 := x.isLt
  unfold join7
  cases s <;> simp <;> omega

private theorem join8_toNat (s7 s6 : Bool) (x : BitVec 6) :
    (join8 s7 s6 x).toNat = x.toNat + (if s6 then 64 else 0) + (if s7 then 128 else 0) := by
  have hx : x.toNat < 64 := x.isLt
  unfold join8
  cases s7 <;> cases s6 <;> simp <;> omega

private theorem bit6_of_bv7 (v : BitVec 7) :
    v.getLsbD 6 = decide (v.toNat ≥ 64) := by
  have hv : v.toNat < 128 := v.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : v.toNat ≥ 64
  · have hdiv : v.toNat / 2 ^ 6 % 2 = 1 := by omega
    simp [h, hdiv]
  · have hdiv : v.toNat / 2 ^ 6 % 2 = 0 := by omega
    simp [h, hdiv]

private theorem bit7_of_bv8 (v : BitVec 8) :
    v.getLsbD 7 = decide (v.toNat ≥ 128) := by
  have hv : v.toNat < 256 := v.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : v.toNat ≥ 128
  · have hdiv : v.toNat / 2 ^ 7 % 2 = 1 := by omega
    simp [h, hdiv]
  · have hdiv : v.toNat / 2 ^ 7 % 2 = 0 := by omega
    simp [h, hdiv]

private theorem bit6_of_bv8 (v : BitVec 8) :
    v.getLsbD 6 = decide ((v.toNat / 64) % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

/-- Splitting a `BitVec 7` into bit 6 and its low 6 bits and rejoining recovers the original vector. -/
theorem join7_split (v : BitVec 7) :
    join7 (v.getLsbD 6) (v.setWidth 6) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [join7_toNat, bit6_of_bv7]
  simp only [BitVec.toNat_setWidth]
  have hv : v.toNat < 128 := v.isLt
  by_cases h : v.toNat ≥ 64 <;> simp [h] <;> omega

/-- Splitting a `BitVec 8` into bit 7, bit 6, and its low 6 bits and rejoining recovers the original vector. -/
theorem join8_split (v : BitVec 8) :
    join8 (v.getLsbD 7) (v.getLsbD 6) (v.setWidth 6) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [join8_toNat, bit7_of_bv8, bit6_of_bv8]
  simp only [BitVec.toNat_setWidth]
  have hv : v.toNat < 256 := v.isLt
  by_cases h7 : v.toNat ≥ 128 <;> by_cases h6 : (v.toNat / 64) % 2 = 1 <;> simp [h7, h6] <;> omega

theorem join7_getLsbD_6 (s : Bool) (x : BitVec 6) :
    (join7 s x).getLsbD 6 = s := by
  rw [bit6_of_bv7, join7_toNat]
  have hx : x.toNat < 64 := x.isLt
  cases s <;> simp <;> omega

theorem join7_setWidth6 (s : Bool) (x : BitVec 6) :
    (join7 s x).setWidth 6 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, join7_toNat]
  have hx : x.toNat < 64 := x.isLt
  cases s <;> simp <;> omega

theorem join8_getLsbD_7 (s7 s6 : Bool) (x : BitVec 6) :
    (join8 s7 s6 x).getLsbD 7 = s7 := by
  rw [bit7_of_bv8, join8_toNat]
  have hx : x.toNat < 64 := x.isLt
  cases s7 <;> cases s6 <;> simp <;> omega

theorem join8_getLsbD_6 (s7 s6 : Bool) (x : BitVec 6) :
    (join8 s7 s6 x).getLsbD 6 = s6 := by
  rw [bit6_of_bv8, join8_toNat]
  have hx : x.toNat < 64 := x.isLt
  cases s7 <;> cases s6 <;> simp <;> omega

theorem join8_setWidth6 (s7 s6 : Bool) (x : BitVec 6) :
    (join8 s7 s6 x).setWidth 6 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, join8_toNat]
  have hx : x.toNat < 64 := x.isLt
  cases s7 <;> cases s6 <;> simp <;> omega

/-- General Boolean Shannon expansion law: any function `f` splits into its negative and positive cofactors via `mux2`. -/
theorem shannon_expansion_general {α : Type} (f : Bool → α → Bool) (s : Bool) (x : α) :
    f s x = mux2 s (f false x) (f true x) := by
  cases s <;> rfl

/-- Sets bit `k` of an `n`-bit vector `v` to boolean value `b`. -/
def setBit {n : Nat} (v : BitVec n) (k : Fin n) (b : Bool) : BitVec n :=
  if b then v ||| (BitVec.ofNat n 1 <<< k.val)
  else v &&& ~~~(BitVec.ofNat n 1 <<< k.val)

theorem setBit_eq_self {n : Nat} (v : BitVec n) (k : Fin n) :
    setBit v k (v.getLsbD k.val) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold setBit
  cases hvk : v.getLsbD k.val
  · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_not,
               BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hik : i = k.val
    · subst hik
      rw [hvk]
      simp
    · by_cases hlt : i < k.val
      · simp [hlt]
      · have hne : i - k.val ≠ 0 := by omega
        have htb : Nat.testBit 1 (i - k.val) = false := testBit_one_of_ne_zero hne
        simp [hlt, BitVec.getLsbD_ofNat, htb]
  · simp only [ite_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hik : i = k.val
    · subst hik
      rw [hvk]
      simp
    · by_cases hlt : i < k.val
      · simp [hlt]
      · have hne : i - k.val ≠ 0 := by omega
        have htb : Nat.testBit 1 (i - k.val) = false := testBit_one_of_ne_zero hne
        simp [hlt, BitVec.getLsbD_ofNat, htb]

/-- Bit-vector Shannon expansion on an arbitrary input pin `k : Fin n`. -/
theorem shannon_expansion_bitvec {n : Nat} (f : BitVec n → Bool) (k : Fin n) (v : BitVec n) :
    f v = mux2 (v.getLsbD k.val) (f (setBit v k false)) (f (setBit v k true)) := by
  have hself := setBit_eq_self v k
  unfold mux2
  cases hvk : v.getLsbD k.val
  · simp only [Bool.false_eq_true, ite_false]
    rw [hvk] at hself
    rw [hself]
  · simp only [ite_true]
    rw [hvk] at hself
    rw [hself]

/-! ## Section 3: LUT6 Universal Completeness & Canonical Uniqueness -/

/-- Synthesizes the exact 64-bit `Lut6` realizing any 6-input boolean function `f : BitVec 6 → Bool`. -/
def packLut6 (f : BitVec 6 → Bool) : Lut6 :=
  ⟨packBits 64 (fun i => f (BitVec.ofNat 6 i))⟩

/-- **Theorem 1 (LUT6 Functional Completeness)**: Every 6-input boolean function is realized exactly by a single `LUT6`. -/
theorem lut6_complete (f : BitVec 6 → Bool) (x : BitVec 6) :
    (packLut6 f).eval x = f x := by
  unfold packLut6 Lut6.eval
  rw [getLsbD_packBits 64 _ x.toNat x.isLt]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Theorem 2 (LUT6 Canonical Uniqueness)**: Two `LUT6` primitives are functionally equivalent iff their 64-bit `INIT` masks are identical. -/
theorem lut6_unique (l1 l2 : Lut6) :
    (∀ x : BitVec 6, l1.eval x = l2.eval x) ↔ l1 = l2 := by
  constructor
  · intro h
    cases l1 with | mk i1 =>
    cases l2 with | mk i2 =>
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hx := h (BitVec.ofNat 6 k)
    simp only [Lut6.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hx
    exact hx
  · intro h x; rw [h]

/-! ## Section 4: 7-Input Completeness (2× LUT6 + 1× MUXF7) -/

/-- Negative (`s = false`) and positive (`s = true`) 6-input Shannon cofactors of a 7-input boolean function. -/
def cofactor7 (f : BitVec 7 → Bool) (s : Bool) : BitVec 6 → Bool :=
  fun x => f (join7 s x)

/-- Synthesizes a `2× LUT6 + 1× MUXF7` configuration for any 7-input boolean function `f : BitVec 7 → Bool`. -/
def synthMuxF7 (f : BitVec 7 → Bool) : MuxF7Config :=
  { lut0 := packLut6 (cofactor7 f false)
    lut1 := packLut6 (cofactor7 f true) }

/-- **Theorem 3 (7-Input MUXF7 Shannon Decomposition Completeness)**: Any 7-input boolean function decomposes into two `LUT6`s and one `MUXF7`. -/
theorem muxF7_shannon_complete (f : BitVec 7 → Bool) (v : BitVec 7) :
    (synthMuxF7 f).evalVec7 v = f v := by
  unfold synthMuxF7 MuxF7Config.evalVec7 MuxF7Config.eval mux2
  rw [lut6_complete, lut6_complete]
  unfold cofactor7
  cases hs : v.getLsbD 6
  · simp only [Bool.false_eq_true, ite_false]
    rw [show join7 false (v.setWidth 6) = v by rw [← hs, join7_split]]
  · simp only [ite_true]
    rw [show join7 true (v.setWidth 6) = v by rw [← hs, join7_split]]

/-- **Theorem 4 (MUXF7 Canonical Uniqueness)**: Two `MuxF7Config`s realize the same 7-input function iff both underlying `LUT6` INITs agree. -/
theorem muxF7_unique (c1 c2 : MuxF7Config) :
    (∀ v : BitVec 7, c1.evalVec7 v = c2.evalVec7 v) ↔ c1 = c2 := by
  constructor
  · intro h
    cases c1 with | mk a0 a1 =>
    cases c2 with | mk b0 b1 =>
    have h0 : a0 = b0 := (lut6_unique a0 b0).mp (fun x => by
      have hv := h (join7 false x)
      simp only [MuxF7Config.evalVec7, MuxF7Config.eval, join7_getLsbD_6, join7_setWidth6,
                 mux2, Bool.false_eq_true, ite_false] at hv
      exact hv)
    have h1 : a1 = b1 := (lut6_unique a1 b1).mp (fun x => by
      have hv := h (join7 true x)
      simp only [MuxF7Config.evalVec7, MuxF7Config.eval, join7_getLsbD_6, join7_setWidth6,
                 mux2, ite_true] at hv
      exact hv)
    rw [h0, h1]
  · intro h v; rw [h]

/-- Direct hardware slicing of a packed 128-bit truth table into two 64-bit `LUT6` INITs + `MUXF7`. -/
def sliceTt128 (tt : BitVec 128) : MuxF7Config :=
  { lut0 := ⟨tt.setWidth 64⟩
    lut1 := ⟨(tt >>> 64).setWidth 64⟩ }

/-- **Theorem 5 (Packed 128-Bit Truth-Table Slicing Soundness)**: Slicing a 128-bit truth table into `[63:0]` and `[127:64]` for `LUT6` + `MUXF7` matches direct lookup. -/
theorem muxF7_tt128_slice_complete (tt : BitVec 128) (v : BitVec 7) :
    (sliceTt128 tt).evalVec7 v = tt.getLsbD v.toNat := by
  unfold sliceTt128 MuxF7Config.evalVec7 MuxF7Config.eval Lut6.eval mux2
  have hv : v.toNat < 128 := v.isLt
  have htrunc : (v.setWidth 6).toNat = v.toNat % 64 := by simp [BitVec.toNat_setWidth]
  have hlt64 : v.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [bit6_of_bv7]
  by_cases h : v.toNat ≥ 64
  · simp only [h, decide_true, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
               htrunc, hlt64, Bool.true_and]
    have heq : 64 + v.toNat % 64 = v.toNat := by omega
    rw [heq]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, BitVec.getLsbD_setWidth,
               htrunc, hlt64, decide_true, Bool.true_and]
    have heq : v.toNat % 64 = v.toNat := by omega
    rw [heq]

/-! ## Section 5: Arbitrary-Pin 7-Input Shannon Decomposition -/

/-- Deletes pin `k` from a 7-bit vector `v`, packing the remaining 6 pins in order into a `BitVec 6`. -/
def deletePin7 (k : Fin 7) (v : BitVec 7) : BitVec 6 :=
  packBits 6 fun i =>
    if i < k.val then v.getLsbD i else v.getLsbD (i + 1)

/-- Inserts selector value `s` at pin `k` into a 6-bit vector `x`, forming a `BitVec 7`. -/
def insertPin7 (k : Fin 7) (s : Bool) (x : BitVec 6) : BitVec 7 :=
  packBits 7 fun i =>
    if i < k.val then x.getLsbD i
    else if i = k.val then s
    else x.getLsbD (i - 1)

theorem insertPin7_deletePin7 (k : Fin 7) (v : BitVec 7) :
    insertPin7 k (v.getLsbD k.val) (deletePin7 k v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold insertPin7 deletePin7
  rw [getLsbD_packBits 7 _ i hi]
  by_cases hlt : i < k.val
  · have hi6 : i < 6 := by omega
    simp only [hlt, ite_true]
    rw [getLsbD_packBits 6 _ i hi6]
    simp [hlt]
  · by_cases heq : i = k.val
    · subst heq
      simp [hlt]
    · have him1 : i - 1 < 6 := by omega
      have hnotlt : ¬ (i - 1 < k.val) := by omega
      have hadd : i - 1 + 1 = i := by omega
      simp only [hlt, heq, ite_false]
      rw [getLsbD_packBits 6 _ (i - 1) him1]
      simp [hnotlt, hadd]

/-- Synthesizes a `2× LUT6 + 1× MUXF7` decomposition of `f : BitVec 7 → Bool` splitting on an arbitrary pin `k : Fin 7`. -/
def synthMuxF7AtPin (k : Fin 7) (f : BitVec 7 → Bool) : MuxF7Config :=
  { lut0 := packLut6 (fun x => f (insertPin7 k false x))
    lut1 := packLut6 (fun x => f (insertPin7 k true x)) }

/-- **Theorem 6 (Arbitrary-Pin 7-Input Completeness)**: Any 7-input boolean function decomposes into `2× LUT6 + 1× MUXF7` using ANY input pin `k : Fin 7` as the `MUXF7` selector. -/
theorem muxF7_arbitrary_pin_complete (k : Fin 7) (f : BitVec 7 → Bool) (v : BitVec 7) :
    (synthMuxF7AtPin k f).eval (v.getLsbD k.val) (deletePin7 k v) = f v := by
  unfold synthMuxF7AtPin MuxF7Config.eval mux2
  rw [lut6_complete, lut6_complete]
  cases hs : v.getLsbD k.val
  · simp only [Bool.false_eq_true, ite_false]
    rw [show insertPin7 k false (deletePin7 k v) = v by rw [← hs, insertPin7_deletePin7]]
  · simp only [ite_true]
    rw [show insertPin7 k true (deletePin7 k v) = v by rw [← hs, insertPin7_deletePin7]]

/-! ## Section 6: 8-Input Completeness (4× LUT6 + 2× MUXF7 + 1× MUXF8) -/

/-- Four 6-input Shannon cofactors `(s7, s6) ∈ {false, true}²` of an 8-input boolean function. -/
def cofactor8 (f : BitVec 8 → Bool) (s7 s6 : Bool) : BitVec 6 → Bool :=
  fun x => f (join8 s7 s6 x)

/-- Synthesizes a `4× LUT6 + 2× MUXF7 + 1× MUXF8` configuration for any 8-input boolean function `f : BitVec 8 → Bool`. -/
def synthMuxF8 (f : BitVec 8 → Bool) : MuxF8Config :=
  { mux0 := { lut0 := packLut6 (cofactor8 f false false)
              lut1 := packLut6 (cofactor8 f false true) }
    mux1 := { lut0 := packLut6 (cofactor8 f true false)
              lut1 := packLut6 (cofactor8 f true true) } }

/-- **Theorem 7 (8-Input MUXF8 Shannon Decomposition Completeness)**: Any 8-input boolean function decomposes into four `LUT6`s, two `MUXF7`s, and one `MUXF8`. -/
theorem muxF8_shannon_complete (f : BitVec 8 → Bool) (v : BitVec 8) :
    (synthMuxF8 f).evalVec8 v = f v := by
  unfold synthMuxF8 MuxF8Config.evalVec8 MuxF8Config.eval MuxF7Config.eval mux2
  rw [lut6_complete, lut6_complete, lut6_complete, lut6_complete]
  unfold cofactor8
  have hjoin := join8_split v
  cases h7 : v.getLsbD 7 <;> cases h6 : v.getLsbD 6 <;>
    (rw [h7, h6] at hjoin; simp [hjoin])

/-- **Theorem 8 (MUXF8 Canonical Uniqueness)**: Two `MuxF8Config`s realize the same 8-input function iff all four underlying `LUT6` INITs agree. -/
theorem muxF8_unique (c1 c2 : MuxF8Config) :
    (∀ v : BitVec 8, c1.evalVec8 v = c2.evalVec8 v) ↔ c1 = c2 := by
  constructor
  · intro h
    cases c1 with | mk m0 m1 =>
    cases c2 with | mk n0 n1 =>
    have hm0 : m0 = n0 := (muxF7_unique m0 n0).mp (fun v7 => by
      have hv := h (join8 false (v7.getLsbD 6) (v7.setWidth 6))
      simp only [MuxF8Config.evalVec8, MuxF8Config.eval, join8_getLsbD_7, join8_getLsbD_6,
                 join8_setWidth6, mux2, Bool.false_eq_true, ite_false] at hv
      exact hv)
    have hm1 : m1 = n1 := (muxF7_unique m1 n1).mp (fun v7 => by
      have hv := h (join8 true (v7.getLsbD 6) (v7.setWidth 6))
      simp only [MuxF8Config.evalVec8, MuxF8Config.eval, join8_getLsbD_7, join8_getLsbD_6,
                 join8_setWidth6, mux2, ite_true] at hv
      exact hv)
    rw [hm0, hm1]
  · intro h v; rw [h]

/-- Direct hardware slicing of a packed 256-bit truth table into four 64-bit `LUT6` INITs + `2× MUXF7` + `MUXF8`. -/
def sliceTt256 (tt : BitVec 256) : MuxF8Config :=
  { mux0 := { lut0 := ⟨tt.setWidth 64⟩
              lut1 := ⟨(tt >>> 64).setWidth 64⟩ }
    mux1 := { lut0 := ⟨(tt >>> 128).setWidth 64⟩
              lut1 := ⟨(tt >>> 192).setWidth 64⟩ } }

/-- **Theorem 9 (Packed 256-Bit Truth-Table Slicing Soundness)**: Slicing a 256-bit truth table into four 64-bit quadrants for `4× LUT6 + 2× MUXF7 + MUXF8` matches direct lookup. -/
theorem muxF8_tt256_slice_complete (tt : BitVec 256) (v : BitVec 8) :
    (sliceTt256 tt).evalVec8 v = tt.getLsbD v.toNat := by
  unfold sliceTt256 MuxF8Config.evalVec8 MuxF8Config.eval MuxF7Config.eval Lut6.eval mux2
  have hv : v.toNat < 256 := v.isLt
  have htrunc : (v.setWidth 6).toNat = v.toNat % 64 := by simp [BitVec.toNat_setWidth]
  have hlt64 : v.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [bit7_of_bv8, bit6_of_bv8]
  by_cases h7 : v.toNat ≥ 128 <;> by_cases h6 : (v.toNat / 64) % 2 = 1
  · simp only [h7, h6, decide_true, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
               htrunc, hlt64, Bool.true_and]
    have heq : 192 + v.toNat % 64 = v.toNat := by omega
    rw [heq]
  · simp only [h7, h6, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, htrunc, hlt64, Bool.true_and]
    have heq : 128 + v.toNat % 64 = v.toNat := by omega
    rw [heq]
  · simp only [h7, h6, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, htrunc, hlt64, Bool.true_and]
    have heq : 64 + v.toNat % 64 = v.toNat := by omega
    rw [heq]
  · simp only [h7, h6, decide_false, Bool.false_eq_true, ite_false,
               BitVec.getLsbD_setWidth, htrunc, hlt64, decide_true, Bool.true_and]
    have heq : v.toNat % 64 = v.toNat := by omega
    rw [heq]

/-! ## Section 7: Algebraic Laws, Degeneracy Collapse & SLICE Resource Capacity -/

/-- Transposes the middle two LUT6 cofactors (`lut01 ↔ lut10`) corresponding to swapping `MUXF7.S` and `MUXF8.S`. -/
def MuxF8Config.transposeSelectors (c : MuxF8Config) : MuxF8Config :=
  { mux0 := { lut0 := c.mux0.lut0, lut1 := c.mux1.lut0 }
    mux1 := { lut0 := c.mux0.lut1, lut1 := c.mux1.lut1 } }

/-- **Theorem 10 (Selector Swap Commutativity)**: Swapping the `MUXF8` and `MUXF7` selector pins is equivalent to transposing the two middle `LUT6` cofactors. -/
theorem muxF8_selector_swap_equiv (c : MuxF8Config) (s7 s6 : Bool) (x : BitVec 6) :
    c.transposeSelectors.eval s6 s7 x = c.eval s7 s6 x := by
  unfold MuxF8Config.transposeSelectors MuxF8Config.eval MuxF7Config.eval mux2
  cases s7 <;> cases s6 <;> rfl

/-- **Theorem 11 (MUXF7 Degenerate Collapse)**: If a 7-input function is independent of bit 6, its `MUXF7` synthesis has identical `LUT6`s and collapses to one `LUT6`. -/
theorem muxF7_degenerate_collapse (f : BitVec 7 → Bool)
    (hind : ∀ x : BitVec 6, f (join7 false x) = f (join7 true x)) :
    (synthMuxF7 f).lut0 = (synthMuxF7 f).lut1 ∧
    ∀ v : BitVec 7, (synthMuxF7 f).lut0.eval (v.setWidth 6) = f v := by
  have hsame : (synthMuxF7 f).lut0 = (synthMuxF7 f).lut1 := by
    apply (lut6_unique _ _).mp
    intro x
    unfold synthMuxF7
    rw [lut6_complete, lut6_complete]
    exact hind x
  refine ⟨hsame, ?_⟩
  intro v
  have hcomp := muxF7_shannon_complete f v
  unfold MuxF7Config.evalVec7 MuxF7Config.eval mux2 at hcomp
  rw [← hsame] at hcomp
  cases h : v.getLsbD 6 <;> simp [h] at hcomp <;> exact hcomp

/-- **Theorem 12 (MUXF8 Degenerate Collapse)**: If an 8-input function is independent of bit 7, its `MUXF8` synthesis has identical `MUXF7` subtrees and collapses to a single `MUXF7`. -/
theorem muxF8_degenerate_collapse (f : BitVec 8 → Bool)
    (hind : ∀ (s6 : Bool) (x : BitVec 6), f (join8 false s6 x) = f (join8 true s6 x)) :
    (synthMuxF8 f).mux0 = (synthMuxF8 f).mux1 ∧
    ∀ v : BitVec 8, (synthMuxF8 f).mux0.eval (v.getLsbD 6) (v.setWidth 6) = f v := by
  have hsame : (synthMuxF8 f).mux0 = (synthMuxF8 f).mux1 := by
    apply (muxF7_unique _ _).mp
    intro v7
    unfold synthMuxF8 MuxF7Config.evalVec7 MuxF7Config.eval mux2
    rw [lut6_complete, lut6_complete, lut6_complete, lut6_complete]
    unfold cofactor8
    cases v7.getLsbD 6 <;> simp [hind]
  refine ⟨hsame, ?_⟩
  intro v
  have hcomp := muxF8_shannon_complete f v
  unfold MuxF8Config.evalVec8 MuxF8Config.eval mux2 at hcomp
  rw [← hsame] at hcomp
  cases h : v.getLsbD 7 <;> simp [h] at hcomp <;> exact hcomp

/-- **Theorem 13 (Single-SLICE Resource Capacity)**: Every synthesized `LUT6`, `MUXF7`, or `MUXF8` tree fits within one Xilinx 7-Series CLB SLICE (`≤ 4 LUT6`, `≤ 2 MUXF7`, `≤ 1 MUXF8`). -/
theorem slice_tree_fits_single_slice (t : SliceTree) :
    t.resources.fitsSingleSlice := by
  cases t <;> simp [SliceTree.resources, SliceResources.fitsSingleSlice]

/-- **Theorem 14 (End-to-End Existential Completeness for 7- and 8-Input Functions)**:
    Every 7-input boolean function has a `2-LUT6 + 1-MUXF7` slice tree, and every 8-input boolean function has a `4-LUT6 + 2-MUXF7 + 1-MUXF8` slice tree, both fitting inside one SLICE. -/
theorem lut6_muxf7_muxf8_completeness :
    (∀ f7 : BitVec 7 → Bool,
      ∃ c : MuxF7Config,
        (SliceTree.muxF7 c).resources = { lut6Count := 2, muxF7Count := 1, muxF8Count := 0 } ∧
        (SliceTree.muxF7 c).resources.fitsSingleSlice ∧
        ∀ v : BitVec 7, c.evalVec7 v = f7 v) ∧
    (∀ f8 : BitVec 8 → Bool,
      ∃ c : MuxF8Config,
        (SliceTree.muxF8 c).resources = { lut6Count := 4, muxF7Count := 2, muxF8Count := 1 } ∧
        (SliceTree.muxF8 c).resources.fitsSingleSlice ∧
        ∀ v : BitVec 8, c.evalVec8 v = f8 v) := by
  refine ⟨?_, ?_⟩
  · intro f7
    exact ⟨synthMuxF7 f7, rfl, slice_tree_fits_single_slice (.muxF7 _), muxF7_shannon_complete f7⟩
  · intro f8
    exact ⟨synthMuxF8 f8, rfl, slice_tree_fits_single_slice (.muxF8 _), muxF8_shannon_complete f8⟩

end Lut6ShannonDecompProof
