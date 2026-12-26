/-
  Wave 89 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w89_lean_13_fpga_carry4_add`)
  Repository: ZedPL/zedc
  Module: verify/lean/OpenXc7Carry4RippleAddExactSound.lean

  OpenXC7 Xilinx 7-Series `CARRY4` 4-Bit-Per-Slice Carry-Chain Arithmetic Soundness:
  Formalizes and machine-proves that cascaded Xilinx 7-series `CARRY4` primitives
  (UG474 MUXCY + XORCY carry chains with `PRECYINIT` `CYINIT`/`CI` routing) produce
  `O` and `CO` bit vectors equal to exact `N`-bit unsigned and two's-complement
  signed addition and subtraction for arbitrary bit widths `N : Nat` (both 4-bit
  slice-aligned `4*m` widths and non-multiple-of-4 widths padded to `(N + 3) / 4`
  slices as lowered by OpenXC7 / Yosys `$alu` techmapping):

    1. Bit-Level & BitVec Valuation Algebra (`b2n`, `evalBits`, `bitsToBitVec`, `pack4`):
         - Exact correspondence between LSB-first bit streams and `BitVec N` `.toNat` /
           `.getLsbD` / `.toInt`.
         - Full-adder arithmetic identity for `muxcy`/`xorcy` under all three standard
           OpenXC7/Yosys `DI` encodings (`DI = A`, `DI = B`, `DI = A ∧ B`) and proof of
           bit-for-bit encoding equivalence.
    2. Single-Slice Xilinx 7-Series `CARRY4` Semantics (`PreCyInit`, `Carry4In`,
       `Carry4Out`, `evalCarry4`):
         - Exact 4-bit unsigned addition (`carry4_add4_nat_sound`, `carry4_add4_bv_sound`,
           `carry4_add4_cout_iff`).
         - Exact 4-bit two's-complement subtraction (`carry4_sub4_bv_sound`,
           `carry4_sub4_noborrow_iff`).
    3. Cascaded Multi-Slice `CARRY4` Chain (`evalCarry4ChainFrom`, `evalCarry4Chain`,
       `carry4AddN`, `carry4SubN`):
         - Exact vertical slice-boundary composition (`carry4Chain_compose`) proving
           cascading `m1` slices into `m2` slices via `CO[3] → CI` equals a single
           `(m1 + m2)`-slice chain.
         - Universal bit-level recurrence across all `4*m` lanes
           (`carry4Chain_bit_recurrence`) bridging slice-level `CARRY4` evaluation to
           ripple-carry semantics.
         - Exact arbitrary-`N`-bit unsigned addition (`carry4AddN_nat_sound`,
           `carry4AddN_bv_sound`, `carry4AddN_cout_iff`) and exact per-bit carry-bus
           specification (`carry4AddN_coBit_iff`).
         - Exact arbitrary-`N`-bit `DI`-encoding invariance (`carry4AddN_diMode_invariant`).
         - Exact arbitrary-`N`-bit unsigned subtraction with borrow-in
           (`carry4SubN_bv_sound`, `carry4SubN_nat_sound`, `carry4SubN_noborrow_iff`,
           `carry4SubN_exact_nat_of_le`).
         - Exact arbitrary-`N`-bit two's-complement signed addition, subtraction, and
           hardware overflow flag `V = CO[N-1] ⊕ CO[N-2]` (`carry4AddN_toInt_sound`,
           `carry4AddN_signed_overflow_iff`, `carry4AddN_toInt_exact_no_overflow`,
           `carry4SubN_toInt_sound`, `carry4SubN_signed_overflow_iff`,
           `carry4SubN_toInt_exact_no_overflow`).
         - Algebraic laws on `CARRY4` arithmetic (`carry4AddN_comm`,
           `carry4AddN_zero_right`, `carry4SubN_self`, `carry4SubN_addN_cancel`).
    4. Six Concrete Negative-Control Refutation Theorems (`¬ ...`):
         - `neg_drop_inter_slice_ci_unsound`
         - `neg_sub_cyinit_false_unsound`
         - `neg_wrong_di_xor_unsound`
         - `neg_swap_muxcy_polarity_unsound`
         - `neg_non_aligned_top_co3_unsound`
         - `neg_signed_overflow_cout_alone_unsound`
    5. Eight Executable Kernel-Reduced `rfl`/`decide` Witnesses across 4-, 5-, 8-, 13-,
       16-, and 32-bit `CARRY4` adders and subtractors.
    6. Master Soundness Theorem (`openxc7_carry4_ripple_add_master_soundness`) audited
       with `#print axioms`.

  Zero Mathlib. Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or
  `native_decide`. Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.OpenXc7Carry4RippleAddExactSound

/-! ## Section 1: Bit-Level Primitives & BitVec Valuation Algebra -/

/-- Convert a Boolean bit to `0` or `1` in `Nat`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

theorem b2n_lt_two (b : Bool) : b2n b < 2 := by
  cases b <;> decide

theorem b2n_not (b : Bool) : b2n (!b) = 1 - b2n b := by
  cases b <;> decide

theorem b2n_eq_iff (a b : Bool) : b2n a = b2n b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- LSB-first natural-number valuation of the low `n` bits of a bit stream `f`. -/
def evalBits : Nat → (Nat → Bool) → Nat
  | 0, _     => 0
  | n + 1, f => evalBits n f + b2n (f n) * 2 ^ n

/-- Build an `N`-bit `BitVec` from an LSB-first bit stream `f`. -/
def bitsToBitVec (N : Nat) (f : Nat → Bool) : BitVec N :=
  BitVec.ofNat N (evalBits N f)

/-- Pack 4 Boolean bits (LSB-first: `b0` weight 1 .. `b3` weight 8) into a `BitVec 4`. -/
def pack4 (b0 b1 b2 b3 : Bool) : BitVec 4 :=
  BitVec.ofNat 4 (b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3)

theorem pack4_toNat (b0 b1 b2 b3 : Bool) :
    (pack4 b0 b1 b2 b3).toNat = b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem pack4_getLsbD_0 (b0 b1 b2 b3 : Bool) : (pack4 b0 b1 b2 b3).getLsbD 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem pack4_getLsbD_1 (b0 b1 b2 b3 : Bool) : (pack4 b0 b1 b2 b3).getLsbD 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem pack4_getLsbD_2 (b0 b1 b2 b3 : Bool) : (pack4 b0 b1 b2 b3).getLsbD 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem pack4_getLsbD_3 (b0 b1 b2 b3 : Bool) : (pack4 b0 b1 b2 b3).getLsbD 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem evalBits_lt (n : Nat) (f : Nat → Bool) : evalBits n f < 2 ^ n := by
  induction n with
  | zero => simp [evalBits]
  | succ k ih =>
    simp only [evalBits, Nat.pow_succ]
    have hmul : b2n (f k) * 2 ^ k ≤ 2 ^ k := by
      cases h : f k <;> simp [b2n]
    omega

theorem evalBits_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : evalBits n f = evalBits n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [evalBits]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem bitsToBitVec_toNat (N : Nat) (f : Nat → Bool) :
    (bitsToBitVec N f).toNat = evalBits N f := by
  simp only [bitsToBitVec, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (evalBits_lt N f)

theorem nat_mod_pow_succ (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + b2n (x.testBit k) * 2 ^ k := by
  have h1 : x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
    have hdiv := Nat.div_add_mod x (2 ^ k)
    have hdiv2 := Nat.div_add_mod (x / 2 ^ k) 2
    have hm1 : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
    have hm2 : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : x = 2 ^ (k + 1) * ((x / 2 ^ k) / 2) + (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2)) := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hmul : 2 ^ k * (x / 2 ^ k) =
          2 ^ (k + 1) * ((x / 2 ^ k) / 2) + 2 ^ k * ((x / 2 ^ k) % 2) := by
        calc 2 ^ k * (x / 2 ^ k)
            = 2 ^ k * (2 * ((x / 2 ^ k) / 2) + (x / 2 ^ k) % 2) := by rw [hdiv2]
          _ = 2 ^ k * (2 * ((x / 2 ^ k) / 2)) + 2 ^ k * ((x / 2 ^ k) % 2) := Nat.mul_add _ _ _
          _ = 2 ^ (k + 1) * ((x / 2 ^ k) / 2) + 2 ^ k * ((x / 2 ^ k) % 2) := by
              rw [hpow, Nat.mul_assoc]
      omega
    have hlt : x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) < 2 ^ (k + 1) := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hle : 2 ^ k * ((x / 2 ^ k) % 2) ≤ 2 ^ k := by
        cases hval : (x / 2 ^ k) % 2 with
        | zero => simp
        | succ m =>
          have : m = 0 := by omega
          subst this; simp
      omega
    calc x % 2 ^ (k + 1)
        = (2 ^ (k + 1) * ((x / 2 ^ k) / 2) + (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2))) % 2 ^ (k + 1) :=
            congrArg (· % 2 ^ (k + 1)) hdecomp
      _ = (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2)) % 2 ^ (k + 1) := Nat.mul_add_mod _ _ _
      _ = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := Nat.mod_eq_of_lt hlt
  have h2 : b2n (x.testBit k) = (x / 2 ^ k) % 2 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
    have hmod : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hval : (x / 2 ^ k) % 2 with
    | zero => rfl
    | succ m =>
      have : m = 0 := by omega
      subst this
      rfl
  rw [h1, h2, Nat.mul_comm]

theorem evalBits_bitVec_prefix {N : Nat} (x : BitVec N) (k : Nat) :
    evalBits k (fun i => x.getLsbD i) = x.toNat % 2 ^ k := by
  induction k with
  | zero => simp [evalBits, Nat.mod_one]
  | succ m ih =>
    simp only [evalBits]
    rw [ih, BitVec.getLsbD, nat_mod_pow_succ]

theorem evalBits_bitVec_eq_toNat {N : Nat} (x : BitVec N) :
    evalBits N (fun i => x.getLsbD i) = x.toNat := by
  rw [evalBits_bitVec_prefix]
  exact Nat.mod_eq_of_lt x.isLt

theorem evalBits_not_bitVec {N : Nat} (x : BitVec N) :
    evalBits N (fun i => (~~~x).getLsbD i) + x.toNat + 1 = 2 ^ N := by
  rw [evalBits_bitVec_eq_toNat, BitVec.toNat_not]
  have hlt := x.isLt
  omega

theorem bitVec_eq_of_toNat_eq {N : Nat} {x y : BitVec N} (h : x.toNat = y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq h

/-! ## Section 2: Xilinx 7-Series `CARRY4` Primitive (UG474) -/

/-- `PRECYINIT` mux configuration inside a Xilinx 7-series `CARRY4` primitive. -/
inductive PreCyInit where
  | useCyInit
  | useCi
  deriving DecidableEq, Repr

/-- Hardware `MUXCY` carry-select multiplexer: `CO = if S then C else DI`. -/
def muxcy (s di c : Bool) : Bool :=
  if s then c else di

/-- Hardware `XORCY` sum gate: `O = S ⊕ C`. -/
def xorcy (s c : Bool) : Bool :=
  xor s c

/-- Single-bit full-adder identity for `MUXCY`/`XORCY` with `DI = a`. -/
theorem fullAdder_muxcy_di_a (a b c : Bool) :
    b2n (xorcy (xor a b) c) + 2 * b2n (muxcy (xor a b) a c) = b2n a + b2n b + b2n c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Single-bit `DI` encoding equivalence: `DI = b` equals `DI = a` when `S = a ⊕ b`. -/
theorem muxcy_di_b_eq_di_a (a b c : Bool) :
    muxcy (xor a b) b c = muxcy (xor a b) a c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Single-bit `DI` encoding equivalence: `DI = a ∧ b` equals `DI = a` when `S = a ⊕ b`. -/
theorem muxcy_di_and_eq_di_a (a b c : Bool) :
    muxcy (xor a b) (a && b) c = muxcy (xor a b) a c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Input bundle to a single Xilinx 7-series `CARRY4` slice primitive. -/
structure Carry4In where
  mode   : PreCyInit
  ci     : Bool
  cyinit : Bool
  di     : BitVec 4
  s      : BitVec 4
  deriving DecidableEq, Repr

/-- Output bundle from a single Xilinx 7-series `CARRY4` slice primitive. -/
structure Carry4Out where
  o  : BitVec 4
  co : BitVec 4
  deriving DecidableEq, Repr

/-- Top carry-out `CO[3]` of a `CARRY4` primitive (feeds `CI` of the slice above). -/
def Carry4Out.cout (out : Carry4Out) : Bool :=
  out.co.getLsbD 3

/-- Exact UG474 combinational semantics of a Xilinx 7-series `CARRY4` primitive. -/
def evalCarry4 (inp : Carry4In) : Carry4Out :=
  let c0 := match inp.mode with
    | .useCyInit => inp.cyinit
    | .useCi     => inp.ci
  let s0 := inp.s.getLsbD 0
  let s1 := inp.s.getLsbD 1
  let s2 := inp.s.getLsbD 2
  let s3 := inp.s.getLsbD 3
  let d0 := inp.di.getLsbD 0
  let d1 := inp.di.getLsbD 1
  let d2 := inp.di.getLsbD 2
  let d3 := inp.di.getLsbD 3
  let o0  := xorcy s0 c0
  let co0 := muxcy s0 d0 c0
  let o1  := xorcy s1 co0
  let co1 := muxcy s1 d1 co0
  let o2  := xorcy s2 co1
  let co2 := muxcy s2 d2 co1
  let o3  := xorcy s3 co2
  let co3 := muxcy s3 d3 co2
  { o  := pack4 o0 o1 o2 o3
  , co := pack4 co0 co1 co2 co3 }

/-- Exact 4-bit unsigned addition soundness of a single `CARRY4` slice. -/
theorem carry4_add4_nat_sound (a b : BitVec 4) (cin : Bool) :
    let out := evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a, s := a ^^^ b }
    out.o.toNat + b2n out.cout * 16 = a.toNat + b.toNat + b2n cin := by
  dsimp only [evalCarry4, Carry4Out.cout]
  rw [pack4_toNat, pack4_getLsbD_3]
  have ha : a.toNat = b2n (a.getLsbD 0) + 2 * b2n (a.getLsbD 1) +
      4 * b2n (a.getLsbD 2) + 8 * b2n (a.getLsbD 3) := by
    have := evalBits_bitVec_eq_toNat a
    simp only [evalBits] at this
    omega
  have hb : b.toNat = b2n (b.getLsbD 0) + 2 * b2n (b.getLsbD 1) +
      4 * b2n (b.getLsbD 2) + 8 * b2n (b.getLsbD 3) := by
    have := evalBits_bitVec_eq_toNat b
    simp only [evalBits] at this
    omega
  simp only [BitVec.getLsbD_xor]
  have h0 := fullAdder_muxcy_di_a (a.getLsbD 0) (b.getLsbD 0) cin
  have h1 := fullAdder_muxcy_di_a (a.getLsbD 1) (b.getLsbD 1)
    (muxcy (xor (a.getLsbD 0) (b.getLsbD 0)) (a.getLsbD 0) cin)
  have h2 := fullAdder_muxcy_di_a (a.getLsbD 2) (b.getLsbD 2)
    (muxcy (xor (a.getLsbD 1) (b.getLsbD 1)) (a.getLsbD 1)
      (muxcy (xor (a.getLsbD 0) (b.getLsbD 0)) (a.getLsbD 0) cin))
  have h3 := fullAdder_muxcy_di_a (a.getLsbD 3) (b.getLsbD 3)
    (muxcy (xor (a.getLsbD 2) (b.getLsbD 2)) (a.getLsbD 2)
      (muxcy (xor (a.getLsbD 1) (b.getLsbD 1)) (a.getLsbD 1)
        (muxcy (xor (a.getLsbD 0) (b.getLsbD 0)) (a.getLsbD 0) cin)))
  omega

/-- Exact 4-bit `BitVec 4` modular sum equality for a single `CARRY4` slice. -/
theorem carry4_add4_bv_sound (a b : BitVec 4) (cin : Bool) :
    (evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a, s := a ^^^ b }).o =
      a + b + BitVec.ofNat 4 (b2n cin) := by
  apply bitVec_eq_of_toNat_eq
  have hnat := carry4_add4_nat_sound a b cin
  have hlt := (evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a, s := a ^^^ b }).o.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Exact 4-bit carry-out threshold for a single `CARRY4` slice. -/
theorem carry4_add4_cout_iff (a b : BitVec 4) (cin : Bool) :
    (evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a, s := a ^^^ b }).cout =
      decide (a.toNat + b.toNat + b2n cin ≥ 16) := by
  have hnat := carry4_add4_nat_sound a b cin
  have hlt := (evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a, s := a ^^^ b }).o.isLt
  cases hc : (evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a, s := a ^^^ b }).cout <;>
    simp [hc, b2n] at hnat ⊢ <;> omega

/-- Exact 4-bit two's-complement subtraction on a single `CARRY4` slice (`CYINIT = true`, `S = a ^^^ ~~~b`). -/
theorem carry4_sub4_bv_sound (a b : BitVec 4) :
    (evalCarry4 { mode := .useCyInit, ci := false, cyinit := true, di := a, s := a ^^^ (~~~b) }).o =
      a - b := by
  rw [carry4_add4_bv_sound]
  apply bitVec_eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat, b2n, ↓reduceIte]
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- Active-low borrow characterization for 4-bit `CARRY4` subtraction: `CO[3] = true ↔ b ≤ a`. -/
theorem carry4_sub4_noborrow_iff (a b : BitVec 4) :
    (evalCarry4 { mode := .useCyInit, ci := false, cyinit := true, di := a, s := a ^^^ (~~~b) }).cout =
      decide (b.toNat ≤ a.toNat) := by
  rw [carry4_add4_cout_iff]
  simp only [BitVec.toNat_not, b2n]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega

/-! ## Section 3: Cascaded Multi-Slice `CARRY4` Chain (`4*m`-bit & Arbitrary `N`-bit) -/

/-- State produced by cascading `m` vertical Xilinx 7-series `CARRY4` slices. -/
structure Carry4ChainState where
  oSlice  : Nat → BitVec 4
  coSlice : Nat → BitVec 4
  cout    : Bool

/-- Extract output sum bit `k` from slice `k / 4`, lane `k % 4`. -/
def Carry4ChainState.oBit (st : Carry4ChainState) (k : Nat) : Bool :=
  (st.oSlice (k / 4)).getLsbD (k % 4)

/-- Extract carry-out bus bit `k` (`CO[k % 4]` of slice `k / 4`). -/
def Carry4ChainState.coBit (st : Carry4ChainState) (k : Nat) : Bool :=
  (st.coSlice (k / 4)).getLsbD (k % 4)

/-- Assemble the `N`-bit `O` output vector from a cascaded `CARRY4` chain. -/
def Carry4ChainState.oVec (st : Carry4ChainState) (N : Nat) : BitVec N :=
  bitsToBitVec N st.oBit

/-- Assemble the `N`-bit `CO` carry-bus vector from a cascaded `CARRY4` chain. -/
def Carry4ChainState.coVec (st : Carry4ChainState) (N : Nat) : BitVec N :=
  bitsToBitVec N st.coBit

/-- Cascade `m` `CARRY4` slices vertically: slice `0` uses `firstMode` with `cInit`,
    and each slice `j + 1` receives `CI := CO_j[3]` with `PRECYINIT = useCi`. -/
def evalCarry4ChainFrom (m : Nat) (sSlice diSlice : Nat → BitVec 4)
    (firstMode : PreCyInit) (cInit : Bool) : Carry4ChainState :=
  match m with
  | 0 =>
    { oSlice  := fun _ => 0#4
    , coSlice := fun _ => 0#4
    , cout    := cInit }
  | k + 1 =>
    let prev := evalCarry4ChainFrom k sSlice diSlice firstMode cInit
    let mode := if k == 0 then firstMode else .useCi
    let cur := evalCarry4
      { mode   := mode
      , ci     := prev.cout
      , cyinit := prev.cout
      , di     := diSlice k
      , s      := sSlice k }
    { oSlice  := fun j => if j == k then cur.o else prev.oSlice j
    , coSlice := fun j => if j == k then cur.co else prev.coSlice j
    , cout    := cur.cout }

/-- Standard bottom-anchored `m`-slice `CARRY4` chain (`PRECYINIT = useCyInit` on slice `0`). -/
def evalCarry4Chain (m : Nat) (sSlice diSlice : Nat → BitVec 4) (cyinit : Bool) :
    Carry4ChainState :=
  evalCarry4ChainFrom m sSlice diSlice .useCyInit cyinit

/-- Effective carry-in to slice `j` in an `m`-slice cascade equals `cInit` when `j = 0`,
    else the carry-out of the prefix of `j` slices. -/
theorem evalCarry4ChainFrom_slice_o_co (m : Nat) (sSlice diSlice : Nat → BitVec 4)
    (firstMode : PreCyInit) (cInit : Bool) (j : Nat) (hj : j < m) :
    let st := evalCarry4ChainFrom m sSlice diSlice firstMode cInit
    let cinJ := (evalCarry4ChainFrom j sSlice diSlice firstMode cInit).cout
    let cur := evalCarry4
      { mode   := if j == 0 then firstMode else .useCi
      , ci     := cinJ
      , cyinit := cinJ
      , di     := diSlice j
      , s      := sSlice j }
    st.oSlice j = cur.o ∧ st.coSlice j = cur.co := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j = k
    · subst hjk
      simp [evalCarry4ChainFrom]
    · have hjlt : j < k := by omega
      have hne : (j == k) = false := beq_false_of_ne hjk
      simp only [evalCarry4ChainFrom, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hjlt

/-- Top carry-out of a non-empty `(m + 1)`-slice chain equals `CO[3]` of slice `m`. -/
theorem evalCarry4ChainFrom_cout_eq_last_co3 (m : Nat) (sSlice diSlice : Nat → BitVec 4)
    (firstMode : PreCyInit) (cInit : Bool) :
    (evalCarry4ChainFrom (m + 1) sSlice diSlice firstMode cInit).cout =
      ((evalCarry4ChainFrom (m + 1) sSlice diSlice firstMode cInit).coSlice m).getLsbD 3 := by
  simp [evalCarry4ChainFrom, Carry4Out.cout]

/-- Slice-boundary composition theorem: cascading `m1` slices then `m2` slices (wiring
    `CI` of slice `m1` to `CO[3]` of slice `m1 - 1`) equals a single `(m1 + m2)`-slice cascade. -/
theorem carry4Chain_compose (m1 m2 : Nat) (sSlice diSlice : Nat → BitVec 4) (cyinit : Bool) :
    let low  := evalCarry4Chain m1 sSlice diSlice cyinit
    let high := evalCarry4ChainFrom m2
      (fun j => sSlice (m1 + j)) (fun j => diSlice (m1 + j)) .useCi low.cout
    let full := evalCarry4Chain (m1 + m2) sSlice diSlice cyinit
    full.cout = high.cout ∧
    (∀ j, j < m1 → full.oSlice j = low.oSlice j ∧ full.coSlice j = low.coSlice j) ∧
    (∀ j, j < m2 → full.oSlice (m1 + j) = high.oSlice j ∧ full.coSlice (m1 + j) = high.coSlice j) := by
  induction m2 with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [evalCarry4Chain, evalCarry4ChainFrom]
    · intro j _; simp [evalCarry4Chain]
    · intro j hj; omega
  | succ k ih =>
    rcases ih with ⟨hcout, hlow, hhigh⟩
    have hstep : m1 + (k + 1) = (m1 + k) + 1 := Nat.add_assoc m1 k 1
    have hmode_indep : ∀ (c : Bool) (s d : BitVec 4) (md1 md2 : PreCyInit),
        evalCarry4 { mode := md1, ci := c, cyinit := c, di := d, s := s } =
        evalCarry4 { mode := md2, ci := c, cyinit := c, di := d, s := s } := by
      intro c s d md1 md2
      cases md1 <;> cases md2 <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold evalCarry4Chain
      rw [hstep]
      simp only [evalCarry4ChainFrom]
      simp only [evalCarry4Chain] at hcout
      rw [hcout]
      rw [hmode_indep _ _ _ _ (if k == 0 then PreCyInit.useCi else PreCyInit.useCi)]
    · intro j hj
      unfold evalCarry4Chain
      rw [hstep]
      have hne : (j == m1 + k) = false := beq_false_of_ne (by omega)
      simp only [evalCarry4ChainFrom, hne, Bool.false_eq_true, ↓reduceIte]
      exact hlow j hj
    · intro j hj
      unfold evalCarry4Chain
      rw [hstep]
      by_cases hjk : j = k
      · subst hjk
        simp only [evalCarry4ChainFrom, beq_self_eq_true, ↓reduceIte]
        simp only [evalCarry4Chain] at hcout
        rw [hcout]
        rw [hmode_indep _ _ _ _ (if j == 0 then PreCyInit.useCi else PreCyInit.useCi)]
        exact ⟨rfl, rfl⟩
      · have hjlt : j < k := by omega
        have hne1 : (m1 + j == m1 + k) = false := beq_false_of_ne (by omega)
        have hne2 : (j == k) = false := beq_false_of_ne hjk
        simp only [evalCarry4ChainFrom, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        exact hhigh j hjlt

/-- Helper: lane-level carry-in for bit `k` in a `CARRY4` chain. -/
def chainCarryIn (st : Carry4ChainState) (cInit : Bool) (k : Nat) : Bool :=
  match k with
  | 0      => cInit
  | k' + 1 => st.coBit k'

/-- Universal bit-level `O` and `CO` recurrence for every bit `k < 4 * m` of a cascaded
    `CARRY4` chain: every lane `k` obeys the exact ripple-carry `XORCY`/`MUXCY` equations
    regardless of slice boundaries `k % 4 = 0, 1, 2, 3`. -/
theorem carry4Chain_bit_recurrence (m : Nat) (sSlice diSlice : Nat → BitVec 4)
    (cyinit : Bool) (k : Nat) (hk : k < 4 * m) :
    let st := evalCarry4Chain m sSlice diSlice cyinit
    let sk := (sSlice (k / 4)).getLsbD (k % 4)
    let dk := (diSlice (k / 4)).getLsbD (k % 4)
    let ck := chainCarryIn st cyinit k
    st.oBit k = xorcy sk ck ∧ st.coBit k = muxcy sk dk ck := by
  have hj : k / 4 < m := by omega
  have hslice := evalCarry4ChainFrom_slice_o_co m sSlice diSlice .useCyInit cyinit (k / 4) hj
  rcases hslice with ⟨hoSlice, hcoSlice⟩
  have hmode_indep : ∀ (c : Bool) (s d : BitVec 4) (md : PreCyInit),
      evalCarry4 { mode := md, ci := c, cyinit := c, di := d, s := s } =
      evalCarry4 { mode := .useCyInit, ci := c, cyinit := c, di := d, s := s } := by
    intro c s d md
    cases md <;> rfl
  rw [hmode_indep] at hoSlice hcoSlice
  have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · have hck : chainCarryIn (evalCarry4Chain m sSlice diSlice cyinit) cyinit k =
        (evalCarry4ChainFrom (k / 4) sSlice diSlice .useCyInit cyinit).cout := by
      cases k with
      | zero => simp [chainCarryIn, evalCarry4ChainFrom]
      | succ k' =>
        have hq : (k' + 1) / 4 = k' / 4 + 1 := by omega
        have hr : k' % 4 = 3 := by omega
        simp only [chainCarryIn, Carry4ChainState.coBit, evalCarry4Chain, hr]
        rw [hq, evalCarry4ChainFrom_cout_eq_last_co3]
        have hprev_slice := evalCarry4ChainFrom_slice_o_co m sSlice diSlice .useCyInit cyinit (k' / 4) (by omega)
        have hprev_slice2 := evalCarry4ChainFrom_slice_o_co (k' / 4 + 1) sSlice diSlice .useCyInit cyinit (k' / 4) (by omega)
        rw [hprev_slice.2, hprev_slice2.2]
    dsimp only [Carry4ChainState.oBit, Carry4ChainState.coBit, evalCarry4Chain]
    rw [h0, hoSlice, hcoSlice]
    simp only [evalCarry4Chain] at hck
    rw [hck]
    dsimp only [evalCarry4]
    rw [pack4_getLsbD_0, pack4_getLsbD_0]
    exact ⟨rfl, rfl⟩
  · have hk_pos : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hk_pos with ⟨k', rfl⟩
    have hq : k' / 4 = (k' + 1) / 4 := by omega
    have hr : k' % 4 = 0 := by omega
    dsimp only [Carry4ChainState.oBit, Carry4ChainState.coBit, chainCarryIn, evalCarry4Chain]
    rw [h1, hq, hr, hoSlice, hcoSlice]
    dsimp only [evalCarry4]
    rw [pack4_getLsbD_1, pack4_getLsbD_1, pack4_getLsbD_0]
    exact ⟨rfl, rfl⟩
  · have hk_pos : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hk_pos with ⟨k', rfl⟩
    have hq : k' / 4 = (k' + 1) / 4 := by omega
    have hr : k' % 4 = 1 := by omega
    dsimp only [Carry4ChainState.oBit, Carry4ChainState.coBit, chainCarryIn, evalCarry4Chain]
    rw [h2, hq, hr, hoSlice, hcoSlice]
    dsimp only [evalCarry4]
    rw [pack4_getLsbD_2, pack4_getLsbD_2, pack4_getLsbD_1]
    exact ⟨rfl, rfl⟩
  · have hk_pos : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hk_pos with ⟨k', rfl⟩
    have hq : k' / 4 = (k' + 1) / 4 := by omega
    have hr : k' % 4 = 2 := by omega
    dsimp only [Carry4ChainState.oBit, Carry4ChainState.coBit, chainCarryIn, evalCarry4Chain]
    rw [h3, hq, hr, hoSlice, hcoSlice]
    dsimp only [evalCarry4]
    rw [pack4_getLsbD_3, pack4_getLsbD_3, pack4_getLsbD_2]
    exact ⟨rfl, rfl⟩

/-! ## Section 4: Arbitrary `N`-Bit OpenXC7 `CARRY4` Adder & Subtractor -/

/-- Number of 4-bit `CARRY4` slices required for an `N`-bit ripple chain (`⌈N / 4⌉`). -/
def numSlices (N : Nat) : Nat := (N + 3) / 4

theorem le_four_mul_numSlices (N : Nat) : N ≤ 4 * numSlices N := by
  unfold numSlices
  omega

/-- Extract slice `j` (bits `4*j .. 4*j + 3`, zero-padded above `N`) of an `N`-bit vector. -/
def slice4OfBitVec {N : Nat} (x : BitVec N) (j : Nat) : BitVec 4 :=
  pack4 (x.getLsbD (4 * j)) (x.getLsbD (4 * j + 1))
        (x.getLsbD (4 * j + 2)) (x.getLsbD (4 * j + 3))

theorem slice4OfBitVec_getLsbD {N : Nat} (x : BitVec N) (k : Nat) :
    (slice4OfBitVec x (k / 4)).getLsbD (k % 4) = x.getLsbD k := by
  unfold slice4OfBitVec
  have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · rw [h0, pack4_getLsbD_0]; congr 1; omega
  · rw [h1, pack4_getLsbD_1]; congr 1; omega
  · rw [h2, pack4_getLsbD_2]; congr 1; omega
  · rw [h3, pack4_getLsbD_3]; congr 1; omega

/-- Supported OpenXC7/Yosys `DI` input encodings for `CARRY4` addition. -/
inductive DiMode where
  | useA
  | useB
  | useAnd
  deriving DecidableEq, Repr

/-- Arbitrary `N`-bit `CARRY4` ripple adder with selectable `DI` encoding. -/
def carry4AddNWithDi (N : Nat) (diMode : DiMode) (a b : BitVec N) (cin : Bool) :
    Carry4ChainState :=
  let sSlice  := fun j => slice4OfBitVec (a ^^^ b) j
  let diSlice := fun j =>
    match diMode with
    | .useA   => slice4OfBitVec a j
    | .useB   => slice4OfBitVec b j
    | .useAnd => slice4OfBitVec (a &&& b) j
  evalCarry4Chain (numSlices N) sSlice diSlice cin

/-- Canonical `N`-bit OpenXC7 `CARRY4` ripple adder (`DI = A`, `S = A ⊕ B`). -/
def carry4AddN (N : Nat) (a b : BitVec N) (cin : Bool) : Carry4ChainState :=
  carry4AddNWithDi N .useA a b cin

/-- Effective `N`-bit carry-out from a `CARRY4` chain (bit `N - 1` of `CO`, or `cin` if `N = 0`). -/
def carry4CoutN (N : Nat) (st : Carry4ChainState) (cin : Bool) : Bool :=
  match N with
  | 0     => cin
  | n + 1 => st.coBit n

/-- `N`-bit `CARRY4` two's-complement subtractor: computes `a - b - bin` via `a + ~b + !bin`. -/
def carry4SubN (N : Nat) (a b : BitVec N) (bin : Bool) : Carry4ChainState :=
  carry4AddN N a (~~~b) (!bin)

/-- Hardware signed two's-complement overflow flag `V = CO[N-1] ⊕ CO[N-2]` (for `N ≥ 2`),
    or `CO[0] ⊕ cin` for `N = 1`, `false` for `N = 0`. -/
def carry4SignedOverflow (N : Nat) (st : Carry4ChainState) (cin : Bool) : Bool :=
  match N with
  | 0     => false
  | 1     => xor (st.coBit 0) cin
  | n + 2 => xor (st.coBit (n + 1)) (st.coBit n)

/-- Fundamental prefix arithmetic invariant for `carry4AddN`: for every prefix width `k ≤ N`,
    the low `k` sum bits plus `2^k` times the carry out of bit `k - 1` equal the exact sum
    of the low `k` bits of `a`, `b`, and `cin`. -/
theorem carry4AddN_prefix_nat_sound (N : Nat) (a b : BitVec N) (cin : Bool)
    (k : Nat) (hk : k ≤ N) :
    let st := carry4AddN N a b cin
    evalBits k st.oBit + b2n (carry4CoutN k st cin) * 2 ^ k =
      evalBits k (fun i => a.getLsbD i) + evalBits k (fun i => b.getLsbD i) + b2n cin := by
  induction k with
  | zero =>
    simp [evalBits, carry4CoutN]
  | succ m ih =>
    have hm_le : m ≤ N := by omega
    have hm_lt : m < 4 * numSlices N := by
      have := le_four_mul_numSlices N
      omega
    have hrec := carry4Chain_bit_recurrence (numSlices N)
      (fun j => slice4OfBitVec (a ^^^ b) j) (fun j => slice4OfBitVec a j) cin m hm_lt
    simp only [slice4OfBitVec_getLsbD, BitVec.getLsbD_xor] at hrec
    have hfa := fullAdder_muxcy_di_a (a.getLsbD m) (b.getLsbD m)
      (chainCarryIn (carry4AddN N a b cin) cin m)
    have hcin_eq : chainCarryIn (carry4AddN N a b cin) cin m =
        carry4CoutN m (carry4AddN N a b cin) cin := by
      cases m <;> rfl
    have ih' := ih hm_le
    dsimp only [carry4AddN, carry4AddNWithDi] at hcin_eq hfa ih' ⊢
    simp only [evalBits, carry4CoutN]
    rw [hrec.1, hrec.2]
    rw [hcin_eq] at hfa
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : (b2n (xorcy (xor (a.getLsbD m) (b.getLsbD m))
          (carry4CoutN m (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin)) +
        2 * b2n (muxcy (xor (a.getLsbD m) (b.getLsbD m)) (a.getLsbD m)
          (carry4CoutN m (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin))) * 2 ^ m =
        (b2n (a.getLsbD m) + b2n (b.getLsbD m) +
          b2n (carry4CoutN m (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin)) * 2 ^ m := by
      rw [hfa]
    have hadd_eq :
        b2n (xorcy (xor (a.getLsbD m) (b.getLsbD m))
          (chainCarryIn (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin m)) * 2 ^ m +
        b2n (muxcy (xor (a.getLsbD m) (b.getLsbD m)) (a.getLsbD m)
          (chainCarryIn (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin m)) * (2 * 2 ^ m) =
        (b2n (a.getLsbD m) + b2n (b.getLsbD m) +
          b2n (carry4CoutN m (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin)) * 2 ^ m := by
      rw [hcin_eq, ← hmul]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm (b2n _)]
    have hdist :
        (b2n (a.getLsbD m) + b2n (b.getLsbD m) +
          b2n (carry4CoutN m (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin)) * 2 ^ m =
        b2n (a.getLsbD m) * 2 ^ m + b2n (b.getLsbD m) * 2 ^ m +
          b2n (carry4CoutN m (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j)
            (fun j => slice4OfBitVec a j) cin) cin) * 2 ^ m := by
      simp [Nat.add_mul]
    omega

/-- **Main Unsigned Addition Theorem (`Nat`)**: For ANY bit width `N : Nat`, the cascaded
    `CARRY4` chain computes exact `N`-bit unsigned addition with carry-out. -/
theorem carry4AddN_nat_sound (N : Nat) (a b : BitVec N) (cin : Bool) :
    let st := carry4AddN N a b cin
    (st.oVec N).toNat + b2n (carry4CoutN N st cin) * 2 ^ N =
      a.toNat + b.toNat + b2n cin := by
  dsimp only [Carry4ChainState.oVec]
  rw [bitsToBitVec_toNat]
  have h := carry4AddN_prefix_nat_sound N a b cin N (Nat.le_refl N)
  rw [evalBits_bitVec_eq_toNat a, evalBits_bitVec_eq_toNat b] at h
  exact h

/-- **Main Unsigned Addition Theorem (`BitVec N`)**: For ANY bit width `N : Nat`, the
    assembled `O` bit vector of the cascaded `CARRY4` chain equals `a + b + cin` in `BitVec N`. -/
theorem carry4AddN_bv_sound (N : Nat) (a b : BitVec N) (cin : Bool) :
    (carry4AddN N a b cin).oVec N = a + b + BitVec.ofNat N (b2n cin) := by
  apply bitVec_eq_of_toNat_eq
  have hnat := carry4AddN_nat_sound N a b cin
  have hlt := ((carry4AddN N a b cin).oVec N).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hmod : (a.toNat + b.toNat + b2n cin) % 2 ^ N = ((carry4AddN N a b cin).oVec N).toNat := by
    rw [← hnat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [← hmod, Nat.add_mod]

/-- **Carry-Out Threshold Theorem**: For ANY `N : Nat`, the `CARRY4` carry-out equals `true`
    iff `a.toNat + b.toNat + b2n cin ≥ 2 ^ N`. -/
theorem carry4AddN_cout_iff (N : Nat) (a b : BitVec N) (cin : Bool) :
    carry4CoutN N (carry4AddN N a b cin) cin =
      decide (a.toNat + b.toNat + b2n cin ≥ 2 ^ N) := by
  have hnat := carry4AddN_nat_sound N a b cin
  have hlt := ((carry4AddN N a b cin).oVec N).isLt
  cases hc : carry4CoutN N (carry4AddN N a b cin) cin <;>
    simp [hc, b2n] at hnat ⊢ <;> omega

/-- **Per-Bit `CO` Bus Specification Theorem**: For EVERY bit `k < N`, the `CARRY4` `CO` bus
    bit `coBit k` equals the exact carry out of the low `(k + 1)` bits. -/
theorem carry4AddN_coBit_iff (N : Nat) (a b : BitVec N) (cin : Bool)
    (k : Nat) (hk : k < N) :
    (carry4AddN N a b cin).coBit k =
      decide (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + b2n cin ≥ 2 ^ (k + 1)) := by
  have h := carry4AddN_prefix_nat_sound N a b cin (k + 1) (by omega)
  rw [evalBits_bitVec_prefix a, evalBits_bitVec_prefix b] at h
  simp only [carry4CoutN] at h
  have hlt := evalBits_lt (k + 1) (carry4AddN N a b cin).oBit
  cases hc : (carry4AddN N a b cin).coBit k <;>
    simp [hc, b2n] at h ⊢ <;> omega

/-- **`DI`-Encoding Invariance Theorem**: Choosing `DI = A`, `DI = B`, or `DI = A ∧ B` across
    an arbitrary `N`-bit `CARRY4` chain produces bit-for-bit identical `O` and `CO` vectors
    and identical carry-out. -/
theorem carry4AddN_diMode_invariant (N : Nat) (diMode : DiMode) (a b : BitVec N) (cin : Bool) :
    let st1 := carry4AddNWithDi N diMode a b cin
    let st2 := carry4AddN N a b cin
    st1.oVec N = st2.oVec N ∧ st1.coVec N = st2.coVec N ∧
    carry4CoutN N st1 cin = carry4CoutN N st2 cin := by
  let diFn : Nat → BitVec 4 := fun j =>
    match diMode with
    | .useA   => slice4OfBitVec a j
    | .useB   => slice4OfBitVec b j
    | .useAnd => slice4OfBitVec (a &&& b) j
  have hbits : ∀ k, k < 4 * numSlices N →
      (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j) diFn cin).oBit k =
        (carry4AddN N a b cin).oBit k ∧
      (evalCarry4Chain (numSlices N) (fun j => slice4OfBitVec (a ^^^ b) j) diFn cin).coBit k =
        (carry4AddN N a b cin).coBit k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := carry4Chain_bit_recurrence (numSlices N)
        (fun j => slice4OfBitVec (a ^^^ b) j) diFn cin 0 hk
      have h2 := carry4Chain_bit_recurrence (numSlices N)
        (fun j => slice4OfBitVec (a ^^^ b) j) (fun j => slice4OfBitVec a j) cin 0 hk
      dsimp only [carry4AddN, carry4AddNWithDi]
      rw [h1.1, h1.2, h2.1, h2.2]
      refine ⟨rfl, ?_⟩
      simp only [chainCarryIn, slice4OfBitVec_getLsbD, BitVec.getLsbD_xor, diFn]
      cases diMode
      · simp only [slice4OfBitVec_getLsbD]
      · simp only [slice4OfBitVec_getLsbD]
        exact muxcy_di_b_eq_di_a _ _ _
      · simp only [slice4OfBitVec_getLsbD, BitVec.getLsbD_and]
        exact muxcy_di_and_eq_di_a _ _ _
    | succ m ih =>
      intro hm
      have hm_prev := ih (by omega)
      have h1 := carry4Chain_bit_recurrence (numSlices N)
        (fun j => slice4OfBitVec (a ^^^ b) j) diFn cin (m + 1) hm
      have h2 := carry4Chain_bit_recurrence (numSlices N)
        (fun j => slice4OfBitVec (a ^^^ b) j) (fun j => slice4OfBitVec a j) cin (m + 1) hm
      dsimp only [carry4AddN, carry4AddNWithDi] at hm_prev ⊢
      rw [h1.1, h1.2, h2.1, h2.2]
      simp only [chainCarryIn]
      rw [hm_prev.2]
      refine ⟨rfl, ?_⟩
      simp only [slice4OfBitVec_getLsbD, BitVec.getLsbD_xor, diFn]
      cases diMode
      · simp only [slice4OfBitVec_getLsbD]
      · simp only [slice4OfBitVec_getLsbD]
        exact muxcy_di_b_eq_di_a _ _ _
      · simp only [slice4OfBitVec_getLsbD, BitVec.getLsbD_and]
        exact muxcy_di_and_eq_di_a _ _ _
  have hle := le_four_mul_numSlices N
  refine ⟨?_, ?_, ?_⟩
  · apply bitVec_eq_of_toNat_eq
    simp only [Carry4ChainState.oVec, bitsToBitVec_toNat]
    exact evalBits_congr (fun i hi => (hbits i (by omega)).1)
  · apply bitVec_eq_of_toNat_eq
    simp only [Carry4ChainState.coVec, bitsToBitVec_toNat]
    exact evalBits_congr (fun i hi => (hbits i (by omega)).2)
  · cases N with
    | zero => rfl
    | succ n => exact (hbits n (by omega)).2

/-! ## Section 5: Arbitrary `N`-Bit Unsigned & Borrow Subtraction Soundness -/

/-- **Main Unsigned Subtraction Theorem (`BitVec N`)**: For ANY `N : Nat` and borrow-in `bin`,
    the cascaded `CARRY4` subtractor computes exact `a - b - bin` in `BitVec N`. -/
theorem carry4SubN_bv_sound (N : Nat) (a b : BitVec N) (bin : Bool) :
    (carry4SubN N a b bin).oVec N = a - b - BitVec.ofNat N (b2n bin) := by
  unfold carry4SubN
  rw [carry4AddN_bv_sound]
  apply bitVec_eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have ha := a.isLt
  have hb := b.isLt
  cases bin
  · simp only [Bool.not_false, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.sub_zero]
    have h1 : ((a.toNat + (2 ^ N - 1 - b.toNat)) % 2 ^ N + 1 % 2 ^ N) % 2 ^ N =
              (a.toNat + (2 ^ N - 1 - b.toNat) + 1) % 2 ^ N := by
      rw [← Nat.add_mod]
    have h2 : a.toNat + (2 ^ N - 1 - b.toNat) + 1 = 2 ^ N - b.toNat + a.toNat := by omega
    rw [h1, h2, Nat.add_mod_left, Nat.mod_mod]
  · simp only [Bool.not_true, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.add_zero]
    by_cases hN : N = 0
    · subst hN; simp [Nat.mod_one]
    · have h1lt : 1 < 2 ^ N := by
        have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
      have h3 : (2 ^ N - 1 + (2 ^ N - b.toNat + a.toNat) % 2 ^ N) % 2 ^ N =
          (2 ^ N - 1 + (2 ^ N - b.toNat + a.toNat)) % 2 ^ N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h3]
      have h4 : 2 ^ N - 1 + (2 ^ N - b.toNat + a.toNat) =
          (a.toNat + (2 ^ N - 1 - b.toNat)) + 2 ^ N := by omega
      rw [h4, Nat.add_mod_right]

/-- Corollary: `carry4SubN` with `bin = false` equals exact `a - b` in `BitVec N`. -/
theorem carry4SubN_no_bin_bv_sound (N : Nat) (a b : BitVec N) :
    (carry4SubN N a b false).oVec N = a - b := by
  rw [carry4SubN_bv_sound]
  simp [b2n]

/-- Exact `Nat` equation for `carry4SubN` (without borrow-in). -/
theorem carry4SubN_nat_sound (N : Nat) (a b : BitVec N) :
    let st := carry4SubN N a b false
    (st.oVec N).toNat + b2n (carry4CoutN N st true) * 2 ^ N =
      a.toNat + (2 ^ N - 1 - b.toNat) + 1 := by
  unfold carry4SubN
  have h := carry4AddN_nat_sound N a (~~~b) true
  simpa [BitVec.toNat_not, b2n] using h

/-- Active-low borrow characterization for arbitrary `N`-bit `CARRY4` subtraction:
    `cout = true ↔ b.toNat ≤ a.toNat` (i.e. no unsigned underflow / borrow). -/
theorem carry4SubN_noborrow_iff (N : Nat) (a b : BitVec N) :
    carry4CoutN N (carry4SubN N a b false) true = decide (b.toNat ≤ a.toNat) := by
  unfold carry4SubN
  simp only [Bool.not_false]
  rw [carry4AddN_cout_iff]
  simp only [BitVec.toNat_not, b2n]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega

/-- When `b.toNat ≤ a.toNat`, `carry4SubN` computes exact natural-number subtraction `a.toNat - b.toNat`. -/
theorem carry4SubN_exact_nat_of_le (N : Nat) (a b : BitVec N) (hle : b.toNat ≤ a.toNat) :
    ((carry4SubN N a b false).oVec N).toNat = a.toNat - b.toNat := by
  have hnat := carry4SubN_nat_sound N a b
  dsimp only at hnat
  have hnb := carry4SubN_noborrow_iff N a b
  simp only [hle, decide_true] at hnb
  rw [hnb] at hnat
  simp only [b2n, ↓reduceIte] at hnat
  have ha := a.isLt
  have hb := b.isLt
  omega

/-! ## Section 6: Arbitrary `N`-Bit Two's-Complement Signed Addition, Subtraction & Overflow -/

/-- Two's-complement `.toInt` formula in terms of `.toNat` and MSB (`getLsbD n`). -/
theorem bitVec_toInt_eq_toNat_sub_msb {n : Nat} (x : BitVec (n + 1)) :
    x.toInt = (x.toNat : Int) - (b2n (x.getLsbD n) : Int) * (2 ^ (n + 1) : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt := x.isLt
  have hmsb : x.getLsbD n = decide (2 ^ n ≤ x.toNat) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    by_cases hge : 2 ^ n ≤ x.toNat
    · have : x.toNat / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [hge, this]
    · have : x.toNat / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, this]
  rw [hmsb]
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases hge : 2 ^ n ≤ x.toNat
  · have hnot : ¬ (2 * x.toNat < 2 ^ (n + 1)) := by omega
    simp [hge, hnot, b2n]
  · have hlt2 : 2 * x.toNat < 2 ^ (n + 1) := by omega
    simp [hge, hlt2, b2n]

/-- Two's-complement bitwise-NOT identity: `(~~~b).toInt + 1 = -b.toInt`. -/
theorem bitVec_toInt_not_add_one {n : Nat} (b : BitVec (n + 1)) :
    (~~~b).toInt + 1 = -b.toInt := by
  rw [bitVec_toInt_eq_toNat_sub_msb (~~~b), bitVec_toInt_eq_toNat_sub_msb b]
  rw [BitVec.toNat_not, BitVec.getLsbD_not]
  have hlt := b.isLt
  have hni : decide (n < n + 1) = true := decide_eq_true (Nat.lt_succ_self n)
  simp only [hni, Bool.true_and]
  have hcast : ((2 ^ (n + 1) : Nat) : Int) = (2 ^ (n + 1) : Int) := by simp
  cases hb : b.getLsbD n <;> simp only [Bool.not_false, Bool.not_true, b2n,
    Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Two's-Complement Signed Addition Theorem (`BitVec.toInt`)**: The `CARRY4` `O` vector
    has the exact two's-complement integer value of `(a + b + cin)`. -/
theorem carry4AddN_toInt_sound (N : Nat) (a b : BitVec N) (cin : Bool) :
    ((carry4AddN N a b cin).oVec N).toInt = (a + b + BitVec.ofNat N (b2n cin)).toInt := by
  rw [carry4AddN_bv_sound]

/-- **Two's-Complement Signed Subtraction Theorem (`BitVec.toInt`)**: The `CARRY4` subtractor
    `O` vector has the exact two's-complement integer value of `(a - b)`. -/
theorem carry4SubN_toInt_sound (N : Nat) (a b : BitVec N) :
    ((carry4SubN N a b false).oVec N).toInt = (a - b).toInt := by
  rw [carry4SubN_no_bin_bv_sound]

/-- **Hardware Signed Overflow Theorem for Addition (`V = CO[N-1] ⊕ CO[N-2]`)**:
    For any `N = n + 1 ≥ 1`, the hardware overflow flag `carry4SignedOverflow (n + 1) st cin`
    equals `true` iff the mathematical signed sum `a.toInt + b.toInt + cin` falls outside the
    representable two's-complement range `[ -2^n, 2^n - 1 ]`. -/
theorem carry4AddN_signed_overflow_iff (n : Nat) (a b : BitVec (n + 1)) (cin : Bool) :
    let st := carry4AddN (n + 1) a b cin
    let exactSum : Int := a.toInt + b.toInt + (b2n cin : Int)
    carry4SignedOverflow (n + 1) st cin =
      decide (exactSum < -(2 ^ n : Int) ∨ (2 ^ n : Int) ≤ exactSum) := by
  dsimp only
  have hpref := carry4AddN_prefix_nat_sound (n + 1) a b cin n (by omega)
  rw [evalBits_bitVec_prefix a, evalBits_bitVec_prefix b] at hpref
  have ha_split := nat_mod_pow_succ a.toNat n
  have hb_split := nat_mod_pow_succ b.toNat n
  rw [Nat.mod_eq_of_lt a.isLt] at ha_split
  rw [Nat.mod_eq_of_lt b.isLt] at hb_split
  have hov_eq : carry4SignedOverflow (n + 1) (carry4AddN (n + 1) a b cin) cin =
      xor ((carry4AddN (n + 1) a b cin).coBit n)
          (carry4CoutN n (carry4AddN (n + 1) a b cin) cin) := by
    cases n <;> rfl
  rw [hov_eq]
  rw [bitVec_toInt_eq_toNat_sub_msb a, bitVec_toInt_eq_toNat_sub_msb b]
  have ha_mod_lt : a.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hb_mod_lt : b.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have ho_low_lt : evalBits n (carry4AddN (n + 1) a b cin).oBit < 2 ^ n := evalBits_lt n _
  have hpowZ : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hmsb_rec := carry4Chain_bit_recurrence (numSlices (n + 1))
    (fun j => slice4OfBitVec (a ^^^ b) j) (fun j => slice4OfBitVec a j) cin n
    (by have := le_four_mul_numSlices (n + 1); omega)
  simp only [slice4OfBitVec_getLsbD, BitVec.getLsbD_xor] at hmsb_rec
  have hcin_n : chainCarryIn (carry4AddN (n + 1) a b cin) cin n =
      carry4CoutN n (carry4AddN (n + 1) a b cin) cin := by
    cases n <;> rfl
  have hco_n : (carry4AddN (n + 1) a b cin).coBit n =
      muxcy (xor (a.getLsbD n) (b.getLsbD n)) (a.getLsbD n)
        (carry4CoutN n (carry4AddN (n + 1) a b cin) cin) := by
    dsimp only [carry4AddN, carry4AddNWithDi] at hcin_n ⊢
    rw [hmsb_rec.2, hcin_n]
  rw [hco_n]
  have ha_msb_eq : a.toNat.testBit n = a.getLsbD n := rfl
  have hb_msb_eq : b.toNat.testBit n = b.getLsbD n := rfl
  rw [ha_msb_eq] at ha_split
  rw [hb_msb_eq] at hb_split
  have hcastN : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by simp
  have hcastN1 : ((2 ^ (n + 1) : Nat) : Int) = (2 ^ (n + 1) : Int) := by simp
  cases haM : a.getLsbD n <;> cases hbM : b.getLsbD n <;>
    cases hcN : carry4CoutN n (carry4AddN (n + 1) a b cin) cin <;>
    simp only [haM, hbM, hcN, muxcy, xor, b2n, Bool.false_eq_true, ↓reduceIte,
      Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true] at hpref ha_split hb_split ⊢ <;>
    symm <;> (try rw [decide_eq_true_iff]) <;> (try rw [decide_eq_false_iff_not]) <;>
    omega

/-- **Exact No-Overflow Signed Addition Theorem**: When the `CARRY4` hardware overflow flag
    `V = CO[N-1] ⊕ CO[N-2]` is `false`, `O.toInt` equals the exact mathematical integer sum
    `a.toInt + b.toInt + cin` with zero wrap-around. -/
theorem carry4AddN_toInt_exact_no_overflow (n : Nat) (a b : BitVec (n + 1)) (cin : Bool)
    (hno : carry4SignedOverflow (n + 1) (carry4AddN (n + 1) a b cin) cin = false) :
    ((carry4AddN (n + 1) a b cin).oVec (n + 1)).toInt =
      a.toInt + b.toInt + (b2n cin : Int) := by
  have hov := carry4AddN_signed_overflow_iff n a b cin
  dsimp only at hov
  rw [hno] at hov
  have hrange : -(2 ^ n : Int) ≤ a.toInt + b.toInt + (b2n cin : Int) ∧
      a.toInt + b.toInt + (b2n cin : Int) < (2 ^ n : Int) := by
    by_cases h : a.toInt + b.toInt + (b2n cin : Int) < -(2 ^ n : Int) ∨
        (2 ^ n : Int) ≤ a.toInt + b.toInt + (b2n cin : Int)
    · simp [h] at hov
    · omega
  rw [carry4AddN_toInt_sound]
  have hfull := carry4AddN_nat_sound (n + 1) a b cin
  dsimp only at hfull
  rw [carry4AddN_bv_sound] at hfull
  let o := a + b + BitVec.ofNat (n + 1) (b2n cin)
  change o.toInt = a.toInt + b.toInt + (b2n cin : Int)
  change o.toNat + b2n (carry4CoutN (n + 1) (carry4AddN (n + 1) a b cin) cin) * 2 ^ (n + 1) =
    a.toNat + b.toNat + b2n cin at hfull
  have ho_range : -(2 ^ n : Int) ≤ o.toInt ∧ o.toInt < (2 ^ n : Int) :=
    ⟨BitVec.le_toInt (x := o), BitVec.toInt_lt (x := o)⟩
  rw [bitVec_toInt_eq_toNat_sub_msb o] at ho_range ⊢
  rw [bitVec_toInt_eq_toNat_sub_msb a, bitVec_toInt_eq_toNat_sub_msb b] at hrange ⊢
  have hpowZ : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hcastN1 : ((2 ^ (n + 1) : Nat) : Int) = (2 ^ (n + 1) : Int) := by simp
  cases hoM : o.getLsbD n <;> cases haM : a.getLsbD n <;> cases hbM : b.getLsbD n <;>
    cases hc : carry4CoutN (n + 1) (carry4AddN (n + 1) a b cin) cin <;>
    simp only [hoM, haM, hbM, hc, b2n, Bool.false_eq_true, ↓reduceIte] at hfull hrange ho_range ⊢ <;>
    omega

/-- **Hardware Signed Overflow Theorem for Subtraction (`V = CO[N-1] ⊕ CO[N-2]`)**:
    For any `N = n + 1 ≥ 1`, the hardware overflow flag of `carry4SubN` equals `true` iff
    the mathematical signed difference `a.toInt - b.toInt` falls outside `[ -2^n, 2^n - 1 ]`. -/
theorem carry4SubN_signed_overflow_iff (n : Nat) (a b : BitVec (n + 1)) :
    let st := carry4SubN (n + 1) a b false
    let exactDiff : Int := a.toInt - b.toInt
    carry4SignedOverflow (n + 1) st true =
      decide (exactDiff < -(2 ^ n : Int) ∨ (2 ^ n : Int) ≤ exactDiff) := by
  unfold carry4SubN
  simp only [Bool.not_false]
  rw [carry4AddN_signed_overflow_iff n a (~~~b) true]
  have hnot := bitVec_toInt_not_add_one b
  simp only [b2n, ↓reduceIte, Int.ofNat_one]
  have heq : a.toInt + (~~~b).toInt + (1 : Int) = a.toInt - b.toInt := by omega
  rw [heq]

/-- **Exact No-Overflow Signed Subtraction Theorem**: When the `CARRY4` subtractor overflow
    flag `V = CO[N-1] ⊕ CO[N-2]` is `false`, `O.toInt = a.toInt - b.toInt` exactly. -/
theorem carry4SubN_toInt_exact_no_overflow (n : Nat) (a b : BitVec (n + 1))
    (hno : carry4SignedOverflow (n + 1) (carry4SubN (n + 1) a b false) true = false) :
    ((carry4SubN (n + 1) a b false).oVec (n + 1)).toInt = a.toInt - b.toInt := by
  unfold carry4SubN at hno ⊢
  simp only [Bool.not_false] at hno ⊢
  rw [carry4AddN_toInt_exact_no_overflow n a (~~~b) true hno]
  have hnot := bitVec_toInt_not_add_one b
  simp only [b2n, ↓reduceIte]
  omega

/-! ## Section 7: Algebraic Laws Inherited by Cascaded `CARRY4` Chains -/

/-- Commutativity of `N`-bit `CARRY4` addition (`O` vector and `cout`). -/
theorem carry4AddN_comm (N : Nat) (a b : BitVec N) (cin : Bool) :
    (carry4AddN N a b cin).oVec N = (carry4AddN N b a cin).oVec N ∧
    carry4CoutN N (carry4AddN N a b cin) cin = carry4CoutN N (carry4AddN N b a cin) cin := by
  constructor
  · rw [carry4AddN_bv_sound, carry4AddN_bv_sound, BitVec.add_comm a b]
  · rw [carry4AddN_cout_iff, carry4AddN_cout_iff, Nat.add_comm a.toNat b.toNat]

/-- Additive right identity of `N`-bit `CARRY4` addition with `cin = false`. -/
theorem carry4AddN_zero_right (N : Nat) (a : BitVec N) :
    (carry4AddN N a (0#N) false).oVec N = a ∧
    carry4CoutN N (carry4AddN N a (0#N) false) false = false := by
  constructor
  · rw [carry4AddN_bv_sound]
    simp [b2n]
  · rw [carry4AddN_cout_iff]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, b2n, Nat.add_zero]
    have hlt := a.isLt
    simp [Nat.not_le.mpr hlt]

/-- Self-subtraction on `CARRY4` yields `0#N` with `noborrow = true`. -/
theorem carry4SubN_self (N : Nat) (a : BitVec N) :
    (carry4SubN N a a false).oVec N = 0#N ∧
    carry4CoutN N (carry4SubN N a a false) true = true := by
  constructor
  · rw [carry4SubN_no_bin_bv_sound, BitVec.sub_self]
  · rw [carry4SubN_noborrow_iff]
    simp

/-- Add-then-subtract round-trip cancellation on `N`-bit `CARRY4` chains. -/
theorem carry4SubN_addN_cancel (N : Nat) (a b : BitVec N) :
    (carry4SubN N ((carry4AddN N a b false).oVec N) b false).oVec N = a := by
  rw [carry4SubN_no_bin_bv_sound, carry4AddN_bv_sound]
  apply bitVec_eq_of_toNat_eq
  simp only [b2n, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (2 ^ N - b.toNat + (a.toNat + b.toNat) % 2 ^ N) % 2 ^ N =
      (2 ^ N - b.toNat + (a.toNat + b.toNat)) % 2 ^ N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : 2 ^ N - b.toNat + (a.toNat + b.toNat) = a.toNat + 2 ^ N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-! ## Section 8: Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy chain 1: Drops the inter-slice `CO[3] → CI` wire (ties upper slice `CI = false`). -/
def buggyDropInterSliceCi (a b : BitVec 8) : BitVec 8 :=
  let low  := evalCarry4 { mode := .useCyInit, ci := false, cyinit := false,
                           di := slice4OfBitVec a 0, s := slice4OfBitVec (a ^^^ b) 0 }
  let high := evalCarry4 { mode := .useCi, ci := false, cyinit := false,
                           di := slice4OfBitVec a 1, s := slice4OfBitVec (a ^^^ b) 1 }
  bitsToBitVec 8 (fun k => if k < 4 then low.o.getLsbD k else high.o.getLsbD (k - 4))

/-- Negative Control 1: Dropping the inter-slice `CO[3] → CI` cascade wire is unsound
    (counterexample: `0x0F + 0x01` yields `0x00` instead of `0x10`). -/
theorem neg_drop_inter_slice_ci_unsound :
    ¬ (∀ a b : BitVec 8, buggyDropInterSliceCi a b = a + b) := by
  intro h
  have hce := h (0x0F#8) (0x01#8)
  revert hce
  decide

/-- Buggy subtractor 2: Sets `CYINIT = false` instead of `CYINIT = true` for two's-complement
    subtraction (omits the `+1` in `a + ~b + 1`). -/
def buggySubCyInitFalse (N : Nat) (a b : BitVec N) : BitVec N :=
  (carry4AddN N a (~~~b) false).oVec N

/-- Negative Control 2: Lowering subtraction with `CYINIT = false` is unsound
    (off by 1: `5 - 3` yields `1` instead of `2`). -/
theorem neg_sub_cyinit_false_unsound :
    ¬ (∀ a b : BitVec 8, buggySubCyInitFalse 8 a b = a - b) := by
  intro h
  have hce := h (5#8) (3#8)
  revert hce
  decide

/-- Buggy adder 3: Drives `DI = a ^^^ b` (wiring `S` into `DI`) instead of `DI = a` / `a &&& b`. -/
def buggyDiXorAdd4 (a b : BitVec 4) (cin : Bool) : Carry4Out :=
  evalCarry4 { mode := .useCyInit, ci := false, cyinit := cin, di := a ^^^ b, s := a ^^^ b }

/-- Negative Control 3: Driving `DI = a ^^^ b` corrupts carry generation when `a = b = 1`
    (counterexample: `0x1 + 0x1` yields `0x0` instead of `0x2`). -/
theorem neg_wrong_di_xor_unsound :
    ¬ (∀ a b : BitVec 4, (buggyDiXorAdd4 a b false).o = a + b) := by
  intro h
  have hce := h (1#4) (1#4)
  revert hce
  decide

/-- Buggy primitive 4: Swapped `MUXCY` select polarity (`if s then di else c`). -/
def buggyEvalCarry4SwappedMux (inp : Carry4In) : Carry4Out :=
  let c0 := match inp.mode with
    | .useCyInit => inp.cyinit
    | .useCi     => inp.ci
  let muxBad (s di c : Bool) : Bool := if s then di else c
  let s0 := inp.s.getLsbD 0; let d0 := inp.di.getLsbD 0
  let s1 := inp.s.getLsbD 1; let d1 := inp.di.getLsbD 1
  let s2 := inp.s.getLsbD 2; let d2 := inp.di.getLsbD 2
  let s3 := inp.s.getLsbD 3; let d3 := inp.di.getLsbD 3
  let o0 := xorcy s0 c0;  let co0 := muxBad s0 d0 c0
  let o1 := xorcy s1 co0; let co1 := muxBad s1 d1 co0
  let o2 := xorcy s2 co1; let co2 := muxBad s2 d2 co1
  let o3 := xorcy s3 co2; let co3 := muxBad s3 d3 co2
  { o := pack4 o0 o1 o2 o3, co := pack4 co0 co1 co2 co3 }

/-- Negative Control 4: Inverting `MUXCY` select polarity is unsound
    (counterexample: `0x1 + 0x1` with `cin = false` yields `0x0` instead of `0x2`). -/
theorem neg_swap_muxcy_polarity_unsound :
    ¬ (∀ a b : BitVec 4,
        (buggyEvalCarry4SwappedMux
          { mode := .useCyInit, ci := false, cyinit := false, di := a, s := a ^^^ b }).o = a + b) := by
  intro h
  have hce := h (1#4) (1#4)
  revert hce
  decide

/-- Negative Control 5: For a non-multiple-of-4 width (`N = 5`), reading `CO[3]` of the top
    slice (`st.cout`) instead of `CO[(N-1)%4] = CO[0]` drops the 5-bit carry-out
    (counterexample: `0x1F + 0x01` has 5-bit carry-out `true` at `CO[0]`, but `CO[3] = false`). -/
theorem neg_non_aligned_top_co3_unsound :
    ¬ (∀ a b : BitVec 5,
        (carry4AddN 5 a b false).cout = decide (a.toNat + b.toNat ≥ 32)) := by
  intro h
  have hce := h (0x1F#5) (0x01#5)
  revert hce
  decide

/-- Negative Control 6: Using unsigned `cout` (`CO[N-1]`) alone as the signed two's-complement
    overflow flag is unsound (counterexample: 4-bit signed `4 + 4 = 8` overflows with
    `CO[3] = false` while `CO[3] ⊕ CO[2] = true`). -/
theorem neg_signed_overflow_cout_alone_unsound :
    ¬ (∀ a b : BitVec 4,
        carry4CoutN 4 (carry4AddN 4 a b false) false =
          carry4SignedOverflow 4 (carry4AddN 4 a b false) false) := by
  intro h
  have hce := h (4#4) (4#4)
  revert hce
  decide

/-! ## Section 9: Executable Kernel-Reduced `rfl`/`decide` Witnesses -/

/-- Witness 1: Single-slice 4-bit `CARRY4` add with carry-out (`0xF + 0x1 = 0x0, cout = true`). -/
theorem witness_carry4_add4_wrap :
    (carry4AddN 4 (0xF#4) (0x1#4) false).oVec 4 = 0x0#4 ∧
    carry4CoutN 4 (carry4AddN 4 (0xF#4) (0x1#4) false) false = true := by
  decide

/-- Witness 2: Two-slice 8-bit `CARRY4` cascade across slice boundary (`0x7F + 0x01 = 0x80`). -/
theorem witness_carry4_add8_slice_boundary :
    (carry4AddN 8 (0x7F#8) (0x01#8) false).oVec 8 = 0x80#8 ∧
    carry4CoutN 8 (carry4AddN 8 (0x7F#8) (0x01#8) false) false = false ∧
    carry4SignedOverflow 8 (carry4AddN 8 (0x7F#8) (0x01#8) false) false = true := by
  decide

/-- Witness 3: Non-multiple-of-4 5-bit `CARRY4` add (`0x1F + 0x01 = 0x00, cout = true` on lane 0). -/
theorem witness_carry4_add5_non_aligned :
    (carry4AddN 5 (0x1F#5) (0x01#5) false).oVec 5 = 0x00#5 ∧
    carry4CoutN 5 (carry4AddN 5 (0x1F#5) (0x01#5) false) false = true := by
  decide

/-- Witness 4: Four-slice 16-bit full ripple carry propagation (`0xFFFF + 0x0001 = 0x0000, cout = true`). -/
theorem witness_carry4_add16_full_ripple :
    (carry4AddN 16 (0xFFFF#16) (0x0001#16) false).oVec 16 = 0x0000#16 ∧
    carry4CoutN 16 (carry4AddN 16 (0xFFFF#16) (0x0001#16) false) false = true := by
  decide

/-- Witness 5: Eight-slice 32-bit `CARRY4` ripple addition (`0x12345678 + 0x9ABCDEF0 = 0xACF13568`). -/
theorem witness_carry4_add32_exact :
    (carry4AddN 32 (0x12345678#32) (0x9ABCDEF0#32) false).oVec 32 = 0xACF13568#32 ∧
    carry4CoutN 32 (carry4AddN 32 (0x12345678#32) (0x9ABCDEF0#32) false) false = false := by
  decide

/-- Witness 6: Two-slice 8-bit `CARRY4` subtraction without borrow and with borrow. -/
theorem witness_carry4_sub8_borrow_and_noborrow :
    (carry4SubN 8 (0x5A#8) (0x23#8) false).oVec 8 = 0x37#8 ∧
    carry4CoutN 8 (carry4SubN 8 (0x5A#8) (0x23#8) false) true = true ∧
    (carry4SubN 8 (0x23#8) (0x5A#8) false).oVec 8 = 0xC9#8 ∧
    carry4CoutN 8 (carry4SubN 8 (0x23#8) (0x5A#8) false) true = false := by
  decide

/-- Witness 7: Non-multiple-of-4 13-bit `CARRY4` subtraction (`0x1234 - 0x0456 = 0x0DDE`). -/
theorem witness_carry4_sub13_non_aligned :
    (carry4SubN 13 (0x1234#13) (0x0456#13) false).oVec 13 = 0x0DDE#13 ∧
    carry4CoutN 13 (carry4SubN 13 (0x1234#13) (0x0456#13) false) true = true := by
  decide

/-- Witness 8: Direct `rfl` kernel reduction for 8-bit `CARRY4` `DI`-encoding equality. -/
theorem witness_carry4_di_encodings_rfl :
    (carry4AddNWithDi 8 .useA (0x3D#8) (0x57#8) true).oVec 8 =
    (carry4AddNWithDi 8 .useAnd (0x3D#8) (0x57#8) true).oVec 8 :=
  rfl

/-! ## Section 10: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- **Master Soundness Theorem (`openxc7_carry4_ripple_add_master_soundness`)**:
    Unifies exact arbitrary-`N`-bit unsigned addition, carry-out, per-bit `CO` bus,
    `DI`-encoding invariance, unsigned/borrow subtraction, and two's-complement signed
    addition/subtraction with exact hardware overflow detection `V = CO[N-1] ⊕ CO[N-2]`. -/
theorem openxc7_carry4_ripple_add_master_soundness :
    (∀ (N : Nat) (a b : BitVec N) (cin : Bool),
      (carry4AddN N a b cin).oVec N = a + b + BitVec.ofNat N (b2n cin) ∧
      ((carry4AddN N a b cin).oVec N).toNat +
        b2n (carry4CoutN N (carry4AddN N a b cin) cin) * 2 ^ N =
        a.toNat + b.toNat + b2n cin) ∧
    (∀ (N : Nat) (a b : BitVec N) (bin : Bool),
      (carry4SubN N a b bin).oVec N = a - b - BitVec.ofNat N (b2n bin) ∧
      carry4CoutN N (carry4SubN N a b false) true = decide (b.toNat ≤ a.toNat)) ∧
    (∀ (n : Nat) (a b : BitVec (n + 1)) (cin : Bool),
      carry4SignedOverflow (n + 1) (carry4AddN (n + 1) a b cin) cin =
        decide (a.toInt + b.toInt + (b2n cin : Int) < -(2 ^ n : Int) ∨
                (2 ^ n : Int) ≤ a.toInt + b.toInt + (b2n cin : Int)) ∧
      carry4SignedOverflow (n + 1) (carry4SubN (n + 1) a b false) true =
        decide (a.toInt - b.toInt < -(2 ^ n : Int) ∨
                (2 ^ n : Int) ≤ a.toInt - b.toInt)) ∧
    (∀ (N : Nat) (diMode : DiMode) (a b : BitVec N) (cin : Bool),
      (carry4AddNWithDi N diMode a b cin).oVec N = (carry4AddN N a b cin).oVec N ∧
      (carry4AddNWithDi N diMode a b cin).coVec N = (carry4AddN N a b cin).coVec N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N a b cin
    exact ⟨carry4AddN_bv_sound N a b cin, carry4AddN_nat_sound N a b cin⟩
  · intro N a b bin
    exact ⟨carry4SubN_bv_sound N a b bin, carry4SubN_noborrow_iff N a b⟩
  · intro n a b cin
    exact ⟨carry4AddN_signed_overflow_iff n a b cin, carry4SubN_signed_overflow_iff n a b⟩
  · intro N diMode a b cin
    have h := carry4AddN_diMode_invariant N diMode a b cin
    exact ⟨h.1, h.2.1⟩

end ZedVerify.OpenXc7Carry4RippleAddExactSound

#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4Chain_compose
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4AddN_nat_sound
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4AddN_bv_sound
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4AddN_coBit_iff
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4SubN_bv_sound
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4AddN_signed_overflow_iff
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.carry4SubN_signed_overflow_iff
#print axioms ZedVerify.OpenXc7Carry4RippleAddExactSound.openxc7_carry4_ripple_add_master_soundness
