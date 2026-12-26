/-
  ZedPL v0.9.1 — Xilinx 7-Series `CARRY4` 4-Bit Ripple-Carry Exactness Proof
  (`verify/lean/carry4_ripple_correct_proof.lean`).

  Self-contained, zero-trust Lean 4 formal proof (pure Lean 4 core / `Init` only;
  no Mathlib; zero unproven assumptions or escape hatches).

  Formalizes the Xilinx 7-Series `CARRY4` carry-chain primitive (`MUXCY` + `XORCY`,
  `S[3:0]`, `DI[3:0]`, `CYINIT`/`CI`, `O[3:0]`, `CO[3:0]`) and proves:

    Section 1 — 4-Bit Vector Representation (`Bits4`) & Bitwise Arithmetic
    Section 2 — Xilinx 7-Series `CARRY4` Hardware Primitive Model & Wirings
    Section 3 — Core 4-Bit Propagate/Generate Addition Exactness Theorems
      - `carry4_stage_exact`
      - `carry4_add_exact_weight`
      - `carry4_add_sum_mod_16`
      - `carry4_add_cout_exact`
      - `carry4_add_output_bits_exact`
      - `carry4_add_all_nat_inputs`
      - `carry4_di_wiring_equivalence`
      - `carry4_add_comm`
    Section 4 — Group Propagate/Generate Lookahead, Internal Taps, Cascade & Subtraction
      - `carry4_group_pg_exact`
      - `carry4_internal_carries_exact`
      - `carry4_two_slice_cascade_8bit_exact`
      - `carry4_twos_complement_sub_exact`
    Section 5 — Negative Controls (Miswiring Counterexamples)
      - `neg_wrong_di_xor_breaks_carry4`
      - `neg_missing_cin_breaks_sum`
      - `neg_swapped_muxcy_inputs_breaks_carry4`
    Section 6 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/carry4_ripple_correct_proof.lean
-/

namespace ZedVerify.Carry4RippleCorrect

/-! ## 1. 4-Bit Vectors (`Bits4`) & Bitwise Arithmetic -/

/-- Convert a Boolean logic level to its `{0, 1}` natural-number weight. -/
def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- 4-bit hardware bus (`b0` = LSB, `b3` = MSB). -/
structure Bits4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving Repr, DecidableEq

/-- Unsigned integer value in `[0, 15]` of a 4-bit vector. -/
def Bits4.toNat (v : Bits4) : Nat :=
  boolToNat v.b0 + 2 * boolToNat v.b1 + 4 * boolToNat v.b2 + 8 * boolToNat v.b3

/-- Truncate a natural number to its low 4 bits (`n mod 16`). -/
def Bits4.ofNat (n : Nat) : Bits4 :=
  { b0 := n % 2 == 1
    b1 := (n / 2) % 2 == 1
    b2 := (n / 4) % 2 == 1
    b3 := (n / 8) % 2 == 1 }

/-- Bitwise XOR of two 4-bit vectors (`S = a ⊕ b`). -/
def Bits4.bxor (a b : Bits4) : Bits4 :=
  { b0 := xor a.b0 b.b0
    b1 := xor a.b1 b.b1
    b2 := xor a.b2 b.b2
    b3 := xor a.b3 b.b3 }

/-- Bitwise AND of two 4-bit vectors (`G = a ∧ b`). -/
def Bits4.band (a b : Bits4) : Bits4 :=
  { b0 := a.b0 && b.b0
    b1 := a.b1 && b.b1
    b2 := a.b2 && b.b2
    b3 := a.b3 && b.b3 }

/-- Bitwise NOT (one's complement) of a 4-bit vector. -/
def Bits4.bnot (a : Bits4) : Bits4 :=
  { b0 := !a.b0
    b1 := !a.b1
    b2 := !a.b2
    b3 := !a.b3 }

theorem bits4_toNat_lt_16 (v : Bits4) : v.toNat < 16 := by
  rcases v with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem bits4_ofNat_toNat (v : Bits4) : Bits4.ofNat v.toNat = v := by
  rcases v with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem bits4_toNat_ofNat (n : Nat) : (Bits4.ofNat n).toNat = n % 16 := by
  have hMod : n % 16 < 16 := Nat.mod_lt n (by decide)
  have h0 : n % 2 = (n % 16) % 2 := by omega
  have h1 : (n / 2) % 2 = ((n % 16) / 2) % 2 := by omega
  have h2 : (n / 4) % 2 = ((n % 16) / 4) % 2 := by omega
  have h3 : (n / 8) % 2 = ((n % 16) / 8) % 2 := by omega
  have hEq : Bits4.ofNat n = Bits4.ofNat (n % 16) := by
    simp only [Bits4.ofNat, h0, h1, h2, h3]
  rw [hEq]
  generalize n % 16 = k at hMod ⊢
  match k, hMod with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

theorem bits4_toNat_injective {u v : Bits4} (h : u.toNat = v.toNat) : u = v := by
  have hu := bits4_ofNat_toNat u
  have hv := bits4_ofNat_toNat v
  rw [← hu, ← hv, h]

/-! ## 2. Xilinx 7-Series `CARRY4` Hardware Primitive Model -/

/-- Entry carry pin of a Xilinx 7-Series `CARRY4` slice:
    `cyinit` for the bottom slice of a chain, or `ci` for a cascaded upper slice. -/
inductive CarryStart where
  | cyinit (bit : Bool)
  | ci (bit : Bool)
  deriving Repr, DecidableEq

/-- Effective incoming carry bit `c_in` entering bit lane 0 of `CARRY4`. -/
def CarryStart.val : CarryStart → Bool
  | .cyinit b => b
  | .ci b => b

/-- Pin-level inputs to a Xilinx 7-Series `CARRY4` primitive. -/
structure Carry4Input where
  s : Bits4
  di : Bits4
  start : CarryStart
  deriving Repr, DecidableEq

/-- Pin-level outputs (`O[3:0]` sum bits and `CO[3:0]` carry-out taps) of `CARRY4`. -/
structure Carry4Output where
  o : Bits4
  co : Bits4
  deriving Repr, DecidableEq

/-- Single-bit `MUXCY` carry multiplexer: propagates `cin` when `s = true`,
    otherwise injects data-input `di`. -/
def muxcy (s di cin : Bool) : Bool :=
  if s then cin else di

/-- Single-bit `XORCY` sum gate: `s ⊕ cin`. -/
def xorcy (s cin : Bool) : Bool :=
  xor s cin

/-- Exact structural evaluation of one Xilinx 7-Series `CARRY4` primitive. -/
def evalCarry4 (inp : Carry4Input) : Carry4Output :=
  let c0 := inp.start.val
  let o0 := xorcy inp.s.b0 c0
  let co0 := muxcy inp.s.b0 inp.di.b0 c0
  let o1 := xorcy inp.s.b1 co0
  let co1 := muxcy inp.s.b1 inp.di.b1 co0
  let o2 := xorcy inp.s.b2 co1
  let co2 := muxcy inp.s.b2 inp.di.b2 co1
  let o3 := xorcy inp.s.b3 co2
  let co3 := muxcy inp.s.b3 inp.di.b3 co2
  { o := { b0 := o0, b1 := o1, b2 := o2, b3 := o3 }
    co := { b0 := co0, b1 := co1, b2 := co2, b3 := co3 } }

/-- Standard Xilinx 7-Series adder wiring: `S = a ⊕ b` (LUT6), `DI = a`. -/
def wireCarry4Add (a b : Bits4) (start : CarryStart) : Carry4Input :=
  { s := Bits4.bxor a b, di := a, start := start }

/-- Explicit propagate/generate wiring: `S = a ⊕ b`, `DI = a ∧ b`. -/
def wireCarry4AddGen (a b : Bits4) (start : CarryStart) : Carry4Input :=
  { s := Bits4.bxor a b, di := Bits4.band a b, start := start }

/-- Symmetric operand-B wiring: `S = a ⊕ b`, `DI = b`. -/
def wireCarry4AddB (a b : Bits4) (start : CarryStart) : Carry4Input :=
  { s := Bits4.bxor a b, di := b, start := start }

/-! ## 3. Core 4-Bit Propagate/Generate Addition Exactness Theorems -/

/-- Theorem 1: A single `CARRY4` bit lane (`XORCY` + `MUXCY`) with `S = a ⊕ b` and
    `DI = a` implements an exact 1-bit full adder. -/
theorem carry4_stage_exact (a b cin : Bool) :
    boolToNat (xorcy (xor a b) cin) + 2 * boolToNat (muxcy (xor a b) a cin) =
      boolToNat a + boolToNat b + boolToNat cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Theorem 2: Exact weighted-sum conservation for a 4-bit `CARRY4` ripple-carry
    adder: `O[3:0] + 16 * CO[3] = a + b + cin` for all 4-bit inputs and carry starts. -/
theorem carry4_add_exact_weight (a b : Bits4) (start : CarryStart) :
    let out := evalCarry4 (wireCarry4Add a b start)
    out.o.toNat + 16 * boolToNat out.co.b3 =
      a.toNat + b.toNat + boolToNat start.val := by
  have h0 := carry4_stage_exact a.b0 b.b0 start.val
  have h1 := carry4_stage_exact a.b1 b.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)
  have h2 := carry4_stage_exact a.b2 b.b2
    (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val))
  have h3 := carry4_stage_exact a.b3 b.b3
    (muxcy (xor a.b2 b.b2) a.b2
      (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)))
  dsimp only [evalCarry4, wireCarry4Add, Bits4.bxor, Bits4.toNat]
  omega

/-- Theorem 3: `CARRY4` output `O[3:0]` computes exact `(a + b + cin) mod 16`
    for all 4-bit inputs `a, b` and entry carry `start`. -/
theorem carry4_add_sum_mod_16 (a b : Bits4) (start : CarryStart) :
    (evalCarry4 (wireCarry4Add a b start)).o.toNat =
      (a.toNat + b.toNat + boolToNat start.val) % 16 := by
  have hW := carry4_add_exact_weight a b start
  have hLt := bits4_toNat_lt_16 (evalCarry4 (wireCarry4Add a b start)).o
  dsimp only at hW
  omega

/-- Theorem 4: `CARRY4` top carry-out `CO[3]` computes the exact arithmetic carry-out
    `(a + b + cin) / 16` and exact overflow predicate `16 ≤ a + b + cin`. -/
theorem carry4_add_cout_exact (a b : Bits4) (start : CarryStart) :
    boolToNat (evalCarry4 (wireCarry4Add a b start)).co.b3 =
      (a.toNat + b.toNat + boolToNat start.val) / 16 ∧
    (evalCarry4 (wireCarry4Add a b start)).co.b3 =
      decide (16 ≤ a.toNat + b.toNat + boolToNat start.val) := by
  have hW := carry4_add_exact_weight a b start
  have hLt := bits4_toNat_lt_16 (evalCarry4 (wireCarry4Add a b start)).o
  dsimp only at hW
  constructor
  · omega
  · cases hCo : (evalCarry4 (wireCarry4Add a b start)).co.b3
    · rw [hCo] at hW
      have hZero : boolToNat false = 0 := rfl
      rw [hZero] at hW
      symm
      exact decide_eq_false (by omega)
    · rw [hCo] at hW
      have hOne : boolToNat true = 1 := rfl
      rw [hOne] at hW
      symm
      exact decide_eq_true (by omega)

/-- Theorem 5: Bit-vector exactness of `O[3:0]` against `Bits4.ofNat (a + b + cin)`. -/
theorem carry4_add_output_bits_exact (a b : Bits4) (start : CarryStart) :
    (evalCarry4 (wireCarry4Add a b start)).o =
      Bits4.ofNat (a.toNat + b.toNat + boolToNat start.val) := by
  apply bits4_toNat_injective
  rw [carry4_add_sum_mod_16, bits4_toNat_ofNat]

/-- Theorem 6: Universal `Nat`-domain theorem: for all `a < 16`, `b < 16`, and
    `cin : Bool`, evaluating `CARRY4` on `(Bits4.ofNat a, Bits4.ofNat b, cyinit cin)`
    yields exact `(a + b + cin) mod 16` and exact `cout = (a + b + cin) / 16`. -/
theorem carry4_add_all_nat_inputs (a b : Nat) (cin : Bool)
    (ha : a < 16) (hb : b < 16) :
    let out := evalCarry4 (wireCarry4Add (Bits4.ofNat a) (Bits4.ofNat b) (.cyinit cin))
    out.o.toNat = (a + b + boolToNat cin) % 16 ∧
    boolToNat out.co.b3 = (a + b + boolToNat cin) / 16 ∧
    out.co.b3 = decide (16 ≤ a + b + boolToNat cin) := by
  have haEq : (Bits4.ofNat a).toNat = a := by
    rw [bits4_toNat_ofNat, Nat.mod_eq_of_lt ha]
  have hbEq : (Bits4.ofNat b).toNat = b := by
    rw [bits4_toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hSum := carry4_add_sum_mod_16 (Bits4.ofNat a) (Bits4.ofNat b) (.cyinit cin)
  have hCout := carry4_add_cout_exact (Bits4.ofNat a) (Bits4.ofNat b) (.cyinit cin)
  simp only [CarryStart.val, haEq, hbEq] at hSum hCout
  exact ⟨hSum, hCout.1, hCout.2⟩

/-- Helper: Single-lane `MUXCY` equivalence across `DI = a`, `DI = a ∧ b`, and `DI = b`. -/
private theorem muxcy_di_equiv (a b cin : Bool) :
    muxcy (xor a b) a cin = muxcy (xor a b) (a && b) cin ∧
    muxcy (xor a b) a cin = muxcy (xor a b) b cin := by
  cases a <;> cases b <;> cases cin <;> exact ⟨rfl, rfl⟩

/-- Theorem 7: Propagate/Generate wiring equivalence — driving `DI` with `a`,
    explicit generate `a ∧ b`, or operand `b` produces bit-for-bit identical
    `O[3:0]` and `CO[3:0]` outputs on `CARRY4`. -/
theorem carry4_di_wiring_equivalence (a b : Bits4) (start : CarryStart) :
    evalCarry4 (wireCarry4Add a b start) = evalCarry4 (wireCarry4AddGen a b start) ∧
    evalCarry4 (wireCarry4Add a b start) = evalCarry4 (wireCarry4AddB a b start) := by
  have m0 := muxcy_di_equiv a.b0 b.b0 start.val
  have m1 := muxcy_di_equiv a.b1 b.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)
  have m2 := muxcy_di_equiv a.b2 b.b2
    (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val))
  have m3 := muxcy_di_equiv a.b3 b.b3
    (muxcy (xor a.b2 b.b2) a.b2
      (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)))
  constructor
  · simp only [evalCarry4, wireCarry4Add, wireCarry4AddGen, Bits4.bxor, Bits4.band]
    rw [m3.1, m2.1, m1.1, m0.1]
  · simp only [evalCarry4, wireCarry4Add, wireCarry4AddB, Bits4.bxor]
    rw [m3.2, m2.2, m1.2, m0.2]

/-- Theorem 8: Commutativity of `CARRY4` addition across both `O[3:0]` and `CO[3:0]`. -/
theorem carry4_add_comm (a b : Bits4) (start : CarryStart) :
    evalCarry4 (wireCarry4Add a b start) = evalCarry4 (wireCarry4Add b a start) := by
  have hB := (carry4_di_wiring_equivalence a b start).2
  rw [hB]
  have hXor : Bits4.bxor a b = Bits4.bxor b a := by
    simp only [Bits4.bxor, Bool.xor_comm]
  simp only [wireCarry4AddB, wireCarry4Add, hXor]

/-! ## 4. Group Propagate/Generate Lookahead, Internal Taps, Cascade & Subtraction -/

/-- 4-bit block group propagate: `P_3:0 = S0 ∧ S1 ∧ S2 ∧ S3`. -/
def groupPropagate (s : Bits4) : Bool :=
  s.b0 && s.b1 && s.b2 && s.b3

/-- 4-bit block group generate for an arbitrary `CARRY4` configuration (`S`, `DI`):
    lane `i` generates iff `¬S_i ∧ DI_i`, and propagates iff `S_i`. -/
def groupGenerate (s di : Bits4) : Bool :=
  let g0 := (!s.b0) && di.b0
  let g1 := (!s.b1) && di.b1
  let g2 := (!s.b2) && di.b2
  let g3 := (!s.b3) && di.b3
  g3 || (s.b3 && g2) || (s.b3 && s.b2 && g1) || (s.b3 && s.b2 && s.b1 && g0)

/-- Theorem 9: For ANY `CARRY4` input `(S, DI, start)` (not restricted to adders),
    `CO[3]` equals the exact 4-bit carry-lookahead equation `G_3:0 ∨ (P_3:0 ∧ c_in)`. -/
theorem carry4_group_pg_exact (inp : Carry4Input) :
    (evalCarry4 inp).co.b3 =
      (groupGenerate inp.s inp.di || (groupPropagate inp.s && inp.start.val)) := by
  rcases inp with ⟨⟨s0, s1, s2, s3⟩, ⟨d0, d1, d2, d3⟩, start⟩
  dsimp only [evalCarry4, groupGenerate, groupPropagate, muxcy]
  cases s3 <;> cases s2 <;> cases s1 <;> cases s0 <;>
  cases d3 <;> cases d2 <;> cases d1 <;> cases d0 <;>
  cases start.val <;> rfl

/-- Theorem 10: Every internal carry tap `CO[0]`, `CO[1]`, `CO[2]`, `CO[3]` of a
    `CARRY4` adder equals the exact prefix arithmetic carry at bit widths 1, 2, 3, 4. -/
theorem carry4_internal_carries_exact (a b : Bits4) (start : CarryStart) :
    let out := evalCarry4 (wireCarry4Add a b start)
    let c := boolToNat start.val
    boolToNat out.co.b0 = (a.toNat % 2 + b.toNat % 2 + c) / 2 ∧
    boolToNat out.co.b1 = (a.toNat % 4 + b.toNat % 4 + c) / 4 ∧
    boolToNat out.co.b2 = (a.toNat % 8 + b.toNat % 8 + c) / 8 ∧
    boolToNat out.co.b3 = (a.toNat + b.toNat + c) / 16 := by
  have h0 := carry4_stage_exact a.b0 b.b0 start.val
  have h1 := carry4_stage_exact a.b1 b.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)
  have h2 := carry4_stage_exact a.b2 b.b2
    (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val))
  have h3 := carry4_stage_exact a.b3 b.b3
    (muxcy (xor a.b2 b.b2) a.b2
      (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)))
  have hBounds : ∀ x : Bool, boolToNat x ≤ 1 := by intro x; cases x <;> decide
  have ha0 := hBounds a.b0; have ha1 := hBounds a.b1
  have ha2 := hBounds a.b2; have ha3 := hBounds a.b3
  have hb0 := hBounds b.b0; have hb1 := hBounds b.b1
  have hb2 := hBounds b.b2; have hb3 := hBounds b.b3
  have ho0 := hBounds (xorcy (xor a.b0 b.b0) start.val)
  have ho1 := hBounds (xorcy (xor a.b1 b.b1) (muxcy (xor a.b0 b.b0) a.b0 start.val))
  have ho2 := hBounds (xorcy (xor a.b2 b.b2)
    (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val)))
  have ho3 := hBounds (xorcy (xor a.b3 b.b3)
    (muxcy (xor a.b2 b.b2) a.b2
      (muxcy (xor a.b1 b.b1) a.b1 (muxcy (xor a.b0 b.b0) a.b0 start.val))))
  dsimp only [evalCarry4, wireCarry4Add, Bits4.bxor, Bits4.toNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Two cascaded `CARRY4` slices forming an 8-bit ripple-carry adder:
    bottom slice uses `CYINIT = cin`, top slice uses `CI = lo.co.b3`. -/
def evalCarry4Cascade8 (aLo aHi bLo bHi : Bits4) (cin : Bool) : Carry4Output × Carry4Output :=
  let lo := evalCarry4 (wireCarry4Add aLo bLo (.cyinit cin))
  let hi := evalCarry4 (wireCarry4Add aHi bHi (.ci lo.co.b3))
  (lo, hi)

/-- Theorem 11: Cascading two `CARRY4` primitives via `CO[3] → CI` computes exact
    8-bit `(a + b + cin) mod 256` and exact 8-bit carry-out `(a + b + cin) / 256`. -/
theorem carry4_two_slice_cascade_8bit_exact (aLo aHi bLo bHi : Bits4) (cin : Bool) :
    let (lo, hi) := evalCarry4Cascade8 aLo aHi bLo bHi cin
    let a8 := aLo.toNat + 16 * aHi.toNat
    let b8 := bLo.toNat + 16 * bHi.toNat
    let sum8 := lo.o.toNat + 16 * hi.o.toNat
    sum8 = (a8 + b8 + boolToNat cin) % 256 ∧
    boolToNat hi.co.b3 = (a8 + b8 + boolToNat cin) / 256 := by
  have hLo := carry4_add_exact_weight aLo bLo (.cyinit cin)
  have hHi := carry4_add_exact_weight aHi bHi
    (.ci (evalCarry4 (wireCarry4Add aLo bLo (.cyinit cin))).co.b3)
  have hLoLt := bits4_toNat_lt_16 (evalCarry4 (wireCarry4Add aLo bLo (.cyinit cin))).o
  have hHiLt := bits4_toNat_lt_16
    (evalCarry4 (wireCarry4Add aHi bHi
      (.ci (evalCarry4 (wireCarry4Add aLo bLo (.cyinit cin))).co.b3))).o
  dsimp only [evalCarry4Cascade8, CarryStart.val] at hLo hHi ⊢
  constructor <;> omega

/-- Bitwise complement identity on `Bits4`: `(~v).toNat + v.toNat = 15`. -/
theorem bits4_bnot_toNat (v : Bits4) : v.bnot.toNat + v.toNat = 15 := by
  rcases v with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Theorem 12: Two's-complement 4-bit subtraction via `CARRY4` (`S = a ⊕ ~b`,
    `DI = a`, `CYINIT = true`) computes exact `(a + 16 - b) mod 16` and sets
    `CO[3] = true` iff `b ≤ a` (no unsigned borrow). -/
theorem carry4_twos_complement_sub_exact (a b : Bits4) :
    let out := evalCarry4 (wireCarry4Add a b.bnot (.cyinit true))
    out.o.toNat = (a.toNat + 16 - b.toNat) % 16 ∧
    out.co.b3 = decide (b.toNat ≤ a.toNat) := by
  have hSum := carry4_add_sum_mod_16 a b.bnot (.cyinit true)
  have hCout := (carry4_add_cout_exact a b.bnot (.cyinit true)).2
  have hNot := bits4_bnot_toNat b
  have hbLt := bits4_toNat_lt_16 b
  have hOne : boolToNat (CarryStart.cyinit true).val = 1 := rfl
  rw [hOne] at hSum hCout
  constructor
  · rw [hSum]; omega
  · rw [hCout]
    by_cases h : b.toNat ≤ a.toNat
    · have h16 : 16 ≤ a.toNat + b.bnot.toNat + 1 := by omega
      simp [h, h16]
    · have h16 : ¬ (16 ≤ a.toNat + b.bnot.toNat + 1) := by omega
      simp [h, h16]

/-! ## 5. Negative Controls (Miswiring Counterexamples) -/

/-- Theorem 13 (Negative Control): Miswiring `DI = a ⊕ b` instead of `a` (or `a ∧ b`)
    suppresses carry generation on `1 + 1 + 0` and violates exact weighted-sum conservation. -/
theorem neg_wrong_di_xor_breaks_carry4 :
    ∃ (a b : Bits4) (cin : Bool),
      let bad := evalCarry4 { s := Bits4.bxor a b, di := Bits4.bxor a b, start := .cyinit cin }
      bad.o.toNat + 16 * boolToNat bad.co.b3 ≠ a.toNat + b.toNat + boolToNat cin := by
  refine ⟨Bits4.ofNat 1, Bits4.ofNat 1, false, ?_⟩
  decide

/-- Theorem 14 (Negative Control): Dropping an active carry-in (`cin = true` forced to
    `false`) breaks both `O[3:0]` and overflow detection `CO[3]` at the boundary `15 + 0 + 1`. -/
theorem neg_missing_cin_breaks_sum :
    let a := Bits4.ofNat 15
    let b := Bits4.ofNat 0
    let exactOut := evalCarry4 (wireCarry4Add a b (.cyinit true))
    let droppedOut := evalCarry4 (wireCarry4Add a b (.cyinit false))
    exactOut.o.toNat = 0 ∧ exactOut.co.b3 = true ∧
    droppedOut.o.toNat = 15 ∧ droppedOut.co.b3 = false ∧
    exactOut ≠ droppedOut := by
  decide

/-- Buggy `MUXCY` with swapped data/carry branches (`if s then di else cin`). -/
def buggyMuxcy (s di cin : Bool) : Bool :=
  if s then di else cin

/-- Buggy `CARRY4` using `buggyMuxcy` in all 4 stages. -/
def evalBuggyCarry4 (inp : Carry4Input) : Carry4Output :=
  let c0 := inp.start.val
  let o0 := xorcy inp.s.b0 c0
  let co0 := buggyMuxcy inp.s.b0 inp.di.b0 c0
  let o1 := xorcy inp.s.b1 co0
  let co1 := buggyMuxcy inp.s.b1 inp.di.b1 co0
  let o2 := xorcy inp.s.b2 co1
  let co2 := buggyMuxcy inp.s.b2 inp.di.b2 co1
  let o3 := xorcy inp.s.b3 co2
  let co3 := buggyMuxcy inp.s.b3 inp.di.b3 co2
  { o := { b0 := o0, b1 := o1, b2 := o2, b3 := o3 }
    co := { b0 := co0, b1 := co1, b2 := co2, b3 := co3 } }

/-- Theorem 15 (Negative Control): Swapping `MUXCY` select polarity breaks carry
    generation and disagrees with `evalCarry4` on `(1 + 1 + 0)`. -/
theorem neg_swapped_muxcy_inputs_breaks_carry4 :
    let a := Bits4.ofNat 1
    let b := Bits4.ofNat 1
    let inp := wireCarry4Add a b (.cyinit false)
    (evalCarry4 inp).o.toNat = 2 ∧
    (evalBuggyCarry4 inp).o.toNat = 0 ∧
    evalBuggyCarry4 inp ≠ evalCarry4 inp := by
  decide

/-! ## 6. Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_add_exact_weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_add_exact_weight

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_add_sum_mod_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_add_sum_mod_16

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_add_cout_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_add_cout_exact

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_add_all_nat_inputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_add_all_nat_inputs

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_di_wiring_equivalence' does not depend on any axioms -/
#guard_msgs in #print axioms carry4_di_wiring_equivalence

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_group_pg_exact' does not depend on any axioms -/
#guard_msgs in #print axioms carry4_group_pg_exact

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_internal_carries_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_internal_carries_exact

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_two_slice_cascade_8bit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_two_slice_cascade_8bit_exact

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_twos_complement_sub_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_twos_complement_sub_exact

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_add_output_bits_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carry4_add_output_bits_exact

/-- info: 'ZedVerify.Carry4RippleCorrect.carry4_add_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms carry4_add_comm

/-- info: 'ZedVerify.Carry4RippleCorrect.neg_wrong_di_xor_breaks_carry4' does not depend on any axioms -/
#guard_msgs in #print axioms neg_wrong_di_xor_breaks_carry4

/-- info: 'ZedVerify.Carry4RippleCorrect.neg_missing_cin_breaks_sum' does not depend on any axioms -/
#guard_msgs in #print axioms neg_missing_cin_breaks_sum

/-- info: 'ZedVerify.Carry4RippleCorrect.neg_swapped_muxcy_inputs_breaks_carry4' does not depend on any axioms -/
#guard_msgs in #print axioms neg_swapped_muxcy_inputs_breaks_carry4

end ZedVerify.Carry4RippleCorrect
