/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/FpgaOpenXc7Kintex7Lut6RoutingModelSound.lean

  OpenXC7 / Kintex-7 RTL-to-LUT6/FDRE/BRAM18 Mapping & Routing Soundness:
  Formalizes and machine-proves a pure combinational/synchronous RTL-to-FPGA
  mapping and routing soundness model for Zed's planned OpenXC7/Kintex-7
  (`xc7k325t-2`) backend:

    1. Kintex-7 `LUT6` / `LUT6_2` primitive model (`Lut6Init := UInt64`),
       6-bit input addressing (`lut6Addr` / `lut6InputsOfNat` bijection),
       exact 64-bit truth-table synthesis (`compileBoolFnToLut6`), universal
       functional equivalence (`compileBoolFnToLut6_sound`), truth-table
       extensionality (`lut6Init_ext`), fracturable dual-`LUT5` (`O5`/`O6`)
       packing soundness (`packDualLut5_sound`), and 6-input combinational
       RTL expression cone compilation (`compileCombExpr6_exact`).
    2. Kintex-7 synchronous `FDRE` flip-flop (synchronous reset `R` priority
       over clock enable `CE`, reset idempotence, complete power-on unknown
       state erasure, and multi-cycle post-reset determinism) and synchronous
       `RAMB18E1` (`BRAM18`) block RAM (`readFirst` / `writeFirst`, `EN` hold,
       `SSR` output-register reset determinism, and write-frame preservation).
    3. Kintex-7 CLB/SLICE placement grid (`GridCoord`), Manhattan routing
       metric invariants (identity, symmetry, triangle inequality), picosecond
       Static Timing Analysis (`pathDelayPs`, `setupSlackOk`, `holdSlackOk`,
       `lutDepthOk`), period monotonicity, and zero-skew hold safety.
    4. Synchronous RTL module semantics (`RtlModule`), verified OpenXC7
       LUT6/FDRE/BRAM18 lowering (`lowerRtlToXc7`), fail-closed static
       admissibility & timing/routing verifier (`verifyXc7Mapping`), single-
       and multi-cycle state/output bisimulation (`verifyXc7Mapping_multi_cycle_bisim`),
       whole-module synchronous reset determinism, and master soundness theorem
       (`verifyXc7Mapping_sound`).
    5. Concrete executable positive witnesses (`decide`) + 4 fail-closed
       negative-control counterexample theorems (corrupted `LUT6` `INIT` bit,
       omitted synchronous reset breaking power-on determinism, setup timing
       violation on long Manhattan route, and hold timing violation under
       excessive clock skew).
    6. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/FpgaOpenXc7Kintex7Lut6RoutingModelSound.lean
-/

namespace ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound

/-! ## Section 1: Kintex-7 LUT6 / LUT6_2 Truth-Table Model & Functional Equivalence -/

/-- Exact 64-bit Xilinx 7-Series `LUT6` `INIT[63:0]` configuration mask. -/
abbrev Lut6Init := UInt64

/-- 6-input Boolean vector `(I0, I1, I2, I3, I4, I5)` for a Kintex-7 `LUT6` BEL. -/
structure Lut6Inputs where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  i3 : Bool
  i4 : Bool
  i5 : Bool
  deriving DecidableEq, Repr

/-- Convert a Boolean bit to `0` or `1`. -/
def bitNat (b : Bool) : Nat := if b then 1 else 0

/-- 6-bit address index (`0..63`) into `INIT[63:0]`, with `I0` as LSB and `I5` as MSB. -/
def lut6Addr (inp : Lut6Inputs) : Nat :=
  bitNat inp.i0 + 2 * bitNat inp.i1 + 4 * bitNat inp.i2 +
  8 * bitNat inp.i3 + 16 * bitNat inp.i4 + 32 * bitNat inp.i5

/-- Bound invariant: every `Lut6Inputs` addresses a valid bit in `0..63`. -/
theorem lut6Addr_lt_64 (inp : Lut6Inputs) : lut6Addr inp < 64 := by
  cases inp with
  | mk i0 i1 i2 i3 i4 i5 =>
    cases i0 <;> cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> decide

/-- Decode a natural number index `k` into its 6-bit `Lut6Inputs` vector. -/
def lut6InputsOfNat (k : Nat) : Lut6Inputs :=
  { i0 := (k % 2) == 1
    i1 := ((k / 2) % 2) == 1
    i2 := ((k / 4) % 2) == 1
    i3 := ((k / 8) % 2) == 1
    i4 := ((k / 16) % 2) == 1
    i5 := ((k / 32) % 2) == 1 }

/-- Round-trip bijection (left inverse): decoding `lut6Addr inp` recovers `inp`. -/
theorem lut6InputsOfNat_lut6Addr (inp : Lut6Inputs) :
    lut6InputsOfNat (lut6Addr inp) = inp := by
  cases inp with
  | mk i0 i1 i2 i3 i4 i5 =>
    cases i0 <;> cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> rfl

/-- Round-trip bijection (right inverse): addressing `lut6InputsOfNat k` recovers `k` for `k < 64`. -/
theorem lut6Addr_lut6InputsOfNat (k : Fin 64) :
    lut6Addr (lut6InputsOfNat k.val) = k.val := by
  rcases k with ⟨v, hv⟩
  have h : ∀ n : Fin 64, lut6Addr (lut6InputsOfNat n.val) = n.val := by decide
  exact h ⟨v, hv⟩

/-- Hardware `LUT6` evaluation: extract bit `lut6Addr inp` of `INIT[63:0]`. -/
def evalLut6 (init : Lut6Init) (inp : Lut6Inputs) : Bool :=
  init.toBitVec.getLsbD (lut6Addr inp)

/-- Equivalent shift-and-mask evaluation matching Verilog `(INIT >> addr) & 1'b1`. -/
def evalLut6ShiftMask (init : Lut6Init) (inp : Lut6Inputs) : Bool :=
  ((init >>> UInt64.ofNat (lut6Addr inp)) &&& 1) == 1

private theorem bv64_and_one_beq_one (b : BitVec 64) :
    ((b &&& 1#64) == 1#64) = b.getLsbD 0 := by
  cases h0 : b.getLsbD 0
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq
    have hbit := congrArg (fun x => x.getLsbD 0) heq
    rw [BitVec.getLsbD_and, h0] at hbit
    simp at hbit
  · simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => rw [BitVec.getLsbD_and, h0]; rfl
    | succ j => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

/-- Theorem 1: BitVec LSB lookup and Verilog shift-and-mask `LUT6` evaluation agree bit-for-bit. -/
theorem evalLut6ShiftMask_eq_evalLut6 (init : Lut6Init) (inp : Lut6Inputs) :
    evalLut6ShiftMask init inp = evalLut6 init inp := by
  have hlt : lut6Addr inp < 64 := lut6Addr_lt_64 inp
  unfold evalLut6ShiftMask evalLut6
  have hbeq : (((init >>> UInt64.ofNat (lut6Addr inp)) &&& 1) == (1 : UInt64)) =
      ((((init >>> UInt64.ofNat (lut6Addr inp)) &&& 1).toBitVec) == (1#64 : BitVec 64)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h; exact congrArg UInt64.toBitVec h
    · intro h; exact UInt64.eq_of_toBitVec_eq h
  rw [hbeq, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight]
  have h1 : UInt64.toBitVec 1 = 1#64 := rfl
  rw [h1, bv64_and_one_beq_one]
  have hshift : (init.toBitVec >>> ((UInt64.ofNat (lut6Addr inp)).toBitVec % 64)).getLsbD 0 =
      init.toBitVec.getLsbD (((UInt64.ofNat (lut6Addr inp)).toBitVec % 64).toNat) := by
    simp
  rw [hshift]
  have hmod : ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val := by decide
  rw [hmod ⟨lut6Addr inp, hlt⟩]

/-- Build a 64-bit `BitVec` from a truth-table function on `0..63` by structural recursion. -/
def buildLut6Bv (f : Nat → Bool) : Nat → BitVec 64
  | 0     => 0#64
  | n + 1 =>
    let rest := buildLut6Bv f n
    if f n then rest ||| (1#64 <<< n) else rest

/-- Bit-level characterization of `buildLut6Bv`: bit `k` is `true` iff `k < n` and `f k = true`. -/
theorem buildLut6Bv_getLsbD (f : Nat → Bool) (n k : Nat) (hk : k < 64) :
    (buildLut6Bv f n).getLsbD k = (decide (k < n) && f k) := by
  induction n with
  | zero =>
    simp [buildLut6Bv]
  | succ m ih =>
    unfold buildLut6Bv
    by_cases hkm : k = m
    · subst hkm
      cases hfm : f k
      · simp [ih]
      · simp [hk]
    · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
      cases hfm : f m
      · simp [ih, hlt_iff]
      · have hzero : ((1#64 : BitVec 64) <<< m).getLsbD k = false := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hkm' : m ≤ k
          · have hpos : k - m ≠ 0 := by omega
            simp [hk, BitVec.getLsbD_one, hpos]
          · simp [hk, hkm']
        simp [BitVec.getLsbD_or, hzero, ih, hlt_iff]

/-- Compile any 6-input Boolean function `f : Lut6Inputs → Bool` into a Kintex-7 `LUT6` `INIT[63:0]`. -/
def compileBoolFnToLut6 (f : Lut6Inputs → Bool) : Lut6Init :=
  UInt64.ofBitVec (buildLut6Bv (fun k => f (lut6InputsOfNat k)) 64)

/-- Theorem 2 (LUT6 Functional Equivalence): Every 6-input Boolean function compiled
    to a Kintex-7 `LUT6` `INIT` mask evaluates identically to `f` on all 64 inputs. -/
theorem compileBoolFnToLut6_sound (f : Lut6Inputs → Bool) (inp : Lut6Inputs) :
    evalLut6 (compileBoolFnToLut6 f) inp = f inp := by
  have hlt : lut6Addr inp < 64 := lut6Addr_lt_64 inp
  unfold evalLut6 compileBoolFnToLut6
  rw [UInt64.toBitVec_ofBitVec, buildLut6Bv_getLsbD _ 64 (lut6Addr inp) hlt]
  simp [hlt, lut6InputsOfNat_lut6Addr]

/-- Theorem 3 (LUT6 Truth-Table Extensionality): Two `LUT6` `INIT` masks that agree
    on all 6-input combinations are identical 64-bit `UInt64` words. -/
theorem lut6Init_ext {init1 init2 : Lut6Init}
    (h : ∀ inp : Lut6Inputs, evalLut6 init1 inp = evalLut6 init2 inp) :
    init1 = init2 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hspec := h (lut6InputsOfNat i)
  unfold evalLut6 at hspec
  have haddr : lut6Addr (lut6InputsOfNat i) = i := lut6Addr_lut6InputsOfNat ⟨i, hi⟩
  simpa [haddr] using hspec

/-- Kintex-7 fracturable `LUT6_2` lower output `O5` (`I5 = 0`, reads `INIT[31:0]`). -/
def evalLut6_2_O5 (init : Lut6Init) (i0 i1 i2 i3 i4 : Bool) : Bool :=
  evalLut6 init ⟨i0, i1, i2, i3, i4, false⟩

/-- Kintex-7 fracturable `LUT6_2` upper output `O6` (`I5 = 1`, reads `INIT[63:32]`). -/
def evalLut6_2_O6 (init : Lut6Init) (i0 i1 i2 i3 i4 : Bool) : Bool :=
  evalLut6 init ⟨i0, i1, i2, i3, i4, true⟩

/-- Pack two independent 5-input Boolean functions into a single Kintex-7 fracturable `LUT6_2`. -/
def packDualLut5 (f5 f6 : Bool → Bool → Bool → Bool → Bool → Bool) : Lut6Init :=
  compileBoolFnToLut6 fun inp =>
    if inp.i5 then f6 inp.i0 inp.i1 inp.i2 inp.i3 inp.i4
    else f5 inp.i0 inp.i1 inp.i2 inp.i3 inp.i4

/-- Theorem 4 (Fracturable `LUT6_2` Dual-LUT5 Packing Soundness): Packing `f5` and `f6`
    into a single Kintex-7 `LUT6_2` preserves both `O5` and `O6` with zero cross-talk. -/
theorem packDualLut5_sound
    (f5 f6 : Bool → Bool → Bool → Bool → Bool → Bool)
    (i0 i1 i2 i3 i4 : Bool) :
    evalLut6_2_O5 (packDualLut5 f5 f6) i0 i1 i2 i3 i4 = f5 i0 i1 i2 i3 i4 ∧
    evalLut6_2_O6 (packDualLut5 f5 f6) i0 i1 i2 i3 i4 = f6 i0 i1 i2 i3 i4 := by
  constructor
  · unfold evalLut6_2_O5 packDualLut5
    rw [compileBoolFnToLut6_sound]
    rfl
  · unfold evalLut6_2_O6 packDualLut5
    rw [compileBoolFnToLut6_sound]
    rfl

/-- Synthesizable 6-input combinational RTL expression AST (cone mapped to a single `LUT6`). -/
inductive CombExpr6 where
  | const : Bool → CombExpr6
  | in0   : CombExpr6
  | in1   : CombExpr6
  | in2   : CombExpr6
  | in3   : CombExpr6
  | in4   : CombExpr6
  | in5   : CombExpr6
  | not   : CombExpr6 → CombExpr6
  | and   : CombExpr6 → CombExpr6 → CombExpr6
  | or    : CombExpr6 → CombExpr6 → CombExpr6
  | xor   : CombExpr6 → CombExpr6 → CombExpr6
  | mux   : CombExpr6 → CombExpr6 → CombExpr6 → CombExpr6
  deriving DecidableEq, Repr

/-- Exact combinational RTL evaluation of a 6-input expression cone. -/
def evalCombExpr6 (inp : Lut6Inputs) : CombExpr6 → Bool
  | .const b    => b
  | .in0        => inp.i0
  | .in1        => inp.i1
  | .in2        => inp.i2
  | .in3        => inp.i3
  | .in4        => inp.i4
  | .in5        => inp.i5
  | .not a      => !(evalCombExpr6 inp a)
  | .and a b    => (evalCombExpr6 inp a) && (evalCombExpr6 inp b)
  | .or a b     => (evalCombExpr6 inp a) || (evalCombExpr6 inp b)
  | .xor a b    => xor (evalCombExpr6 inp a) (evalCombExpr6 inp b)
  | .mux s t f  => if evalCombExpr6 inp s then evalCombExpr6 inp t else evalCombExpr6 inp f

/-- Lower a 6-input combinational RTL cone to a Kintex-7 `LUT6` `INIT[63:0]` mask. -/
def compileCombExpr6 (e : CombExpr6) : Lut6Init :=
  compileBoolFnToLut6 (fun inp => evalCombExpr6 inp e)

/-- Theorem 5 (RTL Cone-to-LUT6 Equivalence): Any combinational `CombExpr6` lowered
    to a `LUT6` produces bit-identical output on every input assignment. -/
theorem compileCombExpr6_exact (e : CombExpr6) (inp : Lut6Inputs) :
    evalLut6 (compileCombExpr6 e) inp = evalCombExpr6 inp e :=
  compileBoolFnToLut6_sound (fun x => evalCombExpr6 x e) inp

/-! ## Section 2: Kintex-7 Synchronous FDRE & BRAM18 (RAMB18E1) Primitives -/

/-- Single-cycle control and data inputs to a Kintex-7 `FDRE` flip-flop. -/
structure FdreInputs where
  d  : Bool -- Synchronous data input `D`
  ce : Bool -- Active-high clock enable `CE`
  r  : Bool -- Active-high synchronous reset `R` (priority over `CE` per UG953)
  deriving DecidableEq, Repr

/-- Exact Kintex-7 `FDRE` rising-edge next-state transition.
    When `R = 1`, `Q` synchronously clears to `0` regardless of `CE` and `D`. -/
def fdreNext (q : Bool) (inp : FdreInputs) : Bool :=
  if inp.r then false
  else if inp.ce then inp.d
  else q

/-- Multi-cycle `FDRE` execution over a chronological trace of clock-edge inputs. -/
def fdreRun (q0 : Bool) : List FdreInputs → Bool
  | []           => q0
  | inp :: trace => fdreRun (fdreNext q0 inp) trace

/-- Theorem 6 (`FDRE` Reset Priority & State Erasure): Synchronous `R = true`
    unconditionally clears `Q` to `false` regardless of prior `Q`, `CE`, or `D`. -/
theorem fdre_reset_priority (q d ce : Bool) :
    fdreNext q ⟨d, ce, true⟩ = false := rfl

/-- Theorem 7 (`FDRE` Reset Idempotence): Consecutive reset cycles keep `Q = false`. -/
theorem fdre_reset_idempotent (q d1 ce1 d2 ce2 : Bool) :
    fdreNext (fdreNext q ⟨d1, ce1, true⟩) ⟨d2, ce2, true⟩ = false := rfl

/-- Theorem 8 (`FDRE` Hold Semantics): When `R = false` and `CE = false`, `Q` holds. -/
theorem fdre_hold_when_ce_low (q d : Bool) :
    fdreNext q ⟨d, false, false⟩ = q := rfl

/-- Theorem 9 (`FDRE` Capture Semantics): When `R = false` and `CE = true`, `Q` captures `D`. -/
theorem fdre_capture_when_ce_high (q d : Bool) :
    fdreNext q ⟨d, true, false⟩ = d := rfl

/-- Theorem 10 (`FDRE` Multi-Cycle Post-Reset Determinism): Starting from ANY two
    arbitrary power-on states `q1, q2` (modeling unknown `X` power-on values),
    asserting synchronous reset on cycle 0 forces identical states on all subsequent cycles. -/
theorem fdre_deterministic_post_reset
    (q1 q2 d0 ce0 : Bool) (trace : List FdreInputs) :
    fdreRun q1 (⟨d0, ce0, true⟩ :: trace) = fdreRun q2 (⟨d0, ce0, true⟩ :: trace) := by
  simp [fdreRun, fdreNext]

/-- Xilinx 7-Series `RAMB18E1` (`BRAM18`) write-mode configuration. -/
inductive BramWriteMode where
  | readFirst  -- `READ_FIRST`: output port latches old memory word on write
  | writeFirst -- `WRITE_FIRST`: output port forwards `din` on write
  deriving DecidableEq, Repr

/-- Synchronous state of a single-port Kintex-7 `BRAM18` (`RAMB18E1`) primitive. -/
structure Bram18State where
  mem  : Nat → Nat -- Backing array (word address → stored word)
  dout : Nat       -- Synchronous output latch `DOADO`

/-- Single-cycle control, address, and data inputs to `RAMB18E1`. -/
structure Bram18Inputs where
  en   : Bool -- Active-high clock enable `ENARDEN`
  we   : Bool -- Active-high write enable `WEA`
  ssr  : Bool -- Active-high synchronous output register reset `RSTRAMARSTRAM`
  addr : Nat  -- Word address `ADDRARDADDR`
  din  : Nat  -- Write data `DIADI`
  deriving DecidableEq, Repr

/-- Mask a word to `widthMod` (e.g., 18-bit `2^18 = 262144`). -/
def maskWord (widthMod : Nat) (v : Nat) : Nat :=
  if widthMod == 0 then v else v % widthMod

/-- Exact rising-edge synchronous transition of Kintex-7 `RAMB18E1` (`BRAM18`). -/
def bram18Next (mode : BramWriteMode) (srval : Nat) (widthMod : Nat)
    (st : Bram18State) (inp : Bram18Inputs) : Bram18State :=
  if !inp.en then
    st
  else
    let dinM := maskWord widthMod inp.din
    let mem' :=
      if inp.we then
        fun a => if a == inp.addr then dinM else st.mem a
      else
        st.mem
    let dout' :=
      if inp.ssr then
        maskWord widthMod srval
      else if inp.we then
        match mode with
        | .readFirst  => st.mem inp.addr
        | .writeFirst => dinM
      else
        st.mem inp.addr
    { mem := mem', dout := dout' }

/-- Theorem 11 (`BRAM18` Clock-Enable Hold): When `EN = false`, both memory array
    and synchronous output latch `dout` are completely unchanged. -/
theorem bram18_disabled_preserves_state
    (mode : BramWriteMode) (srval widthMod : Nat) (st : Bram18State)
    (we ssr : Bool) (addr din : Nat) :
    bram18Next mode srval widthMod st ⟨false, we, ssr, addr, din⟩ = st := rfl

/-- Theorem 12 (`BRAM18` Synchronous Reset Determinism): When `EN = true` and `SSR = true`,
    `dout` deterministically resets to `maskWord widthMod srval` regardless of prior `dout`. -/
theorem bram18_ssr_erases_dout
    (mode : BramWriteMode) (srval widthMod : Nat) (st : Bram18State)
    (we : Bool) (addr din : Nat) :
    (bram18Next mode srval widthMod st ⟨true, we, true, addr, din⟩).dout =
      maskWord widthMod srval := rfl

/-- Theorem 13 (`BRAM18` Write-Frame Preservation): A write to `addr` leaves every
    other address `a ≠ addr` untouched. -/
theorem bram18_write_frame
    (mode : BramWriteMode) (srval widthMod : Nat) (st : Bram18State)
    (inp : Bram18Inputs) (a : Nat) (hne : a ≠ inp.addr) :
    (bram18Next mode srval widthMod st inp).mem a = st.mem a := by
  unfold bram18Next
  cases inp.en
  · rfl
  · cases inp.we
    · rfl
    · simp [hne]

/-- Theorem 14 (`BRAM18` Read-First vs. Write-First Exactness): Under `EN = true`,
    `WE = true`, `SSR = false`, `readFirst` returns prior `st.mem addr` while
    `writeFirst` forwards `maskWord widthMod din`, and both commit `din` to `mem addr`. -/
theorem bram18_write_modes_exact
    (srval widthMod : Nat) (st : Bram18State) (addr din : Nat) :
    (bram18Next .readFirst srval widthMod st ⟨true, true, false, addr, din⟩).dout = st.mem addr ∧
    (bram18Next .readFirst srval widthMod st ⟨true, true, false, addr, din⟩).mem addr =
      maskWord widthMod din ∧
    (bram18Next .writeFirst srval widthMod st ⟨true, true, false, addr, din⟩).dout =
      maskWord widthMod din ∧
    (bram18Next .writeFirst srval widthMod st ⟨true, true, false, addr, din⟩).mem addr =
      maskWord widthMod din := by
  simp [bram18Next]

/-! ## Section 3: Kintex-7 CLB/SLICE Placement, Manhattan Routing & Picosecond STA -/

/-- Kintex-7 (`xc7k325t-2`) picosecond timing constants aligned with OpenXC7 STA model. -/
def T_LUT6_PS          : Nat := 124
def T_FDRE_CLK_Q_PS    : Nat := 256
def T_FDRE_SETUP_PS    : Nat := 62
def T_FDRE_HOLD_PS     : Nat := 45
def T_BRAM18_CLK_Q_PS  : Nat := 1420
def T_ROUTE_SWITCH_PS  : Nat := 40
def T_WIRE_PER_HOP_PS  : Nat := 55
def KINTEX7_MAX_LUTS   : Nat := 6
def KINTEX7_GRID_W     : Nat := 100
def KINTEX7_GRID_H     : Nat := 350

/-- Physical CLB/SLICE tile coordinate on the Kintex-7 die grid. -/
structure GridCoord where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Absolute difference on `Nat`. -/
def natDist (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Manhattan distance between two Kintex-7 tile coordinates. -/
def manhattanDist (a b : GridCoord) : Nat :=
  natDist a.x b.x + natDist a.y b.y

/-- Picosecond interconnect delay model between source and destination tiles. -/
def routeDelayPs (src dst : GridCoord) : Nat :=
  if src == dst then 0 else T_ROUTE_SWITCH_PS + manhattanDist src dst * T_WIRE_PER_HOP_PS

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  unfold natDist; simp

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist; split <;> split <;> omega

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist; split <;> split <;> split <;> omega

/-- Theorem 15 (Manhattan Routing Metric Invariants): Identity, symmetry, and
    triangle inequality hold for all Kintex-7 grid coordinates. -/
theorem manhattanDist_metric (a b c : GridCoord) :
    manhattanDist a a = 0 ∧
    manhattanDist a b = manhattanDist b a ∧
    manhattanDist a c ≤ manhattanDist a b + manhattanDist b c := by
  refine ⟨?_, ?_, ?_⟩
  · simp [manhattanDist, natDist_self]
  · simp [manhattanDist, natDist_symm]
  · unfold manhattanDist
    have hx := natDist_triangle a.x b.x c.x
    have hy := natDist_triangle a.y b.y c.y
    omega

/-- Theorem 16 (Routing Delay Symmetry & Zero Intra-Tile Wire Delay). -/
theorem routeDelayPs_self_and_symm (a b : GridCoord) :
    routeDelayPs a a = 0 ∧ routeDelayPs a b = routeDelayPs b a := by
  constructor
  · simp [routeDelayPs]
  · unfold routeDelayPs
    by_cases hab : a = b
    · subst hab; simp
    · have h1 : (a == b) = false := beq_false_of_ne hab
      have h2 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
      have hsym := (manhattanDist_metric a b a).2.1
      simp [h1, h2, hsym]

/-- A placed and routed register-to-register (or BRAM-to-register) timing path. -/
structure RoutedNet where
  netId        : Nat
  src          : GridCoord
  dst          : GridCoord
  combLutDepth : Nat
  usesBram     : Bool
  skewPs       : Nat
  deriving DecidableEq, Repr

/-- Total datapath arrival delay (ps) from launch clock edge to destination `FDRE.D`. -/
def pathDelayPs (n : RoutedNet) : Nat :=
  (if n.usesBram then T_BRAM18_CLK_Q_PS else T_FDRE_CLK_Q_PS) +
  n.combLutDepth * T_LUT6_PS +
  routeDelayPs n.src n.dst

/-- Tile coordinate lies inside the `xc7k325t` CLB grid bounds. -/
def inKintex7Grid (c : GridCoord) : Bool :=
  decide (c.x < KINTEX7_GRID_W ∧ c.y < KINTEX7_GRID_H)

/-- Combinational LUT6 depth respects the OpenXC7 Kintex-7 cycle depth budget (`≤ 6`). -/
def lutDepthOk (n : RoutedNet) : Bool :=
  decide (n.combLutDepth ≤ KINTEX7_MAX_LUTS)

/-- Setup timing closure check: `T_clk_q + T_comb + T_route + T_setup + T_skew ≤ T_period`. -/
def setupSlackOk (periodPs : Nat) (n : RoutedNet) : Bool :=
  decide (pathDelayPs n + T_FDRE_SETUP_PS + n.skewPs ≤ periodPs)

/-- Hold timing closure check: `T_hold + T_skew ≤ T_clk_q + T_comb + T_route`. -/
def holdSlackOk (n : RoutedNet) : Bool :=
  decide (T_FDRE_HOLD_PS + n.skewPs ≤ pathDelayPs n)

/-- Full single-net physical placement and STA timing closure predicate. -/
def routedNetLegal (periodPs : Nat) (n : RoutedNet) : Bool :=
  inKintex7Grid n.src && inKintex7Grid n.dst &&
  lutDepthOk n && setupSlackOk periodPs n && holdSlackOk n

/-- Theorem 17 (Setup Timing Monotonicity): Any net closing setup at clock period `p1`
    also closes setup at any slower clock period `p2 ≥ p1`. -/
theorem setupSlackOk_monotone {p1 p2 : Nat} {n : RoutedNet}
    (hok : setupSlackOk p1 n = true) (hle : p1 ≤ p2) :
    setupSlackOk p2 n = true := by
  unfold setupSlackOk at hok ⊢
  simp only [decide_eq_true_eq] at hok ⊢
  omega

/-- Theorem 18 (Zero-Skew Hold Safety): On a balanced Kintex-7 clock tree (`skewPs = 0`),
    every `FDRE`/`BRAM18` launch path unconditionally satisfies hold timing (`45 ps ≤ 256 ps`). -/
theorem holdSlackOk_zero_skew (n : RoutedNet) (hskew : n.skewPs = 0) :
    holdSlackOk n = true := by
  unfold holdSlackOk pathDelayPs
  rw [hskew]
  simp only [decide_eq_true_eq]
  cases n.usesBram <;> simp [T_FDRE_HOLD_PS, T_FDRE_CLK_Q_PS, T_BRAM18_CLK_Q_PS] <;> omega

/-! ## Section 4: Synchronous RTL-to-LUT6/FDRE/BRAM18 Mapping & Bisimulation -/

/-- Tap selector feeding one of the 6 inputs of a register's combinational next-state cone. -/
inductive SignalTap where
  | reg      : Nat → SignalTap -- Read current state of register `idx`
  | primIn   : Nat → SignalTap -- Read current cycle primary input `idx`
  | bramBit0 : SignalTap       -- Read LSB (`dout % 2 == 1`) of synchronous `BRAM18` output
  deriving DecidableEq, Repr

/-- 6 signal taps wired to the `(I0..I5)` pins of a combinational cone / `LUT6`. -/
structure TapBundle6 where
  t0 : SignalTap
  t1 : SignalTap
  t2 : SignalTap
  t3 : SignalTap
  t4 : SignalTap
  t5 : SignalTap
  deriving DecidableEq, Repr

/-- Evaluate a `SignalTap` against the current register file, primary inputs, and BRAM output. -/
def evalTap (regs : Nat → Bool) (primIn : Nat → Bool) (bramDout : Nat) : SignalTap → Bool
  | .reg idx   => regs idx
  | .primIn i  => primIn i
  | .bramBit0  => (bramDout % 2) == 1

/-- Gather all 6 `Lut6Inputs` from a `TapBundle6`. -/
def gatherTaps (regs : Nat → Bool) (primIn : Nat → Bool) (bramDout : Nat)
    (b : TapBundle6) : Lut6Inputs :=
  { i0 := evalTap regs primIn bramDout b.t0
    i1 := evalTap regs primIn bramDout b.t1
    i2 := evalTap regs primIn bramDout b.t2
    i3 := evalTap regs primIn bramDout b.t3
    i4 := evalTap regs primIn bramDout b.t4
    i5 := evalTap regs primIn bramDout b.t5 }

/-- Source RTL specification for one synchronous register bit. -/
structure RtlRegSpec where
  regId    : Nat
  taps     : TapBundle6
  nextExpr : CombExpr6
  deriving DecidableEq, Repr

/-- Complete synchronous RTL module (register bank + synchronous `BRAM18`). -/
structure RtlModule where
  regs          : List RtlRegSpec
  bramMode      : BramWriteMode
  bramSrval     : Nat
  bramWidthMod  : Nat
  deriving DecidableEq, Repr

/-- Lowered Kintex-7 `LUT6` + `FDRE` cell corresponding to one RTL register bit. -/
structure Xc7LutFdreCell where
  regId     : Nat
  taps      : TapBundle6
  lut6Init  : Lut6Init
  placement : GridCoord
  deriving DecidableEq, Repr

/-- Complete lowered OpenXC7 / Kintex-7 FPGA netlist (`LUT6` + `FDRE` + `BRAM18` + routes). -/
structure Xc7Netlist where
  cells        : List Xc7LutFdreCell
  nets         : List RoutedNet
  bramMode     : BramWriteMode
  bramSrval    : Nat
  bramWidthMod : Nat
  periodPs     : Nat
  deriving DecidableEq, Repr

/-- Synchronous machine state shared by both RTL and lowered Kintex-7 netlist. -/
structure SyncState where
  regs : Nat → Bool
  bram : Bram18State

/-- Single-cycle external stimulus (global synchronous reset, clock enable, primary inputs, BRAM port). -/
structure CycleInputs where
  rst    : Bool
  ce     : Bool
  primIn : Nat → Bool
  bramIn : Bram18Inputs

/-- Update a register map at `regId`. -/
def setReg (f : Nat → Bool) (regId : Nat) (v : Bool) : Nat → Bool :=
  fun r => if r == regId then v else f r

/-- Non-blocking simultaneous RTL register update driven by `CombExpr6` cones. -/
def stepRtlRegs (oldRegs : Nat → Bool) (primIn : Nat → Bool) (bramDout : Nat)
    (rst ce : Bool) : List RtlRegSpec → (Nat → Bool)
  | []        => oldRegs
  | spec :: t =>
    let tailRegs := stepRtlRegs oldRegs primIn bramDout rst ce t
    let dVal := evalCombExpr6 (gatherTaps oldRegs primIn bramDout spec.taps) spec.nextExpr
    let nextQ := fdreNext (oldRegs spec.regId) ⟨dVal, ce, rst⟩
    setReg tailRegs spec.regId nextQ

/-- Non-blocking simultaneous Kintex-7 `LUT6`+`FDRE` cell update. -/
def stepXc7Cells (oldRegs : Nat → Bool) (primIn : Nat → Bool) (bramDout : Nat)
    (rst ce : Bool) : List Xc7LutFdreCell → (Nat → Bool)
  | []        => oldRegs
  | cell :: t =>
    let tailRegs := stepXc7Cells oldRegs primIn bramDout rst ce t
    let dVal := evalLut6 cell.lut6Init (gatherTaps oldRegs primIn bramDout cell.taps)
    let nextQ := fdreNext (oldRegs cell.regId) ⟨dVal, ce, rst⟩
    setReg tailRegs cell.regId nextQ

/-- Single-cycle synchronous RTL step. -/
def rtlStep (m : RtlModule) (st : SyncState) (cin : CycleInputs) : SyncState :=
  { regs := stepRtlRegs st.regs cin.primIn st.bram.dout cin.rst cin.ce m.regs
    bram := bram18Next m.bramMode m.bramSrval m.bramWidthMod st.bram cin.bramIn }

/-- Single-cycle synchronous Kintex-7 netlist step. -/
def xc7Step (net : Xc7Netlist) (st : SyncState) (cin : CycleInputs) : SyncState :=
  { regs := stepXc7Cells st.regs cin.primIn st.bram.dout cin.rst cin.ce net.cells
    bram := bram18Next net.bramMode net.bramSrval net.bramWidthMod st.bram cin.bramIn }

/-- Multi-cycle RTL execution. -/
def rtlRun (m : RtlModule) (st : SyncState) : List CycleInputs → SyncState
  | []       => st
  | c :: cs  => rtlRun m (rtlStep m st c) cs

/-- Multi-cycle Kintex-7 netlist execution. -/
def xc7Run (net : Xc7Netlist) (st : SyncState) : List CycleInputs → SyncState
  | []       => st
  | c :: cs  => xc7Run net (xc7Step net st c) cs

/-- Verified OpenXC7 / Kintex-7 RTL-to-LUT6/FDRE/BRAM18 lowering compiler. -/
def lowerRtlToXc7 (m : RtlModule) (placeOf : Nat → GridCoord)
    (nets : List RoutedNet) (periodPs : Nat) : Xc7Netlist :=
  { cells := m.regs.map fun spec =>
      { regId     := spec.regId
        taps      := spec.taps
        lut6Init  := compileCombExpr6 spec.nextExpr
        placement := placeOf spec.regId }
    nets         := nets
    bramMode     := m.bramMode
    bramSrval    := m.bramSrval
    bramWidthMod := m.bramWidthMod
    periodPs     := periodPs }

/-- Check cell-by-cell correspondence between an `RtlModule` and an `Xc7Netlist`. -/
def cellsMatchRtl : List RtlRegSpec → List Xc7LutFdreCell → Bool
  | [], [] => true
  | spec :: rs, cell :: cs =>
    (spec.regId == cell.regId) &&
    (spec.taps == cell.taps) &&
    (cell.lut6Init == compileCombExpr6 spec.nextExpr) &&
    inKintex7Grid cell.placement &&
    cellsMatchRtl rs cs
  | _, _ => false

/-- Check that every routed net in the netlist satisfies placement, depth, setup, and hold. -/
def allNetsLegal (periodPs : Nat) : List RoutedNet → Bool
  | []      => true
  | n :: ns => routedNetLegal periodPs n && allNetsLegal periodPs ns

/-- Fail-closed static verifier for an OpenXC7 / Kintex-7 RTL-to-FPGA mapping. -/
def verifyXc7Mapping (m : RtlModule) (net : Xc7Netlist) : Bool :=
  cellsMatchRtl m.regs net.cells &&
  allNetsLegal net.periodPs net.nets &&
  (m.bramMode == net.bramMode) &&
  (m.bramSrval == net.bramSrval) &&
  (m.bramWidthMod == net.bramWidthMod)

/-- Lemma: Cell-list correspondence implies identical single-cycle register updates. -/
theorem stepXc7Cells_eq_stepRtlRegs
    (oldRegs : Nat → Bool) (primIn : Nat → Bool) (bramDout : Nat)
    (rst ce : Bool) :
    ∀ (rs : List RtlRegSpec) (cs : List Xc7LutFdreCell),
      cellsMatchRtl rs cs = true →
      stepXc7Cells oldRegs primIn bramDout rst ce cs =
        stepRtlRegs oldRegs primIn bramDout rst ce rs
  | [], [], _ => rfl
  | spec :: rs, cell :: cs, hmatch => by
    unfold cellsMatchRtl at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨⟨hid, htaps⟩, hinit⟩, _hgrid⟩, hrest⟩
    have htail := stepXc7Cells_eq_stepRtlRegs oldRegs primIn bramDout rst ce rs cs hrest
    unfold stepXc7Cells stepRtlRegs
    rw [htail, hid, htaps, hinit, compileCombExpr6_exact]
  | [], _ :: _, hmatch => by simp [cellsMatchRtl] at hmatch
  | _ :: _, [], hmatch => by simp [cellsMatchRtl] at hmatch

/-- Theorem 19 (Single-Cycle Functional Equivalence): Any Kintex-7 netlist accepted by
    `verifyXc7Mapping` transitions identically to the source RTL on every state and input. -/
theorem verifyXc7Mapping_single_cycle_bisim
    (m : RtlModule) (net : Xc7Netlist) (st : SyncState) (cin : CycleInputs)
    (hv : verifyXc7Mapping m net = true) :
    xc7Step net st cin = rtlStep m st cin := by
  unfold verifyXc7Mapping at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨hcells, _hnets⟩, hmode⟩, hsrval⟩, hwmod⟩
  unfold xc7Step rtlStep
  have hregs := stepXc7Cells_eq_stepRtlRegs st.regs cin.primIn st.bram.dout cin.rst cin.ce
    m.regs net.cells hcells
  rw [hregs, hmode, hsrval, hwmod]

/-- Theorem 20 (Multi-Cycle Trace Bisimulation): Any Kintex-7 netlist accepted by
    `verifyXc7Mapping` is cycle-for-cycle bit-identical to the source RTL over arbitrary
    input traces of any length. -/
theorem verifyXc7Mapping_multi_cycle_bisim
    (m : RtlModule) (net : Xc7Netlist) (trace : List CycleInputs)
    (hv : verifyXc7Mapping m net = true) :
    ∀ st : SyncState, xc7Run net st trace = rtlRun m st trace := by
  induction trace with
  | nil =>
    intro st; rfl
  | cons cin rest ih =>
    intro st
    unfold xc7Run rtlRun
    rw [verifyXc7Mapping_single_cycle_bisim m net st cin hv]
    exact ih (rtlStep m st cin)

/-- Helper: `allNetsLegal` implies every member net satisfies `routedNetLegal`. -/
theorem allNetsLegal_mem {periodPs : Nat} :
    ∀ {nets : List RoutedNet} {n : RoutedNet},
      allNetsLegal periodPs nets = true → n ∈ nets → routedNetLegal periodPs n = true
  | [], _, _, hmem => by cases hmem
  | hd :: tl, n, hall, hmem => by
    unfold allNetsLegal at hall
    simp only [Bool.and_eq_true] at hall
    cases hmem with
    | head => exact hall.1
    | tail _ htl => exact allNetsLegal_mem hall.2 htl

/-- Helper: Any `regId` managed by `cells` is synchronously cleared to `false` on `rst = true`. -/
theorem stepXc7Cells_reset_clears_managed
    (oldRegs : Nat → Bool) (primIn : Nat → Bool) (bramDout : Nat) (ce : Bool)
    (cells : List Xc7LutFdreCell) (r : Nat)
    (hmem : ∃ c ∈ cells, c.regId = r) :
    stepXc7Cells oldRegs primIn bramDout true ce cells r = false := by
  induction cells with
  | nil =>
    rcases hmem with ⟨c, hc, _⟩
    cases hc
  | cons hd tl ih =>
    unfold stepXc7Cells setReg
    by_cases hEq : r = hd.regId
    · subst hEq
      simp [fdreNext]
    · have hbeq : (r == hd.regId) = false := beq_false_of_ne hEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rcases hmem with ⟨c, hc, hcid⟩
      cases hc with
      | head => exact absurd hcid.symm hEq
      | tail _ htl => exact ⟨c, htl, hcid⟩

/-- Theorem 21 (Whole-Module Synchronous Reset Determinism): On a reset cycle
    (`rst = true`, `bramIn.en = true`, `bramIn.ssr = true`), every managed `FDRE`
    register is deterministically cleared to `false` and `BRAM18.dout` resets to
    `maskWord net.bramWidthMod net.bramSrval`, completely erasing arbitrary power-on
    states `st1` vs. `st2`. -/
theorem xc7_reset_determinism
    (net : Xc7Netlist) (st1 st2 : SyncState) (cin : CycleInputs)
    (hrst : cin.rst = true) (hben : cin.bramIn.en = true) (hbssr : cin.bramIn.ssr = true) :
    (∀ r, (∃ c ∈ net.cells, c.regId = r) →
      (xc7Step net st1 cin).regs r = false ∧
      (xc7Step net st2 cin).regs r = false) ∧
    (xc7Step net st1 cin).bram.dout = (xc7Step net st2 cin).bram.dout := by
  constructor
  · intro r hmem
    unfold xc7Step
    rw [hrst]
    exact ⟨stepXc7Cells_reset_clears_managed st1.regs cin.primIn st1.bram.dout cin.ce net.cells r hmem,
           stepXc7Cells_reset_clears_managed st2.regs cin.primIn st2.bram.dout cin.ce net.cells r hmem⟩
  · unfold xc7Step
    cases hbi : cin.bramIn with
    | mk en we ssr addr din =>
      rw [hbi] at hben hbssr
      subst hben; subst hbssr
      simp [bram18_ssr_erases_dout]

/-- Helper: `lowerRtlToXc7` always satisfies `cellsMatchRtl` when placements are in-grid. -/
theorem lowerRtlToXc7_cellsMatchRtl (rs : List RtlRegSpec) (placeOf : Nat → GridCoord)
    (hgrid : ∀ spec ∈ rs, inKintex7Grid (placeOf spec.regId) = true) :
    cellsMatchRtl rs (rs.map fun spec =>
      { regId := spec.regId, taps := spec.taps,
        lut6Init := compileCombExpr6 spec.nextExpr,
        placement := placeOf spec.regId }) = true := by
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
    unfold cellsMatchRtl
    have hhd : inKintex7Grid (placeOf hd.regId) = true := hgrid hd (List.Mem.head _)
    have htl : ∀ spec ∈ tl, inKintex7Grid (placeOf spec.regId) = true :=
      fun s hs => hgrid s (List.Mem.tail _ hs)
    simp [hhd, ih htl]

/-- Theorem 22 (Master OpenXC7 / Kintex-7 Mapping & Routing Soundness Theorem):
    If `verifyXc7Mapping m net = true`, then simultaneously:
      (1) Multi-cycle functional bisimulation holds (`xc7Run = rtlRun` on all traces),
      (2) Every routed net meets Kintex-7 grid bounds, `LUT6` depth `≤ 6`, setup slack,
          and hold slack, and
      (3) Synchronous reset deterministically erases all managed `FDRE` and `BRAM18.dout`
          power-on states. -/
theorem verifyXc7Mapping_sound
    (m : RtlModule) (net : Xc7Netlist)
    (hv : verifyXc7Mapping m net = true) :
    (∀ st trace, xc7Run net st trace = rtlRun m st trace) ∧
    (∀ n ∈ net.nets, routedNetLegal net.periodPs n = true) ∧
    (∀ st1 st2 cin, cin.rst = true → cin.bramIn.en = true → cin.bramIn.ssr = true →
      (∀ r, (∃ c ∈ net.cells, c.regId = r) →
        (xc7Step net st1 cin).regs r = (xc7Step net st2 cin).regs r) ∧
      (xc7Step net st1 cin).bram.dout = (xc7Step net st2 cin).bram.dout) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st trace
    exact verifyXc7Mapping_multi_cycle_bisim m net trace hv st
  · intro n hmem
    unfold verifyXc7Mapping at hv
    simp only [Bool.and_eq_true] at hv
    exact allNetsLegal_mem hv.1.1.1.2 hmem
  · intro st1 st2 cin hrst hben hbssr
    have hdet := xc7_reset_determinism net st1 st2 cin hrst hben hbssr
    refine ⟨?_, hdet.2⟩
    intro r hmem
    have hr := hdet.1 r hmem
    rw [hr.1, hr.2]

/-! ## Section 5: Executable Positive Witnesses & Fail-Closed Negative Controls -/

/-- Concrete 6-input RTL cone: `mux i5 (xor i0 i1) (and i2 (or i3 i4))`. -/
def sampleConeExpr : CombExpr6 :=
  .mux .in5 (.xor .in0 .in1) (.and .in2 (.or .in3 .in4))

/-- Positive Witness 1: Compiled `LUT6` `INIT` for `sampleConeExpr` matches both
    `evalLut6` and Verilog shift-and-mask `evalLut6ShiftMask` on concrete inputs. -/
theorem witness_pos1_lut6_cone_exact :
    let init := compileCombExpr6 sampleConeExpr
    let inpA : Lut6Inputs := ⟨true, false, false, false, false, true⟩
    let inpB : Lut6Inputs := ⟨false, false, true, false, true, false⟩
    evalLut6 init inpA = true ∧
    evalLut6ShiftMask init inpA = evalCombExpr6 inpA sampleConeExpr ∧
    evalLut6 init inpB = true ∧
    evalLut6ShiftMask init inpB = evalCombExpr6 inpB sampleConeExpr := by
  decide

/-- Positive Witness 2: Fracturable `LUT6_2` dual-LUT5 packing of 5-input AND (`O5`)
    and 5-input XOR (`O6`) evaluates with zero cross-talk. -/
def dualAndXorInit : Lut6Init :=
  packDualLut5
    (fun a b c d e => a && b && c && d && e)
    (fun a b c d e => xor (xor (xor (xor a b) c) d) e)

theorem witness_pos2_dual_lut5_packing_exact :
    evalLut6_2_O5 dualAndXorInit true true true true true = true ∧
    evalLut6_2_O6 dualAndXorInit true true true true true = true ∧
    evalLut6_2_O5 dualAndXorInit true false true true true = false ∧
    evalLut6_2_O6 dualAndXorInit true false true true true = false := by
  decide

/-- Concrete 2-register + `BRAM18` Kintex-7 RTL module & lowered 200 MHz (`5000 ps`) netlist. -/
def sampleTaps0 : TapBundle6 :=
  ⟨.reg 0, .reg 1, .primIn 0, .primIn 1, .bramBit0, .primIn 2⟩

def sampleRtlMod : RtlModule :=
  { regs := [
      { regId := 0, taps := sampleTaps0, nextExpr := .xor .in0 .in2 },
      { regId := 1, taps := sampleTaps0, nextExpr := .mux .in5 .in0 .in4 }
    ]
    bramMode     := .readFirst
    bramSrval    := 0
    bramWidthMod := 262144 }

def samplePlaceOf : Nat → GridCoord
  | 0 => ⟨12, 40⟩
  | _ => ⟨14, 42⟩

def sampleNet0 : RoutedNet :=
  { netId := 0, src := ⟨12, 40⟩, dst := ⟨14, 42⟩, combLutDepth := 1, usesBram := false, skewPs := 20 }

def sampleNet1 : RoutedNet :=
  { netId := 1, src := ⟨14, 42⟩, dst := ⟨12, 40⟩, combLutDepth := 2, usesBram := true, skewPs := 15 }

def sampleRoutedNets : List RoutedNet := [sampleNet0, sampleNet1]

def sampleXc7Netlist : Xc7Netlist :=
  lowerRtlToXc7 sampleRtlMod samplePlaceOf sampleRoutedNets 5000

/-- Positive Witness 3: The lowered 200 MHz Kintex-7 netlist passes `verifyXc7Mapping`
    and closes both setup and hold STA on every routed net. -/
theorem witness_pos3_kintex7_200mhz_verified :
    verifyXc7Mapping sampleRtlMod sampleXc7Netlist = true ∧
    pathDelayPs sampleNet0 = 640 ∧
    setupSlackOk 5000 sampleNet0 = true ∧
    holdSlackOk sampleNet0 = true := by
  decide

/-! ### Fail-Closed Negative-Control Counterexample Theorems -/

/-- Negative Control 1 (Corrupted `LUT6` `INIT` Bit): Flipping bit 0 of `compileCombExpr6`
    breaks functional equivalence on `⟨false, false, false, false, false, false⟩` AND is
    rejected by `verifyXc7Mapping`. -/
def negCorruptedNetlist : Xc7Netlist :=
  { sampleXc7Netlist with
    cells := match sampleXc7Netlist.cells with
      | c :: cs => { c with lut6Init := c.lut6Init ^^^ 1 } :: cs
      | []      => [] }

theorem control_neg1_corrupted_lut6_init_rejected_and_diverges :
    let inp0 : Lut6Inputs := ⟨false, false, false, false, false, false⟩
    let goodInit := compileCombExpr6 (.xor .in0 .in2)
    let badInit  := goodInit ^^^ 1
    verifyXc7Mapping sampleRtlMod negCorruptedNetlist = false ∧
    evalLut6 goodInit inp0 = false ∧
    evalLut6 badInit inp0 = true ∧
    evalLut6 badInit inp0 ≠ evalCombExpr6 inp0 (.xor .in0 .in2) := by
  decide

/-- Negative Control 2 (Omitted Synchronous Reset): When `R = false` and `CE = false`,
    an `FDRE` fails to erase divergent power-on states (`false` vs `true`), proving
    synchronous reset assertion is strictly necessary for power-on determinism. -/
theorem control_neg2_omitted_reset_preserves_divergence :
    let noRst : FdreInputs := ⟨true, false, false⟩
    fdreRun false [noRst, noRst] = false ∧
    fdreRun true  [noRst, noRst] = true ∧
    fdreRun false [noRst, noRst] ≠ fdreRun true [noRst, noRst] := by
  decide

/-- Negative Control 3 (Setup Timing Violation): A long Manhattan route (`40` hops)
    with 4 LUT6 stages at 500 MHz (`periodPs = 2000`) exceeds setup slack
    (`256 + 4*124 + 40 + 40*55 + 62 + 10 = 3064 > 2000`) and is rejected fail-closed. -/
def negSetupNet : RoutedNet :=
  { netId := 99, src := ⟨5, 10⟩, dst := ⟨25, 30⟩, combLutDepth := 4, usesBram := false, skewPs := 10 }

def negSetupNetlist : Xc7Netlist :=
  lowerRtlToXc7 sampleRtlMod samplePlaceOf [negSetupNet] 2000

theorem control_neg3_setup_timing_violation_rejected :
    pathDelayPs negSetupNet = 2992 ∧
    setupSlackOk 2000 negSetupNet = false ∧
    verifyXc7Mapping sampleRtlMod negSetupNetlist = false := by
  decide

/-- Negative Control 4 (Hold Timing Violation under Clock Skew): On a zero-LUT
    intra-tile `FDRE`-to-`FDRE` path (`pathDelayPs = 256 ps`), excessive clock skew
    (`skewPs = 250 ps`) violates hold (`45 + 250 = 295 > 256`) and is rejected fail-closed. -/
def negHoldNet : RoutedNet :=
  { netId := 100, src := ⟨12, 40⟩, dst := ⟨12, 40⟩, combLutDepth := 0, usesBram := false, skewPs := 250 }

def negHoldNetlist : Xc7Netlist :=
  lowerRtlToXc7 sampleRtlMod samplePlaceOf [negHoldNet] 5000

theorem control_neg4_hold_skew_violation_rejected :
    pathDelayPs negHoldNet = 256 ∧
    holdSlackOk negHoldNet = false ∧
    verifyXc7Mapping sampleRtlMod negHoldNetlist = false := by
  decide

end ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound

/-! ## Section 6: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.evalLut6ShiftMask_eq_evalLut6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.evalLut6ShiftMask_eq_evalLut6

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.compileBoolFnToLut6_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.compileBoolFnToLut6_sound

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.lut6Init_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.lut6Init_ext

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.packDualLut5_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.packDualLut5_sound

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.compileCombExpr6_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.compileCombExpr6_exact

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.fdre_deterministic_post_reset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.fdre_deterministic_post_reset

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.verifyXc7Mapping_multi_cycle_bisim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.verifyXc7Mapping_multi_cycle_bisim

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.verifyXc7Mapping_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.verifyXc7Mapping_sound

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.control_neg1_corrupted_lut6_init_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.control_neg1_corrupted_lut6_init_rejected_and_diverges

/-- info: 'ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.control_neg3_setup_timing_violation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaOpenXc7Kintex7Lut6RoutingModelSound.control_neg3_setup_timing_violation_rejected
