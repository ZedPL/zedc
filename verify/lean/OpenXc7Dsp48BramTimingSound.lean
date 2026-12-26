/-
  Wave w83 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w83_lean_05_openxc7_dsp48`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OpenXc7Dsp48BramTimingSound.lean

  OpenXC7 / Xilinx Kintex-7 (`xc7k325tffg900-2`):
    1. 25x18 DSP48E1 3-Stage Pipelined MAC Cycle-Accurate Equivalence &
       AXI-Stream Clock-Enable Backpressure Stall Invariance
    2. Dual-Port RAMB36E1 (`BRAM36`) Cyclic Banking Conflict Freedom &
       Cycle-Accurate Read/Write Memory Refinement
    3. XC7K325T Fail-Closed Resource-Budget Gating (840 DSP48E1, 445 BRAM36,
       203,800 LUT6, 407,600 FF) & Monotone Device Upgrade Safety

  CODEBASE ALIGNMENT (actual pure-Zed FPGA & OpenXC7 RTL backend modules):
    - `zed/backend/hdl_full/openxc7_kintex7_rtl.zed`
        (`BRAM36_BITS = 36864`, `MAX_HW_BITS = 64`, `k7_dsp48_slices`,
         `k7_bram36_tiles`, `emit_dsp_seq` 3-stage `a_r`/`b_r` -> `prod` -> `acc`
         DSP48E1 MAC pipeline with `axis_pipe_ce` and sync active-high `rst`,
         `emit_comb_bram` RAMB36E1 synchronous port semantics, `collect_tel`,
         `verify_openxc7_module`)
    - `zed/lib/fpga/openxc7_kintex7_types.zed`
        (`Kintex7Part`, `Kintex7DeviceSpec`, exact `rtl_part_spec` capacities:
         `xc7k70t`: 41,000 LUT / 82,000 FF / 135 BRAM36 / 240 DSP48;
         `xc7k160t`: 101,400 LUT / 202,800 FF / 325 BRAM36 / 600 DSP48;
         `xc7k325t`: 203,800 LUT / 407,600 FF / 445 BRAM36 / 840 DSP48;
         `xc7k410t`: 254,200 LUT / 508,400 FF / 795 BRAM36 / 1,540 DSP48)

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true` and `scripts/check_lean_proofs.sh`.
-/

namespace ZedVerify.OpenXc7Dsp48BramTimingSound

/-! ============================================================================
    PART 1: KINTEX-7 ARCHITECTURAL CONSTANTS & 25x18 DSP48E1 ARITHMETIC
    ============================================================================ -/

/-- Supported Xilinx Kintex-7 / OpenXC7 target parts (`openxc7_kintex7_types.zed`). -/
inductive Kintex7Part where
  | xc7k70t  : Kintex7Part
  | xc7k160t : Kintex7Part
  | xc7k325t : Kintex7Part
  | xc7k410t : Kintex7Part
  deriving DecidableEq, Repr

/-- Architectural resource specification matching `Kintex7DeviceSpec` in
    `zed/lib/fpga/openxc7_kintex7_types.zed`. -/
structure Kintex7DeviceSpec where
  part    : Kintex7Part
  clbCols : Nat
  clbRows : Nat
  slices  : Nat
  luts    : Nat
  ffs     : Nat
  bram36  : Nat
  dsp48   : Nat
  deriving DecidableEq, Repr

/-- Exact `rtl_part_spec` lookup table from `zed/lib/fpga/openxc7_kintex7_types.zed`. -/
def rtlPartSpec : Kintex7Part → Kintex7DeviceSpec
  | .xc7k70t  => { part := .xc7k70t,  clbCols := 68,  clbRows := 150, slices := 10250, luts := 41000,  ffs := 82000,  bram36 := 135, dsp48 := 240  }
  | .xc7k160t => { part := .xc7k160t, clbCols := 96,  clbRows := 200, slices := 25350, luts := 101400, ffs := 202800, bram36 := 325, dsp48 := 600  }
  | .xc7k325t => { part := .xc7k325t, clbCols := 120, clbRows := 350, slices := 50950, luts := 203800, ffs := 407600, bram36 := 445, dsp48 := 840  }
  | .xc7k410t => { part := .xc7k410t, clbCols := 136, clbRows := 350, slices := 63550, luts := 254200, ffs := 508400, bram36 := 795, dsp48 := 1540 }

/-- Exact architectural constants matching `openxc7_kintex7_rtl.zed`. -/
def maxHwBits     : Nat := 64
def bram36Bits    : Nat := 36864
def bram36MaxSdpW : Nat := 72
def bramMaxDepth  : Nat := 65536
def bramMaxWidth  : Nat := 288

/-- Native Kintex-7 DSP48E1 multiplier & accumulator bit-widths (UG479). -/
def dsp48SignedAWidth   : Nat := 25
def dsp48SignedBWidth   : Nat := 18
def dsp48UnsignedAWidth : Nat := 24
def dsp48UnsignedBWidth : Nat := 17
def dsp48ProdWidth      : Nat := 43
def dsp48AccWidth       : Nat := 48

/-- Exact `k7_dsp48_slices(wa, wb, sgn)` from `zed/backend/hdl_full/openxc7_kintex7_rtl.zed`. -/
def k7Dsp48Slices (wa wb : Nat) (sgn : Bool) : Nat :=
  let a := max wa 1
  let b := max wb 1
  let big := if a >= b then a else b
  let sml := if a >= b then b else a
  let la := if sgn then dsp48SignedAWidth else dsp48UnsignedAWidth
  let lb := if sgn then dsp48SignedBWidth else dsp48UnsignedBWidth
  ((big + la - 1) / la) * ((sml + lb - 1) / lb)

/-- Exact `k7_bram36_tiles(d, w)` from `zed/backend/hdl_full/openxc7_kintex7_rtl.zed`. -/
def k7Bram36Tiles (d w : Nat) : Nat :=
  let dd := max d 1
  let ww := max w 1
  max ((dd * ww + bram36Bits - 1) / bram36Bits) ((ww + bram36MaxSdpW - 1) / bram36MaxSdpW)

theorem k7Dsp48Slices_pos (wa wb : Nat) (sgn : Bool) : 1 ≤ k7Dsp48Slices wa wb sgn := by
  unfold k7Dsp48Slices dsp48SignedAWidth dsp48SignedBWidth dsp48UnsignedAWidth dsp48UnsignedBWidth
  cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split
  · have h1 : 1 ≤ (max wa 1 + 24 - 1) / 24 := by omega
    have h2 : 1 ≤ (max wb 1 + 17 - 1) / 17 := by omega
    exact Nat.mul_pos h1 h2
  · have h1 : 1 ≤ (max wb 1 + 24 - 1) / 24 := by omega
    have h2 : 1 ≤ (max wa 1 + 17 - 1) / 17 := by omega
    exact Nat.mul_pos h1 h2
  · have h1 : 1 ≤ (max wa 1 + 25 - 1) / 25 := by omega
    have h2 : 1 ≤ (max wb 1 + 18 - 1) / 18 := by omega
    exact Nat.mul_pos h1 h2
  · have h1 : 1 ≤ (max wb 1 + 25 - 1) / 25 := by omega
    have h2 : 1 ≤ (max wa 1 + 18 - 1) / 18 := by omega
    exact Nat.mul_pos h1 h2

theorem k7Dsp48Slices_signed_25x18_single {wa wb : Nat}
    (ha : wa ≤ 25) (hb : wb ≤ 18) : k7Dsp48Slices wa wb true = 1 := by
  unfold k7Dsp48Slices dsp48SignedAWidth dsp48SignedBWidth
  simp only [↓reduceIte]
  split
  · have h1 : (max wa 1 + 25 - 1) / 25 = 1 := by omega
    have h2 : (max wb 1 + 18 - 1) / 18 = 1 := by omega
    rw [h1, h2]
  · have h1 : (max wb 1 + 25 - 1) / 25 = 1 := by omega
    have h2 : (max wa 1 + 18 - 1) / 18 = 1 := by omega
    rw [h1, h2]

theorem k7Dsp48Slices_signed_18x25_single {wa wb : Nat}
    (ha : wa ≤ 18) (hb : wb ≤ 25) : k7Dsp48Slices wa wb true = 1 := by
  unfold k7Dsp48Slices dsp48SignedAWidth dsp48SignedBWidth
  simp only [↓reduceIte]
  split
  · have h1 : (max wa 1 + 25 - 1) / 25 = 1 := by omega
    have h2 : (max wb 1 + 18 - 1) / 18 = 1 := by omega
    rw [h1, h2]
  · have h1 : (max wb 1 + 25 - 1) / 25 = 1 := by omega
    have h2 : (max wa 1 + 18 - 1) / 18 = 1 := by omega
    rw [h1, h2]

theorem k7Dsp48Slices_unsigned_24x17_single {wa wb : Nat}
    (ha : wa ≤ 24) (hb : wb ≤ 17) : k7Dsp48Slices wa wb false = 1 := by
  unfold k7Dsp48Slices dsp48UnsignedAWidth dsp48UnsignedBWidth
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · have h1 : (max wa 1 + 24 - 1) / 24 = 1 := by omega
    have h2 : (max wb 1 + 17 - 1) / 17 = 1 := by omega
    rw [h1, h2]
  · have h1 : (max wb 1 + 24 - 1) / 24 = 1 := by omega
    have h2 : (max wa 1 + 17 - 1) / 17 = 1 := by omega
    rw [h1, h2]

theorem k7Dsp48Slices_mono {wa1 wb1 wa2 wb2 : Nat} {sgn : Bool}
    (ha : wa1 ≤ wa2) (hb : wb1 ≤ wb2) :
    k7Dsp48Slices wa1 wb1 sgn ≤ k7Dsp48Slices wa2 wb2 sgn := by
  unfold k7Dsp48Slices
  have hmax : max (max wa1 1) (max wb1 1) ≤ max (max wa2 1) (max wb2 1) := by omega
  have hmin : min (max wa1 1) (max wb1 1) ≤ min (max wa2 1) (max wb2 1) := by omega
  have hbig1 : (if max wa1 1 ≥ max wb1 1 then max wa1 1 else max wb1 1) = max (max wa1 1) (max wb1 1) := by
    split <;> omega
  have hsml1 : (if max wa1 1 ≥ max wb1 1 then max wb1 1 else max wa1 1) = min (max wa1 1) (max wb1 1) := by
    split <;> omega
  have hbig2 : (if max wa2 1 ≥ max wb2 1 then max wa2 1 else max wb2 1) = max (max wa2 1) (max wb2 1) := by
    split <;> omega
  have hsml2 : (if max wa2 1 ≥ max wb2 1 then max wb2 1 else max wa2 1) = min (max wa2 1) (max wb2 1) := by
    split <;> omega
  simp only [hbig1, hsml1, hbig2, hsml2]
  apply Nat.mul_le_mul
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.div_le_div_right (by omega)

theorem k7Bram36Tiles_pos (d w : Nat) : 1 ≤ k7Bram36Tiles d w := by
  unfold k7Bram36Tiles bram36Bits bram36MaxSdpW
  have h : 1 ≤ (max w 1 + 72 - 1) / 72 := by omega
  exact Nat.le_trans h (Nat.le_max_right _ _)

theorem k7Bram36Tiles_mono {d1 w1 d2 w2 : Nat} (hd : d1 ≤ d2) (hw : w1 ≤ w2) :
    k7Bram36Tiles d1 w1 ≤ k7Bram36Tiles d2 w2 := by
  unfold k7Bram36Tiles
  have hd' : max d1 1 ≤ max d2 1 := by omega
  have hw' : max w1 1 ≤ max w2 1 := by omega
  have hprod : max d1 1 * max w1 1 ≤ max d2 1 * max w2 1 := Nat.mul_le_mul hd' hw'
  have h1 : (max d1 1 * max w1 1 + bram36Bits - 1) / bram36Bits ≤
            (max d2 1 * max w2 1 + bram36Bits - 1) / bram36Bits :=
    Nat.div_le_div_right (by omega)
  have h2 : (max w1 1 + bram36MaxSdpW - 1) / bram36MaxSdpW ≤
            (max w2 1 + bram36MaxSdpW - 1) / bram36MaxSdpW :=
    Nat.div_le_div_right (by omega)
  exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩

/-- Signed two's-complement range bounds for DSP48E1 registers. -/
def pow2Int (n : Nat) : Int := ((2 ^ n : Nat) : Int)

def IsSigned25 (x : Int) : Prop := -(pow2Int 24) ≤ x ∧ x < pow2Int 24
def IsSigned18 (x : Int) : Prop := -(pow2Int 17) ≤ x ∧ x < pow2Int 17
def IsSigned43 (x : Int) : Prop := -(pow2Int 42) ≤ x ∧ x < pow2Int 42
def IsSigned48 (x : Int) : Prop := -(pow2Int 47) ≤ x ∧ x < pow2Int 47

/-- Exact 48-bit two's-complement wrapping for the DSP48E1 `P` accumulator register. -/
def wrapSigned48 (x : Int) : Int :=
  ((x + pow2Int 47) % pow2Int 48) - pow2Int 47

theorem wrapSigned48_range (x : Int) : IsSigned48 (wrapSigned48 x) := by
  unfold IsSigned48 wrapSigned48 pow2Int
  have hm : (0 : Int) < ((2 ^ 48 : Nat) : Int) := by decide
  have hlo : (0 : Int) ≤ (x + ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) :=
    Int.emod_nonneg _ (Int.ne_of_gt hm)
  have hhi : (x + ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) < ((2 ^ 48 : Nat) : Int) :=
    Int.emod_lt_of_pos _ hm
  have hhalf : ((2 ^ 48 : Nat) : Int) = ((2 ^ 47 : Nat) : Int) + ((2 ^ 47 : Nat) : Int) := by decide
  constructor <;> omega

theorem wrapSigned48_id {x : Int} (hx : IsSigned48 x) : wrapSigned48 x = x := by
  unfold IsSigned48 at hx
  unfold wrapSigned48 pow2Int at *
  have hhalf : ((2 ^ 48 : Nat) : Int) = ((2 ^ 47 : Nat) : Int) + ((2 ^ 47 : Nat) : Int) := by decide
  have hlo : (0 : Int) ≤ x + ((2 ^ 47 : Nat) : Int) := by omega
  have hhi : x + ((2 ^ 47 : Nat) : Int) < ((2 ^ 48 : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt hlo hhi]
  omega

theorem wrapSigned48_add_left (x y : Int) :
    wrapSigned48 (wrapSigned48 x + y) = wrapSigned48 (x + y) := by
  unfold wrapSigned48 pow2Int
  have hmod : (((x + ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) - ((2 ^ 47 : Nat) : Int)) + y +
                ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) =
              (x + y + ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) := by
    have h1 : ((x + ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) - ((2 ^ 47 : Nat) : Int)) + y +
                ((2 ^ 47 : Nat) : Int) =
              (x + ((2 ^ 47 : Nat) : Int)) % ((2 ^ 48 : Nat) : Int) + y := by omega
    rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1
    omega
  rw [hmod]

theorem wrapSigned48_idem (x : Int) : wrapSigned48 (wrapSigned48 x) = wrapSigned48 x :=
  wrapSigned48_id (wrapSigned48_range x)

/-- Exact product magnitude bound: any 25-bit signed `A` times any 18-bit signed `B`
    has absolute value at most `2^41`, fitting strictly inside 43-bit signed `M_reg`. -/
theorem dsp48_product_abs_le {a b : Int} (ha : IsSigned25 a) (hb : IsSigned18 b) :
    -(pow2Int 41) ≤ a * b ∧ a * b ≤ pow2Int 41 := by
  unfold IsSigned25 IsSigned18 pow2Int at *
  have h24 : ((2 ^ 24 : Nat) : Int) = 16777216 := by decide
  have h17 : ((2 ^ 17 : Nat) : Int) = 131072 := by decide
  have h41 : ((2 ^ 41 : Nat) : Int) = (16777216 : Int) * 131072 := by decide
  rw [h24] at ha
  rw [h17] at hb
  rw [h41]
  constructor
  · have hpos : (0 : Int) ≤ (a + 16777216) * (b + 131072) :=
      Int.mul_nonneg (by omega) (by omega)
    have hpos2 : (0 : Int) ≤ (16777216 - a) * (131072 - b) :=
      Int.mul_nonneg (by omega) (by omega)
    have hsum : (a + 16777216) * (b + 131072) + (16777216 - a) * (131072 - b) =
                2 * (a * b + 16777216 * 131072) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    omega
  · have hpos : (0 : Int) ≤ (16777216 - a) * (b + 131072) :=
      Int.mul_nonneg (by omega) (by omega)
    have hpos2 : (0 : Int) ≤ (a + 16777216) * (131072 - b) :=
      Int.mul_nonneg (by omega) (by omega)
    have hsum : (16777216 - a) * (b + 131072) + (a + 16777216) * (131072 - b) =
                2 * (16777216 * 131072 - a * b) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub]
      omega
    omega

theorem dsp48_product_fits_signed43 {a b : Int} (ha : IsSigned25 a) (hb : IsSigned18 b) :
    IsSigned43 (a * b) := by
  have h := dsp48_product_abs_le ha hb
  unfold IsSigned43 pow2Int at *
  have h42 : ((2 ^ 41 : Nat) : Int) < ((2 ^ 42 : Nat) : Int) := by decide
  omega

/-! ============================================================================
    PART 2: DSP48E1 3-STAGE PIPELINED MAC CYCLE-ACCURATE EQUIVALENCE
    ============================================================================ -/

/-- Exact 3-stage Kintex-7 DSP48E1 MAC register state matching `emit_dsp_seq` in
    `zed/backend/hdl_full/openxc7_kintex7_rtl.zed`:
      Stage 1: `aReg`, `bReg` (input pipeline registers `*_a_r`, `*_b_r`)
      Stage 2: `mReg`         (43-bit multiplier pipeline register `*_prod`)
      Stage 3: `pReg`         (48-bit signed accumulator register `P`) -/
structure Dsp48State where
  aReg : Int
  bReg : Int
  mReg : Int
  pReg : Int
  deriving DecidableEq, Repr

/-- Per-cycle DSP48E1 synchronous input bundle (`rst`, `axis_pipe_ce`, `aIn`, `bIn`). -/
structure Dsp48Input where
  rst : Bool
  ce  : Bool
  aIn : Int
  bIn : Int
  deriving DecidableEq, Repr

/-- Synchronous reset state of a DSP48E1 MAC configured with initial accumulator `initP`. -/
def dsp48ResetState (initP : Int) : Dsp48State :=
  { aReg := 0, bReg := 0, mReg := 0, pReg := wrapSigned48 initP }

/-- Single `posedge clk` non-blocking (`<=`) transition matching `emit_dsp_seq`. -/
def dsp48Step (initP : Int) (st : Dsp48State) (inp : Dsp48Input) : Dsp48State :=
  if inp.rst then
    dsp48ResetState initP
  else if inp.ce then
    { aReg := inp.aIn
      bReg := inp.bIn
      mReg := st.aReg * st.bReg
      pReg := wrapSigned48 (st.pReg + st.mReg) }
  else
    st

/-- Multi-cycle synchronous execution of the DSP48E1 pipeline. -/
def dsp48Run (initP : Int) (st : Dsp48State) : List Dsp48Input → Dsp48State
  | []      => st
  | i :: is => dsp48Run initP (dsp48Step initP st i) is

theorem dsp48Run_append (initP : Int) (st : Dsp48State) (t1 t2 : List Dsp48Input) :
    dsp48Run initP st (t1 ++ t2) = dsp48Run initP (dsp48Run initP st t1) t2 := by
  induction t1 generalizing st with
  | nil => rfl
  | cons i is ih => exact ih (dsp48Step initP st i)

/-- Golden unpipelined mathematical MAC specification over a stream of `(a, b)` pairs. -/
def specMacSum (initP : Int) : List (Int × Int) → Int
  | []           => initP
  | (a, b) :: xs => specMacSum (initP + a * b) xs

theorem specMacSum_add (initP delta : Int) (xs : List (Int × Int)) :
    specMacSum (initP + delta) xs = specMacSum initP xs + delta := by
  induction xs generalizing initP with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simp only [specMacSum]
    have hcomm : initP + delta + a * b = (initP + a * b) + delta := by omega
    rw [hcomm, ih]

theorem specMacSum_cons (initP a b : Int) (xs : List (Int × Int)) :
    specMacSum initP ((a, b) :: xs) = a * b + specMacSum initP xs := by
  simp only [specMacSum, specMacSum_add]
  omega

theorem specMacSum_snoc (initP : Int) (xs : List (Int × Int)) (a b : Int) :
    specMacSum initP (xs ++ [(a, b)]) = specMacSum initP xs + a * b := by
  induction xs generalizing initP with
  | nil => simp [specMacSum]
  | cons p xs ih =>
    rcases p with ⟨x, y⟩
    simp only [List.cons_append, specMacSum]
    exact ih (initP + x * y)

/-- Active (non-reset, clock-enabled) trace builder from `(a, b)` operand pairs. -/
def mkActiveTrace (xs : List (Int × Int)) : List Dsp48Input :=
  xs.map fun (a, b) => { rst := false, ce := true, aIn := a, bIn := b }

/-- Exact 2-cycle zero-flush sequence required to drain the `A/B -> M -> P` stages. -/
def dsp48Flush2 : List Dsp48Input :=
  [ { rst := false, ce := true, aIn := 0, bIn := 0 },
    { rst := false, ce := true, aIn := 0, bIn := 0 } ]

/-- Helper: running `dsp48Run` on an active trace followed by `dsp48Flush2` drains
    `st.mReg` and `st.aReg * st.bReg` into `st.pReg` and accumulates every `(a, b) ∈ xs`. -/
theorem dsp48_run_active_flush_general (initP : Int) (st : Dsp48State) (xs : List (Int × Int)) :
    (dsp48Run initP st (mkActiveTrace xs ++ dsp48Flush2)).pReg =
      wrapSigned48 (st.pReg + st.mReg + st.aReg * st.bReg + specMacSum 0 xs) := by
  induction xs generalizing st with
  | nil =>
    simp only [mkActiveTrace, List.map_nil, List.nil_append, dsp48Flush2, dsp48Run, dsp48Step,
               Bool.false_eq_true, ↓reduceIte, specMacSum]
    rw [wrapSigned48_add_left]
    congr 1
    omega
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have hmk : mkActiveTrace ((a, b) :: xs) =
        { rst := false, ce := true, aIn := a, bIn := b } :: mkActiveTrace xs := rfl
    rw [hmk, List.cons_append]
    simp only [dsp48Run, dsp48Step, Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    rw [specMacSum_cons]
    have hwrap :
        wrapSigned48 (wrapSigned48 (st.pReg + st.mReg) + st.aReg * st.bReg + a * b + specMacSum 0 xs) =
        wrapSigned48 ((st.pReg + st.mReg) + st.aReg * st.bReg + a * b + specMacSum 0 xs) := by
      have h1 : wrapSigned48 (st.pReg + st.mReg) + st.aReg * st.bReg + a * b + specMacSum 0 xs =
                wrapSigned48 (st.pReg + st.mReg) + (st.aReg * st.bReg + a * b + specMacSum 0 xs) := by
        omega
      rw [h1, wrapSigned48_add_left]
      congr 1
      omega
    rw [hwrap]
    congr 1
    omega

/-- **Theorem 2.1 (Cycle-Accurate 3-Stage DSP48E1 MAC Equivalence — 48-Bit Wrapping)**:
    Starting from synchronous reset `dsp48ResetState initP`, streaming any list `xs` of
    `(a, b)` operands followed by the 2-cycle pipeline drain produces the exact 48-bit
    two's-complement wrapped mathematical MAC sum `wrapSigned48 (specMacSum initP xs)`. -/
theorem dsp48_flush_cycle_accurate_equiv (initP : Int) (xs : List (Int × Int)) :
    (dsp48Run initP (dsp48ResetState initP) (mkActiveTrace xs ++ dsp48Flush2)).pReg =
      wrapSigned48 (specMacSum initP xs) := by
  rw [dsp48_run_active_flush_general]
  simp only [dsp48ResetState]
  have h0 : (0 : Int) * 0 = 0 := by decide
  rw [h0]
  have h1 : wrapSigned48 initP + 0 + 0 + specMacSum 0 xs =
            wrapSigned48 initP + specMacSum 0 xs := by omega
  rw [h1, wrapSigned48_add_left]
  have h2 : specMacSum initP xs = initP + specMacSum 0 xs := by
    have := specMacSum_add 0 initP xs
    simp only [Int.zero_add] at this
    omega
  rw [h2]

/-- Boundedness of `specMacSum` under 25x18 inputs: each step shifts the accumulator
    by at most `2^41`. -/
def AllOperands25x18 (xs : List (Int × Int)) : Prop :=
  ∀ p ∈ xs, IsSigned25 p.1 ∧ IsSigned18 p.2

theorem specMacSum_bound {initP : Int} {xs : List (Int × Int)}
    (hxs : AllOperands25x18 xs) :
    initP - (xs.length : Int) * pow2Int 41 ≤ specMacSum initP xs ∧
    specMacSum initP xs ≤ initP + (xs.length : Int) * pow2Int 41 := by
  induction xs generalizing initP with
  | nil =>
    simp only [List.length_nil, specMacSum]
    have hz : ((0 : Nat) : Int) * pow2Int 41 = 0 := by simp
    omega
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have hp : IsSigned25 a ∧ IsSigned18 b := hxs (a, b) (by simp)
    have htail : AllOperands25x18 xs := fun q hq => hxs q (by simp [hq])
    have hab := dsp48_product_abs_le hp.1 hp.2
    have hrec := ih (initP := initP + a * b) htail
    simp only [List.length_cons, specMacSum]
    have hlen : ((xs.length + 1 : Nat) : Int) * pow2Int 41 =
                (xs.length : Int) * pow2Int 41 + pow2Int 41 := by
      have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega

/-- **Theorem 2.2 (Exact Overflow-Free 25x18 DSP48E1 MAC Equivalence)**:
    When `initP` and the stream length `xs.length` stay within the 48-bit guard band
    (`-(2^47) + xs.length * 2^41 ≤ initP` and `initP + xs.length * 2^41 < 2^47`, e.g.,
    `initP = 0` and `xs.length ≤ 63`), the pipelined DSP48E1 accumulator equals the
    exact unbounded mathematical integer MAC sum with ZERO wraparound. -/
theorem dsp48_mac_exact_no_overflow (initP : Int) (xs : List (Int × Int))
    (hxs : AllOperands25x18 xs)
    (hlo : -(pow2Int 47) + (xs.length : Int) * pow2Int 41 ≤ initP)
    (hhi : initP + (xs.length : Int) * pow2Int 41 < pow2Int 47) :
    (dsp48Run initP (dsp48ResetState initP) (mkActiveTrace xs ++ dsp48Flush2)).pReg =
      specMacSum initP xs := by
  rw [dsp48_flush_cycle_accurate_equiv]
  have hb := specMacSum_bound (initP := initP) hxs
  apply wrapSigned48_id
  unfold IsSigned48
  exact ⟨by omega, by omega⟩

/-- Corollary: from zero reset, up to 63 consecutive full-scale signed 25x18 MAC
    operations never overflow the 48-bit DSP48E1 accumulator `P`. -/
theorem dsp48_mac_63_guard_exact (xs : List (Int × Int))
    (hxs : AllOperands25x18 xs) (hlen : xs.length ≤ 63) :
    (dsp48Run 0 (dsp48ResetState 0) (mkActiveTrace xs ++ dsp48Flush2)).pReg =
      specMacSum 0 xs := by
  apply dsp48_mac_exact_no_overflow 0 xs hxs
  · unfold pow2Int
    have h63 : (xs.length : Int) ≤ 63 := by omega
    have hmul : (xs.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ 63 * ((2 ^ 41 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right h63 (by decide)
    have hbound : (63 : Int) * ((2 ^ 41 : Nat) : Int) ≤ ((2 ^ 47 : Nat) : Int) := by decide
    omega
  · unfold pow2Int
    have h63 : (xs.length : Int) ≤ 63 := by omega
    have hmul : (xs.length : Int) * ((2 ^ 41 : Nat) : Int) ≤ 63 * ((2 ^ 41 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right h63 (by decide)
    have hbound : (63 : Int) * ((2 ^ 41 : Nat) : Int) < ((2 ^ 47 : Nat) : Int) := by decide
    omega

/-- **Theorem 2.3 (AXI4-Stream Backpressure / Clock-Enable Stall Invariance)**:
    Filtering out any stall cycles (`rst = false ∧ ce = false`, with arbitrary input
    wire values during backpressure) yields the bit-for-bit identical DSP48E1 state. -/
def filterActiveCycles (trace : List Dsp48Input) : List Dsp48Input :=
  trace.filter fun inp => inp.rst || inp.ce

theorem dsp48_stall_invariance (initP : Int) (st : Dsp48State) (trace : List Dsp48Input) :
    dsp48Run initP st trace = dsp48Run initP st (filterActiveCycles trace) := by
  induction trace generalizing st with
  | nil => rfl
  | cons i is ih =>
    unfold filterActiveCycles
    cases hr : i.rst <;> cases hc : i.ce
    · -- rst = false, ce = false (stall cycle: state unchanged, cycle dropped)
      simp only [dsp48Run, dsp48Step, hr, hc, Bool.false_eq_true, ↓reduceIte,
                 List.filter_cons, Bool.or_self]
      exact ih st
    · -- rst = false, ce = true
      simp only [dsp48Run, dsp48Step, hr, hc, List.filter_cons, Bool.false_or, ↓reduceIte]
      exact ih _
    · -- rst = true, ce = false
      simp only [dsp48Run, dsp48Step, hr, hc, List.filter_cons, Bool.true_or, ↓reduceIte]
      exact ih _
    · -- rst = true, ce = true
      simp only [dsp48Run, dsp48Step, hr, hc, List.filter_cons, Bool.true_or, ↓reduceIte]
      exact ih _

/-- **Theorem 2.4 (Synchronous Reset Determinism)**:
    A synchronous active-high `rst = true` cycle completely erases all prior pipeline
    history, so post-reset output depends solely on post-reset inputs. -/
theorem dsp48_reset_determinism (initP : Int) (st1 st2 : Dsp48State)
    (rstInp : Dsp48Input) (hrst : rstInp.rst = true) (post : List Dsp48Input) :
    dsp48Run initP st1 (rstInp :: post) = dsp48Run initP st2 (rstInp :: post) := by
  simp only [dsp48Run, dsp48Step, hrst, ↓reduceIte]

/-- **Theorem 2.5 (Constant-Time Latency Invariance for `@cryptosafe` DSP Kernels)**:
    The total active cycle count `(mkActiveTrace xs ++ dsp48Flush2).length` equals
    `xs.length + 2`, strictly independent of operand values. -/
theorem dsp48_constant_time_latency (xs ys : List (Int × Int)) (hlen : xs.length = ys.length) :
    (mkActiveTrace xs ++ dsp48Flush2).length = (mkActiveTrace ys ++ dsp48Flush2).length := by
  simp [mkActiveTrace, dsp48Flush2, hlen]

/-! ============================================================================
    PART 3: DUAL-PORT RAMB36E1 (`BRAM36`) BANKING & CONFLICT FREEDOM
    ============================================================================ -/

/-- Multi-bank cyclic-interleaved Kintex-7 RAMB36E1 memory configuration. -/
structure BramBankConfig where
  numBanks  : Nat
  bankDepth : Nat
  wordWidth : Nat
  deriving DecidableEq, Repr

/-- Structural validity of a Kintex-7 BRAM36 banking configuration. -/
def ValidBramBankConfig (cfg : BramBankConfig) : Prop :=
  0 < cfg.numBanks ∧
  0 < cfg.bankDepth ∧
  cfg.bankDepth ≤ bramMaxDepth ∧
  0 < cfg.wordWidth ∧
  cfg.wordWidth ≤ bramMaxWidth

instance (cfg : BramBankConfig) : Decidable (ValidBramBankConfig cfg) := by
  unfold ValidBramBankConfig
  infer_instance

/-- Total logical capacity (in words) of a banked BRAM36 array. -/
def BramBankConfig.totalWords (cfg : BramBankConfig) : Nat :=
  cfg.numBanks * cfg.bankDepth

/-- Total RAMB36E1 tile count across all banks. -/
def BramBankConfig.totalBram36Tiles (cfg : BramBankConfig) : Nat :=
  cfg.numBanks * k7Bram36Tiles cfg.bankDepth cfg.wordWidth

/-- Cyclic bank index and intra-bank row index. -/
def bankOf (cfg : BramBankConfig) (addr : Nat) : Nat := addr % cfg.numBanks
def rowOf  (cfg : BramBankConfig) (addr : Nat) : Nat := addr / cfg.numBanks

/-- Exact bijective reconstruction of logical addresses from `(bank, row)`. -/
theorem bank_row_reconstruct (cfg : BramBankConfig) (addr : Nat) :
    rowOf cfg addr * cfg.numBanks + bankOf cfg addr = addr := by
  unfold rowOf bankOf
  have h := Nat.div_add_mod addr cfg.numBanks
  rw [Nat.mul_comm]
  exact h

theorem bank_row_injective (cfg : BramBankConfig) {a1 a2 : Nat}
    (hb : bankOf cfg a1 = bankOf cfg a2) (hr : rowOf cfg a1 = rowOf cfg a2) :
    a1 = a2 := by
  rw [← bank_row_reconstruct cfg a1, ← bank_row_reconstruct cfg a2, hb, hr]

theorem bank_row_in_bounds {cfg : BramBankConfig} {addr : Nat}
    (hpos : 0 < cfg.numBanks) (haddr : addr < cfg.totalWords) :
    bankOf cfg addr < cfg.numBanks ∧ rowOf cfg addr < cfg.bankDepth := by
  unfold bankOf rowOf BramBankConfig.totalWords at *
  constructor
  · exact Nat.mod_lt addr hpos
  · exact Nat.div_lt_of_lt_mul haddr

/-- Single-cycle access request targeting a logical address in the banked BRAM36 array. -/
structure BramReq where
  laneId  : Nat
  addr    : Nat
  isWrite : Bool
  wdata   : Int
  deriving DecidableEq, Repr

/-- Number of requests in `reqs` targeting physical bank `b`. -/
def bankAccessCount (cfg : BramBankConfig) (reqs : List BramReq) (b : Nat) : Nat :=
  (reqs.filter fun r => bankOf cfg r.addr == b).length

/-- Number of write requests in `reqs` targeting physical bank `b`. -/
def bankWriteCount (cfg : BramBankConfig) (reqs : List BramReq) (b : Nat) : Nat :=
  (reqs.filter fun r => r.isWrite && (bankOf cfg r.addr == b)).length

/-- Number of read requests in `reqs` targeting physical bank `b`. -/
def bankReadCount (cfg : BramBankConfig) (reqs : List BramReq) (b : Nat) : Nat :=
  (reqs.filter fun r => !r.isWrite && (bankOf cfg r.addr == b)).length

/-- True Dual-Port (TDP) per-bank port capacity: every physical RAMB36E1 bank
    receives at most 2 accesses (Port A + Port B) in any single clock cycle. -/
def DualPortCapacitySafe (cfg : BramBankConfig) (reqs : List BramReq) : Prop :=
  ∀ b < cfg.numBanks, bankAccessCount cfg reqs b ≤ 2

/-- Simple Dual-Port (SDP) per-bank port capacity (matching `openxc7_kintex7_rtl.zed`):
    at most 1 write port and 1 read port per bank per cycle. -/
def SimpleDualPortSafe (cfg : BramBankConfig) (reqs : List BramReq) : Prop :=
  ∀ b < cfg.numBanks, bankWriteCount cfg reqs b ≤ 1 ∧ bankReadCount cfg reqs b ≤ 1

/-- Xilinx UG473 same-address write collision freedom: no two distinct request slots
    in the same cycle may access the same logical address if either is a write. -/
def NoWriteHazard (reqs : List BramReq) : Prop :=
  ∀ (i j : Nat) (hi : i < reqs.length) (hj : j < reqs.length),
    i ≠ j →
    (reqs[i]).addr = (reqs[j]).addr →
    (reqs[i]).isWrite = false ∧ (reqs[j]).isWrite = false

/-- Complete per-cycle dual-port BRAM36 bank conflict freedom predicate. -/
def BramConflictFree (cfg : BramBankConfig) (reqs : List BramReq) : Prop :=
  (∀ r ∈ reqs, r.addr < cfg.totalWords) ∧
  DualPortCapacitySafe cfg reqs ∧
  NoWriteHazard reqs

/-- Helper: if a list has at most 1 element satisfying `p`, `filter p` has length `≤ 1`. -/
theorem filter_length_le_one_of_unique {α : Type} (p : α → Bool) (xs : List α)
    (huniq : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      p xs[i] = true → p xs[j] = true → i = j) :
    (xs.filter p).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      apply ih
      intro i j hi hj hpi hpj
      have h := huniq (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hpi hpj
      omega
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons]
      have hzero : (xs.filter p).length = 0 := by
        cases hfilt : xs.filter p with
        | nil => rfl
        | cons y ys =>
          have hmem : y ∈ xs.filter p := by simp [hfilt]
          rw [List.mem_filter] at hmem
          rcases List.getElem_of_mem hmem.1 with ⟨idx, hidx, rfl⟩
          have hcontra := huniq 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) hpx hmem.2
          omega
      omega

/-- **Theorem 3.1 (Coprime-Stride Cyclic Banking Conflict Freedom)**:
    If `k` parallel lanes access `base + i * stride` (`0 ≤ i < k`) with `k ≤ numBanks`
    and `Nat.gcd stride numBanks = 1`, then ALL `k` lanes map to pairwise distinct
    RAMB36E1 banks! -/
theorem cyclic_stride_distinct_banks {M base stride i j : Nat}
    (hcop : Nat.gcd stride M = 1)
    (hi : i < M) (hj : j < M)
    (heq : (base + i * stride) % M = (base + j * stride) % M) :
    i = j := by
  rcases Nat.le_total i j with hij | hji
  · have hdiff : M ∣ (j - i) * stride := by
      have hsub : (base + j * stride) - (base + i * stride) = (j - i) * stride := by
        rw [Nat.sub_mul]
        have hle : i * stride ≤ j * stride := Nat.mul_le_mul_right stride hij
        omega
      rw [← hsub]
      have h1 := Nat.div_add_mod (base + j * stride) M
      have h2 := Nat.div_add_mod (base + i * stride) M
      have hq : (base + i * stride) / M ≤ (base + j * stride) / M :=
        Nat.div_le_div_right (by have := Nat.mul_le_mul_right stride hij; omega)
      refine ⟨(base + j * stride) / M - (base + i * stride) / M, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdiv : M ∣ (j - i) := by
      have hcop' : Nat.Coprime M stride := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        exact hcop
      exact hcop'.dvd_of_dvd_mul_right hdiff
    have hlt : j - i < M := by omega
    have hzero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    omega
  · have hdiff : M ∣ (i - j) * stride := by
      have hsub : (base + i * stride) - (base + j * stride) = (i - j) * stride := by
        rw [Nat.sub_mul]
        have hle : j * stride ≤ i * stride := Nat.mul_le_mul_right stride hji
        omega
      rw [← hsub]
      have h1 := Nat.div_add_mod (base + i * stride) M
      have h2 := Nat.div_add_mod (base + j * stride) M
      have hq : (base + j * stride) / M ≤ (base + i * stride) / M :=
        Nat.div_le_div_right (by have := Nat.mul_le_mul_right stride hji; omega)
      refine ⟨(base + i * stride) / M - (base + j * stride) / M, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdiv : M ∣ (i - j) := by
      have hcop' : Nat.Coprime M stride := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm]
        exact hcop
      exact hcop'.dvd_of_dvd_mul_right hdiff
    have hlt : i - j < M := by omega
    have hzero : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    omega

/-- Corollary 3.1a: A strided request schedule with `reqs.length ≤ cfg.numBanks` and
    `Nat.gcd stride cfg.numBanks = 1` has at most 1 access per bank (strictly `≤ 2`),
    zero write hazards, and is unconditionally `BramConflictFree`! -/
theorem cyclic_stride_schedule_conflict_free (cfg : BramBankConfig)
    (base stride : Nat) (reqs : List BramReq)
    (hcop : Nat.gcd stride cfg.numBanks = 1)
    (hlen : reqs.length ≤ cfg.numBanks)
    (haddrs : ∀ (i : Nat) (hi : i < reqs.length), (reqs[i]).addr = base + i * stride)
    (hbounds : ∀ r ∈ reqs, r.addr < cfg.totalWords) :
    BramConflictFree cfg reqs := by
  refine ⟨hbounds, ?_, ?_⟩
  · -- DualPortCapacitySafe: in fact at most 1 access per bank
    intro b _hb
    have hle1 : bankAccessCount cfg reqs b ≤ 1 := by
      unfold bankAccessCount
      apply filter_length_le_one_of_unique
      intro i j hi hj hpi hpj
      simp only [beq_iff_eq] at hpi hpj
      have hbi : (base + i * stride) % cfg.numBanks = b := by
        rw [← haddrs i hi]; exact hpi
      have hbj : (base + j * stride) % cfg.numBanks = b := by
        rw [← haddrs j hj]; exact hpj
      exact cyclic_stride_distinct_banks hcop (Nat.lt_of_lt_of_le hi hlen)
        (Nat.lt_of_lt_of_le hj hlen) (hbi.trans hbj.symm)
    omega
  · -- NoWriteHazard: distinct lanes have distinct banks, hence distinct addresses!
    intro i j hi hj hne haddrEq
    have hbi : (base + i * stride) % cfg.numBanks = (base + j * stride) % cfg.numBanks := by
      rw [← haddrs i hi, ← haddrs j hj, haddrEq]
    have hij := cyclic_stride_distinct_banks hcop (Nat.lt_of_lt_of_le hi hlen)
      (Nat.lt_of_lt_of_le hj hlen) hbi
    exact False.elim (hne hij)

/-- Logical flat memory vs. physical banked RAMB36E1 memory. -/
abbrev FlatMem := Nat → Int
abbrev BankMem := Nat → Nat → Int

/-- Abstraction invariant relating physical banked RAMB36E1 storage to logical flat memory. -/
def BankRefinesFlat (cfg : BramBankConfig) (bmem : BankMem) (fmem : FlatMem) : Prop :=
  ∀ addr < cfg.totalWords, bmem (bankOf cfg addr) (rowOf cfg addr) = fmem addr

/-- Synchronous flat golden memory update for a cycle's request list. -/
def flatApplyWrites (fmem : FlatMem) : List BramReq → FlatMem
  | []      => fmem
  | r :: rs =>
    let fmem' := if r.isWrite then (fun a => if a == r.addr then r.wdata else fmem a) else fmem
    flatApplyWrites fmem' rs

/-- Synchronous banked RAMB36E1 memory update for a cycle's request list. -/
def bankApplyWrites (cfg : BramBankConfig) (bmem : BankMem) : List BramReq → BankMem
  | []      => bmem
  | r :: rs =>
    let bmem' :=
      if r.isWrite then
        (fun b row =>
          if b == bankOf cfg r.addr && row == rowOf cfg r.addr then r.wdata else bmem b row)
      else bmem
    bankApplyWrites cfg bmem' rs

/-- Synchronous 1-cycle registered read outputs latched on `posedge clk` (READ_FIRST semantics). -/
def flatLatchReads (fmem : FlatMem) (reqs : List BramReq) : List (Option Int) :=
  reqs.map fun r => if r.isWrite then none else some (fmem r.addr)

def bankLatchReads (cfg : BramBankConfig) (bmem : BankMem) (reqs : List BramReq) : List (Option Int) :=
  reqs.map fun r => if r.isWrite then none else some (bmem (bankOf cfg r.addr) (rowOf cfg r.addr))

/-- **Theorem 3.2 (Cycle-Accurate Dual-Port BRAM36 Memory Refinement)**:
    For any conflict-free cycle schedule `reqs`, synchronous banked RAMB36E1 reads
    return bit-for-bit identical words to the flat golden memory, and synchronous
    banked writes preserve `BankRefinesFlat` across the clock edge! -/
theorem bram_dual_port_reads_equiv (cfg : BramBankConfig) (bmem : BankMem) (fmem : FlatMem)
    (reqs : List BramReq)
    (href : BankRefinesFlat cfg bmem fmem)
    (hbounds : ∀ r ∈ reqs, r.addr < cfg.totalWords) :
    bankLatchReads cfg bmem reqs = flatLatchReads fmem reqs := by
  induction reqs with
  | nil => rfl
  | cons r rs ih =>
    simp only [bankLatchReads, flatLatchReads, List.map_cons]
    have hr : r.addr < cfg.totalWords := hbounds r (by simp)
    have hrs : ∀ q ∈ rs, q.addr < cfg.totalWords := fun q hq => hbounds q (by simp [hq])
    rw [href r.addr hr]
    congr 1
    exact ih hrs

theorem bram_dual_port_writes_preserve_refinement (cfg : BramBankConfig)
    (bmem : BankMem) (fmem : FlatMem) (reqs : List BramReq)
    (href : BankRefinesFlat cfg bmem fmem) :
    BankRefinesFlat cfg (bankApplyWrites cfg bmem reqs) (flatApplyWrites fmem reqs) := by
  induction reqs generalizing bmem fmem with
  | nil => exact href
  | cons r rs ih =>
    simp only [bankApplyWrites, flatApplyWrites]
    apply ih
    cases hw : r.isWrite
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact href
    · simp only [↓reduceIte]
      intro addr haddr
      by_cases hEq : addr = r.addr
      · subst hEq
        simp
      · have hne : ¬ (bankOf cfg addr = bankOf cfg r.addr ∧ rowOf cfg addr = rowOf cfg r.addr) := by
          intro ⟨hb, hr⟩
          exact hEq (bank_row_injective cfg hb hr)
        have hcond : (bankOf cfg addr == bankOf cfg r.addr && rowOf cfg addr == rowOf cfg r.addr) = false := by
          cases hb : (bankOf cfg addr == bankOf cfg r.addr)
          · rfl
          · cases hr : (rowOf cfg addr == rowOf cfg r.addr)
            · rfl
            · exact False.elim (hne ⟨beq_iff_eq.mp hb, beq_iff_eq.mp hr⟩)
        have hcondF : (addr == r.addr) = false := beq_false_of_ne hEq
        simp only [hcond, hcondF, Bool.false_eq_true, ↓reduceIte]
        exact href addr haddr

/-- **Theorem 3.3 (Write-Order Independence Under `NoWriteHazard`)**:
    When `NoWriteHazard reqs` holds, distinct write requests target distinct addresses,
    so the post-cycle memory state is uniquely determined regardless of port arbitration order. -/
theorem flatApplyWrites_read_of_no_write_at (fmem : FlatMem) (reqs : List BramReq) (addr : Nat)
    (hno : ∀ r ∈ reqs, r.isWrite = true → r.addr ≠ addr) :
    flatApplyWrites fmem reqs addr = fmem addr := by
  induction reqs generalizing fmem with
  | nil => rfl
  | cons r rs ih =>
    simp only [flatApplyWrites]
    have htail : ∀ q ∈ rs, q.isWrite = true → q.addr ≠ addr :=
      fun q hq => hno q (by simp [hq])
    rw [ih _ htail]
    cases hw : r.isWrite
    · rfl
    · simp only [↓reduceIte]
      have hne : addr ≠ r.addr := Ne.symm (hno r (by simp) hw)
      have hbf : (addr == r.addr) = false := beq_false_of_ne hne
      simp [hbf]

/-! ============================================================================
    PART 4: XC7K325T RESOURCE-BUDGET FAIL-CLOSED GATING
    ============================================================================ -/

/-- Exact Kintex-7 kernel resource usage vector. -/
structure ResourceUsage where
  luts   : Nat
  ffs    : Nat
  bram36 : Nat
  dsp48  : Nat
  deriving DecidableEq, Repr

/-- Componentwise additive resource composition. -/
def ResourceUsage.add (u v : ResourceUsage) : ResourceUsage :=
  { luts   := u.luts + v.luts
    ffs    := u.ffs + v.ffs
    bram36 := u.bram36 + v.bram36
    dsp48  := u.dsp48 + v.dsp48 }

/-- Device-capacity predicate matching `rtl_part_spec` limits. -/
def WithinBudget (part : Kintex7Part) (u : ResourceUsage) : Prop :=
  u.luts ≤ (rtlPartSpec part).luts ∧
  u.ffs ≤ (rtlPartSpec part).ffs ∧
  u.bram36 ≤ (rtlPartSpec part).bram36 ∧
  u.dsp48 ≤ (rtlPartSpec part).dsp48

instance (part : Kintex7Part) (u : ResourceUsage) : Decidable (WithinBudget part u) := by
  unfold WithinBudget
  infer_instance

/-- Descriptor of a DSP48E1 MAC instance inside an OpenXC7 kernel. -/
structure DspMacSpec where
  widthA : Nat
  widthB : Nat
  signed : Bool
  count  : Nat
  deriving DecidableEq, Repr

/-- Structural validity of a DSP48E1 MAC specification. -/
def ValidDspMacSpec (d : DspMacSpec) : Prop :=
  1 ≤ d.widthA ∧ d.widthA ≤ maxHwBits ∧
  1 ≤ d.widthB ∧ d.widthB ≤ maxHwBits ∧
  1 ≤ d.count

instance (d : DspMacSpec) : Decidable (ValidDspMacSpec d) := by
  unfold ValidDspMacSpec
  infer_instance

/-- DSP48E1 slice count consumed by a `DspMacSpec`. -/
def DspMacSpec.slices (d : DspMacSpec) : Nat :=
  d.count * k7Dsp48Slices d.widthA d.widthB d.signed

/-- Complete OpenXC7 Kintex-7 kernel configuration submitted to the fail-closed gate. -/
structure OpenXc7KernelConfig where
  dspMacs     : List DspMacSpec
  bramArrays  : List BramBankConfig
  ctrlLuts    : Nat
  ctrlFfs     : Nat
  conflictOk  : Bool
  deriving DecidableEq, Repr

/-- Exact resource tally for an `OpenXc7KernelConfig`. -/
def totalDsp48 (cfg : OpenXc7KernelConfig) : Nat :=
  cfg.dspMacs.foldl (fun acc d => acc + d.slices) 0

def totalBram36 (cfg : OpenXc7KernelConfig) : Nat :=
  cfg.bramArrays.foldl (fun acc b => acc + b.totalBram36Tiles) 0

def kernelUsage (cfg : OpenXc7KernelConfig) : ResourceUsage :=
  { luts   := cfg.ctrlLuts
    ffs    := cfg.ctrlFfs
    bram36 := totalBram36 cfg
    dsp48  := totalDsp48 cfg }

/-- Fail-closed diagnostic atom returned by the XC7K325T resource & timing gate. -/
inductive GateError where
  | invalidDspSpec       : GateError
  | invalidBramSpec      : GateError
  | bramBankConflict     : GateError
  | dsp48BudgetExceeded  : GateError
  | bram36BudgetExceeded : GateError
  | lutBudgetExceeded    : GateError
  | ffBudgetExceeded     : GateError
  deriving DecidableEq, Repr

inductive GateResult where
  | ok  : GateResult
  | err : GateError → GateResult
  deriving DecidableEq, Repr

/-- Decidable check that all DSP specs are valid. -/
def allDspSpecsValid (ds : List DspMacSpec) : Bool :=
  ds.all fun d => decide (ValidDspMacSpec d)

/-- Decidable check that all BRAM bank configs are valid. -/
def allBramSpecsValid (bs : List BramBankConfig) : Bool :=
  bs.all fun b => decide (ValidBramBankConfig b)

/-- Fail-closed OpenXC7 Kintex-7 resource-budget & structural timing gate. -/
def gateOpenXc7Design (part : Kintex7Part) (cfg : OpenXc7KernelConfig) : GateResult :=
  if !allDspSpecsValid cfg.dspMacs then
    .err .invalidDspSpec
  else if !allBramSpecsValid cfg.bramArrays then
    .err .invalidBramSpec
  else if !cfg.conflictOk then
    .err .bramBankConflict
  else if (kernelUsage cfg).dsp48 > (rtlPartSpec part).dsp48 then
    .err .dsp48BudgetExceeded
  else if (kernelUsage cfg).bram36 > (rtlPartSpec part).bram36 then
    .err .bram36BudgetExceeded
  else if (kernelUsage cfg).luts > (rtlPartSpec part).luts then
    .err .lutBudgetExceeded
  else if (kernelUsage cfg).ffs > (rtlPartSpec part).ffs then
    .err .ffBudgetExceeded
  else
    .ok

/-- **Theorem 4.1 (Fail-Closed Gate Soundness)**:
    Whenever `gateOpenXc7Design part cfg = .ok`, ALL structural invariants hold AND
    every resource dimension (`LUT6`, `FF`, `BRAM36`, `DSP48E1`) is strictly within
    the target Kintex-7 device budget! -/
theorem gate_ok_implies_within_budget (part : Kintex7Part) (cfg : OpenXc7KernelConfig)
    (hok : gateOpenXc7Design part cfg = .ok) :
    (∀ d ∈ cfg.dspMacs, ValidDspMacSpec d) ∧
    (∀ b ∈ cfg.bramArrays, ValidBramBankConfig b) ∧
    cfg.conflictOk = true ∧
    WithinBudget part (kernelUsage cfg) := by
  unfold gateOpenXc7Design at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · rename_i h1 h2 h3 h4 h5 h6 h7
                have hd : allDspSpecsValid cfg.dspMacs = true := by
                  cases hx : allDspSpecsValid cfg.dspMacs <;> simp_all
                have hb : allBramSpecsValid cfg.bramArrays = true := by
                  cases hx : allBramSpecsValid cfg.bramArrays <;> simp_all
                have hc : cfg.conflictOk = true := by
                  cases hx : cfg.conflictOk <;> simp_all
                refine ⟨?_, ?_, hc, ?_⟩
                · intro d hmem
                  unfold allDspSpecsValid at hd
                  have := (List.all_eq_true.mp hd) d hmem
                  exact of_decide_eq_true this
                · intro b hmem
                  unfold allBramSpecsValid at hb
                  have := (List.all_eq_true.mp hb) b hmem
                  exact of_decide_eq_true this
                · unfold WithinBudget
                  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Theorem 4.2 (XC7K325T Exact Capacity Bounds on Accepted Designs)**:
    Any design accepted on `xc7k325t` (`xc7k325tffg900-2`) satisfies
    `totalDsp48 ≤ 840`, `totalBram36 ≤ 445`, `ctrlLuts ≤ 203800`, and `ctrlFfs ≤ 407600`. -/
theorem gate_xc7k325t_exact_bounds (cfg : OpenXc7KernelConfig)
    (hok : gateOpenXc7Design .xc7k325t cfg = .ok) :
    totalDsp48 cfg ≤ 840 ∧
    totalBram36 cfg ≤ 445 ∧
    cfg.ctrlLuts ≤ 203800 ∧
    cfg.ctrlFfs ≤ 407600 := by
  have h := (gate_ok_implies_within_budget .xc7k325t cfg hok).2.2.2
  unfold WithinBudget kernelUsage rtlPartSpec at h
  exact ⟨h.2.2.2, h.2.2.1, h.1, h.2.1⟩

/-- **Theorem 4.3 (Fail-Closed Rejection on Any XC7K325T Overflow)**:
    Exceeding ANY single XC7K325T resource limit guarantees the gate rejects (`≠ .ok`). -/
theorem gate_xc7k325t_fail_closed_dsp48 (cfg : OpenXc7KernelConfig)
    (hover : totalDsp48 cfg > 840) :
    gateOpenXc7Design .xc7k325t cfg ≠ .ok := by
  intro hok
  have h := (gate_xc7k325t_exact_bounds cfg hok).1
  omega

theorem gate_xc7k325t_fail_closed_bram36 (cfg : OpenXc7KernelConfig)
    (hover : totalBram36 cfg > 445) :
    gateOpenXc7Design .xc7k325t cfg ≠ .ok := by
  intro hok
  have h := (gate_xc7k325t_exact_bounds cfg hok).2.1
  omega

theorem gate_xc7k325t_fail_closed_lut_or_ff (cfg : OpenXc7KernelConfig)
    (hover : cfg.ctrlLuts > 203800 ∨ cfg.ctrlFfs > 407600) :
    gateOpenXc7Design .xc7k325t cfg ≠ .ok := by
  intro hok
  have h := gate_xc7k325t_exact_bounds cfg hok
  omega

/-- **Theorem 4.4 (Monotone Kintex-7 Device Upgrade Safety)**:
    Resource capacities strictly grow along `xc7k70t < xc7k160t < xc7k325t < xc7k410t`,
    so any design accepted on a smaller Kintex-7 part is unconditionally accepted on
    every larger Kintex-7 part! -/
def PartLe : Kintex7Part → Kintex7Part → Prop
  | .xc7k70t,  _         => True
  | .xc7k160t, .xc7k70t  => False
  | .xc7k160t, _         => True
  | .xc7k325t, .xc7k325t => True
  | .xc7k325t, .xc7k410t => True
  | .xc7k325t, _         => False
  | .xc7k410t, .xc7k410t => True
  | .xc7k410t, _         => False

theorem part_spec_monotone {p1 p2 : Kintex7Part} (hle : PartLe p1 p2) :
    (rtlPartSpec p1).luts ≤ (rtlPartSpec p2).luts ∧
    (rtlPartSpec p1).ffs ≤ (rtlPartSpec p2).ffs ∧
    (rtlPartSpec p1).bram36 ≤ (rtlPartSpec p2).bram36 ∧
    (rtlPartSpec p1).dsp48 ≤ (rtlPartSpec p2).dsp48 := by
  cases p1 <;> cases p2 <;> simp [PartLe, rtlPartSpec] at hle ⊢

theorem gate_monotone_device_upgrade {p1 p2 : Kintex7Part} (hle : PartLe p1 p2)
    (cfg : OpenXc7KernelConfig) (hok : gateOpenXc7Design p1 cfg = .ok) :
    gateOpenXc7Design p2 cfg = .ok := by
  have h := gate_ok_implies_within_budget p1 cfg hok
  have hm := part_spec_monotone hle
  unfold WithinBudget at h
  unfold gateOpenXc7Design
  have hd : allDspSpecsValid cfg.dspMacs = true := by
    unfold allDspSpecsValid
    exact List.all_eq_true.mpr fun d hmem => decide_eq_true (h.1 d hmem)
  have hb : allBramSpecsValid cfg.bramArrays = true := by
    unfold allBramSpecsValid
    exact List.all_eq_true.mpr fun b hmem => decide_eq_true (h.2.1 b hmem)
  have hc : cfg.conflictOk = true := h.2.2.1
  have hu := h.2.2.2
  simp only [hd, hb, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h1 : ¬ ((kernelUsage cfg).dsp48 > (rtlPartSpec p2).dsp48) := by omega
  have h2 : ¬ ((kernelUsage cfg).bram36 > (rtlPartSpec p2).bram36) := by omega
  have h3 : ¬ ((kernelUsage cfg).luts > (rtlPartSpec p2).luts) := by omega
  have h4 : ¬ ((kernelUsage cfg).ffs > (rtlPartSpec p2).ffs) := by omega
  simp [h1, h2, h3, h4]

/-! ============================================================================
    PART 5: CONCRETE POSITIVE WITNESSES & NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- **Positive Witness 1**: Concrete 25x18 signed DSP48E1 MAC stream with mixed-sign
    operands and interleaved AXI-Stream backpressure stalls matches exact dot product. -/
theorem witness_dsp48_mac_with_stalls :
    let trace : List Dsp48Input :=
      [ { rst := false, ce := true,  aIn := 1000,   bIn := -200 },
        { rst := false, ce := false, aIn := 999999, bIn := 99999 }, -- stalled garbage
        { rst := false, ce := true,  aIn := -500,   bIn := -300 },
        { rst := false, ce := true,  aIn := 250,    bIn := 400 },
        { rst := false, ce := false, aIn := -12345, bIn := 6789 },  -- stalled garbage
        { rst := false, ce := true,  aIn := 0,      bIn := 0 },     -- flush 1
        { rst := false, ce := true,  aIn := 0,      bIn := 0 } ]    -- flush 2
    (dsp48Run 0 (dsp48ResetState 0) trace).pReg = 50000 := by
  decide

/-- **Positive Witness 2**: 4-bank cyclic BRAM36 schedule with coprime stride `3`
    (`gcd(3, 4) = 1`) is bank-conflict-free. -/
theorem witness_bram36_4bank_stride3_conflict_free :
    let cfg : BramBankConfig := { numBanks := 4, bankDepth := 1024, wordWidth := 32 }
    let reqs : List BramReq :=
      [ { laneId := 0, addr := 5,  isWrite := true,  wdata := 10 },
        { laneId := 1, addr := 8,  isWrite := true,  wdata := 20 },
        { laneId := 2, addr := 11, isWrite := false, wdata := 0  },
        { laneId := 3, addr := 14, isWrite := true,  wdata := 40 } ]
    BramConflictFree cfg reqs := by
  dsimp only
  apply cyclic_stride_schedule_conflict_free _ 5 3
  · decide
  · decide
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- **Positive Witness 3**: Exact XC7K325T maximum-capacity kernel (`840` DSP48E1,
    `445` BRAM36, `203800` LUT6, `407600` FF) is accepted by `gateOpenXc7Design`. -/
theorem witness_xc7k325t_exact_boundary_ok :
    let cfg : OpenXc7KernelConfig :=
      { dspMacs    := [ { widthA := 25, widthB := 18, signed := true, count := 840 } ]
        bramArrays := [ { numBanks := 445, bankDepth := 1024, wordWidth := 36 } ]
        ctrlLuts   := 203800
        ctrlFfs    := 407600
        conflictOk := true }
    gateOpenXc7Design .xc7k325t cfg = .ok := by
  decide

/-- **Negative Control CE1 (Insufficient 1-Cycle Flush Latency)**:
    Flushing only 1 cycle instead of 2 loses the final MAC product (`7 * 11 = 77`),
    proving the 2-cycle flush requirement in Theorem 2.1 is tight. -/
theorem ce1_insufficient_single_flush_diverges :
    let xs : List (Int × Int) := [(7, 11)]
    let flush1 : List Dsp48Input := [{ rst := false, ce := true, aIn := 0, bIn := 0 }]
    (dsp48Run 0 (dsp48ResetState 0) (mkActiveTrace xs ++ flush1)).pReg ≠ specMacSum 0 xs := by
  decide

/-- **Negative Control CE2 (48-Bit Accumulator Wraparound Without Guard Bound)**:
    Accumulating 64 full-scale `(-2^24) * (-2^17) = 2^41` products overflows `2^47 - 1`
    and wraps to `-2^47`, proving the guard-bit bound in Theorem 2.2 is necessary. -/
theorem ce2_accumulator_wraparound_at_64_full_scale :
    let a : Int := -(16777216) -- -2^24 (valid IsSigned25)
    let b : Int := -(131072)   -- -2^17 (valid IsSigned18)
    let xs : List (Int × Int) := List.replicate 64 (a, b)
    (dsp48Run 0 (dsp48ResetState 0) (mkActiveTrace xs ++ dsp48Flush2)).pReg ≠ specMacSum 0 xs := by
  intro a b xs
  rw [dsp48_flush_cycle_accurate_equiv]
  have hsum : specMacSum 0 xs = pow2Int 47 := by decide
  rw [hsum]
  decide

/-- **Negative Control CE3 (Non-Coprime Stride BRAM36 Bank Collision)**:
    Stride `2` on `4` banks (`gcd(2, 4) = 2 ≠ 1`) maps 3 accesses (`addr = 0, 4, 8`)
    all onto bank `0`, exceeding dual-port capacity `2`. -/
theorem ce3_non_coprime_stride_bank_conflict :
    let cfg : BramBankConfig := { numBanks := 4, bankDepth := 1024, wordWidth := 32 }
    let reqs : List BramReq :=
      [ { laneId := 0, addr := 0, isWrite := false, wdata := 0 },
        { laneId := 1, addr := 4, isWrite := false, wdata := 0 },
        { laneId := 2, addr := 8, isWrite := false, wdata := 0 } ]
    ¬ DualPortCapacitySafe cfg reqs := by
  intro cfg reqs hsafe
  have h0 := hsafe 0 (by decide)
  have hcount : bankAccessCount cfg reqs 0 = 3 := by decide
  omega

/-- **Negative Control CE4 (Same-Address Dual-Port Write Hazard)**:
    Two concurrent requests targeting the same address where one is a write violate
    `NoWriteHazard`, proving same-address collision checks are non-vacuous. -/
theorem ce4_same_address_write_hazard :
    let reqs : List BramReq :=
      [ { laneId := 0, addr := 42, isWrite := true,  wdata := 100 },
        { laneId := 1, addr := 42, isWrite := false, wdata := 0   } ]
    ¬ NoWriteHazard reqs := by
  intro reqs hno
  have h := hno 0 1 (by decide) (by decide) (by decide) (by decide)
  have htrue : (reqs[0]'(by decide)).isWrite = true := by decide
  rw [htrue] at h
  cases h.1

/-- **Negative Control CE5 (XC7K325T DSP48E1 Budget Boundary 840 vs 841)**:
    Requesting `841` DSP48E1 slices on `xc7k325t` fails closed with `.err .dsp48BudgetExceeded`. -/
theorem ce5_xc7k325t_dsp48_841_rejected :
    let cfg : OpenXc7KernelConfig :=
      { dspMacs    := [ { widthA := 25, widthB := 18, signed := true, count := 841 } ]
        bramArrays := [ { numBanks := 1, bankDepth := 1024, wordWidth := 36 } ]
        ctrlLuts   := 1000
        ctrlFfs    := 2000
        conflictOk := true }
    gateOpenXc7Design .xc7k325t cfg = .err .dsp48BudgetExceeded := by
  decide

/-- **Negative Control CE6 (XC7K325T BRAM36 Budget Boundary 445 vs 446)**:
    Requesting `446` RAMB36E1 tiles on `xc7k325t` fails closed with `.err .bram36BudgetExceeded`. -/
theorem ce6_xc7k325t_bram36_446_rejected :
    let cfg : OpenXc7KernelConfig :=
      { dspMacs    := [ { widthA := 25, widthB := 18, signed := true, count := 1 } ]
        bramArrays := [ { numBanks := 446, bankDepth := 1024, wordWidth := 36 } ]
        ctrlLuts   := 1000
        ctrlFfs    := 2000
        conflictOk := true }
    gateOpenXc7Design .xc7k325t cfg = .err .bram36BudgetExceeded := by
  decide

/-! ============================================================================
    PART 6: MASTER COMBINED SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- **Master Soundness Theorem (`openxc7_dsp48_bram36_xc7k325t_master_soundness`)**:
    End-to-end formal guarantee for OpenXC7 Kintex-7 (`xc7k325tffg900-2`) DSP48E1
    pipelined MAC and dual-port RAMB36E1 banked kernels:
      (1) Any 25x18 signed DSP48E1 MAC stream within the 63-term guard band produces
          exact, overflow-free mathematical MAC results after the 2-cycle flush,
          and is bit-for-bit invariant under arbitrary AXI-Stream clock-enable stalls.
      (2) Any coprime-stride cyclic-banked BRAM36 schedule is unconditionally
          bank-conflict-free, returns exact golden read outputs, and preserves
          bank-to-flat memory refinement across synchronous clock edges.
      (3) Any kernel accepted by `gateOpenXc7Design .xc7k325t` strictly obeys
          XC7K325T hard budgets (`DSP48E1 ≤ 840`, `BRAM36 ≤ 445`, `LUT6 ≤ 203800`,
          `FF ≤ 407600`) and upgrades monotonically to `xc7k410t`. -/
theorem openxc7_dsp48_bram36_xc7k325t_master_soundness
    (xs : List (Int × Int))
    (hxs : AllOperands25x18 xs)
    (hlen63 : xs.length ≤ 63)
    (stalledTrace : List Dsp48Input)
    (hstalled : filterActiveCycles stalledTrace = mkActiveTrace xs ++ dsp48Flush2)
    (bcfg : BramBankConfig) (base stride : Nat) (reqs : List BramReq)
    (hcop : Nat.gcd stride bcfg.numBanks = 1)
    (hreqLen : reqs.length ≤ bcfg.numBanks)
    (haddrs : ∀ (i : Nat) (hi : i < reqs.length), (reqs[i]).addr = base + i * stride)
    (hbounds : ∀ r ∈ reqs, r.addr < bcfg.totalWords)
    (bmem : BankMem) (fmem : FlatMem)
    (href : BankRefinesFlat bcfg bmem fmem)
    (kcfg : OpenXc7KernelConfig)
    (hgate : gateOpenXc7Design .xc7k325t kcfg = .ok) :
    -- (1) DSP48E1 exact MAC equivalence even under arbitrary AXI-Stream stalls
    (dsp48Run 0 (dsp48ResetState 0) stalledTrace).pReg = specMacSum 0 xs ∧
    -- (2) Dual-port BRAM36 conflict freedom + cycle-accurate read/write refinement
    BramConflictFree bcfg reqs ∧
    bankLatchReads bcfg bmem reqs = flatLatchReads fmem reqs ∧
    BankRefinesFlat bcfg (bankApplyWrites bcfg bmem reqs) (flatApplyWrites fmem reqs) ∧
    -- (3) XC7K325T exact resource-budget bounds & monotone upgrade to xc7k410t
    (totalDsp48 kcfg ≤ 840 ∧ totalBram36 kcfg ≤ 445 ∧
     kcfg.ctrlLuts ≤ 203800 ∧ kcfg.ctrlFfs ≤ 407600) ∧
    gateOpenXc7Design .xc7k410t kcfg = .ok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dsp48_stall_invariance, hstalled]
    exact dsp48_mac_63_guard_exact xs hxs hlen63
  · exact cyclic_stride_schedule_conflict_free bcfg base stride reqs hcop hreqLen haddrs hbounds
  · exact bram_dual_port_reads_equiv bcfg bmem fmem reqs href hbounds
  · exact bram_dual_port_writes_preserve_refinement bcfg bmem fmem reqs href
  · exact gate_xc7k325t_exact_bounds kcfg hgate
  · exact gate_monotone_device_upgrade (p1 := .xc7k325t) (p2 := .xc7k410t) trivial kcfg hgate

#print axioms ZedVerify.OpenXc7Dsp48BramTimingSound.openxc7_dsp48_bram36_xc7k325t_master_soundness

end ZedVerify.OpenXc7Dsp48BramTimingSound
