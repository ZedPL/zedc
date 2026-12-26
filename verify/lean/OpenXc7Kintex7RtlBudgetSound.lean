/-
  Wave w81 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OpenXc7Kintex7RtlBudgetSound.lean

  OpenXC7 / Xilinx Kintex-7 (`xc7k325t` / `xc7k160t`) FPGA RTL Lowering &
  Monotone LUT6 / FF / DSP48E1 / BRAM36 Resource-Budget Soundness.

  CODEBASE ALIGNMENT (actual pure-Zed FPGA & HDL backend modules):
    - `zed/lib/fpga/openxc7_kintex7_types.zed`
        (`Kintex7Part`, `Kintex7DeviceSpec`, exact `rtl_part_spec` capacities for
         `xc7k70t`, `xc7k160t`, `xc7k325t`, `xc7k410t`, `XC7K_LUT6_INPUTS = 6`,
         `XC7K_SLICE_LUTS = 4`, `XC7K_SLICE_FFS = 8`, `XC7K_CARRY4_WIDTH = 4`,
         `RtlErr`)
    - `zed/lib/fpga/openxc7_kintex7_sim.zed`
        (`rtl_comb_topo_order` combinational acyclicity check where sequential
         `FDRE` cells break feedback loops and combinational cycles fail closed
         with `#combinationalLoop`, `rtl_sim_step_clock` simultaneous latch step)
    - `zed/backend/hdl/targets.zed`
        (`HDL_TARGET_FPGA_LUT6 = 1`, `max_depth = 6`, `max_width = 64`,
         `max_fifo = 4096`, `dsp_width = 25`, `supports_f64 = false`,
         `hdl_check_port_kind`, fail-closed `hdl_check_admissible` rejecting
         non-total code, dynamic allocation, unbounded loops, host ports,
         floating-point ops, and width/queue overflows)
    - `zed/backend/hdl/verilog.zed`
        (`hdl_mask_u`, latch-free combinational `assign`, synchronous
         Verilog-2001 `always @(posedge clk)` non-blocking `<=` state transitions)

  FORMALIZED PARTS:
    Part 1: Kintex-7 Architectural Device Specs & Monotone Resource-Budget Algebra
            (`LUT6`, `FF`, `DSP48E1`, `BRAM36`, device hierarchy monotonicity,
            compositionality, ceiling-tile monotonicity).
    Part 2: Fail-Closed Admissibility Gate (`checkLowerAdmissible`) covering
            `--total`, dynamic allocation, unbounded loops, host ports, floats,
            bit-width/queue bounds, `@cryptosafe` constant-time safety, and
            combinational acyclicity (`CombAcyclic`).
    Part 3: Bounded Pure-Zed Generation Loops & Exact Masked Bit-Vector Semantics
            (`CombExpr`, `GenLoopModule`, `genLoopStep`, `runGenLoopCycles`).
    Part 4: Synchronous Verilog-2001 `always @(posedge clk)` RTL State Machine &
            Verified Lowering Compiler (`lowerGenLoopToVerilog`, `verilogStep`,
            `runVerilogCycles`).
    Part 5: Cycle-Accurate Equivalence (Single-Cycle Commutation, Multi-Cycle
            Lockstep Bisimulation, Bounded Loop Equivalence, Reset Determinism,
            and `@cryptosafe` Constant-Time Cycle Invariance).
    Part 6: Verified Resource-Budget Accounting & End-to-End Monotone Budget
            Safety (`lowerGenLoopToVerilog_sound_invariants`,
            `lowered_prefix_and_upgrade_budget_safe`).
    Part 7: Concrete Positive Witnesses & Negative Counterexample / Rejection
            Theorems (CE1–CE8: combinational cycle, dynamic alloc, unbounded loop,
            `@cryptosafe` timing leak, `xc7k160t` DSP48E1 boundary 600 vs 601,
            `xc7k325t` BRAM36 boundary 445 vs 446, blocking `=` corruption,
            host port & float rejection).
    Part 8: Master Combined Soundness Theorem & Zero-Trust Axiom Audit.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true` and `scripts/check_lean_proofs.sh`.
-/

namespace ZedVerify.OpenXc7Kintex7RtlBudgetSound

/-! ============================================================================
    PART 1: KINTEX-7 DEVICE SPECS & MONOTONE RESOURCE-BUDGET ALGEBRA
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

/-- Architectural slice constants from `openxc7_kintex7_types.zed` & `targets.zed`. -/
def xc7kLut6Inputs   : Nat := 6
def xc7kSliceLuts    : Nat := 4
def xc7kSliceFfs     : Nat := 8
def xc7kCarry4Width  : Nat := 4
def xc7kMaxCombDepth : Nat := 6
def xc7kMaxWireBits  : Nat := 64
def xc7kMaxFifoDepth : Nat := 4096
def xc7kDspWidth     : Nat := 25
def xc7kBram36Bits   : Nat := 36864  -- 36 Kbit = 36 * 1024 bits per RAMB36E1

theorem rtlPartSpec_lut_slice_ratio (p : Kintex7Part) :
    (rtlPartSpec p).luts = xc7kSliceLuts * (rtlPartSpec p).slices := by
  cases p <;> decide

theorem rtlPartSpec_ff_slice_ratio (p : Kintex7Part) :
    (rtlPartSpec p).ffs = xc7kSliceFfs * (rtlPartSpec p).slices := by
  cases p <;> decide

theorem rtlPartSpec_ff_eq_two_luts (p : Kintex7Part) :
    (rtlPartSpec p).ffs = 2 * (rtlPartSpec p).luts := by
  cases p <;> decide

/-- Exact resource vector tracking Kintex-7 LUT6, FF (FDRE), DSP48E1, and BRAM36 usage. -/
structure ResourceUsage where
  luts   : Nat
  ffs    : Nat
  dsp48  : Nat
  bram36 : Nat
  deriving DecidableEq, Repr

/-- Zero resource usage (empty netlist). -/
def ResourceUsage.zero : ResourceUsage := ⟨0, 0, 0, 0⟩

/-- Componentwise addition of resource usage vectors. -/
def ResourceUsage.add (a b : ResourceUsage) : ResourceUsage :=
  ⟨a.luts + b.luts, a.ffs + b.ffs, a.dsp48 + b.dsp48, a.bram36 + b.bram36⟩

/-- Componentwise partial order on resource usage vectors. -/
def ResourceUsage.le (a b : ResourceUsage) : Prop :=
  a.luts ≤ b.luts ∧ a.ffs ≤ b.ffs ∧ a.dsp48 ≤ b.dsp48 ∧ a.bram36 ≤ b.bram36

/-- Device resource budget extracted from `rtlPartSpec`. -/
def deviceBudget (p : Kintex7Part) : ResourceUsage :=
  let s := rtlPartSpec p
  ⟨s.luts, s.ffs, s.dsp48, s.bram36⟩

/-- Proposition stating that resource usage `u` fits within Kintex-7 part `p`. -/
def fitsDevice (u : ResourceUsage) (p : Kintex7Part) : Prop :=
  ResourceUsage.le u (deviceBudget p)

/-- Decidable executable check for `fitsDevice`. -/
def fitsDeviceBool (u : ResourceUsage) (p : Kintex7Part) : Bool :=
  let b := deviceBudget p
  u.luts ≤ b.luts && u.ffs ≤ b.ffs && u.dsp48 ≤ b.dsp48 && u.bram36 ≤ b.bram36

theorem fitsDeviceBool_eq_true_iff (u : ResourceUsage) (p : Kintex7Part) :
    fitsDeviceBool u p = true ↔ fitsDevice u p := by
  unfold fitsDeviceBool fitsDevice ResourceUsage.le
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem ResourceUsage.le_refl (a : ResourceUsage) : ResourceUsage.le a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem ResourceUsage.le_trans {a b c : ResourceUsage}
    (hab : ResourceUsage.le a b) (hbc : ResourceUsage.le b c) :
    ResourceUsage.le a c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2 hbc.2.2.2⟩

theorem ResourceUsage.zero_le (a : ResourceUsage) :
    ResourceUsage.le ResourceUsage.zero a :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem ResourceUsage.add_zero (a : ResourceUsage) :
    ResourceUsage.add a ResourceUsage.zero = a := by
  cases a; rfl

theorem ResourceUsage.zero_add (a : ResourceUsage) :
    ResourceUsage.add ResourceUsage.zero a = a := by
  cases a; simp [ResourceUsage.add, ResourceUsage.zero]

theorem ResourceUsage.add_assoc (a b c : ResourceUsage) :
    ResourceUsage.add (ResourceUsage.add a b) c =
      ResourceUsage.add a (ResourceUsage.add b c) := by
  cases a; cases b; cases c
  simp [ResourceUsage.add, Nat.add_assoc]

theorem ResourceUsage.add_comm (a b : ResourceUsage) :
    ResourceUsage.add a b = ResourceUsage.add b a := by
  cases a; cases b
  simp [ResourceUsage.add, Nat.add_comm]

theorem ResourceUsage.le_add_right (a b : ResourceUsage) :
    ResourceUsage.le a (ResourceUsage.add a b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem ResourceUsage.le_add_left (a b : ResourceUsage) :
    ResourceUsage.le b (ResourceUsage.add a b) :=
  ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _⟩

/-- Monotonicity of resource addition in both arguments. -/
theorem ResourceUsage.add_le_add {a₁ a₂ b₁ b₂ : ResourceUsage}
    (ha : ResourceUsage.le a₁ a₂) (hb : ResourceUsage.le b₁ b₂) :
    ResourceUsage.le (ResourceUsage.add a₁ b₁) (ResourceUsage.add a₂ b₂) :=
  ⟨Nat.add_le_add ha.1 hb.1,
   Nat.add_le_add ha.2.1 hb.2.1,
   Nat.add_le_add ha.2.2.1 hb.2.2.1,
   Nat.add_le_add ha.2.2.2 hb.2.2.2⟩

/-- Anti-monotonicity of `fitsDevice`: reducing resource usage preserves budget safety. -/
theorem fitsDevice_of_le {u₁ u₂ : ResourceUsage} {p : Kintex7Part}
    (hle : ResourceUsage.le u₁ u₂) (hfit : fitsDevice u₂ p) :
    fitsDevice u₁ p :=
  ResourceUsage.le_trans hle hfit

/-- Hierarchical composition budget safety: if `u₁ + u₂` fits on `p`, then both
    `u₁` and `u₂` individually fit on `p`. -/
theorem fitsDevice_split {u₁ u₂ : ResourceUsage} {p : Kintex7Part}
    (hsum : fitsDevice (ResourceUsage.add u₁ u₂) p) :
    fitsDevice u₁ p ∧ fitsDevice u₂ p :=
  ⟨fitsDevice_of_le (ResourceUsage.le_add_right u₁ u₂) hsum,
   fitsDevice_of_le (ResourceUsage.le_add_left u₁ u₂) hsum⟩

/-- Device family capacity ordering across Kintex-7 parts. -/
def partRank : Kintex7Part → Nat
  | .xc7k70t  => 0
  | .xc7k160t => 1
  | .xc7k325t => 2
  | .xc7k410t => 3

/-- Larger Kintex-7 parts strictly dominate smaller ones in all 4 resource budgets. -/
theorem deviceBudget_mono {p₁ p₂ : Kintex7Part} (hr : partRank p₁ ≤ partRank p₂) :
    ResourceUsage.le (deviceBudget p₁) (deviceBudget p₂) := by
  cases p₁ <;> cases p₂ <;> simp [partRank] at hr <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- Part-upgrade monotonicity: any netlist fitting `p₁` also fits any larger Kintex-7 part `p₂`
    (in particular `xc7k160t → xc7k325t`). -/
theorem fitsDevice_part_mono {u : ResourceUsage} {p₁ p₂ : Kintex7Part}
    (hr : partRank p₁ ≤ partRank p₂) (hfit : fitsDevice u p₁) :
    fitsDevice u p₂ :=
  ResourceUsage.le_trans hfit (deviceBudget_mono hr)

theorem fitsDevice_xc7k160t_to_xc7k325t {u : ResourceUsage}
    (hfit : fitsDevice u .xc7k160t) :
    fitsDevice u .xc7k325t :=
  fitsDevice_part_mono (by decide) hfit

/-- Exact ceiling division helper for resource tiling (`CARRY4`, `DSP48E1`, `BRAM36`). -/
def ceilDiv (n d : Nat) : Nat :=
  if d = 0 then 0 else (n + d - 1) / d

theorem ceilDiv_mono {n₁ n₂ d : Nat} (hle : n₁ ≤ n₂) :
    ceilDiv n₁ d ≤ ceilDiv n₂ d := by
  unfold ceilDiv
  split
  · exact Nat.le_refl 0
  · apply Nat.div_le_div_right
    omega

/-- Number of `DSP48E1` tiles needed for a multiplier of operand bit-width `w`
    (`xc7kDspWidth = 25` bits per native DSP48E1 slice). -/
def dsp48TilesForWidth (w : Nat) : Nat :=
  if w = 0 then 0 else ceilDiv w xc7kDspWidth

theorem dsp48TilesForWidth_mono {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
    dsp48TilesForWidth w₁ ≤ dsp48TilesForWidth w₂ := by
  unfold dsp48TilesForWidth
  split
  · exact Nat.zero_le _
  · split
    · omega
    · exact ceilDiv_mono hle

/-- Number of `RAMB36E1` (`BRAM36`, 36 Kbit) tiles needed for `totalBits` bits of storage. -/
def bram36TilesForBits (totalBits : Nat) : Nat :=
  if totalBits = 0 then 0 else ceilDiv totalBits xc7kBram36Bits

theorem bram36TilesForBits_mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    bram36TilesForBits b₁ ≤ bram36TilesForBits b₂ := by
  unfold bram36TilesForBits
  split
  · exact Nat.zero_le _
  · split
    · omega
    · exact ceilDiv_mono hle

/-- Resource list summation (`foldl` / recursive sum over primitive cells). -/
def sumUsage : List ResourceUsage → ResourceUsage
  | []      => ResourceUsage.zero
  | u :: us => ResourceUsage.add u (sumUsage us)

theorem sumUsage_append (xs ys : List ResourceUsage) :
    sumUsage (xs ++ ys) = ResourceUsage.add (sumUsage xs) (sumUsage ys) := by
  induction xs with
  | nil => simp [sumUsage, ResourceUsage.zero_add]
  | cons x xs ih =>
    simp [sumUsage, ih, ResourceUsage.add_assoc]

/-- Monotonicity of netlist resource usage under appending any list of cells. -/
theorem sumUsage_le_append_right (xs ys : List ResourceUsage) :
    ResourceUsage.le (sumUsage xs) (sumUsage (xs ++ ys)) := by
  rw [sumUsage_append]
  exact ResourceUsage.le_add_right _ _

theorem sumUsage_le_cons (x : ResourceUsage) (xs : List ResourceUsage) :
    ResourceUsage.le (sumUsage xs) (sumUsage (x :: xs)) :=
  ResourceUsage.le_add_left x (sumUsage xs)

/-! ============================================================================
    PART 2: FAIL-CLOSED ADMISSIBILITY GATE & COMBINATIONAL ACYCLICITY
    ============================================================================ -/

/-- Port capability kinds matching `HT` in `zed/backend/hdl/targets.zed`. -/
inductive PortKind where
  | fifoPin  : PortKind  -- Native SDF elastic FIFO pin (admissible)
  | clock    : PortKind  -- Hardware cycle-counter clock (admissible)
  | stdio    : PortKind  -- Host stdio (rejected)
  | fs       : PortKind  -- Host filesystem (rejected)
  | net      : PortKind  -- Host network (rejected)
  | process  : PortKind  -- Host OS process (rejected)
  | foreignC : PortKind  -- Foreign C FFI (rejected)
  | gpuBuf   : PortKind  -- GPU buffer (rejected)
  deriving DecidableEq, Repr

/-- Fail-closed lowering / admissibility error codes matching `targets.zed` &
    `openxc7_kintex7_types.zed`. -/
inductive LowerErr where
  | nonTotalRejected       : LowerErr
  | dynamicAllocRejected   : LowerErr
  | unboundedLoopRejected  : LowerErr
  | hostPortRejected       : LowerErr
  | floatOpRejected        : LowerErr
  | bitWidthOverflow       : LowerErr
  | queueBoundExceeded     : LowerErr
  | combinationalLoop      : LowerErr
  | cryptoSafeTimingLeak   : LowerErr
  | resourceBudgetExceeded : LowerErr
  deriving DecidableEq, Repr

/-- Exhaustive port-kind admissibility predicate matching `hdl_check_port_kind`. -/
def portKindAdmissible : PortKind → Bool
  | .fifoPin => true
  | .clock   => true
  | .stdio   => false
  | .fs      => false
  | .net     => false
  | .process => false
  | .foreignC => false
  | .gpuBuf  => false

/-- Directed combinational dependency graph over `numNodes` combinational nodes.
    Sequential primitives (`FDRE`, registered `DSP48E1`, synchronous `RAMB36E1`)
    break combinational paths and do not appear as zero-delay edges here. -/
structure CombGraph where
  numNodes : Nat
  edges    : List (Nat × Nat)  -- `(src, dst)` zero-delay combinational wire
  deriving DecidableEq, Repr

/-- A strict topological rank certificate witnessing that every combinational
    edge `(u, v)` goes strictly forward (`rank u < rank v`). -/
def ValidRankCert (g : CombGraph) (rank : Nat → Nat) : Prop :=
  ∀ e ∈ g.edges, rank e.1 < rank e.2

/-- Combinational acyclicity: existence of a strict topological rank certificate. -/
def CombAcyclic (g : CombGraph) : Prop :=
  ∃ rank : Nat → Nat, ValidRankCert g rank

/-- Executable checker verifying a candidate rank array `ranks : List Nat` against `g`. -/
def checkRankList (g : CombGraph) (ranks : List Nat) : Bool :=
  g.edges.all fun e =>
    e.1 < ranks.length && e.2 < ranks.length &&
      (ranks.getD e.1 0 < ranks.getD e.2 0)

theorem checkRankList_sound (g : CombGraph) (ranks : List Nat)
    (hok : checkRankList g ranks = true) :
    CombAcyclic g := by
  refine ⟨fun i => ranks.getD i 0, ?_⟩
  intro e he
  unfold checkRankList at hok
  rw [List.all_eq_true] at hok
  have h := hok e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Fundamental impossibility: any graph containing a 1-node self-loop `(u, u)`
    cannot be combinationally acyclic. -/
theorem not_combAcyclic_of_self_loop {g : CombGraph} {u : Nat}
    (hmem : (u, u) ∈ g.edges) : ¬ CombAcyclic g := by
  rintro ⟨rank, hcert⟩
  have h := hcert (u, u) hmem
  exact Nat.lt_irrefl (rank u) h

/-- Fundamental impossibility: any graph containing a 2-node combinational cycle
    `(u, v)` and `(v, u)` cannot be combinationally acyclic. -/
theorem not_combAcyclic_of_cycle2 {g : CombGraph} {u v : Nat}
    (huv : (u, v) ∈ g.edges) (hvu : (v, u) ∈ g.edges) : ¬ CombAcyclic g := by
  rintro ⟨rank, hcert⟩
  have h1 : rank u < rank v := hcert (u, v) huv
  have h2 : rank v < rank u := hcert (v, u) hvu
  omega

/-- Fundamental impossibility: any 3-node combinational cycle `(u, v), (v, w), (w, u)`
    is uncertifiable. -/
theorem not_combAcyclic_of_cycle3 {g : CombGraph} {u v w : Nat}
    (huv : (u, v) ∈ g.edges) (hvw : (v, w) ∈ g.edges) (hwu : (w, u) ∈ g.edges) :
    ¬ CombAcyclic g := by
  rintro ⟨rank, hcert⟩
  have h1 : rank u < rank v := hcert (u, v) huv
  have h2 : rank v < rank w := hcert (v, w) hvw
  have h3 : rank w < rank u := hcert (w, u) hwu
  omega

/-- Static synthesis profile extracted from a Zed generation-loop module before
    lowering to OpenXC7 / Kintex-7 RTL. -/
structure SynthProfile where
  part                 : Kintex7Part
  isTotal              : Bool
  hasDynAlloc          : Bool
  hasUnboundedLoop     : Bool
  loopBound            : Nat
  portKind             : PortKind
  hasFloatOp           : Bool
  bitWidth             : Nat
  queueDepth           : Nat
  isCryptoSafe         : Bool
  hasSecretBranchOrIdx : Bool
  combGraph            : CombGraph
  combRankCert         : List Nat
  deriving DecidableEq, Repr

/-! ============================================================================
    PART 3: BOUNDED PURE-ZED GENERATION LOOPS & MASKED BIT-VECTOR SEMANTICS
    ============================================================================ -/

/-- Exact unsigned bit-width masking matching `hdl_mask_u` in `zed/backend/hdl/verilog.zed`:
    `maskU val w = if w = 0 then 0 else val % 2^w`. -/
def maskU (val w : Nat) : Nat :=
  if w = 0 then 0 else val % (2 ^ w)

theorem maskU_lt_pow {val w : Nat} (hw : 0 < w) : maskU val w < 2 ^ w := by
  unfold maskU
  have hne : w ≠ 0 := by omega
  simp only [hne, ite_false]
  exact Nat.mod_lt val (Nat.two_pow_pos w)

theorem maskU_idem (val w : Nat) : maskU (maskU val w) w = maskU val w := by
  unfold maskU
  split
  · rfl
  · exact Nat.mod_mod _ _

/-- Synthesizable primitive hardware cell kinds for Kintex-7 RTL lowering,
    extending `openxc7_kintex7_types.zed` with `DSP48E1` and `RAMB36E1`. -/
inductive SynthCell where
  | lut6     : SynthCell                        -- 1 LUT6
  | fdre     (width : Nat) : SynthCell          -- `width` FDRE flip-flops
  | carry4   (width : Nat) : SynthCell          -- `ceilDiv width 4` LUT6+CARRY4 slices
  | dsp48e1  (operandWidth : Nat) : SynthCell   -- `dsp48TilesForWidth operandWidth` DSP48E1s
  | ramb36e1 (totalBits : Nat) : SynthCell      -- `bram36TilesForBits totalBits` BRAM36s
  deriving DecidableEq, Repr

/-- Exact Kintex-7 resource usage of a single synthesized cell. -/
def cellUsage : SynthCell → ResourceUsage
  | .lut6          => ⟨1, 0, 0, 0⟩
  | .fdre w        => ⟨0, w, 0, 0⟩
  | .carry4 w      => ⟨ceilDiv w xc7kCarry4Width, 0, 0, 0⟩
  | .dsp48e1 w     => ⟨0, 0, dsp48TilesForWidth w, 0⟩
  | .ramb36e1 bits => ⟨0, 0, 0, bram36TilesForBits bits⟩

/-- Combinational expression language for bounded pure-Zed generation loops
    with explicit LUT6 bitwise/arithmetic ops, DSP48E1 MAC, and BRAM36 reads. -/
inductive CombExpr where
  | const    (val : Nat) : CombExpr
  | regRead  (idx : Nat) : CombExpr
  | inRead   (idx : Nat) : CombExpr
  | bramRead (addr : Nat) : CombExpr
  | add      (a b : CombExpr) : CombExpr
  | sub      (a b : CombExpr) : CombExpr
  | bitXor   (a b : CombExpr) : CombExpr
  | bitAnd   (a b : CombExpr) : CombExpr
  | dspMac   (a b acc : CombExpr) : CombExpr   -- `DSP48E1`: `a * b + acc`
  | mux      (cond t f : CombExpr) : CombExpr  -- `if cond != 0 then t else f`
  deriving DecidableEq, Repr

/-- Synchronous machine state for both bounded Zed generation loops and lowered
    Verilog-2001 `always @(posedge clk)` RTL modules. -/
structure SyncState where
  regs : List Nat   -- Synchronous register bank (`FDRE` Q values)
  bram : List Nat   -- Synchronous `RAMB36E1` word array
  deriving DecidableEq, Repr

/-- Pure combinational evaluation of `CombExpr` under current state `st` and
    primary inputs `inVec`, masked to wire width `w`. -/
def evalCombExpr (w : Nat) (st : SyncState) (inVec : List Nat) : CombExpr → Nat
  | .const v       => maskU v w
  | .regRead i     => maskU (st.regs.getD i 0) w
  | .inRead i      => maskU (inVec.getD i 0) w
  | .bramRead addr => maskU (st.bram.getD addr 0) w
  | .add a b       => maskU (evalCombExpr w st inVec a + evalCombExpr w st inVec b) w
  | .sub a b       => maskU (evalCombExpr w st inVec a - evalCombExpr w st inVec b) w
  | .bitXor a b    => maskU (Nat.xor (evalCombExpr w st inVec a) (evalCombExpr w st inVec b)) w
  | .bitAnd a b    => maskU (Nat.land (evalCombExpr w st inVec a) (evalCombExpr w st inVec b)) w
  | .dspMac a b c  => maskU (evalCombExpr w st inVec a * evalCombExpr w st inVec b +
                             evalCombExpr w st inVec c) w
  | .mux c t f     => if evalCombExpr w st inVec c ≠ 0
                      then evalCombExpr w st inVec t
                      else evalCombExpr w st inVec f

theorem evalCombExpr_lt_pow (w : Nat) (hw : 0 < w) (st : SyncState) (inVec : List Nat)
    (e : CombExpr) : evalCombExpr w st inVec e < 2 ^ w := by
  induction e with
  | const v => exact maskU_lt_pow hw
  | regRead i => exact maskU_lt_pow hw
  | inRead i => exact maskU_lt_pow hw
  | bramRead a => exact maskU_lt_pow hw
  | add a b _ _ => exact maskU_lt_pow hw
  | sub a b _ _ => exact maskU_lt_pow hw
  | bitXor a b _ _ => exact maskU_lt_pow hw
  | bitAnd a b _ _ => exact maskU_lt_pow hw
  | dspMac a b c _ _ _ => exact maskU_lt_pow hw
  | mux c t f _ iht ihf =>
    unfold evalCombExpr
    split
    · exact iht
    · exact ihf

/-- Optional synchronous BRAM36 write specification for a cycle. -/
structure BramWriteSpec where
  writeEn   : CombExpr
  writeAddr : Nat
  writeData : CombExpr
  deriving DecidableEq, Repr

/-- Complete bounded pure-Zed generation-loop module ready for OpenXC7 / Kintex-7
    RTL lowering. -/
structure GenLoopModule where
  profile   : SynthProfile
  resetRegs : List Nat            -- Synchronous reset values (`FDRE.INIT`)
  nextRegs  : List CombExpr       -- Next-state expression for each register
  initBram  : List Nat            -- Initial `RAMB36E1` contents
  bramWrite : Option BramWriteSpec
  cells     : List SynthCell      -- Synthesized LUT6/FDRE/CARRY4/DSP48E1/BRAM36 cells
  deriving DecidableEq, Repr

/-- Total resource usage of a `GenLoopModule` summed over its synthesized cells. -/
def moduleUsage (m : GenLoopModule) : ResourceUsage :=
  sumUsage (m.cells.map cellUsage)

/-- Masked synchronous reset state of `m`. -/
def genResetState (m : GenLoopModule) : SyncState :=
  { regs := m.resetRegs.map (fun v => maskU v m.profile.bitWidth),
    bram := m.initBram.map (fun v => maskU v m.profile.bitWidth) }

/-- Functional list update at index `idx` (no-op if out of range). -/
def setAt (xs : List Nat) (idx val : Nat) : List Nat :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => val :: rest
  | x :: rest, n + 1 => x :: setAt rest n val

theorem setAt_length (xs : List Nat) (idx val : Nat) :
    (setAt xs idx val).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
    cases idx with
    | zero => rfl
    | succ n => simp [setAt, ih]

/-- Single-cycle operational step of a bounded pure-Zed generation loop:
    - If `rst = true`, synchronously resets all registers to `resetRegs` (masked).
    - Else if `ce = false`, holds state unchanged.
    - Else simultaneously computes all `nextRegs` from the pre-edge state `st`
      and performs any enabled synchronous BRAM36 write. -/
def genLoopStep (m : GenLoopModule) (rst ce : Bool) (inVec : List Nat) (st : SyncState) :
    SyncState :=
  let w := m.profile.bitWidth
  if rst then
    { regs := m.resetRegs.map (fun v => maskU v w), bram := st.bram }
  else if !ce then
    st
  else
    let newRegs := m.nextRegs.map (fun e => evalCombExpr w st inVec e)
    let newBram := match m.bramWrite with
      | none => st.bram
      | some bw =>
        if evalCombExpr w st inVec bw.writeEn ≠ 0 then
          setAt st.bram bw.writeAddr (evalCombExpr w st inVec bw.writeData)
        else
          st.bram
    { regs := newRegs, bram := newBram }

/-- Execute a bounded pure-Zed generation loop over a schedule of `(rst, ce, inVec)`
    cycle inputs. -/
def runGenLoopCycles (m : GenLoopModule) (st : SyncState) :
    List (Bool × Bool × List Nat) → SyncState
  | [] => st
  | (rst, ce, inVec) :: rest =>
    runGenLoopCycles m (genLoopStep m rst ce inVec st) rest

/-- Run exactly `bound` active cycles (`rst = false, ce = true`) with input
    stream `inFn : Nat → List Nat`. -/
def buildActiveSchedule (bound : Nat) (inFn : Nat → List Nat) :
    List (Bool × Bool × List Nat) :=
  (List.range bound).map (fun t => (false, true, inFn t))

theorem buildActiveSchedule_length (bound : Nat) (inFn : Nat → List Nat) :
    (buildActiveSchedule bound inFn).length = bound := by
  simp [buildActiveSchedule]

/-! ============================================================================
    PART 4: SYNCHRONOUS VERILOG-2001 `always @(posedge clk)` RTL & LOWERING
    ============================================================================ -/

/-- Lowered Verilog-2001 non-blocking register assignment `reg_i <= next_i`
    inside `always @(posedge clk)`. -/
structure VerilogRegAssign where
  resetVal : Nat
  nextExpr : CombExpr
  deriving DecidableEq, Repr

/-- Lowered Verilog-2001 synchronous module (`always @(posedge clk)` with
    non-blocking `<=` updates, masked bit-width `bitWidth`, and Kintex-7 target). -/
structure VerilogRtlModule where
  part         : Kintex7Part
  bitWidth     : Nat
  loopBound    : Nat
  isCryptoSafe : Bool
  regAssigns   : List VerilogRegAssign
  initBram     : List Nat
  bramWrite    : Option BramWriteSpec
  cells        : List SynthCell
  deriving DecidableEq, Repr

/-- Resource usage of the lowered Verilog RTL module. -/
def verilogUsage (v : VerilogRtlModule) : ResourceUsage :=
  sumUsage (v.cells.map cellUsage)

/-- Fail-closed admissibility & budget gate matching `hdl_check_admissible`
    (`targets.zed`), `rtl_comb_topo_order` (`openxc7_kintex7_sim.zed`),
    `@cryptosafe` constant-time policy, and Kintex-7 device resource budgets. -/
def checkLowerAdmissible (m : GenLoopModule) : Except LowerErr Unit :=
  let p := m.profile
  if !p.isTotal then
    .error .nonTotalRejected
  else if p.hasDynAlloc then
    .error .dynamicAllocRejected
  else if p.hasUnboundedLoop || p.loopBound = 0 then
    .error .unboundedLoopRejected
  else if !portKindAdmissible p.portKind then
    .error .hostPortRejected
  else if p.hasFloatOp then
    .error .floatOpRejected
  else if p.bitWidth = 0 || p.bitWidth > xc7kMaxWireBits then
    .error .bitWidthOverflow
  else if p.queueDepth > xc7kMaxFifoDepth then
    .error .queueBoundExceeded
  else if p.isCryptoSafe && p.hasSecretBranchOrIdx then
    .error .cryptoSafeTimingLeak
  else if !checkRankList p.combGraph p.combRankCert then
    .error .combinationalLoop
  else if !fitsDeviceBool (moduleUsage m) p.part then
    .error .resourceBudgetExceeded
  else
    .ok ()

/-- Verified pure lowering from an admissible `GenLoopModule` to a synthesizable
    Verilog-2001 `always @(posedge clk)` module. -/
def lowerGenLoopToVerilog (m : GenLoopModule) : Except LowerErr VerilogRtlModule :=
  match checkLowerAdmissible m with
  | .error e => .error e
  | .ok () =>
    let assigns := List.zipWith
      (fun rv ne => { resetVal := rv, nextExpr := ne : VerilogRegAssign })
      m.resetRegs m.nextRegs
    .ok {
      part         := m.profile.part,
      bitWidth     := m.profile.bitWidth,
      loopBound    := m.profile.loopBound,
      isCryptoSafe := m.profile.isCryptoSafe,
      regAssigns   := assigns,
      initBram     := m.initBram,
      bramWrite    := m.bramWrite,
      cells        := m.cells
    }

/-- Cycle-accurate Verilog-2001 `always @(posedge clk)` non-blocking (`<=`)
    state transition: all RHS expressions are evaluated on the pre-edge state
    `st`, then all registers and optional BRAM36 write commit simultaneously. -/
def verilogStep (v : VerilogRtlModule) (rst ce : Bool) (inVec : List Nat) (st : SyncState) :
    SyncState :=
  let w := v.bitWidth
  if rst then
    { regs := v.regAssigns.map (fun a => maskU a.resetVal w), bram := st.bram }
  else if !ce then
    st
  else
    let rhsRegs := v.regAssigns.map (fun a => evalCombExpr w st inVec a.nextExpr)
    let rhsBram := match v.bramWrite with
      | none => st.bram
      | some bw =>
        if evalCombExpr w st inVec bw.writeEn ≠ 0 then
          setAt st.bram bw.writeAddr (evalCombExpr w st inVec bw.writeData)
        else
          st.bram
    { regs := rhsRegs, bram := rhsBram }

/-- Execute a lowered Verilog-2001 module over a schedule of clock cycles. -/
def runVerilogCycles (v : VerilogRtlModule) (st : SyncState) :
    List (Bool × Bool × List Nat) → SyncState
  | [] => st
  | (rst, ce, inVec) :: rest =>
    runVerilogCycles v (verilogStep v rst ce inVec st) rest

/-! ============================================================================
    PART 5: CYCLE-ACCURATE EQUIVALENCE, RESET DETERMINISM, & @CRYPTOSAFE
    ============================================================================ -/

private theorem map_zipWith_resetVal (h : Nat → Nat) (xs : List Nat) (ys : List CombExpr)
    (hlen : xs.length = ys.length) :
    (List.zipWith (fun rv ne => { resetVal := rv, nextExpr := ne : VerilogRegAssign }) xs ys).map
      (fun a => h a.resetVal) = xs.map h := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      congr 1
      exact ih ys (by simp at hlen; exact hlen)

private theorem map_zipWith_nextExpr (h : CombExpr → Nat) (xs : List Nat) (ys : List CombExpr)
    (hlen : xs.length = ys.length) :
    (List.zipWith (fun rv ne => { resetVal := rv, nextExpr := ne : VerilogRegAssign }) xs ys).map
      (fun a => h a.nextExpr) = ys.map h := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      congr 1
      exact ih ys (by simp at hlen; exact hlen)

/-- Single-cycle lockstep commutation: for every admissible `GenLoopModule` with
    matched register reset/next-state lengths, one rising clock edge of the lowered
    Verilog-2001 `always @(posedge clk)` machine equals one generation-loop step. -/
theorem verilogStep_eq_genLoopStep (m : GenLoopModule) (v : VerilogRtlModule)
    (hlen : m.resetRegs.length = m.nextRegs.length)
    (hlow : lowerGenLoopToVerilog m = .ok v)
    (rst ce : Bool) (inVec : List Nat) (st : SyncState) :
    verilogStep v rst ce inVec st = genLoopStep m rst ce inVec st := by
  unfold lowerGenLoopToVerilog at hlow
  cases hchk : checkLowerAdmissible m with
  | error e => rw [hchk] at hlow; cases hlow
  | ok u =>
    rw [hchk] at hlow
    injection hlow with hv
    subst hv
    unfold verilogStep genLoopStep
    simp only
    split
    · rw [map_zipWith_resetVal (fun v => maskU v m.profile.bitWidth) m.resetRegs m.nextRegs hlen]
    · split
      · rfl
      · rw [map_zipWith_nextExpr (fun e => evalCombExpr m.profile.bitWidth st inVec e)
              m.resetRegs m.nextRegs hlen]

/-- Multi-cycle lockstep bisimulation: across ANY finite trace of clock cycles
    (including reset pulses, clock-enable stalls, and active computation),
    the lowered Verilog-2001 RTL machine produces bit-identical register and BRAM36
    state to the pure-Zed generation loop. -/
theorem runVerilogCycles_eq_runGenLoopCycles (m : GenLoopModule) (v : VerilogRtlModule)
    (hlen : m.resetRegs.length = m.nextRegs.length)
    (hlow : lowerGenLoopToVerilog m = .ok v)
    (sched : List (Bool × Bool × List Nat)) :
    ∀ st : SyncState, runVerilogCycles v st sched = runGenLoopCycles m st sched := by
  induction sched with
  | nil => intro st; rfl
  | cons hd tl ih =>
    intro st
    rcases hd with ⟨rst, ce, inVec⟩
    simp only [runVerilogCycles, runGenLoopCycles]
    rw [verilogStep_eq_genLoopStep m v hlen hlow rst ce inVec st]
    exact ih _

/-- Bounded generation-loop cycle-accurate equivalence: running `m.profile.loopBound`
    active clock cycles on the lowered Verilog-2001 RTL reproduces the exact
    bounded pure-Zed generation-loop final state. -/
theorem bounded_genLoop_verilog_equiv (m : GenLoopModule) (v : VerilogRtlModule)
    (hlen : m.resetRegs.length = m.nextRegs.length)
    (hlow : lowerGenLoopToVerilog m = .ok v)
    (inFn : Nat → List Nat) :
    runVerilogCycles v (genResetState m) (buildActiveSchedule m.profile.loopBound inFn) =
      runGenLoopCycles m (genResetState m) (buildActiveSchedule m.profile.loopBound inFn) :=
  runVerilogCycles_eq_runGenLoopCycles m v hlen hlow _ (genResetState m)

/-- Synchronous reset determinism: asserting `rst = true` erases any arbitrary
    power-on register state `st₁.regs` vs `st₂.regs` into the exact same masked
    reset register vector. -/
theorem verilogStep_reset_erases_regs (v : VerilogRtlModule)
    (ce₁ ce₂ : Bool) (in₁ in₂ : List Nat) (st₁ st₂ : SyncState) :
    (verilogStep v true ce₁ in₁ st₁).regs = (verilogStep v true ce₂ in₂ st₂).regs := by
  simp [verilogStep]

/-- Clock-enable hold semantics: when `rst = false` and `ce = false`, the
    Verilog-2001 `always @(posedge clk)` step preserves both registers and BRAM36. -/
theorem verilogStep_ce_false_holds (v : VerilogRtlModule)
    (inVec : List Nat) (st : SyncState) :
    verilogStep v false false inVec st = st := by
  simp [verilogStep]

/-! ============================================================================
    PART 6: SOUNDNESS OF FAIL-CLOSED ADMISSIBILITY & MONOTONE BUDGET SAFETY
    ============================================================================ -/

/-- Every lowered module produced by `lowerGenLoopToVerilog` satisfies all static
    admissibility invariants: totality, no dynamic allocation, bounded positive
    loop, hardware-only port, no floats, valid bit-width & FIFO queue bound,
    combinational acyclicity, `@cryptosafe` freedom from secret control/indexing,
    AND exact Kintex-7 LUT6/FF/DSP48E1/BRAM36 device budget safety. -/
theorem lowerGenLoopToVerilog_sound_invariants (m : GenLoopModule) (v : VerilogRtlModule)
    (hlow : lowerGenLoopToVerilog m = .ok v) :
    m.profile.isTotal = true ∧
    m.profile.hasDynAlloc = false ∧
    m.profile.hasUnboundedLoop = false ∧
    0 < m.profile.loopBound ∧
    portKindAdmissible m.profile.portKind = true ∧
    m.profile.hasFloatOp = false ∧
    (0 < m.profile.bitWidth ∧ m.profile.bitWidth ≤ xc7kMaxWireBits) ∧
    m.profile.queueDepth ≤ xc7kMaxFifoDepth ∧
    (m.profile.isCryptoSafe = true → m.profile.hasSecretBranchOrIdx = false) ∧
    CombAcyclic m.profile.combGraph ∧
    fitsDevice (verilogUsage v) v.part := by
  unfold lowerGenLoopToVerilog at hlow
  cases hchk : checkLowerAdmissible m with
  | error e => rw [hchk] at hlow; cases hlow
  | ok u =>
    rw [hchk] at hlow
    injection hlow with hv
    subst hv
    unfold checkLowerAdmissible at hchk
    dsimp only at hchk
    split at hchk; · cases hchk
    rename_i h1
    split at hchk; · cases hchk
    rename_i h2
    split at hchk; · cases hchk
    rename_i h3
    split at hchk; · cases hchk
    rename_i h4
    split at hchk; · cases hchk
    rename_i h5
    split at hchk; · cases hchk
    rename_i h6
    split at hchk; · cases hchk
    rename_i h7
    split at hchk; · cases hchk
    rename_i h8
    split at hchk; · cases hchk
    rename_i h9
    split at hchk; · cases hchk
    rename_i h10
    have hTotal : m.profile.isTotal = true := by
      cases h : m.profile.isTotal with | true => rfl | false => simp [h] at h1
    have hNoDyn : m.profile.hasDynAlloc = false := by
      cases h : m.profile.hasDynAlloc with | false => rfl | true => simp [h] at h2
    have hBnd : m.profile.hasUnboundedLoop = false ∧ 0 < m.profile.loopBound := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h3
      constructor
      · cases h : m.profile.hasUnboundedLoop with | false => rfl | true => exact absurd h h3.1
      · omega
    have hPort : portKindAdmissible m.profile.portKind = true := by
      cases h : portKindAdmissible m.profile.portKind with | true => rfl | false => simp [h] at h4
    have hNoFlt : m.profile.hasFloatOp = false := by
      cases h : m.profile.hasFloatOp with | false => rfl | true => simp [h] at h5
    have hWidth : 0 < m.profile.bitWidth ∧ m.profile.bitWidth ≤ xc7kMaxWireBits := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h6
      omega
    have hQueue : m.profile.queueDepth ≤ xc7kMaxFifoDepth := by
      omega
    have hCrypto : m.profile.isCryptoSafe = true → m.profile.hasSecretBranchOrIdx = false := by
      intro hcs
      simp only [Bool.and_eq_true, hcs, true_and] at h8
      cases h : m.profile.hasSecretBranchOrIdx with | false => rfl | true => exact absurd h h8
    have hAcyc : CombAcyclic m.profile.combGraph := by
      apply checkRankList_sound m.profile.combGraph m.profile.combRankCert
      cases h : checkRankList m.profile.combGraph m.profile.combRankCert with
      | true => rfl
      | false => simp [h] at h9
    have hFit : fitsDevice (verilogUsage {
        part := m.profile.part, bitWidth := m.profile.bitWidth,
        loopBound := m.profile.loopBound, isCryptoSafe := m.profile.isCryptoSafe,
        regAssigns := List.zipWith
          (fun rv ne => { resetVal := rv, nextExpr := ne : VerilogRegAssign })
          m.resetRegs m.nextRegs,
        initBram := m.initBram, bramWrite := m.bramWrite, cells := m.cells }) m.profile.part := by
      unfold verilogUsage
      change fitsDevice (moduleUsage m) m.profile.part
      rw [← fitsDeviceBool_eq_true_iff]
      cases h : fitsDeviceBool (moduleUsage m) m.profile.part with
      | true => rfl
      | false => simp [h] at h10
    exact ⟨hTotal, hNoDyn, hBnd.1, hBnd.2, hPort, hNoFlt, hWidth, hQueue, hCrypto, hAcyc, hFit⟩

/-- `@cryptosafe` constant-time cycle-count invariance: for any lowered `@cryptosafe`
    module, the active schedule length is strictly `v.loopBound` (independent of
    any secret input stream `inFn₁` vs `inFn₂`) and `hasSecretBranchOrIdx = false`. -/
theorem cryptosafe_constant_cycle_bound (m : GenLoopModule) (v : VerilogRtlModule)
    (hlow : lowerGenLoopToVerilog m = .ok v)
    (hcs : m.profile.isCryptoSafe = true)
    (inFn₁ inFn₂ : Nat → List Nat) :
    m.profile.hasSecretBranchOrIdx = false ∧
    (buildActiveSchedule v.loopBound inFn₁).length =
      (buildActiveSchedule v.loopBound inFn₂).length ∧
    (buildActiveSchedule v.loopBound inFn₁).length = m.profile.loopBound := by
  have hinv := lowerGenLoopToVerilog_sound_invariants m v hlow
  have hnosec := hinv.2.2.2.2.2.2.2.2.1 hcs
  have hlb : v.loopBound = m.profile.loopBound := by
    unfold lowerGenLoopToVerilog at hlow
    cases hchk : checkLowerAdmissible m with
    | error e => rw [hchk] at hlow; cases hlow
    | ok u => rw [hchk] at hlow; injection hlow with hv; subst hv; rfl
  refine ⟨hnosec, ?_, ?_⟩
  · simp [buildActiveSchedule]
  · simp [buildActiveSchedule, hlb]

/-- Monotone sub-netlist budget safety: if `m` lowers cleanly to `v` on `p`,
    then any prefix/subset of `v.cells` and any larger Kintex-7 part `p₂`
    (`partRank p ≤ partRank p₂`) remain resource-budget safe. -/
theorem lowered_prefix_and_upgrade_budget_safe (m : GenLoopModule) (v : VerilogRtlModule)
    (hlow : lowerGenLoopToVerilog m = .ok v)
    (prefixCells suffixCells : List SynthCell)
    (hsplit : v.cells = prefixCells ++ suffixCells)
    {p₂ : Kintex7Part} (hr : partRank v.part ≤ partRank p₂) :
    fitsDevice (sumUsage (prefixCells.map cellUsage)) p₂ := by
  have hfit := (lowerGenLoopToVerilog_sound_invariants m v hlow).2.2.2.2.2.2.2.2.2.2
  unfold verilogUsage at hfit
  rw [hsplit, List.map_append] at hfit
  have hle := sumUsage_le_append_right (prefixCells.map cellUsage) (suffixCells.map cellUsage)
  exact fitsDevice_part_mono hr (fitsDevice_of_le hle hfit)

/-! ============================================================================
    PART 7: POSITIVE WITNESSES & NEGATIVE COUNTEREXAMPLE / REJECTION THEOREMS
    ============================================================================ -/

/-- Positive Witness 1: Concrete 4-cycle DSP48E1 MAC + RAMB36E1 accumulation
    generation loop targeting `xc7k325t`. -/
def macBramMod325 : GenLoopModule :=
  { profile := {
      part                 := .xc7k325t,
      isTotal              := true,
      hasDynAlloc          := false,
      hasUnboundedLoop     := false,
      loopBound            := 4,
      portKind             := .fifoPin,
      hasFloatOp           := false,
      bitWidth             := 16,
      queueDepth           := 64,
      isCryptoSafe         := false,
      hasSecretBranchOrIdx := false,
      combGraph            := { numNodes := 3, edges := [(0, 1), (1, 2)] },
      combRankCert         := [0, 1, 2]
    },
    resetRegs := [0],
    nextRegs  := [.dspMac (.inRead 0) (.bramRead 0) (.regRead 0)],
    initBram  := [3, 5],
    bramWrite := none,
    cells     := [.lut6, .fdre 16, .carry4 16, .dsp48e1 16, .ramb36e1 1024] }

/-- Lowered Verilog module for `macBramMod325` (checked by `rfl`). -/
def macBramVerilog325 : VerilogRtlModule :=
  { part         := .xc7k325t,
    bitWidth     := 16,
    loopBound    := 4,
    isCryptoSafe := false,
    regAssigns   := [{ resetVal := 0, nextExpr := .dspMac (.inRead 0) (.bramRead 0) (.regRead 0) }],
    initBram     := [3, 5],
    bramWrite    := none,
    cells        := [.lut6, .fdre 16, .carry4 16, .dsp48e1 16, .ramb36e1 1024] }

theorem witness_pos1_xc7k325t_mac_bram_lowers_and_matches :
    lowerGenLoopToVerilog macBramMod325 = .ok macBramVerilog325 ∧
    (let sched := buildActiveSchedule 4 (fun t => [t + 1])
     runVerilogCycles macBramVerilog325 (genResetState macBramMod325) sched =
       runGenLoopCycles macBramMod325 (genResetState macBramMod325) sched ∧
     (runVerilogCycles macBramVerilog325 (genResetState macBramMod325) sched).regs = [30] ∧
     fitsDeviceBool (verilogUsage macBramVerilog325) .xc7k325t = true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Positive Witness 2: `@cryptosafe` constant-time XOR-accumulate generation loop
    targeting `xc7k160t` (also automatically valid on `xc7k325t`). -/
def cryptoSafeMod160 : GenLoopModule :=
  { profile := {
      part                 := .xc7k160t,
      isTotal              := true,
      hasDynAlloc          := false,
      hasUnboundedLoop     := false,
      loopBound            := 4,
      portKind             := .clock,
      hasFloatOp           := false,
      bitWidth             := 8,
      queueDepth           := 16,
      isCryptoSafe         := true,
      hasSecretBranchOrIdx := false,
      combGraph            := { numNodes := 2, edges := [(0, 1)] },
      combRankCert         := [0, 1]
    },
    resetRegs := [0],
    nextRegs  := [.bitXor (.regRead 0) (.inRead 0)],
    initBram  := [],
    bramWrite := none,
    cells     := [.lut6, .lut6, .fdre 8] }

def cryptoSafeVerilog160 : VerilogRtlModule :=
  { part         := .xc7k160t,
    bitWidth     := 8,
    loopBound    := 4,
    isCryptoSafe := true,
    regAssigns   := [{ resetVal := 0, nextExpr := .bitXor (.regRead 0) (.inRead 0) }],
    initBram     := [],
    bramWrite    := none,
    cells        := [.lut6, .lut6, .fdre 8] }

theorem witness_pos2_xc7k160t_cryptosafe_lowers_and_upgrades :
    lowerGenLoopToVerilog cryptoSafeMod160 = .ok cryptoSafeVerilog160 ∧
    fitsDeviceBool (verilogUsage cryptoSafeVerilog160) .xc7k160t = true ∧
    fitsDeviceBool (verilogUsage cryptoSafeVerilog160) .xc7k325t = true ∧
    cryptoSafeVerilog160.isCryptoSafe = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CE1 (Combinational Cycle Rejection): A 2-node combinational cycle `0 → 1 → 0`
    is mathematically uncertifiable (`¬ CombAcyclic`) and rejected fail-closed with
    `.combinationalLoop`. -/
def combCycleGraph : CombGraph :=
  { numNodes := 2, edges := [(0, 1), (1, 0)] }

theorem ce1_comb_cycle_not_acyclic : ¬ CombAcyclic combCycleGraph :=
  not_combAcyclic_of_cycle2 (u := 0) (v := 1)
    (by simp [combCycleGraph]) (by simp [combCycleGraph])

theorem ce1_comb_cycle_rejected_fail_closed :
    lowerGenLoopToVerilog
      { macBramMod325 with
        profile := { macBramMod325.profile with
          combGraph := combCycleGraph, combRankCert := [0, 1] } }
      = .error .combinationalLoop :=
  rfl

/-- CE2 (Dynamic Allocation Rejection): Setting `hasDynAlloc = true` is rejected
    fail-closed with `.dynamicAllocRejected`. -/
theorem ce2_dynamic_alloc_rejected :
    lowerGenLoopToVerilog
      { macBramMod325 with
        profile := { macBramMod325.profile with hasDynAlloc := true } }
      = .error .dynamicAllocRejected :=
  rfl

/-- CE3 (Unbounded Loop Rejection): Both `hasUnboundedLoop = true` and `loopBound = 0`
    are rejected fail-closed with `.unboundedLoopRejected`. -/
theorem ce3_unbounded_loop_rejected :
    lowerGenLoopToVerilog
      { macBramMod325 with
        profile := { macBramMod325.profile with hasUnboundedLoop := true } }
      = .error .unboundedLoopRejected ∧
    lowerGenLoopToVerilog
      { macBramMod325 with
        profile := { macBramMod325.profile with loopBound := 0 } }
      = .error .unboundedLoopRejected :=
  ⟨rfl, rfl⟩

/-- CE4 (`@cryptosafe` Secret Branch / Secret-Indexed BRAM Rejection): A `@cryptosafe`
    module with secret-dependent control flow or indexing is rejected fail-closed
    with `.cryptoSafeTimingLeak`. -/
theorem ce4_cryptosafe_secret_branch_rejected :
    lowerGenLoopToVerilog
      { cryptoSafeMod160 with
        profile := { cryptoSafeMod160.profile with hasSecretBranchOrIdx := true } }
      = .error .cryptoSafeTimingLeak :=
  rfl

/-- CE5 (Exact `xc7k160t` DSP48E1 Budget Boundary: 600 fits, 601 overflows `xc7k160t`
    but fits `xc7k325t` which has 840 DSP48E1 slices). -/
theorem ce5_xc7k160t_dsp48_boundary_600_vs_601 :
    fitsDeviceBool ⟨0, 0, 600, 0⟩ .xc7k160t = true ∧
    fitsDeviceBool ⟨0, 0, 601, 0⟩ .xc7k160t = false ∧
    fitsDeviceBool ⟨0, 0, 601, 0⟩ .xc7k325t = true ∧
    lowerGenLoopToVerilog
      { cryptoSafeMod160 with
        cells := [.dsp48e1 (601 * xc7kDspWidth)] }
      = .error .resourceBudgetExceeded :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CE6 (Exact `xc7k325t` BRAM36 Budget Boundary: 445 fits, 446 overflows `xc7k325t`
    fail-closed with `.resourceBudgetExceeded`). -/
theorem ce6_xc7k325t_bram36_boundary_445_vs_446 :
    fitsDeviceBool ⟨0, 0, 0, 445⟩ .xc7k325t = true ∧
    fitsDeviceBool ⟨0, 0, 0, 446⟩ .xc7k325t = false ∧
    lowerGenLoopToVerilog
      { macBramMod325 with
        cells := [.ramb36e1 (446 * xc7kBram36Bits)] }
      = .error .resourceBudgetExceeded :=
  ⟨rfl, rfl, rfl⟩

/-- CE7 (Blocking `=` vs Non-Blocking `<=` in `always @(posedge clk)`):
    A buggy sequential swap using blocking assignment (`r0 = r1; r1 = r0;`)
    corrupts `(r0, r1) = (1, 2)` into `(2, 2)` instead of `(2, 1)`, whereas
    non-blocking `verilogStep` produces the exact swap `(2, 1)`. -/
def swapMod : GenLoopModule :=
  { profile := {
      part                 := .xc7k160t,
      isTotal              := true,
      hasDynAlloc          := false,
      hasUnboundedLoop     := false,
      loopBound            := 1,
      portKind             := .clock,
      hasFloatOp           := false,
      bitWidth             := 8,
      queueDepth           := 0,
      isCryptoSafe         := false,
      hasSecretBranchOrIdx := false,
      combGraph            := { numNodes := 0, edges := [] },
      combRankCert         := []
    },
    resetRegs := [1, 2],
    nextRegs  := [.regRead 1, .regRead 0],
    initBram  := [],
    bramWrite := none,
    cells     := [.fdre 8, .fdre 8] }

/-- Buggy Verilog blocking (`=`) sequential update: evaluates `r1` using the
    already-overwritten `r0'`. -/
def buggyBlockingSwapStep (st : SyncState) : SyncState :=
  let r0' := maskU (st.regs.getD 1 0) 8
  let st1 : SyncState := { regs := setAt st.regs 0 r0', bram := st.bram }
  let r1' := maskU (st1.regs.getD 0 0) 8
  { regs := [r0', r1'], bram := st.bram }

theorem ce7_blocking_assign_breaks_verilog_equiv :
    let st0 : SyncState := { regs := [1, 2], bram := [] }
    (genLoopStep swapMod false true [] st0).regs = [2, 1] ∧
    (buggyBlockingSwapStep st0).regs = [2, 2] ∧
    (buggyBlockingSwapStep st0).regs ≠ (genLoopStep swapMod false true [] st0).regs := by
  decide

/-- CE8 (Host Port & Floating-Point Rejection): Host `stdio` ports and floating-point
    operations are rejected fail-closed with `.hostPortRejected` and `.floatOpRejected`. -/
theorem ce8_host_port_and_float_rejected :
    lowerGenLoopToVerilog
      { macBramMod325 with
        profile := { macBramMod325.profile with portKind := .stdio } }
      = .error .hostPortRejected ∧
    lowerGenLoopToVerilog
      { macBramMod325 with
        profile := { macBramMod325.profile with hasFloatOp := true } }
      = .error .floatOpRejected :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    PART 8: MASTER COMBINED SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- Master End-to-End Soundness Theorem for OpenXC7 / Xilinx Kintex-7
    (`xc7k160t` / `xc7k325t`) FPGA RTL Lowering and Monotone Resource-Budget Safety:
    For every `GenLoopModule` with matched register reset/next-state banks that
    passes `lowerGenLoopToVerilog`, the emitted Verilog-2001 `always @(posedge clk)`
    module satisfies:
      1. Complete static admissibility (totality, no dynamic allocation, bounded
         positive loop, hardware-only port, no floats, bit-width & FIFO bounds),
      2. Combinational acyclicity (`CombAcyclic`),
      3. Cycle-accurate multi-cycle lockstep equivalence with the bounded pure-Zed
         generation loop for all input schedules and initial states,
      4. Synchronous reset determinism (power-on state erasure),
      5. `@cryptosafe` constant-time invariance (no secret branch/indexing), and
      6. Monotone LUT6 / FF / DSP48E1 / BRAM36 resource-budget safety on `v.part`
         and every larger Kintex-7 device (`partRank v.part ≤ partRank p₂`). -/
theorem master_openxc7_kintex7_rtl_budget_sound
    (m : GenLoopModule) (v : VerilogRtlModule)
    (hlen : m.resetRegs.length = m.nextRegs.length)
    (hlow : lowerGenLoopToVerilog m = .ok v) :
    m.profile.isTotal = true ∧
    m.profile.hasDynAlloc = false ∧
    m.profile.hasUnboundedLoop = false ∧
    0 < m.profile.loopBound ∧
    CombAcyclic m.profile.combGraph ∧
    (m.profile.isCryptoSafe = true → m.profile.hasSecretBranchOrIdx = false) ∧
    (∀ (sched : List (Bool × Bool × List Nat)) (st : SyncState),
      runVerilogCycles v st sched = runGenLoopCycles m st sched) ∧
    (∀ (ce₁ ce₂ : Bool) (in₁ in₂ : List Nat) (st₁ st₂ : SyncState),
      (verilogStep v true ce₁ in₁ st₁).regs = (verilogStep v true ce₂ in₂ st₂).regs) ∧
    fitsDevice (verilogUsage v) v.part ∧
    (∀ p₂ : Kintex7Part, partRank v.part ≤ partRank p₂ → fitsDevice (verilogUsage v) p₂) := by
  have hinv := lowerGenLoopToVerilog_sound_invariants m v hlow
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1, ?_, ?_,
          hinv.2.2.2.2.2.2.2.2.2.2, ?_⟩
  · intro sched st
    exact runVerilogCycles_eq_runGenLoopCycles m v hlen hlow sched st
  · intro ce₁ ce₂ in₁ in₂ st₁ st₂
    exact verilogStep_reset_erases_regs v ce₁ ce₂ in₁ in₂ st₁ st₂
  · intro p₂ hr
    exact fitsDevice_part_mono hr hinv.2.2.2.2.2.2.2.2.2.2

end ZedVerify.OpenXc7Kintex7RtlBudgetSound

/-- info: 'ZedVerify.OpenXc7Kintex7RtlBudgetSound.master_openxc7_kintex7_rtl_budget_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7Kintex7RtlBudgetSound.master_openxc7_kintex7_rtl_budget_sound

/-- info: 'ZedVerify.OpenXc7Kintex7RtlBudgetSound.runVerilogCycles_eq_runGenLoopCycles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7Kintex7RtlBudgetSound.runVerilogCycles_eq_runGenLoopCycles

/-- info: 'ZedVerify.OpenXc7Kintex7RtlBudgetSound.lowered_prefix_and_upgrade_budget_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7Kintex7RtlBudgetSound.lowered_prefix_and_upgrade_budget_safe

/-- info: 'ZedVerify.OpenXc7Kintex7RtlBudgetSound.ce1_comb_cycle_not_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OpenXc7Kintex7RtlBudgetSound.ce1_comb_cycle_not_acyclic
