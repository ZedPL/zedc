/-
  Wave 64 — Synchronous Dataflow / Zed Generation-Loop Lowering to
  Synthesizable RTL (OpenXC7 / Kintex-7 LUT-FF Registers) Soundness
  (`verify/lean/BackendFpgaOpenXc7RtlLoweringSound.lean`).

  SCOPE & CODEBASE ALIGNMENT:
  Aligned directly with Zed's pure-Zed HDL / SDF synthesis backend:
    - `zed/backend/hdl/targets.zed`
        (`HDL_TARGET_FPGA_LUT6 = 1`, Kintex-7 / OpenXC7 LUT6 limits:
         `max_depth = 6`, `max_width = 64`, `max_fifo = 4096`, `dsp_width = 25`,
         exhaustive PortKind model matrix, fail-closed `hdl_check_admissible`,
         exact interval bit-width inference)
    - `zed/backend/hdl/graph.zed`
        (`HdlGraph` opcodes `INPUT/CONST/ADD/SUB/MUL/AND/OR/XOR/SHL/SHR/MUX/REG/OUTPUT/CMP_LT`,
         `hdl_op_logic_depth`, `hdl_op_arity`, effective clock-cycle delay
         `Delta(e) >= 1` on `REG` / positive-delay edges vs. `Delta(e) == 0`
         on combinational wires, Kahn topological sort & exact zero-delay cycle
         witness detector)
    - `zed/backend/hdl/pipeline.zed`
        (`HdlSchedule`, `TraceOrderCert` hyperplane wavefront retiming
         `t(x) = w . x`, `w . d_k >= 1`, retimed edge delay
         `Delta_r(e) = Delta(e) + r(dst) - r(src)`, stage combinational depth DP)
    - `zed/backend/hdl/verilog.zed`
        (`hdl_mask_u`, `always_comb` / `assign` latch-free combinational emission,
         `always_ff @(posedge clk or negedge rst_n)` active-low reset &
         non-blocking `<=` simultaneous flip-flop update, pipeline shift
         registers `pipe_e<e>_s<s>`)
    - `zed/backend/hdl_full/sdf_types.zed` & `sdf_sv_emit.zed`
        (`SdfActor`, `SdfChannel`, `SdfGraph`, forward/backward bit-width
         inference, synchronous dataflow actors & cycle-accurate RTL semantics).

  FORMALIZED PARTS:
    Part 1: OpenXC7 / Kintex-7 Target Profile, Static Admissibility Gates,
            and Exact Masked Bit-Vector Word Arithmetic (`maskU`, `evalWordOp`).
    Part 2: Zed Synchronous Generation-Loop AST & Cycle-Exact Operational
            Semantics (`GenExpr`, `GenLoopProg`, `genResetState`, `genStep`,
            `genOutputs`, `genRun`) with State Canonicity & Order Independence.
    Part 3: Synthesizable OpenXC7 / Kintex-7 LUT-FF RTL Netlist IR, Zero-Delay
            Combinational Dependency Graph, Topological Rank Certificates,
            Combinational Acyclicity (`CombAcyclic`), LUT6 Depth Bounds, and
            Retiming Cycle-Delay Invariance.
    Part 4: Cycle-Accurate RTL Semantics (`CombConsistent`, `evalCombOrdered`),
            Constructive Existence & Uniqueness of the Combinational Fixed
            Point under Acyclicity, and Non-Blocking `always_ff` Clock Transitions.
    Part 5: Reset Determinism Theorems — Complete Power-On Unknown (`X`-State)
            Erasure, Reset Idempotence, Multi-Cycle Post-Reset Determinism,
            and Mid-Run Reset Re-Entry Determinism.
    Part 6: Verified Generation-Loop to OpenXC7 LUT-FF RTL Lowering Compiler
            (`lowerGenLoopToRtl`) — Unconditional Combinational Acyclicity,
            Expression Simulation, Single-Cycle Commutation, Output Equivalence,
            and Master Multi-Cycle State-Transition Bisimulation.
    Part 7: Concrete Counterexample Refutation Theorems (CE1–CE6) proving why
            zero-delay combinational loops, omitted resets, blocking sequential
            updates, host/float/overflow admissibility violations, unmasked
            arithmetic, and uncut deep LUT chains break soundness.
    Part 8: Kernel-Checked Executable Positive Witness Suite (`rfl` / `decide`)
            and Master Combined Soundness Theorem.

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: pure total definitions and constructive kernel
  proofs only (zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `unsafe`, zero `partial`, zero warnings).
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.BackendFpgaOpenXc7RtlLoweringSound

/-! ============================================================================
    PART 1: OPENXC7 / KINTEX-7 TARGET PROFILE, ADMISSIBILITY, & WORD ARITHMETIC
    ============================================================================ -/

/-- Hardware synthesis target matching `zed/backend/hdl/targets.zed`. -/
inductive FpgaTarget where
  | kintex7Lut6  : FpgaTarget  -- OpenXC7 / Xilinx 7-Series Kintex-7 (LUT6 + FDCE/FDRE)
  | asicStdCell  : FpgaTarget  -- Standard-cell ASIC synthesis
  | simVerilator : FpgaTarget  -- Verilator cycle-accurate simulation target
  deriving DecidableEq, Repr

/-- Target hardware resource and timing envelope (from `hdl/targets.zed`). -/
structure TargetLimits where
  maxCombDepth : Nat  -- Max LUT6/cell combinational logic depth per clock cycle
  maxWireBits  : Nat  -- Max wire bit-width
  maxFifoDepth : Nat  -- Max statically sized elastic FIFO depth
  dspWidth     : Nat  -- Native DSP multiplier slice width (DSP48E1 = 25-bit on XC7)
  lutInputs    : Nat  -- Native LUT input arity (6 on Kintex-7)
  supportsF64  : Bool -- Hardware targets are FPU-less (`false`)
  deriving DecidableEq, Repr

/-- Exact target limits table matching `HT` in `zed/backend/hdl/targets.zed`. -/
def targetLimits : FpgaTarget → TargetLimits
  | .kintex7Lut6  => { maxCombDepth := 6,  maxWireBits := 64,  maxFifoDepth := 4096,  dspWidth := 25, lutInputs := 6, supportsF64 := false }
  | .asicStdCell  => { maxCombDepth := 8,  maxWireBits := 128, maxFifoDepth := 2048,  dspWidth := 32, lutInputs := 4, supportsF64 := false }
  | .simVerilator => { maxCombDepth := 16, maxWireBits := 64,  maxFifoDepth := 16384, dspWidth := 64, lutInputs := 6, supportsF64 := false }

theorem kintex7_limits_exact :
    targetLimits .kintex7Lut6 =
      { maxCombDepth := 6, maxWireBits := 64, maxFifoDepth := 4096,
        dspWidth := 25, lutInputs := 6, supportsF64 := false } := rfl

theorem targetLimits_no_f64 (t : FpgaTarget) :
    (targetLimits t).supportsF64 = false := by
  cases t <;> rfl

theorem targetLimits_maxWireBits_pos (t : FpgaTarget) :
    0 < (targetLimits t).maxWireBits := by
  cases t <;> decide

theorem targetLimits_maxCombDepth_pos (t : FpgaTarget) :
    0 < (targetLimits t).maxCombDepth := by
  cases t <;> decide

/-- Exhaustive port capability kind matrix matching `hdl/targets.zed`. -/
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

/-- Only native SDF FIFO pins and hardware clocks are admissible on HDL targets. -/
def isAdmissiblePort : PortKind → Bool
  | .fifoPin => true
  | .clock   => true
  | _        => false

/-- Fail-closed hardware admissibility diagnostic atom matching `hdl_check_admissible`. -/
inductive AdmissibilityResult where
  | ok                  : FpgaTarget → AdmissibilityResult
  | nonTotalRejected    : AdmissibilityResult
  | dynamicAllocRejected : AdmissibilityResult
  | unboundedLoopRejected : AdmissibilityResult
  | hostPortRejected    : AdmissibilityResult
  | floatOpRejected     : AdmissibilityResult
  | bitWidthOverflow    : AdmissibilityResult
  | queueBoundExceeded  : AdmissibilityResult
  deriving DecidableEq, Repr

/-- Static-shape `--total` hardware admissibility gate (mirrors `hdl_check_admissible`). -/
def checkAdmissible
    (target : FpgaTarget)
    (isTotal : Bool)
    (hasDynAlloc : Bool)
    (hasUnboundedLoop : Bool)
    (portKind : PortKind)
    (hasFloatOp : Bool)
    (bitWidth : Nat)
    (queueDepth : Nat) : AdmissibilityResult :=
  let lim := targetLimits target
  if !isTotal then .nonTotalRejected
  else if hasDynAlloc then .dynamicAllocRejected
  else if hasUnboundedLoop then .unboundedLoopRejected
  else if !isAdmissiblePort portKind then .hostPortRejected
  else if hasFloatOp then .floatOpRejected
  else if bitWidth == 0 || bitWidth > lim.maxWireBits then .bitWidthOverflow
  else if queueDepth > lim.maxFifoDepth then .queueBoundExceeded
  else .ok target

/-- Soundness of `checkAdmissible`: acceptance implies every static hardware invariant. -/
theorem checkAdmissible_sound
    {target : FpgaTarget} {isTotal hasDynAlloc hasUnboundedLoop hasFloatOp : Bool}
    {portKind : PortKind} {bitWidth queueDepth : Nat}
    (h : checkAdmissible target isTotal hasDynAlloc hasUnboundedLoop
           portKind hasFloatOp bitWidth queueDepth = .ok target) :
    isTotal = true ∧
    hasDynAlloc = false ∧
    hasUnboundedLoop = false ∧
    isAdmissiblePort portKind = true ∧
    hasFloatOp = false ∧
    1 ≤ bitWidth ∧
    bitWidth ≤ (targetLimits target).maxWireBits ∧
    queueDepth ≤ (targetLimits target).maxFifoDepth := by
  unfold checkAdmissible at h
  cases isTotal <;> simp at h
  cases hasDynAlloc <;> simp at h
  cases hasUnboundedLoop <;> simp at h
  cases hpk : isAdmissiblePort portKind <;> simp [hpk] at h
  cases hasFloatOp <;> simp at h
  by_cases hw0 : bitWidth = 0
  · simp [hw0] at h
  · by_cases hwm : bitWidth > (targetLimits target).maxWireBits
    · simp [hw0, hwm] at h
    · by_cases hqm : queueDepth > (targetLimits target).maxFifoDepth
      · simp [hw0, hwm, hqm] at h
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.pos_of_ne_zero hw0, Nat.le_of_not_lt hwm, Nat.le_of_not_lt hqm⟩

/-- Completeness of `checkAdmissible`: satisfying all invariants yields `.ok target`. -/
theorem checkAdmissible_complete
    {target : FpgaTarget} {portKind : PortKind} {bitWidth queueDepth : Nat}
    (hp : isAdmissiblePort portKind = true)
    (hw1 : 1 ≤ bitWidth)
    (hw2 : bitWidth ≤ (targetLimits target).maxWireBits)
    (hq : queueDepth ≤ (targetLimits target).maxFifoDepth) :
    checkAdmissible target true false false portKind false bitWidth queueDepth = .ok target := by
  unfold checkAdmissible
  have hw0 : (bitWidth == 0) = false := by
    cases bitWidth with
    | zero => omega
    | succ _ => rfl
  have hwm : ¬ (bitWidth > (targetLimits target).maxWireBits) := Nat.not_lt.mpr hw2
  have hqm : ¬ (queueDepth > (targetLimits target).maxFifoDepth) := Nat.not_lt.mpr hq
  simp [hp, hw0, hwm, hqm]

/-- Exact unsigned bit-width masking (`hdl_mask_u` in `zed/backend/hdl/verilog.zed`). -/
def maskU (w : Nat) (v : Nat) : Nat :=
  if w == 0 then 0 else v % (2 ^ w)

theorem maskU_zero_width (v : Nat) : maskU 0 v = 0 := rfl

theorem maskU_pos_eq {w : Nat} (hw : 0 < w) (v : Nat) :
    maskU w v = v % (2 ^ w) := by
  unfold maskU
  have hne : (w == 0) = false := by
    cases w with
    | zero => omega
    | succ _ => rfl
  simp [hne]

theorem two_pow_pos (w : Nat) : 0 < 2 ^ w :=
  Nat.pow_pos (by decide : 0 < 2)

theorem maskU_lt {w : Nat} (hw : 0 < w) (v : Nat) :
    maskU w v < 2 ^ w := by
  rw [maskU_pos_eq hw]
  exact Nat.mod_lt v (two_pow_pos w)

theorem maskU_of_lt {w v : Nat} (hw : 0 < w) (hv : v < 2 ^ w) :
    maskU w v = v := by
  rw [maskU_pos_eq hw]
  exact Nat.mod_eq_of_lt hv

theorem maskU_idem (w v : Nat) :
    maskU w (maskU w v) = maskU w v := by
  cases w with
  | zero => rfl
  | succ k =>
    have hw : 0 < k + 1 := Nat.succ_pos k
    rw [maskU_pos_eq hw, maskU_pos_eq hw]
    exact Nat.mod_mod v (2 ^ (k + 1))

theorem maskU_zero (w : Nat) :
    maskU w 0 = 0 := by
  cases w with
  | zero => rfl
  | succ k =>
    rw [maskU_pos_eq (Nat.succ_pos k)]
    exact Nat.zero_mod _

theorem maskU_add_left (w a b : Nat) :
    maskU w (maskU w a + b) = maskU w (a + b) := by
  cases w with
  | zero => rfl
  | succ k =>
    have hw : 0 < k + 1 := Nat.succ_pos k
    rw [maskU_pos_eq hw, maskU_pos_eq hw, maskU_pos_eq hw]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem maskU_add_right (w a b : Nat) :
    maskU w (a + maskU w b) = maskU w (a + b) := by
  rw [Nat.add_comm a (maskU w b), maskU_add_left, Nat.add_comm b a]

theorem maskU_mul_left (w a b : Nat) :
    maskU w (maskU w a * b) = maskU w (a * b) := by
  cases w with
  | zero => rfl
  | succ k =>
    have hw : 0 < k + 1 := Nat.succ_pos k
    rw [maskU_pos_eq hw, maskU_pos_eq hw, maskU_pos_eq hw]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem maskU_mul_right (w a b : Nat) :
    maskU w (a * maskU w b) = maskU w (a * b) := by
  rw [Nat.mul_comm a (maskU w b), maskU_mul_left, Nat.mul_comm b a]

/-- Binary hardware ALU/bitwise operator tag matching `HDL_OP_ADD..HDL_OP_XOR`. -/
inductive HwBinOp where
  | add    : HwBinOp
  | sub    : HwBinOp
  | mul    : HwBinOp
  | bitAnd : HwBinOp
  | bitOr  : HwBinOp
  | bitXor : HwBinOp
  deriving DecidableEq, Repr

/-- Constant shift operator tag matching `HDL_OP_SHL` / `HDL_OP_SHR`. -/
inductive HwShiftOp where
  | shl : HwShiftOp
  | shr : HwShiftOp
  deriving DecidableEq, Repr

/-- Exact `w`-bit unsigned hardware binary operator evaluation (two's-complement
    wrapping subtraction via `(a + (2^w - b % 2^w)) % 2^w`). -/
def evalHwBinOp (op : HwBinOp) (w a b : Nat) : Nat :=
  let a' := maskU w a
  let b' := maskU w b
  match op with
  | .add    => maskU w (a' + b')
  | .sub    => maskU w (a' + (2 ^ w - b'))
  | .mul    => maskU w (a' * b')
  | .bitAnd => maskU w (a' &&& b')
  | .bitOr  => maskU w (a' ||| b')
  | .bitXor => maskU w (a' ^^^ b')

/-- Exact `w`-bit unsigned hardware constant shift evaluation. -/
def evalHwShiftOp (op : HwShiftOp) (w a sh : Nat) : Nat :=
  let a' := maskU w a
  match op with
  | .shl => maskU w (a' * (2 ^ sh))
  | .shr => maskU w (a' / (2 ^ sh))

/-- Exact `w`-bit 3-input multiplexer evaluation (`sel != 0 ? t : f`). -/
def evalHwMux (w sel t f : Nat) : Nat :=
  if sel != 0 then maskU w t else maskU w f

/-- Exact `w`-bit unsigned less-than comparator (`(a < b) ? 1 : 0`, masked to `w`). -/
def evalHwCmpLt (w a b : Nat) : Nat :=
  if a < b then maskU w 1 else 0

theorem evalHwBinOp_canonical {op : HwBinOp} {w : Nat} (hw : 0 < w) (a b : Nat) :
    evalHwBinOp op w a b < 2 ^ w := by
  cases op <;> exact maskU_lt hw _

theorem evalHwBinOp_mask_idempotent (op : HwBinOp) (w a b : Nat) :
    maskU w (evalHwBinOp op w a b) = evalHwBinOp op w a b := by
  cases op <;> exact maskU_idem w _

theorem evalHwBinOp_pre_mask (op : HwBinOp) (w a b : Nat) :
    evalHwBinOp op w (maskU w a) (maskU w b) = evalHwBinOp op w a b := by
  unfold evalHwBinOp
  simp [maskU_idem]

theorem evalHwShiftOp_canonical {op : HwShiftOp} {w : Nat} (hw : 0 < w) (a sh : Nat) :
    evalHwShiftOp op w a sh < 2 ^ w := by
  cases op <;> exact maskU_lt hw _

theorem evalHwShiftOp_mask_idempotent (op : HwShiftOp) (w a sh : Nat) :
    maskU w (evalHwShiftOp op w a sh) = evalHwShiftOp op w a sh := by
  cases op <;> exact maskU_idem w _

theorem evalHwShiftOp_pre_mask (op : HwShiftOp) (w a sh : Nat) :
    evalHwShiftOp op w (maskU w a) sh = evalHwShiftOp op w a sh := by
  unfold evalHwShiftOp
  simp [maskU_idem]

theorem evalHwMux_canonical {w : Nat} (hw : 0 < w) (sel t f : Nat) :
    evalHwMux w sel t f < 2 ^ w := by
  unfold evalHwMux
  split <;> exact maskU_lt hw _

theorem evalHwMux_mask_idempotent (w sel t f : Nat) :
    maskU w (evalHwMux w sel t f) = evalHwMux w sel t f := by
  unfold evalHwMux
  split <;> exact maskU_idem w _

theorem evalHwCmpLt_canonical {w : Nat} (hw : 0 < w) (a b : Nat) :
    evalHwCmpLt w a b < 2 ^ w := by
  unfold evalHwCmpLt
  split
  · exact maskU_lt hw 1
  · exact two_pow_pos w

theorem evalHwCmpLt_mask_idempotent (w a b : Nat) :
    maskU w (evalHwCmpLt w a b) = evalHwCmpLt w a b := by
  unfold evalHwCmpLt
  split
  · exact maskU_idem w 1
  · exact maskU_zero w

/-- Combinational LUT6 logic depth cost per hardware binary operator (`mul` = 2,
    ALU/bitwise = 1), matching `hdl_op_logic_depth` in `zed/backend/hdl/graph.zed`. -/
def hwBinOpDepth : HwBinOp → Nat
  | .mul => 2
  | _    => 1

theorem hwBinOpDepth_pos (op : HwBinOp) : 1 ≤ hwBinOpDepth op := by
  cases op <;> decide

theorem hwBinOpDepth_le_two (op : HwBinOp) : hwBinOpDepth op ≤ 2 := by
  cases op <;> decide

/-! ============================================================================
    PART 2: ZED SYNCHRONOUS GENERATION-LOOP SEMANTICS (`GenLoopProg`)
    ============================================================================ -/

/-- Pure combinational expression inside a Zed synchronous generation loop
    (`loop { initial .s_i = init_i; s_i' = expr_i(s, in); }`).
    Every expression node carries its statically inferred hardware bit-width `w`. -/
inductive GenExpr where
  | regVar (regId : Nat) (w : Nat) : GenExpr
  | inPort (portId : Nat) (w : Nat) : GenExpr
  | constLit (w : Nat) (val : Nat) : GenExpr
  | binOp (op : HwBinOp) (w : Nat) (lhs rhs : GenExpr) : GenExpr
  | shiftOp (op : HwShiftOp) (w : Nat) (arg : GenExpr) (sh : Nat) : GenExpr
  | mux (w : Nat) (sel tVal fVal : GenExpr) : GenExpr
  | cmpLt (w : Nat) (lhs rhs : GenExpr) : GenExpr
  deriving DecidableEq, Repr

/-- Statically inferred output bit-width of a `GenExpr`. -/
def GenExpr.width : GenExpr → Nat
  | .regVar _ w      => w
  | .inPort _ w      => w
  | .constLit w _    => w
  | .binOp _ w _ _   => w
  | .shiftOp _ w _ _ => w
  | .mux w _ _ _     => w
  | .cmpLt w _ _     => w

/-- Combinational LUT6 logic depth of a `GenExpr`. -/
def GenExpr.combDepth : GenExpr → Nat
  | .regVar _ _      => 0
  | .inPort _ _      => 0
  | .constLit _ _    => 0
  | .binOp op _ l r  => max l.combDepth r.combDepth + hwBinOpDepth op
  | .shiftOp _ _ a _ => a.combDepth + 1
  | .mux _ s t f     => max s.combDepth (max t.combDepth f.combDepth) + 1
  | .cmpLt _ l r     => max l.combDepth r.combDepth + 1

/-- Number of RTL nodes emitted when lowering a `GenExpr` to a DAG/tree. -/
def GenExpr.nodeCount : GenExpr → Nat
  | .regVar _ _      => 0  -- References existing `dffReg` node directly!
  | .inPort _ _      => 1
  | .constLit _ _    => 1
  | .binOp _ _ l r   => l.nodeCount + r.nodeCount + 1
  | .shiftOp _ _ a _ => a.nodeCount + 1
  | .mux _ s t f     => s.nodeCount + t.nodeCount + f.nodeCount + 1
  | .cmpLt _ l r     => l.nodeCount + r.nodeCount + 1

/-- Register state environment (`regId -> current cycle value`). -/
abbrev StateEnv := Nat → Nat

/-- Primary input environment (`portId -> current cycle input value`). -/
abbrev InputEnv := Nat → Nat

/-- Pure combinational evaluation of a `GenExpr` in pre-edge state `st` and inputs `inp`. -/
def evalGenExpr (st : StateEnv) (inp : InputEnv) : GenExpr → Nat
  | .regVar r w      => maskU w (st r)
  | .inPort p w      => maskU w (inp p)
  | .constLit w v    => maskU w v
  | .binOp op w l r  => evalHwBinOp op w (evalGenExpr st inp l) (evalGenExpr st inp r)
  | .shiftOp op w a sh => evalHwShiftOp op w (evalGenExpr st inp a) sh
  | .mux w s t f     => evalHwMux w (evalGenExpr st inp s) (evalGenExpr st inp t) (evalGenExpr st inp f)
  | .cmpLt w l r     => evalHwCmpLt w (evalGenExpr st inp l) (evalGenExpr st inp r)

theorem evalGenExpr_mask_idempotent (st : StateEnv) (inp : InputEnv) (e : GenExpr) :
    maskU e.width (evalGenExpr st inp e) = evalGenExpr st inp e := by
  cases e with
  | regVar r w => exact maskU_idem w (st r)
  | inPort p w => exact maskU_idem w (inp p)
  | constLit w v => exact maskU_idem w v
  | binOp op w l r => exact evalHwBinOp_mask_idempotent op w _ _
  | shiftOp op w a sh => exact evalHwShiftOp_mask_idempotent op w _ sh
  | mux w s t f => exact evalHwMux_mask_idempotent w _ _ _
  | cmpLt w l r => exact evalHwCmpLt_mask_idempotent w _ _

theorem evalGenExpr_canonical (st : StateEnv) (inp : InputEnv) (e : GenExpr)
    (hw : 0 < e.width) :
    evalGenExpr st inp e < 2 ^ e.width := by
  rw [← evalGenExpr_mask_idempotent st inp e]
  exact maskU_lt hw _

/-- A single generation-loop state register (`initial .r = resetInit; r' = nextExpr`). -/
structure GenStateReg where
  regId     : Nat
  width     : Nat
  resetInit : Nat
  nextExpr  : GenExpr
  deriving DecidableEq, Repr

/-- A primary combinational output port of the generation loop. -/
structure GenOutput where
  portId  : Nat
  width   : Nat
  outExpr : GenExpr
  deriving DecidableEq, Repr

/-- Complete synchronous Zed generation-loop program. -/
structure GenLoopProg where
  regs : List GenStateReg
  outs : List GenOutput
  deriving DecidableEq, Repr

/-- Predicate that every `regVar r w` in `e` references a valid register ID `< numRegs`
    with matching width, and every subexpression has positive width `≤ maxW`. -/
def GenExpr.wf (regWidths : Nat → Option Nat) (maxW : Nat) : GenExpr → Prop
  | .regVar r w      => regWidths r = some w ∧ 1 ≤ w ∧ w ≤ maxW
  | .inPort _ w      => 1 ≤ w ∧ w ≤ maxW
  | .constLit w _    => 1 ≤ w ∧ w ≤ maxW
  | .binOp _ w l r   => 1 ≤ w ∧ w ≤ maxW ∧ l.wf regWidths maxW ∧ r.wf regWidths maxW
  | .shiftOp _ w a _ => 1 ≤ w ∧ w ≤ maxW ∧ a.wf regWidths maxW
  | .mux w s t f     => 1 ≤ w ∧ w ≤ maxW ∧ s.wf regWidths maxW ∧ t.wf regWidths maxW ∧ f.wf regWidths maxW
  | .cmpLt w l r     => 1 ≤ w ∧ w ≤ maxW ∧ l.wf regWidths maxW ∧ r.wf regWidths maxW

/-- Lookup a `GenStateReg` by index/ID in a register list. -/
def lookupGenReg (regs : List GenStateReg) (r : Nat) : Option GenStateReg :=
  regs.find? (fun reg => reg.regId == r)

/-- Width map induced by a list of generation-loop state registers. -/
def genRegWidthMap (regs : List GenStateReg) (r : Nat) : Option Nat :=
  (lookupGenReg regs r).map (fun reg => reg.width)

/-- Register IDs are canonically indexed `0, 1, ..., regs.length - 1`. -/
def RegsIndexed (regs : List GenStateReg) : Prop :=
  ∀ i (hi : i < regs.length), (regs[i]'hi).regId = i

/-- Well-formedness of a Zed generation-loop program for target `target`. -/
structure GenLoopWF (p : GenLoopProg) (target : FpgaTarget) : Prop where
  regsIndexed : RegsIndexed p.regs
  regWidthsOk : ∀ r ∈ p.regs, 1 ≤ r.width ∧ r.width ≤ (targetLimits target).maxWireBits
  nextExprsOk : ∀ r ∈ p.regs,
    r.nextExpr.width = r.width ∧
    r.nextExpr.wf (genRegWidthMap p.regs) (targetLimits target).maxWireBits
  outWidthsOk : ∀ o ∈ p.outs,
    1 ≤ o.width ∧ o.width ≤ (targetLimits target).maxWireBits ∧
    o.outExpr.width = o.width ∧
    o.outExpr.wf (genRegWidthMap p.regs) (targetLimits target).maxWireBits
  outPortsUnique : ∀ i j (hi : i < p.outs.length) (hj : j < p.outs.length),
    (p.outs[i]'hi).portId = (p.outs[j]'hj).portId → i = j

/-- Helper: when `RegsIndexed regs`, `lookupGenReg regs i` returns `some regs[i]`. -/
theorem lookupGenReg_of_indexed {regs : List GenStateReg} (hIdx : RegsIndexed regs)
    {i : Nat} (hi : i < regs.length) :
    lookupGenReg regs i = some (regs[i]'hi) := by
  unfold lookupGenReg
  suffices ∀ (k : Nat) (xs : List GenStateReg),
      (∀ j (hj : j < xs.length), (xs[j]'hj).regId = k + j) →
      ∀ (m : Nat) (hm : m < xs.length),
      xs.find? (fun reg => reg.regId == k + m) = some (xs[m]'hm) by
    have h := this 0 regs (by intro j hj; simpa using hIdx j hj) i hi
    simpa using h
  intro k xs
  induction xs generalizing k with
  | nil => intro _ m hm; cases hm
  | cons hd tl ih =>
    intro hAll m hm
    cases m with
    | zero =>
      have h0 : hd.regId = k := by simpa using hAll 0 (Nat.succ_pos _)
      simp [List.find?, h0]
    | succ m' =>
      have h0 : hd.regId = k := by simpa using hAll 0 (Nat.succ_pos _)
      have hne : (hd.regId == k + (m' + 1)) = false := by
        rw [h0]
        exact beq_false_of_ne (by omega)
      simp only [List.find?, hne]
      have hTl : ∀ j (hj : j < tl.length), (tl[j]'hj).regId = (k + 1) + j := by
        intro j hj
        have h := hAll (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hRec := ih (k + 1) hTl m' (Nat.lt_of_succ_lt_succ hm)
      have hEq : k + 1 + m' = k + (m' + 1) := by omega
      rw [hEq] at hRec
      exact hRec

/-- Helper: when `RegsIndexed regs`, `lookupGenReg regs r = none` for `r ≥ regs.length`. -/
theorem lookupGenReg_none_of_ge {regs : List GenStateReg} (hIdx : RegsIndexed regs)
    {r : Nat} (hr : regs.length ≤ r) :
    lookupGenReg regs r = none := by
  unfold lookupGenReg
  suffices ∀ (k : Nat) (xs : List GenStateReg),
      (∀ j (hj : j < xs.length), (xs[j]'hj).regId = k + j) →
      ∀ (r : Nat), k + xs.length ≤ r →
      xs.find? (fun reg => reg.regId == r) = none by
    exact this 0 regs (by intro j hj; simpa using hIdx j hj) r (by simpa using hr)
  intro k xs
  induction xs generalizing k with
  | nil => intro _ _ _; rfl
  | cons hd tl ih =>
    intro hAll r hr
    have h0 : hd.regId = k := by simpa using hAll 0 (Nat.succ_pos _)
    have hne : (hd.regId == r) = false := by
      rw [h0]
      exact beq_false_of_ne (by simp at hr; omega)
    simp only [List.find?, hne]
    apply ih (k + 1)
    · intro j hj
      have h := hAll (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · simp at hr; omega

/-- Synchronous reset state of a Zed generation loop: every register `r` gets
    `maskU r.width r.resetInit`, and non-existent register IDs read `0`. -/
def genResetState (p : GenLoopProg) : StateEnv :=
  fun r =>
    match lookupGenReg p.regs r with
    | some reg => maskU reg.width reg.resetInit
    | none     => 0

/-- Single-cycle **simultaneous** generation-loop transition: every register `r'`
    is evaluated in the pre-edge state `st` and current cycle inputs `inp`. -/
def genStep (p : GenLoopProg) (st : StateEnv) (inp : InputEnv) : StateEnv :=
  fun r =>
    match lookupGenReg p.regs r with
    | some reg => maskU reg.width (evalGenExpr st inp reg.nextExpr)
    | none     => 0

/-- Primary combinational outputs of a Zed generation loop at state `st` and inputs `inp`. -/
def genOutputs (p : GenLoopProg) (st : StateEnv) (inp : InputEnv) : Nat → Nat :=
  fun portId =>
    match p.outs.find? (fun o => o.portId == portId) with
    | some o => maskU o.width (evalGenExpr st inp o.outExpr)
    | none   => 0

/-- Multi-cycle synchronous execution of a Zed generation loop starting from
    `genResetState p` at cycle `0`. -/
def genRun (p : GenLoopProg) (trace : Nat → InputEnv) : Nat → StateEnv
  | 0     => genResetState p
  | t + 1 => genStep p (genRun p trace t) (trace t)

theorem genRun_zero (p : GenLoopProg) (trace : Nat → InputEnv) :
    genRun p trace 0 = genResetState p := rfl

theorem genRun_succ (p : GenLoopProg) (trace : Nat → InputEnv) (t : Nat) :
    genRun p trace (t + 1) = genStep p (genRun p trace t) (trace t) := rfl

/-- Reset state is canonical: every declared register holds a value `< 2^w`. -/
theorem genResetState_canonical {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) {i : Nat} (hi : i < p.regs.length) :
    genResetState p i < 2 ^ (p.regs[i]'hi).width := by
  unfold genResetState
  rw [lookupGenReg_of_indexed hwf.regsIndexed hi]
  have hw := (hwf.regWidthsOk (p.regs[i]'hi) (List.getElem_mem hi)).1
  exact maskU_lt hw _

/-- Single-cycle transition preserves bit-width canonicity for every register. -/
theorem genStep_canonical {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) (st : StateEnv) (inp : InputEnv)
    {i : Nat} (hi : i < p.regs.length) :
    genStep p st inp i < 2 ^ (p.regs[i]'hi).width := by
  unfold genStep
  rw [lookupGenReg_of_indexed hwf.regsIndexed hi]
  have hw := (hwf.regWidthsOk (p.regs[i]'hi) (List.getElem_mem hi)).1
  exact maskU_lt hw _

/-- Multi-cycle bit-width canonicity invariant: for all `t : Nat`, every register
    remains strictly within `[0, 2^w)`. -/
theorem genRun_canonical {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) (trace : Nat → InputEnv) (t : Nat)
    {i : Nat} (hi : i < p.regs.length) :
    genRun p trace t i < 2 ^ (p.regs[i]'hi).width := by
  cases t with
  | zero => exact genResetState_canonical hwf hi
  | succ k => exact genStep_canonical hwf (genRun p trace k) (trace k) hi

/-- Extensionality of `evalGenExpr`: if two state environments agree on all
    registers referenced by a well-formed expression (modulo their widths),
    they produce the exact same value. -/
theorem evalGenExpr_ext {regWidths : Nat → Option Nat} {maxW : Nat}
    {st1 st2 : StateEnv} {inp : InputEnv} {e : GenExpr}
    (hwf : e.wf regWidths maxW)
    (hAgree : ∀ r w, regWidths r = some w → maskU w (st1 r) = maskU w (st2 r)) :
    evalGenExpr st1 inp e = evalGenExpr st2 inp e := by
  induction e with
  | regVar r w =>
    exact hAgree r w hwf.1
  | inPort p w => rfl
  | constLit w v => rfl
  | binOp op w l r ihl ihr =>
    rcases hwf with ⟨_, _, hl, hr⟩
    simp only [evalGenExpr, ihl hl, ihr hr]
  | shiftOp op w a sh iha =>
    rcases hwf with ⟨_, _, ha⟩
    simp only [evalGenExpr, iha ha]
  | mux w s t f ihs iht ihf =>
    rcases hwf with ⟨_, _, hs, ht, hf⟩
    simp only [evalGenExpr, ihs hs, iht ht, ihf hf]
  | cmpLt w l r ihl ihr =>
    rcases hwf with ⟨_, _, hl, hr⟩
    simp only [evalGenExpr, ihl hl, ihr hr]

/-- Simultaneous transition extensionality: `genStep` depends only on masked values
    of declared registers. -/
theorem genStep_ext {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) {st1 st2 : StateEnv} (inp : InputEnv)
    (hAgree : ∀ r ∈ p.regs, maskU r.width (st1 r.regId) = maskU r.width (st2 r.regId)) :
    genStep p st1 inp = genStep p st2 inp := by
  funext r
  unfold genStep
  cases hL : lookupGenReg p.regs r with
  | none => rfl
  | some reg =>
    have hMem : reg ∈ p.regs := List.mem_of_find?_eq_some hL
    have hExprWf := (hwf.nextExprsOk reg hMem).2
    have hEq := evalGenExpr_ext (st1 := st1) (st2 := st2) (inp := inp) hExprWf (by
      intro rid w hW
      unfold genRegWidthMap at hW
      cases hL2 : lookupGenReg p.regs rid with
      | none => simp [hL2] at hW
      | some reg2 =>
        simp [hL2] at hW
        have hMem2 : reg2 ∈ p.regs := List.mem_of_find?_eq_some hL2
        have hId2 : reg2.regId = rid := by
          have hb := List.find?_some hL2
          exact beq_iff_eq.mp hb
        rw [← hW, ← hId2]
        exact hAgree reg2 hMem2)
    simp only [hEq]

/-! ============================================================================
    PART 3: SYNTHESIZABLE OPENXC7 / KINTEX-7 LUT-FF RTL NETLIST & ACYCLICITY
    ============================================================================ -/

/-- OpenXC7 / Kintex-7 synthesizable RTL primitive node kind.
    Combinational nodes map to LUT6 / CARRY4 / DSP48E1 slices (`Delta = 0`);
    `dffReg` maps to a synchronous Kintex-7 `FDCE`/`FDRE` flip-flop (`Delta = 1`). -/
inductive RtlNodeKind where
  | inPort   (portId : Nat) : RtlNodeKind
  | constLit (val : Nat) : RtlNodeKind
  | lutBin   (op : HwBinOp) (lhs rhs : Nat) : RtlNodeKind
  | lutShift (op : HwShiftOp) (arg : Nat) (sh : Nat) : RtlNodeKind
  | lutMux   (sel tNode fNode : Nat) : RtlNodeKind
  | lutCmpLt (lhs rhs : Nat) : RtlNodeKind
  | dffReg   (dNode : Nat) (resetVal : Nat) : RtlNodeKind
  | outPort  (portId : Nat) (srcNode : Nat) : RtlNodeKind
  deriving DecidableEq, Repr

/-- Single RTL netlist node with unique ID, bit-width, and primitive kind. -/
structure RtlNode where
  id    : Nat
  width : Nat
  kind  : RtlNodeKind
  deriving DecidableEq, Repr

/-- Synthesizable RTL netlist targeted at an `FpgaTarget` (OpenXC7 Kintex-7). -/
structure RtlNetlist where
  nodes  : List RtlNode
  target : FpgaTarget
  deriving DecidableEq, Repr

/-- Lookup an `RtlNode` by ID. -/
def lookupNode (net : RtlNetlist) (id : Nat) : Option RtlNode :=
  net.nodes.find? (fun nd => nd.id == id)

/-- Combinational (zero-delay, `Delta == 0`) fan-in node IDs of an `RtlNodeKind`.
    Crucially, `dffReg` has **empty** combinational fan-in because its `dNode`
    edge crosses a clock boundary (`Delta = 1`, matching `hdl_edge_clock_delay`
    in `zed/backend/hdl/graph.zed`). -/
def combFanIn : RtlNodeKind → List Nat
  | .inPort _          => []
  | .constLit _        => []
  | .lutBin _ l r      => [l, r]
  | .lutShift _ a _    => [a]
  | .lutMux s t f      => [s, t, f]
  | .lutCmpLt l r      => [l, r]
  | .dffReg _ _        => []   -- Clock-edge barrier: Delta(dNode -> dffReg) = 1!
  | .outPort _ src     => [src]

/-- Sequential (positive-delay, `Delta == 1`) fan-in of an `RtlNodeKind`. -/
def regFanIn : RtlNodeKind → Option Nat
  | .dffReg d _ => some d
  | _           => none

/-- Intrinsic LUT6 combinational logic depth of a single RTL primitive
    (matching `hdl_op_logic_depth` in `zed/backend/hdl/graph.zed`). -/
def rtlNodeDepthCost : RtlNodeKind → Nat
  | .inPort _       => 0
  | .constLit _     => 0
  | .dffReg _ _     => 0
  | .outPort _ _    => 0
  | .lutBin op _ _  => hwBinOpDepth op
  | .lutShift _ _ _ => 1
  | .lutMux _ _ _   => 1
  | .lutCmpLt _ _   => 1

/-- Directed zero-delay combinational dependency `u -> v` (`Delta(u -> v) = 0`):
    node `v` exists in `net` and `u` is in `combFanIn v.kind`. -/
def CombDep (net : RtlNetlist) (u v : Nat) : Prop :=
  ∃ nd, lookupNode net v = some nd ∧ u ∈ combFanIn nd.kind

/-- Directed registered dependency `u -> v` (`Delta(u -> v) = 1`):
    node `v` is a `dffReg` with `dNode = u`. -/
def RegDep (net : RtlNetlist) (u v : Nat) : Prop :=
  ∃ nd resetVal, lookupNode net v = some nd ∧ nd.kind = .dffReg u resetVal

/-- Non-empty directed path of zero-delay combinational edges (`Delta = 0`). -/
inductive CombPath (net : RtlNetlist) : Nat → Nat → Prop where
  | single {u v : Nat} : CombDep net u v → CombPath net u v
  | step   {u v w : Nat} : CombDep net u v → CombPath net v w → CombPath net u w

/-- Transitivity of zero-delay combinational paths. -/
theorem CombPath.trans {net : RtlNetlist} {u v w : Nat}
    (h1 : CombPath net u v) (h2 : CombPath net v w) :
    CombPath net u w := by
  induction h1 with
  | single h => exact .step h h2
  | step h _ ih => exact .step h (ih h2)

/-- **Combinational Acyclicity**: there is no zero-delay cycle (`Delta(C) == 0`)
    anywhere in the RTL netlist. -/
def CombAcyclic (net : RtlNetlist) : Prop :=
  ∀ u : Nat, ¬ CombPath net u u

/-- Every `dffReg` node acts as a strict combinational barrier: no zero-delay
    dependency can ever enter a flip-flop! -/
theorem dffReg_blocks_combDep {net : RtlNetlist} {u v d resetVal : Nat}
    {nd : RtlNode}
    (hLookup : lookupNode net v = some nd)
    (hReg : nd.kind = .dffReg d resetVal) :
    ¬ CombDep net u v := by
  intro ⟨nd', hL', hMem⟩
  rw [hLookup] at hL'
  injection hL' with hEq
  subst hEq
  rw [hReg] at hMem
  cases hMem

/-- Topological rank certificate: `rank` strictly increases along every
    zero-delay combinational edge `u -> v`. -/
def HasTopoRank (net : RtlNetlist) (rank : Nat → Nat) : Prop :=
  ∀ u v, CombDep net u v → rank u < rank v

/-- Along any zero-delay combinational path, a topological rank strictly increases. -/
theorem combPath_rank_lt {net : RtlNetlist} {rank : Nat → Nat}
    (hRank : HasTopoRank net rank) {u v : Nat} (hp : CombPath net u v) :
    rank u < rank v := by
  induction hp with
  | single h => exact hRank _ _ h
  | step h _ ih => exact Nat.lt_trans (hRank _ _ h) ih

/-- **Fundamental Acyclicity Certificate Theorem**: existence of ANY topological
    rank function proves `CombAcyclic net`! -/
theorem combAcyclic_of_hasTopoRank {net : RtlNetlist} {rank : Nat → Nat}
    (hRank : HasTopoRank net rank) :
    CombAcyclic net := by
  intro u hp
  have hlt := combPath_rank_lt hRank hp
  exact Nat.lt_irrefl (rank u) hlt

/-- Strict node-ID ordering: every zero-delay combinational edge satisfies `u < v`. -/
def StrictIndexOrder (net : RtlNetlist) : Prop :=
  ∀ u v, CombDep net u v → u < v

theorem hasTopoRank_of_strictIndexOrder {net : RtlNetlist}
    (hOrd : StrictIndexOrder net) :
    HasTopoRank net id :=
  hOrd

theorem combAcyclic_of_strictIndexOrder {net : RtlNetlist}
    (hOrd : StrictIndexOrder net) :
    CombAcyclic net :=
  combAcyclic_of_hasTopoRank (hasTopoRank_of_strictIndexOrder hOrd)

/-- Executable O(V + E) combinational acyclicity checker verifying that every
    node's combinational fan-in has strictly smaller node ID. -/
def checkNodeStrictOrder (nd : RtlNode) : Bool :=
  (combFanIn nd.kind).all (fun u => u < nd.id)

def checkCombAcyclicByOrder (net : RtlNetlist) : Bool :=
  net.nodes.all checkNodeStrictOrder

/-- **Executable Acyclicity Checker Soundness**: if `checkCombAcyclicByOrder net = true`,
    then `net` is strictly ordered and provably combinational-loop-free! -/
theorem strictIndexOrder_of_check {net : RtlNetlist}
    (hChk : checkCombAcyclicByOrder net = true) :
    StrictIndexOrder net := by
  intro u v ⟨nd, hLookup, hIn⟩
  unfold lookupNode at hLookup
  have hMem : nd ∈ net.nodes := List.mem_of_find?_eq_some hLookup
  have hb := List.find?_some hLookup
  have hId : nd.id = v := beq_iff_eq.mp hb
  unfold checkCombAcyclicByOrder at hChk
  have hNd : checkNodeStrictOrder nd = true := List.all_eq_true.mp hChk nd hMem
  unfold checkNodeStrictOrder at hNd
  have hLt : decide (u < nd.id) = true := List.all_eq_true.mp hNd u hIn
  rw [hId] at hLt
  exact of_decide_eq_true hLt

theorem checkCombAcyclicByOrder_sound {net : RtlNetlist}
    (hChk : checkCombAcyclicByOrder net = true) :
    CombAcyclic net :=
  combAcyclic_of_strictIndexOrder (strictIndexOrder_of_check hChk)

/-- Combinational LUT6 depth certificate: `depth` upper-bounds the combinational
    logic depth of every node in `net` and stays within `target.maxCombDepth`. -/
def HasDepthCert (net : RtlNetlist) (depth : Nat → Nat) (maxD : Nat) : Prop :=
  (∀ nd ∈ net.nodes,
    rtlNodeDepthCost nd.kind ≤ depth nd.id ∧
    depth nd.id ≤ maxD ∧
    ∀ u ∈ combFanIn nd.kind, depth u + rtlNodeDepthCost nd.kind ≤ depth nd.id)

/-- Executable LUT6 depth checker given a proposed `depth` map. -/
def checkDepthCert (net : RtlNetlist) (depth : Nat → Nat) (maxD : Nat) : Bool :=
  net.nodes.all (fun nd =>
    decide (rtlNodeDepthCost nd.kind ≤ depth nd.id) &&
    decide (depth nd.id ≤ maxD) &&
    (combFanIn nd.kind).all (fun u => decide (depth u + rtlNodeDepthCost nd.kind ≤ depth nd.id)))

theorem checkDepthCert_sound {net : RtlNetlist} {depth : Nat → Nat} {maxD : Nat}
    (hChk : checkDepthCert net depth maxD = true) :
    HasDepthCert net depth maxD := by
  intro nd hMem
  unfold checkDepthCert at hChk
  have hNd := List.all_eq_true.mp hChk nd hMem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hNd
  exact ⟨hNd.1.1, hNd.1.2, hNd.2⟩

/-- Wavefront / Pipeline Retiming Potential (`zed/backend/hdl/pipeline.zed`):
    Given a directed weighted graph with non-negative clock-cycle delays `Delta(e)`
    and integer retiming potential `r : Nat → Int`, the retimed delay is
    `Delta_r(u -> v) = Delta(u -> v) + r(v) - r(u)`. -/
def retimedDelay (r : Nat → Int) (u v : Nat) (d : Int) : Int :=
  d + r v - r u

/-- Sum of edge delays along a directed edge list `[(u_0, v_0, d_0), ...]`. -/
def pathDelaySum : List (Nat × Nat × Int) → Int
  | []                => 0
  | (_, _, d) :: rest => d + pathDelaySum rest

/-- Sum of retimed edge delays along a directed edge list. -/
def retimedPathDelaySum (r : Nat → Int) : List (Nat × Nat × Int) → Int
  | []                => 0
  | (u, v, d) :: rest => retimedDelay r u v d + retimedPathDelaySum r rest

/-- Chained path predicate: consecutive edges connect end-to-end from `start` to `finish`. -/
inductive ChainedPath : Nat → Nat → List (Nat × Nat × Int) → Prop where
  | nil  (u : Nat) : ChainedPath u u []
  | cons {u v w : Nat} {d : Int} {rest : List (Nat × Nat × Int)} :
      ChainedPath v w rest → ChainedPath u w ((u, v, d) :: rest)

/-- Telescoping identity for retiming: along ANY chained path from `u` to `w`,
    `retimedPathDelaySum r path = pathDelaySum path + r w - r u`. -/
theorem retimedPathDelaySum_telescope (r : Nat → Int) {u w : Nat}
    {path : List (Nat × Nat × Int)} (hc : ChainedPath u w path) :
    retimedPathDelaySum r path = pathDelaySum path + r w - r u := by
  induction hc with
  | nil x =>
    simp [retimedPathDelaySum, pathDelaySum]
  | @cons x y z d rest _ ih =>
    simp only [retimedPathDelaySum, pathDelaySum, retimedDelay, ih]
    omega

/-- **Cycle-Delay Retiming Invariance Theorem**: for EVERY closed directed cycle
    `u ~> u` in an HDL netlist, ANY retiming potential `r` preserves the total
    register count around the cycle! Therefore, if a netlist has `Delta(C) >= 1`
    on every cycle before retiming and `Delta_r(e) >= 0` after retiming, it is
    guaranteed combinational-loop-free after retiming! -/
theorem retimedCycleDelaySum_invariant (r : Nat → Int) {u : Nat}
    {cycle : List (Nat × Nat × Int)} (hc : ChainedPath u u cycle) :
    retimedPathDelaySum r cycle = pathDelaySum cycle := by
  rw [retimedPathDelaySum_telescope r hc]
  omega

theorem retimed_cycle_positive_preserved (r : Nat → Int) {u : Nat}
    {cycle : List (Nat × Nat × Int)} (hc : ChainedPath u u cycle)
    (hPos : 1 ≤ pathDelaySum cycle) :
    1 ≤ retimedPathDelaySum r cycle := by
  rw [retimedCycleDelaySum_invariant r hc]
  exact hPos

/-! ============================================================================
    PART 4: CYCLE-ACCURATE RTL SEMANTICS & UNIQUE COMBINATIONAL FIXED POINT
    ============================================================================ -/

/-- Wire valuation mapping each RTL node ID to its steady-state combinational
    value within a clock cycle. -/
abbrev WireEnv := Nat → Nat

/-- Flip-flop Q-output state mapping each `dffReg` node ID to its latched value. -/
abbrev FfState := Nat → Nat

/-- Functional update on a total `Nat → Nat` map. -/
def updateFn (f : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun x => if x == k then v else f x

theorem updateFn_eq (f : Nat → Nat) (k v : Nat) :
    updateFn f k v k = v := by
  simp [updateFn]

theorem updateFn_ne (f : Nat → Nat) {k x : Nat} (v : Nat) (h : x ≠ k) :
    updateFn f k v x = f x := by
  unfold updateFn
  have hne : (x == k) = false := beq_false_of_ne h
  simp [hne]

/-- Local combinational evaluation equation for a single RTL node `nd` given
    pre-edge flip-flop state `ff`, primary inputs `inp`, and wire values `wires`. -/
def evalRtlNode (ff : FfState) (inp : InputEnv) (wires : WireEnv) (nd : RtlNode) : Nat :=
  match nd.kind with
  | .inPort p           => maskU nd.width (inp p)
  | .constLit v         => maskU nd.width v
  | .lutBin op l r      => evalHwBinOp op nd.width (wires l) (wires r)
  | .lutShift op a sh   => evalHwShiftOp op nd.width (wires a) sh
  | .lutMux s t f       => evalHwMux nd.width (wires s) (wires t) (wires f)
  | .lutCmpLt l r       => evalHwCmpLt nd.width (wires l) (wires r)
  | .dffReg _ _         => maskU nd.width (ff nd.id)
  | .outPort _ src      => maskU nd.width (wires src)

theorem evalRtlNode_mask_idempotent (ff : FfState) (inp : InputEnv) (wires : WireEnv) (nd : RtlNode) :
    maskU nd.width (evalRtlNode ff inp wires nd) = evalRtlNode ff inp wires nd := by
  cases h : nd.kind with
  | inPort p         => simp [evalRtlNode, h, maskU_idem]
  | constLit v       => simp [evalRtlNode, h, maskU_idem]
  | lutBin op l r    => simp [evalRtlNode, h, evalHwBinOp_mask_idempotent]
  | lutShift op a sh => simp [evalRtlNode, h, evalHwShiftOp_mask_idempotent]
  | lutMux s t f     => simp [evalRtlNode, h, evalHwMux_mask_idempotent]
  | lutCmpLt l r     => simp [evalRtlNode, h, evalHwCmpLt_mask_idempotent]
  | dffReg d rv      => simp [evalRtlNode, h, maskU_idem]
  | outPort p src    => simp [evalRtlNode, h, maskU_idem]

theorem evalRtlNode_canonical (ff : FfState) (inp : InputEnv) (wires : WireEnv) (nd : RtlNode)
    (hw : 0 < nd.width) :
    evalRtlNode ff inp wires nd < 2 ^ nd.width := by
  rw [← evalRtlNode_mask_idempotent ff inp wires nd]
  exact maskU_lt hw _

/-- Local congruence: `evalRtlNode` depends ONLY on `wires u` for `u ∈ combFanIn nd.kind`! -/
theorem evalRtlNode_congr (ff : FfState) (inp : InputEnv) {w1 w2 : WireEnv} (nd : RtlNode)
    (hAgree : ∀ u ∈ combFanIn nd.kind, w1 u = w2 u) :
    evalRtlNode ff inp w1 nd = evalRtlNode ff inp w2 nd := by
  cases hk : nd.kind with
  | inPort p =>
    simp [evalRtlNode, hk]
  | constLit v =>
    simp [evalRtlNode, hk]
  | lutBin op l r =>
    have hl : w1 l = w2 l := hAgree l (by simp [combFanIn, hk])
    have hr : w1 r = w2 r := hAgree r (by simp [combFanIn, hk])
    simp [evalRtlNode, hk, hl, hr]
  | lutShift op a sh =>
    have ha : w1 a = w2 a := hAgree a (by simp [combFanIn, hk])
    simp [evalRtlNode, hk, ha]
  | lutMux s t f =>
    have hs : w1 s = w2 s := hAgree s (by simp [combFanIn, hk])
    have ht : w1 t = w2 t := hAgree t (by simp [combFanIn, hk])
    have hf : w1 f = w2 f := hAgree f (by simp [combFanIn, hk])
    simp [evalRtlNode, hk, hs, ht, hf]
  | lutCmpLt l r =>
    have hl : w1 l = w2 l := hAgree l (by simp [combFanIn, hk])
    have hr : w1 r = w2 r := hAgree r (by simp [combFanIn, hk])
    simp [evalRtlNode, hk, hl, hr]
  | dffReg d rv =>
    simp [evalRtlNode, hk]
  | outPort p src =>
    have hs : w1 src = w2 src := hAgree src (by simp [combFanIn, hk])
    simp [evalRtlNode, hk, hs]

/-- **Combinational Steady-State Fixpoint Equation** (`CombConsistent`):
    A wire valuation `wires` is combinational-consistent for `(net, ff, inp)`
    iff every node `v` present in `net` satisfies `wires v = evalRtlNode ff inp wires nd`
    and every absent ID is `0`. -/
def CombConsistent (net : RtlNetlist) (ff : FfState) (inp : InputEnv) (wires : WireEnv) : Prop :=
  (∀ v nd, lookupNode net v = some nd → wires v = evalRtlNode ff inp wires nd) ∧
  (∀ v, lookupNode net v = none → wires v = 0)

/-- **Uniqueness of the Combinational Fixed Point under Acyclicity**:
    If `net` admits ANY topological rank certificate `HasTopoRank net rank`,
    then ANY two combinational-consistent wire valuations `w1, w2` are
    functionally identical everywhere (`w1 = w2`)!
    This proves that combinational acyclicity guarantees a unique, glitch-free,
    evaluation-order-independent combinational steady state on FPGA silicon. -/
theorem combConsistent_unique {net : RtlNetlist} {rank : Nat → Nat}
    (hRank : HasTopoRank net rank)
    {ff : FfState} {inp : InputEnv} {w1 w2 : WireEnv}
    (h1 : CombConsistent net ff inp w1)
    (h2 : CombConsistent net ff inp w2) :
    w1 = w2 := by
  suffices hByRank : ∀ (bound : Nat) (v : Nat), rank v < bound → w1 v = w2 v by
    funext v
    exact hByRank (rank v + 1) v (Nat.lt_succ_self (rank v))
  intro bound
  induction bound with
  | zero =>
    intro v hv
    exact False.elim (Nat.not_lt_zero _ hv)
  | succ b ih =>
    intro v hv
    cases hL : lookupNode net v with
    | none =>
      rw [h1.2 v hL, h2.2 v hL]
    | some nd =>
      rw [h1.1 v nd hL, h2.1 v nd hL]
      apply evalRtlNode_congr
      intro u hIn
      have hDep : CombDep net u v := ⟨nd, hL, hIn⟩
      have hLt : rank u < rank v := hRank u v hDep
      exact ih u (Nat.lt_of_lt_of_le hLt (Nat.lt_succ_iff.mp hv))

/-- Netlist nodes are canonically indexed `0, 1, ..., net.nodes.length - 1`. -/
def NodesIndexed (nodes : List RtlNode) : Prop :=
  ∀ i (hi : i < nodes.length), (nodes[i]'hi).id = i

theorem lookupNode_of_indexed {net : RtlNetlist} (hIdx : NodesIndexed net.nodes)
    {i : Nat} (hi : i < net.nodes.length) :
    lookupNode net i = some (net.nodes[i]'hi) := by
  unfold lookupNode
  suffices ∀ (k : Nat) (xs : List RtlNode),
      (∀ j (hj : j < xs.length), (xs[j]'hj).id = k + j) →
      ∀ (m : Nat) (hm : m < xs.length),
      xs.find? (fun nd => nd.id == k + m) = some (xs[m]'hm) by
    have h := this 0 net.nodes (by intro j hj; simpa using hIdx j hj) i hi
    simpa using h
  intro k xs
  induction xs generalizing k with
  | nil => intro _ m hm; cases hm
  | cons hd tl ih =>
    intro hAll m hm
    cases m with
    | zero =>
      have h0 : hd.id = k := by simpa using hAll 0 (Nat.succ_pos _)
      simp [List.find?, h0]
    | succ m' =>
      have h0 : hd.id = k := by simpa using hAll 0 (Nat.succ_pos _)
      have hne : (hd.id == k + (m' + 1)) = false := by
        rw [h0]
        exact beq_false_of_ne (by omega)
      simp only [List.find?, hne]
      have hTl : ∀ j (hj : j < tl.length), (tl[j]'hj).id = (k + 1) + j := by
        intro j hj
        have h := hAll (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hRec := ih (k + 1) hTl m' (Nat.lt_of_succ_lt_succ hm)
      have hEq : k + 1 + m' = k + (m' + 1) := by omega
      rw [hEq] at hRec
      exact hRec

theorem lookupNode_none_of_ge {net : RtlNetlist} (hIdx : NodesIndexed net.nodes)
    {v : Nat} (hv : net.nodes.length ≤ v) :
    lookupNode net v = none := by
  unfold lookupNode
  suffices ∀ (k : Nat) (xs : List RtlNode),
      (∀ j (hj : j < xs.length), (xs[j]'hj).id = k + j) →
      ∀ (v : Nat), k + xs.length ≤ v →
      xs.find? (fun nd => nd.id == v) = none by
    exact this 0 net.nodes (by intro j hj; simpa using hIdx j hj) v (by simpa using hv)
  intro k xs
  induction xs generalizing k with
  | nil => intro _ _ _; rfl
  | cons hd tl ih =>
    intro hAll v hv
    have h0 : hd.id = k := by simpa using hAll 0 (Nat.succ_pos _)
    have hne : (hd.id == v) = false := by
      rw [h0]
      exact beq_false_of_ne (by simp at hv; omega)
    simp only [List.find?, hne]
    apply ih (k + 1)
    · intro j hj
      have h := hAll (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · simp at hv; omega

/-- Constructive topological evaluation of an RTL netlist's combinational cone
    by folding left across `nodes` in index order. -/
def evalCombFold (ff : FfState) (inp : InputEnv) : List RtlNode → WireEnv → WireEnv
  | [],        acc => acc
  | nd :: rest, acc =>
    let val := evalRtlNode ff inp acc nd
    evalCombFold ff inp rest (updateFn acc nd.id val)

def evalCombOrdered (net : RtlNetlist) (ff : FfState) (inp : InputEnv) : WireEnv :=
  evalCombFold ff inp net.nodes (fun _ => 0)

/-- Frame lemma: `evalCombFold` never modifies wire IDs that do not appear in `xs`. -/
theorem evalCombFold_preserves_not_mem (ff : FfState) (inp : InputEnv)
    (xs : List RtlNode) (acc : WireEnv) {v : Nat}
    (hNot : ∀ nd ∈ xs, nd.id ≠ v) :
    evalCombFold ff inp xs acc v = acc v := by
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [evalCombFold]
    have hHd : hd.id ≠ v := hNot hd (by simp)
    have hTl : ∀ nd ∈ tl, nd.id ≠ v := fun nd hMem => hNot nd (by simp [hMem])
    rw [ih _ hTl, updateFn_ne acc _ (Ne.symm hHd)]

/-- Prefix invariance for `evalCombFold` on suffix lists with IDs `≥ k`:
    evaluating nodes with IDs `≥ k` never alters wires `< k` or wires `≥ k + xs.length`. -/
theorem evalCombFold_preserves_lt (ff : FfState) (inp : InputEnv)
    (xs : List RtlNode) (acc : WireEnv) (k : Nat)
    (hGe : ∀ nd ∈ xs, k ≤ nd.id) {v : Nat} (hv : v < k) :
    evalCombFold ff inp xs acc v = acc v := by
  apply evalCombFold_preserves_not_mem
  intro nd hMem
  have h := hGe nd hMem
  omega

/-- Key constructive fixpoint theorem: on any canonically indexed, strictly ordered
    RTL netlist, `evalCombOrdered` satisfies `CombConsistent`! -/
theorem evalCombFold_consistent_aux (ff : FfState) (inp : InputEnv) :
    ∀ (k : Nat) (xs : List RtlNode) (acc : WireEnv),
      (∀ j (hj : j < xs.length), (xs[j]'hj).id = k + j) →
      (∀ nd ∈ xs, ∀ u ∈ combFanIn nd.kind, u < nd.id) →
      (∀ v, k + xs.length ≤ v → acc v = 0) →
      (∀ j (hj : j < xs.length),
        let nd := xs[j]'hj
        evalCombFold ff inp xs acc nd.id =
          evalRtlNode ff inp (evalCombFold ff inp xs acc) nd) ∧
      (∀ v, k + xs.length ≤ v → evalCombFold ff inp xs acc v = 0) := by
  intro k xs
  induction xs generalizing k with
  | nil =>
    intro acc _ _ hZero
    refine ⟨?_, ?_⟩
    · intro j hj; cases hj
    · intro v hv; exact hZero v hv
  | cons hd tl ih =>
    intro acc hIdx hOrd hZero
    have hHdId : hd.id = k := by simpa using hIdx 0 (Nat.succ_pos _)
    have hTlIdx : ∀ j (hj : j < tl.length), (tl[j]'hj).id = (k + 1) + j := by
      intro j hj
      have h := hIdx (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have hTlGe : ∀ nd ∈ tl, k + 1 ≤ nd.id := by
      intro nd hMem
      rcases List.mem_iff_getElem.mp hMem with ⟨j, hj, rfl⟩
      have h := hTlIdx j hj
      omega
    have hTlOrd : ∀ nd ∈ tl, ∀ u ∈ combFanIn nd.kind, u < nd.id :=
      fun nd hMem => hOrd nd (by simp [hMem])
    let acc1 := updateFn acc hd.id (evalRtlNode ff inp acc hd)
    have hAcc1Zero : ∀ v, (k + 1) + tl.length ≤ v → acc1 v = 0 := by
      intro v hv
      have hne : v ≠ hd.id := by rw [hHdId]; omega
      simp only [acc1]
      rw [updateFn_ne acc _ hne]
      exact hZero v (by simp; omega)
    have hRec := ih (k + 1) acc1 hTlIdx hTlOrd hAcc1Zero
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, evalCombFold]
        have hPresHd : evalCombFold ff inp tl acc1 hd.id = acc1 hd.id :=
          evalCombFold_preserves_lt ff inp tl acc1 (k + 1) hTlGe (by rw [hHdId]; omega)
        rw [hPresHd]
        simp only [acc1, updateFn_eq]
        apply evalRtlNode_congr
        intro u hIn
        have hUlt : u < hd.id := hOrd hd (by simp) u hIn
        have hPresU : evalCombFold ff inp tl acc1 u = acc1 u :=
          evalCombFold_preserves_lt ff inp tl acc1 (k + 1) hTlGe (by rw [hHdId] at hUlt; omega)
        rw [hPresU]
        simp only [acc1]
        rw [updateFn_ne acc _ (Nat.ne_of_lt hUlt)]
      | succ j' =>
        simp only [List.getElem_cons_succ, evalCombFold]
        exact hRec.1 j' (Nat.lt_of_succ_lt_succ hj)
    · intro v hv
      simp only [evalCombFold]
      exact hRec.2 v (by simp at hv; omega)

/-- **Constructive Existence of the Combinational Fixed Point**:
    For every canonically indexed, strictly ordered RTL netlist, `evalCombOrdered`
    is a valid solution to `CombConsistent net ff inp`! -/
theorem evalCombOrdered_consistent {net : RtlNetlist}
    (hIdx : NodesIndexed net.nodes)
    (hOrd : StrictIndexOrder net)
    (ff : FfState) (inp : InputEnv) :
    CombConsistent net ff inp (evalCombOrdered net ff inp) := by
  have hNodeOrd : ∀ nd ∈ net.nodes, ∀ u ∈ combFanIn nd.kind, u < nd.id := by
    intro nd hMem u hIn
    rcases List.mem_iff_getElem.mp hMem with ⟨j, hj, rfl⟩
    have hL : lookupNode net (net.nodes[j]'hj).id = some (net.nodes[j]'hj) := by
      rw [hIdx j hj]
      exact lookupNode_of_indexed hIdx hj
    exact hOrd u (net.nodes[j]'hj).id ⟨net.nodes[j]'hj, hL, hIn⟩
  have hAux := evalCombFold_consistent_aux ff inp 0 net.nodes (fun _ => 0)
    (by intro j hj; simpa using hIdx j hj)
    hNodeOrd
    (by intro v _; rfl)
  refine ⟨?_, ?_⟩
  · intro v nd hL
    by_cases hv : v < net.nodes.length
    · have hL2 := lookupNode_of_indexed hIdx hv
      rw [hL2] at hL
      injection hL with hEq
      subst hEq
      have hId : (net.nodes[v]'hv).id = v := hIdx v hv
      have hRes := hAux.1 v hv
      simpa [evalCombOrdered, hId] using hRes
    · have hNone := lookupNode_none_of_ge hIdx (Nat.le_of_not_lt hv)
      rw [hNone] at hL
      cases hL
  · intro v hNone
    by_cases hv : v < net.nodes.length
    · have hSome := lookupNode_of_indexed hIdx hv
      rw [hSome] at hNone
      cases hNone
    · exact hAux.2 v (by simpa using Nat.le_of_not_lt hv)

/-- **Existence & Uniqueness Theorem**: on any canonically indexed, strictly ordered
    RTL netlist, `evalCombOrdered net ff inp` is the **unique** combinational
    steady-state fixed point! -/
theorem evalCombOrdered_unique {net : RtlNetlist}
    (hIdx : NodesIndexed net.nodes)
    (hOrd : StrictIndexOrder net)
    (ff : FfState) (inp : InputEnv) {wires : WireEnv}
    (hCons : CombConsistent net ff inp wires) :
    wires = evalCombOrdered net ff inp :=
  combConsistent_unique (hasTopoRank_of_strictIndexOrder hOrd)
    hCons (evalCombOrdered_consistent hIdx hOrd ff inp)

/-- Synchronous active-low reset (`if (!rst_n)` in `zed/backend/hdl/verilog.zed`):
    Every `dffReg` node latches `maskU nd.width resetVal`; non-register IDs are `0`. -/
def rtlReset (net : RtlNetlist) : FfState :=
  fun id =>
    match lookupNode net id with
    | some nd =>
      match nd.kind with
      | .dffReg _ resetVal => maskU nd.width resetVal
      | _                  => 0
    | none => 0

/-- Single rising-edge clock tick (`else` branch of `always_ff` with non-blocking `<=`):
    Evaluates the combinational cone `wires = evalCombOrdered net ff inp` in pre-edge
    flip-flop state `ff`, then simultaneously latches `maskU nd.width (wires dNode)`
    into every `dffReg`! -/
def rtlTick (net : RtlNetlist) (ff : FfState) (inp : InputEnv) : FfState :=
  let wires := evalCombOrdered net ff inp
  fun id =>
    match lookupNode net id with
    | some nd =>
      match nd.kind with
      | .dffReg dNode _ => maskU nd.width (wires dNode)
      | _               => 0
    | none => 0

/-- Complete cycle-accurate RTL step with active-low reset pin `rstN`
    (`rstN = false` means reset asserted `!rst_n`; `rstN = true` means normal run). -/
def rtlStep (net : RtlNetlist) (rstN : Bool) (ff : FfState) (inp : InputEnv) : FfState :=
  if !rstN then rtlReset net else rtlTick net ff inp

/-- Primary outputs read from `outPort` nodes in the steady-state combinational cone. -/
def rtlOutputs (net : RtlNetlist) (ff : FfState) (inp : InputEnv) : Nat → Nat :=
  let wires := evalCombOrdered net ff inp
  fun portId =>
    match net.nodes.find? (fun nd =>
      match nd.kind with
      | .outPort p _ => p == portId
      | _            => false) with
    | some nd => maskU nd.width (wires nd.id)
    | none    => 0

/-- Multi-cycle RTL execution from an arbitrary power-on unknown flip-flop state `initFf`
    under reset pin trace `rstTrace` and primary input trace `inpTrace`. -/
def rtlRun (net : RtlNetlist) (rstTrace : Nat → Bool) (inpTrace : Nat → InputEnv)
    (initFf : FfState) : Nat → FfState
  | 0     => initFf
  | t + 1 => rtlStep net (rstTrace t) (rtlRun net rstTrace inpTrace initFf t) (inpTrace t)

/-- Convenience run with 1 cycle of active-low reset (`t = 0`: `rst_n = 0`) followed
    by `t` normal clock cycles (`rst_n = 1`) fed with `trace 0, trace 1, ...`. -/
def rtlRunAfterReset (net : RtlNetlist) (initFf : FfState) (trace : Nat → InputEnv) : Nat → FfState
  | 0     => rtlStep net false initFf (fun _ => 0)
  | t + 1 => rtlStep net true (rtlRunAfterReset net initFf trace t) (trace t)

theorem rtlRunAfterReset_zero (net : RtlNetlist) (initFf : FfState) (trace : Nat → InputEnv) :
    rtlRunAfterReset net initFf trace 0 = rtlReset net := rfl

theorem rtlRunAfterReset_succ (net : RtlNetlist) (initFf : FfState) (trace : Nat → InputEnv) (t : Nat) :
    rtlRunAfterReset net initFf trace (t + 1) =
      rtlTick net (rtlRunAfterReset net initFf trace t) (trace t) := rfl

/-! ============================================================================
    PART 5: RESET DETERMINISM THEOREMS (ARBITRARY POWER-ON X-STATE ERASURE)
    ============================================================================ -/

/-- **Single-Cycle Reset Erasure**: asserting `rst_n = 0` (`rstN = false`) produces
    exact `rtlReset net`, completely independent of the prior flip-flop state `ff`
    and primary inputs `inp`! -/
theorem rtlStep_reset_eq (net : RtlNetlist) (ff : FfState) (inp : InputEnv) :
    rtlStep net false ff inp = rtlReset net := rfl

/-- **Power-On Unknown (`X`-State) Erasure**: two chips powering up in arbitrary
    different unknown states `ff1, ff2` and receiving arbitrary different inputs
    `inp1, inp2` during reset enter the EXACT same bit-for-bit state after 1 reset edge! -/
theorem rtlStep_reset_erases_unknown_state (net : RtlNetlist)
    (ff1 ff2 : FfState) (inp1 inp2 : InputEnv) :
    rtlStep net false ff1 inp1 = rtlStep net false ff2 inp2 := rfl

/-- **Reset Idempotence**: holding reset asserted for `k ≥ 1` consecutive cycles
    leaves the flip-flop state identically equal to `rtlReset net`. -/
theorem rtlReset_idempotent (net : RtlNetlist) (inp : InputEnv) :
    rtlStep net false (rtlReset net) inp = rtlReset net := rfl

theorem rtlRun_held_reset (net : RtlNetlist) (rstTrace : Nat → Bool)
    (inpTrace : Nat → InputEnv) (initFf : FfState) {k : Nat}
    (hHeld : ∀ t ≤ k, rstTrace t = false) :
    rtlRun net rstTrace inpTrace initFf (k + 1) = rtlReset net := by
  simp only [rtlRun, hHeld k (Nat.le_refl k), rtlStep_reset_eq]

/-- **Reset Canonicity**: after reset, every `dffReg` with positive width `w` holds
    a canonical `w`-bit unsigned value `< 2^w`. -/
theorem rtlReset_canonical (net : RtlNetlist) {id d resetVal : Nat} {nd : RtlNode}
    (hL : lookupNode net id = some nd)
    (hReg : nd.kind = .dffReg d resetVal)
    (hw : 0 < nd.width) :
    rtlReset net id < 2 ^ nd.width := by
  simp only [rtlReset, hL, hReg]
  exact maskU_lt hw resetVal

/-- **Multi-Cycle Post-Reset Determinism Theorem**:
    Suppose two chips start in completely arbitrary power-on unknown states `ff1, ff2`.
    If reset is asserted at cycle `t0` (`rstTrace t0 = false`), and the two chips
    receive the same primary inputs from cycle `t0 + 1` onward, then for EVERY
    cycle `t > t0` (i.e. `t = t0 + 1 + k`):
      1. Their flip-flop states are bit-exact identical;
      2. Their steady-state combinational wire valuations are bit-exact identical;
      3. Their primary outputs are bit-exact identical! -/
theorem rtlRun_post_reset_state_determinism
    (net : RtlNetlist) (rstTrace : Nat → Bool)
    (inpTrace1 inpTrace2 : Nat → InputEnv) (ff1 ff2 : FfState)
    (t0 : Nat)
    (hReset : rstTrace t0 = false)
    (hInputsAgree : ∀ k : Nat, inpTrace1 (t0 + 1 + k) = inpTrace2 (t0 + 1 + k)) :
    ∀ k : Nat,
      rtlRun net rstTrace inpTrace1 ff1 (t0 + 1 + k) =
      rtlRun net rstTrace inpTrace2 ff2 (t0 + 1 + k) := by
  intro k
  induction k with
  | zero =>
    simp only [rtlRun, hReset, rtlStep_reset_eq]
  | succ m ih =>
    have hStepEq : t0 + 1 + (m + 1) = (t0 + 1 + m) + 1 := by omega
    rw [hStepEq]
    simp only [rtlRun]
    rw [ih, hInputsAgree m]

theorem rtlRun_post_reset_wires_determinism
    (net : RtlNetlist) (rstTrace : Nat → Bool)
    (inpTrace1 inpTrace2 : Nat → InputEnv) (ff1 ff2 : FfState)
    (t0 : Nat)
    (hReset : rstTrace t0 = false)
    (hInputsAgree : ∀ k : Nat, inpTrace1 (t0 + 1 + k) = inpTrace2 (t0 + 1 + k)) :
    ∀ k : Nat,
      evalCombOrdered net (rtlRun net rstTrace inpTrace1 ff1 (t0 + 1 + k)) (inpTrace1 (t0 + 1 + k)) =
      evalCombOrdered net (rtlRun net rstTrace inpTrace2 ff2 (t0 + 1 + k)) (inpTrace2 (t0 + 1 + k)) := by
  intro k
  rw [rtlRun_post_reset_state_determinism net rstTrace inpTrace1 inpTrace2 ff1 ff2 t0 hReset hInputsAgree k]
  rw [hInputsAgree k]

theorem rtlRun_post_reset_outputs_determinism
    (net : RtlNetlist) (rstTrace : Nat → Bool)
    (inpTrace1 inpTrace2 : Nat → InputEnv) (ff1 ff2 : FfState)
    (t0 : Nat)
    (hReset : rstTrace t0 = false)
    (hInputsAgree : ∀ k : Nat, inpTrace1 (t0 + 1 + k) = inpTrace2 (t0 + 1 + k)) :
    ∀ k : Nat,
      rtlOutputs net (rtlRun net rstTrace inpTrace1 ff1 (t0 + 1 + k)) (inpTrace1 (t0 + 1 + k)) =
      rtlOutputs net (rtlRun net rstTrace inpTrace2 ff2 (t0 + 1 + k)) (inpTrace2 (t0 + 1 + k)) := by
  intro k
  rw [rtlRun_post_reset_state_determinism net rstTrace inpTrace1 inpTrace2 ff1 ff2 t0 hReset hInputsAgree k]
  rw [hInputsAgree k]

/-- **Mid-Run Reset Re-Entry Determinism**: re-asserting reset at any cycle `t_re`
    during execution erases all prior accumulated state and restores exact `rtlReset net`. -/
theorem rtlRun_reset_reentry
    (net : RtlNetlist) (rstTrace : Nat → Bool) (inpTrace : Nat → InputEnv)
    (initFf : FfState) (tRe : Nat) (hRe : rstTrace tRe = false) :
    rtlRun net rstTrace inpTrace initFf (tRe + 1) = rtlReset net := by
  simp only [rtlRun, hRe, rtlStep_reset_eq]

/-- `rtlRunAfterReset` is completely independent of the power-on unknown state `initFf`! -/
theorem rtlRunAfterReset_independent_of_initFf
    (net : RtlNetlist) (ff1 ff2 : FfState) (trace : Nat → InputEnv) (t : Nat) :
    rtlRunAfterReset net ff1 trace t = rtlRunAfterReset net ff2 trace t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [rtlRunAfterReset_succ, ih]

/-! ============================================================================
    PART 6: VERIFIED GENERATION-LOOP TO OPENXC7 LUT-FF RTL LOWERING COMPILER
            & CYCLE-EXACT STATE-TRANSITION EQUIVALENCE
    ============================================================================ -/

/-- Structural expression DAG lowering from Zed `GenExpr` to OpenXC7 / Kintex-7
    LUT6 combinational RTL nodes, allocating strictly increasing node IDs
    starting from `nextId`. Returns `(rootNodeId, emittedNodes)`. -/
def lowerExpr (nextId : Nat) : GenExpr → Nat × List RtlNode
  | .regVar r _ => (r, [])
  | .inPort p w =>
    (nextId, [{ id := nextId, width := w, kind := .inPort p }])
  | .constLit w v =>
    (nextId, [{ id := nextId, width := w, kind := .constLit v }])
  | .binOp op w l r =>
    let (lId, lNodes) := lowerExpr nextId l
    let (rId, rNodes) := lowerExpr (nextId + lNodes.length) r
    let myId := nextId + lNodes.length + rNodes.length
    (myId, lNodes ++ rNodes ++ [{ id := myId, width := w, kind := .lutBin op lId rId }])
  | .shiftOp op w a sh =>
    let (aId, aNodes) := lowerExpr nextId a
    let myId := nextId + aNodes.length
    (myId, aNodes ++ [{ id := myId, width := w, kind := .lutShift op aId sh }])
  | .mux w s t f =>
    let (sId, sNodes) := lowerExpr nextId s
    let (tId, tNodes) := lowerExpr (nextId + sNodes.length) t
    let (fId, fNodes) := lowerExpr (nextId + sNodes.length + tNodes.length) f
    let myId := nextId + sNodes.length + tNodes.length + fNodes.length
    (myId, sNodes ++ tNodes ++ fNodes ++ [{ id := myId, width := w, kind := .lutMux sId tId fId }])
  | .cmpLt w l r =>
    let (lId, lNodes) := lowerExpr nextId l
    let (rId, rNodes) := lowerExpr (nextId + lNodes.length) r
    let myId := nextId + lNodes.length + rNodes.length
    (myId, lNodes ++ rNodes ++ [{ id := myId, width := w, kind := .lutCmpLt lId rId }])

/-- Lower the `nextExpr` of every generation-loop state register sequentially,
    returning `(dNodeIds, emittedCombNodes)`. -/
def lowerRegExprs (nextId : Nat) : List GenStateReg → List Nat × List RtlNode
  | [] => ([], [])
  | reg :: rest =>
    let (dId, dNodes) := lowerExpr nextId reg.nextExpr
    let (restIds, restNodes) := lowerRegExprs (nextId + dNodes.length) rest
    (dId :: restIds, dNodes ++ restNodes)

/-- Build the `dffReg` flip-flop nodes (`FDCE`/`FDRE`) paired with their lowered
    next-state `dNode` IDs. -/
def buildRegNodes : List GenStateReg → List Nat → List RtlNode
  | [], _ => []
  | _, [] => []
  | reg :: regs, dId :: dIds =>
    { id := reg.regId, width := reg.width, kind := .dffReg dId reg.resetInit } ::
      buildRegNodes regs dIds

/-- Lower all primary outputs (`outExpr` combinational cone followed by its `outPort`). -/
def lowerOutputs (nextId : Nat) : List GenOutput → List RtlNode
  | [] => []
  | o :: rest =>
    let (srcId, srcNodes) := lowerExpr nextId o.outExpr
    let outId := nextId + srcNodes.length
    let outNode : RtlNode := { id := outId, width := o.width, kind := .outPort o.portId srcId }
    srcNodes ++ [outNode] ++ lowerOutputs (outId + 1) rest

/-- **Complete Verified Generation-Loop to OpenXC7 / Kintex-7 RTL Lowering Pass**:
    - Phase A: Allocate Kintex-7 `FDCE`/`FDRE` flip-flop nodes at IDs `0 .. R-1`
    - Phase B: Lower all `nextExpr` cones at IDs `R .. R + M - 1`
    - Phase C: Lower all primary `outExpr` cones & `outPort`s at IDs `R + M ..` -/
def lowerGenLoopToRtl (p : GenLoopProg) (target : FpgaTarget) : RtlNetlist :=
  let numRegs := p.regs.length
  let (dIds, nextExprNodes) := lowerRegExprs numRegs p.regs
  let regNodes := buildRegNodes p.regs dIds
  let outNodes := lowerOutputs (numRegs + nextExprNodes.length) p.outs
  { nodes := regNodes ++ nextExprNodes ++ outNodes, target := target }

/-- Predicate: a list of `RtlNode`s is contiguously indexed starting at `base`. -/
def ContigIndexed (base : Nat) (xs : List RtlNode) : Prop :=
  ∀ j (hj : j < xs.length), (xs[j]'hj).id = base + j

/-- Predicate: every node in `xs` has strictly smaller combinational fan-in IDs. -/
def AllStrictOrder (xs : List RtlNode) : Prop :=
  ∀ nd ∈ xs, ∀ u ∈ combFanIn nd.kind, u < nd.id

/-- Predicate: no node in `xs` is a `dffReg`. -/
def NoDffRegs (xs : List RtlNode) : Prop :=
  ∀ nd ∈ xs, ∀ d rv, nd.kind ≠ .dffReg d rv

/-- Predicate: no node in `xs` is an `outPort`. -/
def NoOutPorts (xs : List RtlNode) : Prop :=
  ∀ nd ∈ xs, ∀ p src, nd.kind ≠ .outPort p src

theorem contigIndexed_append {base : Nat} {xs ys : List RtlNode}
    (hx : ContigIndexed base xs) (hy : ContigIndexed (base + xs.length) ys) :
    ContigIndexed base (xs ++ ys) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt]
    exact hx j hlt
  · have hge : xs.length ≤ j := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hyj := hy (j - xs.length) (by omega)
    omega

theorem allStrictOrder_append {xs ys : List RtlNode}
    (hx : AllStrictOrder xs) (hy : AllStrictOrder ys) :
    AllStrictOrder (xs ++ ys) := by
  intro nd hMem
  rcases List.mem_append.mp hMem with h | h
  · exact hx nd h
  · exact hy nd h

theorem noDffRegs_append {xs ys : List RtlNode}
    (hx : NoDffRegs xs) (hy : NoDffRegs ys) :
    NoDffRegs (xs ++ ys) := by
  intro nd hMem
  rcases List.mem_append.mp hMem with h | h
  · exact hx nd h
  · exact hy nd h

theorem noOutPorts_append {xs ys : List RtlNode}
    (hx : NoOutPorts xs) (hy : NoOutPorts ys) :
    NoOutPorts (xs ++ ys) := by
  intro nd hMem
  rcases List.mem_append.mp hMem with h | h
  · exact hx nd h
  · exact hy nd h

/-- Structural invariants of `lowerExpr`:
    1. Emitted nodes are contiguously indexed starting at `nextId`;
    2. Root ID `< nextId + nodes.length` (when all `regVar r` satisfy `r < nextId`);
    3. Every emitted node satisfies `u < nd.id` for all `u ∈ combFanIn nd.kind`;
    4. No `dffReg` or `outPort` nodes are emitted by `lowerExpr`. -/
theorem lowerExpr_invariants {numRegs maxW : Nat} {regWidths : Nat → Option Nat}
    (hRegBound : ∀ r w, regWidths r = some w → r < numRegs) :
    ∀ (e : GenExpr) (nextId : Nat),
      numRegs ≤ nextId →
      e.wf regWidths maxW →
      let res := lowerExpr nextId e
      ContigIndexed nextId res.2 ∧
      res.1 < nextId + res.2.length ∧
      AllStrictOrder res.2 ∧
      NoDffRegs res.2 ∧
      NoOutPorts res.2 := by
  intro e
  induction e with
  | regVar r w =>
    intro nextId hGe hwf
    have hr : r < numRegs := hRegBound r w hwf.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; cases hj
    · simp only [lowerExpr, List.length_nil, Nat.add_zero]; omega
    · intro nd hMem; cases hMem
    · intro nd hMem; cases hMem
    · intro nd hMem; cases hMem
  | inPort p w =>
    intro nextId _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [lowerExpr]
      | succ j' => simp [lowerExpr] at hj
    · simp [lowerExpr]
    · intro nd hMem u hIn
      simp [lowerExpr] at hMem
      subst hMem
      cases hIn
    · intro nd hMem d rv hEq
      simp [lowerExpr] at hMem
      subst hMem
      cases hEq
    · intro nd hMem p' src hEq
      simp [lowerExpr] at hMem
      subst hMem
      cases hEq
  | constLit w v =>
    intro nextId _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [lowerExpr]
      | succ j' => simp [lowerExpr] at hj
    · simp [lowerExpr]
    · intro nd hMem u hIn
      simp [lowerExpr] at hMem
      subst hMem
      cases hIn
    · intro nd hMem d rv hEq
      simp [lowerExpr] at hMem
      subst hMem
      cases hEq
    · intro nd hMem p' src hEq
      simp [lowerExpr] at hMem
      subst hMem
      cases hEq
  | binOp op w l r ihl ihr =>
    intro nextId hGe hwf
    rcases hwf with ⟨_, _, hl, hr⟩
    have ⟨hLc, hLid, hLo, hLd, hLp⟩ := ihl nextId hGe hl
    have ⟨hRc, hRid, hRo, hRd, hRp⟩ := ihr (nextId + (lowerExpr nextId l).2.length) (by omega) hr
    let lRes := lowerExpr nextId l
    let rRes := lowerExpr (nextId + lRes.2.length) r
    let myId := nextId + lRes.2.length + rRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutBin op lRes.1 rRes.1 }
    have hLRc : ContigIndexed nextId (lRes.2 ++ rRes.2) := contigIndexed_append hLc hRc
    have hMyC : ContigIndexed (nextId + (lRes.2 ++ rRes.2).length) [myNd] := by
      intro j hj
      cases j with
      | zero => simp [myNd, myId, List.length_append, Nat.add_assoc]
      | succ _ => simp at hj
    have hMyOrd : AllStrictOrder [myNd] := by
      intro nd hMem u hIn
      simp at hMem; subst hMem
      simp [myNd, combFanIn] at hIn
      rcases hIn with rfl | rfl <;> (dsimp only [myNd, myId, lRes, rRes]; omega)
    have hMyNoDff : NoDffRegs [myNd] := by
      intro nd hMem d rv hEq; simp at hMem; subst hMem; cases hEq
    have hMyNoOut : NoOutPorts [myNd] := by
      intro nd hMem p' src hEq; simp at hMem; subst hMem; cases hEq
    refine ⟨contigIndexed_append hLRc hMyC, ?_, ?_, ?_, ?_⟩
    · simp only [lowerExpr, List.length_append, List.length_singleton]
      omega
    · exact allStrictOrder_append (allStrictOrder_append hLo hRo) hMyOrd
    · exact noDffRegs_append (noDffRegs_append hLd hRd) hMyNoDff
    · exact noOutPorts_append (noOutPorts_append hLp hRp) hMyNoOut
  | shiftOp op w a sh iha =>
    intro nextId hGe hwf
    rcases hwf with ⟨_, _, ha⟩
    have ⟨hAc, hAid, hAo, hAd, hAp⟩ := iha nextId hGe ha
    let aRes := lowerExpr nextId a
    let myId := nextId + aRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutShift op aRes.1 sh }
    have hMyC : ContigIndexed (nextId + aRes.2.length) [myNd] := by
      intro j hj
      cases j with
      | zero => simp [myNd, myId]
      | succ _ => simp at hj
    have hMyOrd : AllStrictOrder [myNd] := by
      intro nd hMem u hIn
      simp at hMem; subst hMem
      simp [myNd, combFanIn] at hIn
      subst hIn; omega
    have hMyNoDff : NoDffRegs [myNd] := by
      intro nd hMem d rv hEq; simp at hMem; subst hMem; cases hEq
    have hMyNoOut : NoOutPorts [myNd] := by
      intro nd hMem p' src hEq; simp at hMem; subst hMem; cases hEq
    refine ⟨contigIndexed_append hAc hMyC, ?_, ?_, ?_, ?_⟩
    · simp only [lowerExpr, List.length_append, List.length_singleton]
      omega
    · exact allStrictOrder_append hAo hMyOrd
    · exact noDffRegs_append hAd hMyNoDff
    · exact noOutPorts_append hAp hMyNoOut
  | mux w s t f ihs iht ihf =>
    intro nextId hGe hwf
    rcases hwf with ⟨_, _, hs, ht, hf⟩
    have ⟨hSc, hSid, hSo, hSd, hSp⟩ := ihs nextId hGe hs
    let sRes := lowerExpr nextId s
    have ⟨hTc, hTid, hTo, hTd, hTp⟩ := iht (nextId + sRes.2.length) (by omega) ht
    let tRes := lowerExpr (nextId + sRes.2.length) t
    have ⟨hFc, hFid, hFo, hFd, hFp⟩ := ihf (nextId + sRes.2.length + tRes.2.length) (by omega) hf
    let fRes := lowerExpr (nextId + sRes.2.length + tRes.2.length) f
    let myId := nextId + sRes.2.length + tRes.2.length + fRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutMux sRes.1 tRes.1 fRes.1 }
    have hSTc : ContigIndexed nextId (sRes.2 ++ tRes.2) := contigIndexed_append hSc hTc
    have hSTFc : ContigIndexed nextId (sRes.2 ++ tRes.2 ++ fRes.2) := by
      apply contigIndexed_append hSTc
      simpa [List.length_append, Nat.add_assoc, fRes] using hFc
    have hMyC : ContigIndexed (nextId + (sRes.2 ++ tRes.2 ++ fRes.2).length) [myNd] := by
      intro j hj
      cases j with
      | zero => simp [myNd, myId, List.length_append, Nat.add_assoc]
      | succ _ => simp at hj
    have hMyOrd : AllStrictOrder [myNd] := by
      intro nd hMem u hIn
      simp at hMem; subst hMem
      simp [myNd, combFanIn] at hIn
      rcases hIn with rfl | rfl | rfl <;> (dsimp only [myNd, myId, sRes, tRes, fRes] at hSid hTid hFid ⊢; omega)
    have hMyNoDff : NoDffRegs [myNd] := by
      intro nd hMem d rv hEq; simp at hMem; subst hMem; cases hEq
    have hMyNoOut : NoOutPorts [myNd] := by
      intro nd hMem p' src hEq; simp at hMem; subst hMem; cases hEq
    refine ⟨contigIndexed_append hSTFc hMyC, ?_, ?_, ?_, ?_⟩
    · simp only [lowerExpr, List.length_append, List.length_singleton]
      omega
    · exact allStrictOrder_append (allStrictOrder_append (allStrictOrder_append hSo hTo) hFo) hMyOrd
    · exact noDffRegs_append (noDffRegs_append (noDffRegs_append hSd hTd) hFd) hMyNoDff
    · exact noOutPorts_append (noOutPorts_append (noOutPorts_append hSp hTp) hFp) hMyNoOut
  | cmpLt w l r ihl ihr =>
    intro nextId hGe hwf
    rcases hwf with ⟨_, _, hl, hr⟩
    have ⟨hLc, hLid, hLo, hLd, hLp⟩ := ihl nextId hGe hl
    have ⟨hRc, hRid, hRo, hRd, hRp⟩ := ihr (nextId + (lowerExpr nextId l).2.length) (by omega) hr
    let lRes := lowerExpr nextId l
    let rRes := lowerExpr (nextId + lRes.2.length) r
    let myId := nextId + lRes.2.length + rRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutCmpLt lRes.1 rRes.1 }
    have hLRc : ContigIndexed nextId (lRes.2 ++ rRes.2) := contigIndexed_append hLc hRc
    have hMyC : ContigIndexed (nextId + (lRes.2 ++ rRes.2).length) [myNd] := by
      intro j hj
      cases j with
      | zero => simp [myNd, myId, List.length_append, Nat.add_assoc]
      | succ _ => simp at hj
    have hMyOrd : AllStrictOrder [myNd] := by
      intro nd hMem u hIn
      simp at hMem; subst hMem
      simp [myNd, combFanIn] at hIn
      rcases hIn with rfl | rfl <;> (dsimp only [myNd, myId, lRes, rRes]; omega)
    have hMyNoDff : NoDffRegs [myNd] := by
      intro nd hMem d rv hEq; simp at hMem; subst hMem; cases hEq
    have hMyNoOut : NoOutPorts [myNd] := by
      intro nd hMem p' src hEq; simp at hMem; subst hMem; cases hEq
    refine ⟨contigIndexed_append hLRc hMyC, ?_, ?_, ?_, ?_⟩
    · simp only [lowerExpr, List.length_append, List.length_singleton]
      omega
    · exact allStrictOrder_append (allStrictOrder_append hLo hRo) hMyOrd
    · exact noDffRegs_append (noDffRegs_append hLd hRd) hMyNoDff
    · exact noOutPorts_append (noOutPorts_append hLp hRp) hMyNoOut

/-- Helper: `genRegWidthMap` implies register ID `< regs.length` when `RegsIndexed`. -/
theorem genRegWidthMap_lt {regs : List GenStateReg} (hIdx : RegsIndexed regs)
    {r w : Nat} (hW : genRegWidthMap regs r = some w) :
    r < regs.length := by
  match Nat.lt_or_ge r regs.length with
  | Or.inl hLt => exact hLt
  | Or.inr hGe =>
    have hNone := lookupGenReg_none_of_ge hIdx hGe
    simp [genRegWidthMap, hNone] at hW

/-- Structural invariants of `lowerRegExprs`. -/
theorem lowerRegExprs_invariants {numRegs maxW : Nat} {regWidths : Nat → Option Nat}
    (hRegBound : ∀ r w, regWidths r = some w → r < numRegs) :
    ∀ (regs : List GenStateReg) (nextId : Nat),
      numRegs ≤ nextId →
      (∀ r ∈ regs, r.nextExpr.wf regWidths maxW) →
      let res := lowerRegExprs nextId regs
      res.1.length = regs.length ∧
      ContigIndexed nextId res.2 ∧
      AllStrictOrder res.2 ∧
      NoDffRegs res.2 ∧
      NoOutPorts res.2 := by
  intro regs
  induction regs with
  | nil =>
    intro nextId _ _
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj; cases hj
    · intro nd hMem; cases hMem
    · intro nd hMem; cases hMem
    · intro nd hMem; cases hMem
  | cons reg rest ih =>
    intro nextId hGe hAllWf
    have hRegWf : reg.nextExpr.wf regWidths maxW := hAllWf reg (by simp)
    have hRestWf : ∀ r ∈ rest, r.nextExpr.wf regWidths maxW := fun r hM => hAllWf r (by simp [hM])
    have ⟨hEc, _, hEo, hEd, hEp⟩ := lowerExpr_invariants hRegBound reg.nextExpr nextId hGe hRegWf
    let eRes := lowerExpr nextId reg.nextExpr
    have ⟨hRlen, hRc, hRo, hRd, hRp⟩ := ih (nextId + eRes.2.length) (by omega) hRestWf
    refine ⟨?_, contigIndexed_append hEc hRc, allStrictOrder_append hEo hRo,
            noDffRegs_append hEd hRd, noOutPorts_append hEp hRp⟩
    simp only [lowerRegExprs, List.length_cons]
    exact congrArg Nat.succ hRlen

/-- Structural invariants of `buildRegNodes`. -/
theorem buildRegNodes_length : ∀ (regs : List GenStateReg) (dIds : List Nat),
    dIds.length = regs.length →
    (buildRegNodes regs dIds).length = regs.length := by
  intro regs
  induction regs with
  | nil =>
    intro dIds hLen
    cases dIds with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons reg rest ih =>
    intro dIds hLen
    cases dIds with
    | nil => simp at hLen
    | cons d restD =>
      simp only [buildRegNodes, List.length_cons]
      have hSub := ih restD (by simp at hLen; exact hLen)
      omega

theorem buildRegNodes_getElem : ∀ (regs : List GenStateReg) (dIds : List Nat)
    (hLen : dIds.length = regs.length) (i : Nat) (hi : i < regs.length),
    (buildRegNodes regs dIds)[i]'(by rw [buildRegNodes_length regs dIds hLen]; exact hi) =
      { id := (regs[i]'hi).regId,
        width := (regs[i]'hi).width,
        kind := .dffReg (dIds[i]'(by omega)) (regs[i]'hi).resetInit } := by
  intro regs
  induction regs with
  | nil => intro _ _ _ hi; cases hi
  | cons reg rest ih =>
    intro dIds hLen i hi
    cases dIds with
    | nil => simp at hLen
    | cons d restD =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [buildRegNodes, List.getElem_cons_succ]
        exact ih restD (by simp at hLen; exact hLen) i' (Nat.lt_of_succ_lt_succ hi)

theorem buildRegNodes_allStrictOrder : ∀ (regs : List GenStateReg) (dIds : List Nat),
    AllStrictOrder (buildRegNodes regs dIds) := by
  intro regs
  induction regs with
  | nil => intro dIds nd hMem; cases hMem
  | cons reg rest ih =>
    intro dIds nd hMem u hIn
    cases dIds with
    | nil => cases hMem
    | cons d restD =>
      simp only [buildRegNodes, List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · cases hIn
      · exact ih restD nd hTl u hIn

theorem buildRegNodes_noOutPorts : ∀ (regs : List GenStateReg) (dIds : List Nat),
    NoOutPorts (buildRegNodes regs dIds) := by
  intro regs
  induction regs with
  | nil => intro dIds nd hMem; cases hMem
  | cons reg rest ih =>
    intro dIds nd hMem p src hEq
    cases dIds with
    | nil => cases hMem
    | cons d restD =>
      simp only [buildRegNodes, List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · cases hEq
      · exact ih restD nd hTl p src hEq

/-- Structural invariants of `lowerOutputs`. -/
theorem lowerOutputs_invariants {numRegs maxW : Nat} {regWidths : Nat → Option Nat}
    (hRegBound : ∀ r w, regWidths r = some w → r < numRegs) :
    ∀ (outs : List GenOutput) (nextId : Nat),
      numRegs ≤ nextId →
      (∀ o ∈ outs, o.outExpr.wf regWidths maxW) →
      let nodes := lowerOutputs nextId outs
      ContigIndexed nextId nodes ∧
      AllStrictOrder nodes ∧
      NoDffRegs nodes := by
  intro outs
  induction outs with
  | nil =>
    intro nextId _ _
    refine ⟨?_, ?_, ?_⟩
    · intro j hj; cases hj
    · intro nd hMem; cases hMem
    · intro nd hMem; cases hMem
  | cons o rest ih =>
    intro nextId hGe hAllWf
    have hOWf : o.outExpr.wf regWidths maxW := hAllWf o (by simp)
    have hRestWf : ∀ o' ∈ rest, o'.outExpr.wf regWidths maxW := fun o' hM => hAllWf o' (by simp [hM])
    have ⟨hEc, hEid, hEo, hEd, _⟩ := lowerExpr_invariants hRegBound o.outExpr nextId hGe hOWf
    let eRes := lowerExpr nextId o.outExpr
    let outId := nextId + eRes.2.length
    let outNd : RtlNode := { id := outId, width := o.width, kind := .outPort o.portId eRes.1 }
    have ⟨hRc, hRo, hRd⟩ := ih (outId + 1) (by omega) hRestWf
    have hOutC : ContigIndexed (nextId + eRes.2.length) [outNd] := by
      intro j hj
      cases j with
      | zero => simp [outNd, outId]
      | succ _ => simp at hj
    have hEOc : ContigIndexed nextId (eRes.2 ++ [outNd]) := contigIndexed_append hEc hOutC
    have hFullC : ContigIndexed nextId (eRes.2 ++ [outNd] ++ lowerOutputs (outId + 1) rest) := by
      apply contigIndexed_append hEOc
      simpa [List.length_append, List.length_singleton, outId, Nat.add_assoc] using hRc
    have hOutOrd : AllStrictOrder [outNd] := by
      intro nd hMem u hIn
      simp at hMem; subst hMem
      simp [outNd, combFanIn] at hIn
      subst hIn; omega
    have hOutNoDff : NoDffRegs [outNd] := by
      intro nd hMem d rv hEq; simp at hMem; subst hMem; cases hEq
    exact ⟨hFullC,
           allStrictOrder_append (allStrictOrder_append hEo hOutOrd) hRo,
           noDffRegs_append (noDffRegs_append hEd hOutNoDff) hRd⟩

/-- **Theorem (Canonical Indexing of Lowered RTL)**:
    For every well-formed Zed generation-loop program `p`, `lowerGenLoopToRtl p target`
    has canonically indexed nodes `0, 1, ..., N - 1`. -/
theorem lowerGenLoop_nodesIndexed {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) :
    NodesIndexed (lowerGenLoopToRtl p target).nodes := by
  have hRegBound : ∀ r w, genRegWidthMap p.regs r = some w → r < p.regs.length :=
    fun _ _ hW => genRegWidthMap_lt hwf.regsIndexed hW
  have ⟨hDlen, hNc, _, _, _⟩ := lowerRegExprs_invariants hRegBound p.regs p.regs.length
    (Nat.le_refl _) (fun r hM => (hwf.nextExprsOk r hM).2)
  have ⟨hOc, _, _⟩ := lowerOutputs_invariants hRegBound p.outs
    (p.regs.length + (lowerRegExprs p.regs.length p.regs).2.length)
    (Nat.le_add_right _ _) (fun o hM => (hwf.outWidthsOk o hM).2.2.2)
  let dIds := (lowerRegExprs p.regs.length p.regs).1
  let nextNodes := (lowerRegExprs p.regs.length p.regs).2
  let regNodes := buildRegNodes p.regs dIds
  let outNodes := lowerOutputs (p.regs.length + nextNodes.length) p.outs
  have hRegLen : regNodes.length = p.regs.length := buildRegNodes_length p.regs dIds hDlen
  have hRegC : ContigIndexed 0 regNodes := by
    intro j hj
    have hj' : j < p.regs.length := by rw [← hRegLen]; exact hj
    have hGet := buildRegNodes_getElem p.regs dIds hDlen j hj'
    simpa [regNodes, hwf.regsIndexed j hj'] using congrArg RtlNode.id hGet
  have hRNc : ContigIndexed 0 (regNodes ++ nextNodes) := by
    apply contigIndexed_append hRegC
    simpa [hRegLen] using hNc
  have hAllC : ContigIndexed 0 (regNodes ++ nextNodes ++ outNodes) := by
    apply contigIndexed_append hRNc
    simpa [List.length_append, hRegLen, Nat.zero_add] using hOc
  intro i hi
  simpa [lowerGenLoopToRtl] using hAllC i hi

/-- **Theorem (Strict Topological Ordering of Lowered RTL)**:
    Every zero-delay combinational edge `u -> v` in `lowerGenLoopToRtl p target`
    satisfies `u < v`! -/
theorem lowerGenLoop_strictIndexOrder {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) :
    StrictIndexOrder (lowerGenLoopToRtl p target) := by
  have hRegBound : ∀ r w, genRegWidthMap p.regs r = some w → r < p.regs.length :=
    fun _ _ hW => genRegWidthMap_lt hwf.regsIndexed hW
  have ⟨_, _, hNo, _, _⟩ := lowerRegExprs_invariants hRegBound p.regs p.regs.length
    (Nat.le_refl _) (fun r hM => (hwf.nextExprsOk r hM).2)
  have ⟨_, hOo, _⟩ := lowerOutputs_invariants hRegBound p.outs
    (p.regs.length + (lowerRegExprs p.regs.length p.regs).2.length)
    (Nat.le_add_right _ _) (fun o hM => (hwf.outWidthsOk o hM).2.2.2)
  have hRo : AllStrictOrder (buildRegNodes p.regs (lowerRegExprs p.regs.length p.regs).1) :=
    buildRegNodes_allStrictOrder _ _
  have hAllOrd : AllStrictOrder (lowerGenLoopToRtl p target).nodes :=
    allStrictOrder_append (allStrictOrder_append hRo hNo) hOo
  intro u v ⟨nd, hLookup, hIn⟩
  unfold lookupNode at hLookup
  have hMem : nd ∈ (lowerGenLoopToRtl p target).nodes := List.mem_of_find?_eq_some hLookup
  have hb := List.find?_some hLookup
  have hId : nd.id = v := beq_iff_eq.mp hb
  rw [← hId]
  exact hAllOrd nd hMem u hIn

/-- **CORE THEOREM 1 — COMBINATIONAL ACYCLICITY OF LOWERED OPENXC7 RTL**:
    For EVERY well-formed Zed synchronous generation-loop program `p` and EVERY
    target `target` (including OpenXC7 / Kintex-7 LUT6), the lowered RTL netlist
    is **provably combinational-loop-free** (`CombAcyclic`)! -/
theorem lowerGenLoop_combAcyclic {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) :
    CombAcyclic (lowerGenLoopToRtl p target) :=
  combAcyclic_of_strictIndexOrder (lowerGenLoop_strictIndexOrder hwf)

/-- Lookup helper: if a contiguous slice `xs` sits inside `net.nodes` at offset `base`
    and `NodesIndexed net.nodes`, then every node `nd ∈ xs` is found by `lookupNode net nd.id`! -/
theorem lookupNode_of_mem_indexed {net : RtlNetlist} (hIdx : NodesIndexed net.nodes)
    {nd : RtlNode} (hMem : nd ∈ net.nodes) :
    lookupNode net nd.id = some nd := by
  rcases List.mem_iff_getElem.mp hMem with ⟨j, hj, rfl⟩
  rw [hIdx j hj]
  exact lookupNode_of_indexed hIdx hj

/-- **State-Correspondence Relation (`StateRel`)**:
    Zed generation-loop register state `st` corresponds bit-for-bit to OpenXC7
    flip-flop state `ff` iff every declared register `r` agrees modulo its bit-width. -/
def StateRel (p : GenLoopProg) (st : StateEnv) (ff : FfState) : Prop :=
  ∀ r ∈ p.regs, maskU r.width (ff r.regId) = maskU r.width (st r.regId)

/-- **Expression Lowering Simulation Theorem**:
    If `lowerExpr nextId e = (rootId, exprNodes)`, all `exprNodes` are present in
    a combinational-consistent RTL netlist `net` whose flip-flops match `st`
    via `StateRel p st ff`, then the steady-state wire value at `rootId` equals
    `evalGenExpr st inp e` bit-for-bit! -/
theorem lowerExpr_eval_eq
    {p : GenLoopProg} {target : FpgaTarget} (hwf : GenLoopWF p target)
    {net : RtlNetlist} (hIdx : NodesIndexed net.nodes)
    {st : StateEnv} {ff : FfState} {inp : InputEnv} {wires : WireEnv}
    (hRel : StateRel p st ff)
    (hRegNodes : ∀ i (hi : i < p.regs.length),
      ∃ d rv, lookupNode net i = some { id := i, width := (p.regs[i]'hi).width, kind := .dffReg d rv })
    (hCons : CombConsistent net ff inp wires) :
    ∀ (e : GenExpr) (nextId : Nat),
      e.wf (genRegWidthMap p.regs) (targetLimits target).maxWireBits →
      (∀ nd ∈ (lowerExpr nextId e).2, nd ∈ net.nodes) →
      wires (lowerExpr nextId e).1 = evalGenExpr st inp e := by
  intro e
  induction e with
  | regVar r w =>
    intro nextId hEw _
    have hrLt : r < p.regs.length := genRegWidthMap_lt hwf.regsIndexed hEw.1
    have hLreg := lookupGenReg_of_indexed hwf.regsIndexed hrLt
    have hW : (p.regs[r]'hrLt).width = w := by
      have h := hEw.1
      unfold genRegWidthMap at h
      rw [hLreg] at h
      simpa using h
    rcases hRegNodes r hrLt with ⟨d, rv, hLnd⟩
    have hWire := hCons.1 r _ hLnd
    simp only [lowerExpr, evalGenExpr]
    rw [hWire]
    simp only [evalRtlNode, hW]
    have hId : (p.regs[r]'hrLt).regId = r := hwf.regsIndexed r hrLt
    have hMem : p.regs[r]'hrLt ∈ p.regs := List.getElem_mem hrLt
    have hAgree := hRel (p.regs[r]'hrLt) hMem
    rw [hW, hId] at hAgree
    exact hAgree
  | inPort port w =>
    intro nextId _ hSub
    have hMem : { id := nextId, width := w, kind := .inPort port } ∈ net.nodes :=
      hSub _ (by simp [lowerExpr])
    have hL := lookupNode_of_mem_indexed hIdx hMem
    have hWire := hCons.1 nextId _ hL
    simpa [lowerExpr, evalGenExpr, evalRtlNode] using hWire
  | constLit w v =>
    intro nextId _ hSub
    have hMem : { id := nextId, width := w, kind := .constLit v } ∈ net.nodes :=
      hSub _ (by simp [lowerExpr])
    have hL := lookupNode_of_mem_indexed hIdx hMem
    have hWire := hCons.1 nextId _ hL
    simpa [lowerExpr, evalGenExpr, evalRtlNode] using hWire
  | binOp op w l r ihl ihr =>
    intro nextId hEw hSub
    rcases hEw with ⟨_, _, hl, hr⟩
    let lRes := lowerExpr nextId l
    let rRes := lowerExpr (nextId + lRes.2.length) r
    let myId := nextId + lRes.2.length + rRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutBin op lRes.1 rRes.1 }
    have hSubL : ∀ nd ∈ lRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, lRes, hM])
    have hSubR : ∀ nd ∈ rRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, lRes, rRes, hM])
    have hMemMy : myNd ∈ net.nodes := hSub myNd (by simp [lowerExpr, lRes, rRes, myNd, myId])
    have hL := lookupNode_of_mem_indexed hIdx hMemMy
    have hWire := hCons.1 myId myNd hL
    have hEvalL := ihl nextId hl hSubL
    have hEvalR := ihr (nextId + lRes.2.length) hr hSubR
    simp only [lowerExpr, evalGenExpr]
    rw [hWire]
    simp only [evalRtlNode, myNd, lRes, rRes, hEvalL, hEvalR]
  | shiftOp op w a sh iha =>
    intro nextId hEw hSub
    rcases hEw with ⟨_, _, ha⟩
    let aRes := lowerExpr nextId a
    let myId := nextId + aRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutShift op aRes.1 sh }
    have hSubA : ∀ nd ∈ aRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, aRes, hM])
    have hMemMy : myNd ∈ net.nodes := hSub myNd (by simp [lowerExpr, aRes, myNd, myId])
    have hL := lookupNode_of_mem_indexed hIdx hMemMy
    have hWire := hCons.1 myId myNd hL
    have hEvalA := iha nextId ha hSubA
    simp only [lowerExpr, evalGenExpr]
    rw [hWire]
    simp only [evalRtlNode, myNd, aRes, hEvalA]
  | mux w s t f ihs iht ihf =>
    intro nextId hEw hSub
    rcases hEw with ⟨_, _, hs, ht, hf⟩
    let sRes := lowerExpr nextId s
    let tRes := lowerExpr (nextId + sRes.2.length) t
    let fRes := lowerExpr (nextId + sRes.2.length + tRes.2.length) f
    let myId := nextId + sRes.2.length + tRes.2.length + fRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutMux sRes.1 tRes.1 fRes.1 }
    have hSubS : ∀ nd ∈ sRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, sRes, hM])
    have hSubT : ∀ nd ∈ tRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, sRes, tRes, hM])
    have hSubF : ∀ nd ∈ fRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, sRes, tRes, fRes, hM])
    have hMemMy : myNd ∈ net.nodes := hSub myNd (by simp [lowerExpr, sRes, tRes, fRes, myNd, myId])
    have hL := lookupNode_of_mem_indexed hIdx hMemMy
    have hWire := hCons.1 myId myNd hL
    have hEvalS := ihs nextId hs hSubS
    have hEvalT := iht (nextId + sRes.2.length) ht hSubT
    have hEvalF := ihf (nextId + sRes.2.length + tRes.2.length) hf hSubF
    simp only [lowerExpr, evalGenExpr]
    rw [hWire]
    simp only [evalRtlNode, myNd, sRes, tRes, fRes, hEvalS, hEvalT, hEvalF]
  | cmpLt w l r ihl ihr =>
    intro nextId hEw hSub
    rcases hEw with ⟨_, _, hl, hr⟩
    let lRes := lowerExpr nextId l
    let rRes := lowerExpr (nextId + lRes.2.length) r
    let myId := nextId + lRes.2.length + rRes.2.length
    let myNd : RtlNode := { id := myId, width := w, kind := .lutCmpLt lRes.1 rRes.1 }
    have hSubL : ∀ nd ∈ lRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, lRes, hM])
    have hSubR : ∀ nd ∈ rRes.2, nd ∈ net.nodes := fun nd hM => hSub nd (by simp [lowerExpr, lRes, rRes, hM])
    have hMemMy : myNd ∈ net.nodes := hSub myNd (by simp [lowerExpr, lRes, rRes, myNd, myId])
    have hL := lookupNode_of_mem_indexed hIdx hMemMy
    have hWire := hCons.1 myId myNd hL
    have hEvalL := ihl nextId hl hSubL
    have hEvalR := ihr (nextId + lRes.2.length) hr hSubR
    simp only [lowerExpr, evalGenExpr]
    rw [hWire]
    simp only [evalRtlNode, myNd, lRes, rRes, hEvalL, hEvalR]

/-- Helper: extracting the `i`-th register's lowered `dNode` ID and node inclusion from `lowerRegExprs`. -/
theorem lowerRegExprs_getElem :
    ∀ (regs : List GenStateReg) (nextId : Nat) (i : Nat) (hi : i < regs.length),
      ∃ base,
        (lowerRegExprs nextId regs).1[i]'(by
          have hLen : (lowerRegExprs nextId regs).1.length = regs.length := by
            clear hi i
            induction regs generalizing nextId with
            | nil => rfl
            | cons r rs ih => simp [lowerRegExprs, ih]
          omega) = (lowerExpr base (regs[i]'hi).nextExpr).1 ∧
        (∀ nd ∈ (lowerExpr base (regs[i]'hi).nextExpr).2, nd ∈ (lowerRegExprs nextId regs).2) := by
  intro regs
  induction regs with
  | nil => intro _ _ hi; cases hi
  | cons r rs ih =>
    intro nextId i hi
    cases i with
    | zero =>
      refine ⟨nextId, rfl, ?_⟩
      intro nd hM
      simp only [List.getElem_cons_zero] at hM
      simp [lowerRegExprs, hM]
    | succ i' =>
      let eRes := lowerExpr nextId r.nextExpr
      rcases ih (nextId + eRes.2.length) i' (Nat.lt_of_succ_lt_succ hi) with ⟨base, hId, hSub⟩
      refine ⟨base, hId, ?_⟩
      intro nd hM
      simp [lowerRegExprs, eRes, hSub nd hM]

/-- Helper: `lookupNode` at any register ID `i < p.regs.length` in `lowerGenLoopToRtl p target`
    returns the exact `dffReg` node with its lowered `dNode` and `resetInit`. -/
theorem lowerGenLoop_lookup_reg {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) {i : Nat} (hi : i < p.regs.length) :
    let dIds := (lowerRegExprs p.regs.length p.regs).1
    have hDlen : dIds.length = p.regs.length := by
      have hRegBound : ∀ r w, genRegWidthMap p.regs r = some w → r < p.regs.length :=
        fun _ _ hW => genRegWidthMap_lt hwf.regsIndexed hW
      exact (lowerRegExprs_invariants hRegBound p.regs p.regs.length (Nat.le_refl _)
        (fun r hM => (hwf.nextExprsOk r hM).2)).1
    lookupNode (lowerGenLoopToRtl p target) i =
      some { id := i, width := (p.regs[i]'hi).width,
             kind := .dffReg (dIds[i]'(by omega)) (p.regs[i]'hi).resetInit } := by
  intro dIds hDlen
  have hIdx := lowerGenLoop_nodesIndexed hwf
  have hRegLen : (buildRegNodes p.regs dIds).length = p.regs.length :=
    buildRegNodes_length p.regs dIds hDlen
  have hiNet : i < (lowerGenLoopToRtl p target).nodes.length := by
    simp only [lowerGenLoopToRtl, List.length_append]
    have hRL : (buildRegNodes p.regs (lowerRegExprs p.regs.length p.regs).1).length = p.regs.length := hRegLen
    omega
  rw [lookupNode_of_indexed hIdx hiNet]
  simp only [lowerGenLoopToRtl]
  have hiRN : i < (buildRegNodes p.regs dIds ++ (lowerRegExprs p.regs.length p.regs).2).length := by
    rw [List.length_append]; omega
  rw [List.getElem_append_left hiRN]
  rw [List.getElem_append_left (by omega : i < (buildRegNodes p.regs dIds).length)]
  have hGet := buildRegNodes_getElem p.regs dIds hDlen i hi
  rw [hGet, hwf.regsIndexed i hi]

/-- **Reset Equivalence Theorem**:
    `rtlReset (lowerGenLoopToRtl p target)` matches `genResetState p` bit-for-bit
    on every declared register! -/
theorem lowerGenLoop_reset_equiv {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) :
    StateRel p (genResetState p) (rtlReset (lowerGenLoopToRtl p target)) := by
  intro r hMem
  rcases List.mem_iff_getElem.mp hMem with ⟨i, hi, rfl⟩
  have hId : (p.regs[i]'hi).regId = i := hwf.regsIndexed i hi
  rw [hId]
  unfold genResetState rtlReset
  rw [lookupGenReg_of_indexed hwf.regsIndexed hi]
  rw [lowerGenLoop_lookup_reg hwf hi]

/-- **Single-Cycle State-Transition Commutation Theorem**:
    If Zed generation-loop state `st` corresponds to OpenXC7 flip-flop state `ff`,
    then after ONE clock cycle under ANY primary inputs `inp`, `genStep p st inp`
    corresponds bit-for-bit to `rtlTick (lowerGenLoopToRtl p target) ff inp`! -/
theorem lowerGenLoop_step_equiv {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) {st : StateEnv} {ff : FfState} (inp : InputEnv)
    (hRel : StateRel p st ff) :
    StateRel p (genStep p st inp) (rtlTick (lowerGenLoopToRtl p target) ff inp) := by
  let net := lowerGenLoopToRtl p target
  have hIdx : NodesIndexed net.nodes := lowerGenLoop_nodesIndexed hwf
  have hOrd : StrictIndexOrder net := lowerGenLoop_strictIndexOrder hwf
  have hCons : CombConsistent net ff inp (evalCombOrdered net ff inp) :=
    evalCombOrdered_consistent hIdx hOrd ff inp
  have hRegNodes : ∀ j (hj : j < p.regs.length),
      ∃ d rv, lookupNode net j = some { id := j, width := (p.regs[j]'hj).width, kind := .dffReg d rv } := by
    intro j hj
    exact ⟨_, _, lowerGenLoop_lookup_reg hwf hj⟩
  intro r hMem
  rcases List.mem_iff_getElem.mp hMem with ⟨i, hi, rfl⟩
  have hId : (p.regs[i]'hi).regId = i := hwf.regsIndexed i hi
  rw [hId]
  unfold genStep rtlTick
  rw [lookupGenReg_of_indexed hwf.regsIndexed hi]
  rw [lowerGenLoop_lookup_reg hwf hi]
  simp only [maskU_idem]
  rcases lowerRegExprs_getElem p.regs p.regs.length i hi with ⟨base, hDid, hSubExpr⟩
  rw [hDid]
  have hSubNet : ∀ nd ∈ (lowerExpr base (p.regs[i]'hi).nextExpr).2, nd ∈ net.nodes := by
    intro nd hM
    have hM2 := hSubExpr nd hM
    simp only [net, lowerGenLoopToRtl, List.mem_append]
    exact Or.inl (Or.inr hM2)
  have hEval := lowerExpr_eval_eq hwf hIdx hRel hRegNodes hCons
    (p.regs[i]'hi).nextExpr base (hwf.nextExprsOk (p.regs[i]'hi) (List.getElem_mem hi)).2 hSubNet
  rw [hEval]

/-- **CORE THEOREM 2 — CYCLE-EXACT MULTI-CYCLE STATE-TRANSITION EQUIVALENCE**:
    For EVERY well-formed Zed generation-loop program `p`, EVERY target `target`,
    EVERY arbitrary power-on unknown flip-flop state `initFf : FfState`,
    EVERY input trace `trace : Nat → InputEnv`, and EVERY clock cycle `t : Nat`:
    After 1 active-low reset cycle (`rst_n = 0`) followed by `t` normal clock cycles
    (`rst_n = 1`), EVERY register of `lowerGenLoopToRtl p target` holds the EXACT
    bit-for-bit same value as `genRun p trace t`! -/
theorem lowerGenLoop_cycle_exact_state_equiv
    {p : GenLoopProg} {target : FpgaTarget} (hwf : GenLoopWF p target)
    (initFf : FfState) (trace : Nat → InputEnv) (t : Nat) :
    StateRel p (genRun p trace t)
      (rtlRunAfterReset (lowerGenLoopToRtl p target) initFf trace t) := by
  induction t with
  | zero =>
    rw [genRun_zero, rtlRunAfterReset_zero]
    exact lowerGenLoop_reset_equiv hwf
  | succ k ih =>
    rw [genRun_succ, rtlRunAfterReset_succ]
    exact lowerGenLoop_step_equiv hwf (trace k) ih

/-- Pointwise exact equality form: for every register `i < p.regs.length` and every
    clock cycle `t`, the OpenXC7 flip-flop Q-output equals `genRun p trace t i`
    directly (no extra masking needed because both sides are canonical `< 2^w`)! -/
theorem lowerGenLoop_cycle_exact_reg_eq
    {p : GenLoopProg} {target : FpgaTarget} (hwf : GenLoopWF p target)
    (initFf : FfState) (trace : Nat → InputEnv) (t : Nat)
    {i : Nat} (hi : i < p.regs.length) :
    rtlRunAfterReset (lowerGenLoopToRtl p target) initFf trace t i =
      genRun p trace t i := by
  have hRel := lowerGenLoop_cycle_exact_state_equiv hwf initFf trace t
  have hMem : p.regs[i]'hi ∈ p.regs := List.getElem_mem hi
  have hId : (p.regs[i]'hi).regId = i := hwf.regsIndexed i hi
  have hAgree := hRel (p.regs[i]'hi) hMem
  rw [hId] at hAgree
  have hWpos : 0 < (p.regs[i]'hi).width := (hwf.regWidthsOk (p.regs[i]'hi) hMem).1
  have hGenCan : genRun p trace t i < 2 ^ (p.regs[i]'hi).width :=
    genRun_canonical hwf trace t hi
  rw [maskU_of_lt hWpos hGenCan] at hAgree
  have hRtlCan : rtlRunAfterReset (lowerGenLoopToRtl p target) initFf trace t i <
      2 ^ (p.regs[i]'hi).width := by
    cases t with
    | zero =>
      rw [rtlRunAfterReset_zero]
      exact rtlReset_canonical _ (lowerGenLoop_lookup_reg hwf hi) rfl hWpos
    | succ k =>
      rw [rtlRunAfterReset_succ]
      unfold rtlTick
      rw [lowerGenLoop_lookup_reg hwf hi]
      exact maskU_lt hWpos _
  rw [maskU_of_lt hWpos hRtlCan] at hAgree
  exact hAgree

/-- Helper: finding an `outPort` node with `portId` in `lowerOutputs nextId outs`. -/
theorem find_outPort_lowerOutputs {numRegs maxW : Nat} {regWidths : Nat → Option Nat}
    (hRegBound : ∀ r w, regWidths r = some w → r < numRegs) :
    ∀ (outs : List GenOutput) (nextId : Nat) (portId : Nat),
      numRegs ≤ nextId →
      (∀ o ∈ outs, o.outExpr.wf regWidths maxW) →
      match outs.find? (fun o => o.portId == portId) with
      | none =>
        (lowerOutputs nextId outs).find? (fun nd =>
          match nd.kind with
          | .outPort p _ => p == portId
          | _ => false) = none
      | some o =>
        ∃ base,
          (lowerOutputs nextId outs).find? (fun nd =>
            match nd.kind with
            | .outPort p _ => p == portId
            | _ => false) =
            some { id := base + (lowerExpr base o.outExpr).2.length,
                   width := o.width,
                   kind := .outPort o.portId (lowerExpr base o.outExpr).1 } ∧
          (∀ nd ∈ (lowerExpr base o.outExpr).2, nd ∈ lowerOutputs nextId outs) := by
  intro outs
  induction outs with
  | nil =>
    intro nextId portId _ _
    rfl
  | cons o rest ih =>
    intro nextId portId hGe hAllWf
    have hOWf := hAllWf o (by simp)
    have hRestWf : ∀ o' ∈ rest, o'.outExpr.wf regWidths maxW := fun o' hM => hAllWf o' (by simp [hM])
    have ⟨_, _, _, _, hNoOut⟩ := lowerExpr_invariants hRegBound o.outExpr nextId hGe hOWf
    let eRes := lowerExpr nextId o.outExpr
    let outId := nextId + eRes.2.length
    let outNd : RtlNode := { id := outId, width := o.width, kind := .outPort o.portId eRes.1 }
    have hFindNoneExpr : eRes.2.find? (fun nd =>
        match nd.kind with
        | .outPort p _ => p == portId
        | _ => false) = none := by
      rw [List.find?_eq_none]
      intro nd hM
      cases hk : nd.kind with
      | outPort p src => exact False.elim (hNoOut nd hM p src hk)
      | _ => simp
    have hAppendFind : ∀ (xs ys : List RtlNode) (pred : RtlNode → Bool),
        xs.find? pred = none → (xs ++ ys).find? pred = ys.find? pred := by
      intro xs ys pred hN
      induction xs with
      | nil => rfl
      | cons a as iha =>
        simp only [List.find?] at hN
        cases hpa : pred a with
        | true => simp [hpa] at hN
        | false =>
          simp only [hpa] at hN
          simp only [List.cons_append, List.find?, hpa]
          exact iha hN
    cases hEq : (o.portId == portId) with
    | true =>
      simp only [List.find?, hEq]
      refine ⟨nextId, ?_, ?_⟩
      · simp only [lowerOutputs]
        rw [List.append_assoc, hAppendFind _ _ _ hFindNoneExpr]
        simp [hEq]
      · intro nd hM
        simp [lowerOutputs, hM]
    | false =>
      simp only [List.find?, hEq]
      have hRec := ih (outId + 1) portId (by omega) hRestWf
      have hSkip : (lowerOutputs nextId (o :: rest)).find? (fun nd =>
          match nd.kind with
          | .outPort p _ => p == portId
          | _ => false) =
          (lowerOutputs (outId + 1) rest).find? (fun nd =>
            match nd.kind with
            | .outPort p _ => p == portId
            | _ => false) := by
        simp only [lowerOutputs]
        rw [List.append_assoc, hAppendFind _ _ _ hFindNoneExpr]
        simp [hEq]
        rfl
      rw [hSkip]
      cases hFindRest : rest.find? (fun o' => o'.portId == portId) with
      | none =>
        rw [hFindRest] at hRec
        exact hRec
      | some o' =>
        rw [hFindRest] at hRec
        rcases hRec with ⟨base, hF, hSub⟩
        refine ⟨base, hF, ?_⟩
        intro nd hM
        simp [lowerOutputs, outId, eRes, hSub nd hM]

/-- **Primary Output Equivalence Theorem**:
    Whenever Zed state `st` corresponds to OpenXC7 flip-flop state `ff`, the
    primary outputs of `lowerGenLoopToRtl p target` match `genOutputs p st inp`
    bit-for-bit on EVERY output port! -/
theorem lowerGenLoop_outputs_equiv {p : GenLoopProg} {target : FpgaTarget}
    (hwf : GenLoopWF p target) {st : StateEnv} {ff : FfState} (inp : InputEnv)
    (hRel : StateRel p st ff) :
    rtlOutputs (lowerGenLoopToRtl p target) ff inp = genOutputs p st inp := by
  let net := lowerGenLoopToRtl p target
  have hIdx : NodesIndexed net.nodes := lowerGenLoop_nodesIndexed hwf
  have hOrd : StrictIndexOrder net := lowerGenLoop_strictIndexOrder hwf
  have hCons : CombConsistent net ff inp (evalCombOrdered net ff inp) :=
    evalCombOrdered_consistent hIdx hOrd ff inp
  have hRegBound : ∀ r w, genRegWidthMap p.regs r = some w → r < p.regs.length :=
    fun _ _ hW => genRegWidthMap_lt hwf.regsIndexed hW
  have ⟨_, _, _, _, hNoOutNext⟩ := lowerRegExprs_invariants hRegBound p.regs p.regs.length
    (Nat.le_refl _) (fun r hM => (hwf.nextExprsOk r hM).2)
  have hNoOutRegs : NoOutPorts (buildRegNodes p.regs (lowerRegExprs p.regs.length p.regs).1) :=
    buildRegNodes_noOutPorts _ _
  have hNoOutPrefix : NoOutPorts (buildRegNodes p.regs (lowerRegExprs p.regs.length p.regs).1 ++
      (lowerRegExprs p.regs.length p.regs).2) :=
    noOutPorts_append hNoOutRegs hNoOutNext
  have hRegNodes : ∀ j (hj : j < p.regs.length),
      ∃ d rv, lookupNode net j = some { id := j, width := (p.regs[j]'hj).width, kind := .dffReg d rv } :=
    fun j hj => ⟨_, _, lowerGenLoop_lookup_reg hwf hj⟩
  funext portId
  unfold rtlOutputs genOutputs
  let pred : RtlNode → Bool := fun nd =>
    match nd.kind with
    | .outPort pid _ => pid == portId
    | _ => false
  have hPrefNone : (buildRegNodes p.regs (lowerRegExprs p.regs.length p.regs).1 ++
      (lowerRegExprs p.regs.length p.regs).2).find? pred = none := by
    rw [List.find?_eq_none]
    intro nd hM
    cases hk : nd.kind with
    | outPort pid src => exact False.elim (hNoOutPrefix nd hM pid src hk)
    | _ => simp [pred, hk]
  have hAppendFind : ∀ (xs ys : List RtlNode),
      xs.find? pred = none → (xs ++ ys).find? pred = ys.find? pred := by
    intro xs ys hN
    induction xs with
    | nil => rfl
    | cons a as iha =>
      simp only [List.find?] at hN
      cases hpa : pred a with
      | true => simp [hpa] at hN
      | false =>
        simp only [hpa] at hN
        simp only [List.cons_append, List.find?, hpa]
        exact iha hN
  have hFindNet : net.nodes.find? pred =
      (lowerOutputs (p.regs.length + (lowerRegExprs p.regs.length p.regs).2.length) p.outs).find? pred := by
    exact hAppendFind _ _ hPrefNone
  change (match net.nodes.find? pred with | some nd => maskU nd.width (evalCombOrdered net ff inp nd.id) | none => 0) = _
  rw [hFindNet]
  have hOutFind := find_outPort_lowerOutputs hRegBound p.outs
    (p.regs.length + (lowerRegExprs p.regs.length p.regs).2.length) portId
    (Nat.le_add_right _ _) (fun o hM => (hwf.outWidthsOk o hM).2.2.2)
  cases hG : p.outs.find? (fun o => o.portId == portId) with
  | none =>
    rw [hG] at hOutFind
    change (match (lowerOutputs _ p.outs).find? pred with | some nd => _ | none => 0) = 0
    rw [hOutFind]
  | some o =>
    rw [hG] at hOutFind
    rcases hOutFind with ⟨base, hF, hSubOut⟩
    change (match (lowerOutputs _ p.outs).find? pred with | some nd => _ | none => 0) = _
    rw [hF]
    let outNd : RtlNode := { id := base + (lowerExpr base o.outExpr).2.length,
                             width := o.width,
                             kind := .outPort o.portId (lowerExpr base o.outExpr).1 }
    have hMemOut : outNd ∈ net.nodes := by
      have hM : outNd ∈ lowerOutputs (p.regs.length + (lowerRegExprs p.regs.length p.regs).2.length) p.outs :=
        List.mem_of_find?_eq_some hF
      simp only [net, lowerGenLoopToRtl, List.mem_append]
      exact Or.inr hM
    have hLOut := lookupNode_of_mem_indexed hIdx hMemOut
    have hWireOut := hCons.1 outNd.id outNd hLOut
    dsimp only
    change maskU outNd.width (evalCombOrdered net ff inp outNd.id) = _
    rw [hWireOut]
    simp only [evalRtlNode, outNd, maskU_idem]
    have hMemO : o ∈ p.outs := List.mem_of_find?_eq_some hG
    have hSubNet : ∀ nd ∈ (lowerExpr base o.outExpr).2, nd ∈ net.nodes := by
      intro nd hM
      simp only [net, lowerGenLoopToRtl, List.mem_append]
      exact Or.inr (hSubOut nd hM)
    have hEval := lowerExpr_eval_eq hwf hIdx hRel hRegNodes hCons
      o.outExpr base (hwf.outWidthsOk o hMemO).2.2.2 hSubNet
    rw [hEval]

/-- **Cycle-Exact Multi-Cycle Output Equivalence Theorem**:
    For EVERY cycle `t : Nat`, EVERY arbitrary power-on unknown state `initFf`,
    and EVERY input trace `trace`, the primary outputs of the lowered OpenXC7 RTL
    equal the Zed generation-loop outputs bit-for-bit! -/
theorem lowerGenLoop_cycle_exact_outputs_equiv
    {p : GenLoopProg} {target : FpgaTarget} (hwf : GenLoopWF p target)
    (initFf : FfState) (trace : Nat → InputEnv) (t : Nat) :
    rtlOutputs (lowerGenLoopToRtl p target)
      (rtlRunAfterReset (lowerGenLoopToRtl p target) initFf trace t) (trace t) =
    genOutputs p (genRun p trace t) (trace t) :=
  lowerGenLoop_outputs_equiv hwf (trace t)
    (lowerGenLoop_cycle_exact_state_equiv hwf initFf trace t)

/-! ============================================================================
    PART 7: CONCRETE COUNTEREXAMPLE REFUTATION THEOREMS (CE1–CE6)
    ============================================================================ -/

/-- **CE1 — Zero-Delay Combinational Loop (`Delta(C) == 0`)**:
    Two combinational XOR/inverter LUT6 gates feeding each other with zero
    flip-flop delay (`n0 = n1 ^ 1`, `n1 = n0 ^ 1` via a constant `n2 = 1`).
    We prove FOUR refutations:
      1. `CombPath ce1LoopNet 0 0` holds, so `¬ CombAcyclic ce1LoopNet`;
      2. No topological rank certificate exists (`¬ ∃ rank, HasTopoRank ce1LoopNet rank`);
      3. The executable checker rejects it (`checkCombAcyclicByOrder ce1LoopNet = false`);
      4. Multiple distinct combinational fixed points exist (`wA ≠ wB`), proving
         that combinational cycles destroy unique steady-state determinism! -/
def ce1LoopNet : RtlNetlist :=
  { nodes := [
      { id := 0, width := 1, kind := .lutBin .bitXor 1 2 },
      { id := 1, width := 1, kind := .lutBin .bitXor 0 2 },
      { id := 2, width := 1, kind := .constLit 1 }
    ],
    target := .kintex7Lut6 }

theorem ce1_dep_0_1 : CombDep ce1LoopNet 0 1 := by
  refine ⟨{ id := 1, width := 1, kind := .lutBin .bitXor 0 2 }, rfl, ?_⟩
  simp [combFanIn]

theorem ce1_dep_1_0 : CombDep ce1LoopNet 1 0 := by
  refine ⟨{ id := 0, width := 1, kind := .lutBin .bitXor 1 2 }, rfl, ?_⟩
  simp [combFanIn]

theorem ce1_has_comb_cycle : CombPath ce1LoopNet 0 0 :=
  .step ce1_dep_0_1 (.single ce1_dep_1_0)

theorem ce1_not_combAcyclic : ¬ CombAcyclic ce1LoopNet := by
  intro hAcyc
  exact hAcyc 0 ce1_has_comb_cycle

theorem ce1_no_topo_rank : ¬ ∃ rank : Nat → Nat, HasTopoRank ce1LoopNet rank := by
  intro ⟨rank, hRank⟩
  exact ce1_not_combAcyclic (combAcyclic_of_hasTopoRank hRank)

theorem ce1_checker_rejects : checkCombAcyclicByOrder ce1LoopNet = false := rfl

/-- Two distinct combinational fixed points `(n0=0, n1=1, n2=1)` and `(n0=1, n1=0, n2=1)`
    for `ce1LoopNet`, proving non-uniqueness of steady state under a combinational cycle! -/
def ce1WireA : WireEnv
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ => 0

def ce1WireB : WireEnv
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | _ => 0

theorem ce1_wireA_consistent (ff : FfState) (inp : InputEnv) :
    CombConsistent ce1LoopNet ff inp ce1WireA := by
  refine ⟨?_, ?_⟩
  · intro v nd hL
    cases v with
    | zero =>
      simp [lookupNode, ce1LoopNet] at hL; subst hL; rfl
    | succ v1 =>
      cases v1 with
      | zero =>
        simp [lookupNode, ce1LoopNet] at hL; subst hL; rfl
      | succ v2 =>
        cases v2 with
        | zero =>
          simp [lookupNode, ce1LoopNet] at hL; subst hL; rfl
        | succ v3 =>
          simp [lookupNode, ce1LoopNet] at hL
  · intro v hNone
    cases v with
    | zero => simp [lookupNode, ce1LoopNet] at hNone
    | succ v1 =>
      cases v1 with
      | zero => simp [lookupNode, ce1LoopNet] at hNone
      | succ v2 =>
        cases v2 with
        | zero => simp [lookupNode, ce1LoopNet] at hNone
        | succ v3 => rfl

theorem ce1_wireB_consistent (ff : FfState) (inp : InputEnv) :
    CombConsistent ce1LoopNet ff inp ce1WireB := by
  refine ⟨?_, ?_⟩
  · intro v nd hL
    cases v with
    | zero =>
      simp [lookupNode, ce1LoopNet] at hL; subst hL; rfl
    | succ v1 =>
      cases v1 with
      | zero =>
        simp [lookupNode, ce1LoopNet] at hL; subst hL; rfl
      | succ v2 =>
        cases v2 with
        | zero =>
          simp [lookupNode, ce1LoopNet] at hL; subst hL; rfl
        | succ v3 =>
          simp [lookupNode, ce1LoopNet] at hL
  · intro v hNone
    cases v with
    | zero => simp [lookupNode, ce1LoopNet] at hNone
    | succ v1 =>
      cases v1 with
      | zero => simp [lookupNode, ce1LoopNet] at hNone
      | succ v2 =>
        cases v2 with
        | zero => simp [lookupNode, ce1LoopNet] at hNone
        | succ v3 => rfl

theorem ce1_non_unique_fixpoint (ff : FfState) (inp : InputEnv) :
    CombConsistent ce1LoopNet ff inp ce1WireA ∧
    CombConsistent ce1LoopNet ff inp ce1WireB ∧
    ce1WireA ≠ ce1WireB := by
  refine ⟨ce1_wireA_consistent ff inp, ce1_wireB_consistent ff inp, ?_⟩
  intro hEq
  have h0 : ce1WireA 0 = ce1WireB 0 := congrFun hEq 0
  cases h0

/-- **CE2 — Omitted Reset Clause on a Flip-Flop**:
    If a buggy RTL emitter omits the `if (!rst_n)` reset branch for register `0`
    (leaving `ff 0` untouched on reset), two power-on unknown states `ff1 0 = 0x11`
    and `ff2 0 = 0x22` remain permanently distinguishable after reset! -/
def buggyNoResetStep (net : RtlNetlist) (rstN : Bool) (ff : FfState) (inp : InputEnv) : FfState :=
  if !rstN then ff else rtlTick net ff inp

theorem ce2_omitted_reset_breaks_determinism (net : RtlNetlist) (inp : InputEnv) :
    let ff1 : FfState := fun _ => 0x11
    let ff2 : FfState := fun _ => 0x22
    buggyNoResetStep net false ff1 inp 0 ≠ buggyNoResetStep net false ff2 inp 0 := by
  simp [buggyNoResetStep]

/-- **CE3 — Blocking (`=`) Sequential Update Hazard vs. Non-Blocking (`<=`) Swap**:
    Consider the 2-register Zed generation-loop swap:
      `initial .a = 5; initial .b = 9; a' = b; b' = a;`
    Under simultaneous non-blocking semantics (`genStep` / `rtlTick`), after 1 cycle
    `(a, b) = (9, 5)`. Under a buggy sequential blocking update (`a := b; b := a`),
    register `b` reads the ALREADY-OVERWRITTEN `a`, producing `(9, 9) ≠ (9, 5)`! -/
def ce3SwapProg : GenLoopProg :=
  { regs := [
      { regId := 0, width := 8, resetInit := 5, nextExpr := .regVar 1 8 },
      { regId := 1, width := 8, resetInit := 9, nextExpr := .regVar 0 8 }
    ],
    outs := [
      { portId := 0, width := 8, outExpr := .regVar 0 8 },
      { portId := 1, width := 8, outExpr := .regVar 1 8 }
    ] }

def buggyBlockingStep (p : GenLoopProg) (st : StateEnv) (inp : InputEnv) : StateEnv :=
  p.regs.foldl (fun acc reg =>
    updateFn acc reg.regId (maskU reg.width (evalGenExpr acc inp reg.nextExpr))) st

theorem ce3_blocking_update_corrupts_swap :
    let st0 := genResetState ce3SwapProg
    let inp : InputEnv := fun _ => 0
    genStep ce3SwapProg st0 inp 0 = 9 ∧
    genStep ce3SwapProg st0 inp 1 = 5 ∧
    buggyBlockingStep ce3SwapProg st0 inp 0 = 9 ∧
    buggyBlockingStep ce3SwapProg st0 inp 1 = 9 ∧
    buggyBlockingStep ce3SwapProg st0 inp 1 ≠ genStep ce3SwapProg st0 inp 1 := by
  decide

/-- **CE4 — Fail-Closed OpenXC7 / Kintex-7 Admissibility Rejections**:
    Proves that host I/O ports (`stdio`), floating-point operations, dynamic
    allocations, unbounded loops, and 65-bit wires are all rejected on `kintex7Lut6`. -/
theorem ce4_kintex7_admissibility_rejections :
    checkAdmissible .kintex7Lut6 true  false false .stdio   false 16 32   = .hostPortRejected ∧
    checkAdmissible .kintex7Lut6 true  false false .fifoPin true  16 32   = .floatOpRejected ∧
    checkAdmissible .kintex7Lut6 true  true  false .fifoPin false 16 32   = .dynamicAllocRejected ∧
    checkAdmissible .kintex7Lut6 true  false true  .fifoPin false 16 32   = .unboundedLoopRejected ∧
    checkAdmissible .kintex7Lut6 false false false .fifoPin false 16 32   = .nonTotalRejected ∧
    checkAdmissible .kintex7Lut6 true  false false .fifoPin false 65 32   = .bitWidthOverflow ∧
    checkAdmissible .kintex7Lut6 true  false false .fifoPin false 16 4097 = .queueBoundExceeded := by
  decide

/-- **CE5 — Unmasked Bit-Width Overflow Divergence**:
    Proves that omitting `maskU 8` on 8-bit unsigned addition produces `256` instead
    of hardware wrap-around `0`, diverging from Kintex-7 8-bit CARRY4 arithmetic. -/
theorem ce5_unmasked_add_diverges :
    evalHwBinOp .add 8 255 1 = 0 ∧ (255 + 1 : Nat) ≠ evalHwBinOp .add 8 255 1 := by
  decide

/-- **CE6 — Uncut 7-Stage LUT Chain Exceeds Kintex-7 `maxCombDepth = 6`**:
    A chain of 7 cascaded ALU additions has combinational depth `7 > 6`, so no
    depth certificate within Kintex-7's 6-LUT timing budget exists without
    inserting an `FDRE` pipeline register. -/
def makeAddChainExpr : Nat → GenExpr
  | 0     => .inPort 0 16
  | n + 1 => .binOp .add 16 (makeAddChainExpr n) (.constLit 16 1)

theorem ce6_seven_stage_chain_exceeds_kintex7_depth :
    (makeAddChainExpr 7).combDepth = 7 ∧
    (targetLimits .kintex7Lut6).maxCombDepth = 6 ∧
    (targetLimits .kintex7Lut6).maxCombDepth < (makeAddChainExpr 7).combDepth := by
  decide

/-! ============================================================================
    PART 8: KERNEL-CHECKED EXECUTABLE POSITIVE WITNESS SUITE & MASTER THEOREM
    ============================================================================ -/

/-- **Witness 1 — 8-Bit Synchronous Counter with Enable & Mux**:
    `initial .cnt = 0; cnt' = mux(en, cnt + 1, cnt); out0 = cnt;`
    Input port 0 = `en` (1-bit enable). -/
def witnessCounterProg : GenLoopProg :=
  { regs := [
      { regId := 0, width := 8, resetInit := 0,
        nextExpr := .mux 8 (.inPort 0 1)
          (.binOp .add 8 (.regVar 0 8) (.constLit 8 1))
          (.regVar 0 8) }
    ],
    outs := [
      { portId := 0, width := 8, outExpr := .regVar 0 8 }
    ] }

theorem witnessCounter_wf : GenLoopWF witnessCounterProg .kintex7Lut6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => rfl
    | succ _ => simp [witnessCounterProg] at hi
  · intro r hM
    simp [witnessCounterProg] at hM; subst hM; decide
  · intro r hM
    simp [witnessCounterProg] at hM; subst hM
    refine ⟨rfl, ?_⟩
    simp [GenExpr.wf, genRegWidthMap, lookupGenReg, witnessCounterProg, targetLimits]
  · intro o hM
    simp [witnessCounterProg] at hM; subst hM
    refine ⟨by decide, by decide, rfl, ?_⟩
    simp [GenExpr.wf, genRegWidthMap, lookupGenReg, witnessCounterProg, targetLimits]
  · intro i j hi hj _
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ _ => simp [witnessCounterProg] at hj
    | succ _ => simp [witnessCounterProg] at hi

def witnessCounterRtl : RtlNetlist :=
  lowerGenLoopToRtl witnessCounterProg .kintex7Lut6

theorem witnessCounter_acyclic_check :
    checkCombAcyclicByOrder witnessCounterRtl = true := rfl

theorem witnessCounter_acyclic :
    CombAcyclic witnessCounterRtl :=
  lowerGenLoop_combAcyclic witnessCounter_wf

/-- Concrete 6-cycle execution of `witnessCounterRtl` starting from arbitrary
    corrupted power-on state `ff0 = 0xAB`, with enable pattern `[1, 1, 0, 1, 1, 1]`. -/
def witnessCounterTrace : Nat → InputEnv
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | 2 => fun _ => 0
  | 3 => fun _ => 1
  | 4 => fun _ => 1
  | _ => fun _ => 1

theorem witnessCounter_6cycles_exact :
    let ff0 : FfState := fun _ => 0xAB
    rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace 0 0 = 0 ∧
    rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace 1 0 = 1 ∧
    rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace 2 0 = 2 ∧
    rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace 3 0 = 2 ∧
    rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace 4 0 = 3 ∧
    rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace 5 0 = 4 ∧
    (∀ t, t ≤ 5 →
      rtlRunAfterReset witnessCounterRtl ff0 witnessCounterTrace t 0 =
        genRun witnessCounterProg witnessCounterTrace t 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro t _
  exact lowerGenLoop_cycle_exact_reg_eq witnessCounter_wf (fun _ => 0xAB) witnessCounterTrace t (by decide)

/-- **Witness 2 — 2-Register Simultaneous Ping-Pong Swap (`ce3SwapProg`)**:
    Proves that `lowerGenLoopToRtl ce3SwapProg .kintex7Lut6` is well-formed,
    combinational-loop-free, and swaps `(5, 9) -> (9, 5) -> (5, 9) -> (9, 5)`
    cycle-for-cycle from ANY power-on unknown state! -/
theorem witnessSwap_wf : GenLoopWF ce3SwapProg .kintex7Lut6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => rfl
    | succ i1 =>
      cases i1 with
      | zero => rfl
      | succ _ => simp [ce3SwapProg] at hi; omega
  · intro r hM
    simp [ce3SwapProg] at hM
    rcases hM with rfl | rfl <;> decide
  · intro r hM
    simp [ce3SwapProg] at hM
    rcases hM with rfl | rfl
    · exact ⟨rfl, by simp [GenExpr.wf, genRegWidthMap, lookupGenReg, ce3SwapProg, targetLimits]⟩
    · exact ⟨rfl, by simp [GenExpr.wf, genRegWidthMap, lookupGenReg, ce3SwapProg, targetLimits]⟩
  · intro o hM
    simp [ce3SwapProg] at hM
    rcases hM with rfl | rfl
    · exact ⟨by decide, by decide, rfl, by simp [GenExpr.wf, genRegWidthMap, lookupGenReg, ce3SwapProg, targetLimits]⟩
    · exact ⟨by decide, by decide, rfl, by simp [GenExpr.wf, genRegWidthMap, lookupGenReg, ce3SwapProg, targetLimits]⟩
  · intro i j hi hj hEq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j1 =>
        cases j1 with
        | zero => simp [ce3SwapProg] at hEq
        | succ _ => simp [ce3SwapProg] at hj; omega
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => simp [ce3SwapProg] at hEq
        | succ j1 =>
          cases j1 with
          | zero => rfl
          | succ _ => simp [ce3SwapProg] at hj; omega
      | succ _ => simp [ce3SwapProg] at hi; omega

def witnessSwapRtl : RtlNetlist :=
  lowerGenLoopToRtl ce3SwapProg .kintex7Lut6

theorem witnessSwap_acyclic_check :
    checkCombAcyclicByOrder witnessSwapRtl = true := rfl

theorem witnessSwap_4cycles_exact :
    let ff0 : FfState := fun _ => 0xFF
    let tr : Nat → InputEnv := fun _ _ => 0
    rtlRunAfterReset witnessSwapRtl ff0 tr 0 0 = 5 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 0 1 = 9 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 1 0 = 9 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 1 1 = 5 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 2 0 = 5 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 2 1 = 9 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 3 0 = 9 ∧
    rtlRunAfterReset witnessSwapRtl ff0 tr 3 1 = 5 := by
  decide

/-- **Witness 3 — 16-Bit Shift-Accumulate & Saturating Threshold Comparator**:
    `initial .acc = 0; acc' = acc + (in0 << 1); out0 = (acc < 100) ? acc : 100;` -/
def witnessAccProg : GenLoopProg :=
  { regs := [
      { regId := 0, width := 16, resetInit := 0,
        nextExpr := .binOp .add 16 (.regVar 0 16) (.shiftOp .shl 16 (.inPort 0 16) 1) }
    ],
    outs := [
      { portId := 0, width := 16,
        outExpr := .mux 16
          (.cmpLt 1 (.regVar 0 16) (.constLit 16 100))
          (.regVar 0 16)
          (.constLit 16 100) }
    ] }

theorem witnessAcc_wf : GenLoopWF witnessAccProg .kintex7Lut6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => rfl
    | succ _ => simp [witnessAccProg] at hi
  · intro r hM
    simp [witnessAccProg] at hM; subst hM; decide
  · intro r hM
    simp [witnessAccProg] at hM; subst hM
    refine ⟨rfl, ?_⟩
    simp [GenExpr.wf, genRegWidthMap, lookupGenReg, witnessAccProg, targetLimits]
  · intro o hM
    simp [witnessAccProg] at hM; subst hM
    refine ⟨by decide, by decide, rfl, ?_⟩
    simp [GenExpr.wf, genRegWidthMap, lookupGenReg, witnessAccProg, targetLimits]
  · intro i j hi hj _
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ _ => simp [witnessAccProg] at hj
    | succ _ => simp [witnessAccProg] at hi

def witnessAccRtl : RtlNetlist :=
  lowerGenLoopToRtl witnessAccProg .kintex7Lut6

theorem witnessAcc_acyclic_check :
    checkCombAcyclicByOrder witnessAccRtl = true := rfl

theorem witnessAcc_comb_depth_within_kintex7 :
    (witnessAccProg.regs[0]'(by decide)).nextExpr.combDepth ≤ (targetLimits .kintex7Lut6).maxCombDepth ∧
    (witnessAccProg.outs[0]'(by decide)).outExpr.combDepth ≤ (targetLimits .kintex7Lut6).maxCombDepth := by
  decide

theorem witnessAcc_saturating_trace :
    let ff0 : FfState := fun _ => 0xDEAD
    let tr : Nat → InputEnv := fun _ _ => 30  -- adds 30 << 1 = 60 each cycle
    rtlOutputs witnessAccRtl (rtlRunAfterReset witnessAccRtl ff0 tr 0) (tr 0) 0 = 0 ∧
    rtlOutputs witnessAccRtl (rtlRunAfterReset witnessAccRtl ff0 tr 1) (tr 1) 0 = 60 ∧
    rtlOutputs witnessAccRtl (rtlRunAfterReset witnessAccRtl ff0 tr 2) (tr 2) 0 = 100 ∧
    rtlRunAfterReset witnessAccRtl ff0 tr 2 0 = 120 := by
  decide

/-- **Witness 4 — OpenXC7 Kintex-7 Admissibility Positive Witness**: -/
theorem witness_kintex7_admissible_ok :
    checkAdmissible .kintex7Lut6 true false false .fifoPin false 16 1024 = .ok .kintex7Lut6 ∧
    checkAdmissible .kintex7Lut6 true false false .clock   false 64 4096 = .ok .kintex7Lut6 := by
  decide

/-- **MASTER COMBINED SOUNDNESS THEOREM (`backend_fpga_openxc7_rtl_lowering_master_soundness`)**:
    For EVERY well-formed Zed synchronous generation-loop program `p` targeting
    OpenXC7 / Kintex-7 (`target`), letting `net := lowerGenLoopToRtl p target`:
      1. **Combinational Acyclicity**: `CombAcyclic net` (zero `Delta(C) == 0` loops);
      2. **Unique Combinational Steady-State Fixed Point**: for every `(ff, inp)`,
         `evalCombOrdered net ff inp` is the unique solution to `CombConsistent net ff inp`;
      3. **Reset Determinism**: for ANY two arbitrary power-on unknown flip-flop
         states `ff1, ff2` and ANY reset-cycle inputs `inp1, inp2`, asserting active-low
         reset (`rst_n = 0`) drives both chips into the exact same canonical state
         `rtlReset net`, and all post-reset states and outputs agree bit-for-bit;
      4. **Cycle-Exact State-Transition & Output Equivalence**: for EVERY arbitrary
         power-on state `initFf`, EVERY input trace `trace`, and EVERY cycle `t : Nat`,
         every flip-flop register `i < p.regs.length` and every primary output port
         in `net` matches `genRun p trace t` and `genOutputs` bit-for-bit! -/
theorem backend_fpga_openxc7_rtl_lowering_master_soundness
    {p : GenLoopProg} {target : FpgaTarget} (hwf : GenLoopWF p target) :
    let net := lowerGenLoopToRtl p target
    -- (1) Combinational Acyclicity
    CombAcyclic net ∧
    -- (2) Unique Combinational Fixed Point
    (∀ ff inp wires, CombConsistent net ff inp wires → wires = evalCombOrdered net ff inp) ∧
    -- (3) Reset Determinism (Arbitrary Power-On Unknown Erasure)
    (∀ ff1 ff2 inp1 inp2, rtlStep net false ff1 inp1 = rtlStep net false ff2 inp2) ∧
    (∀ ff1 ff2 trace t, rtlRunAfterReset net ff1 trace t = rtlRunAfterReset net ff2 trace t) ∧
    -- (4) Cycle-Exact State-Transition & Output Equivalence
    (∀ initFf trace t i, i < p.regs.length →
      rtlRunAfterReset net initFf trace t i = genRun p trace t i) ∧
    (∀ initFf trace t,
      rtlOutputs net (rtlRunAfterReset net initFf trace t) (trace t) =
        genOutputs p (genRun p trace t) (trace t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lowerGenLoop_combAcyclic hwf
  · intro ff inp wires hCons
    exact evalCombOrdered_unique (lowerGenLoop_nodesIndexed hwf)
      (lowerGenLoop_strictIndexOrder hwf) ff inp hCons
  · intro ff1 ff2 inp1 inp2
    exact rtlStep_reset_erases_unknown_state _ ff1 ff2 inp1 inp2
  · intro ff1 ff2 trace t
    exact rtlRunAfterReset_independent_of_initFf _ ff1 ff2 trace t
  · intro initFf trace t i hi
    exact lowerGenLoop_cycle_exact_reg_eq hwf initFf trace t hi
  · intro initFf trace t
    exact lowerGenLoop_cycle_exact_outputs_equiv hwf initFf trace t

end ZedVerify.BackendFpgaOpenXc7RtlLoweringSound
