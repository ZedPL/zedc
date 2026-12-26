/-
  Wave 74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FpgaKintex7Bram18PipelineFsmSound.lean

  OpenXC7 / Kintex-7 Synchronous BRAM18 Dual-Port Memory & Pipelined Generation-Loop
  FSM Synthesis Soundness:
  Formalizes and machine-proves the hardware semantics and synthesis correctness of
  synchronous `RAMB18E1` (BRAM18) True Dual-Port block RAM and 3-stage pipelined
  ping-pong generation-loop FSMs for Zed's planned OpenXC7/Kintex-7 (`xc7k325t-2`)
  FPGA backend:

    1. Kintex-7 `RAMB18E1` (`BRAM18`) True Dual-Port (TDP) synchronous memory model:
       `BramWriteMode` (`writeFirst`, `readFirst`, `noChange`), `BramPortReq`
       (`en`, `we`, `ssr`, `addr`, `di`), `Bram18Config`, `Bram18State`, UG473
       same-address dual-port conflict detection (`tdpSameAddrConflict`), sticky
       collision flag tracking, memory length preservation, Port A / Port B write
       commutativity under conflict-freedom, frame preservation, next-cycle
       write-to-read visibility, `EN` hold semantics, and `SSR` synchronous
       output-register reset determinism.
    2. Pure sequential reference semantics (`refGenStep`, `refRunGens`) for
       multi-generation array kernels over `arrayLen` elements and `numGenerations`
       iterations.
    3. Cycle-accurate 3-stage pipelined generation-loop FSM (`FETCH -> COMPUTE ->
       WRITEBACK`, initiation interval `II = 1`) with ping-pong BRAM18 bank
       partitioning (`Bank 0 = [0, N)`, `Bank 1 = [N, 2N)`), dedicated Port A
       synchronous read from `srcBank = gen % 2`, dedicated Port B synchronous write
       to `dstBank = (gen + 1) % 2`, and an explicit pipeline drain barrier before
       bank swap.
    4. Fail-closed synthesis admissibility gate (`verifyPipelineSynthConfig`),
       bank-address disjointness (`bankAddr_disjoint_of_ne_bank`), single-cycle
       zero-RAW / zero-collision invariant preservation (`stepFsm_preserves_inv`,
       `fsm_zero_tdp_conflict`), synchronous reset determinism
       (`resetFsm_deterministic`, `runFsm_deterministic`), exact per-generation
       cycle count (`runFsm_one_generation_exact`, `arrayLen + 3` cycles), and
       master end-to-end multi-generation soundness
       (`master_bram18_pipeline_fsm_sound`).
    5. Concrete executable positive witnesses (`decide`) and 4 constructive
       negative-control counterexample theorems (`decide`):
       - CE1: Omitting the pipeline drain barrier causes inter-generation RAW
         hazards and corrupted output.
       - CE2: Insufficient BRAM18 depth (`depth < 2 * arrayLen`) is rejected
         fail-closed and silently drops bank-1 writes if forced.
       - CE3: Simultaneous Port A / Port B same-address writes trigger
         `tdpSameAddrConflict`, latch `collisionFlag`, and break commutativity.
       - CE4: Enabling `DOA_REG` (`useOutputRegA = true`) without retiming the
         1-cycle BRAM pipeline is rejected fail-closed and shifts pipeline data.
    6. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/FpgaKintex7Bram18PipelineFsmSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/FpgaKintex7Bram18PipelineFsmSound.lean
-/

namespace ZedVerify.FpgaKintex7Bram18PipelineFsmSound

/-! ## Section 1: Kintex-7 `RAMB18E1` (BRAM18) True Dual-Port Synchronous Memory Model -/

/-- Xilinx 7-Series `RAMB18E1` per-port write-mode attribute (`WRITE_MODE_A` / `WRITE_MODE_B`). -/
inductive BramWriteMode where
  | writeFirst
  | readFirst
  | noChange
  deriving DecidableEq, Repr

/-- Single-cycle synchronous request on one `RAMB18E1` port (Port A or Port B). -/
structure BramPortReq where
  en   : Bool
  we   : Bool
  ssr  : Bool
  addr : Nat
  di   : Nat
  deriving DecidableEq, Repr

/-- Inactive (idle) BRAM18 port request (`EN = 0`). -/
def BramPortReq.nop : BramPortReq :=
  { en := false, we := false, ssr := false, addr := 0, di := 0 }

/-- Synchronous read request (`EN = 1, WE = 0, SSR = 0`). -/
def BramPortReq.read (addr : Nat) : BramPortReq :=
  { en := true, we := false, ssr := false, addr := addr, di := 0 }

/-- Synchronous write request (`EN = 1, WE = 1, SSR = 0`). -/
def BramPortReq.write (addr di : Nat) : BramPortReq :=
  { en := true, we := true, ssr := false, addr := addr, di := di }

/-- Synchronous output-register reset request (`EN = 1, WE = 0, SSR = 1`). -/
def BramPortReq.resetOut : BramPortReq :=
  { en := true, we := false, ssr := true, addr := 0, di := 0 }

/-- Static configuration of a Kintex-7 `RAMB18E1` primitive. -/
structure Bram18Config where
  depth         : Nat
  modeA         : BramWriteMode
  modeB         : BramWriteMode
  srvalA        : Nat
  srvalB        : Nat
  useOutputRegA : Bool
  useOutputRegB : Bool
  deriving DecidableEq, Repr

/-- Cycle-accurate architectural state of a Kintex-7 `RAMB18E1` True Dual-Port BRAM. -/
structure Bram18State where
  mem           : List Nat
  doA           : Nat
  doB           : Nat
  regA          : Nat
  regB          : Nat
  collisionFlag : Bool
  deriving DecidableEq, Repr

/-- Read word at `addr` from BRAM backing array (returns `0` if out of bounds). -/
def memRead (mem : List Nat) (addr : Nat) : Nat :=
  mem.getD addr 0

/-- Write word `val` at `addr` in BRAM backing array (no-op if `addr ≥ mem.length`). -/
def memWrite (mem : List Nat) (addr val : Nat) : List Nat :=
  mem.set addr val

theorem memWrite_length (mem : List Nat) (addr val : Nat) :
    (memWrite mem addr val).length = mem.length := by
  simp [memWrite]

theorem memRead_memWrite_self (mem : List Nat) (addr val : Nat) (h : addr < mem.length) :
    memRead (memWrite mem addr val) addr = val := by
  simp [memRead, memWrite, List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem memRead_memWrite_ne (mem : List Nat) (addr k val : Nat) (hne : k ≠ addr) :
    memRead (memWrite mem addr val) k = memRead mem k := by
  simp [memRead, memWrite, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem memWrite_comm (mem : List Nat) (a1 v1 a2 v2 : Nat) (hne : a1 ≠ a2) :
    memWrite (memWrite mem a1 v1) a2 v2 = memWrite (memWrite mem a2 v2) a1 v1 := by
  apply List.ext_getElem?
  intro i
  simp only [memWrite]
  by_cases hi1 : i = a1
  · subst hi1
    rw [List.getElem?_set_ne (Ne.symm hne)]
    by_cases hlt : i < mem.length
    · rw [List.getElem?_set_self hlt, List.getElem?_set_self (by simp [hlt])]
    · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by simp; omega)]
  · by_cases hi2 : i = a2
    · subst hi2
      rw [List.getElem?_set_ne (Ne.symm hi1)]
      by_cases hlt : i < mem.length
      · rw [List.getElem?_set_self (by simp [hlt]), List.getElem?_set_self hlt]
      · rw [List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_set_ne (Ne.symm hi2), List.getElem?_set_ne (Ne.symm hi1),
          List.getElem?_set_ne (Ne.symm hi1), List.getElem?_set_ne (Ne.symm hi2)]

/-- Conservative UG473 Kintex-7 True Dual-Port same-address conflict predicate:
    true iff both ports are enabled on the same address and at least one port writes. -/
def tdpSameAddrConflict (reqA reqB : BramPortReq) : Bool :=
  reqA.en && reqB.en && (reqA.we || reqB.we) && (reqA.addr == reqB.addr)

/-- Next latch output `do` for a single BRAM18 port on a rising clock edge. -/
def nextPortDo (mode : BramWriteMode) (srval : Nat) (mem : List Nat)
    (oldDo : Nat) (req : BramPortReq) : Nat :=
  if !req.en then
    oldDo
  else if req.ssr then
    srval
  else if req.we then
    match mode with
    | .writeFirst => req.di
    | .readFirst  => memRead mem req.addr
    | .noChange   => oldDo
  else
    memRead mem req.addr

/-- Apply a single port's write to the BRAM backing array (only when `en && we`). -/
def applyPortMemWrite (mem : List Nat) (req : BramPortReq) : List Nat :=
  if req.en && req.we then memWrite mem req.addr req.di else mem

/-- Port-A-first memory update order. -/
def updateMemAB (mem : List Nat) (reqA reqB : BramPortReq) : List Nat :=
  applyPortMemWrite (applyPortMemWrite mem reqA) reqB

/-- Port-B-first memory update order (for commutativity verification). -/
def updateMemBA (mem : List Nat) (reqA reqB : BramPortReq) : List Nat :=
  applyPortMemWrite (applyPortMemWrite mem reqB) reqA

/-- Cycle-accurate single-edge state transition for a Kintex-7 `RAMB18E1` TDP BRAM. -/
def stepBram18 (cfg : Bram18Config) (st : Bram18State)
    (reqA reqB : BramPortReq) : Bram18State :=
  let nextDoA := nextPortDo cfg.modeA cfg.srvalA st.mem st.doA reqA
  let nextDoB := nextPortDo cfg.modeB cfg.srvalB st.mem st.doB reqB
  let nextRegA := if reqA.en then (if reqA.ssr then cfg.srvalA else st.doA) else st.regA
  let nextRegB := if reqB.en then (if reqB.ssr then cfg.srvalB else st.doB) else st.regB
  let nextMem := updateMemAB st.mem reqA reqB
  let conflict := tdpSameAddrConflict reqA reqB
  { mem := nextMem
    doA := nextDoA
    doB := nextDoB
    regA := nextRegA
    regB := nextRegB
    collisionFlag := st.collisionFlag || conflict }

/-- Observable Port A output word (selects `regA` if `DOA_REG` is enabled, else `doA`). -/
def bramOutA (cfg : Bram18Config) (st : Bram18State) : Nat :=
  if cfg.useOutputRegA then st.regA else st.doA

/-- Observable Port B output word (selects `regB` if `DOB_REG` is enabled, else `doB`). -/
def bramOutB (cfg : Bram18Config) (st : Bram18State) : Nat :=
  if cfg.useOutputRegB then st.regB else st.doB

theorem applyPortMemWrite_length (mem : List Nat) (req : BramPortReq) :
    (applyPortMemWrite mem req).length = mem.length := by
  unfold applyPortMemWrite
  split <;> simp [memWrite_length]

theorem stepBram18_preserves_length (cfg : Bram18Config) (st : Bram18State)
    (reqA reqB : BramPortReq) :
    (stepBram18 cfg st reqA reqB).mem.length = st.mem.length := by
  simp [stepBram18, updateMemAB, applyPortMemWrite_length]

theorem stepBram18_no_conflict_preserves_collisionFlag (cfg : Bram18Config) (st : Bram18State)
    (reqA reqB : BramPortReq)
    (hclean : st.collisionFlag = false)
    (hnoconf : tdpSameAddrConflict reqA reqB = false) :
    (stepBram18 cfg st reqA reqB).collisionFlag = false := by
  simp [stepBram18, hclean, hnoconf]

/-- Under UG473 conflict-freedom (`tdpSameAddrConflict = false`), Port A and Port B
    memory writes strictly commute. -/
theorem updateMemAB_eq_updateMemBA_of_no_conflict (mem : List Nat) (reqA reqB : BramPortReq)
    (hnoconf : tdpSameAddrConflict reqA reqB = false) :
    updateMemAB mem reqA reqB = updateMemBA mem reqA reqB := by
  unfold updateMemAB updateMemBA applyPortMemWrite
  by_cases hA : (reqA.en && reqA.we) = true
  · by_cases hB : (reqB.en && reqB.we) = true
    · simp only [hA, hB, ↓reduceIte]
      have hAen : reqA.en = true := (Bool.and_eq_true _ _).mp hA |>.1
      have hAwe : reqA.we = true := (Bool.and_eq_true _ _).mp hA |>.2
      have hBen : reqB.en = true := (Bool.and_eq_true _ _).mp hB |>.1
      have hne : reqA.addr ≠ reqB.addr := by
        intro heq
        simp [tdpSameAddrConflict, hAen, hBen, hAwe, heq] at hnoconf
      exact memWrite_comm mem reqA.addr reqA.di reqB.addr reqB.di hne
    · simp [hA, hB]
  · by_cases hB : (reqB.en && reqB.we) = true
    · simp [hA, hB]
    · simp [hA, hB]

/-- Frame preservation: any address `k` not actively written by Port A or Port B
    retains its exact value across `stepBram18`. -/
theorem stepBram18_frame_preservation (cfg : Bram18Config) (st : Bram18State)
    (reqA reqB : BramPortReq) (k : Nat)
    (hA : reqA.en = true → reqA.we = true → k ≠ reqA.addr)
    (hB : reqB.en = true → reqB.we = true → k ≠ reqB.addr) :
    memRead (stepBram18 cfg st reqA reqB).mem k = memRead st.mem k := by
  simp only [stepBram18, updateMemAB, applyPortMemWrite]
  by_cases hBw : (reqB.en && reqB.we) = true
  · have hBen : reqB.en = true := (Bool.and_eq_true _ _).mp hBw |>.1
    have hBwe : reqB.we = true := (Bool.and_eq_true _ _).mp hBw |>.2
    have hneB : k ≠ reqB.addr := hB hBen hBwe
    simp only [hBw, ↓reduceIte]
    rw [memRead_memWrite_ne _ _ _ _ hneB]
    by_cases hAw : (reqA.en && reqA.we) = true
    · have hAen : reqA.en = true := (Bool.and_eq_true _ _).mp hAw |>.1
      have hAwe : reqA.we = true := (Bool.and_eq_true _ _).mp hAw |>.2
      simp only [hAw, ↓reduceIte]
      exact memRead_memWrite_ne _ _ _ _ (hA hAen hAwe)
    · simp [hAw]
  · simp only [hBw, Bool.false_eq_true, ↓reduceIte]
    by_cases hAw : (reqA.en && reqA.we) = true
    · have hAen : reqA.en = true := (Bool.and_eq_true _ _).mp hAw |>.1
      have hAwe : reqA.we = true := (Bool.and_eq_true _ _).mp hAw |>.2
      simp only [hAw, ↓reduceIte]
      exact memRead_memWrite_ne _ _ _ _ (hA hAen hAwe)
    · simp [hAw]

/-- Synchronous write-to-read visibility: a Port B write to `addr < st.mem.length`
    is visible to a Port A read on the very next cycle. -/
theorem stepBram18_portB_write_then_portA_read (cfg : Bram18Config) (st : Bram18State)
    (reqA0 : BramPortReq) (addr val : Nat)
    (hbound : addr < st.mem.length) :
    let st1 := stepBram18 cfg st reqA0 (BramPortReq.write addr val)
    let st2 := stepBram18 cfg st1 (BramPortReq.read addr) BramPortReq.nop
    memRead st1.mem addr = val ∧ st2.doA = val := by
  have hmem1 : memRead (stepBram18 cfg st reqA0 (BramPortReq.write addr val)).mem addr = val := by
    simp only [stepBram18, updateMemAB, applyPortMemWrite, BramPortReq.write, Bool.and_self,
      ↓reduceIte]
    apply memRead_memWrite_self
    by_cases hAw : (reqA0.en && reqA0.we) = true
    · simp [hAw, memWrite_length, hbound]
    · simp [hAw, hbound]
  constructor
  · exact hmem1
  · simp only [stepBram18, nextPortDo, BramPortReq.read, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    exact hmem1

/-- Port A synchronous `SSR` determinism: asserting `EN = 1, SSR = 1` resets `doA`
    to `cfg.srvalA` regardless of prior memory or output state. -/
theorem stepBram18_portA_ssr_deterministic (cfg : Bram18Config) (st1 st2 : Bram18State)
    (reqB1 reqB2 : BramPortReq) :
    (stepBram18 cfg st1 BramPortReq.resetOut reqB1).doA = cfg.srvalA ∧
    (stepBram18 cfg st1 BramPortReq.resetOut reqB1).doA =
      (stepBram18 cfg st2 BramPortReq.resetOut reqB2).doA := by
  simp [stepBram18, nextPortDo, BramPortReq.resetOut]

/-- Port A `EN = 0` hold semantics: disabling Port A holds `doA` and `regA` unchanged. -/
theorem stepBram18_portA_en_false_holds (cfg : Bram18Config) (st : Bram18State)
    (reqB : BramPortReq) :
    (stepBram18 cfg st BramPortReq.nop reqB).doA = st.doA ∧
    (stepBram18 cfg st BramPortReq.nop reqB).regA = st.regA := by
  simp [stepBram18, nextPortDo, BramPortReq.nop]


/-! ## Section 2: Reference Sequential Generation-Loop Specification -/

/-- Pure combinational per-element generation kernel: `(index, oldValue) ↦ newValue`. -/
abbrev GenKernel := Nat → Nat → Nat

/-- One sequential reference generation over a buffer of length `n`. -/
def refGenStep (kernel : GenKernel) (buf : List Nat) : List Nat :=
  (List.range buf.length).map (fun i => kernel i (memRead buf i))

/-- Execute `numGens` sequential generations starting from `initBuf`. -/
def refRunGens (kernel : GenKernel) : Nat → List Nat → List Nat
  | 0, buf => buf
  | g + 1, buf => refGenStep kernel (refRunGens kernel g buf)

theorem refGenStep_length (kernel : GenKernel) (buf : List Nat) :
    (refGenStep kernel buf).length = buf.length := by
  simp [refGenStep]

theorem refRunGens_length (kernel : GenKernel) (g : Nat) (buf : List Nat) :
    (refRunGens kernel g buf).length = buf.length := by
  induction g with
  | zero => rfl
  | succ k ih => simp [refRunGens, refGenStep_length, ih]

theorem memRead_refGenStep (kernel : GenKernel) (buf : List Nat) (i : Nat)
    (hi : i < buf.length) :
    memRead (refGenStep kernel buf) i = kernel i (memRead buf i) := by
  simp only [memRead, refGenStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]


/-! ## Section 3: Pipelined Generation-Loop FSM Synthesis Model (Ping-Pong BRAM18) -/

/-- Static synthesis configuration for a pipelined Kintex-7 BRAM18 generation-loop FSM. -/
structure PipelineSynthConfig where
  bramCfg        : Bram18Config
  arrayLen       : Nat
  numGenerations : Nat
  deriving DecidableEq, Repr

/-- Fail-closed static admissibility check for OpenXC7/Kintex-7 BRAM18 pipeline synthesis:
    - Non-empty array (`arrayLen ≥ 1`) and at least one generation (`numGenerations ≥ 1`).
    - Both ping-pong banks fit strictly within BRAM18 depth (`2 * arrayLen ≤ bramCfg.depth`).
    - 1-cycle BRAM read latency (`useOutputRegA = false ∧ useOutputRegB = false`) matching
      the 3-stage `FETCH -> COMPUTE -> WRITEBACK` pipeline timing. -/
def verifyPipelineSynthConfig (cfg : PipelineSynthConfig) : Bool :=
  (cfg.arrayLen >= 1) &&
  (cfg.numGenerations >= 1) &&
  (2 * cfg.arrayLen <= cfg.bramCfg.depth) &&
  !cfg.bramCfg.useOutputRegA &&
  !cfg.bramCfg.useOutputRegB

/-- Ping-pong bank index (`0` or `1`) for generation `gen` source (read) bank. -/
def srcBankOf (gen : Nat) : Nat := gen % 2

/-- Ping-pong bank index (`0` or `1`) for generation `gen` destination (write) bank. -/
def dstBankOf (gen : Nat) : Nat := (gen + 1) % 2

/-- Physical BRAM18 address for element `idx` in ping-pong bank `bank ∈ {0, 1}`. -/
def bankAddr (bank arrayLen idx : Nat) : Nat :=
  bank * arrayLen + idx

theorem srcBank_ne_dstBank (gen : Nat) : srcBankOf gen ≠ dstBankOf gen := by
  unfold srcBankOf dstBankOf
  omega

theorem srcBank_lt_2 (gen : Nat) : srcBankOf gen < 2 := by
  unfold srcBankOf; omega

theorem dstBank_lt_2 (gen : Nat) : dstBankOf gen < 2 := by
  unfold dstBankOf; omega

/-- Fundamental bank-separation lemma: elements in distinct ping-pong banks never alias
    to the same physical BRAM18 address. -/
theorem bankAddr_disjoint_of_ne_bank (b1 b2 arrayLen i j : Nat)
    (hb : b1 ≠ b2) (hi : i < arrayLen) (hj : j < arrayLen) :
    bankAddr b1 arrayLen i ≠ bankAddr b2 arrayLen j := by
  unfold bankAddr
  have hcases : b1 < b2 ∨ b2 < b1 := Nat.lt_or_gt_of_ne hb
  rcases hcases with hlt | hgt
  · have hstep : (b1 + 1) * arrayLen ≤ b2 * arrayLen := Nat.mul_le_mul_right arrayLen hlt
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  · have hstep : (b2 + 1) * arrayLen ≤ b1 * arrayLen := Nat.mul_le_mul_right arrayLen hgt
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega

theorem bankAddr_lt_depth (bank arrayLen idx depth : Nat)
    (hbank : bank < 2) (hidx : idx < arrayLen) (hdepth : 2 * arrayLen ≤ depth) :
    bankAddr bank arrayLen idx < depth := by
  unfold bankAddr
  have hmul : bank * arrayLen + arrayLen ≤ 2 * arrayLen := by
    have h1 : bank + 1 ≤ 2 := hbank
    have h2 : (bank + 1) * arrayLen ≤ 2 * arrayLen := Nat.mul_le_mul_right arrayLen h1
    simpa [Nat.add_mul, Nat.one_mul] using h2
  omega

/-- Control phase of the synthesized Kintex-7 generation-loop FSM. -/
inductive FsmPhase where
  | idle
  | run
  | done
  deriving DecidableEq, Repr

/-- Cycle-accurate register + BRAM18 state of the synthesized 3-stage pipelined FSM. -/
structure FsmState where
  phase    : FsmPhase
  gen      : Nat
  issueIdx : Nat
  s1Valid  : Bool
  s1Idx    : Nat
  s2Valid  : Bool
  s2Idx    : Nat
  s2Val    : Nat
  bram     : Bram18State
  deriving DecidableEq, Repr

/-- External synchronous control inputs to the FSM on each clock edge. -/
structure FsmInput where
  rst   : Bool
  start : Bool
  deriving DecidableEq, Repr

/-- Drive Port A request from the current FSM state (Stage 0: synchronous read from `srcBank`). -/
def fsmPortAReq (cfg : PipelineSynthConfig) (st : FsmState) (inp : FsmInput) : BramPortReq :=
  if inp.rst then
    BramPortReq.resetOut
  else
    match st.phase with
    | .run =>
      if st.issueIdx < cfg.arrayLen then
        BramPortReq.read (bankAddr (srcBankOf st.gen) cfg.arrayLen st.issueIdx)
      else
        BramPortReq.nop
    | _ => BramPortReq.nop

/-- Drive Port B request from the current FSM state (Stage 2: synchronous write to `dstBank`). -/
def fsmPortBReq (cfg : PipelineSynthConfig) (st : FsmState) (inp : FsmInput) : BramPortReq :=
  if inp.rst then
    BramPortReq.resetOut
  else
    match st.phase with
    | .run =>
      if st.s2Valid then
        BramPortReq.write (bankAddr (dstBankOf st.gen) cfg.arrayLen st.s2Idx) st.s2Val
      else
        BramPortReq.nop
    | _ => BramPortReq.nop

/-- Cycle-accurate single-clock-edge transition of the synthesized 3-stage pipelined FSM. -/
def stepFsm (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (st : FsmState) (inp : FsmInput) : FsmState :=
  let reqA := fsmPortAReq cfg st inp
  let reqB := fsmPortBReq cfg st inp
  let bram' := stepBram18 cfg.bramCfg st.bram reqA reqB
  if inp.rst then
    { phase := .idle
      gen := 0
      issueIdx := 0
      s1Valid := false
      s1Idx := 0
      s2Valid := false
      s2Idx := 0
      s2Val := 0
      bram := { bram' with collisionFlag := false } }
  else
    match st.phase with
    | .idle =>
      if inp.start then
        { phase := .run
          gen := 0
          issueIdx := 0
          s1Valid := false
          s1Idx := 0
          s2Valid := false
          s2Idx := 0
          s2Val := 0
          bram := bram' }
      else
        { st with bram := bram' }
    | .done =>
      { st with bram := bram' }
    | .run =>
      if st.issueIdx == cfg.arrayLen && !st.s1Valid && !st.s2Valid then
        -- Pipeline drain barrier satisfied: all writes for `st.gen` are committed to `dstBank`.
        if st.gen + 1 < cfg.numGenerations then
          { phase := .run
            gen := st.gen + 1
            issueIdx := 0
            s1Valid := false
            s1Idx := 0
            s2Valid := false
            s2Idx := 0
            s2Val := 0
            bram := bram' }
        else
          { phase := .done
            gen := st.gen + 1
            issueIdx := 0
            s1Valid := false
            s1Idx := 0
            s2Valid := false
            s2Idx := 0
            s2Val := 0
            bram := bram' }
      else
        let issueIdx' := if st.issueIdx < cfg.arrayLen then st.issueIdx + 1 else st.issueIdx
        let s1Valid' := st.issueIdx < cfg.arrayLen
        let s1Idx' := if st.issueIdx < cfg.arrayLen then st.issueIdx else 0
        let s2Valid' := st.s1Valid
        let s2Idx' := if st.s1Valid then st.s1Idx else 0
        let s2Val' := if st.s1Valid then kernel st.s1Idx (bramOutA cfg.bramCfg st.bram) else 0
        { phase := .run
          gen := st.gen
          issueIdx := issueIdx'
          s1Valid := s1Valid'
          s1Idx := s1Idx'
          s2Valid := s2Valid'
          s2Idx := s2Idx'
          s2Val := s2Val'
          bram := bram' }

/-- Run the FSM for `cycles` clock ticks with constant free-running input `{ rst := false, start := false }`. -/
def runFsm (cfg : PipelineSynthConfig) (kernel : GenKernel) : Nat → FsmState → FsmState
  | 0, st => st
  | n + 1, st => runFsm cfg kernel n (stepFsm cfg kernel st { rst := false, start := false })

theorem runFsm_add (cfg : PipelineSynthConfig) (kernel : GenKernel) (a b : Nat) (st : FsmState) :
    runFsm cfg kernel (a + b) st = runFsm cfg kernel b (runFsm cfg kernel a st) := by
  induction a generalizing st with
  | zero => simp [runFsm]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [runFsm]
    exact ih _

/-- Load initial buffer into Bank 0 of a zero-initialized BRAM18 of size `cfg.bramCfg.depth`. -/
def loadBank0Mem (depth : Nat) (initBuf : List Nat) : List Nat :=
  (List.range depth).map (fun i => if i < initBuf.length then memRead initBuf i else 0)

theorem loadBank0Mem_length (depth : Nat) (initBuf : List Nat) :
    (loadBank0Mem depth initBuf).length = depth := by
  simp [loadBank0Mem]

theorem memRead_loadBank0Mem (depth : Nat) (initBuf : List Nat) (i : Nat)
    (hi : i < initBuf.length) (hdepth : initBuf.length ≤ depth) :
    memRead (loadBank0Mem depth initBuf) i = memRead initBuf i := by
  have hiD : i < depth := Nat.lt_of_lt_of_le hi hdepth
  simp only [memRead, loadBank0Mem, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hiD, Option.map_some, Option.getD_some, hi, ↓reduceIte]

/-- Construct the initial post-reset running FSM state with `initBuf` loaded in Bank 0. -/
def initRunFsmState (cfg : PipelineSynthConfig) (initBuf : List Nat) : FsmState :=
  { phase := .run
    gen := 0
    issueIdx := 0
    s1Valid := false
    s1Idx := 0
    s2Valid := false
    s2Idx := 0
    s2Val := 0
    bram := { mem := loadBank0Mem cfg.bramCfg.depth initBuf
              doA := cfg.bramCfg.srvalA
              doB := cfg.bramCfg.srvalB
              regA := cfg.bramCfg.srvalA
              regB := cfg.bramCfg.srvalB
              collisionFlag := false } }

/-- Extract the logical `arrayLen`-element buffer from bank `bank ∈ {0, 1}` of `st.bram.mem`. -/
def readBankSlice (arrayLen bank : Nat) (mem : List Nat) : List Nat :=
  (List.range arrayLen).map (fun i => memRead mem (bankAddr bank arrayLen i))


/-! ## Section 4: Zero Read-After-Write Hazard & Cycle-Accurate Determinism Proofs -/

/-- Exact number of elements already written back to `dstBank` in the current generation. -/
def completedCount (st : FsmState) : Nat :=
  st.issueIdx - (if st.s2Valid then 1 else 0) - (if st.s1Valid then 1 else 0)

/-- Cycle-level inductive invariant for the 3-stage pipelined ping-pong BRAM18 FSM. -/
structure PipelineInv (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (initBuf : List Nat) (st : FsmState) : Prop where
  memLen      : st.bram.mem.length = cfg.bramCfg.depth
  noCollision : st.bram.collisionFlag = false
  genBound    : st.gen ≤ cfg.numGenerations
  phaseMatch  : (st.phase = .run ∧ st.gen < cfg.numGenerations) ∨
                (st.phase = .done ∧ st.gen = cfg.numGenerations ∧
                 st.issueIdx = 0 ∧ st.s1Valid = false ∧ st.s2Valid = false)
  issueBound  : st.issueIdx ≤ cfg.arrayLen
  countEq     : st.issueIdx =
                  completedCount st + (if st.s2Valid then 1 else 0) + (if st.s1Valid then 1 else 0)
  srcMatches  : ∀ k < cfg.arrayLen,
                  memRead st.bram.mem (bankAddr (srcBankOf st.gen) cfg.arrayLen k) =
                    memRead (refRunGens kernel st.gen initBuf) k
  dstMatches  : st.phase = .run →
                  ∀ k < completedCount st,
                    memRead st.bram.mem (bankAddr (dstBankOf st.gen) cfg.arrayLen k) =
                      kernel k (memRead (refRunGens kernel st.gen initBuf) k)
  s2Inv       : st.s2Valid = true →
                  st.phase = .run ∧
                  st.s2Idx = completedCount st ∧
                  st.s2Idx < cfg.arrayLen ∧
                  st.s2Val = kernel st.s2Idx (memRead (refRunGens kernel st.gen initBuf) st.s2Idx)
  s1Inv       : st.s1Valid = true →
                  st.phase = .run ∧
                  st.s1Idx = completedCount st + (if st.s2Valid then 1 else 0) ∧
                  st.s1Idx < cfg.arrayLen ∧
                  st.bram.doA = memRead (refRunGens kernel st.gen initBuf) st.s1Idx

/-- Helper unpacking `verifyPipelineSynthConfig cfg = true`. -/
theorem verifyPipelineSynthConfig_unpack (cfg : PipelineSynthConfig)
    (h : verifyPipelineSynthConfig cfg = true) :
    1 ≤ cfg.arrayLen ∧
    1 ≤ cfg.numGenerations ∧
    2 * cfg.arrayLen ≤ cfg.bramCfg.depth ∧
    cfg.bramCfg.useOutputRegA = false ∧
    cfg.bramCfg.useOutputRegB = false := by
  unfold verifyPipelineSynthConfig at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Zero BRAM18 dual-port conflict / zero RAW hazard on every single cycle of `.run`. -/
theorem fsm_zero_tdp_conflict (cfg : PipelineSynthConfig) (st : FsmState)
    (hs2 : st.s2Valid = true → st.s2Idx < cfg.arrayLen) :
    tdpSameAddrConflict
      (fsmPortAReq cfg st { rst := false, start := false })
      (fsmPortBReq cfg st { rst := false, start := false }) = false := by
  unfold tdpSameAddrConflict fsmPortAReq fsmPortBReq
  cases hph : st.phase <;> simp [BramPortReq.nop]
  by_cases hi : st.issueIdx < cfg.arrayLen
  · by_cases hs : st.s2Valid = true
    · simp only [hi, hs, ↓reduceIte, BramPortReq.read, BramPortReq.write]
      intro _ _ _ heq
      exact bankAddr_disjoint_of_ne_bank (srcBankOf st.gen) (dstBankOf st.gen) cfg.arrayLen
        st.issueIdx st.s2Idx (srcBank_ne_dstBank st.gen) hi (hs2 hs) heq
    · simp [hi, hs]
  · simp [hi]

/-- Initial state `initRunFsmState` satisfies `PipelineInv`. -/
theorem initRunFsmState_inv (cfg : PipelineSynthConfig) (kernel : GenKernel) (initBuf : List Nat)
    (hcfg : verifyPipelineSynthConfig cfg = true)
    (hlen : initBuf.length = cfg.arrayLen) :
    PipelineInv cfg kernel initBuf (initRunFsmState cfg initBuf) := by
  rcases verifyPipelineSynthConfig_unpack cfg hcfg with ⟨harr, hgen, hdepth, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initRunFsmState, loadBank0Mem_length]
  · simp [initRunFsmState]
  · simp [initRunFsmState]
  · left; simp [initRunFsmState]; omega
  · simp [initRunFsmState]
  · simp [initRunFsmState, completedCount]
  · intro k hk
    simp only [initRunFsmState, srcBankOf, Nat.zero_mod, bankAddr, Nat.zero_mul, Nat.zero_add,
      refRunGens]
    apply memRead_loadBank0Mem
    · omega
    · omega
  · intro _ k hk
    simp [initRunFsmState, completedCount] at hk
  · intro h; simp [initRunFsmState] at h
  · intro h; simp [initRunFsmState] at h

/-- Single-cycle preservation of `PipelineInv` and zero-RAW guarantee across `stepFsm`. -/
theorem stepFsm_preserves_inv (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (initBuf : List Nat) (st : FsmState)
    (hcfg : verifyPipelineSynthConfig cfg = true)
    (hlen : initBuf.length = cfg.arrayLen)
    (hinv : PipelineInv cfg kernel initBuf st) :
    PipelineInv cfg kernel initBuf (stepFsm cfg kernel st { rst := false, start := false }) := by
  rcases verifyPipelineSynthConfig_unpack cfg hcfg with ⟨harr, hgen, hdepth, hregA, hregB⟩
  have hconf : tdpSameAddrConflict
      (fsmPortAReq cfg st { rst := false, start := false })
      (fsmPortBReq cfg st { rst := false, start := false }) = false :=
    fsm_zero_tdp_conflict cfg st (fun hs => (hinv.s2Inv hs).2.2.1)
  have hbramLen :
      (stepBram18 cfg.bramCfg st.bram
        (fsmPortAReq cfg st { rst := false, start := false })
        (fsmPortBReq cfg st { rst := false, start := false })).mem.length = cfg.bramCfg.depth := by
    rw [stepBram18_preserves_length, hinv.memLen]
  have hbramClean :
      (stepBram18 cfg.bramCfg st.bram
        (fsmPortAReq cfg st { rst := false, start := false })
        (fsmPortBReq cfg st { rst := false, start := false })).collisionFlag = false :=
    stepBram18_no_conflict_preserves_collisionFlag _ _ _ _ hinv.noCollision hconf
  -- Split on whether FSM is in `.done` or `.run`
  rcases hinv.phaseMatch with ⟨hrun, hgenLt⟩ | ⟨hdone, hgenEq, hiss0, hs1F, hs2F⟩
  · -- Case 1: `st.phase = .run`
    have hPortANoWrite :
        (fsmPortAReq cfg st { rst := false, start := false }).en = true →
        (fsmPortAReq cfg st { rst := false, start := false }).we = true → False := by
      unfold fsmPortAReq
      simp only [hrun, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [BramPortReq.read, BramPortReq.nop]
    -- Check barrier condition: `st.issueIdx == cfg.arrayLen && !st.s1Valid && !st.s2Valid`
    by_cases hbar : (st.issueIdx == cfg.arrayLen && !st.s1Valid && !st.s2Valid) = true
    · -- Subcase 1a: Pipeline drain barrier satisfied!
      have hissEq : st.issueIdx = cfg.arrayLen := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbar; exact hbar.1.1
      have hs1F : st.s1Valid = false := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbar; exact hbar.1.2
      have hs2F : st.s2Valid = false := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbar; exact hbar.2
      have hcompN : completedCount st = cfg.arrayLen := by
        simp [completedCount, hissEq, hs1F, hs2F]
      have hreqA_nop : fsmPortAReq cfg st { rst := false, start := false } = BramPortReq.nop := by
        simp [fsmPortAReq, hrun, hissEq]
      have hreqB_nop : fsmPortBReq cfg st { rst := false, start := false } = BramPortReq.nop := by
        simp [fsmPortBReq, hrun, hs2F]
      have hmemSame :
          (stepBram18 cfg.bramCfg st.bram
            (fsmPortAReq cfg st { rst := false, start := false })
            (fsmPortBReq cfg st { rst := false, start := false })).mem = st.bram.mem := by
        simp [hreqA_nop, hreqB_nop, stepBram18, updateMemAB, applyPortMemWrite, BramPortReq.nop]
      have hsrcNext : ∀ k < cfg.arrayLen,
          memRead st.bram.mem (bankAddr (srcBankOf (st.gen + 1)) cfg.arrayLen k) =
            memRead (refRunGens kernel (st.gen + 1) initBuf) k := by
        intro k hk
        have hbankEq : srcBankOf (st.gen + 1) = dstBankOf st.gen := rfl
        rw [hbankEq]
        have hdst := hinv.dstMatches hrun k (by omega)
        rw [hdst]
        have hlenRef : (refRunGens kernel st.gen initBuf).length = cfg.arrayLen := by
          rw [refRunGens_length, hlen]
        symm
        simpa [refRunGens] using memRead_refGenStep kernel (refRunGens kernel st.gen initBuf) k (by omega)
      by_cases hmore : st.gen + 1 < cfg.numGenerations
      · -- Advance to next generation `st.gen + 1`
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [stepFsm, hrun, hbar, hmore] using hbramLen
        · simpa [stepFsm, hrun, hbar, hmore] using hbramClean
        · simp [stepFsm, hrun, hbar, hmore]; omega
        · left; simp [stepFsm, hrun, hbar, hmore]
        · simp [stepFsm, hrun, hbar, hmore]
        · simp [stepFsm, hrun, hbar, hmore, completedCount]
        · intro k hk
          simpa [stepFsm, hrun, hbar, hmore, hmemSame] using hsrcNext k hk
        · intro _ k hk
          simp [stepFsm, hrun, hbar, hmore, completedCount] at hk
        · intro h; simp [stepFsm, hrun, hbar, hmore] at h
        · intro h; simp [stepFsm, hrun, hbar, hmore] at h
      · -- Final generation finished: transition to `.done`
        have hgenDone : st.gen + 1 = cfg.numGenerations := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [stepFsm, hrun, hbar, hmore] using hbramLen
        · simpa [stepFsm, hrun, hbar, hmore] using hbramClean
        · simp [stepFsm, hrun, hbar, hmore]; omega
        · right; simp [stepFsm, hrun, hbar, hgenDone]
        · simp [stepFsm, hrun, hbar, hmore]
        · simp [stepFsm, hrun, hbar, hmore, completedCount]
        · intro k hk
          simpa [stepFsm, hrun, hbar, hmore, hmemSame] using hsrcNext k hk
        · intro hph; simp [stepFsm, hrun, hbar, hmore] at hph
        · intro h; simp [stepFsm, hrun, hbar, hmore] at h
        · intro h; simp [stepFsm, hrun, hbar, hmore] at h
    · -- Subcase 1b: Active pipeline advance cycle (issuing / computing / writing back)
      have hbarF : (st.issueIdx == cfg.arrayLen && !st.s1Valid && !st.s2Valid) = false :=
        Bool.eq_false_iff.mpr hbar
      generalize hst'def : stepFsm cfg kernel st { rst := false, start := false } = st'
      have hst'_eq : st' =
        { phase := .run
          gen := st.gen
          issueIdx := if st.issueIdx < cfg.arrayLen then st.issueIdx + 1 else st.issueIdx
          s1Valid := decide (st.issueIdx < cfg.arrayLen)
          s1Idx := if st.issueIdx < cfg.arrayLen then st.issueIdx else 0
          s2Valid := st.s1Valid
          s2Idx := if st.s1Valid then st.s1Idx else 0
          s2Val := if st.s1Valid then kernel st.s1Idx (bramOutA cfg.bramCfg st.bram) else 0
          bram := stepBram18 cfg.bramCfg st.bram
                    (fsmPortAReq cfg st { rst := false, start := false })
                    (fsmPortBReq cfg st { rst := false, start := false }) } := by
        rw [← hst'def]; simp [stepFsm, hrun, hbarF]
      have hcomp' : completedCount st' = completedCount st + (if st.s2Valid then 1 else 0) := by
        rw [hst'_eq]
        have hc := hinv.countEq
        unfold completedCount at hc ⊢
        by_cases hi : st.issueIdx < cfg.arrayLen <;> cases hs1 : st.s1Valid <;> cases hs2 : st.s2Valid <;>
          simp only [hi, hs1, hs2, ↓reduceIte, Bool.false_eq_true, decide_true, decide_false] at hc ⊢ <;>
          omega
      have hcountEq' : st'.issueIdx =
          completedCount st' + (if st'.s2Valid then 1 else 0) + (if st'.s1Valid then 1 else 0) := by
        rw [hcomp', hst'_eq]
        have hc := hinv.countEq
        by_cases hi : st.issueIdx < cfg.arrayLen <;> cases hs1 : st.s1Valid <;> cases hs2 : st.s2Valid <;>
          simp only [hi, hs1, hs2, ↓reduceIte, Bool.false_eq_true, decide_true, decide_false] at hc ⊢ <;>
          omega
      -- `srcBank` is completely untouched by Port B (which only writes `dstBank`)
      have hsrcPreserved : ∀ k < cfg.arrayLen,
          memRead st'.bram.mem (bankAddr (srcBankOf st.gen) cfg.arrayLen k) =
            memRead (refRunGens kernel st.gen initBuf) k := by
        intro k hk
        rw [hst'_eq]
        dsimp only
        rw [stepBram18_frame_preservation]
        · exact hinv.srcMatches k hk
        · intro hen hwe; exact False.elim (hPortANoWrite hen hwe)
        · intro hen hwe
          unfold fsmPortBReq at hen hwe ⊢
          simp only [hrun, Bool.false_eq_true, ↓reduceIte] at hen hwe ⊢
          by_cases hs2 : st.s2Valid = true
          · simp only [hs2, ↓reduceIte, BramPortReq.write]
            exact bankAddr_disjoint_of_ne_bank (srcBankOf st.gen) (dstBankOf st.gen)
              cfg.arrayLen k st.s2Idx (srcBank_ne_dstBank st.gen) hk (hinv.s2Inv hs2).2.2.1
          · simp [hs2, BramPortReq.nop] at hen
      -- `dstBank` preserves all previously written elements and adds `completedCount st` if `s2Valid`
      have hdstPreserved : ∀ k < completedCount st',
          memRead st'.bram.mem (bankAddr (dstBankOf st.gen) cfg.arrayLen k) =
            kernel k (memRead (refRunGens kernel st.gen initBuf) k) := by
        intro k hk
        rw [hcomp'] at hk
        rw [hst'_eq]
        dsimp only
        by_cases hs2 : st.s2Valid = true
        · rcases hinv.s2Inv hs2 with ⟨_, hs2IdxEq, hs2Lt, hs2ValEq⟩
          have hreqB : fsmPortBReq cfg st { rst := false, start := false } =
              BramPortReq.write (bankAddr (dstBankOf st.gen) cfg.arrayLen st.s2Idx) st.s2Val := by
            simp [fsmPortBReq, hrun, hs2]
          by_cases hkeq : k = completedCount st
          · subst hkeq
            have haddrBound : bankAddr (dstBankOf st.gen) cfg.arrayLen st.s2Idx < st.bram.mem.length := by
              rw [hinv.memLen]
              exact bankAddr_lt_depth (dstBankOf st.gen) cfg.arrayLen st.s2Idx cfg.bramCfg.depth
                (dstBank_lt_2 st.gen) hs2Lt hdepth
            rw [← hs2IdxEq, hreqB]
            have hvis := (stepBram18_portB_write_then_portA_read cfg.bramCfg st.bram
              (fsmPortAReq cfg st { rst := false, start := false })
              (bankAddr (dstBankOf st.gen) cfg.arrayLen st.s2Idx) st.s2Val
              haddrBound).1
            rw [hvis, hs2ValEq]
          · have hklt : k < completedCount st := by simp [hs2] at hk; omega
            rw [stepBram18_frame_preservation]
            · exact hinv.dstMatches hrun k hklt
            · intro hen hwe; exact False.elim (hPortANoWrite hen hwe)
            · intro _ _
              rw [hreqB]
              simp only [BramPortReq.write, bankAddr]
              omega
        · have hs2F : st.s2Valid = false := Bool.eq_false_iff.mpr hs2
          have hklt : k < completedCount st := by simp [hs2F] at hk; exact hk
          rw [stepBram18_frame_preservation]
          · exact hinv.dstMatches hrun k hklt
          · intro hen hwe; exact False.elim (hPortANoWrite hen hwe)
          · intro hen _
            simp [fsmPortBReq, hrun, hs2F, BramPortReq.nop] at hen
      have hgen'_eq : st'.gen = st.gen := by rw [hst'_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst'_eq]; exact hbramLen
      · rw [hst'_eq]; exact hbramClean
      · rw [hgen'_eq]; exact hinv.genBound
      · left; rw [hst'_eq]; exact ⟨rfl, hgenLt⟩
      · rw [hst'_eq]; dsimp only
        split
        · omega
        · exact hinv.issueBound
      · exact hcountEq'
      · intro k hk; rw [hgen'_eq]; exact hsrcPreserved k hk
      · intro _ k hk; rw [hgen'_eq]; exact hdstPreserved k hk
      · intro hs2'
        rw [hgen'_eq, hcomp']
        have hs1T : st.s1Valid = true := by rw [hst'_eq] at hs2'; exact hs2'
        rcases hinv.s1Inv hs1T with ⟨_, hs1IdxEq, hs1Lt, hdoAEq⟩
        rw [hst'_eq]
        dsimp only
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simp only [hs1T, ↓reduceIte, hs1IdxEq]
        · simp only [hs1T, ↓reduceIte]; exact hs1Lt
        · simp only [hs1T, ↓reduceIte, bramOutA, hregA, Bool.false_eq_true, ↓reduceIte, hdoAEq]
      · intro hs1'
        rw [hgen'_eq, hcomp']
        have hi : st.issueIdx < cfg.arrayLen := by
          rw [hst'_eq] at hs1'
          simpa using hs1'
        rw [hst'_eq]
        dsimp only
        refine ⟨rfl, ?_, ?_, ?_⟩
        · simp only [hi, ↓reduceIte]
          have hc := hinv.countEq
          cases hs1 : st.s1Valid <;> cases hs2 : st.s2Valid <;>
            simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true] at hc ⊢ <;> omega
        · simp only [hi, ↓reduceIte]
        · simp only [stepBram18, nextPortDo, fsmPortAReq, hrun, hi, Bool.false_eq_true,
            ↓reduceIte, BramPortReq.read, Bool.not_true]
          exact hinv.srcMatches st.issueIdx hi
  · -- Case 2: `st.phase = .done` (stutters cleanly with NOPs)
    have hreqA_nop : fsmPortAReq cfg st { rst := false, start := false } = BramPortReq.nop := by
      simp [fsmPortAReq, hdone]
    have hreqB_nop : fsmPortBReq cfg st { rst := false, start := false } = BramPortReq.nop := by
      simp [fsmPortBReq, hdone]
    have hmemSame :
        (stepBram18 cfg.bramCfg st.bram
          (fsmPortAReq cfg st { rst := false, start := false })
          (fsmPortBReq cfg st { rst := false, start := false })).mem = st.bram.mem := by
      simp [hreqA_nop, hreqB_nop, stepBram18, updateMemAB, applyPortMemWrite, BramPortReq.nop]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [stepFsm, hdone] using hbramLen
    · simpa [stepFsm, hdone] using hbramClean
    · simpa [stepFsm, hdone] using hinv.genBound
    · right; simp [stepFsm, hdone, hgenEq, hiss0, hs1F, hs2F]
    · simpa [stepFsm, hdone] using hinv.issueBound
    · simpa [stepFsm, hdone, completedCount] using hinv.countEq
    · intro k hk; simpa [stepFsm, hdone, hmemSame] using hinv.srcMatches k hk
    · intro hph; simp [stepFsm, hdone] at hph
    · intro h; simp [stepFsm, hdone, hs2F] at h
    · intro h; simp [stepFsm, hdone, hs1F] at h

/-- Multi-cycle invariant preservation: `PipelineInv` (and therefore `collisionFlag = false`)
    holds at EVERY clock cycle `t : Nat`. -/
theorem runFsm_preserves_inv (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (initBuf : List Nat) (t : Nat) (st : FsmState)
    (hcfg : verifyPipelineSynthConfig cfg = true)
    (hlen : initBuf.length = cfg.arrayLen)
    (hinv : PipelineInv cfg kernel initBuf st) :
    PipelineInv cfg kernel initBuf (runFsm cfg kernel t st) := by
  induction t generalizing st with
  | zero => exact hinv
  | succ k ih =>
    simp only [runFsm]
    exact ih _ (stepFsm_preserves_inv cfg kernel initBuf st hcfg hlen hinv)

/-- Synchronous reset determinism: asserting `rst = true` on ANY two arbitrary power-on
    FSM states yields identical control, pipeline, and BRAM output registers and clears
    `collisionFlag`. -/
theorem resetFsm_deterministic (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (st1 st2 : FsmState) :
    let r1 := stepFsm cfg kernel st1 { rst := true, start := false }
    let r2 := stepFsm cfg kernel st2 { rst := true, start := false }
    r1.phase = .idle ∧ r1.phase = r2.phase ∧
    r1.gen = 0 ∧ r1.gen = r2.gen ∧
    r1.issueIdx = 0 ∧ r1.issueIdx = r2.issueIdx ∧
    r1.s1Valid = false ∧ r1.s1Valid = r2.s1Valid ∧
    r1.s2Valid = false ∧ r1.s2Valid = r2.s2Valid ∧
    r1.bram.doA = cfg.bramCfg.srvalA ∧ r1.bram.doA = r2.bram.doA ∧
    r1.bram.doB = cfg.bramCfg.srvalB ∧ r1.bram.doB = r2.bram.doB ∧
    r1.bram.collisionFlag = false ∧ r1.bram.collisionFlag = r2.bram.collisionFlag := by
  simp [stepFsm, fsmPortAReq, fsmPortBReq, stepBram18, nextPortDo, BramPortReq.resetOut]

/-- Cycle-accurate trace determinism: equal initial states yield bit-identical FSM states
    at every cycle `t : Nat`. -/
theorem runFsm_deterministic (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (t : Nat) (st1 st2 : FsmState) (heq : st1 = st2) :
    runFsm cfg kernel t st1 = runFsm cfg kernel t st2 := by
  rw [heq]

/-- Helper: advancing `k ≤ cfg.arrayLen` issue cycles from the start of a generation
    reaches `issueIdx = k`, `s1Valid = (k > 0)`, `s2Valid = (k > 1)`, same `gen`, `.run`. -/
private theorem runFsm_issue_phase (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (k : Nat) (st : FsmState)
    (hrun : st.phase = .run)
    (hiss0 : st.issueIdx = 0)
    (hs1F : st.s1Valid = false)
    (hs2F : st.s2Valid = false)
    (hk : k ≤ cfg.arrayLen) :
    let stK := runFsm cfg kernel k st
    stK.phase = .run ∧
    stK.gen = st.gen ∧
    stK.issueIdx = k ∧
    stK.s1Valid = decide (k > 0) ∧
    stK.s2Valid = decide (k > 1) := by
  induction k with
  | zero =>
    simp [runFsm, hrun, hiss0, hs1F, hs2F]
  | succ m ih =>
    have hm : m ≤ cfg.arrayLen := Nat.le_of_succ_le hk
    have hmlt : m < cfg.arrayLen := hk
    rcases ih hm with ⟨hphM, hgenM, hissM, hs1M, hs2M⟩
    have hstep : runFsm cfg kernel (m + 1) st =
        stepFsm cfg kernel (runFsm cfg kernel m st) { rst := false, start := false } := by
      rw [runFsm_add]; rfl
    have hbarF : ((runFsm cfg kernel m st).issueIdx == cfg.arrayLen &&
        !(runFsm cfg kernel m st).s1Valid && !(runFsm cfg kernel m st).s2Valid) = false := by
      have hne : (runFsm cfg kernel m st).issueIdx ≠ cfg.arrayLen := by omega
      simp [hne]
    have hnext : runFsm cfg kernel (m + 1) st =
        { phase := .run
          gen := st.gen
          issueIdx := m + 1
          s1Valid := true
          s1Idx := m
          s2Valid := decide (m > 0)
          s2Idx := if decide (m > 0) then (runFsm cfg kernel m st).s1Idx else 0
          s2Val := if decide (m > 0) then kernel (runFsm cfg kernel m st).s1Idx
                     (bramOutA cfg.bramCfg (runFsm cfg kernel m st).bram) else 0
          bram := stepBram18 cfg.bramCfg (runFsm cfg kernel m st).bram
                    (fsmPortAReq cfg (runFsm cfg kernel m st) { rst := false, start := false })
                    (fsmPortBReq cfg (runFsm cfg kernel m st) { rst := false, start := false }) } := by
      rw [hstep]
      unfold stepFsm
      simp only [Bool.false_eq_true, ↓reduceIte, hphM]
      rw [hbarF]
      simp only [Bool.false_eq_true, ↓reduceIte, hissM, hmlt, hgenM, hs1M, decide_true]
    rw [hnext]
    refine ⟨rfl, rfl, rfl, by simp, ?_⟩
    cases m <;> simp

/-- Exact per-generation cycle count theorem: starting from the beginning of generation
    `st.gen < cfg.numGenerations` (`issueIdx = 0, s1Valid = false, s2Valid = false`),
    running **exact** `cfg.arrayLen + 3` cycles completes the generation, drains both
    pipeline stages, and advances to `st.gen + 1` (either `.run` or `.done`). -/
theorem runFsm_one_generation_exact (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (st : FsmState)
    (harr : 1 ≤ cfg.arrayLen)
    (hrun : st.phase = .run)
    (hiss0 : st.issueIdx = 0)
    (hs1F : st.s1Valid = false)
    (hs2F : st.s2Valid = false) :
    let stEnd := runFsm cfg kernel (cfg.arrayLen + 3) st
    stEnd.phase = (if st.gen + 1 < cfg.numGenerations then .run else .done) ∧
    stEnd.gen = st.gen + 1 ∧
    stEnd.issueIdx = 0 ∧
    stEnd.s1Valid = false ∧
    stEnd.s2Valid = false := by
  have h1 := runFsm_issue_phase cfg kernel cfg.arrayLen st hrun hiss0 hs1F hs2F (Nat.le_refl _)
  rcases h1 with ⟨hphA, hgenA, hissA, hs1A, _⟩
  have hpos : cfg.arrayLen > 0 := by omega
  have hs1A_true : (runFsm cfg kernel cfg.arrayLen st).s1Valid = true := by
    rw [hs1A]; simp [hpos]
  -- Drain cycle 1 (`arrayLen + 1`): `s1` drains into `s2`, `s1Valid'` becomes `false`
  have hd1_eq : runFsm cfg kernel (cfg.arrayLen + 1) st =
      stepFsm cfg kernel (runFsm cfg kernel cfg.arrayLen st) { rst := false, start := false } := by
    rw [runFsm_add]; rfl
  have hd1_barF : ((runFsm cfg kernel cfg.arrayLen st).issueIdx == cfg.arrayLen &&
      !(runFsm cfg kernel cfg.arrayLen st).s1Valid &&
      !(runFsm cfg kernel cfg.arrayLen st).s2Valid) = false := by
    simp [hs1A_true]
  have hd1_val : runFsm cfg kernel (cfg.arrayLen + 1) st =
      { phase := .run
        gen := st.gen
        issueIdx := cfg.arrayLen
        s1Valid := false
        s1Idx := 0
        s2Valid := true
        s2Idx := (runFsm cfg kernel cfg.arrayLen st).s1Idx
        s2Val := kernel (runFsm cfg kernel cfg.arrayLen st).s1Idx
                   (bramOutA cfg.bramCfg (runFsm cfg kernel cfg.arrayLen st).bram)
        bram := stepBram18 cfg.bramCfg (runFsm cfg kernel cfg.arrayLen st).bram
                  (fsmPortAReq cfg (runFsm cfg kernel cfg.arrayLen st) { rst := false, start := false })
                  (fsmPortBReq cfg (runFsm cfg kernel cfg.arrayLen st) { rst := false, start := false }) } := by
    rw [hd1_eq]
    unfold stepFsm
    simp only [Bool.false_eq_true, ↓reduceIte, hphA]
    rw [hd1_barF]
    simp only [Bool.false_eq_true, ↓reduceIte, hissA, Nat.lt_irrefl, hgenA, hs1A_true, decide_false]
  -- Drain cycle 2 (`arrayLen + 2`): `s2` writes final element to `dstBank`, `s2Valid'` becomes `false`
  have hd2_eq : runFsm cfg kernel (cfg.arrayLen + 2) st =
      stepFsm cfg kernel (runFsm cfg kernel (cfg.arrayLen + 1) st) { rst := false, start := false } := by
    have : cfg.arrayLen + 2 = (cfg.arrayLen + 1) + 1 := rfl
    rw [this, runFsm_add]; rfl
  have hd2_barF : ((runFsm cfg kernel (cfg.arrayLen + 1) st).issueIdx == cfg.arrayLen &&
      !(runFsm cfg kernel (cfg.arrayLen + 1) st).s1Valid &&
      !(runFsm cfg kernel (cfg.arrayLen + 1) st).s2Valid) = false := by
    rw [hd1_val]; simp
  have hd2_val : runFsm cfg kernel (cfg.arrayLen + 2) st =
      { phase := .run
        gen := st.gen
        issueIdx := cfg.arrayLen
        s1Valid := false
        s1Idx := 0
        s2Valid := false
        s2Idx := 0
        s2Val := 0
        bram := stepBram18 cfg.bramCfg (runFsm cfg kernel (cfg.arrayLen + 1) st).bram
                  (fsmPortAReq cfg (runFsm cfg kernel (cfg.arrayLen + 1) st) { rst := false, start := false })
                  (fsmPortBReq cfg (runFsm cfg kernel (cfg.arrayLen + 1) st) { rst := false, start := false }) } := by
    rw [hd2_eq]
    unfold stepFsm
    have hph1 : (runFsm cfg kernel (cfg.arrayLen + 1) st).phase = .run := by rw [hd1_val]
    have hgen1 : (runFsm cfg kernel (cfg.arrayLen + 1) st).gen = st.gen := by rw [hd1_val]
    have hiss1 : (runFsm cfg kernel (cfg.arrayLen + 1) st).issueIdx = cfg.arrayLen := by rw [hd1_val]
    have hs1_1 : (runFsm cfg kernel (cfg.arrayLen + 1) st).s1Valid = false := by rw [hd1_val]
    simp only [Bool.false_eq_true, ↓reduceIte, hph1]
    rw [hd2_barF]
    simp only [Bool.false_eq_true, ↓reduceIte, hiss1, Nat.lt_irrefl, hgen1, hs1_1, decide_false]
  -- Barrier cycle (`arrayLen + 3`): swap banks and advance generation (or finish)
  have hd3_eq : runFsm cfg kernel (cfg.arrayLen + 3) st =
      stepFsm cfg kernel (runFsm cfg kernel (cfg.arrayLen + 2) st) { rst := false, start := false } := by
    have : cfg.arrayLen + 3 = (cfg.arrayLen + 2) + 1 := rfl
    rw [this, runFsm_add]; rfl
  have hd3_barT : ((runFsm cfg kernel (cfg.arrayLen + 2) st).issueIdx == cfg.arrayLen &&
      !(runFsm cfg kernel (cfg.arrayLen + 2) st).s1Valid &&
      !(runFsm cfg kernel (cfg.arrayLen + 2) st).s2Valid) = true := by
    rw [hd2_val]; simp
  have hph2 : (runFsm cfg kernel (cfg.arrayLen + 2) st).phase = .run := by rw [hd2_val]
  have hgen2 : (runFsm cfg kernel (cfg.arrayLen + 2) st).gen = st.gen := by rw [hd2_val]
  rw [hd3_eq]
  unfold stepFsm
  simp only [Bool.false_eq_true, ↓reduceIte, hph2, hd3_barT, hgen2]
  split <;> simp

/-- Multi-generation exact cycle-count induction: after `g ≤ cfg.numGenerations` generations
    (`g * (cfg.arrayLen + 3)` cycles), the FSM is at generation `g` with clean pipeline registers. -/
theorem runFsm_multi_generation_exact (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (initBuf : List Nat) (g : Nat)
    (hcfg : verifyPipelineSynthConfig cfg = true)
    (hg : g ≤ cfg.numGenerations) :
    let stG := runFsm cfg kernel (g * (cfg.arrayLen + 3)) (initRunFsmState cfg initBuf)
    stG.phase = (if g < cfg.numGenerations then .run else .done) ∧
    stG.gen = g ∧
    stG.issueIdx = 0 ∧
    stG.s1Valid = false ∧
    stG.s2Valid = false := by
  rcases verifyPipelineSynthConfig_unpack cfg hcfg with ⟨harr, hgen, _, _, _⟩
  induction g with
  | zero =>
    have hpos : 0 < cfg.numGenerations := by omega
    simp [initRunFsmState, runFsm, hpos]
  | succ k ih =>
    have hklt : k < cfg.numGenerations := hg
    have hkle : k ≤ cfg.numGenerations := Nat.le_of_lt hklt
    rcases ih hkle with ⟨hphK, hgenK, hissK, hs1K, hs2K⟩
    have hphK_run : (runFsm cfg kernel (k * (cfg.arrayLen + 3)) (initRunFsmState cfg initBuf)).phase = .run := by
      simpa [hklt] using hphK
    have hmul : (k + 1) * (cfg.arrayLen + 3) = k * (cfg.arrayLen + 3) + (cfg.arrayLen + 3) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, runFsm_add]
    have hnext := runFsm_one_generation_exact cfg kernel
      (runFsm cfg kernel (k * (cfg.arrayLen + 3)) (initRunFsmState cfg initBuf))
      harr hphK_run hissK hs1K hs2K
    simpa [hgenK] using hnext

/-- **Master End-to-End Soundness Theorem**:
    For any statically admissible Kintex-7 BRAM18 pipeline synthesis configuration
    (`verifyPipelineSynthConfig cfg = true`), any pure kernel `kernel`, and any initial
    buffer `initBuf` of length `cfg.arrayLen`:
      1. After **exact** `cfg.numGenerations * (cfg.arrayLen + 3)` clock cycles, the FSM
         deterministically terminates in `phase = .done` with `gen = cfg.numGenerations`.
      2. At EVERY cycle `t : Nat` (during and after execution), `bram.collisionFlag = false`
         (zero BRAM18 dual-port collisions and zero read-after-write hazards).
      3. The final result bank `srcBankOf cfg.numGenerations` (`cfg.numGenerations % 2`)
         in `bram.mem` equals `refRunGens kernel cfg.numGenerations initBuf` element-for-element.
      4. `readBankSlice` recovers the exact reference `List Nat` output. -/
theorem master_bram18_pipeline_fsm_sound (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (initBuf : List Nat)
    (hcfg : verifyPipelineSynthConfig cfg = true)
    (hlen : initBuf.length = cfg.arrayLen) :
    let totalCycles := cfg.numGenerations * (cfg.arrayLen + 3)
    let st0 := initRunFsmState cfg initBuf
    let stFinal := runFsm cfg kernel totalCycles st0
    stFinal.phase = .done ∧
    stFinal.gen = cfg.numGenerations ∧
    (∀ t : Nat, (runFsm cfg kernel t st0).bram.collisionFlag = false) ∧
    (∀ i < cfg.arrayLen,
      memRead stFinal.bram.mem (bankAddr (srcBankOf cfg.numGenerations) cfg.arrayLen i) =
        memRead (refRunGens kernel cfg.numGenerations initBuf) i) ∧
    readBankSlice cfg.arrayLen (srcBankOf cfg.numGenerations) stFinal.bram.mem =
      refRunGens kernel cfg.numGenerations initBuf := by
  intro totalCycles st0 stFinal
  have hinv0 : PipelineInv cfg kernel initBuf st0 :=
    initRunFsmState_inv cfg kernel initBuf hcfg hlen
  have hinvAll : ∀ t : Nat, PipelineInv cfg kernel initBuf (runFsm cfg kernel t st0) :=
    fun t => runFsm_preserves_inv cfg kernel initBuf t st0 hcfg hlen hinv0
  have hinvFinal : PipelineInv cfg kernel initBuf stFinal := hinvAll totalCycles
  have hcyc := runFsm_multi_generation_exact cfg kernel initBuf cfg.numGenerations hcfg (Nat.le_refl _)
  rcases hcyc with ⟨hphF, hgenF, _, _, _⟩
  have hphDone : stFinal.phase = .done := by simpa [stFinal, totalCycles, st0] using hphF
  have hgenDone : stFinal.gen = cfg.numGenerations := by simpa [stFinal, totalCycles, st0] using hgenF
  have hsrcFinal : ∀ i < cfg.arrayLen,
      memRead stFinal.bram.mem (bankAddr (srcBankOf cfg.numGenerations) cfg.arrayLen i) =
        memRead (refRunGens kernel cfg.numGenerations initBuf) i := by
    intro i hi
    have h := hinvFinal.srcMatches i hi
    rwa [hgenDone] at h
  refine ⟨hphDone, hgenDone, fun t => (hinvAll t).noCollision, hsrcFinal, ?_⟩
  apply List.ext_getElem
  · simp [readBankSlice, refRunGens_length, hlen]
  · intro i h1 h2
    simp only [readBankSlice, List.length_map, List.length_range] at h1
    simp only [readBankSlice, List.getElem_map, List.getElem_range]
    have hmatch := hsrcFinal i h1
    have hlenRef : (refRunGens kernel cfg.numGenerations initBuf).length = cfg.arrayLen := by
      rw [refRunGens_length, hlen]
    have hreadRef : memRead (refRunGens kernel cfg.numGenerations initBuf) i =
        (refRunGens kernel cfg.numGenerations initBuf)[i]'h2 := by
      simp [memRead, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [hmatch, hreadRef]


/-! ## Section 5: Positive End-to-End Witnesses & Negative-Control Counterexamples -/

/-- Sample Kintex-7 `RAMB18E1` configuration (16-word miniature slice for fast decidable witnesses). -/
def sampleBramCfg : Bram18Config :=
  { depth := 16
    modeA := .readFirst
    modeB := .writeFirst
    srvalA := 0
    srvalB := 0
    useOutputRegA := false
    useOutputRegB := false }

/-- Sample 4-element, 2-generation pipeline configuration. -/
def sampleSynthCfg : PipelineSynthConfig :=
  { bramCfg := sampleBramCfg
    arrayLen := 4
    numGenerations := 2 }

/-- Sample pure generation kernel `(i, v) ↦ (v * 3 + i + 1) % 256`. -/
def sampleKernel : GenKernel :=
  fun i v => (v * 3 + i + 1) % 256

/-- Sample initial buffer `[10, 20, 30, 40]`. -/
def sampleInitBuf : List Nat := [10, 20, 30, 40]

/-- Positive Witness 1: 4-element, 2-generation pipeline executes in exactly `2 * (4 + 3) = 14`
    cycles, reaches `.done`, maintains `collisionFlag = false`, and matches `refRunGens`. -/
theorem witness_pos1_two_gen_four_elem_exact :
    let stFinal := runFsm sampleSynthCfg sampleKernel 14 (initRunFsmState sampleSynthCfg sampleInitBuf)
    verifyPipelineSynthConfig sampleSynthCfg = true ∧
    stFinal.phase = .done ∧
    stFinal.gen = 2 ∧
    stFinal.bram.collisionFlag = false ∧
    readBankSlice 4 (srcBankOf 2) stFinal.bram.mem = refRunGens sampleKernel 2 sampleInitBuf ∧
    refRunGens sampleKernel 2 sampleInitBuf = [94, 188, 26, 120] := by
  decide

/-- Positive Witness 2: Edge case `arrayLen = 1`, `numGenerations = 3` executes in
    `3 * (1 + 3) = 12` cycles with zero collisions and exact match to `refRunGens`. -/
def sampleSingleElemCfg : PipelineSynthConfig :=
  { bramCfg := sampleBramCfg
    arrayLen := 1
    numGenerations := 3 }

theorem witness_pos2_three_gen_single_elem_exact :
    let stFinal := runFsm sampleSingleElemCfg sampleKernel 12 (initRunFsmState sampleSingleElemCfg [5])
    verifyPipelineSynthConfig sampleSingleElemCfg = true ∧
    stFinal.phase = .done ∧
    stFinal.gen = 3 ∧
    stFinal.bram.collisionFlag = false ∧
    readBankSlice 1 (srcBankOf 3) stFinal.bram.mem = refRunGens sampleKernel 3 [5] ∧
    refRunGens sampleKernel 3 [5] = [148] := by
  decide

/-- Buggy FSM (for Negative Control 1): omits the 2-cycle pipeline drain barrier and swaps
    banks immediately as soon as `issueIdx == cfg.arrayLen`, while `s1` and `s2` are still
    in flight. -/
def stepFsmNoDrainBarrier (cfg : PipelineSynthConfig) (kernel : GenKernel)
    (st : FsmState) : FsmState :=
  let inp : FsmInput := { rst := false, start := false }
  let reqA := fsmPortAReq cfg st inp
  let reqB := fsmPortBReq cfg st inp
  let bram' := stepBram18 cfg.bramCfg st.bram reqA reqB
  match st.phase with
  | .run =>
    if st.issueIdx == cfg.arrayLen then
      -- BUG: swaps banks immediately without waiting for `s1Valid = false` and `s2Valid = false`!
      if st.gen + 1 < cfg.numGenerations then
        { st with gen := st.gen + 1, issueIdx := 0, bram := bram' }
      else
        { st with phase := .done, gen := st.gen + 1, issueIdx := 0, bram := bram' }
    else
      { phase := .run
        gen := st.gen
        issueIdx := st.issueIdx + 1
        s1Valid := true
        s1Idx := st.issueIdx
        s2Valid := st.s1Valid
        s2Idx := if st.s1Valid then st.s1Idx else 0
        s2Val := if st.s1Valid then kernel st.s1Idx (bramOutA cfg.bramCfg st.bram) else 0
        bram := bram' }
  | _ => { st with bram := bram' }

def runFsmNoDrainBarrier (cfg : PipelineSynthConfig) (kernel : GenKernel) :
    Nat → FsmState → FsmState
  | 0, st => st
  | n + 1, st => runFsmNoDrainBarrier cfg kernel n (stepFsmNoDrainBarrier cfg kernel st)

/-- Negative Control 1 (Missing Drain Barrier -> Inter-Generation RAW Hazard):
    Omitting the pipeline drain barrier causes generation 1 to read stale un-committed values
    from Bank 1 before generation 0's in-flight `s1`/`s2` writes commit, diverging from
    `refRunGens`. -/
theorem ce1_missing_drain_barrier_raw_hazard :
    let stBuggy := runFsmNoDrainBarrier sampleSynthCfg sampleKernel 10
      (initRunFsmState sampleSynthCfg sampleInitBuf)
    stBuggy.phase = .done ∧
    readBankSlice 4 (srcBankOf 2) stBuggy.bram.mem ≠ refRunGens sampleKernel 2 sampleInitBuf := by
  decide

/-- Negative Control 2 (Insufficient BRAM18 Depth -> Rejected & Corrupts Bank 1):
    When `bramCfg.depth < 2 * arrayLen` (`depth = 6 < 8`), `verifyPipelineSynthConfig`
    rejects the configuration fail-closed; forcing execution silently drops Bank 1 writes
    at addresses 6 and 7, diverging from `refRunGens`. -/
def badDepthCfg : PipelineSynthConfig :=
  { bramCfg := { sampleBramCfg with depth := 6 }
    arrayLen := 4
    numGenerations := 2 }

theorem ce2_insufficient_bram_depth_rejected_and_corrupts :
    let stForced := runFsm badDepthCfg sampleKernel 14 (initRunFsmState badDepthCfg sampleInitBuf)
    verifyPipelineSynthConfig badDepthCfg = false ∧
    readBankSlice 4 (srcBankOf 2) stForced.bram.mem ≠ refRunGens sampleKernel 2 sampleInitBuf := by
  decide

/-- Negative Control 3 (TDP Same-Address Write-Write Collision):
    Simultaneous Port A write (`di = 111`) and Port B write (`di = 222`) to the same
    BRAM18 address `3` triggers `tdpSameAddrConflict = true`, latches `collisionFlag = true`,
    and breaks Port A / Port B memory-update commutativity (`updateMemAB ≠ updateMemBA`). -/
theorem ce3_tdp_same_addr_write_collision_breaks_commutativity :
    let initMem := List.replicate 8 0
    let st0 : Bram18State :=
      { mem := initMem, doA := 0, doB := 0, regA := 0, regB := 0, collisionFlag := false }
    let reqA := BramPortReq.write 3 111
    let reqB := BramPortReq.write 3 222
    tdpSameAddrConflict reqA reqB = true ∧
    (stepBram18 sampleBramCfg st0 reqA reqB).collisionFlag = true ∧
    updateMemAB initMem reqA reqB ≠ updateMemBA initMem reqA reqB := by
  decide

/-- Negative Control 4 (Enabling `DOA_REG` Without Pipeline Retiming):
    Setting `useOutputRegA = true` adds a 2nd BRAM18 read latency cycle without retiming
    the 3-stage FSM; `verifyPipelineSynthConfig` rejects it fail-closed, and forcing
    execution shifts every fetched word by 1 cycle, diverging from `refRunGens`. -/
def badOutRegCfg : PipelineSynthConfig :=
  { bramCfg := { sampleBramCfg with useOutputRegA := true }
    arrayLen := 4
    numGenerations := 2 }

theorem ce4_output_reg_enabled_rejected_and_diverges :
    let stForced := runFsm badOutRegCfg sampleKernel 14 (initRunFsmState badOutRegCfg sampleInitBuf)
    verifyPipelineSynthConfig badOutRegCfg = false ∧
    readBankSlice 4 (srcBankOf 2) stForced.bram.mem ≠ refRunGens sampleKernel 2 sampleInitBuf := by
  decide

end ZedVerify.FpgaKintex7Bram18PipelineFsmSound


/-! ## Section 6: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.updateMemAB_eq_updateMemBA_of_no_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.updateMemAB_eq_updateMemBA_of_no_conflict

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.stepBram18_portB_write_then_portA_read' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.stepBram18_portB_write_then_portA_read

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.stepFsm_preserves_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.stepFsm_preserves_inv

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.resetFsm_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.resetFsm_deterministic

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.master_bram18_pipeline_fsm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.master_bram18_pipeline_fsm_sound

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.witness_pos1_two_gen_four_elem_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.witness_pos1_two_gen_four_elem_exact

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.ce1_missing_drain_barrier_raw_hazard' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.ce1_missing_drain_barrier_raw_hazard

/-- info: 'ZedVerify.FpgaKintex7Bram18PipelineFsmSound.ce3_tdp_same_addr_write_collision_breaks_commutativity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FpgaKintex7Bram18PipelineFsmSound.ce3_tdp_same_addr_write_collision_breaks_commutativity
