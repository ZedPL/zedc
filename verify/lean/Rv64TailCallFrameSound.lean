/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64 LP64D Tail-Call Frame Lowering With > 8 Arguments
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64TailCallFrameSound.lean
  Audit Reference: Audit #22 P0-2 (RV64 LP64D tail-call frame & stack-argument soundness)
  Mirrors:
    - `zed/backend/riscv64_full/regalloc.zed` (`rv64_plan_frame`, `rv64_emit_frame_prologue`,
      `rv64_emit_frame_epilogue`, 16-byte `sp` alignment, `t5` large-frame scratch)
    - `zed/backend/riscv64_full/lower_ops.zed` (`RV_SCRATCH`, `t5`/`t6` scratch discipline)
    - `zed/backend/mcu_full/rv64_linux_abi.zed` (LP64D `stackAlign = 16`, `a0..a7`, `fa0..fa7`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `partial`, zero warnings) proving:

    Part 1 — RV64 LP64D Architectural State, Calling Convention & 16-Byte Alignment
      - 32 GPRs (`x0`..`x31`) with hardwired `x0 = 0`, 32 FPRs (`f0`..`f31`), stack pointer `sp`,
        program counter `pc`, and 8-byte-addressed memory `mem : Nat → Word64`
      - Exact RV64 LP64D register partitions:
          * GPR argument registers: `a0..a7` (`x10..x17`, 8 regs; arg `>= 8` spills to stack)
          * FPR argument registers: `fa0..fa7` (`f10..f17`, 8 regs)
          * Callee-saved GPRs: `s0..s11` (`x8..x9`, `x18..x27`, 12 regs) + `ra` (`x1`)
          * Callee-saved FPRs: `fs0..fs11` (`f8..f9`, `f18..f27`, 12 regs)
          * Scratch & tail-target regs: `t0` (`x5`, `jr t0` target), `t5` (`x30`, large-frame `sp`
            scratch), `t6` (`x31`, stack-arg staging scratch)
      - Pairwise disjointness of all register classes & 16-byte alignment arithmetic

    Part 2 — RV64 LP64D Frame Plan, Small-Step Operational Semantics & Prologue Soundness
      - `Rv64FramePlan` & `FramePlanWf` matching `rv64_plan_frame` (including large frames > 2032 B)
      - Constructive proof `planFrame_wf` that `planFrame` always produces a 16-byte aligned,
        disjoint, in-bounds frame layout inside `[sp0 - frameBytes, sp0)`
      - Prologue execution (`execPrologue`) preserves `sp % 16 == 0`, saves `ra`, `calleeGprs`,
        and `calleeFprs` into `[sp1, sp0)`, and leaves all caller memory `>= sp0` untouched

    Part 3 — Outgoing Stack Arguments (> 8 Args), Non-Overlapping Order & Two-Phase Staging
      - Models outgoing stack argument sources: GPR, FPR, local spill slot (`< sp0`),
        caller incoming stack slot (`sp0 + 8 * k`), or immediate constant
      - `NonOverlappingOrder`: pairwise distinct destination slots `< outStackArgs`, and no write
        to `sp0 + 8 * dst` clobbers a caller incoming stack slot still read by any later step
      - Proof `execStackWrites_exact_and_disjoint`: executing a `NonOverlappingOrder` sequence
        while `sp = sp1` writes every exact expected outgoing argument word to `sp0 + 8 * j`,
        preserves the entire local frame `< sp0` (including all saved `ra`/`s*`/`fs*` slots),
        preserves caller memory `>= sp0 + 8 * outStackArgs`, and preserves all non-`t6` registers
      - Two-phase staging theorem (`staged_tail_stack_args_sound`): ANY arbitrary mapping of
        `> 8` arguments — including cyclic permutations such as swapping arg 8 and arg 9 — can
        be staged into disjoint local scratch slots in `[sp1, sp1 + 8 * m)` and then written to
        `[sp0, sp0 + 8 * m)` in non-overlapping order with exact word preservation

    Part 4 — Full RV64 LP64D Tail-Call Lowering & Master Soundness Theorem
      - Models the exact 5-phase sequence:
          1. Prologue (`sp := sp0 - frameBytes`; save `ra`, `s*`, `fs*`)
          2. Body (arbitrary computation preserving saved slots `[sp1 + saveFprOff, sp0)`, `sp1`,
             `x0 = 0`, and caller memory `>= sp0 + 8 * inStackArgs`)
          3. Outgoing argument materialization (AFTER saving, BEFORE restoring):
             write outgoing stack args in `NonOverlappingOrder` + load `a0..a7`/`fa0..fa7` + `t0`
          4. Epilogue restore (AFTER writing outgoing stack args, BEFORE `jr t0`):
             restore `fs*`, `s*`, `ra`; restore `sp := sp1 + frameBytes` (`addi` or `t5` large-add)
          5. Tail jump: `jr t0`
      - Master theorem `rv64_tail_call_frame_sound` proving simultaneously:
          (1) `stFinal.sp = sp0 ∧ Aligned16 stFinal.sp` (`sp % 16 == 0`),
          (2) `stFinal.gpr REG_RA = st0.gpr REG_RA`,
          (3) all callee-saved GPRs `s0..s11` equal their entry values,
          (4) all callee-saved FPRs `fs0..fs11` equal their entry values,
          (5) all outgoing register args (`a0..a7`, `fa0..fa7`) AND all `> 8` outgoing stack arg
              words at `mem (sp0 + 8 * j)` hold their exact expected values,
          (6) `stFinal.pc = targetPc`, `x0 = 0`, and caller memory `>= sp0 + 8 * inStackArgs`
              is completely untouched
      - Multi-step `k`-chain tail-call theorem proving constant `O(1)` stack height `sp = sp0`
        and `sp % 16 == 0` across arbitrary chains of `> 8`-arg tail calls

    Part 5 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - 6 constructive counterexamples proving strict necessity of every invariant:
        (1) overlapping stack-arg write order (arg 8 / arg 9 swap) corrupts outgoing stack arg,
        (2) restoring callee-saved `s0` before writing stack args corrupts `s0`-sourced stack arg,
        (3) jumping `jr t0` before restoring `sp` leaves `sp != sp0` and shifts callee stack args,
        (4) non-16-byte-aligned frame (`frameBytes = 24`) breaks `sp % 16 == 0`,
        (5) `outStackArgs > inStackArgs` overwrites caller's own local frame above incoming args,
        (6) using `t0` instead of `t5` for large-frame `sp` restore clobbers `jr t0` target

    Part 6 — Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64TailCallFrameSound.lean
-/

namespace ZedVerify.Rv64TailCallFrameSound

/-! ============================================================================
    Part 1: RV64 LP64D Architectural State, Calling Convention & Alignment
    ============================================================================ -/

/-- 64-bit architectural word (GPR value, IEEE-754 f64 bit-pattern, or PC). -/
abbrev Word64 := BitVec 64

/-- 5-bit RV64 integer register index (`x0`..`x31`). -/
abbrev GprIdx := Fin 32

/-- 5-bit RV64 floating-point register index (`f0`..`f31`). -/
abbrev FprIdx := Fin 32

-- Canonical RV64 LP64D GPR register indices
def REG_ZERO : GprIdx := ⟨0, by decide⟩
def REG_RA   : GprIdx := ⟨1, by decide⟩
def REG_SP   : GprIdx := ⟨2, by decide⟩
def REG_GP   : GprIdx := ⟨3, by decide⟩
def REG_TP   : GprIdx := ⟨4, by decide⟩
def REG_T0   : GprIdx := ⟨5, by decide⟩
def REG_T1   : GprIdx := ⟨6, by decide⟩
def REG_T2   : GprIdx := ⟨7, by decide⟩
def REG_S0   : GprIdx := ⟨8, by decide⟩
def REG_S1   : GprIdx := ⟨9, by decide⟩
def REG_A0   : GprIdx := ⟨10, by decide⟩
def REG_A1   : GprIdx := ⟨11, by decide⟩
def REG_A2   : GprIdx := ⟨12, by decide⟩
def REG_A3   : GprIdx := ⟨13, by decide⟩
def REG_A4   : GprIdx := ⟨14, by decide⟩
def REG_A5   : GprIdx := ⟨15, by decide⟩
def REG_A6   : GprIdx := ⟨16, by decide⟩
def REG_A7   : GprIdx := ⟨17, by decide⟩
def REG_S2   : GprIdx := ⟨18, by decide⟩
def REG_S11  : GprIdx := ⟨27, by decide⟩
def REG_T5   : GprIdx := ⟨30, by decide⟩
def REG_T6   : GprIdx := ⟨31, by decide⟩

/-- Number of LP64D integer argument registers (`a0..a7`). Arguments `>= 8` pass on stack. -/
def LP64D_GPR_ARG_MAX : Nat := 8

/-- Number of LP64D floating-point argument registers (`fa0..fa7`). -/
def LP64D_FPR_ARG_MAX : Nat := 8

/-- 8-byte stack slot width on RV64. -/
def SLOT_BYTES : Nat := 8

/-- 16-byte stack pointer alignment required by RV64 LP64D ABI. -/
def STACK_ALIGN : Nat := 16

/-- Returns `a0 + i` for `i < 8`. -/
def gprArgReg (i : Nat) (h : i < 8) : GprIdx :=
  ⟨10 + i, by omega⟩

/-- Returns `fa0 + i` for `i < 8`. -/
def fprArgReg (i : Nat) (h : i < 8) : FprIdx :=
  ⟨10 + i, by omega⟩

/-- RV64 LP64D callee-saved GPR predicate (`s0..s11`: `x8..x9` and `x18..x27`). -/
def isCalleeSavedGpr (r : GprIdx) : Bool :=
  (r.val == 8) || (r.val == 9) || (18 ≤ r.val && r.val ≤ 27)

/-- RV64 LP64D callee-saved FPR predicate (`fs0..fs11`: `f8..f9` and `f18..f27`). -/
def isCalleeSavedFpr (f : FprIdx) : Bool :=
  (f.val == 8) || (f.val == 9) || (18 ≤ f.val && f.val ≤ 27)

/-- RV64 LP64D integer argument register predicate (`a0..a7`: `x10..x17`). -/
def isGprArgReg (r : GprIdx) : Bool :=
  10 ≤ r.val && r.val ≤ 17

/-- RV64 LP64D floating-point argument register predicate (`fa0..fa7`: `f10..f17`). -/
def isFprArgReg (f : FprIdx) : Bool :=
  10 ≤ f.val && f.val ≤ 17

/-- 16-byte stack alignment predicate (`sp % 16 == 0`). -/
def Aligned16 (a : Nat) : Prop := a % 16 = 0

/-- 8-byte slot alignment predicate (`a % 8 == 0`). -/
def Aligned8 (a : Nat) : Prop := a % 8 = 0

/-- Round `n` up to the next multiple of `align` (when `align > 0`). -/
def alignUp (n align : Nat) : Nat :=
  if align = 0 then n
  else ((n + align - 1) / align) * align

theorem alignUp_ge (n align : Nat) (ha : align > 0) : n ≤ alignUp n align := by
  unfold alignUp
  have hne : align ≠ 0 := by omega
  simp only [hne, ite_false]
  have hdm := Nat.div_add_mod (n + align - 1) align
  have hlt := Nat.mod_lt (n + align - 1) ha
  have hcomm : align * ((n + align - 1) / align) = ((n + align - 1) / align) * align :=
    Nat.mul_comm _ _
  omega

theorem alignUp_mod_eq_zero (n align : Nat) (ha : align > 0) : alignUp n align % align = 0 := by
  unfold alignUp
  have hne : align ≠ 0 := by omega
  simp only [hne, ite_false]
  exact Nat.mul_mod_left ((n + align - 1) / align) align

theorem aligned16_sub {a b : Nat} (ha : Aligned16 a) (hb : Aligned16 b) (hle : b ≤ a) :
    Aligned16 (a - b) := by
  unfold Aligned16 at *
  omega

theorem aligned16_add {a b : Nat} (ha : Aligned16 a) (hb : Aligned16 b) :
    Aligned16 (a + b) := by
  unfold Aligned16 at *
  omega

theorem aligned16_imp_aligned8 {a : Nat} (ha : Aligned16 a) : Aligned8 a := by
  unfold Aligned16 Aligned8 at *
  omega

-- Disjointness lemmas for RV64 LP64D register classes
theorem calleeSavedGpr_ne_zero {r : GprIdx} (h : isCalleeSavedGpr r = true) : r ≠ REG_ZERO := by
  intro heq; subst heq; exact absurd h (by decide)

theorem calleeSavedGpr_ne_ra {r : GprIdx} (h : isCalleeSavedGpr r = true) : r ≠ REG_RA := by
  intro heq; subst heq; exact absurd h (by decide)

theorem calleeSavedGpr_ne_sp {r : GprIdx} (h : isCalleeSavedGpr r = true) : r ≠ REG_SP := by
  intro heq; subst heq; exact absurd h (by decide)

theorem calleeSavedGpr_ne_t0 {r : GprIdx} (h : isCalleeSavedGpr r = true) : r ≠ REG_T0 := by
  intro heq; subst heq; exact absurd h (by decide)

theorem calleeSavedGpr_ne_t5 {r : GprIdx} (h : isCalleeSavedGpr r = true) : r ≠ REG_T5 := by
  intro heq; subst heq; exact absurd h (by decide)

theorem calleeSavedGpr_ne_t6 {r : GprIdx} (h : isCalleeSavedGpr r = true) : r ≠ REG_T6 := by
  intro heq; subst heq; exact absurd h (by decide)

theorem calleeSavedGpr_bounds {r : GprIdx} (h : isCalleeSavedGpr r = true) :
    r.val = 8 ∨ r.val = 9 ∨ (18 ≤ r.val ∧ r.val ≤ 27) := by
  unfold isCalleeSavedGpr at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem calleeSavedFpr_bounds {f : FprIdx} (h : isCalleeSavedFpr f = true) :
    f.val = 8 ∨ f.val = 9 ∨ (18 ≤ f.val ∧ f.val ≤ 27) := by
  unfold isCalleeSavedFpr at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem calleeSavedGpr_ne_gprArgReg {r : GprIdx} (h : isCalleeSavedGpr r = true)
    (i : Nat) (hi : i < 8) : r ≠ gprArgReg i hi := by
  intro heq
  have hb := calleeSavedGpr_bounds h
  have hv : r.val = 10 + i := congrArg Fin.val heq
  omega

theorem calleeSavedFpr_ne_fprArgReg {f : FprIdx} (h : isCalleeSavedFpr f = true)
    (i : Nat) (hi : i < 8) : f ≠ fprArgReg i hi := by
  intro heq
  have hb := calleeSavedFpr_bounds h
  have hv : f.val = 10 + i := congrArg Fin.val heq
  omega

theorem gprArgReg_ne_ra (i : Nat) (hi : i < 8) : gprArgReg i hi ≠ REG_RA := by
  intro heq
  have hv : (gprArgReg i hi).val = REG_RA.val := congrArg Fin.val heq
  change 10 + i = 1 at hv
  omega

theorem gprArgReg_ne_t0 (i : Nat) (hi : i < 8) : gprArgReg i hi ≠ REG_T0 := by
  intro heq
  have hv : (gprArgReg i hi).val = REG_T0.val := congrArg Fin.val heq
  change 10 + i = 5 at hv
  omega

theorem gprArgReg_ne_t5 (i : Nat) (hi : i < 8) : gprArgReg i hi ≠ REG_T5 := by
  intro heq
  have hv : (gprArgReg i hi).val = REG_T5.val := congrArg Fin.val heq
  change 10 + i = 30 at hv
  omega

theorem gprArgReg_ne_t6 (i : Nat) (hi : i < 8) : gprArgReg i hi ≠ REG_T6 := by
  intro heq
  have hv : (gprArgReg i hi).val = REG_T6.val := congrArg Fin.val heq
  change 10 + i = 31 at hv
  omega

theorem gprArgReg_ne_zero (i : Nat) (hi : i < 8) : gprArgReg i hi ≠ REG_ZERO := by
  intro heq
  have hv : (gprArgReg i hi).val = REG_ZERO.val := congrArg Fin.val heq
  change 10 + i = 0 at hv
  omega

/-- Architectural RV64 LP64D machine state. -/
structure Rv64State where
  gpr : GprIdx → Word64
  fpr : FprIdx → Word64
  sp  : Nat
  pc  : Word64
  mem : Nat → Word64

/-- Write a GPR while preserving RV64 hardware `x0 == 0`. -/
def writeGpr (st : Rv64State) (r : GprIdx) (v : Word64) : Rv64State :=
  if r = REG_ZERO then st
  else { st with gpr := fun x => if x = r then v else st.gpr x }

/-- Write an FPR. -/
def writeFpr (st : Rv64State) (f : FprIdx) (v : Word64) : Rv64State :=
  { st with fpr := fun x => if x = f then v else st.fpr x }

/-- Write an 8-byte word to stack memory at address `a`. -/
def writeMem (st : Rv64State) (a : Nat) (v : Word64) : Rv64State :=
  { st with mem := fun x => if x = a then v else st.mem x }

theorem writeGpr_same (st : Rv64State) (r : GprIdx) (v : Word64) (h : r ≠ REG_ZERO) :
    (writeGpr st r v).gpr r = v := by
  simp [writeGpr, h]

theorem writeGpr_other (st : Rv64State) (r r' : GprIdx) (v : Word64) (h : r' ≠ r) :
    (writeGpr st r v).gpr r' = st.gpr r' := by
  unfold writeGpr
  split
  · rfl
  · simp [h]

theorem writeGpr_sp (st : Rv64State) (r : GprIdx) (v : Word64) :
    (writeGpr st r v).sp = st.sp := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_fpr (st : Rv64State) (r : GprIdx) (v : Word64) :
    (writeGpr st r v).fpr = st.fpr := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_mem (st : Rv64State) (r : GprIdx) (v : Word64) :
    (writeGpr st r v).mem = st.mem := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_pc (st : Rv64State) (r : GprIdx) (v : Word64) :
    (writeGpr st r v).pc = st.pc := by
  unfold writeGpr; split <;> rfl

theorem writeFpr_same (st : Rv64State) (f : FprIdx) (v : Word64) :
    (writeFpr st f v).fpr f = v := by
  simp [writeFpr]

theorem writeFpr_other (st : Rv64State) (f f' : FprIdx) (v : Word64) (h : f' ≠ f) :
    (writeFpr st f v).fpr f' = st.fpr f' := by
  simp [writeFpr, h]

theorem writeMem_same (st : Rv64State) (a : Nat) (v : Word64) :
    (writeMem st a v).mem a = v := by
  simp [writeMem]

theorem writeMem_other (st : Rv64State) (a a' : Nat) (v : Word64) (h : a' ≠ a) :
    (writeMem st a v).mem a' = st.mem a' := by
  simp [writeMem, h]

/-! ============================================================================
    Part 2: RV64 LP64D Frame Plan, Operational Semantics & Prologue/Epilogue
    ============================================================================ -/

/-- RV64 LP64D stack frame plan mirroring `Rv64FramePlan` in `regalloc.zed`.
    Layout inside `[sp1, sp0)` where `sp1 = sp0 - frameBytes`:
      `[0, outBytes)`                                 : outgoing non-tail call / staging area
      `[spillBaseOff, spillBaseOff + spillSlots * 8)` : local spill slots
      `[saveFprOff, saveFprOff + calleeFprs.len * 8)` : saved `fs*`
      `[saveGprOff, saveGprOff + calleeGprs.len * 8)` : saved `s*`
      `[raOff, raOff + 8)` (when `hasCalls = true`)   : saved `ra` -/
structure Rv64FramePlan where
  outBytes    : Nat
  spillSlots  : Nat
  localBytes  : Nat
  calleeFprs  : List FprIdx
  calleeGprs  : List GprIdx
  hasCalls    : Bool
  saveFprOff  : Nat
  saveGprOff  : Nat
  raOff       : Nat
  frameBytes  : Nat

/-- Constructive frame planner mirroring `rv64_plan_frame` in `regalloc.zed`. -/
def planFrame (locB spillN outB : Nat) (cg : List GprIdx) (cf : List FprIdx) (hc : Bool) :
    Rv64FramePlan :=
  let loc := alignUp locB 8
  let ob  := alignUp outB 8
  let saveFprOff := ob + spillN * 8 + loc
  let saveGprOff := saveFprOff + cf.length * 8
  let raOff      := saveGprOff + cg.length * 8
  let rawEnd     := raOff + (if hc then 8 else 0)
  let frameBytes := alignUp rawEnd 16
  { outBytes   := ob
    spillSlots := spillN
    localBytes := loc
    calleeFprs := cf
    calleeGprs := cg
    hasCalls   := hc
    saveFprOff := saveFprOff
    saveGprOff := saveGprOff
    raOff      := raOff
    frameBytes := frameBytes }

/-- Well-formedness predicate for an RV64 LP64D frame plan. -/
structure FramePlanWf (p : Rv64FramePlan) : Prop where
  frame_aligned16   : Aligned16 p.frameBytes
  fpr_off_aligned8  : Aligned8 p.saveFprOff
  gpr_off_aligned8  : Aligned8 p.saveGprOff
  ra_off_aligned8   : Aligned8 p.raOff
  callee_gprs_valid : ∀ r ∈ p.calleeGprs, isCalleeSavedGpr r = true
  callee_fprs_valid : ∀ f ∈ p.calleeFprs, isCalleeSavedFpr f = true
  callee_gprs_nodup : p.calleeGprs.Nodup
  callee_fprs_nodup : p.calleeFprs.Nodup
  fpr_before_gpr    : p.saveFprOff + p.calleeFprs.length * 8 ≤ p.saveGprOff
  gpr_before_ra     : p.saveGprOff + p.calleeGprs.length * 8 ≤ p.raOff
  ra_within_frame   : p.raOff + (if p.hasCalls then 8 else 0) ≤ p.frameBytes

/-- `planFrame` always produces a well-formed 16-byte-aligned RV64 LP64D frame. -/
theorem planFrame_wf (locB spillN outB : Nat) (cg : List GprIdx) (cf : List FprIdx) (hc : Bool)
    (hcg_v : ∀ r ∈ cg, isCalleeSavedGpr r = true)
    (hcf_v : ∀ f ∈ cf, isCalleeSavedFpr f = true)
    (hcg_nd : cg.Nodup)
    (hcf_nd : cf.Nodup) :
    FramePlanWf (planFrame locB spillN outB cg cf hc) := by
  have hloc8 : alignUp locB 8 % 8 = 0 := alignUp_mod_eq_zero locB 8 (by decide)
  have hob8  : alignUp outB 8 % 8 = 0 := alignUp_mod_eq_zero outB 8 (by decide)
  have hfr16 : Aligned16 (alignUp (alignUp outB 8 + spillN * 8 + alignUp locB 8 +
      cf.length * 8 + cg.length * 8 + (if hc then 8 else 0)) 16) :=
    alignUp_mod_eq_zero _ 16 (by decide)
  have hfr_ge : alignUp outB 8 + spillN * 8 + alignUp locB 8 +
      cf.length * 8 + cg.length * 8 + (if hc then 8 else 0) ≤
      alignUp (alignUp outB 8 + spillN * 8 + alignUp locB 8 +
      cf.length * 8 + cg.length * 8 + (if hc then 8 else 0)) 16 :=
    alignUp_ge _ 16 (by decide)
  refine
    { frame_aligned16   := hfr16
      fpr_off_aligned8  := by unfold planFrame Aligned8; dsimp only; omega
      gpr_off_aligned8  := by unfold planFrame Aligned8; dsimp only; omega
      ra_off_aligned8   := by unfold planFrame Aligned8; dsimp only; omega
      callee_gprs_valid := hcg_v
      callee_fprs_valid := hcf_v
      callee_gprs_nodup := hcg_nd
      callee_fprs_nodup := hcf_nd
      fpr_before_gpr    := by unfold planFrame; dsimp only; omega
      gpr_before_ra     := by unfold planFrame; dsimp only; omega
      ra_within_frame   := hfr_ge }

/-- Small-step RV64 instruction subset for prologue, stack-arg transfer, epilogue, and `jr t0`. -/
inductive Rv64Instr where
  | subSp      (bytes : Nat)               -- `addi sp, sp, -bytes`
  | addSp      (bytes : Nat)               -- `addi sp, sp, bytes`
  | largeAddSp (bytes : Nat)               -- `li t5, bytes; add sp, sp, t5` (clobbers `t5` only)
  | sdSp       (src : GprIdx) (off : Nat)  -- `sd src, off(sp)`
  | ldSp       (dst : GprIdx) (off : Nat)  -- `ld dst, off(sp)`
  | fsdSp      (src : FprIdx) (off : Nat)  -- `fsd src, off(sp)`
  | fldSp      (dst : FprIdx) (off : Nat)  -- `fld dst, off(sp)`
  | liGpr      (dst : GprIdx) (v : Word64) -- `li dst, v`
  | liFpr      (dst : FprIdx) (v : Word64) -- `fmv.d.x dst, tmp`
  | mvGpr      (dst src : GprIdx)          -- `mv dst, src`
  | mvFpr      (dst src : FprIdx)          -- `fmv.d dst, src`
  | jrT0                                   -- `jalr x0, 0(t0)` (`jr t0`)
  deriving Repr, DecidableEq

/-- Single-step operational semantics of `Rv64Instr`. -/
def execInstr (st : Rv64State) : Rv64Instr → Rv64State
  | .subSp n      => { st with sp := st.sp - n }
  | .addSp n      => { st with sp := st.sp + n }
  | .largeAddSp n =>
      let st1 := writeGpr st REG_T5 (BitVec.ofNat 64 n)
      { st1 with sp := st1.sp + n }
  | .sdSp src off  => writeMem st (st.sp + off) (st.gpr src)
  | .ldSp dst off  => writeGpr st dst (st.mem (st.sp + off))
  | .fsdSp src off => writeMem st (st.sp + off) (st.fpr src)
  | .fldSp dst off => writeFpr st dst (st.mem (st.sp + off))
  | .liGpr dst v   => writeGpr st dst v
  | .liFpr dst v   => writeFpr st dst v
  | .mvGpr dst src => writeGpr st dst (st.gpr src)
  | .mvFpr dst src => writeFpr st dst (st.fpr src)
  | .jrT0          => { st with pc := st.gpr REG_T0 }

/-- Execute a list of RV64 instructions in order. -/
def execProg (st : Rv64State) (prog : List Rv64Instr) : Rv64State :=
  prog.foldl execInstr st

theorem execProg_nil (st : Rv64State) : execProg st [] = st := rfl

theorem execProg_cons (st : Rv64State) (i : Rv64Instr) (is : List Rv64Instr) :
    execProg st (i :: is) = execProg (execInstr st i) is := rfl

theorem execProg_append (st : Rv64State) (p1 p2 : List Rv64Instr) :
    execProg st (p1 ++ p2) = execProg (execProg st p1) p2 := by
  unfold execProg
  exact List.foldl_append

-- Helpers for emitting register save/restore sequences matching `emit_regs` in `regalloc.zed`
def emitSaveGprs (regs : List GprIdx) (base : Nat) : List Rv64Instr :=
  match regs with
  | [] => []
  | r :: rs => Rv64Instr.sdSp r base :: emitSaveGprs rs (base + 8)

def emitSaveFprs (regs : List FprIdx) (base : Nat) : List Rv64Instr :=
  match regs with
  | [] => []
  | f :: fs => Rv64Instr.fsdSp f base :: emitSaveFprs fs (base + 8)

def emitRestoreGprs (regs : List GprIdx) (base : Nat) : List Rv64Instr :=
  match regs with
  | [] => []
  | r :: rs => Rv64Instr.ldSp r base :: emitRestoreGprs rs (base + 8)

def emitRestoreFprs (regs : List FprIdx) (base : Nat) : List Rv64Instr :=
  match regs with
  | [] => []
  | f :: fs => Rv64Instr.fldSp f base :: emitRestoreFprs fs (base + 8)

/-- Emit RV64 LP64D prologue (`subSp`, save `ra`, save `calleeGprs`, save `calleeFprs`). -/
def emitPrologue (p : Rv64FramePlan) : List Rv64Instr :=
  [Rv64Instr.subSp p.frameBytes]
  ++ (if p.hasCalls then [Rv64Instr.sdSp REG_RA p.raOff] else [])
  ++ emitSaveGprs p.calleeGprs p.saveGprOff
  ++ emitSaveFprs p.calleeFprs p.saveFprOff

/-- Emit RV64 LP64D tail-call epilogue restore (BEFORE `jr t0`, AFTER outgoing stack args):
    restore `fs*`, restore `s*`, restore `ra`, restore `sp` via `addi` or `largeAddSp` (`t5`). -/
def emitTailEpilogueRestore (p : Rv64FramePlan) : List Rv64Instr :=
  emitRestoreFprs p.calleeFprs p.saveFprOff
  ++ emitRestoreGprs p.calleeGprs p.saveGprOff
  ++ (if p.hasCalls then [Rv64Instr.ldSp REG_RA p.raOff] else [])
  ++ [if p.frameBytes ≤ 2032 then Rv64Instr.addSp p.frameBytes
      else Rv64Instr.largeAddSp p.frameBytes]

-- Lemmas for `emitSaveGprs`
theorem exec_emitSaveGprs_sp_regs (st : Rv64State) (regs : List GprIdx) (base : Nat) :
    let st' := execProg st (emitSaveGprs regs base)
    st'.sp = st.sp ∧ st'.gpr = st.gpr ∧ st'.fpr = st.fpr ∧ st'.pc = st.pc := by
  induction regs generalizing st base with
  | nil => simp [emitSaveGprs, execProg]
  | cons r rs ih =>
    simp only [emitSaveGprs, execProg_cons, execInstr, writeMem]
    exact ih { st with mem := fun x => if x = st.sp + base then st.gpr r else st.mem x } (base + 8)

theorem exec_emitSaveGprs_mem_outside (st : Rv64State) (regs : List GprIdx) (base : Nat)
    (a : Nat) (hout : a < st.sp + base ∨ st.sp + base + regs.length * 8 ≤ a) :
    (execProg st (emitSaveGprs regs base)).mem a = st.mem a := by
  induction regs generalizing st base with
  | nil => simp [emitSaveGprs, execProg]
  | cons r rs ih =>
    simp only [emitSaveGprs, execProg_cons, execInstr]
    have hne : a ≠ st.sp + base := by simp only [List.length_cons] at hout; omega
    have hout' : a < (writeMem st (st.sp + base) (st.gpr r)).sp + (base + 8) ∨
        (writeMem st (st.sp + base) (st.gpr r)).sp + (base + 8) + rs.length * 8 ≤ a := by
      simp only [writeMem]
      simp only [List.length_cons] at hout
      omega
    rw [ih (writeMem st (st.sp + base) (st.gpr r)) (base + 8) hout']
    exact writeMem_other st (st.sp + base) a (st.gpr r) hne

theorem exec_emitSaveGprs_slot (st : Rv64State) (regs : List GprIdx) (base : Nat)
    (k : Nat) (hk : k < regs.length) :
    (execProg st (emitSaveGprs regs base)).mem (st.sp + base + k * 8) = st.gpr regs[k] := by
  induction regs generalizing st base k with
  | nil => cases hk
  | cons r rs ih =>
    cases k with
    | zero =>
      simp only [emitSaveGprs, execProg_cons, execInstr, Nat.zero_mul, Nat.add_zero,
        List.getElem_cons_zero]
      have hout : st.sp + base < (writeMem st (st.sp + base) (st.gpr r)).sp + (base + 8) ∨
          (writeMem st (st.sp + base) (st.gpr r)).sp + (base + 8) + rs.length * 8 ≤ st.sp + base := by
        left; simp [writeMem]
      rw [exec_emitSaveGprs_mem_outside _ rs (base + 8) (st.sp + base) hout]
      exact writeMem_same st (st.sp + base) (st.gpr r)
    | succ k' =>
      simp only [emitSaveGprs, execProg_cons, execInstr, List.getElem_cons_succ]
      have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
      have haddr : st.sp + base + (k' + 1) * 8 =
          (writeMem st (st.sp + base) (st.gpr r)).sp + (base + 8) + k' * 8 := by
        simp only [writeMem]; omega
      rw [haddr]
      exact ih (writeMem st (st.sp + base) (st.gpr r)) (base + 8) k' hk'

-- Lemmas for `emitSaveFprs`
theorem exec_emitSaveFprs_sp_regs (st : Rv64State) (regs : List FprIdx) (base : Nat) :
    let st' := execProg st (emitSaveFprs regs base)
    st'.sp = st.sp ∧ st'.gpr = st.gpr ∧ st'.fpr = st.fpr ∧ st'.pc = st.pc := by
  induction regs generalizing st base with
  | nil => simp [emitSaveFprs, execProg]
  | cons f fs ih =>
    simp only [emitSaveFprs, execProg_cons, execInstr, writeMem]
    exact ih { st with mem := fun x => if x = st.sp + base then st.fpr f else st.mem x } (base + 8)

theorem exec_emitSaveFprs_mem_outside (st : Rv64State) (regs : List FprIdx) (base : Nat)
    (a : Nat) (hout : a < st.sp + base ∨ st.sp + base + regs.length * 8 ≤ a) :
    (execProg st (emitSaveFprs regs base)).mem a = st.mem a := by
  induction regs generalizing st base with
  | nil => simp [emitSaveFprs, execProg]
  | cons f fs ih =>
    simp only [emitSaveFprs, execProg_cons, execInstr]
    have hne : a ≠ st.sp + base := by simp only [List.length_cons] at hout; omega
    have hout' : a < (writeMem st (st.sp + base) (st.fpr f)).sp + (base + 8) ∨
        (writeMem st (st.sp + base) (st.fpr f)).sp + (base + 8) + fs.length * 8 ≤ a := by
      simp only [writeMem]
      simp only [List.length_cons] at hout
      omega
    rw [ih (writeMem st (st.sp + base) (st.fpr f)) (base + 8) hout']
    exact writeMem_other st (st.sp + base) a (st.fpr f) hne

theorem exec_emitSaveFprs_slot (st : Rv64State) (regs : List FprIdx) (base : Nat)
    (k : Nat) (hk : k < regs.length) :
    (execProg st (emitSaveFprs regs base)).mem (st.sp + base + k * 8) = st.fpr regs[k] := by
  induction regs generalizing st base k with
  | nil => cases hk
  | cons f fs ih =>
    cases k with
    | zero =>
      simp only [emitSaveFprs, execProg_cons, execInstr, Nat.zero_mul, Nat.add_zero,
        List.getElem_cons_zero]
      have hout : st.sp + base < (writeMem st (st.sp + base) (st.fpr f)).sp + (base + 8) ∨
          (writeMem st (st.sp + base) (st.fpr f)).sp + (base + 8) + fs.length * 8 ≤ st.sp + base := by
        left; simp [writeMem]
      rw [exec_emitSaveFprs_mem_outside _ fs (base + 8) (st.sp + base) hout]
      exact writeMem_same st (st.sp + base) (st.fpr f)
    | succ k' =>
      simp only [emitSaveFprs, execProg_cons, execInstr, List.getElem_cons_succ]
      have hk' : k' < fs.length := Nat.lt_of_succ_lt_succ hk
      have haddr : st.sp + base + (k' + 1) * 8 =
          (writeMem st (st.sp + base) (st.fpr f)).sp + (base + 8) + k' * 8 := by
        simp only [writeMem]; omega
      rw [haddr]
      exact ih (writeMem st (st.sp + base) (st.fpr f)) (base + 8) k' hk'

-- Lemmas for `emitRestoreGprs`
theorem exec_emitRestoreGprs_preserves_sp_fpr_mem_pc (st : Rv64State) (regs : List GprIdx) (base : Nat) :
    let st' := execProg st (emitRestoreGprs regs base)
    st'.sp = st.sp ∧ st'.fpr = st.fpr ∧ st'.mem = st.mem ∧ st'.pc = st.pc := by
  induction regs generalizing st base with
  | nil => simp [emitRestoreGprs, execProg]
  | cons r rs ih =>
    simp only [emitRestoreGprs, execProg_cons, execInstr]
    have hrec := ih (writeGpr st r (st.mem (st.sp + base))) (base + 8)
    rw [writeGpr_sp, writeGpr_fpr, writeGpr_mem, writeGpr_pc] at hrec
    exact hrec

theorem exec_emitRestoreGprs_other (st : Rv64State) (regs : List GprIdx) (base : Nat)
    (r : GprIdx) (hnot : r ∉ regs) :
    (execProg st (emitRestoreGprs regs base)).gpr r = st.gpr r := by
  induction regs generalizing st base with
  | nil => simp [emitRestoreGprs, execProg]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hnot
    simp only [emitRestoreGprs, execProg_cons, execInstr]
    rw [ih _ (base + 8) hnot.2]
    exact writeGpr_other st x r _ hnot.1

theorem exec_emitRestoreGprs_slot (st : Rv64State) (regs : List GprIdx) (base : Nat)
    (hnd : regs.Nodup) (hnz : ∀ r ∈ regs, r ≠ REG_ZERO)
    (k : Nat) (hk : k < regs.length) :
    (execProg st (emitRestoreGprs regs base)).gpr regs[k] = st.mem (st.sp + base + k * 8) := by
  induction regs generalizing st base k with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnz_x : x ≠ REG_ZERO := hnz x List.mem_cons_self
    have hnz_xs : ∀ r ∈ xs, r ≠ REG_ZERO := fun r hr => hnz r (List.mem_cons_of_mem x hr)
    cases k with
    | zero =>
      simp only [emitRestoreGprs, execProg_cons, execInstr, Nat.zero_mul, Nat.add_zero,
        List.getElem_cons_zero]
      rw [exec_emitRestoreGprs_other _ xs (base + 8) x hnd.1]
      exact writeGpr_same st x (st.mem (st.sp + base)) hnz_x
    | succ k' =>
      simp only [emitRestoreGprs, execProg_cons, execInstr, List.getElem_cons_succ]
      have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
      rw [ih (writeGpr st x (st.mem (st.sp + base))) (base + 8) hnd.2 hnz_xs k' hk']
      rw [writeGpr_sp, writeGpr_mem]
      congr 1
      omega

-- Lemmas for `emitRestoreFprs`
theorem exec_emitRestoreFprs_preserves_sp_gpr_mem_pc (st : Rv64State) (regs : List FprIdx) (base : Nat) :
    let st' := execProg st (emitRestoreFprs regs base)
    st'.sp = st.sp ∧ st'.gpr = st.gpr ∧ st'.mem = st.mem ∧ st'.pc = st.pc := by
  induction regs generalizing st base with
  | nil => simp [emitRestoreFprs, execProg]
  | cons f fs ih =>
    simp only [emitRestoreFprs, execProg_cons, execInstr, writeFpr]
    exact ih { st with fpr := fun x => if x = f then st.mem (st.sp + base) else st.fpr x } (base + 8)

theorem exec_emitRestoreFprs_other (st : Rv64State) (regs : List FprIdx) (base : Nat)
    (f : FprIdx) (hnot : f ∉ regs) :
    (execProg st (emitRestoreFprs regs base)).fpr f = st.fpr f := by
  induction regs generalizing st base with
  | nil => simp [emitRestoreFprs, execProg]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hnot
    simp only [emitRestoreFprs, execProg_cons, execInstr]
    rw [ih _ (base + 8) hnot.2]
    exact writeFpr_other st x f _ hnot.1

theorem exec_emitRestoreFprs_slot (st : Rv64State) (regs : List FprIdx) (base : Nat)
    (hnd : regs.Nodup) (k : Nat) (hk : k < regs.length) :
    (execProg st (emitRestoreFprs regs base)).fpr regs[k] = st.mem (st.sp + base + k * 8) := by
  induction regs generalizing st base k with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [emitRestoreFprs, execProg_cons, execInstr, Nat.zero_mul, Nat.add_zero,
        List.getElem_cons_zero]
      rw [exec_emitRestoreFprs_other _ xs (base + 8) x hnd.1]
      exact writeFpr_same st x (st.mem (st.sp + base))
    | succ k' =>
      simp only [emitRestoreFprs, execProg_cons, execInstr, List.getElem_cons_succ]
      have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
      rw [ih (writeFpr st x (st.mem (st.sp + base))) (base + 8) hnd.2 k' hk']
      simp only [writeFpr]
      congr 1
      omega

/-- Prologue soundness theorem:
    Allocating `frameBytes` and saving `ra`, `calleeGprs`, `calleeFprs`:
    (1) sets `sp = sp0 - frameBytes` and preserves `Aligned16 sp`,
    (2) leaves all registers (`gpr`, `fpr`) unchanged,
    (3) stores exact entry values of `ra`, `calleeGprs`, and `calleeFprs` in `[sp1, sp0)`,
    (4) leaves all caller memory `a >= sp0` completely untouched. -/
theorem prologue_sound (st0 : Rv64State) (p : Rv64FramePlan) (hwf : FramePlanWf p)
    (hsp16 : Aligned16 st0.sp) (hle : p.frameBytes ≤ st0.sp) :
    let st1 := execProg st0 (emitPrologue p)
    let sp1 := st0.sp - p.frameBytes
    st1.sp = sp1
    ∧ Aligned16 st1.sp
    ∧ st1.gpr = st0.gpr
    ∧ st1.fpr = st0.fpr
    ∧ (p.hasCalls = true → st1.mem (sp1 + p.raOff) = st0.gpr REG_RA)
    ∧ (∀ k (hk : k < p.calleeGprs.length),
        st1.mem (sp1 + p.saveGprOff + k * 8) = st0.gpr p.calleeGprs[k])
    ∧ (∀ k (hk : k < p.calleeFprs.length),
        st1.mem (sp1 + p.saveFprOff + k * 8) = st0.fpr p.calleeFprs[k])
    ∧ (∀ a, st0.sp ≤ a → st1.mem a = st0.mem a) := by
  let sA := execProg st0 [Rv64Instr.subSp p.frameBytes]
  let sB := execProg sA (if p.hasCalls then [Rv64Instr.sdSp REG_RA p.raOff] else [])
  let sC := execProg sB (emitSaveGprs p.calleeGprs p.saveGprOff)
  let sD := execProg sC (emitSaveFprs p.calleeFprs p.saveFprOff)
  have hst1 : execProg st0 (emitPrologue p) = sD := by
    simp only [emitPrologue, execProg_append, sA, sB, sC, sD]
  dsimp only
  rw [hst1]
  have hsA_sp  : sA.sp = st0.sp - p.frameBytes := rfl
  have hsA_gpr : sA.gpr = st0.gpr := rfl
  have hsA_fpr : sA.fpr = st0.fpr := rfl
  have hsA_mem : sA.mem = st0.mem := rfl
  have hsB_sp  : sB.sp = st0.sp - p.frameBytes := by
    simp only [sB]; cases p.hasCalls <;> simp [execProg, execInstr, writeMem, hsA_sp]
  have hsB_gpr : sB.gpr = st0.gpr := by
    simp only [sB]; cases p.hasCalls <;> simp [execProg, execInstr, writeMem, hsA_gpr]
  have hsB_fpr : sB.fpr = st0.fpr := by
    simp only [sB]; cases p.hasCalls <;> simp [execProg, execInstr, writeMem, hsA_fpr]
  have hsC_sr := exec_emitSaveGprs_sp_regs sB p.calleeGprs p.saveGprOff
  have hsD_sr := exec_emitSaveFprs_sp_regs sC p.calleeFprs p.saveFprOff
  have hsC_sp  : sC.sp = st0.sp - p.frameBytes := hsC_sr.1.trans hsB_sp
  have hsC_gpr : sC.gpr = st0.gpr := hsC_sr.2.1.trans hsB_gpr
  have hsC_fpr : sC.fpr = st0.fpr := hsC_sr.2.2.1.trans hsB_fpr
  have hsD_sp  : sD.sp = st0.sp - p.frameBytes := hsD_sr.1.trans hsC_sp
  have hsD_gpr : sD.gpr = st0.gpr := hsD_sr.2.1.trans hsC_gpr
  have hsD_fpr : sD.fpr = st0.fpr := hsD_sr.2.2.1.trans hsC_fpr
  have hfpr_gpr := hwf.fpr_before_gpr
  have hgpr_ra  := hwf.gpr_before_ra
  have hra_fr   := hwf.ra_within_frame
  refine ⟨hsD_sp, hsD_sp ▸ aligned16_sub hsp16 hwf.frame_aligned16 hle, hsD_gpr, hsD_fpr, ?_, ?_, ?_, ?_⟩
  · -- Saved `ra`
    intro hhc
    have houtF : st0.sp - p.frameBytes + p.raOff < sC.sp + p.saveFprOff ∨
        sC.sp + p.saveFprOff + p.calleeFprs.length * 8 ≤ st0.sp - p.frameBytes + p.raOff := by
      right; rw [hsC_sp]; omega
    rw [exec_emitSaveFprs_mem_outside sC p.calleeFprs p.saveFprOff _ houtF]
    have houtG : st0.sp - p.frameBytes + p.raOff < sB.sp + p.saveGprOff ∨
        sB.sp + p.saveGprOff + p.calleeGprs.length * 8 ≤ st0.sp - p.frameBytes + p.raOff := by
      right; rw [hsB_sp]; omega
    rw [exec_emitSaveGprs_mem_outside sB p.calleeGprs p.saveGprOff _ houtG]
    simp only [sB, hhc, ite_true, execProg, List.foldl, execInstr, hsA_sp, hsA_gpr]
    exact writeMem_same sA (st0.sp - p.frameBytes + p.raOff) (st0.gpr REG_RA)
  · -- Saved `calleeGprs`
    intro k hk
    have houtF : st0.sp - p.frameBytes + p.saveGprOff + k * 8 < sC.sp + p.saveFprOff ∨
        sC.sp + p.saveFprOff + p.calleeFprs.length * 8 ≤
          st0.sp - p.frameBytes + p.saveGprOff + k * 8 := by
      right; rw [hsC_sp]; omega
    rw [exec_emitSaveFprs_mem_outside sC p.calleeFprs p.saveFprOff _ houtF]
    rw [← hsB_sp]
    rw [exec_emitSaveGprs_slot sB p.calleeGprs p.saveGprOff k hk]
    rw [hsB_gpr]
  · -- Saved `calleeFprs`
    intro k hk
    rw [← hsC_sp]
    rw [exec_emitSaveFprs_slot sC p.calleeFprs p.saveFprOff k hk]
    rw [hsC_fpr]
  · -- Caller memory `a >= sp0` untouched
    intro a ha
    have houtF : a < sC.sp + p.saveFprOff ∨ sC.sp + p.saveFprOff + p.calleeFprs.length * 8 ≤ a := by
      right; rw [hsC_sp]; omega
    rw [exec_emitSaveFprs_mem_outside sC p.calleeFprs p.saveFprOff a houtF]
    have houtG : a < sB.sp + p.saveGprOff ∨ sB.sp + p.saveGprOff + p.calleeGprs.length * 8 ≤ a := by
      right; rw [hsB_sp]; omega
    rw [exec_emitSaveGprs_mem_outside sB p.calleeGprs p.saveGprOff a houtG]
    simp only [sB]
    cases hhc : p.hasCalls
    · simp [execProg, hsA_mem]
    · simp only [ite_true, execProg, List.foldl, execInstr]
      have hne : a ≠ sA.sp + p.raOff := by rw [hsA_sp]; simp [hhc] at hra_fr; omega
      rw [writeMem_other sA (sA.sp + p.raOff) a _ hne, hsA_mem]

/-! ============================================================================
    Part 3: Outgoing Stack Arguments (> 8 Args), Non-Overlapping Write Order &
            Two-Phase Staging for Arbitrary Permutations/Cycles
    ============================================================================ -/

/-- Source of an outgoing stack argument (for args `>= 8`, written to `sp0 + 8 * dstIdx`). -/
inductive ArgSrc where
  | fromGpr        (r : GprIdx)   -- live GPR value (may be callee-saved `s*`!)
  | fromFpr        (f : FprIdx)   -- live FPR value (may be callee-saved `fs*`!)
  | fromLocalSpill (off : Nat)    -- local spill slot at `sp1 + off` (must satisfy `off < frameBytes`)
  | fromCallerArg  (inIdx : Nat)  -- incoming caller stack arg at `sp0 + 8 * inIdx`
  | imm            (v : Word64)   -- compile-time 64-bit constant
  deriving Repr, DecidableEq

/-- Exact expected 64-bit word of an `ArgSrc` evaluated in state `st` (where `st.sp = sp1`). -/
def evalArgSrc (st : Rv64State) (sp0 : Nat) : ArgSrc → Word64
  | .fromGpr r          => st.gpr r
  | .fromFpr f          => st.fpr f
  | .fromLocalSpill off => st.mem (st.sp + off)
  | .fromCallerArg idx  => st.mem (sp0 + 8 * idx)
  | .imm v              => v

/-- A single outgoing stack-argument store step: evaluate `src`, stage in `t6`, store to `sp0 + 8 * dstIdx`. -/
structure StackStoreStep where
  dstIdx : Nat
  src    : ArgSrc
  deriving Repr, DecidableEq

/-- Execute one outgoing stack-argument store step using scratch `t6`, while `sp = sp1`. -/
def execStackStoreStep (sp0 : Nat) (st : Rv64State) (step : StackStoreStep) : Rv64State :=
  let v   := evalArgSrc st sp0 step.src
  let st1 := writeGpr st REG_T6 v
  writeMem st1 (sp0 + 8 * step.dstIdx) v

/-- Execute a sequence of outgoing stack-argument stores. -/
def execStackWrites (sp0 : Nat) (st : Rv64State) (steps : List StackStoreStep) : Rv64State :=
  steps.foldl (execStackStoreStep sp0) st

theorem execStackWrites_nil (sp0 : Nat) (st : Rv64State) :
    execStackWrites sp0 st [] = st := rfl

theorem execStackWrites_cons (sp0 : Nat) (st : Rv64State) (s : StackStoreStep)
    (rest : List StackStoreStep) :
    execStackWrites sp0 st (s :: rest) = execStackWrites sp0 (execStackStoreStep sp0 st s) rest := rfl

/-- Every `ArgSrc` in `steps` is well-formed (doesn't read scratch `t6`, and local spills lie `< frameBytes`). -/
def ArgSrcWf (frameBytes : Nat) : ArgSrc → Prop
  | .fromGpr r          => r ≠ REG_T6
  | .fromFpr _          => True
  | .fromLocalSpill off => off < frameBytes
  | .fromCallerArg _    => True
  | .imm _              => True

/-- Non-overlapping write-order invariant for outgoing stack arguments (`> 8` args):
    1. Every step writes to a destination slot `< outStackArgs` with a valid source.
    2. Destination slots are pairwise distinct (each outgoing slot written at most once).
    3. **Non-overlapping ordering**: for every step `s` followed by remaining steps `rest`,
       no later step `s' ∈ rest` reads `ArgSrc.fromCallerArg s.dstIdx`.
       (Therefore writing `sp0 + 8 * s.dstIdx` never clobbers any subsequent step's source!) -/
inductive NonOverlappingOrder (frameBytes outStackArgs : Nat) : List StackStoreStep → Prop where
  | nil : NonOverlappingOrder frameBytes outStackArgs []
  | cons (s : StackStoreStep) (rest : List StackStoreStep)
      (hdst : s.dstIdx < outStackArgs)
      (hsrc : ArgSrcWf frameBytes s.src)
      (huniq : ∀ s' ∈ rest, s'.dstIdx ≠ s.dstIdx)
      (hno_clobber : ∀ s' ∈ rest, s'.src ≠ ArgSrc.fromCallerArg s.dstIdx)
      (hrest : NonOverlappingOrder frameBytes outStackArgs rest) :
      NonOverlappingOrder frameBytes outStackArgs (s :: rest)

theorem nonOverlapping_mem_bounds {frameBytes outStackArgs : Nat} {steps : List StackStoreStep}
    (hord : NonOverlappingOrder frameBytes outStackArgs steps) {s : StackStoreStep} (hs : s ∈ steps) :
    s.dstIdx < outStackArgs ∧ ArgSrcWf frameBytes s.src := by
  induction hord with
  | nil => cases hs
  | cons y ys hdst hsrc _ _ _ ih =>
    cases hs with
    | head => exact ⟨hdst, hsrc⟩
    | tail _ hm => exact ih hm

theorem execStackStoreStep_sp_fpr_pc (sp0 : Nat) (st : Rv64State) (step : StackStoreStep) :
    let st' := execStackStoreStep sp0 st step
    st'.sp = st.sp ∧ st'.fpr = st.fpr ∧ st'.pc = st.pc := by
  simp only [execStackStoreStep, writeMem]
  exact ⟨writeGpr_sp _ _ _, writeGpr_fpr _ _ _, writeGpr_pc _ _ _⟩

theorem execStackStoreStep_gpr_other (sp0 : Nat) (st : Rv64State) (step : StackStoreStep)
    (r : GprIdx) (hr : r ≠ REG_T6) :
    (execStackStoreStep sp0 st step).gpr r = st.gpr r := by
  simp only [execStackStoreStep, writeMem]
  exact writeGpr_other st REG_T6 r _ hr

theorem execStackStoreStep_mem_other (sp0 : Nat) (st : Rv64State) (step : StackStoreStep)
    (a : Nat) (ha : a ≠ sp0 + 8 * step.dstIdx) :
    (execStackStoreStep sp0 st step).mem a = st.mem a := by
  simp only [execStackStoreStep]
  rw [writeMem_other _ _ a _ ha, writeGpr_mem]

theorem execStackStoreStep_mem_same (sp0 : Nat) (st : Rv64State) (step : StackStoreStep) :
    (execStackStoreStep sp0 st step).mem (sp0 + 8 * step.dstIdx) = evalArgSrc st sp0 step.src := by
  simp only [execStackStoreStep]
  exact writeMem_same _ _ _

/-- Key frame-invariance lemma: executing a step `s` preserves `evalArgSrc` of any later step `s'`
    provided `s'.src ≠ fromCallerArg s.dstIdx` and `ArgSrcWf frameBytes s'.src`. -/
theorem evalArgSrc_preserved_by_step (sp0 frameBytes : Nat) (st : Rv64State)
    (hsp : st.sp = sp0 - frameBytes) (hle : frameBytes ≤ sp0)
    (s s' : StackStoreStep) (hsrc : ArgSrcWf frameBytes s'.src)
    (hnc : s'.src ≠ ArgSrc.fromCallerArg s.dstIdx) :
    evalArgSrc (execStackStoreStep sp0 st s) sp0 s'.src = evalArgSrc st sp0 s'.src := by
  cases hs' : s'.src with
  | fromGpr r =>
    simp only [hs', ArgSrcWf] at hsrc
    simp only [evalArgSrc]
    exact execStackStoreStep_gpr_other sp0 st s r hsrc
  | fromFpr f =>
    simp only [evalArgSrc]
    have h := execStackStoreStep_sp_fpr_pc sp0 st s
    rw [h.2.1]
  | fromLocalSpill off =>
    simp only [hs', ArgSrcWf] at hsrc
    simp only [evalArgSrc]
    have hsp' : (execStackStoreStep sp0 st s).sp = st.sp := (execStackStoreStep_sp_fpr_pc sp0 st s).1
    rw [hsp']
    have hne : st.sp + off ≠ sp0 + 8 * s.dstIdx := by rw [hsp]; omega
    exact execStackStoreStep_mem_other sp0 st s (st.sp + off) hne
  | fromCallerArg idx =>
    have hidx : idx ≠ s.dstIdx := by
      intro heq; apply hnc; rw [hs', heq]
    simp only [evalArgSrc]
    have hne : sp0 + 8 * idx ≠ sp0 + 8 * s.dstIdx := by omega
    exact execStackStoreStep_mem_other sp0 st s (sp0 + 8 * idx) hne
  | imm v =>
    rfl

theorem execStackWrites_preserves_sp_fpr_pc_nonT6 (sp0 : Nat) (st : Rv64State)
    (steps : List StackStoreStep) :
    let st' := execStackWrites sp0 st steps
    st'.sp = st.sp
    ∧ st'.fpr = st.fpr
    ∧ st'.pc = st.pc
    ∧ (∀ r, r ≠ REG_T6 → st'.gpr r = st.gpr r) := by
  induction steps generalizing st with
  | nil =>
    refine ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons s rest ih =>
    dsimp only
    rw [execStackWrites_cons]
    have h1 := execStackStoreStep_sp_fpr_pc sp0 st s
    have h2 := ih (execStackStoreStep sp0 st s)
    refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2, ?_⟩
    intro r hr
    rw [h2.2.2.2 r hr, execStackStoreStep_gpr_other sp0 st s r hr]

theorem execStackWrites_mem_outside_dsts (sp0 : Nat) (st : Rv64State)
    (steps : List StackStoreStep) (a : Nat)
    (hnot : ∀ s ∈ steps, a ≠ sp0 + 8 * s.dstIdx) :
    (execStackWrites sp0 st steps).mem a = st.mem a := by
  induction steps generalizing st with
  | nil => rfl
  | cons s rest ih =>
    rw [execStackWrites_cons]
    have hs : a ≠ sp0 + 8 * s.dstIdx := hnot s List.mem_cons_self
    have hr : ∀ s' ∈ rest, a ≠ sp0 + 8 * s'.dstIdx := fun s' h => hnot s' (List.mem_cons_of_mem s h)
    rw [ih (execStackStoreStep sp0 st s) hr]
    exact execStackStoreStep_mem_other sp0 st s a hs

theorem execStackWrites_exact_words (sp0 frameBytes outStackArgs : Nat) (st : Rv64State)
    (hsp : st.sp = sp0 - frameBytes) (hle : frameBytes ≤ sp0)
    (steps : List StackStoreStep) (hord : NonOverlappingOrder frameBytes outStackArgs steps) :
    ∀ s ∈ steps, (execStackWrites sp0 st steps).mem (sp0 + 8 * s.dstIdx) = evalArgSrc st sp0 s.src := by
  induction hord generalizing st with
  | nil => intro s hs; cases hs
  | cons s rest _ _ huniq hno_clobber hrest ih =>
    intro x hx
    rw [execStackWrites_cons]
    cases hx with
    | head =>
      have hnot : ∀ s' ∈ rest, sp0 + 8 * s.dstIdx ≠ sp0 + 8 * s'.dstIdx := by
        intro s' hs'
        have hne := huniq s' hs'
        omega
      rw [execStackWrites_mem_outside_dsts sp0 (execStackStoreStep sp0 st s) rest _ hnot]
      exact execStackStoreStep_mem_same sp0 st s
    | tail _ hmem =>
      have hsp1 : (execStackStoreStep sp0 st s).sp = sp0 - frameBytes := by
        rw [(execStackStoreStep_sp_fpr_pc sp0 st s).1, hsp]
      rw [ih (execStackStoreStep sp0 st s) hsp1 x hmem]
      have hx_wf : ArgSrcWf frameBytes x.src := (nonOverlapping_mem_bounds hrest hmem).2
      exact evalArgSrc_preserved_by_step sp0 frameBytes st hsp hle s x hx_wf (hno_clobber x hmem)

/-- **Core Outgoing Stack-Arg Soundness Theorem (`execStackWrites_exact_and_disjoint`)**:
    Executing a `NonOverlappingOrder` list of outgoing stack-argument stores while `sp = sp0 - frameBytes`:
    (1) Writes the **exact** initial expected word `evalArgSrc st sp0 s.src` to `sp0 + 8 * s.dstIdx`
        for every step `s ∈ steps`,
    (2) Preserves ALL local frame memory `a < sp0` (including saved `ra`, `s*`, `fs*`!),
    (3) Preserves ALL caller memory `a >= sp0 + 8 * outStackArgs`,
    (4) Preserves `sp`, `fpr`, `pc`, and every GPR `r ≠ t6` (including `ra`, `t0`, `s*`, `a0..a7`). -/
theorem execStackWrites_exact_and_disjoint (sp0 frameBytes outStackArgs : Nat) (st : Rv64State)
    (hsp : st.sp = sp0 - frameBytes) (hle : frameBytes ≤ sp0)
    (steps : List StackStoreStep) (hord : NonOverlappingOrder frameBytes outStackArgs steps) :
    let st' := execStackWrites sp0 st steps
    (∀ s ∈ steps, st'.mem (sp0 + 8 * s.dstIdx) = evalArgSrc st sp0 s.src)
    ∧ (∀ a, a < sp0 → st'.mem a = st.mem a)
    ∧ (∀ a, sp0 + 8 * outStackArgs ≤ a → st'.mem a = st.mem a)
    ∧ st'.sp = st.sp
    ∧ st'.fpr = st.fpr
    ∧ st'.pc = st.pc
    ∧ (∀ r, r ≠ REG_T6 → st'.gpr r = st.gpr r) := by
  have hregs := execStackWrites_preserves_sp_fpr_pc_nonT6 sp0 st steps
  refine ⟨execStackWrites_exact_words sp0 frameBytes outStackArgs st hsp hle steps hord,
    ?_, ?_, hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2⟩
  · -- (2) All local frame memory `a < sp0` untouched
    intro a ha
    apply execStackWrites_mem_outside_dsts
    intro s _
    omega
  · -- (3) All caller memory `a >= sp0 + 8 * outStackArgs` untouched
    intro a ha
    apply execStackWrites_mem_outside_dsts
    intro s hs
    have hlt : s.dstIdx < outStackArgs := (nonOverlapping_mem_bounds hord hs).1
    omega

/-! ### Two-Phase Staging: Arbitrary `> 8`-Arg Permutations & Cycles Always Admit Non-Overlapping Lowering -/

/-- Phase 1 of two-phase staging: copy each outgoing stack arg `j` (`0 ≤ j < m`) into a disjoint
    local staging slot at `sp1 + 8 * j` inside `[sp1, sp1 + 8 * m)` (strictly `< sp0`). -/
def stageToLocalLoop (sp0 : Nat) (srcs : List ArgSrc) (idx : Nat) (st : Rv64State) : Rv64State :=
  match srcs with
  | [] => st
  | src :: rest =>
      let v   := evalArgSrc st sp0 src
      let st1 := writeGpr st REG_T6 v
      let st2 := writeMem st1 (st.sp + 8 * idx) v
      stageToLocalLoop sp0 rest (idx + 1) st2

/-- Phase 2 of two-phase staging: emit `StackStoreStep`s reading from local staging slots
    `fromLocalSpill (8 * idx)` and writing to caller outgoing slots `sp0 + 8 * idx`. -/
def buildStagedSteps (m : Nat) (idx : Nat) : List StackStoreStep :=
  match m with
  | 0 => []
  | m' + 1 =>
      { dstIdx := idx, src := ArgSrc.fromLocalSpill (8 * idx) } :: buildStagedSteps m' (idx + 1)

theorem buildStagedSteps_nonOverlapping (frameBytes outStackArgs m idx : Nat)
    (hbound : idx + m ≤ outStackArgs)
    (hlocal : 8 * (idx + m) ≤ frameBytes) :
    NonOverlappingOrder frameBytes outStackArgs (buildStagedSteps m idx) := by
  induction m generalizing idx with
  | zero => exact NonOverlappingOrder.nil
  | succ m' ih =>
    simp only [buildStagedSteps]
    have hmem_ge : ∀ s' ∈ buildStagedSteps m' (idx + 1), idx + 1 ≤ s'.dstIdx := by
      clear ih hbound hlocal
      intro s' hs'
      have hgen : ∀ (n start : Nat) (x : StackStoreStep),
          x ∈ buildStagedSteps n start → start ≤ x.dstIdx := by
        intro n
        induction n with
        | zero => intro start x hx; cases hx
        | succ k ihk =>
          intro start x hx
          simp only [buildStagedSteps, List.mem_cons] at hx
          cases hx with
          | inl heq => rw [heq]; exact Nat.le_refl start
          | inr hm  => have := ihk (start + 1) x hm; omega
      exact hgen m' (idx + 1) s' hs'
    have hmem_src : ∀ s' ∈ buildStagedSteps m' (idx + 1),
        ∃ k, s'.src = ArgSrc.fromLocalSpill k := by
      clear ih hbound hlocal hmem_ge
      intro s' hs'
      have hgen : ∀ (n start : Nat) (x : StackStoreStep),
          x ∈ buildStagedSteps n start → ∃ k, x.src = ArgSrc.fromLocalSpill k := by
        intro n
        induction n with
        | zero => intro start x hx; cases hx
        | succ k ihk =>
          intro start x hx
          simp only [buildStagedSteps, List.mem_cons] at hx
          cases hx with
          | inl heq => rw [heq]; exact ⟨8 * start, rfl⟩
          | inr hm  => exact ihk (start + 1) x hm
      exact hgen m' (idx + 1) s' hs'
    refine NonOverlappingOrder.cons
      { dstIdx := idx, src := ArgSrc.fromLocalSpill (8 * idx) }
      (buildStagedSteps m' (idx + 1))
      (by dsimp only; omega)
      (by simp only [ArgSrcWf]; omega) ?_ ?_ ?_
    · intro s' hs'
      have hge := hmem_ge s' hs'
      dsimp only
      omega
    · intro s' hs'
      obtain ⟨k, hk⟩ := hmem_src s' hs'
      rw [hk]
      intro hbad
      cases hbad
    · exact ih (idx + 1) (by omega) (by omega)

theorem stageToLocalLoop_sp_fpr_pc_nonT6 (sp0 : Nat) (srcs : List ArgSrc) (idx : Nat)
    (st : Rv64State) :
    let st' := stageToLocalLoop sp0 srcs idx st
    st'.sp = st.sp ∧ st'.fpr = st.fpr ∧ st'.pc = st.pc ∧ (∀ r, r ≠ REG_T6 → st'.gpr r = st.gpr r) := by
  induction srcs generalizing idx st with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons src rest ih =>
    simp only [stageToLocalLoop]
    let st_next := writeMem (writeGpr st REG_T6 (evalArgSrc st sp0 src)) (st.sp + 8 * idx)
        (evalArgSrc st sp0 src)
    have hsp1 : st_next.sp = st.sp := writeGpr_sp _ _ _
    have hfp1 : st_next.fpr = st.fpr := writeGpr_fpr _ _ _
    have hpc1 : st_next.pc = st.pc := writeGpr_pc _ _ _
    have hrec := ih (idx + 1) st_next
    refine ⟨hrec.1.trans hsp1, hrec.2.1.trans hfp1, hrec.2.2.1.trans hpc1, ?_⟩
    intro r hr
    rw [hrec.2.2.2 r hr]
    simp only [st_next, writeMem]
    exact writeGpr_other st REG_T6 r _ hr

theorem stageToLocalLoop_mem_outside (sp0 : Nat) (srcs : List ArgSrc) (idx : Nat)
    (st : Rv64State) (a : Nat) (hout : a < st.sp + 8 * idx ∨ st.sp + 8 * (idx + srcs.length) ≤ a) :
    (stageToLocalLoop sp0 srcs idx st).mem a = st.mem a := by
  induction srcs generalizing idx st with
  | nil => rfl
  | cons src rest ih =>
    simp only [stageToLocalLoop]
    let st_next := writeMem (writeGpr st REG_T6 (evalArgSrc st sp0 src)) (st.sp + 8 * idx)
        (evalArgSrc st sp0 src)
    have hsp1 : st_next.sp = st.sp := writeGpr_sp _ _ _
    have hne : a ≠ st.sp + 8 * idx := by simp only [List.length_cons] at hout; omega
    have hout' : a < st_next.sp + 8 * (idx + 1) ∨
        st_next.sp + 8 * (idx + 1 + rest.length) ≤ a := by
      rw [hsp1]
      simp only [List.length_cons] at hout
      omega
    rw [ih (idx + 1) st_next hout']
    simp only [st_next]
    rw [writeMem_other _ _ a _ hne, writeGpr_mem]

theorem stageToLocalLoop_slot (sp0 frameBytes : Nat) (srcs : List ArgSrc) (idx : Nat)
    (st : Rv64State) (hsp : st.sp = sp0 - frameBytes) (hle : frameBytes ≤ sp0)
    (hfit : 8 * (idx + srcs.length) ≤ frameBytes)
    (hsrc_wf : ∀ s ∈ srcs, ArgSrcWf frameBytes s ∧
      ∀ off, s = ArgSrc.fromLocalSpill off → 8 * (idx + srcs.length) ≤ off)
    (k : Nat) (hk : k < srcs.length) :
    (stageToLocalLoop sp0 srcs idx st).mem (st.sp + 8 * (idx + k)) = evalArgSrc st sp0 srcs[k] := by
  induction srcs generalizing idx st k with
  | nil => cases hk
  | cons src rest ih =>
    let st_next := writeMem (writeGpr st REG_T6 (evalArgSrc st sp0 src))
        (st.sp + 8 * idx) (evalArgSrc st sp0 src)
    have hsp1 : st_next.sp = st.sp := writeGpr_sp _ _ _
    cases k with
    | zero =>
      simp only [stageToLocalLoop, Nat.add_zero, List.getElem_cons_zero]
      have hout : st.sp + 8 * idx < st_next.sp + 8 * (idx + 1) ∨
          st_next.sp + 8 * (idx + 1 + rest.length) ≤ st.sp + 8 * idx := by
        left; rw [hsp1]; omega
      rw [stageToLocalLoop_mem_outside sp0 rest (idx + 1) st_next (st.sp + 8 * idx) hout]
      exact writeMem_same _ _ _
    | succ k' =>
      simp only [stageToLocalLoop, List.getElem_cons_succ]
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have haddr : st.sp + 8 * (idx + (k' + 1)) = st_next.sp + 8 * (idx + 1 + k') := by
        rw [hsp1]; omega
      rw [haddr]
      have hsrc_wf' : ∀ s ∈ rest, ArgSrcWf frameBytes s ∧
          ∀ off, s = ArgSrc.fromLocalSpill off → 8 * (idx + 1 + rest.length) ≤ off := by
        intro s hs
        have ⟨h1, h2⟩ := hsrc_wf s (List.mem_cons_of_mem src hs)
        refine ⟨h1, fun off hoff => ?_⟩
        have h3 := h2 off hoff
        simp only [List.length_cons] at h3
        omega
      have hfit' : 8 * (idx + 1 + rest.length) ≤ frameBytes := by
        simp only [List.length_cons] at hfit; omega
      rw [ih (idx + 1) st_next (hsp1.trans hsp) hfit' hsrc_wf' k' hk']
      have hmem_k' : rest[k'] ∈ rest := List.getElem_mem hk'
      have ⟨hwf_k', hoff_k'⟩ := hsrc_wf' rest[k'] hmem_k'
      cases hrk : rest[k'] with
      | fromGpr r =>
        rw [hrk] at hwf_k'
        simp only [ArgSrcWf] at hwf_k'
        simp only [evalArgSrc, st_next, writeMem]
        exact writeGpr_other st REG_T6 r _ hwf_k'
      | fromFpr f =>
        simp only [evalArgSrc, st_next, writeMem]
        rw [writeGpr_fpr]
      | fromLocalSpill off =>
        have hge := hoff_k' off hrk
        simp only [evalArgSrc, hsp1]
        have hne : st.sp + off ≠ st.sp + 8 * idx := by omega
        simp only [st_next]
        rw [writeMem_other _ _ _ _ hne, writeGpr_mem]
      | fromCallerArg cidx =>
        simp only [evalArgSrc]
        have hne : sp0 + 8 * cidx ≠ st.sp + 8 * idx := by
          simp only [List.length_cons] at hfit; rw [hsp]; omega
        simp only [st_next]
        rw [writeMem_other _ _ _ _ hne, writeGpr_mem]
      | imm v => rfl

/-- **Two-Phase Staging Soundness Theorem**:
    For ANY arbitrary list of `m` outgoing stack arguments `srcs` (including cyclic swaps of
    incoming caller stack args!) whose local-spill sources lie at `off >= 8 * m`, staging into
    `[sp1, sp1 + 8 * m)` and then executing `buildStagedSteps m 0` writes the EXACT expected
    words to `[sp0, sp0 + 8 * m)` while leaving saved slots `>= sp1 + 8 * m` untouched! -/
theorem staged_tail_stack_args_sound (sp0 frameBytes : Nat) (st : Rv64State)
    (hsp : st.sp = sp0 - frameBytes) (hle : frameBytes ≤ sp0)
    (srcs : List ArgSrc) (hfit : 8 * srcs.length ≤ frameBytes)
    (hsrc_wf : ∀ s ∈ srcs, ArgSrcWf frameBytes s ∧
      ∀ off, s = ArgSrc.fromLocalSpill off → 8 * srcs.length ≤ off) :
    let st_staged := stageToLocalLoop sp0 srcs 0 st
    let st_out    := execStackWrites sp0 st_staged (buildStagedSteps srcs.length 0)
    (∀ k (hk : k < srcs.length), st_out.mem (sp0 + 8 * k) = evalArgSrc st sp0 srcs[k])
    ∧ (∀ a, st.sp + 8 * srcs.length ≤ a → a < sp0 → st_out.mem a = st.mem a)
    ∧ (∀ a, sp0 + 8 * srcs.length ≤ a → st_out.mem a = st.mem a) := by
  let st_staged := stageToLocalLoop sp0 srcs 0 st
  let steps     := buildStagedSteps srcs.length 0
  have hsp_st : st_staged.sp = sp0 - frameBytes :=
    (stageToLocalLoop_sp_fpr_pc_nonT6 sp0 srcs 0 st).1.trans hsp
  have hord : NonOverlappingOrder frameBytes srcs.length steps :=
    buildStagedSteps_nonOverlapping frameBytes srcs.length srcs.length 0 (by omega) (by omega)
  have hexec := execStackWrites_exact_and_disjoint sp0 frameBytes srcs.length st_staged
    hsp_st hle steps hord
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hmem_step : ∀ (n start j : Nat), j < n →
        { dstIdx := start + j, src := ArgSrc.fromLocalSpill (8 * (start + j)) } ∈
          buildStagedSteps n start := by
      intro n
      induction n with
      | zero => intro _ _ hj; cases hj
      | succ n' ihn =>
        intro start j hj
        cases j with
        | zero =>
          simp only [buildStagedSteps, Nat.add_zero]
          exact List.mem_cons_self
        | succ j' =>
          simp only [buildStagedSteps]
          have h1 : start + (j' + 1) = (start + 1) + j' := by omega
          rw [h1]
          exact List.mem_cons_of_mem _ (ihn (start + 1) j' (Nat.lt_of_succ_lt_succ hj))
    have hin : { dstIdx := k, src := ArgSrc.fromLocalSpill (8 * k) } ∈ steps := by
      have h := hmem_step srcs.length 0 k hk
      simpa only [Nat.zero_add] using h
    rw [hexec.1 _ hin]
    change st_staged.mem (st_staged.sp + 8 * k) = evalArgSrc st sp0 srcs[k]
    rw [hsp_st, ← hsp]
    have hslot := stageToLocalLoop_slot sp0 frameBytes srcs 0 st hsp hle (by simpa using hfit)
      (by simpa using hsrc_wf) k hk
    simpa only [Nat.zero_add] using hslot
  · intro a hlo hhi
    rw [hexec.2.1 a hhi]
    apply stageToLocalLoop_mem_outside
    right; simp only [Nat.zero_add]; exact hlo
  · intro a hge
    rw [hexec.2.2.1 a hge]
    apply stageToLocalLoop_mem_outside
    right; simp only [Nat.zero_add]; omega

/-! ============================================================================
    Part 4: Full RV64 LP64D Tail-Call Lowering & Master Soundness Theorem
    ============================================================================ -/

/-- Outgoing register argument + tail-target materialization (runs AFTER outgoing stack-arg writes
    and BEFORE epilogue restore). Loads `a0..a7`, `fa0..fa7`, and `t0` without touching `sp`,
    memory, `ra`, or callee-saved registers `s*`/`fs*`. -/
def emitLoadRegArgsAndTarget
    (gprArgs : Fin 8 → Word64) (fprArgs : Fin 8 → Word64) (targetPc : Word64) :
    List Rv64Instr :=
  [ Rv64Instr.liGpr REG_A0 (gprArgs ⟨0, by decide⟩),
    Rv64Instr.liGpr REG_A1 (gprArgs ⟨1, by decide⟩),
    Rv64Instr.liGpr REG_A2 (gprArgs ⟨2, by decide⟩),
    Rv64Instr.liGpr REG_A3 (gprArgs ⟨3, by decide⟩),
    Rv64Instr.liGpr REG_A4 (gprArgs ⟨4, by decide⟩),
    Rv64Instr.liGpr REG_A5 (gprArgs ⟨5, by decide⟩),
    Rv64Instr.liGpr REG_A6 (gprArgs ⟨6, by decide⟩),
    Rv64Instr.liGpr REG_A7 (gprArgs ⟨7, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 0 (by decide)) (fprArgs ⟨0, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 1 (by decide)) (fprArgs ⟨1, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 2 (by decide)) (fprArgs ⟨2, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 3 (by decide)) (fprArgs ⟨3, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 4 (by decide)) (fprArgs ⟨4, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 5 (by decide)) (fprArgs ⟨5, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 6 (by decide)) (fprArgs ⟨6, by decide⟩),
    Rv64Instr.liFpr (fprArgReg 7 (by decide)) (fprArgs ⟨7, by decide⟩),
    Rv64Instr.liGpr REG_T0 targetPc ]

theorem exec_emitLoadRegArgsAndTarget (st : Rv64State)
    (gprArgs : Fin 8 → Word64) (fprArgs : Fin 8 → Word64) (targetPc : Word64) :
    let st' := execProg st (emitLoadRegArgsAndTarget gprArgs fprArgs targetPc)
    st'.sp = st.sp
    ∧ st'.mem = st.mem
    ∧ st'.gpr REG_T0 = targetPc
    ∧ st'.gpr REG_RA = st.gpr REG_RA
    ∧ st'.gpr REG_ZERO = st.gpr REG_ZERO
    ∧ (∀ r, isCalleeSavedGpr r = true → st'.gpr r = st.gpr r)
    ∧ (∀ f, isCalleeSavedFpr f = true → st'.fpr f = st.fpr f)
    ∧ (∀ i (hi : i < 8), st'.gpr (gprArgReg i hi) = gprArgs ⟨i, hi⟩)
    ∧ (∀ i (hi : i < 8), st'.fpr (fprArgReg i hi) = fprArgs ⟨i, hi⟩) := by
  dsimp only [emitLoadRegArgsAndTarget, execProg, List.foldl, execInstr]
  have hne_val : ∀ (a b : GprIdx), a.val ≠ b.val → a ≠ b :=
    fun a b h heq => h (congrArg Fin.val heq)
  have hne_fval : ∀ (a b : FprIdx), a.val ≠ b.val → a ≠ b :=
    fun a b h heq => h (congrArg Fin.val heq)
  have hotherGpr : ∀ (r : GprIdx),
      r ≠ REG_T0 → r ≠ REG_A7 → r ≠ REG_A6 → r ≠ REG_A5 → r ≠ REG_A4 →
      r ≠ REG_A3 → r ≠ REG_A2 → r ≠ REG_A1 → r ≠ REG_A0 →
      (writeGpr
        (writeFpr (writeFpr (writeFpr (writeFpr (writeFpr (writeFpr (writeFpr (writeFpr
          (writeGpr (writeGpr (writeGpr (writeGpr (writeGpr (writeGpr (writeGpr (writeGpr st
            REG_A0 (gprArgs ⟨0, by decide⟩))
            REG_A1 (gprArgs ⟨1, by decide⟩))
            REG_A2 (gprArgs ⟨2, by decide⟩))
            REG_A3 (gprArgs ⟨3, by decide⟩))
            REG_A4 (gprArgs ⟨4, by decide⟩))
            REG_A5 (gprArgs ⟨5, by decide⟩))
            REG_A6 (gprArgs ⟨6, by decide⟩))
            REG_A7 (gprArgs ⟨7, by decide⟩))
          (fprArgReg 0 (by decide)) (fprArgs ⟨0, by decide⟩))
          (fprArgReg 1 (by decide)) (fprArgs ⟨1, by decide⟩))
          (fprArgReg 2 (by decide)) (fprArgs ⟨2, by decide⟩))
          (fprArgReg 3 (by decide)) (fprArgs ⟨3, by decide⟩))
          (fprArgReg 4 (by decide)) (fprArgs ⟨4, by decide⟩))
          (fprArgReg 5 (by decide)) (fprArgs ⟨5, by decide⟩))
          (fprArgReg 6 (by decide)) (fprArgs ⟨6, by decide⟩))
          (fprArgReg 7 (by decide)) (fprArgs ⟨7, by decide⟩))
        REG_T0 targetPc).gpr r = st.gpr r := by
    intro r hT0 hA7 hA6 hA5 hA4 hA3 hA2 hA1 hA0
    simp only [writeGpr_other _ _ r _ hT0, writeFpr,
      writeGpr_other _ _ r _ hA7, writeGpr_other _ _ r _ hA6,
      writeGpr_other _ _ r _ hA5, writeGpr_other _ _ r _ hA4,
      writeGpr_other _ _ r _ hA3, writeGpr_other _ _ r _ hA2,
      writeGpr_other _ _ r _ hA1, writeGpr_other _ _ r _ hA0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sp
    simp only [writeGpr_sp, writeFpr]
  · -- mem
    simp only [writeGpr_mem, writeFpr]
  · -- t0
    exact writeGpr_same _ REG_T0 targetPc (by decide)
  · -- ra
    exact hotherGpr REG_RA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- x0
    exact hotherGpr REG_ZERO (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- callee-saved GPRs
    intro r hr
    have hb := calleeSavedGpr_bounds hr
    exact hotherGpr r
      (hne_val r REG_T0 (by change r.val ≠ 5; omega))
      (hne_val r REG_A7 (by change r.val ≠ 17; omega))
      (hne_val r REG_A6 (by change r.val ≠ 16; omega))
      (hne_val r REG_A5 (by change r.val ≠ 15; omega))
      (hne_val r REG_A4 (by change r.val ≠ 14; omega))
      (hne_val r REG_A3 (by change r.val ≠ 13; omega))
      (hne_val r REG_A2 (by change r.val ≠ 12; omega))
      (hne_val r REG_A1 (by change r.val ≠ 11; omega))
      (hne_val r REG_A0 (by change r.val ≠ 10; omega))
  · -- callee-saved FPRs
    intro f hf
    have hb := calleeSavedFpr_bounds hf
    have hF7 : f ≠ fprArgReg 7 (by decide) := hne_fval f _ (by change f.val ≠ 17; omega)
    have hF6 : f ≠ fprArgReg 6 (by decide) := hne_fval f _ (by change f.val ≠ 16; omega)
    have hF5 : f ≠ fprArgReg 5 (by decide) := hne_fval f _ (by change f.val ≠ 15; omega)
    have hF4 : f ≠ fprArgReg 4 (by decide) := hne_fval f _ (by change f.val ≠ 14; omega)
    have hF3 : f ≠ fprArgReg 3 (by decide) := hne_fval f _ (by change f.val ≠ 13; omega)
    have hF2 : f ≠ fprArgReg 2 (by decide) := hne_fval f _ (by change f.val ≠ 12; omega)
    have hF1 : f ≠ fprArgReg 1 (by decide) := hne_fval f _ (by change f.val ≠ 11; omega)
    have hF0 : f ≠ fprArgReg 0 (by decide) := hne_fval f _ (by change f.val ≠ 10; omega)
    rw [writeGpr_fpr]
    simp only [writeFpr_other _ _ f _ hF7, writeFpr_other _ _ f _ hF6,
      writeFpr_other _ _ f _ hF5, writeFpr_other _ _ f _ hF4,
      writeFpr_other _ _ f _ hF3, writeFpr_other _ _ f _ hF2,
      writeFpr_other _ _ f _ hF1, writeFpr_other _ _ f _ hF0, writeGpr_fpr]
  · -- a0..a7
    intro i hi
    match i, hi with
    | 0, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A0 = _
      rw [writeGpr_other _ REG_T0 REG_A0 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A0 _ (by decide),
          writeGpr_other _ REG_A6 REG_A0 _ (by decide),
          writeGpr_other _ REG_A5 REG_A0 _ (by decide),
          writeGpr_other _ REG_A4 REG_A0 _ (by decide),
          writeGpr_other _ REG_A3 REG_A0 _ (by decide),
          writeGpr_other _ REG_A2 REG_A0 _ (by decide),
          writeGpr_other _ REG_A1 REG_A0 _ (by decide),
          writeGpr_same  _ REG_A0 _ (by decide)]
    | 1, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A1 = _
      rw [writeGpr_other _ REG_T0 REG_A1 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A1 _ (by decide),
          writeGpr_other _ REG_A6 REG_A1 _ (by decide),
          writeGpr_other _ REG_A5 REG_A1 _ (by decide),
          writeGpr_other _ REG_A4 REG_A1 _ (by decide),
          writeGpr_other _ REG_A3 REG_A1 _ (by decide),
          writeGpr_other _ REG_A2 REG_A1 _ (by decide),
          writeGpr_same  _ REG_A1 _ (by decide)]
    | 2, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A2 = _
      rw [writeGpr_other _ REG_T0 REG_A2 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A2 _ (by decide),
          writeGpr_other _ REG_A6 REG_A2 _ (by decide),
          writeGpr_other _ REG_A5 REG_A2 _ (by decide),
          writeGpr_other _ REG_A4 REG_A2 _ (by decide),
          writeGpr_other _ REG_A3 REG_A2 _ (by decide),
          writeGpr_same  _ REG_A2 _ (by decide)]
    | 3, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A3 = _
      rw [writeGpr_other _ REG_T0 REG_A3 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A3 _ (by decide),
          writeGpr_other _ REG_A6 REG_A3 _ (by decide),
          writeGpr_other _ REG_A5 REG_A3 _ (by decide),
          writeGpr_other _ REG_A4 REG_A3 _ (by decide),
          writeGpr_same  _ REG_A3 _ (by decide)]
    | 4, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A4 = _
      rw [writeGpr_other _ REG_T0 REG_A4 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A4 _ (by decide),
          writeGpr_other _ REG_A6 REG_A4 _ (by decide),
          writeGpr_other _ REG_A5 REG_A4 _ (by decide),
          writeGpr_same  _ REG_A4 _ (by decide)]
    | 5, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A5 = _
      rw [writeGpr_other _ REG_T0 REG_A5 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A5 _ (by decide),
          writeGpr_other _ REG_A6 REG_A5 _ (by decide),
          writeGpr_same  _ REG_A5 _ (by decide)]
    | 6, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A6 = _
      rw [writeGpr_other _ REG_T0 REG_A6 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_other _ REG_A7 REG_A6 _ (by decide),
          writeGpr_same  _ REG_A6 _ (by decide)]
    | 7, _ =>
      change (writeGpr _ REG_T0 _).gpr REG_A7 = _
      rw [writeGpr_other _ REG_T0 REG_A7 _ (by decide)]
      dsimp only [writeFpr]
      rw [writeGpr_same  _ REG_A7 _ (by decide)]
  · -- fa0..fa7
    intro i hi
    rw [writeGpr_fpr]
    match i, hi with
    | 0, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 6 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 5 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 4 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 3 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 2 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 1 (by decide)) (fprArgReg 0 (by decide)) _ (by decide),
          writeFpr_same]
    | 1, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 1 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 6 (by decide)) (fprArgReg 1 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 5 (by decide)) (fprArgReg 1 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 4 (by decide)) (fprArgReg 1 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 3 (by decide)) (fprArgReg 1 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 2 (by decide)) (fprArgReg 1 (by decide)) _ (by decide),
          writeFpr_same]
    | 2, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 2 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 6 (by decide)) (fprArgReg 2 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 5 (by decide)) (fprArgReg 2 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 4 (by decide)) (fprArgReg 2 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 3 (by decide)) (fprArgReg 2 (by decide)) _ (by decide),
          writeFpr_same]
    | 3, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 3 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 6 (by decide)) (fprArgReg 3 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 5 (by decide)) (fprArgReg 3 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 4 (by decide)) (fprArgReg 3 (by decide)) _ (by decide),
          writeFpr_same]
    | 4, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 4 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 6 (by decide)) (fprArgReg 4 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 5 (by decide)) (fprArgReg 4 (by decide)) _ (by decide),
          writeFpr_same]
    | 5, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 5 (by decide)) _ (by decide),
          writeFpr_other _ (fprArgReg 6 (by decide)) (fprArgReg 5 (by decide)) _ (by decide),
          writeFpr_same]
    | 6, _ =>
      rw [writeFpr_other _ (fprArgReg 7 (by decide)) (fprArgReg 6 (by decide)) _ (by decide),
          writeFpr_same]
    | 7, _ =>
      rw [writeFpr_same]

/-- Body transition contract: the function body (executing between prologue and tail-call lowering)
    may freely modify caller-saved registers, saved callee-saved registers (that are in `p.calleeGprs`/
    `p.calleeFprs`), `ra` (if `p.hasCalls = true`), and local spill slots `[sp1, sp1 + saveFprOff)`,
    while preserving:
      - `sp = sp1`, `x0 = 0`,
      - the prologue-saved register region `[sp1 + p.saveFprOff, sp0)`,
      - any callee-saved register NOT in `p.calleeGprs`/`p.calleeFprs`,
      - `ra` when `p.hasCalls = false`,
      - all caller memory `>= sp0 + 8 * inStackArgs`. -/
structure BodyPreservesFrame (p : Rv64FramePlan) (sp0 inStackArgs : Nat)
    (st1 stBody : Rv64State) : Prop where
  sp_eq            : stBody.sp = st1.sp
  x0_zero          : stBody.gpr REG_ZERO = 0#64
  saved_region_eq  : ∀ a, st1.sp + p.saveFprOff ≤ a → a < sp0 → stBody.mem a = st1.mem a
  unsaved_gpr_eq   : ∀ r, isCalleeSavedGpr r = true → r ∉ p.calleeGprs → stBody.gpr r = st1.gpr r
  unsaved_fpr_eq   : ∀ f, isCalleeSavedFpr f = true → f ∉ p.calleeFprs → stBody.fpr f = st1.fpr f
  unsaved_ra_eq    : p.hasCalls = false → stBody.gpr REG_RA = st1.gpr REG_RA
  caller_frame_eq  : ∀ a, sp0 + 8 * inStackArgs ≤ a → stBody.mem a = st1.mem a

/-- Full RV64 LP64D tail-call transition (phases 3–5) starting from post-body state `stBody`:
    Phase 3a: Write outgoing stack args (`> 8` args) to `[sp0, sp0 + 8 * outStackArgs)` in
              `NonOverlappingOrder` (BEFORE restoring callee-saved regs and `sp`).
    Phase 3b: Load outgoing register args `a0..a7`, `fa0..fa7` and target `t0`.
    Phase 4 : Restore `fs*`, `s*`, `ra`, and `sp := sp1 + frameBytes` (using `addi` or `t5`).
    Phase 5 : Execute `jr t0`. -/
def execTailCallSequence (p : Rv64FramePlan) (sp0 : Nat) (stBody : Rv64State)
    (stackSteps : List StackStoreStep)
    (gprArgs : Fin 8 → Word64) (fprArgs : Fin 8 → Word64) (targetPc : Word64) : Rv64State :=
  let stAfterStack := execStackWrites sp0 stBody stackSteps
  let stAfterArgs  := execProg stAfterStack (emitLoadRegArgsAndTarget gprArgs fprArgs targetPc)
  let stAfterEpi   := execProg stAfterArgs (emitTailEpilogueRestore p)
  execInstr stAfterEpi Rv64Instr.jrT0

/-- **MASTER SOUNDNESS THEOREM (`rv64_tail_call_frame_sound`)** — Audit #22 P0-2:
    Under RV64 LP64D ABI preconditions:
      - `Aligned16 st0.sp` (`sp0 % 16 == 0`) and `p.frameBytes ≤ st0.sp`
      - `FramePlanWf p` (valid 16-byte aligned frame with disjoint `fs*`/`s*`/`ra` save slots)
      - `outStackArgs ≤ inStackArgs` (outgoing stack args fit in caller's incoming arg area)
      - `BodyPreservesFrame p st0.sp inStackArgs st1 stBody`
      - `NonOverlappingOrder p.frameBytes outStackArgs stackSteps`
    writing outgoing stack args ONLY after prologue saving and BEFORE epilogue restoring in
    non-overlapping order + restoring `sp` before `jr t0` guarantees at the `jr t0` target:
      (1) `stFinal.sp = st0.sp ∧ Aligned16 stFinal.sp` (`sp % 16 == 0`),
      (2) `stFinal.gpr REG_RA = st0.gpr REG_RA`,
      (3) `∀ r, isCalleeSavedGpr r = true → stFinal.gpr r = st0.gpr r`,
      (4) `∀ f, isCalleeSavedFpr f = true → stFinal.fpr f = st0.fpr f`,
      (5) `∀ i (hi : i < 8), stFinal.gpr (gprArgReg i hi) = gprArgs ⟨i, hi⟩`,
      (6) `∀ i (hi : i < 8), stFinal.fpr (fprArgReg i hi) = fprArgs ⟨i, hi⟩`,
      (7) `∀ s ∈ stackSteps, stFinal.mem (st0.sp + 8 * s.dstIdx) = evalArgSrc stBody st0.sp s.src`,
      (8) `stFinal.pc = targetPc`,
      (9) `stFinal.gpr REG_ZERO = 0#64`,
     (10) `∀ a, st0.sp + 8 * inStackArgs ≤ a → stFinal.mem a = st0.mem a`. -/
theorem rv64_tail_call_frame_sound
    (st0 stBody : Rv64State) (p : Rv64FramePlan)
    (inStackArgs outStackArgs : Nat)
    (stackSteps : List StackStoreStep)
    (gprArgs : Fin 8 → Word64) (fprArgs : Fin 8 → Word64) (targetPc : Word64)
    (hwf : FramePlanWf p)
    (hsp16 : Aligned16 st0.sp)
    (hle : p.frameBytes ≤ st0.sp)
    (hcap : outStackArgs ≤ inStackArgs)
    (hbody : BodyPreservesFrame p st0.sp inStackArgs (execProg st0 (emitPrologue p)) stBody)
    (hord : NonOverlappingOrder p.frameBytes outStackArgs stackSteps) :
    let stFinal := execTailCallSequence p st0.sp stBody stackSteps gprArgs fprArgs targetPc
    stFinal.sp = st0.sp
    ∧ Aligned16 stFinal.sp
    ∧ stFinal.gpr REG_RA = st0.gpr REG_RA
    ∧ (∀ r, isCalleeSavedGpr r = true → stFinal.gpr r = st0.gpr r)
    ∧ (∀ f, isCalleeSavedFpr f = true → stFinal.fpr f = st0.fpr f)
    ∧ (∀ i (hi : i < 8), stFinal.gpr (gprArgReg i hi) = gprArgs ⟨i, hi⟩)
    ∧ (∀ i (hi : i < 8), stFinal.fpr (fprArgReg i hi) = fprArgs ⟨i, hi⟩)
    ∧ (∀ s ∈ stackSteps, stFinal.mem (st0.sp + 8 * s.dstIdx) = evalArgSrc stBody st0.sp s.src)
    ∧ stFinal.pc = targetPc
    ∧ stFinal.gpr REG_ZERO = 0#64
    ∧ (∀ a, st0.sp + 8 * inStackArgs ≤ a → stFinal.mem a = st0.mem a) := by
  let st1 := execProg st0 (emitPrologue p)
  have hpro := prologue_sound st0 p hwf hsp16 hle
  have hst1_sp  : st1.sp = st0.sp - p.frameBytes := hpro.1
  have hst1_gpr : st1.gpr = st0.gpr := hpro.2.2.1
  have hst1_fpr : st1.fpr = st0.fpr := hpro.2.2.2.1
  have hst1_ra  := hpro.2.2.2.2.1
  have hst1_sg  := hpro.2.2.2.2.2.1
  have hst1_sf  := hpro.2.2.2.2.2.2.1
  have hst1_cal := hpro.2.2.2.2.2.2.2
  have hbody_sp : stBody.sp = st0.sp - p.frameBytes := hbody.sp_eq.trans hst1_sp

  -- Phase 3a: Outgoing stack writes
  let stStack := execStackWrites st0.sp stBody stackSteps
  have hsw := execStackWrites_exact_and_disjoint st0.sp p.frameBytes outStackArgs stBody
    hbody_sp hle stackSteps hord
  have hstStack_sp : stStack.sp = st0.sp - p.frameBytes := hsw.2.2.2.1.trans hbody_sp

  -- Phase 3b: Outgoing register args + target `t0`
  let stArgs := execProg stStack (emitLoadRegArgsAndTarget gprArgs fprArgs targetPc)
  have harg := exec_emitLoadRegArgsAndTarget stStack gprArgs fprArgs targetPc
  have hstArgs_sp  : stArgs.sp = st0.sp - p.frameBytes := harg.1.trans hstStack_sp
  have hstArgs_mem : stArgs.mem = stStack.mem := harg.2.1

  -- Phase 4: Decompose epilogue restore into 4 sub-steps
  let sE1 := execProg stArgs (emitRestoreFprs p.calleeFprs p.saveFprOff)
  let sE2 := execProg sE1    (emitRestoreGprs p.calleeGprs p.saveGprOff)
  let sE3 := execProg sE2    (if p.hasCalls then [Rv64Instr.ldSp REG_RA p.raOff] else [])
  let sE4 := execProg sE3    [if p.frameBytes ≤ 2032 then Rv64Instr.addSp p.frameBytes
                              else Rv64Instr.largeAddSp p.frameBytes]
  have hepi_eq : execProg stArgs (emitTailEpilogueRestore p) = sE4 := by
    simp only [emitTailEpilogueRestore, execProg_append, sE1, sE2, sE3, sE4]

  have hE1 := exec_emitRestoreFprs_preserves_sp_gpr_mem_pc stArgs p.calleeFprs p.saveFprOff
  have hE2 := exec_emitRestoreGprs_preserves_sp_fpr_mem_pc sE1 p.calleeGprs p.saveGprOff

  have hsE1_sp  : sE1.sp = st0.sp - p.frameBytes := hE1.1.trans hstArgs_sp
  have hsE1_gpr : sE1.gpr = stArgs.gpr := hE1.2.1
  have hsE1_mem : sE1.mem = stStack.mem := hE1.2.2.1.trans hstArgs_mem

  have hsE2_sp  : sE2.sp = st0.sp - p.frameBytes := hE2.1.trans hsE1_sp
  have hsE2_fpr : sE2.fpr = sE1.fpr := hE2.2.1
  have hsE2_mem : sE2.mem = stStack.mem := hE2.2.2.1.trans hsE1_mem

  have hsE3_sp : sE3.sp = st0.sp - p.frameBytes := by
    simp only [sE3]; cases p.hasCalls
    · exact hsE2_sp
    · simp only [ite_true, execProg, List.foldl, execInstr, writeGpr_sp]; exact hsE2_sp
  have hsE3_fpr : sE3.fpr = sE1.fpr := by
    simp only [sE3]; cases p.hasCalls
    · exact hsE2_fpr
    · simp only [ite_true, execProg, List.foldl, execInstr, writeGpr_fpr]; exact hsE2_fpr
  have hsE3_mem : sE3.mem = stStack.mem := by
    simp only [sE3]; cases p.hasCalls
    · exact hsE2_mem
    · simp only [ite_true, execProg, List.foldl, execInstr, writeGpr_mem]; exact hsE2_mem
  have hsE3_gpr_ne_ra : ∀ r, r ≠ REG_RA → sE3.gpr r = sE2.gpr r := by
    intro r hr
    simp only [sE3]; cases p.hasCalls
    · rfl
    · simp only [ite_true, execProg, List.foldl, execInstr]
      exact writeGpr_other sE2 REG_RA r _ hr

  have hsE4_sp : sE4.sp = st0.sp := by
    simp only [sE4]
    split
    · simp only [execProg, List.foldl, execInstr, hsE3_sp]; omega
    · simp only [execProg, List.foldl, execInstr, writeGpr_sp, hsE3_sp]; omega
  have hsE4_fpr : sE4.fpr = sE1.fpr := by
    simp only [sE4]; split
    · exact hsE3_fpr
    · simp only [execProg, List.foldl, execInstr, writeGpr_fpr]; exact hsE3_fpr
  have hsE4_mem : sE4.mem = stStack.mem := by
    simp only [sE4]; split
    · exact hsE3_mem
    · simp only [execProg, List.foldl, execInstr, writeGpr_mem]; exact hsE3_mem
  have hsE4_gpr_ne_t5 : ∀ r, r ≠ REG_T5 → sE4.gpr r = sE3.gpr r := by
    intro r hr
    simp only [sE4]; split
    · rfl
    · simp only [execProg, List.foldl, execInstr]
      exact writeGpr_other sE3 REG_T5 r _ hr

  -- Saved-register region `[sp1 + saveFprOff, sp0)` is preserved from `st1` through `stStack`
  have hsaved_mem : ∀ a, st0.sp - p.frameBytes + p.saveFprOff ≤ a → a < st0.sp →
      stStack.mem a = st1.mem a := by
    intro a hlo hhi
    rw [hsw.2.1 a hhi]
    exact hbody.saved_region_eq a (by rw [hst1_sp]; exact hlo) hhi

  have hcg_nz : ∀ r ∈ p.calleeGprs, r ≠ REG_ZERO :=
    fun r hr => calleeSavedGpr_ne_zero (hwf.callee_gprs_valid r hr)
  have hra_not_cg : REG_RA ∉ p.calleeGprs :=
    fun h => calleeSavedGpr_ne_ra (hwf.callee_gprs_valid REG_RA h) rfl
  have ht0_not_cg : REG_T0 ∉ p.calleeGprs :=
    fun h => calleeSavedGpr_ne_t0 (hwf.callee_gprs_valid REG_T0 h) rfl
  have hx0_not_cg : REG_ZERO ∉ p.calleeGprs :=
    fun h => calleeSavedGpr_ne_zero (hwf.callee_gprs_valid REG_ZERO h) rfl

  dsimp only [execTailCallSequence]
  change (execInstr (execProg stArgs (emitTailEpilogueRestore p)) Rv64Instr.jrT0).sp = st0.sp ∧ _
  rw [hepi_eq]
  simp only [execInstr]
  refine ⟨hsE4_sp, hsE4_sp ▸ hsp16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) `ra` preserved
    rw [hsE4_gpr_ne_t5 REG_RA (by decide)]
    cases hhc : p.hasCalls with
    | false =>
      simp only [sE3, hhc, Bool.false_eq_true, ite_false, execProg, List.foldl_nil]
      rw [exec_emitRestoreGprs_other sE1 p.calleeGprs p.saveGprOff REG_RA hra_not_cg]
      rw [hsE1_gpr, harg.2.2.2.1, hsw.2.2.2.2.2.2 REG_RA (by decide), hbody.unsaved_ra_eq hhc,
        hst1_gpr]
    | true =>
      simp only [sE3, hhc, ite_true, execProg, List.foldl, execInstr]
      rw [writeGpr_same sE2 REG_RA _ (by decide)]
      rw [hsE2_mem, hsE2_sp]
      have hra_fr := hwf.ra_within_frame
      simp only [hhc, ite_true] at hra_fr
      have hlo : st0.sp - p.frameBytes + p.saveFprOff ≤ st0.sp - p.frameBytes + p.raOff := by
        have := hwf.fpr_before_gpr; have := hwf.gpr_before_ra; omega
      have hhi : st0.sp - p.frameBytes + p.raOff < st0.sp := by omega
      rw [hsaved_mem _ hlo hhi, hst1_ra hhc]
  · -- (3) All callee-saved GPRs `s0..s11` preserved
    intro r hr
    rw [hsE4_gpr_ne_t5 r (calleeSavedGpr_ne_t5 hr)]
    rw [hsE3_gpr_ne_ra r (calleeSavedGpr_ne_ra hr)]
    by_cases hin : r ∈ p.calleeGprs
    · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hin
      rw [← hget]
      rw [exec_emitRestoreGprs_slot sE1 p.calleeGprs p.saveGprOff hwf.callee_gprs_nodup hcg_nz k hk]
      rw [hsE1_mem, hsE1_sp]
      have hlo : st0.sp - p.frameBytes + p.saveFprOff ≤
          st0.sp - p.frameBytes + p.saveGprOff + k * 8 := by
        have := hwf.fpr_before_gpr; omega
      have hhi : st0.sp - p.frameBytes + p.saveGprOff + k * 8 < st0.sp := by
        have := hwf.gpr_before_ra; have := hwf.ra_within_frame; omega
      rw [hsaved_mem _ hlo hhi, hst1_sg k hk]
    · rw [exec_emitRestoreGprs_other sE1 p.calleeGprs p.saveGprOff r hin]
      rw [hsE1_gpr, harg.2.2.2.2.2.1 r hr, hsw.2.2.2.2.2.2 r (calleeSavedGpr_ne_t6 hr)]
      rw [hbody.unsaved_gpr_eq r hr hin, hst1_gpr]
  · -- (4) All callee-saved FPRs `fs0..fs11` preserved
    intro f hf
    rw [hsE4_fpr]
    by_cases hin : f ∈ p.calleeFprs
    · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hin
      rw [← hget]
      rw [exec_emitRestoreFprs_slot stArgs p.calleeFprs p.saveFprOff hwf.callee_fprs_nodup k hk]
      rw [hstArgs_mem, hstArgs_sp]
      have hlo : st0.sp - p.frameBytes + p.saveFprOff ≤
          st0.sp - p.frameBytes + p.saveFprOff + k * 8 := by omega
      have hhi : st0.sp - p.frameBytes + p.saveFprOff + k * 8 < st0.sp := by
        have := hwf.fpr_before_gpr; have := hwf.gpr_before_ra; have := hwf.ra_within_frame; omega
      rw [hsaved_mem _ hlo hhi, hst1_sf k hk]
    · rw [exec_emitRestoreFprs_other stArgs p.calleeFprs p.saveFprOff f hin]
      rw [harg.2.2.2.2.2.2.1 f hf, hsw.2.2.2.2.1, hbody.unsaved_fpr_eq f hf hin, hst1_fpr]
  · -- (5) Outgoing GPR arguments `a0..a7` exact
    intro i hi
    rw [hsE4_gpr_ne_t5 _ (gprArgReg_ne_t5 i hi)]
    rw [hsE3_gpr_ne_ra _ (gprArgReg_ne_ra i hi)]
    have hnot_cg : gprArgReg i hi ∉ p.calleeGprs :=
      fun h => calleeSavedGpr_ne_gprArgReg (hwf.callee_gprs_valid _ h) i hi rfl
    rw [exec_emitRestoreGprs_other sE1 p.calleeGprs p.saveGprOff _ hnot_cg]
    rw [hsE1_gpr, harg.2.2.2.2.2.2.2.1 i hi]
  · -- (6) Outgoing FPR arguments `fa0..fa7` exact
    intro i hi
    rw [hsE4_fpr]
    have hnot_cf : fprArgReg i hi ∉ p.calleeFprs :=
      fun h => calleeSavedFpr_ne_fprArgReg (hwf.callee_fprs_valid _ h) i hi rfl
    rw [exec_emitRestoreFprs_other stArgs p.calleeFprs p.saveFprOff _ hnot_cf]
    exact harg.2.2.2.2.2.2.2.2 i hi
  · -- (7) Outgoing stack argument words (`> 8` args) exact
    intro s hs
    rw [hsE4_mem]
    exact hsw.1 s hs
  · -- (8) Target PC equals `targetPc` (from `t0`)
    rw [hsE4_gpr_ne_t5 REG_T0 (by decide)]
    rw [hsE3_gpr_ne_ra REG_T0 (by decide)]
    rw [exec_emitRestoreGprs_other sE1 p.calleeGprs p.saveGprOff REG_T0 ht0_not_cg]
    rw [hsE1_gpr, harg.2.2.1]
  · -- (9) Hardware `x0 == 0` preserved
    rw [hsE4_gpr_ne_t5 REG_ZERO (by decide)]
    rw [hsE3_gpr_ne_ra REG_ZERO (by decide)]
    rw [exec_emitRestoreGprs_other sE1 p.calleeGprs p.saveGprOff REG_ZERO hx0_not_cg]
    rw [hsE1_gpr, harg.2.2.2.2.1, hsw.2.2.2.2.2.2 REG_ZERO (by decide), hbody.x0_zero]
  · -- (10) Caller frame memory `>= sp0 + 8 * inStackArgs` untouched
    intro a ha
    rw [hsE4_mem]
    have hge_out : st0.sp + 8 * outStackArgs ≤ a := by omega
    rw [hsw.2.2.1 a hge_out, hbody.caller_frame_eq a ha]
    exact hst1_cal a (by omega)

/-- **Constant `O(1)` Stack Height Across Arbitrary `k`-Step RV64 Tail-Call Chains**:
    Across any `k` consecutive RV64 LP64D tail calls (each possibly having `> 8` arguments and
    arbitrary frame size `frameBytes_i ≤ sp0`), `sp` remains constantly equal to `sp0` with
    `sp % 16 == 0`, and `ra` / callee-saved registers remain invariant! -/
theorem rv64_tail_call_chain_constant_sp :
    ∀ (k : Nat) (states : Fin (k + 1) → Rv64State),
      Aligned16 (states ⟨0, Nat.zero_lt_succ k⟩).sp →
      (∀ (i : Nat) (hi : i < k),
        (states ⟨i + 1, Nat.succ_lt_succ hi⟩).sp = (states ⟨i, Nat.lt_succ_of_lt hi⟩).sp ∧
        (states ⟨i + 1, Nat.succ_lt_succ hi⟩).gpr REG_RA =
          (states ⟨i, Nat.lt_succ_of_lt hi⟩).gpr REG_RA ∧
        (∀ r, isCalleeSavedGpr r = true →
          (states ⟨i + 1, Nat.succ_lt_succ hi⟩).gpr r =
          (states ⟨i, Nat.lt_succ_of_lt hi⟩).gpr r) ∧
        (∀ f, isCalleeSavedFpr f = true →
          (states ⟨i + 1, Nat.succ_lt_succ hi⟩).fpr f =
          (states ⟨i, Nat.lt_succ_of_lt hi⟩).fpr f)) →
      (states ⟨k, Nat.lt_succ_self k⟩).sp = (states ⟨0, Nat.zero_lt_succ k⟩).sp
      ∧ Aligned16 (states ⟨k, Nat.lt_succ_self k⟩).sp
      ∧ (states ⟨k, Nat.lt_succ_self k⟩).gpr REG_RA =
          (states ⟨0, Nat.zero_lt_succ k⟩).gpr REG_RA
      ∧ (∀ r, isCalleeSavedGpr r = true →
          (states ⟨k, Nat.lt_succ_self k⟩).gpr r = (states ⟨0, Nat.zero_lt_succ k⟩).gpr r)
      ∧ (∀ f, isCalleeSavedFpr f = true →
          (states ⟨k, Nat.lt_succ_self k⟩).fpr f = (states ⟨0, Nat.zero_lt_succ k⟩).fpr f) := by
  intro k
  induction k with
  | zero =>
    intro states h16 _
    exact ⟨rfl, h16, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k' ih =>
    intro states h16 hstep
    let prev : Fin (k' + 1) → Rv64State := fun j => states ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hprev := ih prev h16 (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep k' (Nat.lt_succ_self k')
    refine ⟨hlast.1.trans hprev.1, (hlast.1.trans hprev.1) ▸ h16, hlast.2.1.trans hprev.2.2.1, ?_, ?_⟩
    · intro r hr; exact (hlast.2.2.1 r hr).trans (hprev.2.2.2.1 r hr)
    · intro f hf; exact (hlast.2.2.2 f hf).trans (hprev.2.2.2.2 f hf)

/-! ============================================================================
    Part 5: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper concrete initial state for counterexamples & witnesses (`sp0 = 4096`, 16-byte aligned). -/
def baseTestState : Rv64State :=
  { gpr := fun r =>
      if r = REG_ZERO then 0#64
      else if r = REG_RA then 0x1000#64
      else if r = REG_S0 then 0xAA00#64
      else if r = REG_S1 then 0xBB00#64
      else 0#64
    fpr := fun f =>
      if f.val = 8 then 0xFF08#64 else 0#64
    sp  := 4096
    pc  := 0x2000#64
    mem := fun a =>
      if a = 4096 then 0x1111#64       -- incoming arg 8 (`sp0 + 0`)
      else if a = 4104 then 0x2222#64  -- incoming arg 9 (`sp0 + 8`)
      else if a = 4112 then 0xCAFE#64  -- caller's own local variable (`sp0 + 16`)
      else 0#64 }

/-- **Negative Control 1**: Overlapping stack-arg write order corrupts a 2-arg swap!
    Swapping incoming stack arg 8 (`0x1111` at `4096`) and arg 9 (`0x2222` at `4104`) with naive
    in-order writes `[dst 0 ← callerArg 1, dst 1 ← callerArg 0]` clobbers `4096` before step 2
    reads it, writing `0x2222` to BOTH slots instead of `0x1111` at `4104`! -/
theorem neg_ctrl_overlapping_stack_write_clobbers_swap :
    let badSteps : List StackStoreStep :=
      [ { dstIdx := 0, src := ArgSrc.fromCallerArg 1 },
        { dstIdx := 1, src := ArgSrc.fromCallerArg 0 } ]
    let stOut := execStackWrites 4096 { baseTestState with sp := 4064 } badSteps
    stOut.mem 4104 ≠ 0x1111#64 := by
  decide

/-- **Negative Control 2**: Restoring callee-saved `s0` BEFORE writing an `s0`-sourced outgoing
    stack argument writes the caller's old `s0` (`0xAA00`) instead of the body's computed value
    (`0x9999`)! -/
theorem neg_ctrl_restore_before_stack_write_corrupts_arg :
    let p := planFrame 0 0 0 [REG_S0] [] true
    let st1 := execProg baseTestState (emitPrologue p)
    let stBody := writeGpr st1 REG_S0 0x9999#64
    let stBadRestore := execProg stBody (emitRestoreGprs p.calleeGprs p.saveGprOff)
    let stBadOut := execStackWrites 4096 stBadRestore
      [{ dstIdx := 0, src := ArgSrc.fromGpr REG_S0 }]
    stBadOut.mem 4096 ≠ 0x9999#64 := by
  decide

/-- **Negative Control 3**: Executing `jr t0` WITHOUT restoring `sp` first leaves `sp = sp0 - frameBytes`
    instead of `sp0`, so the callee reads `[sp + 0]` from the wrong address (`4064 ≠ 4096`). -/
theorem neg_ctrl_missing_sp_restore_before_jr_t0 :
    let p := planFrame 0 0 0 [REG_S0] [] true
    let st1 := execProg baseTestState (emitPrologue p)
    let stNoRestore := execInstr (writeGpr st1 REG_T0 0x8000#64) Rv64Instr.jrT0
    stNoRestore.sp ≠ baseTestState.sp := by
  decide

/-- **Negative Control 4**: A non-16-byte-aligned frame (`frameBytes = 24`) breaks `sp % 16 == 0`. -/
theorem neg_ctrl_unaligned_frame_breaks_sp_align16 :
    let stBad := execInstr baseTestState (Rv64Instr.subSp 24)
    ¬ Aligned16 stBad.sp := by
  unfold Aligned16
  decide

/-- **Negative Control 5**: Writing `outStackArgs = 3` when caller only allocated `inStackArgs = 2`
    overwrites the caller's own local variable at `sp0 + 16 = 4112` (`0xCAFE` clobbered to `0xDEAD`). -/
theorem neg_ctrl_out_exceeds_in_clobbers_caller_frame :
    let overSteps : List StackStoreStep :=
      [ { dstIdx := 2, src := ArgSrc.imm 0xDEAD#64 } ]
    let stOut := execStackWrites 4096 { baseTestState with sp := 4064 } overSteps
    stOut.mem 4112 ≠ baseTestState.mem 4112 := by
  decide

/-- **Negative Control 6**: Using `t0` instead of `t5` to materialize a large frame size (`> 2032 B`)
    before `jr t0` clobbers the tail-call target PC! -/
theorem neg_ctrl_large_frame_clobbering_t0_corrupts_target :
    let stWithTarget := writeGpr baseTestState REG_T0 0xABCD#64
    let stBadLargeAdd := writeGpr stWithTarget REG_T0 (BitVec.ofNat 64 4096)
    let stAfterJr := execInstr stBadLargeAdd Rv64Instr.jrT0
    stAfterJr.pc ≠ 0xABCD#64 := by
  decide

/-! ============================================================================
    Part 6: Kernel-Checked Executable Positive Witnesses (`rfl`) & Axiom Audits
    ============================================================================ -/

/-- Positive Witness 1: 10-argument RV64 LP64D tail call (8 GPR args `a0..a7` + 2 stack args
    at `sp0 + 0` and `sp0 + 8`), with `s0`, `s1`, `fs0`, and `ra` saved/restored, where stack
    arg 8 is sourced from callee-saved `s0` (`0x5555`) and stack arg 9 is sourced from incoming
    stack arg 8 (`0x1111`), written in non-overlapping order `[dst 1 ← callerArg 0, dst 0 ← s0]`. -/
def witness10ArgState : Rv64State :=
  let p := planFrame 16 2 0 [REG_S0, REG_S1] [⟨8, by decide⟩] true
  let st1 := execProg baseTestState (emitPrologue p)
  let stB1 := writeGpr st1 REG_S0 0x5555#64
  let stB2 := writeGpr stB1 REG_S1 0x6666#64
  let stB3 := writeFpr stB2 ⟨8, by decide⟩ 0x7777#64
  let stBody := writeGpr stB3 REG_RA 0x9999#64
  let steps : List StackStoreStep :=
    [ { dstIdx := 1, src := ArgSrc.fromCallerArg 0 },
      { dstIdx := 0, src := ArgSrc.fromGpr REG_S0 } ]
  let gArgs : Fin 8 → Word64 := fun i => BitVec.ofNat 64 (100 + i.val)
  let fArgs : Fin 8 → Word64 := fun i => BitVec.ofNat 64 (200 + i.val)
  execTailCallSequence p 4096 stBody steps gArgs fArgs 0x400800#64

theorem witness_10arg_sp_aligned :
    witness10ArgState.sp = 4096 ∧ witness10ArgState.sp % 16 = 0 := ⟨rfl, rfl⟩

theorem witness_10arg_ra_and_callee_saved :
    witness10ArgState.gpr REG_RA = 0x1000#64
    ∧ witness10ArgState.gpr REG_S0 = 0xAA00#64
    ∧ witness10ArgState.gpr REG_S1 = 0xBB00#64
    ∧ witness10ArgState.fpr ⟨8, by decide⟩ = 0xFF08#64 := ⟨rfl, rfl, rfl, rfl⟩

theorem witness_10arg_outgoing_args_and_target :
    witness10ArgState.gpr REG_A0 = 100#64
    ∧ witness10ArgState.gpr REG_A7 = 107#64
    ∧ witness10ArgState.mem 4096 = 0x5555#64
    ∧ witness10ArgState.mem 4104 = 0x1111#64
    ∧ witness10ArgState.mem 4112 = 0xCAFE#64
    ∧ witness10ArgState.pc = 0x400800#64 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive Witness 2: Large frame (`> 2032 B`, triggering `largeAddSp` via `t5`) + cyclic swap
    of incoming stack arg 8 (`0x1111`) and arg 9 (`0x2222`) resolved via two-phase staging! -/
def witnessLargeFrameSwapState : Rv64State :=
  let p := planFrame 2048 0 16 [REG_S0] [] true
  let st1 := execProg baseTestState (emitPrologue p)
  let stBody := writeGpr st1 REG_S0 0x4444#64
  let srcs : List ArgSrc := [ArgSrc.fromCallerArg 1, ArgSrc.fromCallerArg 0]
  let stStaged := stageToLocalLoop 4096 srcs 0 stBody
  let gArgs : Fin 8 → Word64 := fun i => BitVec.ofNat 64 (300 + i.val)
  let fArgs : Fin 8 → Word64 := fun i => BitVec.ofNat 64 (400 + i.val)
  execTailCallSequence p 4096 stStaged (buildStagedSteps 2 0) gArgs fArgs 0x500000#64

theorem witness_large_frame_swap_exact :
    witnessLargeFrameSwapState.sp = 4096
    ∧ witnessLargeFrameSwapState.sp % 16 = 0
    ∧ witnessLargeFrameSwapState.gpr REG_RA = 0x1000#64
    ∧ witnessLargeFrameSwapState.gpr REG_S0 = 0xAA00#64
    ∧ witnessLargeFrameSwapState.mem 4096 = 0x2222#64
    ∧ witnessLargeFrameSwapState.mem 4104 = 0x1111#64
    ∧ witnessLargeFrameSwapState.mem 4112 = 0xCAFE#64
    ∧ witnessLargeFrameSwapState.pc = 0x500000#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.Rv64TailCallFrameSound

/-! ============================================================================
    Part 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.Rv64TailCallFrameSound.planFrame_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.planFrame_wf

/-- info: 'ZedVerify.Rv64TailCallFrameSound.prologue_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.prologue_sound

/-- info: 'ZedVerify.Rv64TailCallFrameSound.execStackWrites_exact_and_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.execStackWrites_exact_and_disjoint

/-- info: 'ZedVerify.Rv64TailCallFrameSound.staged_tail_stack_args_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.staged_tail_stack_args_sound

/-- info: 'ZedVerify.Rv64TailCallFrameSound.rv64_tail_call_frame_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.rv64_tail_call_frame_sound

/-- info: 'ZedVerify.Rv64TailCallFrameSound.rv64_tail_call_chain_constant_sp' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.rv64_tail_call_chain_constant_sp

/-- info: 'ZedVerify.Rv64TailCallFrameSound.neg_ctrl_overlapping_stack_write_clobbers_swap' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.neg_ctrl_overlapping_stack_write_clobbers_swap

/-- info: 'ZedVerify.Rv64TailCallFrameSound.neg_ctrl_restore_before_stack_write_corrupts_arg' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.neg_ctrl_restore_before_stack_write_corrupts_arg

/-- info: 'ZedVerify.Rv64TailCallFrameSound.neg_ctrl_missing_sp_restore_before_jr_t0' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.neg_ctrl_missing_sp_restore_before_jr_t0

/-- info: 'ZedVerify.Rv64TailCallFrameSound.neg_ctrl_unaligned_frame_breaks_sp_align16' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.neg_ctrl_unaligned_frame_breaks_sp_align16

/-- info: 'ZedVerify.Rv64TailCallFrameSound.neg_ctrl_out_exceeds_in_clobbers_caller_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.neg_ctrl_out_exceeds_in_clobbers_caller_frame

/-- info: 'ZedVerify.Rv64TailCallFrameSound.neg_ctrl_large_frame_clobbering_t0_corrupts_target' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.neg_ctrl_large_frame_clobbering_t0_corrupts_target

/-- info: 'ZedVerify.Rv64TailCallFrameSound.witness_10arg_outgoing_args_and_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.witness_10arg_outgoing_args_and_target

/-- info: 'ZedVerify.Rv64TailCallFrameSound.witness_large_frame_swap_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Rv64TailCallFrameSound.witness_large_frame_swap_exact
