/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Callee-Saved Register Shrink-Wrapping Across Early-Exit Fast Paths
  with 16-Byte Stack Alignment, Caller-Stack Isolation & Perceus RC Conservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ShrinkWrapPrologueSound.lean
  Tracking: agy5d (Wave O19 Zero-Trust Lean 4 Proof)
  Mirrors:
    - zed/backend/x64_full/shrink_wrap.zed
        (`X64EarlyReturnPlan`, `x64_count_block_preds`, `entry_prefix_is_pure`,
         `match_x64_cmp_imm`, `try_base_blk`, `has_self_tail`,
         `x64_detect_early_return_prefix`, `x64_emit_early_return_prefix`)
    - zed/backend/arm64_full/shrink_wrap.zed
        (`Arm64EarlyReturnPlan`, `SWAP_COND`, `arm64_detect_early_return_prefix`,
         `arm64_emit_early_return_prefix`)
    - zed/backend/abi/call_frame.zed
        (`build_x64_prologue`, `build_x64_epilogue`, `synth_x64_frame`)
    - zed/backend/abi/spec.zed
        (`callee_saved_gpr_mask`, SysV AMD64 / AAPCS64 ABI register classes)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — SysV AMD64 Register Model, ABI Disjointness & 16-Byte Stack Alignment Algebra
      - 16-register GPR model `Reg`, `isCalleeSaved`, `isSysVArg`, `isCallerSaved`
      - ABI disjointness (`sysVArg_not_calleeSaved`, `rax_not_calleeSaved`, `rsp_not_calleeSaved`)
      - 16-byte stack alignment (`CallEntryAligned`, `BodyAligned`, `alignUp16`, `computeSubRsp`)
      - Exact alignment proofs matching `synth_x64_frame`:
        `frame_total_bytes_aligned16`, `prologue_establishes_body_aligned16`,
        `epilogue_restores_entry_sp`, `early_exit_preserves_caller_align16`

    Part 2 — Condition-Code Algebra, Operational Machine Semantics, Stack & RC Conservation
      - `CondCode`, `evalCond`, `swapCond`, `invertCond`, `evalCond_swap`, `evalCond_invert`
      - `MachState`, `MachInstr`, `stepInstr`, `execSeq`, inductive `ExecSteps`
      - Inductive push/pop frame round-trip theorem (`push_pop_list_roundtrip`)
      - Pure-prefix preservation & stack/sp-independence commutation (`execSeq_purePrefix_commutes`)
      - Frame-body safety (`bodySafe`), caller-stack isolation, unclobbered-register
        preservation, and Perceus RC conservation (`execSeq_rc_conserved_of_rcFree`,
        `execSeq_rc_balanced_pair`)

    Part 3 — Early-Exit CFG Model, Static Legality Gate & Standard vs. Shrink-Wrapped Semantics
      - `EntryGuard`, `BaseRet`, `CfgFunc`, `ShrinkWrapLegal`
      - `buildPrologue`, `buildEpilogue`, `evalStandard`, `evalShrinkWrapped`
      - Exact guard-swap equivalence (`evalGuard_swapped_equiv`)

    Part 4 — Master Soundness Theorems (Single-Exit & Multi-Exit Fast-Path Chains)
      - `shrinkWrap_fastPath_sound`: zero-overhead early exit preserves all callee-saved
        registers, 16-byte entry alignment, caller stack, and Perceus RC counts
      - `shrinkWrap_slowPath_body_aligned16`: delayed prologue establishes `sp % 16 = 0`
        before slow-path body & nested calls
      - `shrinkWrap_slowPath_sound`: slow path saves/restores every clobbered callee-saved
        register, preserves untouched callee-saved registers, restores `sp`, and preserves
        caller stack memory
      - `shrinkWrap_all_paths_sound`: universal path-quantified soundness + exact semantic
        equivalence with `evalStandard`
      - `shrinkWrap_fastPath_zero_stack_traffic`: formal cost reduction theorem
      - `multiExit_shrinkWrap_sound`: inductive generalization to arbitrary chains of `k`
        guarded early-exit fast paths before the slow-path prologue

    Part 5 — Executable Negative-Control Counterexample Theorems (`¬ ...`)
      - 7 concrete counterexamples proving that relaxing any single precondition breaks
        soundness (unaligned prologue, missing callee save, impure fast-path reg clobber,
        impure fast-path RC leak, forward-order pop, stack-slot fast return, unswapped cond)

    Part 6 — Executable Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ShrinkWrapPrologueSound.lean
-/

namespace ZedVerify.ShrinkWrapPrologueSound

/-! ============================================================================
    Part 1: SysV AMD64 Register Model, ABI Disjointness & 16-Byte Stack Alignment
    ============================================================================ -/

/-- General-purpose 64-bit registers of x86-64 (SysV AMD64 ABI). -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Hardware encoding index (0..15) matching `zed/backend/abi/consts.zed`. -/
def Reg.toNat : Reg → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- SysV AMD64 callee-saved GPR predicate (`{rbx, rbp, r12, r13, r14, r15}`). -/
def isCalleeSaved : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- SysV AMD64 integer argument registers (`{rdi, rsi, rdx, rcx, r8, r9}`). -/
def isSysVArg : Reg → Bool
  | .rdi | .rsi | .rdx | .rcx | .r8 | .r9 => true
  | _ => false

/-- Caller-saved scratch & argument registers (neither callee-saved nor `rsp`). -/
def isCallerSaved (r : Reg) : Bool :=
  !isCalleeSaved r && (r != .rsp)

/-- Every SysV AMD64 argument register is caller-saved (never callee-saved). -/
theorem sysVArg_not_calleeSaved (r : Reg) (h : isSysVArg r = true) :
    isCalleeSaved r = false := by
  cases r <;> simp_all [isSysVArg, isCalleeSaved]

/-- Every SysV AMD64 argument register is distinct from `rsp`. -/
theorem sysVArg_ne_rsp (r : Reg) (h : isSysVArg r = true) : r ≠ .rsp := by
  cases r <;> simp_all [isSysVArg]

/-- Every SysV AMD64 argument register is distinct from `rbp`. -/
theorem sysVArg_ne_rbp (r : Reg) (h : isSysVArg r = true) : r ≠ .rbp := by
  cases r <;> simp_all [isSysVArg]

/-- Return-value register `rax` is not callee-saved. -/
theorem rax_not_calleeSaved : isCalleeSaved .rax = false := rfl

/-- Stack pointer `rsp` is managed structurally, not as a general callee-saved GPR. -/
theorem rsp_not_calleeSaved : isCalleeSaved .rsp = false := rfl

/-- Frame pointer `rbp` is callee-saved. -/
theorem rbp_is_calleeSaved : isCalleeSaved .rbp = true := rfl

/-- Any callee-saved register is distinct from `rax`, `rcx`, `rdx`, and `rsp`. -/
theorem calleeSaved_ne_call_clobbers (r : Reg) (h : isCalleeSaved r = true) :
    r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rsp := by
  cases r <;> simp_all [isCalleeSaved]

/-- Word size in bytes (8 bytes on 64-bit targets). -/
abbrev WORD_BYTES : Nat := 8

/-- Mandatory ABI stack alignment in bytes (16 bytes on SysV AMD64 & AAPCS64). -/
abbrev STACK_ALIGN : Nat := 16

/-- SysV AMD64 function-entry alignment: right after `CALL` pushes the 8-byte
    return address onto a 16-byte-aligned caller stack, `rsp % 16 = 8`. -/
def CallEntryAligned (sp : Nat) : Prop :=
  sp % STACK_ALIGN = WORD_BYTES

/-- SysV AMD64 body/call-site alignment: before any nested `CALL` instruction,
    `rsp % 16 = 0`. -/
def BodyAligned (sp : Nat) : Prop :=
  sp % STACK_ALIGN = 0

/-- Rounds `n` up to the next multiple of 16 bytes. -/
def alignUp16 (n : Nat) : Nat :=
  ((n + 15) / 16) * 16

theorem alignUp16_mod16 (n : Nat) : alignUp16 n % 16 = 0 := by
  unfold alignUp16
  omega

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16
  omega

/-- Exact stack-allocation size computed by `synth_x64_frame` in `zed/backend/abi/call_frame.zed`:
    accounts for the 8-byte return address on entry, `push rbp` (8 bytes),
    `numSavedGprs` callee-saved pushes (`numSavedGprs * 8` bytes), and `rawSub`
    local/outgoing-arg bytes, padding by `0` or `8` bytes so total frame delta
    plus return address is a multiple of 16. -/
def computeSubRsp (numSavedGprs : Nat) (rawSub : Nat) : Nat :=
  let totalWithRet := (1 + numSavedGprs) * WORD_BYTES + WORD_BYTES + rawSub
  let rem16 := totalWithRet % STACK_ALIGN
  rawSub + (if rem16 == 0 then 0 else STACK_ALIGN - rem16)

/-- Total bytes subtracted from `sp` by prologue (`push rbp` + `savedGprs` + `sub rsp, subRsp`). -/
def prologueFrameDelta (numSavedGprs : Nat) (rawSub : Nat) : Nat :=
  (1 + numSavedGprs) * WORD_BYTES + computeSubRsp numSavedGprs rawSub

theorem computeSubRsp_ge (k rawSub : Nat) : rawSub ≤ computeSubRsp k rawSub := by
  unfold computeSubRsp
  simp only [WORD_BYTES, STACK_ALIGN]
  split <;> omega

/-- Key alignment lemma: `(1 + k) * 8 + 8 + computeSubRsp k rawSub` is always divisible by 16. -/
theorem frame_total_bytes_aligned16 (k rawSub : Nat) :
    ((1 + k) * WORD_BYTES + WORD_BYTES + computeSubRsp k rawSub) % STACK_ALIGN = 0 := by
  unfold computeSubRsp
  simp only [WORD_BYTES, STACK_ALIGN]
  split
  · rename_i hEq
    simp only [beq_iff_eq] at hEq
    omega
  · rename_i hNe
    simp only [beq_iff_eq] at hNe
    omega

/-- Equivalence in terms of `prologueFrameDelta`: `prologueFrameDelta k rawSub % 16 = 8`. -/
theorem prologueFrameDelta_mod16 (k rawSub : Nat) :
    prologueFrameDelta k rawSub % STACK_ALIGN = WORD_BYTES := by
  have h := frame_total_bytes_aligned16 k rawSub
  unfold prologueFrameDelta
  simp only [WORD_BYTES, STACK_ALIGN] at h ⊢
  omega

/-- **Theorem 1a (`prologue_establishes_body_aligned16`)**:
    Starting from any `CallEntryAligned sp0` (`sp0 % 16 = 8`) with sufficient stack
    headroom `sp0 ≥ prologueFrameDelta k rawSub`, subtracting the synthesized prologue
    frame delta produces a strictly 16-byte-aligned body stack pointer (`sp % 16 = 0`). -/
theorem prologue_establishes_body_aligned16 (sp0 k rawSub : Nat)
    (hEntry : CallEntryAligned sp0)
    (hRoom : prologueFrameDelta k rawSub ≤ sp0) :
    BodyAligned (sp0 - prologueFrameDelta k rawSub) := by
  unfold CallEntryAligned at hEntry
  unfold BodyAligned
  have hDelta := prologueFrameDelta_mod16 k rawSub
  simp only [WORD_BYTES, STACK_ALIGN] at hEntry hDelta ⊢
  omega

/-- **Theorem 1b (`epilogue_restores_entry_sp`)**:
    Releasing `computeSubRsp k rawSub` and popping `(1 + k)` words restores `sp0`
    and `CallEntryAligned sp0` identically. -/
theorem epilogue_restores_entry_sp (sp0 k rawSub : Nat)
    (hEntry : CallEntryAligned sp0)
    (hRoom : prologueFrameDelta k rawSub ≤ sp0) :
    let spBody := sp0 - prologueFrameDelta k rawSub
    let spAfter := spBody + computeSubRsp k rawSub + (1 + k) * WORD_BYTES
    spAfter = sp0 ∧ CallEntryAligned spAfter := by
  dsimp only
  unfold prologueFrameDelta at hRoom ⊢
  constructor
  · omega
  · have hEq : sp0 - ((1 + k) * WORD_BYTES + computeSubRsp k rawSub) +
        computeSubRsp k rawSub + (1 + k) * WORD_BYTES = sp0 := by omega
    rw [hEq]
    exact hEntry

/-- **Theorem 1c (`early_exit_preserves_caller_align16`)**:
    On a zero-prologue early-exit fast path (`sp = sp0`), `RET` pops the 8-byte
    return address (`sp0 + 8`), restoring 16-byte alignment for the caller. -/
theorem early_exit_preserves_caller_align16 (sp0 : Nat)
    (hEntry : CallEntryAligned sp0) :
    (sp0 + WORD_BYTES) % STACK_ALIGN = 0 := by
  unfold CallEntryAligned at hEntry
  simp only [WORD_BYTES, STACK_ALIGN] at hEntry ⊢
  omega

/-! ============================================================================
    Part 2: Condition-Code Algebra, Operational Machine Semantics & Frame Lemmas
    ============================================================================ -/

/-- Signed comparison condition codes matching `IR_CMP_*` / x86-64 `Jcc` / AArch64 `B.cond`. -/
inductive CondCode where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Evaluates `lhs <cc> rhs` on signed 64-bit integers. -/
def evalCond : CondCode → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- Bijective involution swapping operand direction (`C cmp arg` ↔ `arg swap(cmp) C`),
    mirroring `SWAP_COND` in `arm64_full/shrink_wrap.zed` and `sw_if_swap_cc` in `x64_full`. -/
def swapCond : CondCode → CondCode
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .gt => .lt
  | .le => .ge
  | .ge => .le

/-- Logical negation of condition code (mirroring `bitXor(cc, 1)` in `x64_full/shrink_wrap.zed`). -/
def invertCond : CondCode → CondCode
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .ge => .lt
  | .le => .gt
  | .gt => .le

theorem swapCond_involutive (c : CondCode) : swapCond (swapCond c) = c := by
  cases c <;> rfl

theorem invertCond_involutive (c : CondCode) : invertCond (invertCond c) = c := by
  cases c <;> rfl

/-- Exact semantic equivalence of operand swapping: `evalCond (swapCond c) a b = evalCond c b a`. -/
theorem evalCond_swap (c : CondCode) (a b : Int) :
    evalCond (swapCond c) a b = evalCond c b a := by
  cases c <;> simp [swapCond, evalCond] <;> omega

/-- Exact semantic equivalence of condition inversion: `evalCond (invertCond c) a b = !evalCond c a b`. -/
theorem evalCond_invert (c : CondCode) (a b : Int) :
    evalCond (invertCond c) a b = !(evalCond c a b) := by
  cases c
  · simp only [invertCond, evalCond]
    by_cases h : a = b <;> simp [h]
  · simp only [invertCond, evalCond]
    by_cases h : a = b <;> simp [h]
  · simp only [invertCond, evalCond]
    by_cases h : a < b
    · have h2 : ¬ (a ≥ b) := by omega
      simp [h, h2]
    · have h2 : a ≥ b := by omega
      simp [h, h2]
  · simp only [invertCond, evalCond]
    by_cases h : a ≤ b
    · have h2 : ¬ (a > b) := by omega
      simp [h, h2]
    · have h2 : a > b := by omega
      simp [h, h2]
  · simp only [invertCond, evalCond]
    by_cases h : a > b
    · have h2 : ¬ (a ≤ b) := by omega
      simp [h, h2]
    · have h2 : a ≤ b := by omega
      simp [h, h2]
  · simp only [invertCond, evalCond]
    by_cases h : a ≥ b
    · have h2 : ¬ (a < b) := by omega
      simp [h, h2]
    · have h2 : a < b := by omega
      simp [h, h2]

/-- Register file mapping each physical GPR to its 64-bit integer value. -/
abbrev RegFile := Reg → Int

/-- Update a single register in a register file. -/
def regSet (rf : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem regSet_same (rf : RegFile) (r : Reg) (v : Int) :
    regSet rf r v r = v := by
  simp [regSet]

theorem regSet_other (rf : RegFile) (r r' : Reg) (v : Int) (h : r' ≠ r) :
    regSet rf r v r' = rf r' := by
  simp [regSet, h]

/-- Byte-addressed stack memory modeled as 64-bit word slots at byte addresses. -/
abbrev StackMem := Nat → Int

/-- Write a 64-bit word to stack memory at byte address `addr`. -/
def memWrite (m : StackMem) (addr : Nat) (v : Int) : StackMem :=
  fun a => if a = addr then v else m a

theorem memWrite_same (m : StackMem) (addr : Nat) (v : Int) :
    memWrite m addr v addr = v := by
  simp [memWrite]

theorem memWrite_other (m : StackMem) (addr a : Nat) (v : Int) (h : a ≠ addr) :
    memWrite m addr v a = m a := by
  simp [memWrite, h]

/-- Perceus reference-count heap mapping heap object IDs to their live reference count. -/
abbrev RcHeap := Nat → Nat

/-- Increment Perceus reference count of object `obj`. -/
def rcInc (h : RcHeap) (obj : Nat) : RcHeap :=
  fun id => if id = obj then h id + 1 else h id

/-- Decrement Perceus reference count of object `obj`. -/
def rcDec (h : RcHeap) (obj : Nat) : RcHeap :=
  fun id => if id = obj then h id - 1 else h id

theorem rcDec_rcInc_cancel (h : RcHeap) (obj : Nat) :
    rcDec (rcInc h obj) obj = h := by
  funext id
  unfold rcDec rcInc
  by_cases hid : id = obj
  · subst hid; simp
  · simp [hid]

/-- Concrete abstract machine state for x86-64 SysV ABI execution. -/
structure MachState where
  regs    : RegFile
  sp      : Nat
  stack   : StackMem
  rc      : RcHeap
  faulted : Bool
  deriving Inhabited

/-- Machine-level instruction set capturing prologue/epilogue, ALU, local stack access,
    Perceus RC operations, and alignment-checked nested ABI calls. -/
inductive MachInstr where
  | pushReg     (r : Reg)
  | popReg      (r : Reg)
  | subSp       (bytes : Nat)
  | addSp       (bytes : Nat)
  | movReg      (dst src : Reg)
  | movImm      (dst : Reg) (imm : Int)
  | addReg      (dst src : Reg)
  | addImm      (dst : Reg) (imm : Int)
  | storeLocal  (off : Nat) (src : Reg)
  | loadLocal   (dst : Reg) (off : Nat)
  | rcDup       (obj : Nat)
  | rcDrop      (obj : Nat)
  | nestedCall  (retVal : Int) (clobberRcx : Int) (clobberRdx : Int)
  deriving DecidableEq, Repr

/-- Single-step operational semantics of `MachInstr`.
    Faults are sticky (`st.faulted = true` propagates unchanged).
    - `pushReg` / `subSp` fault on stack underflow (`sp < bytes`).
    - `rcDrop` faults on reference-count underflow (`rc obj = 0`).
    - `nestedCall` enforces the SysV AMD64 16-byte alignment invariant (`sp % 16 = 0`);
      if misaligned, it sets `faulted := true`. Otherwise it clobbers caller-saved
      registers (`rax`, `rcx`, `rdx`) while preserving `sp`, all callee-saved registers,
      and all stack memory at addresses `≥ sp`. -/
def stepInstr (st : MachState) (ins : MachInstr) : MachState :=
  if st.faulted then st
  else
    match ins with
    | .pushReg r =>
      if st.sp < WORD_BYTES then
        { st with faulted := true }
      else
        let newSp := st.sp - WORD_BYTES
        { st with sp := newSp, stack := memWrite st.stack newSp (st.regs r) }
    | .popReg r =>
      let v := st.stack st.sp
      { st with regs := regSet st.regs r v, sp := st.sp + WORD_BYTES }
    | .subSp bytes =>
      if st.sp < bytes then
        { st with faulted := true }
      else
        { st with sp := st.sp - bytes }
    | .addSp bytes =>
      { st with sp := st.sp + bytes }
    | .movReg dst src =>
      { st with regs := regSet st.regs dst (st.regs src) }
    | .movImm dst imm =>
      { st with regs := regSet st.regs dst imm }
    | .addReg dst src =>
      { st with regs := regSet st.regs dst (st.regs dst + st.regs src) }
    | .addImm dst imm =>
      { st with regs := regSet st.regs dst (st.regs dst + imm) }
    | .storeLocal off src =>
      { st with stack := memWrite st.stack (st.sp + off) (st.regs src) }
    | .loadLocal dst off =>
      { st with regs := regSet st.regs dst (st.stack (st.sp + off)) }
    | .rcDup obj =>
      { st with rc := rcInc st.rc obj }
    | .rcDrop obj =>
      if st.rc obj = 0 then
        { st with faulted := true }
      else
        { st with rc := rcDec st.rc obj }
    | .nestedCall rv vrcx vrdx =>
      if st.sp % STACK_ALIGN ≠ 0 then
        { st with faulted := true }
      else
        let rf1 := regSet st.regs .rax rv
        let rf2 := regSet rf1 .rcx vrcx
        let rf3 := regSet rf2 .rdx vrdx
        { st with regs := rf3 }

/-- Execute a finite sequence of machine instructions left-to-right. -/
def execSeq (st : MachState) : List MachInstr → MachState
  | [] => st
  | i :: rest => execSeq (stepInstr st i) rest

/-- Inductive big-step operational semantics for instruction sequences. -/
inductive ExecSteps : MachState → List MachInstr → MachState → Prop where
  | nil (st : MachState) : ExecSteps st [] st
  | cons {st st1 st2 : MachState} {i : MachInstr} {rest : List MachInstr}
      (h1 : stepInstr st i = st1)
      (h2 : ExecSteps st1 rest st2) :
      ExecSteps st (i :: rest) st2

theorem execSteps_iff_execSeq (st st' : MachState) (ins : List MachInstr) :
    ExecSteps st ins st' ↔ execSeq st ins = st' := by
  induction ins generalizing st with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact ExecSteps.nil st
  | cons i rest ih =>
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        simp [execSeq, h1]
        exact (ih _).mp h2
    · intro h
      simp [execSeq] at h
      exact ExecSteps.cons rfl ((ih _).mpr h)

theorem execSeq_append (st : MachState) (xs ys : List MachInstr) :
    execSeq st (xs ++ ys) = execSeq (execSeq st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
    simp [execSeq, ih]

theorem execSeq_faulted (st : MachState) (ins : List MachInstr) (hf : st.faulted = true) :
    execSeq st ins = st := by
  induction ins generalizing st with
  | nil => rfl
  | cons i rest ih =>
    have hstep : stepInstr st i = st := by simp [stepInstr, hf]
    simp [execSeq, hstep]
    exact ih st hf

/-- Duplicate-free list predicate (`NoDup` in core `Init`, zero Mathlib). -/
inductive NoDup : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} (hNotMem : x ∉ xs) (hRest : NoDup xs) : NoDup (x :: xs)

/-- Decidable check for duplicate-free lists. -/
def noDupBool [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && noDupBool xs

theorem noDupBool_implies_NoDup [DecidableEq α] (xs : List α) (h : noDupBool xs = true) :
    NoDup xs := by
  induction xs with
  | nil => exact NoDup.nil
  | cons x rest ih =>
    simp [noDupBool] at h
    exact NoDup.cons h.1 (ih h.2)

/-- Generate push instructions for a list of registers in order. -/
def pushList (rs : List Reg) : List MachInstr :=
  rs.map MachInstr.pushReg

/-- Generate pop instructions for a list of registers in order. -/
def popList (rs : List Reg) : List MachInstr :=
  rs.map MachInstr.popReg

theorem pushList_cons (r : Reg) (rs : List Reg) :
    pushList (r :: rs) = MachInstr.pushReg r :: pushList rs := rfl

theorem popList_append (xs ys : List Reg) :
    popList (xs ++ ys) = popList xs ++ popList ys := by
  simp [popList, List.map_append]

/-- **Lemma 2a (`pushList_effect`)**:
    Pushing `rs` (with sufficient stack headroom `rs.length * 8 ≤ st.sp` and `!st.faulted`):
    1. Does not fault,
    2. Decrements `sp` by `rs.length * 8`,
    3. Preserves all registers and `rc`,
    4. Leaves all stack memory at addresses `≥ st.sp` untouched. -/
theorem pushList_effect (rs : List Reg) (st : MachState)
    (hOk : st.faulted = false)
    (hRoom : rs.length * WORD_BYTES ≤ st.sp) :
    let st' := execSeq st (pushList rs)
    st'.faulted = false ∧
    st'.sp = st.sp - rs.length * WORD_BYTES ∧
    st'.regs = st.regs ∧
    st'.rc = st.rc ∧
    (∀ addr, st.sp ≤ addr → st'.stack addr = st.stack addr) := by
  induction rs generalizing st with
  | nil =>
    simp [pushList, execSeq, hOk]
  | cons r rest ih =>
    simp only [List.length_cons, WORD_BYTES] at hRoom
    have hGe8 : ¬ (st.sp < WORD_BYTES) := by
      simp only [WORD_BYTES]; omega
    have hStep : stepInstr st (.pushReg r) =
        { st with sp := st.sp - WORD_BYTES,
                  stack := memWrite st.stack (st.sp - WORD_BYTES) (st.regs r) } := by
      simp [stepInstr, hOk, hGe8]
    have hRoomRest : rest.length * WORD_BYTES ≤ st.sp - WORD_BYTES := by
      simp only [WORD_BYTES]; omega
    have hRec := ih (stepInstr st (.pushReg r)) (by rw [hStep]; exact hOk) (by rw [hStep]; exact hRoomRest)
    dsimp only at hRec ⊢
    rw [pushList_cons]
    simp only [execSeq]
    refine ⟨hRec.1, ?_, ?_, ?_, ?_⟩
    · rw [hRec.2.1, hStep]; dsimp only
      simp only [List.length_cons, WORD_BYTES]; omega
    · rw [hRec.2.2.1, hStep]
    · rw [hRec.2.2.2.1, hStep]
    · intro addr hAddr
      have hAddr1 : (stepInstr st (.pushReg r)).sp ≤ addr := by
        rw [hStep]; dsimp only; simp only [WORD_BYTES]; omega
      rw [hRec.2.2.2.2 addr hAddr1, hStep]
      dsimp only
      have hNe : addr ≠ st.sp - WORD_BYTES := by
        simp only [WORD_BYTES]; omega
      exact memWrite_other st.stack (st.sp - WORD_BYTES) addr (st.regs r) hNe

/-- **Theorem 2b (`push_pop_list_roundtrip`)**:
    General inductive frame-preservation theorem for callee-saved register save/restore!
    Suppose `rs : List Reg` is duplicate-free (`NoDup rs`), `st0` is non-faulted with
    headroom `rs.length * 8 ≤ st0.sp`, and an arbitrary inner computation `f : MachState → MachState`
    executes between `pushList rs` and `popList rs.reverse` such that `f`:
    - does not fault (`(f stPushed).faulted = false`),
    - restores the stack pointer back to `stPushed.sp` (`(f stPushed).sp = stPushed.sp`),
    - never modifies any stack slot at `addr ≥ stPushed.sp` (protecting both the saved-register
      region `[stPushed.sp, st0.sp)` and all caller stack memory `[st0.sp, ∞)`).
    Then after `popList rs.reverse`:
    1. Execution does not fault,
    2. `sp` is restored to `st0.sp`,
    3. Every `r ∈ rs` is restored to its EXACT entry value `st0.regs r`,
    4. Every `r ∉ rs` keeps its post-body value `(f stPushed).regs r`,
    5. `rc` equals `(f stPushed).rc`,
    6. Every caller stack address `addr ≥ st0.sp` equals `st0.stack addr`! -/
theorem push_pop_list_roundtrip (rs : List Reg) (st0 : MachState)
    (f : MachState → MachState)
    (hNoDup : NoDup rs)
    (hOk0 : st0.faulted = false)
    (hRoom : rs.length * WORD_BYTES ≤ st0.sp)
    (hfOk : (f (execSeq st0 (pushList rs))).faulted = false)
    (hfSp : (f (execSeq st0 (pushList rs))).sp = (execSeq st0 (pushList rs)).sp)
    (hfStack : ∀ addr, (execSeq st0 (pushList rs)).sp ≤ addr →
        (f (execSeq st0 (pushList rs))).stack addr = (execSeq st0 (pushList rs)).stack addr) :
    let stPushed := execSeq st0 (pushList rs)
    let stBody := f stPushed
    let stEnd := execSeq stBody (popList rs.reverse)
    stEnd.faulted = false ∧
    stEnd.sp = st0.sp ∧
    (∀ r, r ∈ rs → stEnd.regs r = st0.regs r) ∧
    (∀ r, r ∉ rs → stEnd.regs r = stBody.regs r) ∧
    stEnd.rc = stBody.rc ∧
    (∀ addr, st0.sp ≤ addr → stEnd.stack addr = st0.stack addr) := by
  induction rs generalizing st0 f with
  | nil =>
    dsimp only
    simp only [pushList, popList, List.map_nil, execSeq, List.reverse_nil] at hfOk hfSp hfStack ⊢
    refine ⟨hfOk, hfSp, ?_, fun _ _ => trivial, trivial, hfStack⟩
    intro _ hr; cases hr
  | cons r rest ih =>
    dsimp only
    cases hNoDup with
    | cons hNotMem hNoDupRest =>
      simp only [List.length_cons, WORD_BYTES] at hRoom
      have hGe8 : ¬ (st0.sp < WORD_BYTES) := by
        simp only [WORD_BYTES]; omega
      let st1 := stepInstr st0 (.pushReg r)
      have hSt1Eq : st1 =
          { st0 with sp := st0.sp - WORD_BYTES,
                     stack := memWrite st0.stack (st0.sp - WORD_BYTES) (st0.regs r) } := by
        simp [st1, stepInstr, hOk0, hGe8]
      have hPushSplit : execSeq st0 (pushList (r :: rest)) = execSeq st1 (pushList rest) := rfl
      have hOk1 : st1.faulted = false := by rw [hSt1Eq]; exact hOk0
      have hRoomRest : rest.length * WORD_BYTES ≤ st1.sp := by
        rw [hSt1Eq]; dsimp only; simp only [WORD_BYTES]; omega
      have hRec := ih st1 f hNoDupRest hOk1 hRoomRest
        (by rw [← hPushSplit]; exact hfOk)
        (by rw [← hPushSplit]; exact hfSp)
        (by rw [← hPushSplit]; exact hfStack)
      dsimp only at hRec
      let stPushed := execSeq st0 (pushList (r :: rest))
      let stBody := f stPushed
      let stMid := execSeq stBody (popList rest.reverse)
      have hPopSplit : execSeq stBody (popList (r :: rest).reverse) =
          stepInstr stMid (.popReg r) := by
        rw [List.reverse_cons, popList_append, execSeq_append]
        rfl
      change (execSeq stBody (popList (r :: rest).reverse)).faulted = false ∧
        (execSeq stBody (popList (r :: rest).reverse)).sp = st0.sp ∧
        (∀ x, x ∈ r :: rest → (execSeq stBody (popList (r :: rest).reverse)).regs x = st0.regs x) ∧
        (∀ x, x ∉ r :: rest → (execSeq stBody (popList (r :: rest).reverse)).regs x = stBody.regs x) ∧
        (execSeq stBody (popList (r :: rest).reverse)).rc = stBody.rc ∧
        (∀ addr, st0.sp ≤ addr → (execSeq stBody (popList (r :: rest).reverse)).stack addr = st0.stack addr)
      rw [hPopSplit]
      have hMidOk : stMid.faulted = false := hRec.1
      have hMidSp : stMid.sp = st1.sp := hRec.2.1
      have hMidRegsIn : ∀ x, x ∈ rest → stMid.regs x = st1.regs x := hRec.2.2.1
      have hMidRegsOut : ∀ x, x ∉ rest → stMid.regs x = stBody.regs x := hRec.2.2.2.1
      have hMidRc : stMid.rc = stBody.rc := hRec.2.2.2.2.1
      have hMidStack : ∀ addr, st1.sp ≤ addr → stMid.stack addr = st1.stack addr := hRec.2.2.2.2.2
      have hPopStep : stepInstr stMid (.popReg r) =
          { stMid with regs := regSet stMid.regs r (stMid.stack stMid.sp),
                       sp := stMid.sp + WORD_BYTES } := by
        simp [stepInstr, hMidOk]
      rw [hPopStep]
      dsimp only
      have hSavedVal : stMid.stack stMid.sp = st0.regs r := by
        rw [hMidSp]
        rw [hMidStack st1.sp (Nat.le_refl _)]
        rw [hSt1Eq]
        dsimp only
        exact memWrite_same st0.stack (st0.sp - WORD_BYTES) (st0.regs r)
      refine ⟨hMidOk, ?_, ?_, ?_, hMidRc, ?_⟩
      · rw [hMidSp, hSt1Eq]; dsimp only; simp only [WORD_BYTES]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxRest
        · rw [regSet_same, hSavedVal]
        · have hNe : x ≠ r := by
            intro hEq; subst hEq; exact hNotMem hxRest
          rw [regSet_other _ _ _ _ hNe]
          rw [hMidRegsIn x hxRest, hSt1Eq]
      · intro x hx
        have hNe : x ≠ r := by
          intro hEq; subst hEq; exact hx (List.mem_cons_self ..)
        have hNotRest : x ∉ rest := by
          intro hm; exact hx (List.mem_cons_of_mem r hm)
        rw [regSet_other _ _ _ _ hNe]
        exact hMidRegsOut x hNotRest
      · intro addr hAddr
        have hGe1 : st1.sp ≤ addr := by
          rw [hSt1Eq]; dsimp only; simp only [WORD_BYTES]; omega
        rw [hMidStack addr hGe1, hSt1Eq]
        dsimp only
        have hNe : addr ≠ st0.sp - WORD_BYTES := by
          simp only [WORD_BYTES]; omega
        exact memWrite_other st0.stack (st0.sp - WORD_BYTES) addr (st0.regs r) hNe

/-! ### Static Instruction Predicates & Conservation Theorems -/

/-- Decidable predicate: does `ins` write to callee-saved register `r`? -/
def instrWritesReg (ins : MachInstr) (r : Reg) : Bool :=
  match ins with
  | .popReg dst => dst == r
  | .movReg dst _ => dst == r
  | .movImm dst _ => dst == r
  | .addReg dst _ => dst == r
  | .addImm dst _ => dst == r
  | .loadLocal dst _ => dst == r
  | .nestedCall _ _ _ => r == .rax || r == .rcx || r == .rdx
  | _ => false

/-- Pure entry-prefix instruction predicate matching `entry_prefix_is_pure` in
    `zed/backend/x64_full/shrink_wrap.zed`:
    only register-only pure ALU/move ops targeting caller-saved registers
    (no stack ops, no memory ops, no Perceus RC ops, no calls, no callee-saved writes). -/
def instrIsPurePrefix : MachInstr → Bool
  | .movReg dst _ => isCallerSaved dst
  | .movImm dst _ => isCallerSaved dst
  | .addReg dst _ => isCallerSaved dst
  | .addImm dst _ => isCallerSaved dst
  | _ => false

def seqIsPurePrefix (ins : List MachInstr) : Bool :=
  ins.all instrIsPurePrefix

/-- Frame-body safe instruction predicate for `slowBody` under stack allocation `subRsp`:
    - No raw `pushReg`/`popReg`/`subSp`/`addSp` (stack discipline managed by prologue/epilogue),
    - Every `storeLocal off _` stays strictly inside `[sp, sp + subRsp)` (`off < subRsp`),
    - Every callee-saved register written by `ins` belongs to `saved` (`rbp :: savedGprs`). -/
def instrBodySafe (subRsp : Nat) (saved : List Reg) (ins : MachInstr) : Bool :=
  match ins with
  | .pushReg _ | .popReg _ | .subSp _ | .addSp _ => false
  | .storeLocal off _ => decide (off < subRsp)
  | .movReg dst _ | .movImm dst _ | .addReg dst _ | .addImm dst _ | .loadLocal dst _ =>
    if isCalleeSaved dst then saved.elem dst else true
  | .rcDup _ | .rcDrop _ | .nestedCall _ _ _ => true

def seqBodySafe (subRsp : Nat) (saved : List Reg) (ins : List MachInstr) : Bool :=
  ins.all (instrBodySafe subRsp saved)

/-- RC-free instruction predicate (no `rcDup` or `rcDrop`). -/
def instrRcFree : MachInstr → Bool
  | .rcDup _ | .rcDrop _ => false
  | _ => true

def seqRcFree (ins : List MachInstr) : Bool :=
  ins.all instrRcFree

/-- Single-step pure-prefix preservation:
    never faults, preserves `sp`, `stack`, `rc`, and all callee-saved registers! -/
theorem stepInstr_purePrefix_preserves (st : MachState) (ins : MachInstr)
    (hPure : instrIsPurePrefix ins = true) :
    let st' := stepInstr st ins
    st'.faulted = st.faulted ∧
    st'.sp = st.sp ∧
    st'.stack = st.stack ∧
    st'.rc = st.rc ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st.regs r) := by
  by_cases hf : st.faulted = true
  · simp [stepInstr, hf]
  · have hOk : st.faulted = false := by cases h : st.faulted <;> simp_all
    cases ins with
    | movReg dst src =>
      simp only [instrIsPurePrefix, isCallerSaved, Bool.and_eq_true, Bool.not_eq_true'] at hPure
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, fun r hr => ?_⟩
      have hNe : r ≠ dst := by intro hEq; subst hEq; rw [hPure.1] at hr; contradiction
      exact regSet_other st.regs dst r (st.regs src) hNe
    | movImm dst imm =>
      simp only [instrIsPurePrefix, isCallerSaved, Bool.and_eq_true, Bool.not_eq_true'] at hPure
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, fun r hr => ?_⟩
      have hNe : r ≠ dst := by intro hEq; subst hEq; rw [hPure.1] at hr; contradiction
      exact regSet_other st.regs dst r imm hNe
    | addReg dst src =>
      simp only [instrIsPurePrefix, isCallerSaved, Bool.and_eq_true, Bool.not_eq_true'] at hPure
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, fun r hr => ?_⟩
      have hNe : r ≠ dst := by intro hEq; subst hEq; rw [hPure.1] at hr; contradiction
      exact regSet_other st.regs dst r (st.regs dst + st.regs src) hNe
    | addImm dst imm =>
      simp only [instrIsPurePrefix, isCallerSaved, Bool.and_eq_true, Bool.not_eq_true'] at hPure
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, fun r hr => ?_⟩
      have hNe : r ≠ dst := by intro hEq; subst hEq; rw [hPure.1] at hr; contradiction
      exact regSet_other st.regs dst r (st.regs dst + imm) hNe
    | _ => simp [instrIsPurePrefix] at hPure

/-- **Theorem 2c (`execSeq_purePrefix_preserves`)**:
    Any pure entry prefix preserves `faulted`, `sp`, `stack`, Perceus `rc` heap,
    and every callee-saved register! -/
theorem execSeq_purePrefix_preserves (ins : List MachInstr) (st : MachState)
    (hPure : seqIsPurePrefix ins = true) :
    let st' := execSeq st ins
    st'.faulted = st.faulted ∧
    st'.sp = st.sp ∧
    st'.stack = st.stack ∧
    st'.rc = st.rc ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st.regs r) := by
  induction ins generalizing st with
  | nil => simp [execSeq]
  | cons i rest ih =>
    simp only [seqIsPurePrefix, List.all_cons, Bool.and_eq_true] at hPure
    have h1 := stepInstr_purePrefix_preserves st i hPure.1
    have h2 := ih (stepInstr st i) hPure.2
    dsimp only at h1 h2 ⊢
    simp only [execSeq]
    refine ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], by rw [h2.2.2.1, h1.2.2.1],
      by rw [h2.2.2.2.1, h1.2.2.2.1], fun r hr => by rw [h2.2.2.2.2 r hr, h1.2.2.2.2 r hr]⟩

/-- **Theorem 2d (`execSeq_purePrefix_commutes`)**:
    Stack-and-RC independence of pure entry prefixes: if two machine states `st1` and `st2`
    agree on `regs` and `faulted` (even with completely different `sp` and `stack` after a
    prologue!), running any `seqIsPurePrefix` sequence produces identical register files
    and `faulted` flags! -/
theorem execSeq_purePrefix_commutes (ins : List MachInstr) (st1 st2 : MachState)
    (hPure : seqIsPurePrefix ins = true)
    (hRegs : st1.regs = st2.regs)
    (hFault : st1.faulted = st2.faulted) :
    (execSeq st1 ins).regs = (execSeq st2 ins).regs ∧
    (execSeq st1 ins).faulted = (execSeq st2 ins).faulted := by
  induction ins generalizing st1 st2 with
  | nil => exact ⟨hRegs, hFault⟩
  | cons i rest ih =>
    simp only [seqIsPurePrefix, List.all_cons, Bool.and_eq_true] at hPure
    have hStepEq : (stepInstr st1 i).regs = (stepInstr st2 i).regs ∧
        (stepInstr st1 i).faulted = (stepInstr st2 i).faulted := by
      by_cases hf : st1.faulted = true
      · have hf2 : st2.faulted = true := by rw [← hFault]; exact hf
        simp [stepInstr, hf, hf2, hRegs]
      · have hOk1 : st1.faulted = false := by cases h : st1.faulted <;> simp_all
        have hOk2 : st2.faulted = false := by rw [← hFault]; exact hOk1
        cases i with
        | movReg dst src => simp [stepInstr, hOk1, hOk2, hRegs]
        | movImm dst imm => simp [stepInstr, hOk1, hOk2, hRegs]
        | addReg dst src => simp [stepInstr, hOk1, hOk2, hRegs]
        | addImm dst imm => simp [stepInstr, hOk1, hOk2, hRegs]
        | _ => simp [instrIsPurePrefix] at hPure
    exact ih (stepInstr st1 i) (stepInstr st2 i) hPure.2 hStepEq.1 hStepEq.2

/-- Single-step frame-body safety lemma:
    Under `instrBodySafe subRsp saved ins = true`:
    1. `sp` never changes,
    2. Stack memory at `addr ≥ st.sp + subRsp` is never modified,
    3. Every callee-saved register `r ∉ saved` is untouched! -/
theorem stepInstr_bodySafe_preserves (subRsp : Nat) (saved : List Reg)
    (st : MachState) (ins : MachInstr)
    (hSafe : instrBodySafe subRsp saved ins = true) :
    let st' := stepInstr st ins
    st'.sp = st.sp ∧
    (∀ addr, st.sp + subRsp ≤ addr → st'.stack addr = st.stack addr) ∧
    (∀ r, isCalleeSaved r = true → r ∉ saved → st'.regs r = st.regs r) := by
  by_cases hf : st.faulted = true
  · simp [stepInstr, hf]
  · have hOk : st.faulted = false := by cases h : st.faulted <;> simp_all
    cases ins with
    | pushReg _ | popReg _ | subSp _ | addSp _ =>
      simp [instrBodySafe] at hSafe
    | storeLocal off src =>
      simp only [instrBodySafe, decide_eq_true_eq] at hSafe
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun addr hAddr => ?_, fun _ _ _ => trivial⟩
      have hNe : addr ≠ st.sp + off := by omega
      exact memWrite_other st.stack (st.sp + off) addr (st.regs src) hNe
    | movReg dst src =>
      simp only [instrBodySafe] at hSafe
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun _ _ => trivial, fun r hr hNotMem => ?_⟩
      have hNe : r ≠ dst := by
        intro hEq; subst hEq
        simp only [hr, ↓reduceIte] at hSafe
        exact hNotMem (List.mem_of_elem_eq_true hSafe)
      exact regSet_other st.regs dst r (st.regs src) hNe
    | movImm dst imm =>
      simp only [instrBodySafe] at hSafe
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun _ _ => trivial, fun r hr hNotMem => ?_⟩
      have hNe : r ≠ dst := by
        intro hEq; subst hEq
        simp only [hr, ↓reduceIte] at hSafe
        exact hNotMem (List.mem_of_elem_eq_true hSafe)
      exact regSet_other st.regs dst r imm hNe
    | addReg dst src =>
      simp only [instrBodySafe] at hSafe
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun _ _ => trivial, fun r hr hNotMem => ?_⟩
      have hNe : r ≠ dst := by
        intro hEq; subst hEq
        simp only [hr, ↓reduceIte] at hSafe
        exact hNotMem (List.mem_of_elem_eq_true hSafe)
      exact regSet_other st.regs dst r (st.regs dst + st.regs src) hNe
    | addImm dst imm =>
      simp only [instrBodySafe] at hSafe
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun _ _ => trivial, fun r hr hNotMem => ?_⟩
      have hNe : r ≠ dst := by
        intro hEq; subst hEq
        simp only [hr, ↓reduceIte] at hSafe
        exact hNotMem (List.mem_of_elem_eq_true hSafe)
      exact regSet_other st.regs dst r (st.regs dst + imm) hNe
    | loadLocal dst off =>
      simp only [instrBodySafe] at hSafe
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun _ _ => trivial, fun r hr hNotMem => ?_⟩
      have hNe : r ≠ dst := by
        intro hEq; subst hEq
        simp only [hr, ↓reduceIte] at hSafe
        exact hNotMem (List.mem_of_elem_eq_true hSafe)
      exact regSet_other st.regs dst r (st.stack (st.sp + off)) hNe
    | rcDup obj =>
      simp [stepInstr, hOk]
    | rcDrop obj =>
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    | nestedCall rv vrcx vrdx =>
      simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · refine ⟨rfl, fun _ _ => rfl, fun r hr _ => ?_⟩
        dsimp only
        have hNe := calleeSaved_ne_call_clobbers r hr
        rw [regSet_other _ _ _ _ hNe.2.2.1]
        rw [regSet_other _ _ _ _ hNe.2.1]
        rw [regSet_other _ _ _ _ hNe.1]

/-- **Theorem 2e (`execSeq_bodySafe_preserves`)**:
    Inductive lifting of `stepInstr_bodySafe_preserves` to arbitrary instruction sequences. -/
theorem execSeq_bodySafe_preserves (subRsp : Nat) (saved : List Reg)
    (ins : List MachInstr) (st : MachState)
    (hSafe : seqBodySafe subRsp saved ins = true) :
    let st' := execSeq st ins
    st'.sp = st.sp ∧
    (∀ addr, st.sp + subRsp ≤ addr → st'.stack addr = st.stack addr) ∧
    (∀ r, isCalleeSaved r = true → r ∉ saved → st'.regs r = st.regs r) := by
  induction ins generalizing st with
  | nil => simp [execSeq]
  | cons i rest ih =>
    simp only [seqBodySafe, List.all_cons, Bool.and_eq_true] at hSafe
    have h1 := stepInstr_bodySafe_preserves subRsp saved st i hSafe.1
    have h2 := ih (stepInstr st i) hSafe.2
    dsimp only at h1 h2 ⊢
    simp only [execSeq]
    refine ⟨by rw [h2.1, h1.1], ?_, ?_⟩
    · intro addr hAddr
      have hAddr1 : (stepInstr st i).sp + subRsp ≤ addr := by rw [h1.1]; exact hAddr
      rw [h2.2.1 addr hAddr1, h1.2.1 addr hAddr]
    · intro r hr hNotMem
      rw [h2.2.2 r hr hNotMem, h1.2.2 r hr hNotMem]

/-- **Theorem 2f (`execSeq_bodySafe_no_align_fault`)**:
    If `BodyAligned st.sp` (`sp % 16 = 0`), `!st.faulted`, and `ins` is `seqBodySafe`
    and `seqRcFree`, then `execSeq st ins` NEVER faults (in particular, every `nestedCall`
    inside `ins` satisfies the SysV AMD64 16-byte stack alignment check)! -/
theorem execSeq_bodySafe_no_align_fault (subRsp : Nat) (saved : List Reg)
    (ins : List MachInstr) (st : MachState)
    (hOk : st.faulted = false)
    (hAlign : BodyAligned st.sp)
    (hSafe : seqBodySafe subRsp saved ins = true)
    (hRcFree : seqRcFree ins = true) :
    (execSeq st ins).faulted = false := by
  induction ins generalizing st with
  | nil => exact hOk
  | cons i rest ih =>
    simp only [seqBodySafe, List.all_cons, Bool.and_eq_true] at hSafe
    simp only [seqRcFree, List.all_cons, Bool.and_eq_true] at hRcFree
    have hSpEq : (stepInstr st i).sp = st.sp :=
      (stepInstr_bodySafe_preserves subRsp saved st i hSafe.1).1
    have hOk1 : (stepInstr st i).faulted = false := by
      cases i with
      | pushReg _ | popReg _ | subSp _ | addSp _ =>
        simp [instrBodySafe] at hSafe
      | rcDup _ | rcDrop _ =>
        simp [instrRcFree] at hRcFree
      | nestedCall rv vrcx vrdx =>
        unfold BodyAligned at hAlign
        simp [stepInstr, hOk, hAlign]
      | movReg _ _ | movImm _ _ | addReg _ _ | addImm _ _ | storeLocal _ _ | loadLocal _ _ =>
        simp [stepInstr, hOk]
    exact ih (stepInstr st i) hOk1 (by rw [hSpEq]; exact hAlign) hSafe.2 hRcFree.2

/-- **Theorem 2g (`execSeq_rc_conserved_of_rcFree`)**:
    Any RC-free sequence conserves the Perceus `rc` heap identically. -/
theorem execSeq_rc_conserved_of_rcFree (ins : List MachInstr) (st : MachState)
    (hRcFree : seqRcFree ins = true) :
    (execSeq st ins).rc = st.rc := by
  induction ins generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [seqRcFree, List.all_cons, Bool.and_eq_true] at hRcFree
    have h1 : (stepInstr st i).rc = st.rc := by
      by_cases hf : st.faulted = true
      · simp [stepInstr, hf]
      · have hOk : st.faulted = false := by cases h : st.faulted <;> simp_all
        cases i with
        | rcDup _ | rcDrop _ => simp [instrRcFree] at hRcFree
        | pushReg _ | subSp _ | nestedCall _ _ _ =>
          simp only [stepInstr, hOk, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        | popReg _ | addSp _ | movReg _ _ | movImm _ _ | addReg _ _ | addImm _ _
        | storeLocal _ _ | loadLocal _ _ =>
          simp [stepInstr, hOk]
    simp only [execSeq]
    rw [ih (stepInstr st i) hRcFree.2, h1]

/-- **Theorem 2h (`execSeq_rc_balanced_pair`)**:
    A balanced Perceus `rcDup obj` + RC-free non-faulting body + `rcDrop obj`
    neither faults on underflow nor alters the Perceus reference-count heap! -/
theorem execSeq_rc_balanced_pair (obj : Nat) (mid : List MachInstr) (st : MachState)
    (hOk : st.faulted = false)
    (hRcFree : seqRcFree mid = true)
    (hMidOk : (execSeq (stepInstr st (.rcDup obj)) mid).faulted = false) :
    let st' := execSeq st ([.rcDup obj] ++ mid ++ [.rcDrop obj])
    st'.faulted = false ∧ st'.rc = st.rc := by
  dsimp only
  rw [execSeq_append, execSeq_append]
  have hDup : execSeq st [.rcDup obj] = { st with rc := rcInc st.rc obj } := by
    simp [execSeq, stepInstr, hOk]
  have hMidRc : (execSeq (execSeq st [.rcDup obj]) mid).rc = rcInc st.rc obj := by
    rw [execSeq_rc_conserved_of_rcFree mid _ hRcFree, hDup]
  have hMidOk' : (execSeq (execSeq st [.rcDup obj]) mid).faulted = false := by
    simpa [execSeq] using hMidOk
  have hPos : (execSeq (execSeq st [.rcDup obj]) mid).rc obj ≠ 0 := by
    rw [hMidRc]; simp [rcInc]
  have hDropAux : ∀ s : MachState, s.faulted = false → s.rc obj ≠ 0 →
      execSeq s [.rcDrop obj] = { s with rc := rcDec s.rc obj } := by
    intro s hs1 hs2
    simp [execSeq, stepInstr, hs1, hs2]
  rw [hDropAux _ hMidOk' hPos]
  exact ⟨hMidOk', by rw [hMidRc]; exact rcDec_rcInc_cancel st.rc obj⟩

/-! ============================================================================
    Part 3: Early-Exit CFG Model, Legality Gate & Standard vs. Shrink-Wrapped Semantics
    ============================================================================ -/

/-- Entry-block branch guard modeling `if arg cmp C { return base }` (including swapped
    `C cmp arg` and inverted branch `baseIsTrue = false`), mirroring `X64EarlyReturnPlan`
    and `Arm64EarlyReturnPlan`. -/
structure EntryGuard where
  argReg       : Reg
  cmpImm       : Int
  cc           : CondCode
  swapOperands : Bool
  baseIsTrue   : Bool
  deriving DecidableEq, Repr

/-- Evaluates the original IR entry-block guard: returns `true` iff control takes the
    early-exit base-case branch. -/
def evalGuardIR (g : EntryGuard) (rf : RegFile) : Bool :=
  let raw := if g.swapOperands then
    evalCond g.cc g.cmpImm (rf g.argReg)
  else
    evalCond g.cc (rf g.argReg) g.cmpImm
  if g.baseIsTrue then raw else !raw

/-- Canonicalized pre-prologue condition code emitted by `x64_detect_early_return_prefix`
    and `arm64_detect_early_return_prefix` (`swapCond` for `C cmp arg`, `invertCond` for
    false-branch base returns). -/
def canonicalBaseCond (g : EntryGuard) : CondCode :=
  let c1 := if g.swapOperands then swapCond g.cc else g.cc
  if g.baseIsTrue then c1 else invertCond c1

/-- Evaluates the lowered pre-prologue `cmp argReg, cmpImm; jcc base` check. -/
def evalGuardLowered (g : EntryGuard) (rf : RegFile) : Bool :=
  evalCond (canonicalBaseCond g) (rf g.argReg) g.cmpImm

/-- **Theorem 3a (`evalGuard_lowered_equiv`)**:
    Canonicalizing swapped operands (`C cmp arg` → `arg swap(cmp) C`) and false-branch
    base returns (`invertCond`) preserves the EXACT branch decision on all inputs! -/
theorem evalGuard_lowered_equiv (g : EntryGuard) (rf : RegFile) :
    evalGuardLowered g rf = evalGuardIR g rf := by
  unfold evalGuardLowered evalGuardIR canonicalBaseCond
  cases hSwap : g.swapOperands <;> cases hBase : g.baseIsTrue
  · simp [evalCond_invert]
  · simp
  · simp [evalCond_invert, evalCond_swap]
  · simp [evalCond_swap]

/-- Base-case early return payload: either an immediate constant or a register-passed argument. -/
inductive BaseRet where
  | constVal (v : Int)
  | argReg   (r : Reg)
  | stackSlot (off : Nat) -- Disallowed by `baseRetLegal`; used in negative-control theorem
  deriving DecidableEq, Repr

/-- Checks whether a `BaseRet` is legal for pre-prologue early return (no stack accesses,
    only constant or SysV argument register). -/
def baseRetLegal : BaseRet → Bool
  | .constVal _ => true
  | .argReg r => isSysVArg r
  | .stackSlot _ => false

/-- Lowers a `BaseRet` to its single machine instruction writing `rax`. -/
def lowerBaseRet : BaseRet → MachInstr
  | .constVal v => .movImm .rax v
  | .argReg r => .movReg .rax r
  | .stackSlot off => .loadLocal .rax off

/-- Complete function CFG subject to callee-saved prologue shrink-wrapping. -/
structure CfgFunc where
  cryptosafe  : Bool
  hasSelfTail : Bool
  entryPreds  : Nat
  basePreds   : Nat
  entryPrefix : List MachInstr
  guard       : EntryGuard
  baseRet     : BaseRet
  savedGprs   : List Reg
  rawSub      : Nat
  slowBody    : List MachInstr
  deriving DecidableEq, Repr

/-- Full saved-register list pushed by the prologue: `rbp :: fn.savedGprs`. -/
def allSavedRegs (fn : CfgFunc) : List Reg :=
  .rbp :: fn.savedGprs

/-- Synthesized prologue matching `build_x64_prologue` (`push rbp; push savedGprs; sub rsp, subRsp`). -/
def buildPrologue (fn : CfgFunc) : List MachInstr :=
  pushList (allSavedRegs fn) ++ [.subSp (computeSubRsp fn.savedGprs.length fn.rawSub)]

/-- Synthesized epilogue matching `build_x64_epilogue` (`add rsp, subRsp; pop savedGprs.rev; pop rbp`). -/
def buildEpilogue (fn : CfgFunc) : List MachInstr :=
  [.addSp (computeSubRsp fn.savedGprs.length fn.rawSub)] ++ popList (allSavedRegs fn).reverse

/-- Checks that every element of `fn.savedGprs` is a callee-saved register distinct from `rbp`,
    and that `allSavedRegs fn = rbp :: fn.savedGprs` is duplicate-free. -/
def savedGprsValid (savedGprs : List Reg) : Bool :=
  noDupBool (.rbp :: savedGprs) &&
  savedGprs.all (fun r => isCalleeSaved r && (r != .rbp))

/-- Complete static legality gate mirroring `x64_detect_early_return_prefix` and `synth_x64_frame`:
    - Not `@cryptosafe` (constant-time functions keep uniform prologue),
    - No direct self-tail-call (which prefers loop-jump lowering),
    - Entry block 0 has 0 incoming CFG edges (`entryPreds == 0`),
    - Closed base block has exactly 1 incoming CFG edge (`basePreds == 1`),
    - Guard compares an incoming SysV argument register (`isSysVArg`),
    - Base return is pure constant or SysV argument register (`baseRetLegal`),
    - Entry prefix contains only pure caller-saved register ops (`seqIsPurePrefix`),
    - Saved register list is duplicate-free and callee-saved (`savedGprsValid`),
    - Slow body is frame-safe and covers every clobbered callee-saved register (`seqBodySafe`). -/
def ShrinkWrapLegal (fn : CfgFunc) : Bool :=
  !fn.cryptosafe &&
  !fn.hasSelfTail &&
  (fn.entryPreds == 0) &&
  (fn.basePreds == 1) &&
  isSysVArg fn.guard.argReg &&
  baseRetLegal fn.baseRet &&
  seqIsPurePrefix fn.entryPrefix &&
  savedGprsValid fn.savedGprs &&
  seqBodySafe (computeSubRsp fn.savedGprs.length fn.rawSub) (allSavedRegs fn) fn.slowBody

/-- Standard (non-shrink-wrapped) execution:
    1. Run full prologue (`push rbp; push savedGprs; sub rsp, subRsp`),
    2. Run `entryPrefix` and evaluate `guard` (IR semantics),
    3. If early-exit branch taken: run `lowerBaseRet`, else run `slowBody`,
    4. Run full epilogue (`add rsp, subRsp; pop savedGprs.rev; pop rbp`). -/
def evalStandard (fn : CfgFunc) (st0 : MachState) : MachState :=
  let stPro := execSeq st0 (buildPrologue fn)
  let stPre := execSeq stPro fn.entryPrefix
  let stBody :=
    if evalGuardIR fn.guard stPre.regs then
      stepInstr stPre (lowerBaseRet fn.baseRet)
    else
      execSeq stPre fn.slowBody
  execSeq stBody (buildEpilogue fn)

/-- Shrink-wrapped (pre-prologue early-exit) execution:
    1. Run `entryPrefix` and evaluate canonicalized `guard` BEFORE any prologue,
    2. If early-exit branch taken (FAST PATH): execute `lowerBaseRet` and return IMMEDIATELY
       with zero pushes, zero stack allocation, and zero epilogue!
    3. If slow branch taken (SLOW PATH): run full prologue, run `slowBody`, run full epilogue. -/
def evalShrinkWrapped (fn : CfgFunc) (st0 : MachState) : MachState :=
  let stPre := execSeq st0 fn.entryPrefix
  if evalGuardLowered fn.guard stPre.regs then
    stepInstr stPre (lowerBaseRet fn.baseRet)
  else
    let stPro := execSeq stPre (buildPrologue fn)
    let stBody := execSeq stPro fn.slowBody
    execSeq stBody (buildEpilogue fn)

/-- Helper: unpack every conjunct from `ShrinkWrapLegal fn = true`. -/
theorem shrinkWrapLegal_elim (fn : CfgFunc) (h : ShrinkWrapLegal fn = true) :
    fn.cryptosafe = false ∧
    fn.hasSelfTail = false ∧
    fn.entryPreds = 0 ∧
    fn.basePreds = 1 ∧
    isSysVArg fn.guard.argReg = true ∧
    baseRetLegal fn.baseRet = true ∧
    seqIsPurePrefix fn.entryPrefix = true ∧
    NoDup (allSavedRegs fn) ∧
    (∀ r, r ∈ fn.savedGprs → isCalleeSaved r = true ∧ r ≠ .rbp) ∧
    seqBodySafe (computeSubRsp fn.savedGprs.length fn.rawSub) (allSavedRegs fn) fn.slowBody = true := by
  unfold ShrinkWrapLegal savedGprsValid at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hCrypto, hTail⟩, hEP⟩, hBP⟩, hArg⟩, hRet⟩, hPure⟩, ⟨hNoDup, hSaved⟩⟩, hBody⟩ := h
  refine ⟨hCrypto, hTail, hEP, hBP, hArg, hRet, hPure, ?_, ?_, hBody⟩
  · exact noDupBool_implies_NoDup (allSavedRegs fn) hNoDup
  · intro r hr
    exact hSaved r hr

/-- Helper: `lowerBaseRet` on a legal `BaseRet` is a pure prefix instruction
    (never faults, preserves `sp`, `stack`, `rc`, and all callee-saved registers). -/
theorem lowerBaseRet_isPurePrefix (br : BaseRet) (h : baseRetLegal br = true) :
    instrIsPurePrefix (lowerBaseRet br) = true := by
  cases br with
  | constVal v => rfl
  | argReg r => rfl
  | stackSlot off => simp [baseRetLegal] at h

/-- Helper: `buildPrologue` effect when `st` is non-faulted with sufficient stack headroom. -/
theorem buildPrologue_effect (fn : CfgFunc) (st : MachState)
    (hOk : st.faulted = false)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st.sp) :
    let stPushed := execSeq st (pushList (allSavedRegs fn))
    let stPro := execSeq st (buildPrologue fn)
    let subRsp := computeSubRsp fn.savedGprs.length fn.rawSub
    stPro.faulted = false ∧
    stPro.sp = st.sp - prologueFrameDelta fn.savedGprs.length fn.rawSub ∧
    stPro.sp + subRsp = stPushed.sp ∧
    stPro.regs = st.regs ∧
    stPro.rc = st.rc ∧
    stPro.stack = stPushed.stack ∧
    (∀ addr, st.sp ≤ addr → stPro.stack addr = st.stack addr) := by
  dsimp only
  unfold buildPrologue
  rw [execSeq_append]
  have hLen : (allSavedRegs fn).length = 1 + fn.savedGprs.length := by
    simp [allSavedRegs]; omega
  have hPushRoom : (allSavedRegs fn).length * WORD_BYTES ≤ st.sp := by
    rw [hLen]
    unfold prologueFrameDelta at hRoom
    omega
  have hPush := pushList_effect (allSavedRegs fn) st hOk hPushRoom
  dsimp only at hPush
  let stPushed := execSeq st (pushList (allSavedRegs fn))
  let subRsp := computeSubRsp fn.savedGprs.length fn.rawSub
  have hSubRoom : ¬ (stPushed.sp < subRsp) := by
    rw [hPush.2.1, hLen]
    unfold prologueFrameDelta at hRoom
    omega
  have hPushedOk : stPushed.faulted = false := hPush.1
  have hSubStep : execSeq stPushed [.subSp subRsp] =
      { stPushed with sp := stPushed.sp - subRsp } := by
    simp [execSeq, stepInstr, hPushedOk, hSubRoom]
  change (execSeq stPushed [.subSp subRsp]).faulted = false ∧
    (execSeq stPushed [.subSp subRsp]).sp = st.sp - prologueFrameDelta fn.savedGprs.length fn.rawSub ∧
    (execSeq stPushed [.subSp subRsp]).sp + subRsp = stPushed.sp ∧
    (execSeq stPushed [.subSp subRsp]).regs = st.regs ∧
    (execSeq stPushed [.subSp subRsp]).rc = st.rc ∧
    (execSeq stPushed [.subSp subRsp]).stack = stPushed.stack ∧
    (∀ addr, st.sp ≤ addr → (execSeq stPushed [.subSp subRsp]).stack addr = st.stack addr)
  rw [hSubStep]
  dsimp only
  refine ⟨hPush.1, ?_, ?_, hPush.2.2.1, hPush.2.2.2.1, rfl, hPush.2.2.2.2⟩
  · rw [hPush.2.1, hLen]
    unfold prologueFrameDelta
    omega
  · omega

/-- Helper: `stepInstr (execSeq stPro [.addSp subRsp])` undoes `subSp` and hands control
    to `popList (allSavedRegs fn).reverse`, enabling direct application of `push_pop_list_roundtrip`. -/
theorem prologue_body_epilogue_roundtrip (fn : CfgFunc) (st0 : MachState)
    (body : List MachInstr)
    (hNoDup : NoDup (allSavedRegs fn))
    (hOk0 : st0.faulted = false)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp)
    (hBodySafe : seqBodySafe (computeSubRsp fn.savedGprs.length fn.rawSub) (allSavedRegs fn) body = true)
    (hBodyOk : (execSeq (execSeq st0 (buildPrologue fn)) body).faulted = false) :
    let stPro := execSeq st0 (buildPrologue fn)
    let stBody := execSeq stPro body
    let stEnd := execSeq stBody (buildEpilogue fn)
    stEnd.faulted = false ∧
    stEnd.sp = st0.sp ∧
    (∀ r, isCalleeSaved r = true → stEnd.regs r = st0.regs r) ∧
    (∀ r, r ∉ allSavedRegs fn → stEnd.regs r = stBody.regs r) ∧
    stEnd.rc = stBody.rc ∧
    (∀ addr, st0.sp ≤ addr → stEnd.stack addr = st0.stack addr) := by
  dsimp only
  let subRsp := computeSubRsp fn.savedGprs.length fn.rawSub
  let f : MachState → MachState := fun stPushed =>
    let stAfterSub := execSeq stPushed [.subSp subRsp]
    let stBody := execSeq stAfterSub body
    execSeq stBody [.addSp subRsp]
  have hLen : (allSavedRegs fn).length = 1 + fn.savedGprs.length := by
    simp [allSavedRegs]; omega
  have hPushRoom : (allSavedRegs fn).length * WORD_BYTES ≤ st0.sp := by
    rw [hLen]; unfold prologueFrameDelta at hRoom; omega
  have hPro := buildPrologue_effect fn st0 hOk0 hRoom
  dsimp only at hPro
  have hProEq : execSeq st0 (buildPrologue fn) =
      execSeq (execSeq st0 (pushList (allSavedRegs fn))) [.subSp subRsp] := by
    unfold buildPrologue; exact execSeq_append st0 _ _
  have hBodyPres := execSeq_bodySafe_preserves subRsp (allSavedRegs fn) body
    (execSeq st0 (buildPrologue fn)) hBodySafe
  dsimp only at hBodyPres
  have hfEq : f (execSeq st0 (pushList (allSavedRegs fn))) =
      { execSeq (execSeq st0 (buildPrologue fn)) body with
        sp := (execSeq (execSeq st0 (buildPrologue fn)) body).sp + subRsp } := by
    dsimp only [f]
    rw [← hProEq]
    simp [execSeq, stepInstr, hBodyOk]
  have hfOk : (f (execSeq st0 (pushList (allSavedRegs fn)))).faulted = false := by
    rw [hfEq]; exact hBodyOk
  have hfSp : (f (execSeq st0 (pushList (allSavedRegs fn)))).sp =
      (execSeq st0 (pushList (allSavedRegs fn))).sp := by
    rw [hfEq]; dsimp only
    rw [hBodyPres.1]
    exact hPro.2.2.1
  have hfStack : ∀ addr, (execSeq st0 (pushList (allSavedRegs fn))).sp ≤ addr →
      (f (execSeq st0 (pushList (allSavedRegs fn)))).stack addr =
      (execSeq st0 (pushList (allSavedRegs fn))).stack addr := by
    intro addr hAddr
    rw [hfEq]; dsimp only
    have hAddrBody : (execSeq st0 (buildPrologue fn)).sp + subRsp ≤ addr := by
      rw [hPro.2.2.1]; exact hAddr
    rw [hBodyPres.2.1 addr hAddrBody, hPro.2.2.2.2.2.1]
  have hRT := push_pop_list_roundtrip (allSavedRegs fn) st0 f hNoDup hOk0 hPushRoom hfOk hfSp hfStack
  dsimp only at hRT
  have hEpiEq : execSeq (execSeq (execSeq st0 (buildPrologue fn)) body) (buildEpilogue fn) =
      execSeq (f (execSeq st0 (pushList (allSavedRegs fn)))) (popList (allSavedRegs fn).reverse) := by
    unfold buildEpilogue
    rw [execSeq_append]
    dsimp only [f]
    rw [← hProEq]
  rw [hEpiEq]
  refine ⟨hRT.1, hRT.2.1, ?_, ?_, ?_, hRT.2.2.2.2.2⟩
  · intro r hr
    by_cases hMem : r ∈ allSavedRegs fn
    · exact hRT.2.2.1 r hMem
    · rw [hRT.2.2.2.1 r hMem, hfEq]
      dsimp only
      rw [hBodyPres.2.2 r hr hMem, hPro.2.2.2.1]
  · intro r hNotMem
    rw [hRT.2.2.2.1 r hNotMem, hfEq]
  · rw [hRT.2.2.2.2.1, hfEq]

/-! ============================================================================
    Part 4: Master Soundness Theorems (Single-Exit & Multi-Exit Fast-Path Chains)
    ============================================================================ -/

/-- **Theorem 4a (`shrinkWrap_fastPath_sound`)**:
    When `ShrinkWrapLegal fn = true` and the early-exit guard fires on `st0`:
    1. Execution never faults,
    2. `sp` is identically `st0.sp` (preserving `CallEntryAligned` and caller 16-byte alignment),
    3. Every callee-saved register retains its EXACT entry value `st0.regs r`,
    4. All stack memory (including all caller stack slots) is byte-for-byte unchanged,
    5. The Perceus `rc` heap is identically `st0.rc` (zero RC drift / zero leaks)! -/
theorem shrinkWrap_fastPath_sound (fn : CfgFunc) (st0 : MachState)
    (hLegal : ShrinkWrapLegal fn = true)
    (hOk0 : st0.faulted = false)
    (hAlign : CallEntryAligned st0.sp)
    (hFast : evalGuardLowered fn.guard (execSeq st0 fn.entryPrefix).regs = true) :
    let st' := evalShrinkWrapped fn st0
    st'.faulted = false ∧
    st'.sp = st0.sp ∧
    CallEntryAligned st'.sp ∧
    (st'.sp + WORD_BYTES) % STACK_ALIGN = 0 ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st0.regs r) ∧
    st'.stack = st0.stack ∧
    st'.rc = st0.rc := by
  obtain ⟨_, _, _, _, _, hRet, hPure, _, _, _⟩ := shrinkWrapLegal_elim fn hLegal
  dsimp only [evalShrinkWrapped]
  simp only [hFast, ↓reduceIte]
  have hPre := execSeq_purePrefix_preserves fn.entryPrefix st0 hPure
  dsimp only at hPre
  have hRetPure := lowerBaseRet_isPurePrefix fn.baseRet hRet
  have hStep := stepInstr_purePrefix_preserves (execSeq st0 fn.entryPrefix) (lowerBaseRet fn.baseRet) hRetPure
  dsimp only at hStep
  refine ⟨by rw [hStep.1, hPre.1, hOk0], by rw [hStep.2.1, hPre.2.1], ?_, ?_, ?_,
    by rw [hStep.2.2.1, hPre.2.2.1], by rw [hStep.2.2.2.1, hPre.2.2.2.1]⟩
  · rw [hStep.2.1, hPre.2.1]; exact hAlign
  · rw [hStep.2.1, hPre.2.1]; exact early_exit_preserves_caller_align16 st0.sp hAlign
  · intro r hr; rw [hStep.2.2.2.2 r hr, hPre.2.2.2.2 r hr]

/-- **Theorem 4b (`shrinkWrap_slowPath_body_aligned16`)**:
    On the slow path (when the early-exit guard is `false`), immediately after the delayed
    prologue executes, the stack pointer is strictly 16-byte aligned (`BodyAligned stPro.sp`),
    guaranteeing every nested ABI call inside `slowBody` satisfies SysV AMD64 alignment. -/
theorem shrinkWrap_slowPath_body_aligned16 (fn : CfgFunc) (st0 : MachState)
    (hLegal : ShrinkWrapLegal fn = true)
    (hOk0 : st0.faulted = false)
    (hAlign : CallEntryAligned st0.sp)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp) :
    let stPre := execSeq st0 fn.entryPrefix
    let stPro := execSeq stPre (buildPrologue fn)
    stPro.faulted = false ∧ BodyAligned stPro.sp := by
  obtain ⟨_, _, _, _, _, _, hPure, _, _, _⟩ := shrinkWrapLegal_elim fn hLegal
  dsimp only
  have hPre := execSeq_purePrefix_preserves fn.entryPrefix st0 hPure
  dsimp only at hPre
  have hPro := buildPrologue_effect fn (execSeq st0 fn.entryPrefix)
    (by rw [hPre.1]; exact hOk0) (by rw [hPre.2.1]; exact hRoom)
  dsimp only at hPro
  refine ⟨hPro.1, ?_⟩
  rw [hPro.2.1, hPre.2.1]
  exact prologue_establishes_body_aligned16 st0.sp fn.savedGprs.length fn.rawSub hAlign hRoom

/-- **Theorem 4c (`shrinkWrap_slowPath_sound`)**:
    When `ShrinkWrapLegal fn = true` and the slow path is taken (with sufficient stack headroom
    and non-faulting slow body):
    1. Execution never faults,
    2. `sp` is restored to `st0.sp` (`CallEntryAligned`),
    3. Every callee-saved register (whether clobbered in `slowBody` and saved/restored by
       `rbp :: savedGprs`, or untouched by `slowBody`) retains its EXACT entry value `st0.regs r`,
    4. Every caller stack address `addr ≥ st0.sp` is byte-for-byte unchanged! -/
theorem shrinkWrap_slowPath_sound (fn : CfgFunc) (st0 : MachState)
    (hLegal : ShrinkWrapLegal fn = true)
    (hOk0 : st0.faulted = false)
    (hAlign : CallEntryAligned st0.sp)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp)
    (hSlow : evalGuardLowered fn.guard (execSeq st0 fn.entryPrefix).regs = false)
    (hBodyOk : (execSeq (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)) fn.slowBody).faulted = false) :
    let st' := evalShrinkWrapped fn st0
    st'.faulted = false ∧
    st'.sp = st0.sp ∧
    CallEntryAligned st'.sp ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st0.regs r) ∧
    (∀ addr, st0.sp ≤ addr → st'.stack addr = st0.stack addr) := by
  obtain ⟨_, _, _, _, _, _, hPure, hNoDup, _, hBodySafe⟩ := shrinkWrapLegal_elim fn hLegal
  dsimp only [evalShrinkWrapped]
  simp only [hSlow, Bool.false_eq_true, ↓reduceIte]
  have hPre := execSeq_purePrefix_preserves fn.entryPrefix st0 hPure
  dsimp only at hPre
  have hRT := prologue_body_epilogue_roundtrip fn (execSeq st0 fn.entryPrefix) fn.slowBody
    hNoDup (by rw [hPre.1]; exact hOk0) (by rw [hPre.2.1]; exact hRoom) hBodySafe hBodyOk
  dsimp only at hRT
  refine ⟨hRT.1, by rw [hRT.2.1, hPre.2.1], ?_, ?_, ?_⟩
  · rw [hRT.2.1, hPre.2.1]; exact hAlign
  · intro r hr
    rw [hRT.2.2.1 r hr, hPre.2.2.2.2 r hr]
  · intro addr hAddr
    have hAddr1 : (execSeq st0 fn.entryPrefix).sp ≤ addr := by rw [hPre.2.1]; exact hAddr
    rw [hRT.2.2.2.2.2 addr hAddr1, hPre.2.2.1]

/-- Helper: `buildPrologue` commutes with pure `entryPrefix`!
    Running `buildPrologue` then `entryPrefix` produces the EXACT SAME machine state
    as running `entryPrefix` then `buildPrologue`, because `entryPrefix` only writes
    caller-saved registers (never `rbp :: savedGprs`, never `sp`, never `stack`, never `rc`)! -/
theorem prologue_commutes_with_purePrefix (fn : CfgFunc) (st0 : MachState)
    (hLegal : ShrinkWrapLegal fn = true)
    (hOk0 : st0.faulted = false)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp) :
    execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix =
    execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn) := by
  obtain ⟨_, _, _, _, _, _, hPure, _, hSavedCallee, _⟩ := shrinkWrapLegal_elim fn hLegal
  have hPre0 := execSeq_purePrefix_preserves fn.entryPrefix st0 hPure
  dsimp only at hPre0
  have hPro0 := buildPrologue_effect fn st0 hOk0 hRoom
  dsimp only at hPro0
  have hPreAfterPro := execSeq_purePrefix_preserves fn.entryPrefix (execSeq st0 (buildPrologue fn)) hPure
  dsimp only at hPreAfterPro
  have hProAfterPre := buildPrologue_effect fn (execSeq st0 fn.entryPrefix)
    (by rw [hPre0.1]; exact hOk0) (by rw [hPre0.2.1]; exact hRoom)
  dsimp only at hProAfterPre
  have hCommRegs := execSeq_purePrefix_commutes fn.entryPrefix (execSeq st0 (buildPrologue fn)) st0
    hPure hPro0.2.2.2.1 (by rw [hPro0.1, hOk0])
  -- Prove stack equality: pushing `allSavedRegs fn` writes only values of callee-saved regs,
  -- which `entryPrefix` never modifies!
  have hPushStackEq : ∀ (rs : List Reg) (s1 s2 : MachState),
      s1.faulted = false → s2.faulted = false →
      s1.sp = s2.sp → s1.stack = s2.stack →
      rs.length * WORD_BYTES ≤ s1.sp →
      (∀ r, r ∈ rs → s1.regs r = s2.regs r) →
      (execSeq s1 (pushList rs)).stack = (execSeq s2 (pushList rs)).stack := by
    intro rs
    induction rs with
    | nil =>
      intro s1 s2 _ _ _ hStk _ _
      exact hStk
    | cons r rest ih =>
      intro s1 s2 hOk1 hOk2 hSp hStk hRm hRegsEq
      simp only [List.length_cons, WORD_BYTES] at hRm
      have hGe1 : ¬ (s1.sp < WORD_BYTES) := by simp only [WORD_BYTES]; omega
      have hGe2 : ¬ (s2.sp < WORD_BYTES) := by rw [← hSp]; exact hGe1
      have hStep1 : stepInstr s1 (.pushReg r) =
          { s1 with sp := s1.sp - WORD_BYTES,
                    stack := memWrite s1.stack (s1.sp - WORD_BYTES) (s1.regs r) } := by
        simp [stepInstr, hOk1, hGe1]
      have hStep2 : stepInstr s2 (.pushReg r) =
          { s2 with sp := s2.sp - WORD_BYTES,
                    stack := memWrite s2.stack (s2.sp - WORD_BYTES) (s2.regs r) } := by
        simp [stepInstr, hOk2, hGe2]
      rw [pushList_cons]
      simp only [execSeq]
      apply ih (stepInstr s1 (.pushReg r)) (stepInstr s2 (.pushReg r))
      · rw [hStep1]; exact hOk1
      · rw [hStep2]; exact hOk2
      · rw [hStep1, hStep2]; dsimp only; rw [hSp]
      · rw [hStep1, hStep2]; dsimp only
        rw [hSp, hStk, hRegsEq r (List.mem_cons_self ..)]
      · rw [hStep1]; dsimp only; simp only [WORD_BYTES]; omega
      · intro x hx
        rw [hStep1, hStep2]; dsimp only
        exact hRegsEq x (List.mem_cons_of_mem r hx)
  have hLen : (allSavedRegs fn).length = 1 + fn.savedGprs.length := by
    simp [allSavedRegs]; omega
  have hPushRoom : (allSavedRegs fn).length * WORD_BYTES ≤ st0.sp := by
    rw [hLen]; unfold prologueFrameDelta at hRoom; omega
  have hCalleeEq : ∀ r, r ∈ allSavedRegs fn → st0.regs r = (execSeq st0 fn.entryPrefix).regs r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrRest
    · exact (hPre0.2.2.2.2 .rbp rbp_is_calleeSaved).symm
    · exact (hPre0.2.2.2.2 r (hSavedCallee r hrRest).1).symm
  have hStacks : (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).stack =
      (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)).stack := by
    rw [hPreAfterPro.2.2.1, hPro0.2.2.2.2.2.1, hProAfterPre.2.2.2.2.2.1]
    exact hPushStackEq (allSavedRegs fn) st0 (execSeq st0 fn.entryPrefix)
      hOk0 (by rw [hPre0.1]; exact hOk0) hPre0.2.1.symm hPre0.2.2.1.symm hPushRoom hCalleeEq
  cases hL : execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix with
  | mk regsL spL stackL rcL faultedL =>
    cases hR : execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn) with
    | mk regsR spR stackR rcR faultedR =>
      have hRegsEq : regsL = regsR := by
        have h1 : regsL = (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).regs := by rw [hL]
        have h2 : regsR = (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)).regs := by rw [hR]
        rw [h1, h2, hCommRegs.1, hProAfterPre.2.2.2.1]
      have hSpEq : spL = spR := by
        have h1 : spL = (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).sp := by rw [hL]
        have h2 : spR = (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)).sp := by rw [hR]
        rw [h1, h2, hPreAfterPro.2.1, hPro0.2.1, hProAfterPre.2.1, hPre0.2.1]
      have hStackEq : stackL = stackR := by
        have h1 : stackL = (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).stack := by rw [hL]
        have h2 : stackR = (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)).stack := by rw [hR]
        rw [h1, h2]; exact hStacks
      have hRcEq : rcL = rcR := by
        have h1 : rcL = (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).rc := by rw [hL]
        have h2 : rcR = (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)).rc := by rw [hR]
        rw [h1, h2, hPreAfterPro.2.2.2.1, hPro0.2.2.2.2.1, hProAfterPre.2.2.2.2.1, hPre0.2.2.2.1]
      have hFaultEq : faultedL = faultedR := by
        have h1 : faultedL = (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).faulted := by rw [hL]
        have h2 : faultedR = (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)).faulted := by rw [hR]
        rw [h1, h2, hPreAfterPro.1, hPro0.1, hProAfterPre.1]
      subst hRegsEq; subst hSpEq; subst hStackEq; subst hRcEq; subst hFaultEq
      rfl

/-- **Master Theorem 4d (`shrinkWrap_all_paths_sound`)**:
    Universal path-quantified soundness AND semantic equivalence of callee-saved register
    shrink-wrapping across early-exit fast paths (`agy5d`)!

    For EVERY legal `CfgFunc` (`ShrinkWrapLegal fn = true`) and EVERY entry state `st0`
    satisfying `st0.faulted = false`, `CallEntryAligned st0.sp` (`sp0 % 16 = 8`), sufficient
    stack headroom `prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp`, and non-faulting
    slow-path body:
    1. `evalShrinkWrapped fn st0` NEVER faults (`faulted = false`),
    2. Every callee-saved register `r` (`isCalleeSaved r = true`) is preserved identically
       (`stSw.regs r = st0.regs r`) on BOTH the fast path and the slow path,
    3. `sp` is restored identically to `st0.sp`, preserving `CallEntryAligned` and 16-byte
       caller stack alignment `(stSw.sp + 8) % 16 = 0`,
    4. Every caller stack slot (`addr ≥ st0.sp`) is byte-for-byte unchanged,
    5. Return register `rax` equals `(evalStandard fn st0).regs .rax`,
    6. Perceus reference-count heap `rc` equals `(evalStandard fn st0).rc`,
    7. Fault status equals `(evalStandard fn st0).faulted`! -/
theorem shrinkWrap_all_paths_sound (fn : CfgFunc) (st0 : MachState)
    (hLegal : ShrinkWrapLegal fn = true)
    (hOk0 : st0.faulted = false)
    (hAlign : CallEntryAligned st0.sp)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp)
    (hSlowOk : (execSeq (execSeq (execSeq st0 fn.entryPrefix) (buildPrologue fn)) fn.slowBody).faulted = false) :
    let stSw := evalShrinkWrapped fn st0
    let stStd := evalStandard fn st0
    stSw.faulted = false ∧
    stSw.sp = st0.sp ∧
    CallEntryAligned stSw.sp ∧
    (∀ r, isCalleeSaved r = true → stSw.regs r = st0.regs r) ∧
    (∀ addr, st0.sp ≤ addr → stSw.stack addr = st0.stack addr) ∧
    stSw.regs .rax = stStd.regs .rax ∧
    stSw.rc = stStd.rc ∧
    stSw.faulted = stStd.faulted := by
  dsimp only
  obtain ⟨_, _, _, _, _, hRet, hPure, hNoDup, hSavedCallee, _⟩ := shrinkWrapLegal_elim fn hLegal
  have hComm := prologue_commutes_with_purePrefix fn st0 hLegal hOk0 hRoom
  have hPro0 := buildPrologue_effect fn st0 hOk0 hRoom
  dsimp only at hPro0
  have hPre0 := execSeq_purePrefix_preserves fn.entryPrefix st0 hPure
  dsimp only at hPre0
  have hPreRegsEq : (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).regs =
      (execSeq st0 fn.entryPrefix).regs := by
    have h1 := (execSeq_purePrefix_commutes fn.entryPrefix (execSeq st0 (buildPrologue fn)) st0
      hPure hPro0.2.2.2.1 (by rw [hPro0.1, hOk0])).1
    exact h1
  have hGuardEq : evalGuardIR fn.guard (execSeq (execSeq st0 (buildPrologue fn)) fn.entryPrefix).regs =
      evalGuardLowered fn.guard (execSeq st0 fn.entryPrefix).regs := by
    rw [hPreRegsEq, evalGuard_lowered_equiv]
  cases hBr : evalGuardLowered fn.guard (execSeq st0 fn.entryPrefix).regs with
  | true =>
    -- Fast path taken!
    have hFast := shrinkWrap_fastPath_sound fn st0 hLegal hOk0 hAlign hBr
    dsimp only at hFast
    -- Evaluate standard path on the same branch (executes entryPrefix ++ [lowerBaseRet] inside prologue/epilogue)
    have hStdUnfold : evalStandard fn st0 =
        execSeq (execSeq (execSeq st0 (buildPrologue fn)) (fn.entryPrefix ++ [lowerBaseRet fn.baseRet]))
          (buildEpilogue fn) := by
      dsimp only [evalStandard]
      simp only [hGuardEq, hBr, ↓reduceIte, execSeq_append]
      rfl
    have hRetPure := lowerBaseRet_isPurePrefix fn.baseRet hRet
    have hFastBodySafe : seqBodySafe (computeSubRsp fn.savedGprs.length fn.rawSub) (allSavedRegs fn)
        (fn.entryPrefix ++ [lowerBaseRet fn.baseRet]) = true := by
      -- Every pure-prefix instruction is automatically body-safe!
      have hPureToSafe : ∀ (ins : MachInstr), instrIsPurePrefix ins = true →
          instrBodySafe (computeSubRsp fn.savedGprs.length fn.rawSub) (allSavedRegs fn) ins = true := by
        intro ins hi
        cases ins with
        | movReg dst _ | movImm dst _ | addReg dst _ | addImm dst _ =>
          simp only [instrIsPurePrefix, isCallerSaved, Bool.and_eq_true, Bool.not_eq_true'] at hi
          simp [instrBodySafe, hi.1]
        | _ => simp [instrIsPurePrefix] at hi
      simp only [seqBodySafe, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      constructor
      · simp only [seqIsPurePrefix, List.all_eq_true] at hPure
        simp only [List.all_eq_true]
        intro x hx; exact hPureToSafe x (hPure x hx)
      · exact hPureToSafe _ hRetPure
    have hFastBodyPure : seqIsPurePrefix (fn.entryPrefix ++ [lowerBaseRet fn.baseRet]) = true := by
      simp only [seqIsPurePrefix, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨hPure, hRetPure⟩
    have hFastBodyPres := execSeq_purePrefix_preserves (fn.entryPrefix ++ [lowerBaseRet fn.baseRet])
      (execSeq st0 (buildPrologue fn)) hFastBodyPure
    dsimp only at hFastBodyPres
    have hStdRT := prologue_body_epilogue_roundtrip fn st0 (fn.entryPrefix ++ [lowerBaseRet fn.baseRet])
      hNoDup hOk0 hRoom hFastBodySafe (by rw [hFastBodyPres.1, hPro0.1])
    dsimp only at hStdRT
    have hRaxNotSaved : Reg.rax ∉ allSavedRegs fn := by
      intro hMem
      rcases List.mem_cons.mp hMem with hEq | hIn
      · cases hEq
      · have hCal := (hSavedCallee .rax hIn).1
        rw [rax_not_calleeSaved] at hCal; contradiction
    have hCommFast := execSeq_purePrefix_commutes (fn.entryPrefix ++ [lowerBaseRet fn.baseRet])
      (execSeq st0 (buildPrologue fn)) st0 hFastBodyPure hPro0.2.2.2.1 (by rw [hPro0.1, hOk0])
    have hSwEq : evalShrinkWrapped fn st0 = execSeq st0 (fn.entryPrefix ++ [lowerBaseRet fn.baseRet]) := by
      dsimp only [evalShrinkWrapped]
      simp only [hBr, ↓reduceIte, execSeq_append]
      rfl
    refine ⟨hFast.1, hFast.2.1, hFast.2.2.1, hFast.2.2.2.2.1,
      fun addr _ => by rw [hFast.2.2.2.2.2.1], ?_, ?_, ?_⟩
    · rw [hStdUnfold, hStdRT.2.2.2.1 .rax hRaxNotSaved, hCommFast.1, hSwEq]
    · rw [hStdUnfold, hStdRT.2.2.2.2.1, hFastBodyPres.2.2.2.1, hPro0.2.2.2.2.1, hFast.2.2.2.2.2.2]
    · rw [hStdUnfold, hStdRT.1, hFast.1]
  | false =>
    -- Slow path taken: `evalShrinkWrapped` and `evalStandard` execute the IDENTICAL state!
    have hSlow := shrinkWrap_slowPath_sound fn st0 hLegal hOk0 hAlign hRoom hBr hSlowOk
    dsimp only at hSlow
    have hExactEq : evalShrinkWrapped fn st0 = evalStandard fn st0 := by
      dsimp only [evalShrinkWrapped, evalStandard]
      simp only [hGuardEq, hBr, Bool.false_eq_true, ↓reduceIte]
      rw [hComm]
    refine ⟨hSlow.1, hSlow.2.1, hSlow.2.2.1, hSlow.2.2.2.1, hSlow.2.2.2.2, ?_, ?_, ?_⟩
    · rw [hExactEq]
    · rw [hExactEq]
    · rw [hExactEq]

/-- Counts stack push/pop/sub/add instructions in an instruction sequence. -/
def countStackOps : List MachInstr → Nat
  | [] => 0
  | .pushReg _ :: rest => 1 + countStackOps rest
  | .popReg _ :: rest => 1 + countStackOps rest
  | .subSp _ :: rest => 1 + countStackOps rest
  | .addSp _ :: rest => 1 + countStackOps rest
  | _ :: rest => countStackOps rest

theorem countStackOps_append (xs ys : List MachInstr) :
    countStackOps (xs ++ ys) = countStackOps xs + countStackOps ys := by
  induction xs with
  | nil => simp [countStackOps]
  | cons x rest ih =>
    cases x <;> simp [countStackOps, ih] <;> omega

theorem countStackOps_pushList (rs : List Reg) :
    countStackOps (pushList rs) = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih => rw [pushList_cons]; simp [countStackOps, ih]; omega

theorem popList_cons (r : Reg) (rs : List Reg) :
    popList (r :: rs) = MachInstr.popReg r :: popList rs := rfl

theorem countStackOps_popList (rs : List Reg) :
    countStackOps (popList rs) = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih => rw [popList_cons]; simp [countStackOps, ih]; omega

theorem countStackOps_purePrefix (ins : List MachInstr) (hPure : seqIsPurePrefix ins = true) :
    countStackOps ins = 0 := by
  induction ins with
  | nil => rfl
  | cons i rest ih =>
    simp only [seqIsPurePrefix, List.all_cons, Bool.and_eq_true] at hPure
    cases i with
    | movReg _ _ | movImm _ _ | addReg _ _ | addImm _ _ =>
      simp [countStackOps, ih hPure.2]
    | _ => simp [instrIsPurePrefix] at hPure

/-- **Theorem 4e (`shrinkWrap_fastPath_zero_stack_traffic`)**:
    Formal cost-reduction theorem: on a legal early-exit fast path, the shrink-wrapped
    sequence executes `0` stack operations, whereas the standard prologue+epilogue executes
    `2 * (1 + fn.savedGprs.length) + 2` stack operations (strictly more, ≥ 4 saved ops even
    when `savedGprs = []`)! -/
theorem shrinkWrap_fastPath_zero_stack_traffic (fn : CfgFunc)
    (hLegal : ShrinkWrapLegal fn = true) :
    countStackOps (fn.entryPrefix ++ [lowerBaseRet fn.baseRet]) = 0 ∧
    countStackOps (buildPrologue fn ++ fn.entryPrefix ++ [lowerBaseRet fn.baseRet] ++ buildEpilogue fn) =
      2 * (1 + fn.savedGprs.length) + 2 := by
  obtain ⟨_, _, _, _, _, hRet, hPure, _, _, _⟩ := shrinkWrapLegal_elim fn hLegal
  have hRetPure := lowerBaseRet_isPurePrefix fn.baseRet hRet
  have hFastZero : countStackOps (fn.entryPrefix ++ [lowerBaseRet fn.baseRet]) = 0 := by
    rw [countStackOps_append, countStackOps_purePrefix fn.entryPrefix hPure]
    have h1 : countStackOps [lowerBaseRet fn.baseRet] = 0 := by
      apply countStackOps_purePrefix
      simp [seqIsPurePrefix, hRetPure]
    omega
  refine ⟨hFastZero, ?_⟩
  rw [countStackOps_append, countStackOps_append, countStackOps_append]
  unfold buildPrologue buildEpilogue
  rw [countStackOps_append, countStackOps_append, countStackOps_pushList, countStackOps_popList]
  have hLen : (allSavedRegs fn).length = 1 + fn.savedGprs.length := by
    simp [allSavedRegs]; omega
  have hRevLen : (allSavedRegs fn).reverse.length = 1 + fn.savedGprs.length := by
    rw [List.length_reverse]; exact hLen
  have hPreZero := countStackOps_purePrefix fn.entryPrefix hPure
  have hRetZero : countStackOps [lowerBaseRet fn.baseRet] = 0 := by
    apply countStackOps_purePrefix; simp [seqIsPurePrefix, hRetPure]
  simp only [countStackOps]
  rw [hLen, hRevLen, hPreZero, hRetZero]
  omega

/-! ### Multi-Exit Early-Return Chain Generalization -/

/-- A single guarded early-exit clause `(prefix, guard, baseRet)` in a multi-exit chain. -/
structure EarlyExitClause where
  clausePrefix : List MachInstr
  guard        : EntryGuard
  baseRet      : BaseRet
  deriving DecidableEq, Repr

/-- Legality predicate for an individual early-exit clause. -/
def clauseLegal (c : EarlyExitClause) : Bool :=
  isSysVArg c.guard.argReg &&
  baseRetLegal c.baseRet &&
  seqIsPurePrefix c.clausePrefix

/-- Evaluates a chain of `k` guarded early-exit clauses BEFORE the slow-path prologue:
    returns on the first clause whose guard fires, or falls through to `slowCont`. -/
def evalMultiExitChain (clauses : List EarlyExitClause) (slowCont : MachState → MachState)
    (st : MachState) : MachState :=
  match clauses with
  | [] => slowCont st
  | c :: rest =>
    let stPre := execSeq st c.clausePrefix
    if evalGuardLowered c.guard stPre.regs then
      stepInstr stPre (lowerBaseRet c.baseRet)
    else
      evalMultiExitChain rest slowCont stPre

/-- **Theorem 4f (`multiExit_shrinkWrap_sound`)**:
    Inductive generalization to an arbitrary chain of `k` guarded early-exit fast paths
    preceding a 16-byte-aligned slow-path prologue/body/epilogue!
    For ANY `k`-clause legal chain, EVERY execution path (whether exiting at clause `1, ..., k`
    or falling through all `k` guards into the slow-path prologue) preserves:
    - Non-faulting execution,
    - Exact `st0.sp` and `CallEntryAligned st'.sp`,
    - Every callee-saved register `r` (`st'.regs r = st0.regs r`),
    - Every caller stack address `addr ≥ st0.sp`! -/
theorem multiExit_shrinkWrap_sound (clauses : List EarlyExitClause)
    (fn : CfgFunc) (st0 : MachState)
    (hClauses : clauses.all clauseLegal = true)
    (hNoDup : NoDup (allSavedRegs fn))
    (hBodySafe : seqBodySafe (computeSubRsp fn.savedGprs.length fn.rawSub) (allSavedRegs fn) fn.slowBody = true)
    (hOk0 : st0.faulted = false)
    (hAlign : CallEntryAligned st0.sp)
    (hRoom : prologueFrameDelta fn.savedGprs.length fn.rawSub ≤ st0.sp)
    (hSlowOk : ∀ s, s.faulted = false → s.sp = st0.sp →
        (execSeq (execSeq s (buildPrologue fn)) fn.slowBody).faulted = false) :
    let slowCont := fun s => execSeq (execSeq (execSeq s (buildPrologue fn)) fn.slowBody) (buildEpilogue fn)
    let st' := evalMultiExitChain clauses slowCont st0
    st'.faulted = false ∧
    st'.sp = st0.sp ∧
    CallEntryAligned st'.sp ∧
    (∀ r, isCalleeSaved r = true → st'.regs r = st0.regs r) ∧
    (∀ addr, st0.sp ≤ addr → st'.stack addr = st0.stack addr) := by
  induction clauses generalizing st0 with
  | nil =>
    dsimp only [evalMultiExitChain]
    have hRT := prologue_body_epilogue_roundtrip fn st0 fn.slowBody
      hNoDup hOk0 hRoom hBodySafe (hSlowOk st0 hOk0 rfl)
    dsimp only at hRT
    exact ⟨hRT.1, hRT.2.1, by rw [hRT.2.1]; exact hAlign, hRT.2.2.1, hRT.2.2.2.2.2⟩
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hClauses
    obtain ⟨hC, hRest⟩ := hClauses
    unfold clauseLegal at hC
    simp only [Bool.and_eq_true] at hC
    obtain ⟨⟨_, hRet⟩, hPure⟩ := hC
    dsimp only [evalMultiExitChain]
    have hPre := execSeq_purePrefix_preserves c.clausePrefix st0 hPure
    dsimp only at hPre
    cases hBr : evalGuardLowered c.guard (execSeq st0 c.clausePrefix).regs with
    | true =>
      simp only [↓reduceIte]
      have hRetPure := lowerBaseRet_isPurePrefix c.baseRet hRet
      have hStep := stepInstr_purePrefix_preserves (execSeq st0 c.clausePrefix) (lowerBaseRet c.baseRet) hRetPure
      dsimp only at hStep
      refine ⟨by rw [hStep.1, hPre.1, hOk0], by rw [hStep.2.1, hPre.2.1], ?_, ?_, ?_⟩
      · rw [hStep.2.1, hPre.2.1]; exact hAlign
      · intro r hr; rw [hStep.2.2.2.2 r hr, hPre.2.2.2.2 r hr]
      · intro addr _; rw [hStep.2.2.1, hPre.2.2.1]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hRec := ih (execSeq st0 c.clausePrefix) hRest
        (by rw [hPre.1]; exact hOk0)
        (by rw [hPre.2.1]; exact hAlign)
        (by rw [hPre.2.1]; exact hRoom)
        (fun s hsOk hsSp => hSlowOk s hsOk (by rw [hsSp, hPre.2.1]))
      dsimp only at hRec
      refine ⟨hRec.1, by rw [hRec.2.1, hPre.2.1], ?_, ?_, ?_⟩
      · rw [hRec.2.1, hPre.2.1]; exact hAlign
      · intro r hr; rw [hRec.2.2.2.1 r hr, hPre.2.2.2.2 r hr]
      · intro addr hAddr
        have hAddr1 : (execSeq st0 c.clausePrefix).sp ≤ addr := by rw [hPre.2.1]; exact hAddr
        rw [hRec.2.2.2.2 addr hAddr1, hPre.2.2.1]

/-! ============================================================================
    Part 5: Executable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Canonical test register file with distinct sentinel values per register. -/
def sampleRegs (argRdi : Int) : RegFile
  | .rax => 0   | .rcx => 11  | .rdx => 22  | .rbx => 42
  | .rsp => 0   | .rbp => 55  | .rsi => 66  | .rdi => argRdi
  | .r8  => 80  | .r9  => 90  | .r10 => 100 | .r11 => 110
  | .r12 => 120 | .r13 => 130 | .r14 => 140 | .r15 => 150

/-- Canonical test stack memory: caller return-address slot at `1000` holds `9999`,
    local slot below `1000` holds `7777` at `960` and `0` elsewhere. -/
def sampleStack : StackMem
  | 1000 => 9999
  | 960  => 7777
  | _    => 0

/-- Canonical Perceus RC heap: object `0` has `rc = 1`, object `1` has `rc = 3`. -/
def sampleRc : RcHeap
  | 0 => 1
  | 1 => 3
  | _ => 0

/-- Canonical `CallEntryAligned` initial state (`sp = 1000`, `1000 % 16 = 8`). -/
def sampleInitState (argRdi : Int) : MachState :=
  { regs := sampleRegs argRdi
  , sp := 1000
  , stack := sampleStack
  , rc := sampleRc
  , faulted := false }

theorem sampleInitState_entryAligned (argRdi : Int) :
    CallEntryAligned (sampleInitState argRdi).sp := by
  unfold CallEntryAligned sampleInitState; dsimp only; decide

/-- **Negative Control 1 (`neg_ctrl_unaligned_prologue_faults_nested_call`)**:
    Omitting `computeSubRsp` alignment padding when pushing 1 callee-saved GPR (`rbx`)
    plus `rbp` leaves `sp = 1000 - 16 = 984` (`984 % 16 = 8 ≠ 0`), causing a nested
    SysV AMD64 call to fault on stack alignment! -/
theorem neg_ctrl_unaligned_prologue_faults_nested_call :
    let st0 := sampleInitState 10
    let buggyPrologue : List MachInstr := [.pushReg .rbp, .pushReg .rbx, .nestedCall 123 0 0]
    ¬ ((execSeq st0 buggyPrologue).faulted = false) := by
  decide

/-- **Negative Control 2 (`neg_ctrl_missing_callee_save_clobbers_rbx`)**:
    If `slowBody` writes `rbx` without including `rbx` in `savedGprs`, `ShrinkWrapLegal`
    rejects the function (`false`), and executing the slow path corrupts caller `rbx`! -/
theorem neg_ctrl_missing_callee_save_clobbers_rbx :
    let badFn : CfgFunc :=
      { cryptosafe := false
      , hasSelfTail := false
      , entryPreds := 0
      , basePreds := 1
      , entryPrefix := []
      , guard := { argReg := .rdi, cmpImm := 0, cc := .eq, swapOperands := false, baseIsTrue := true }
      , baseRet := .constVal 1
      , savedGprs := [] -- BUG: omits .rbx even though slowBody clobbers .rbx!
      , rawSub := 0
      , slowBody := [.movImm .rbx 999, .movReg .rax .rbx] }
    let st0 := sampleInitState 5
    ShrinkWrapLegal badFn = false ∧
    ¬ ((evalShrinkWrapped badFn st0).regs .rbx = st0.regs .rbx) := by
  decide

/-- **Negative Control 3 (`neg_ctrl_impure_fastPath_clobbers_callee_saved`)**:
    If `entryPrefix` writes a callee-saved register (`r12`) before the early-exit branch,
    `ShrinkWrapLegal` rejects it (`false`), and taking the early-exit fast path returns
    with corrupted `r12`! -/
theorem neg_ctrl_impure_fastPath_clobbers_callee_saved :
    let badFn : CfgFunc :=
      { cryptosafe := false
      , hasSelfTail := false
      , entryPreds := 0
      , basePreds := 1
      , entryPrefix := [.movImm .r12 777] -- BUG: clobbers callee-saved r12 pre-prologue!
      , guard := { argReg := .rdi, cmpImm := 0, cc := .eq, swapOperands := false, baseIsTrue := true }
      , baseRet := .constVal 1
      , savedGprs := [.r12]
      , rawSub := 0
      , slowBody := [.movImm .rax 2] }
    let st0 := sampleInitState 0
    ShrinkWrapLegal badFn = false ∧
    ¬ ((evalShrinkWrapped badFn st0).regs .r12 = st0.regs .r12) := by
  decide

/-- **Negative Control 4 (`neg_ctrl_impure_fastPath_rc_leak`)**:
    If `entryPrefix` executes a Perceus `rcDup` before the early-exit branch,
    `ShrinkWrapLegal` rejects it (`false`), and taking the fast path leaks a reference
    count (`rc 0 = 2 ≠ 1`)! -/
theorem neg_ctrl_impure_fastPath_rc_leak :
    let badFn : CfgFunc :=
      { cryptosafe := false
      , hasSelfTail := false
      , entryPreds := 0
      , basePreds := 1
      , entryPrefix := [.rcDup 0] -- BUG: impure Perceus rcDup before early-exit branch!
      , guard := { argReg := .rdi, cmpImm := 0, cc := .eq, swapOperands := false, baseIsTrue := true }
      , baseRet := .constVal 1
      , savedGprs := []
      , rawSub := 0
      , slowBody := [.rcDrop 0, .movImm .rax 2] }
    let st0 := sampleInitState 0
    ShrinkWrapLegal badFn = false ∧
    ¬ ((evalShrinkWrapped badFn st0).rc 0 = st0.rc 0) := by
  decide

/-- **Negative Control 5 (`neg_ctrl_forward_pop_order_corrupts_callee_saved`)**:
    Popping saved callee-saved registers in forward order (`[rbp, rbx, r12]`) instead of
    reverse order (`[r12, rbx, rbp]`) swaps `rbp` and `r12`, violating callee-saved
    preservation! -/
theorem neg_ctrl_forward_pop_order_corrupts_callee_saved :
    let st0 := sampleInitState 7
    let saved : List Reg := [.rbp, .rbx, .r12]
    let stBad := execSeq (execSeq st0 (pushList saved)) (popList saved) -- BUG: not reversed!
    ¬ (stBad.regs .r12 = st0.regs .r12) := by
  decide

/-- **Negative Control 6 (`neg_ctrl_stack_slot_baseRet_diverges_from_standard`)**:
    If `baseRet` reads a local stack slot (`.stackSlot 0`), `baseRetLegal` and
    `ShrinkWrapLegal` reject it (`false`); executing it pre-prologue reads caller
    stack memory (`9999`) instead of the local frame slot (`7777`), diverging from
    `evalStandard`! -/
theorem neg_ctrl_stack_slot_baseRet_diverges_from_standard :
    let badFn : CfgFunc :=
      { cryptosafe := false
      , hasSelfTail := false
      , entryPreds := 0
      , basePreds := 1
      , entryPrefix := []
      , guard := { argReg := .rdi, cmpImm := 0, cc := .eq, swapOperands := false, baseIsTrue := true }
      , baseRet := .stackSlot 0 -- BUG: reads local stack slot before prologue allocates frame!
      , savedGprs := [.rbx, .r12]
      , rawSub := 16
      , slowBody := [.movImm .rax 0] }
    let st0 := sampleInitState 0
    ShrinkWrapLegal badFn = false ∧
    ¬ ((evalShrinkWrapped badFn st0).regs .rax = (evalStandard badFn st0).regs .rax) := by
  decide

/-- **Negative Control 7 (`neg_ctrl_unswapped_cond_breaks_equiv`)**:
    Lowering a swapped IR comparison `10 < arg` without applying `swapCond` (emitting
    `arg < 10` instead of `arg > 10`) disagrees with `evalGuardIR` on `arg = 20`! -/
theorem neg_ctrl_unswapped_cond_breaks_equiv :
    let g : EntryGuard :=
      { argReg := .rdi, cmpImm := 10, cc := .lt, swapOperands := true, baseIsTrue := true }
    let rf := sampleRegs 20
    ¬ (evalCond g.cc (rf g.argReg) g.cmpImm = evalGuardIR g rf) := by
  decide

/-! ============================================================================
    Part 6: Executable Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Canonical legal function with swapped guard (`10 ≥ arg`, i.e., `arg ≤ 10`),
    pure entry prefix, 2 callee-saved GPRs (`rbx`, `r12`), 16B local stack frame,
    nested alignment-checked call, local spill/reload, and balanced Perceus `rcDup`/`rcDrop`. -/
def witnessFunc : CfgFunc :=
  { cryptosafe := false
  , hasSelfTail := false
  , entryPreds := 0
  , basePreds := 1
  , entryPrefix := [.movReg .r10 .rdi, .addImm .r10 1]
  , guard := { argReg := .rdi, cmpImm := 10, cc := .ge, swapOperands := true, baseIsTrue := true }
  , baseRet := .argReg .rdi
  , savedGprs := [.rbx, .r12]
  , rawSub := 16
  , slowBody :=
      [ .movReg .rbx .rdi
      , .movImm .r12 100
      , .storeLocal 0 .rbx
      , .rcDup 0
      , .nestedCall 500 1 2
      , .rcDrop 0
      , .loadLocal .r11 0
      , .addReg .rax .r11
      , .addReg .rax .r12 ] }

/-- Positive witness 1: `witnessFunc` passes `ShrinkWrapLegal` and `computeSubRsp` pads
    `(1 + 2) * 8 + 8 + 16 = 48` (already 16-byte aligned, so `subRsp = 16`, `delta = 40`). -/
theorem witness_legal_and_frame_geom :
    ShrinkWrapLegal witnessFunc = true ∧
    computeSubRsp witnessFunc.savedGprs.length witnessFunc.rawSub = 16 ∧
    prologueFrameDelta witnessFunc.savedGprs.length witnessFunc.rawSub = 40 := by
  decide

/-- Positive witness 2: Fast path (`arg = 7 ≤ 10`) returns `7` with zero stack traffic,
    unchanged `sp = 1000`, unchanged callee-saved `rbx = 42`, `r12 = 120`, `rbp = 55`,
    unchanged Perceus `rc 0 = 1`, and exact equivalence with `evalStandard`. -/
theorem witness_fastPath_exact :
    let st0 := sampleInitState 7
    let stSw := evalShrinkWrapped witnessFunc st0
    let stStd := evalStandard witnessFunc st0
    stSw.faulted = false ∧
    stSw.regs .rax = 7 ∧
    stSw.regs .rax = stStd.regs .rax ∧
    stSw.sp = 1000 ∧
    stSw.regs .rbx = 42 ∧
    stSw.regs .r12 = 120 ∧
    stSw.regs .rbp = 55 ∧
    stSw.rc 0 = 1 := by
  decide

/-- Positive witness 3: Slow path (`arg = 20 > 10`) executes the delayed 16-byte-aligned
    prologue (`sp = 960`, `960 % 16 = 0`), passes the alignment-checked `nestedCall`,
    balances `rcDup 0` / `rcDrop 0`, computes `500 + 20 + 100 = 620`, restores `sp = 1000`,
    and restores all callee-saved registers (`rbx = 42`, `r12 = 120`, `rbp = 55`)! -/
theorem witness_slowPath_exact :
    let st0 := sampleInitState 20
    let stSw := evalShrinkWrapped witnessFunc st0
    let stStd := evalStandard witnessFunc st0
    stSw.faulted = false ∧
    stSw.regs .rax = 620 ∧
    stSw.regs .rax = stStd.regs .rax ∧
    stSw.sp = 1000 ∧
    stSw.regs .rbx = 42 ∧
    stSw.regs .r12 = 120 ∧
    stSw.regs .rbp = 55 ∧
    stSw.stack 1000 = 9999 ∧
    stSw.rc 0 = 1 := by
  decide

/-- Positive witness 4: Odd-count callee-saved list (`savedGprs = [.rbx]`, 1 GPR + `rbp` +
    retaddr = 24B) receives automatic `+8B` alignment padding (`computeSubRsp 1 0 = 8`),
    so `nestedCall` inside the slow path succeeds without alignment fault! -/
theorem witness_odd_saved_gprs_padded_align16 :
    let oddFn : CfgFunc :=
      { cryptosafe := false
      , hasSelfTail := false
      , entryPreds := 0
      , basePreds := 1
      , entryPrefix := []
      , guard := { argReg := .rdi, cmpImm := 0, cc := .le, swapOperands := false, baseIsTrue := true }
      , baseRet := .constVal 0
      , savedGprs := [.rbx]
      , rawSub := 0
      , slowBody := [.movReg .rbx .rdi, .nestedCall 300 7 8, .addReg .rax .rbx] }
    let st0 := sampleInitState 15
    let stSw := evalShrinkWrapped oddFn st0
    ShrinkWrapLegal oddFn = true ∧
    computeSubRsp 1 0 = 8 ∧
    stSw.faulted = false ∧
    stSw.regs .rax = 315 ∧
    stSw.sp = 1000 ∧
    stSw.regs .rbx = 42 := by
  decide

/-- Positive witness 5: Multi-exit 2-clause early-return chain (`arg == 0 → 0`, `arg == 1 → 1`,
    else slow path with `rbx`/`r12` save/restore and nested call). -/
theorem witness_multiExit_two_clauses :
    let clauses : List EarlyExitClause :=
      [ { clausePrefix := []
        , guard := { argReg := .rdi, cmpImm := 0, cc := .eq, swapOperands := false, baseIsTrue := true }
        , baseRet := .constVal 0 }
      , { clausePrefix := []
        , guard := { argReg := .rdi, cmpImm := 1, cc := .eq, swapOperands := false, baseIsTrue := true }
        , baseRet := .constVal 1 } ]
    let slowCont := fun s =>
      execSeq (execSeq (execSeq s (buildPrologue witnessFunc)) witnessFunc.slowBody)
        (buildEpilogue witnessFunc)
    let r0 := evalMultiExitChain clauses slowCont (sampleInitState 0)
    let r1 := evalMultiExitChain clauses slowCont (sampleInitState 1)
    let r2 := evalMultiExitChain clauses slowCont (sampleInitState 20)
    clauses.all clauseLegal = true ∧
    r0.regs .rax = 0 ∧ r0.sp = 1000 ∧ r0.regs .rbx = 42 ∧
    r1.regs .rax = 1 ∧ r1.sp = 1000 ∧ r1.regs .r12 = 120 ∧
    r2.regs .rax = 620 ∧ r2.sp = 1000 ∧ r2.regs .rbx = 42 ∧ r2.regs .r12 = 120 := by
  decide

end ZedVerify.ShrinkWrapPrologueSound

/-! ### Zero-Trust Kernel Axiom Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.prologue_establishes_body_aligned16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.prologue_establishes_body_aligned16

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.push_pop_list_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.push_pop_list_roundtrip

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.execSeq_rc_balanced_pair' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.execSeq_rc_balanced_pair

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.evalGuard_lowered_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.evalGuard_lowered_equiv

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_fastPath_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_fastPath_sound

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_slowPath_body_aligned16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_slowPath_body_aligned16

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_slowPath_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_slowPath_sound

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_all_paths_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_all_paths_sound

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_fastPath_zero_stack_traffic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.shrinkWrap_fastPath_zero_stack_traffic

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.multiExit_shrinkWrap_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.multiExit_shrinkWrap_sound

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.neg_ctrl_unaligned_prologue_faults_nested_call' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.neg_ctrl_unaligned_prologue_faults_nested_call

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.neg_ctrl_missing_callee_save_clobbers_rbx' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.neg_ctrl_missing_callee_save_clobbers_rbx

/--
info: 'ZedVerify.ShrinkWrapPrologueSound.neg_ctrl_impure_fastPath_rc_leak' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapPrologueSound.neg_ctrl_impure_fastPath_rc_leak
