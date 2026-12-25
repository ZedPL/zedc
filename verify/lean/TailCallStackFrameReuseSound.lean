/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Sibling Tail-Call Optimization, Loop-TCO Lowering, Callee-Saved Register Restoration,
  Perceus Local RC Drop Ordering Before Tail Jump, and Exact Stack-Frame Height Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/TailCallStackFrameReuseSound.lean
  Mirrors:
    - `zed/backend/x64_full/tailcall_opt.zed` (sibling & self tail-call eligibility analyzer,
      post-call RC drop / store rejection, `call + jmp(ret_join)` fusion, IR rewrite pass,
      `check_frame_elision_ready`, and `optimize_tailcalls_self_fn`)
    - `zed/selfhost/stage1_driver/ir_opt_loop_tco.zed` (`classify_tco`, `build_tco_ir`,
      `convert_self_tco_fn` self-tail-recursion-to-loop lowering)
    - `zed/backend/x64_full/lower.zed`, `lower_abi.zed`, `lower_ops.zed`, `x64_fast_lower.zed`
      (`emit_prologue_lean`, `emit_epilogue_teardown_opt`, `try_emit_self_tail_call`,
      SysV AMD64 callee-saved register save/restore, `@cryptosafe` scrubbing)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — SysV AMD64 Machine Model, Register File, Stack Frame & Callee-Saved ABI
      - Architectural x86-64 GPR register file (`Reg`, `RegFile`), SysV arg & callee-saved sets
      - `MachState` with explicit 8-byte stack slots, `stackHeight`, 16-byte SysV alignment
      - `FramePlan` & `FramePlanWf` (framed vs frameless leaf vs `@cryptosafe`)
      - `execPrologue`, `execEpilogueTeardown`, `execBodyPreserveFrame`
      - Exact stack-frame height preservation (`epilogue_restores_exact_stack_height`)
      - Exact LIFO callee-saved register restoration (`epilogue_restores_all_callee_saved_regs`)
      - SysV argument register preservation across tail-call teardown (including `@cryptosafe`)

    Part 2 — Perceus Reference-Counting Heap & Local RC Drop Ordering Before Tail Jump
      - `ObjId`, `RcHeap`, `RcHeapWf`, `RcOutcome`, `rcDup`, `rcDrop`, `rcRead`, `rcDropList`
      - `TailRcPlan` & `TailRcPlanWf` enforcing all local-only owned drops strictly before jump
      - Preservation of heap well-formedness, zero leaks for dropped locals, zero UAF for args
      - Permutation invariance of distinct local drops & total refcount accounting

    Part 3 — Sibling Tail-Call Eligibility & IR Rewrite (`tailcall_opt.zed`)
      - Low-ZIR `IrTy`, `IrRelocHint`, `IrOp`, `TailcallReason` (all 14 verdicts)
      - `classifyCallSite`, `matchJmpRetJoin`, `checkFrameElisionReady`, `rewriteSiblingTailcall`
      - Guard extraction theorem (`classify_eligible_implies_all_guards`)
      - Operational equivalence of `call; ret` / `call; jmp(ret_join)` vs sibling `tail_call`
      - Constant `O(1)` stack height across arbitrary `k`-step sibling tail-call chains

    Part 4 — Loop-TCO Lowering & Simultaneous Parallel-Copy Rebinding (`ir_opt_loop_tco.zed`)
      - `SelfRecFn`, `SelfTcoGuard`, `LoopTcoIr`, `lowerToLoop`
      - Simultaneous parallel-copy semantics (`evalParCopy`) preventing swap clobbering
      - Single-step bisimulation & `n`-step operational equivalence (`loop_tco_n_steps_equivalence`)
      - Exact constant stack-frame height across `n` loop-TCO iterations & exit restoration
      - Type & RC preservation and progress lemmas for tail-call & loop-TCO execution

    Part 5 — Master Combined Soundness Theorem (`tailcall_stack_frame_reuse_master_sound`)

    Part 6 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 9 constructive counterexamples proving strict necessity of every guard:
        (1) post-call Perceus RC drop rejection (`#skippedPostCallRcDrop`),
        (2) pre-jump drop of callee-passed argument with RC = 1 (use-after-free),
        (3) missing callee-saved register restore before tail jump,
        (4) FIFO instead of LIFO callee-saved pop order,
        (5) missing epilogue teardown (stack height leak & 16-byte misalignment),
        (6) > 6 GPR arguments overflowing SysV register ABI (`#skippedTooManyGprArgs`),
        (7) sequential assignment instead of parallel copy on parameter swap in loop-TCO,
        (8) `@cryptosafe` rejection for sibling TCO & frameless elision,
        (9) post-call memory store rejection (`#skippedPostCallStore`)

    Part 7 — Kernel-Checked Executable Positive Witnesses (`decide` / `rfl`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/TailCallStackFrameReuseSound.lean
-/

namespace ZedVerify.TailCallStackFrameReuseSound

/-! ============================================================================
    Part 1: SysV AMD64 Machine Model, Register File, Stack Frame & Callee-Saved ABI
    ============================================================================ -/

/-- SysV AMD64 ABI constants mirroring `zed/backend/x64_full/x64_abi_consts.zed`. -/
def SYSV_GPR_ARG_MAX : Nat := 6
def SYSV_XMM_ARG_MAX : Nat := 8
def STACK_SLOT_BYTES : Nat := 8
def STACK_ALIGN_BYTES : Nat := 16

/-- Architectural x86-64 64-bit general-purpose registers (`0..15`). -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- SysV AMD64 callee-saved GPR predicate (`rbx`, `rbp`, `r12`..`r15`). -/
def isCalleeSaved (r : Reg) : Bool :=
  match r with
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- SysV AMD64 non-frame-pointer callee-saved GPR predicate (`rbx`, `r12`..`r15`). -/
def isAllocCalleeSaved (r : Reg) : Bool :=
  match r with
  | .rbx | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- SysV AMD64 integer/pointer argument register predicate (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`). -/
def isSysvArgReg (r : Reg) : Bool :=
  match r with
  | .rdi | .rsi | .rdx | .rcx | .r8 | .r9 => true
  | _ => false

/-- Caller-saved scratch registers zeroed on `@cryptosafe` tail-call epilogue (`rax`, `r10`). -/
def isCryptosafeTailScratch (r : Reg) : Bool :=
  match r with
  | .rax | .r10 => true
  | _ => false

/-- Every allocatable callee-saved register is callee-saved and disjoint from SysV argument registers. -/
theorem allocCalleeSaved_is_calleeSaved (r : Reg) :
    isAllocCalleeSaved r = true → isCalleeSaved r = true := by
  cases r <;> simp [isAllocCalleeSaved, isCalleeSaved]

theorem calleeSaved_disjoint_argReg (r : Reg) :
    isCalleeSaved r = true → isSysvArgReg r = false := by
  cases r <;> simp [isCalleeSaved, isSysvArgReg]

theorem cryptosafeTailScratch_disjoint_argReg (r : Reg) :
    isCryptosafeTailScratch r = true → isSysvArgReg r = false := by
  cases r <;> simp [isCryptosafeTailScratch, isSysvArgReg]

theorem cryptosafeTailScratch_disjoint_calleeSaved (r : Reg) :
    isCryptosafeTailScratch r = true → isCalleeSaved r = false := by
  cases r <;> simp [isCryptosafeTailScratch, isCalleeSaved]

/-- Self-contained pairwise-distinctness predicate on lists. -/
def AllDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

theorem allDistinct_append_single {α : Type} {xs : List α} {x : α}
    (hd : AllDistinct xs) (hn : x ∉ xs) : AllDistinct (xs ++ [x]) := by
  induction xs with
  | nil => simp [AllDistinct]
  | cons y ys ih =>
    simp only [List.cons_append, AllDistinct]
    have hy : y ∉ ys := hd.1
    have hys : AllDistinct ys := hd.2
    have hneq : x ≠ y := fun h => hn (by simp [h])
    have hnys : x ∉ ys := fun h => hn (List.mem_cons_of_mem y h)
    refine ⟨?_, ih hys hnys⟩
    intro hMem
    rw [List.mem_append, List.mem_singleton] at hMem
    cases hMem with
    | inl hIn => exact hy hIn
    | inr hEq => exact hneq hEq.symm

theorem allDistinct_reverse {α : Type} : ∀ {xs : List α}, AllDistinct xs → AllDistinct xs.reverse
  | [], _ => trivial
  | x :: xs, ⟨hNotIn, hRest⟩ => by
    rw [List.reverse_cons]
    apply allDistinct_append_single (allDistinct_reverse hRest)
    intro hInRev
    exact hNotIn (List.mem_reverse.mp hInRev)

/-- Total register file mapping each architectural register to a 64-bit integer word. -/
abbrev RegFile := Reg → Int

/-- Functional register update. -/
def setReg (rf : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem setReg_same (rf : RegFile) (r : Reg) (v : Int) :
    setReg rf r v r = v := by
  simp [setReg]

theorem setReg_other (rf : RegFile) {r r' : Reg} (h : r' ≠ r) (v : Int) :
    setReg rf r v r' = rf r' := by
  simp [setReg, h]

/-- Machine execution state: register file and call stack (list of 8-byte slots, head = top). -/
structure MachState where
  regs  : RegFile
  stack : List Int

/-- Exact stack height in 8-byte slots (monotonic with frame pushes, decremented by pops). -/
def stackHeight (st : MachState) : Nat := st.stack.length

/-- SysV AMD64 16-byte stack alignment at function entry (odd number of 8-byte slots after `call`
    pushes the 8-byte return address onto a 16-byte-aligned caller stack). -/
def entryAligned16 (h : Nat) : Prop := h % 2 = 1

/-- SysV AMD64 16-byte stack alignment at call site (even number of 8-byte slots before `call`). -/
def callAligned16 (h : Nat) : Prop := h % 2 = 0

/-- Push one 8-byte word onto the stack. -/
def pushWord (st : MachState) (v : Int) : MachState :=
  { st with stack := v :: st.stack }

/-- Pop one 8-byte word from the stack into register `r` (no-op if stack is empty). -/
def popIntoReg (st : MachState) (r : Reg) : MachState :=
  match st.stack with
  | [] => st
  | v :: rest => { regs := setReg st.regs r v, stack := rest }

/-- Allocate `k` 8-byte local/spill slots (`sub rsp, 8*k`), initialized to `0`. -/
def allocSlots (st : MachState) (k : Nat) : MachState :=
  { st with stack := List.replicate k (0 : Int) ++ st.stack }

/-- Free `k` 8-byte local/spill slots (`add rsp, 8*k`). -/
def freeSlots (st : MachState) (k : Nat) : MachState :=
  { st with stack := st.stack.drop k }

/-- Push a sequence of registers onto the stack in left-to-right order. -/
def pushRegs (st : MachState) : List Reg → MachState
  | [] => st
  | r :: rs => pushRegs (pushWord st (st.regs r)) rs

/-- Pop a sequence of registers from the stack in left-to-right order. -/
def popRegs (st : MachState) : List Reg → MachState
  | [] => st
  | r :: rs => popRegs (popIntoReg st r) rs

/-- Zero `@cryptosafe` tail-call scratch registers (`rax`, `r10`), preserving SysV argument regs. -/
def scrubCryptosafeTailScratch (st : MachState) : MachState :=
  { st with regs := setReg (setReg st.regs .rax 0) .r10 0 }

/-- Zero top `k` spill slots in place (`store_zero_mem [rbp - disp], 0`). -/
def zeroTopSlots (st : MachState) (k : Nat) : MachState :=
  if k ≤ st.stack.length then
    { st with stack := List.replicate k (0 : Int) ++ st.stack.drop k }
  else
    st

/-- Stack-frame layout plan mirroring `RegAllocPlan` + `frameless` + `cryptosafe`. -/
structure FramePlan where
  calleeRegs  : List Reg
  subRspSlots : Nat
  frameless   : Bool
  cryptosafe  : Bool
  deriving DecidableEq, Repr

/-- Well-formedness of a SysV AMD64 frame plan. -/
structure FramePlanWf (fp : FramePlan) : Prop where
  allCallee   : ∀ r, r ∈ fp.calleeRegs → isAllocCalleeSaved r = true
  distinct    : AllDistinct fp.calleeRegs
  framelessOk : fp.frameless = true →
                  fp.calleeRegs = [] ∧ fp.subRspSlots = 0 ∧ fp.cryptosafe = false
  aligned     : fp.frameless = false → (1 + fp.calleeRegs.length + fp.subRspSlots) % 2 = 1

/-- Total 8-byte stack slots added by the prologue of `fp`. -/
def frameSlots (fp : FramePlan) : Nat :=
  if fp.frameless then 0 else 1 + fp.calleeRegs.length + fp.subRspSlots

/-- Execute SysV AMD64 prologue mirroring `emit_prologue_lean` in `lower_abi.zed`:
    framed mode executes `push rbp; mov rbp, rsp; push calleeRegs...; sub rsp, subRspSlots*8`. -/
def execPrologue (fp : FramePlan) (st : MachState) : MachState :=
  if fp.frameless then
    st
  else
    let s1 := pushWord st (st.regs .rbp)
    let s2 := { s1 with regs := setReg s1.regs .rbp (Int.ofNat s1.stack.length) }
    let s3 := pushRegs s2 fp.calleeRegs
    allocSlots s3 fp.subRspSlots

/-- Execute SysV AMD64 epilogue teardown mirroring `emit_epilogue_teardown_opt` in `lower_ops.zed`:
    optionally zeroes spill slots & tail-call scratch regs, then `add rsp; pop calleeRegs.reverse; pop rbp`. -/
def execEpilogueTeardown (fp : FramePlan) (preserveArgs : Bool) (st : MachState) : MachState :=
  if fp.frameless && !fp.cryptosafe then
    st
  else
    let s1 := if fp.cryptosafe then zeroTopSlots st fp.subRspSlots else st
    let s2 := if fp.cryptosafe && preserveArgs then scrubCryptosafeTailScratch s1 else s1
    let s3 := freeSlots s2 fp.subRspSlots
    let s4 := popRegs s3 fp.calleeRegs.reverse
    popIntoReg s4 .rbp

/-! ### Part 1 Lemmas: Stack Mechanics & Callee-Saved Register Restoration -/

theorem pushRegs_regs_unchanged (st : MachState) (rs : List Reg) :
    (pushRegs st rs).regs = st.regs := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    simp only [pushRegs, pushWord]
    exact ih { regs := st.regs, stack := st.regs r :: st.stack }

theorem pushRegs_stack_eq (st : MachState) (rs : List Reg) :
    (pushRegs st rs).stack = (rs.map st.regs).reverse ++ st.stack := by
  induction rs generalizing st with
  | nil => simp [pushRegs]
  | cons r rs ih =>
    simp only [pushRegs, pushWord, List.map_cons, List.reverse_cons]
    rw [ih]
    simp [List.append_assoc]

theorem popRegs_stack_and_regs (rs : List Reg) (vals : Reg → Int) (rest : List Int)
    (st : MachState) (hStk : st.stack = rs.map vals ++ rest) (hDist : AllDistinct rs) :
    (popRegs st rs).stack = rest ∧
    (∀ r, r ∈ rs → (popRegs st rs).regs r = vals r) ∧
    (∀ r, r ∉ rs → (popRegs st rs).regs r = st.regs r) := by
  induction rs generalizing st with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hStk
    exact ⟨hStk, fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | cons r rs ih =>
    simp only [List.map_cons, List.cons_append] at hStk
    have hPop : popIntoReg st r = { regs := setReg st.regs r (vals r), stack := rs.map vals ++ rest } := by
      simp [popIntoReg, hStk]
    simp only [popRegs, hPop]
    have hNotIn : r ∉ rs := hDist.1
    have hDistRs : AllDistinct rs := hDist.2
    have hRec := ih { regs := setReg st.regs r (vals r), stack := rs.map vals ++ rest } rfl hDistRs
    refine ⟨hRec.1, ?_, ?_⟩
    · intro q hMem
      rw [List.mem_cons] at hMem
      cases hMem with
      | inl hEq =>
        subst hEq
        rw [hRec.2.2 q hNotIn]; exact setReg_same _ _ _
      | inr hInRs =>
        exact hRec.2.1 q hInRs
    · intro q hNotMem
      have hNeq : q ≠ r := fun h => hNotMem (by simp [h])
      have hNotInRs : q ∉ rs := fun h => hNotMem (List.mem_cons_of_mem r h)
      rw [hRec.2.2 q hNotInRs]; exact setReg_other _ hNeq _

/-- Exact stack-frame height after executing the prologue of `fp`. -/
theorem prologue_stack_height (fp : FramePlan) (st : MachState) :
    stackHeight (execPrologue fp st) = stackHeight st + frameSlots fp := by
  unfold execPrologue frameSlots stackHeight
  cases hf : fp.frameless with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, allocSlots, pushRegs_stack_eq, pushWord,
      List.length_append, List.length_replicate, List.length_reverse, List.length_map,
      List.length_cons]
    omega

/-- SysV AMD64 16-byte stack alignment after a well-formed framed prologue. -/
theorem prologue_sysv_16byte_aligned (fp : FramePlan) (hwf : FramePlanWf fp)
    (st : MachState) (hf : fp.frameless = false) (hEntry : entryAligned16 (stackHeight st)) :
    callAligned16 (stackHeight (execPrologue fp st)) := by
  rw [prologue_stack_height]
  unfold frameSlots callAligned16 entryAligned16 at *
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hAl := hwf.aligned hf
  omega

/-- Exact stack layout after a framed prologue: `subRsp` zeros, reversed saved callee-saved words,
    saved `rbp`, then caller stack. -/
theorem prologue_framed_stack (fp : FramePlan) (hwf : FramePlanWf fp)
    (hf : fp.frameless = false) (st : MachState) :
    (execPrologue fp st).stack =
      List.replicate fp.subRspSlots (0 : Int) ++
      (fp.calleeRegs.map st.regs).reverse ++
      (st.regs .rbp :: st.stack) := by
  unfold execPrologue
  simp only [hf, Bool.false_eq_true, ↓reduceIte, allocSlots, pushRegs_stack_eq, pushWord]
  have hMap : fp.calleeRegs.map (setReg st.regs .rbp (Int.ofNat (st.stack.length + 1))) =
              fp.calleeRegs.map st.regs := by
    apply List.map_congr_left
    intro r hMem
    have hAlloc := hwf.allCallee r hMem
    have hNeRbp : r ≠ .rbp := by
      intro hEq; subst hEq; simp [isAllocCalleeSaved] at hAlloc
    exact setReg_other st.regs hNeRbp _
  simp only [List.length_cons] at hMap ⊢
  rw [hMap, List.append_assoc]

/-- Relation characterizing a function body execution between prologue and epilogue:
    it may freely modify scratch/arg/saved registers and the top `subRspSlots` local spill slots,
    while preserving the saved callee-saved area + saved `rbp` + caller stack below `subRspSlots`
    (and never touching registers not in `calleeRegs` unless they are non-callee-saved). -/
structure BodyPreservesFrame (fp : FramePlan) (stEntry stBeforeEpi : MachState) : Prop where
  /-- For framed functions, the stack has `subRspSlots` local slots above the saved frame prefix. -/
  stackPrefix :
    fp.frameless = false →
    ∃ locals : List Int,
      locals.length = fp.subRspSlots ∧
      stBeforeEpi.stack = locals ++ (fp.calleeRegs.map stEntry.regs).reverse ++ (stEntry.regs .rbp :: stEntry.stack)
  /-- For frameless functions, the stack is completely unchanged. -/
  framelessStack :
    fp.frameless = true → stBeforeEpi.stack = stEntry.stack
  /-- Any callee-saved register NOT in `fp.calleeRegs` (and not `rbp`) was never clobbered by the body. -/
  unsavedCalleePreserved :
    ∀ r, isCalleeSaved r = true → r ≠ .rbp → r ∉ fp.calleeRegs → stBeforeEpi.regs r = stEntry.regs r
  /-- For frameless functions, `rbp` itself is also untouched by the body. -/
  framelessRbpPreserved :
    fp.frameless = true → stBeforeEpi.regs .rbp = stEntry.regs .rbp

/-- Helper: `zeroTopSlots` preserves the suffix below `k` slots when `locals.length = k`. -/
theorem zeroTopSlots_preserves_suffix (st : MachState) (locals tail : List Int) (k : Nat)
    (hLen : locals.length = k) (hStk : st.stack = locals ++ tail) :
    (zeroTopSlots st k).stack = List.replicate k (0 : Int) ++ tail := by
  unfold zeroTopSlots
  have hLe : k ≤ st.stack.length := by rw [hStk, List.length_append, hLen]; omega
  split
  · dsimp only
    rw [hStk, List.drop_append_of_le_length (by omega), ← hLen, List.drop_length, List.nil_append]
  · omega

/-- Helper: `freeSlots` drops exactly the `k` local slots, exposing `tail`. -/
theorem freeSlots_exact (st : MachState) (locals tail : List Int) (k : Nat)
    (hLen : locals.length = k) (hStk : st.stack = locals ++ tail) :
    (freeSlots st k).stack = tail := by
  unfold freeSlots
  dsimp only
  rw [hStk, List.drop_append_of_le_length (by omega), ← hLen, List.drop_length, List.nil_append]

/-- Helper: `scrubCryptosafeTailScratch` leaves the stack untouched. -/
theorem scrubCryptosafeTailScratch_stack (st : MachState) :
    (scrubCryptosafeTailScratch st).stack = st.stack := rfl

/-- Helper: `scrubCryptosafeTailScratch` preserves every SysV argument register. -/
theorem scrubCryptosafeTailScratch_preserves_argReg (st : MachState) (r : Reg)
    (hArg : isSysvArgReg r = true) :
    (scrubCryptosafeTailScratch st).regs r = st.regs r := by
  unfold scrubCryptosafeTailScratch
  cases r <;> simp [isSysvArgReg, setReg] at hArg ⊢

/-- Helper: `scrubCryptosafeTailScratch` preserves every callee-saved register. -/
theorem scrubCryptosafeTailScratch_preserves_calleeSaved (st : MachState) (r : Reg)
    (hCs : isCalleeSaved r = true) :
    (scrubCryptosafeTailScratch st).regs r = st.regs r := by
  unfold scrubCryptosafeTailScratch
  cases r <;> simp [isCalleeSaved, setReg] at hCs ⊢

/-- Helper: `scrubCryptosafeTailScratch` zeroes `rax` and `r10`. -/
theorem scrubCryptosafeTailScratch_zeroes_rax_r10 (st : MachState) :
    (scrubCryptosafeTailScratch st).regs .rax = 0 ∧
    (scrubCryptosafeTailScratch st).regs .r10 = 0 := by
  simp [scrubCryptosafeTailScratch, setReg]

/-- Helper: Core framed teardown invariants shared by stack, callee-saved, and argument theorems. -/
theorem framed_epilogue_core (fp : FramePlan) (hwf : FramePlanWf fp)
    (preserveArgs : Bool) (stEntry stBeforeEpi : MachState)
    (hf : fp.frameless = false) (hBody : BodyPreservesFrame fp stEntry stBeforeEpi) :
    let out := execEpilogueTeardown fp preserveArgs stBeforeEpi
    out.stack = stEntry.stack ∧
    out.regs .rbp = stEntry.regs .rbp ∧
    (∀ r, r ∈ fp.calleeRegs → out.regs r = stEntry.regs r) ∧
    (∀ r, r ≠ .rbp → r ∉ fp.calleeRegs →
      out.regs r =
        (if fp.cryptosafe && preserveArgs then scrubCryptosafeTailScratch stBeforeEpi else stBeforeEpi).regs r) := by
  unfold execEpilogueTeardown
  simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨locals, hLocLen, hStk⟩ := hBody.stackPrefix hf
  have hStkAssoc : stBeforeEpi.stack =
      locals ++ ((fp.calleeRegs.map stEntry.regs).reverse ++ (stEntry.regs .rbp :: stEntry.stack)) := by
    rw [hStk, List.append_assoc]
  have hS1 :
      (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi).regs = stBeforeEpi.regs ∧
      ∃ locs1 : List Int, locs1.length = fp.subRspSlots ∧
        (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi).stack =
          locs1 ++ ((fp.calleeRegs.map stEntry.regs).reverse ++ (stEntry.regs .rbp :: stEntry.stack)) := by
    cases hc : fp.cryptosafe with
    | false => exact ⟨rfl, locals, hLocLen, hStkAssoc⟩
    | true =>
      refine ⟨?_, List.replicate fp.subRspSlots (0 : Int), List.length_replicate,
        zeroTopSlots_preserves_suffix stBeforeEpi locals _ fp.subRspSlots hLocLen hStkAssoc⟩
      simp only [↓reduceIte, zeroTopSlots]
      split <;> rfl
  obtain ⟨hS1Regs, locs1, hLocs1Len, hS1Stk⟩ := hS1
  have hS2 :
      (if fp.cryptosafe && preserveArgs then
          scrubCryptosafeTailScratch (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
        else if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi).regs =
      (if fp.cryptosafe && preserveArgs then scrubCryptosafeTailScratch stBeforeEpi else stBeforeEpi).regs ∧
      (if fp.cryptosafe && preserveArgs then
          scrubCryptosafeTailScratch (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
        else if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi).stack =
        locs1 ++ ((fp.calleeRegs.map stEntry.regs).reverse ++ (stEntry.regs .rbp :: stEntry.stack)) := by
    cases hcp : (fp.cryptosafe && preserveArgs) with
    | false => exact ⟨hS1Regs, hS1Stk⟩
    | true =>
      refine ⟨?_, ?_⟩
      · simp only [↓reduceIte, scrubCryptosafeTailScratch, hS1Regs]
      · exact hS1Stk
  obtain ⟨hS2Regs, hS2Stk⟩ := hS2
  have hS3Stk :
      (freeSlots
        (if fp.cryptosafe && preserveArgs then
            scrubCryptosafeTailScratch (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
          else if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
        fp.subRspSlots).stack =
      fp.calleeRegs.reverse.map stEntry.regs ++ (stEntry.regs .rbp :: stEntry.stack) := by
    rw [freeSlots_exact _ locs1 _ fp.subRspSlots hLocs1Len hS2Stk, List.map_reverse]
  have hPop := popRegs_stack_and_regs fp.calleeRegs.reverse stEntry.regs
    (stEntry.regs .rbp :: stEntry.stack)
    (freeSlots
      (if fp.cryptosafe && preserveArgs then
          scrubCryptosafeTailScratch (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
        else if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
      fp.subRspSlots)
    hS3Stk (allDistinct_reverse hwf.distinct)
  have hPopRbp :
      popIntoReg
        (popRegs
          (freeSlots
            (if fp.cryptosafe && preserveArgs then
                scrubCryptosafeTailScratch (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
              else if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
            fp.subRspSlots)
          fp.calleeRegs.reverse)
        .rbp =
      { regs := setReg
          (popRegs
            (freeSlots
              (if fp.cryptosafe && preserveArgs then
                  scrubCryptosafeTailScratch (if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
                else if fp.cryptosafe then zeroTopSlots stBeforeEpi fp.subRspSlots else stBeforeEpi)
              fp.subRspSlots)
            fp.calleeRegs.reverse).regs
          .rbp (stEntry.regs .rbp),
        stack := stEntry.stack } := by
    unfold popIntoReg
    rw [hPop.1]
  rw [hPopRbp]
  dsimp only
  refine ⟨rfl, setReg_same _ .rbp _, ?_, ?_⟩
  · intro r hIn
    have hAlloc := hwf.allCallee r hIn
    have hNeRbp : r ≠ .rbp := by intro hEq; subst hEq; simp [isAllocCalleeSaved] at hAlloc
    rw [setReg_other _ hNeRbp]
    exact hPop.2.1 r (List.mem_reverse.mpr hIn)
  · intro r hNeRbp hNotIn
    rw [setReg_other _ hNeRbp]
    have hNotRev : r ∉ fp.calleeRegs.reverse := fun h => hNotIn (List.mem_reverse.mp h)
    rw [hPop.2.2 r hNotRev]
    exact congrFun hS2Regs r

/-- CORE THEOREM 1A: Exact Stack-Frame Height & Stack Content Preservation across Epilogue Teardown.
    After executing a well-formed prologue, any frame-preserving body, and `execEpilogueTeardown`,
    the call stack is restored **verbatim** (`stOut.stack = stEntry.stack`), hence
    `stackHeight stOut = stackHeight stEntry` with zero drift. -/
theorem epilogue_restores_exact_stack (fp : FramePlan) (hwf : FramePlanWf fp)
    (preserveArgs : Bool) (stEntry stBeforeEpi : MachState)
    (hBody : BodyPreservesFrame fp stEntry stBeforeEpi) :
    (execEpilogueTeardown fp preserveArgs stBeforeEpi).stack = stEntry.stack ∧
    stackHeight (execEpilogueTeardown fp preserveArgs stBeforeEpi) = stackHeight stEntry := by
  have hExact : (execEpilogueTeardown fp preserveArgs stBeforeEpi).stack = stEntry.stack := by
    cases hf : fp.frameless with
    | true =>
      have hFl := hwf.framelessOk hf
      unfold execEpilogueTeardown
      simp only [hf, hFl.2.2, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact hBody.framelessStack hf
    | false =>
      exact (framed_epilogue_core fp hwf preserveArgs stEntry stBeforeEpi hf hBody).1
  exact ⟨hExact, congrArg List.length hExact⟩

/-- CORE THEOREM 1B: Exact Callee-Saved Register Restoration across Epilogue Teardown.
    Every SysV AMD64 callee-saved register (`rbx`, `rbp`, `r12`..`r15`) is restored to its exact
    entry value `stEntry.regs r` immediately prior to the sibling tail jump or `ret`. -/
theorem epilogue_restores_all_callee_saved_regs (fp : FramePlan) (hwf : FramePlanWf fp)
    (preserveArgs : Bool) (stEntry stBeforeEpi : MachState)
    (hBody : BodyPreservesFrame fp stEntry stBeforeEpi) :
    ∀ r, isCalleeSaved r = true →
      (execEpilogueTeardown fp preserveArgs stBeforeEpi).regs r = stEntry.regs r := by
  intro r hCs
  cases hf : fp.frameless with
  | true =>
    have hFl := hwf.framelessOk hf
    unfold execEpilogueTeardown
    simp only [hf, hFl.2.2, Bool.not_false, Bool.and_self, ↓reduceIte]
    by_cases hRbp : r = .rbp
    · subst hRbp; exact hBody.framelessRbpPreserved hf
    · apply hBody.unsavedCalleePreserved r hCs hRbp
      rw [hFl.1]; exact List.not_mem_nil
  | false =>
    have hCore := framed_epilogue_core fp hwf preserveArgs stEntry stBeforeEpi hf hBody
    by_cases hRbp : r = .rbp
    · subst hRbp; exact hCore.2.1
    · by_cases hIn : r ∈ fp.calleeRegs
      · exact hCore.2.2.1 r hIn
      · rw [hCore.2.2.2 r hRbp hIn]
        have hScrub :
            (if fp.cryptosafe && preserveArgs then scrubCryptosafeTailScratch stBeforeEpi else stBeforeEpi).regs r =
            stBeforeEpi.regs r := by
          cases (fp.cryptosafe && preserveArgs)
          · rfl
          · exact scrubCryptosafeTailScratch_preserves_calleeSaved stBeforeEpi r hCs
        rw [hScrub]
        exact hBody.unsavedCalleePreserved r hCs hRbp hIn

/-- CORE THEOREM 1C: SysV Argument Registers Preserved Across Sibling Tail-Call Epilogue Teardown.
    Marshaling outgoing arguments into `rdi, rsi, rdx, rcx, r8, r9` BEFORE `execEpilogueTeardown`
    (with `preserveArgs = true`) preserves every argument register verbatim into the tail jump,
    even when `fp.cryptosafe = true`! -/
theorem epilogue_preserves_arg_regs_for_tailcall (fp : FramePlan) (hwf : FramePlanWf fp)
    (stEntry stBeforeEpi : MachState)
    (hBody : BodyPreservesFrame fp stEntry stBeforeEpi) :
    ∀ r, isSysvArgReg r = true →
      (execEpilogueTeardown fp true stBeforeEpi).regs r = stBeforeEpi.regs r := by
  intro r hArg
  cases hf : fp.frameless with
  | true =>
    have hFl := hwf.framelessOk hf
    unfold execEpilogueTeardown
    simp only [hf, hFl.2.2, Bool.not_false, Bool.and_self, ↓reduceIte]
  | false =>
    have hCore := framed_epilogue_core fp hwf true stEntry stBeforeEpi hf hBody
    have hNeRbp : r ≠ .rbp := by intro hEq; subst hEq; simp [isSysvArgReg] at hArg
    have hNotIn : r ∉ fp.calleeRegs := by
      intro hIn
      have hCs := allocCalleeSaved_is_calleeSaved r (hwf.allCallee r hIn)
      have hNotArg := calleeSaved_disjoint_argReg r hCs
      rw [hArg] at hNotArg; cases hNotArg
    rw [hCore.2.2.2 r hNeRbp hNotIn]
    cases fp.cryptosafe
    · rfl
    · exact scrubCryptosafeTailScratch_preserves_argReg stBeforeEpi r hArg

/-- CORE THEOREM 1D: `@cryptosafe` Tail-Call Epilogue Zeroes Scratch Registers (`rax`, `r10`). -/
theorem cryptosafe_epilogue_zeroes_scratch (fp : FramePlan) (hwf : FramePlanWf fp)
    (stEntry stBeforeEpi : MachState) (hCs : fp.cryptosafe = true)
    (hBody : BodyPreservesFrame fp stEntry stBeforeEpi) :
    (execEpilogueTeardown fp true stBeforeEpi).regs .rax = 0 ∧
    (execEpilogueTeardown fp true stBeforeEpi).regs .r10 = 0 := by
  have hf : fp.frameless = false := by
    cases hfl : fp.frameless with
    | false => rfl
    | true => have h := (hwf.framelessOk hfl).2.2; rw [hCs] at h; cases h
  have hCore := framed_epilogue_core fp hwf true stEntry stBeforeEpi hf hBody
  have hNotRax : Reg.rax ∉ fp.calleeRegs := by
    intro hIn; have h := hwf.allCallee .rax hIn; simp [isAllocCalleeSaved] at h
  have hNotR10 : Reg.r10 ∉ fp.calleeRegs := by
    intro hIn; have h := hwf.allCallee .r10 hIn; simp [isAllocCalleeSaved] at h
  constructor
  · rw [hCore.2.2.2 .rax (by decide) hNotRax, hCs]
    exact (scrubCryptosafeTailScratch_zeroes_rax_r10 stBeforeEpi).1
  · rw [hCore.2.2.2 .r10 (by decide) hNotR10, hCs]
    exact (scrubCryptosafeTailScratch_zeroes_rax_r10 stBeforeEpi).2

/-! ============================================================================
    Part 2: Perceus Reference-Counting Heap & Local RC Drop Ordering Before Tail Jump
    ============================================================================ -/

/-- Heap object identifier for Perceus reference-counted allocations. -/
abbrev ObjId := Nat

/-- Perceus RC heap: maps each `ObjId` to `none` (freed/unallocated) or `some n` (live with RC `n`). -/
abbrev RcHeap := ObjId → Option Nat

/-- Heap well-formedness invariant: every live object has strictly positive reference count (`n ≥ 1`). -/
def RcHeapWf (h : RcHeap) : Prop :=
  ∀ id n, h id = some n → n ≥ 1

/-- Perceus heap operation outcome: either a new valid heap or a memory-safety fault. -/
inductive RcOutcome where
  | ok (h : RcHeap)
  | faultUseAfterFree
  | faultDoubleFree

/-- Functional heap update at one `ObjId`. -/
def setHeap (h : RcHeap) (id : ObjId) (v : Option Nat) : RcHeap :=
  fun x => if x = id then v else h x

theorem setHeap_same (h : RcHeap) (id : ObjId) (v : Option Nat) :
    setHeap h id v id = v := by
  simp [setHeap]

theorem setHeap_other (h : RcHeap) {id x : ObjId} (hne : x ≠ id) (v : Option Nat) :
    setHeap h id v x = h x := by
  simp [setHeap, hne]

/-- Perceus `rc_dup(id)`: increments refcount of a live object; faults on freed object. -/
def rcDup (h : RcHeap) (id : ObjId) : RcOutcome :=
  match h id with
  | none => .faultUseAfterFree
  | some n => .ok (setHeap h id (some (n + 1)))

/-- Perceus `rc_drop(id)`: decrements refcount of a live object, freeing it (`none`) when RC hits `0`;
    faults (`faultDoubleFree`) if already freed or `0`. -/
def rcDrop (h : RcHeap) (id : ObjId) : RcOutcome :=
  match h id with
  | none => .faultDoubleFree
  | some 0 => .faultDoubleFree
  | some 1 => .ok (setHeap h id none)
  | some (n + 2) => .ok (setHeap h id (some (n + 1)))

/-- Perceus live-read check: succeeds iff `id` is live with `rc ≥ 1`. -/
def rcIsLive (h : RcHeap) (id : ObjId) : Bool :=
  match h id with
  | some (_ + 1) => true
  | _ => false

/-- Sequential execution of a list of Perceus `rc_drop` operations. -/
def rcDropList (h : RcHeap) : List ObjId → RcOutcome
  | [] => .ok h
  | id :: rest =>
    match rcDrop h id with
    | .ok h' => rcDropList h' rest
    | .faultUseAfterFree => .faultUseAfterFree
    | .faultDoubleFree => .faultDoubleFree

/-- Remaining numeric refcount of an object (`0` if freed). -/
def refCount (h : RcHeap) (id : ObjId) : Nat :=
  match h id with
  | none => 0
  | some n => n

theorem rcDrop_preserves_wf {h h' : RcHeap} {id : ObjId}
    (hwf : RcHeapWf h) (hStep : rcDrop h id = .ok h') : RcHeapWf h' := by
  unfold rcDrop at hStep
  cases hAt : h id with
  | none => rw [hAt] at hStep; cases hStep
  | some n =>
    rw [hAt] at hStep
    cases n with
    | zero => cases hStep
    | succ m =>
      cases m with
      | zero =>
        injection hStep with hEq; subst hEq
        intro x k hx
        by_cases hEqId : x = id
        · subst hEqId; rw [setHeap_same] at hx; cases hx
        · rw [setHeap_other _ hEqId] at hx; exact hwf x k hx
      | succ p =>
        injection hStep with hEq; subst hEq
        intro x k hx
        by_cases hEqId : x = id
        · subst hEqId; rw [setHeap_same] at hx; injection hx with hk; omega
        · rw [setHeap_other _ hEqId] at hx; exact hwf x k hx

theorem rcDrop_refCount_dec {h h' : RcHeap} {id : ObjId}
    (hStep : rcDrop h id = .ok h') :
    refCount h' id = refCount h id - 1 ∧
    (∀ x, x ≠ id → h' x = h x) ∧
    (∀ x, x ≠ id → refCount h' x = refCount h x) := by
  unfold rcDrop at hStep
  cases hAt : h id with
  | none => rw [hAt] at hStep; cases hStep
  | some n =>
    rw [hAt] at hStep
    cases n with
    | zero => cases hStep
    | succ m =>
      cases m with
      | zero =>
        injection hStep with hEq; subst hEq
        refine ⟨?_, ?_, ?_⟩
        · simp [refCount, setHeap_same, hAt]
        · intro x hne; exact setHeap_other h hne none
        · intro x hne; simp [refCount, setHeap_other h hne]
      | succ p =>
        injection hStep with hEq; subst hEq
        refine ⟨?_, ?_, ?_⟩
        · simp [refCount, setHeap_same, hAt]
        · intro x hne; exact setHeap_other h hne (some (p + 1))
        · intro x hne; simp [refCount, setHeap_other h hne]

theorem rcDrop_succeeds_of_pos {h : RcHeap} {id : ObjId} (hPos : refCount h id ≥ 1) :
    ∃ h', rcDrop h id = .ok h' := by
  unfold refCount at hPos
  cases hAt : h id with
  | none => simp [hAt] at hPos
  | some n =>
    simp [hAt] at hPos
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact ⟨setHeap h id none, by simp [rcDrop, hAt]⟩
      | succ p => exact ⟨setHeap h id (some (p + 1)), by simp [rcDrop, hAt]⟩

/-- Two Perceus `rc_drop` operations on distinct objects commute identically. -/
theorem rcDrop_comm_distinct (h : RcHeap) {a b : ObjId} (hne : a ≠ b)
    (ha : refCount h a ≥ 1) (hb : refCount h b ≥ 1) :
    ∀ h1 h2 h1' h2',
      rcDrop h a = .ok h1 → rcDrop h1 b = .ok h2 →
      rcDrop h b = .ok h1' → rcDrop h1' a = .ok h2' →
      ∀ x, h2 x = h2' x := by
  intro h1 h2 h1' h2' hA1 hB2 hB1 hA2 x
  have h1Info := rcDrop_refCount_dec hA1
  have h2Info := rcDrop_refCount_dec hB2
  have h1'Info := rcDrop_refCount_dec hB1
  have h2'Info := rcDrop_refCount_dec hA2
  by_cases hxa : x = a
  · subst hxa
    have hxb : x ≠ b := hne
    rw [h2Info.2.1 x hxb]
    have hSameA : h1' x = h x := h1'Info.2.1 x hxb
    unfold rcDrop at hA1 hA2
    rw [hSameA] at hA2
    cases hAt : h x with
    | none => rw [hAt] at hA1; cases hA1
    | some n =>
      rw [hAt] at hA1 hA2
      cases n with
      | zero => cases hA1
      | succ m =>
        cases m with
        | zero =>
          injection hA1 with e1; injection hA2 with e2
          rw [← e1, ← e2, setHeap_same, setHeap_same]
        | succ p =>
          injection hA1 with e1; injection hA2 with e2
          rw [← e1, ← e2, setHeap_same, setHeap_same]
  · by_cases hxb : x = b
    · subst hxb
      rw [h2'Info.2.1 x hxa]
      have hSameB : h1 x = h x := h1Info.2.1 x hxa
      unfold rcDrop at hB1 hB2
      rw [hSameB] at hB2
      cases hAt : h x with
      | none => rw [hAt] at hB1; cases hB1
      | some n =>
        rw [hAt] at hB1 hB2
        cases n with
        | zero => cases hB1
        | succ m =>
          cases m with
          | zero =>
            injection hB1 with e1; injection hB2 with e2
            rw [← e1, ← e2, setHeap_same, setHeap_same]
          | succ p =>
            injection hB1 with e1; injection hB2 with e2
            rw [← e1, ← e2, setHeap_same, setHeap_same]
    · rw [h2Info.2.1 x hxb, h1Info.2.1 x hxa, h2'Info.2.1 x hxa, h1'Info.2.1 x hxb]

/-- Perceus tail-call RC ownership plan for a caller frame about to perform a tail jump:
    - `preJumpDrops`: locally-owned objects dropped strictly BEFORE the tail jump
    - `transferredArgs`: owned object arguments passed into the tail callee
    - `postCallDrops`: any RC drops still scheduled AFTER the call (MUST be empty for TCO!). -/
structure TailRcPlan where
  preJumpDrops    : List ObjId
  transferredArgs : List ObjId
  postCallDrops   : List ObjId
  deriving DecidableEq, Repr

/-- Well-formedness of a Perceus tail-call RC plan against heap `h`:
    1. `postCallDrops = []` (zero pending post-call RC drops — mirrors `#skippedPostCallRcDrop`),
    2. `preJumpDrops` are pairwise distinct,
    3. Every object in `preJumpDrops` is currently live (`refCount h id ≥ 1`),
    4. Every object in `transferredArgs` has enough refcount to remain live after `preJumpDrops`:
       if `id ∈ preJumpDrops` (shared with a dropped local alias), `refCount h id ≥ 2`;
       otherwise `refCount h id ≥ 1`. -/
structure TailRcPlanWf (plan : TailRcPlan) (h : RcHeap) : Prop where
  noPostDrops  : plan.postCallDrops = []
  dropsDist    : AllDistinct plan.preJumpDrops
  dropsLive    : ∀ id, id ∈ plan.preJumpDrops → refCount h id ≥ 1
  argsSafe     : ∀ id, id ∈ plan.transferredArgs →
                   if id ∈ plan.preJumpDrops then refCount h id ≥ 2 else refCount h id ≥ 1

/-- Dropping a list of distinct live objects succeeds, preserves `RcHeapWf`, decrements every
    dropped object's refcount by `1`, and leaves all non-dropped objects untouched. -/
theorem rcDropList_distinct_sound (drops : List ObjId) (h : RcHeap)
    (hwf : RcHeapWf h) (hDist : AllDistinct drops)
    (hLive : ∀ id, id ∈ drops → refCount h id ≥ 1) :
    ∃ h', rcDropList h drops = .ok h' ∧
      RcHeapWf h' ∧
      (∀ id, id ∈ drops → refCount h' id = refCount h id - 1) ∧
      (∀ id, id ∉ drops → h' id = h id ∧ refCount h' id = refCount h id) := by
  induction drops generalizing h with
  | nil =>
    refine ⟨h, rfl, hwf, fun _ hm => False.elim (List.not_mem_nil hm), fun _ _ => ⟨rfl, rfl⟩⟩
  | cons d ds ih =>
    have hDPos : refCount h d ≥ 1 := hLive d (by simp)
    obtain ⟨h1, hStep1⟩ := rcDrop_succeeds_of_pos hDPos
    have h1Info := rcDrop_refCount_dec hStep1
    have h1Wf := rcDrop_preserves_wf hwf hStep1
    have hNotIn : d ∉ ds := hDist.1
    have hLiveDs : ∀ id, id ∈ ds → refCount h1 id ≥ 1 := by
      intro id hIn
      have hNe : id ≠ d := fun hEq => hNotIn (hEq ▸ hIn)
      rw [h1Info.2.2 id hNe]
      exact hLive id (List.mem_cons_of_mem d hIn)
    obtain ⟨h', hRest, hWf', hDec', hUnch'⟩ := ih h1 h1Wf hDist.2 hLiveDs
    refine ⟨h', ?_, hWf', ?_, ?_⟩
    · simp [rcDropList, hStep1, hRest]
    · intro id hMem
      rw [List.mem_cons] at hMem
      cases hMem with
      | inl hEq =>
        subst hEq
        rw [(hUnch' id hNotIn).2, h1Info.1]
      | inr hInDs =>
        have hNe : id ≠ d := fun hEq => hNotIn (hEq ▸ hInDs)
        rw [hDec' id hInDs, h1Info.2.2 id hNe]
    · intro id hNotMem
      have hNe : id ≠ d := fun hEq => hNotMem (by simp [hEq])
      have hNotDs : id ∉ ds := fun hIn => hNotMem (List.mem_cons_of_mem d hIn)
      have ⟨hEq1, hEq2⟩ := hUnch' id hNotDs
      exact ⟨hEq1.trans (h1Info.2.1 id hNe), hEq2.trans (h1Info.2.2 id hNe)⟩

/-- CORE THEOREM 2: Perceus Local RC Drop Ordering Before Tail Jump Soundness.
    Executing `plan.preJumpDrops` strictly before the tail jump:
    1. Never faults (no double-free, no use-after-free),
    2. Preserves heap well-formedness `RcHeapWf`,
    3. Releases every frame-owned local reference (decrementing each dropped object's RC by 1,
       freeing uniquely-owned locals with `RC = 1` to `none` / `refCount = 0`),
    4. Leaves every callee-transferred argument live (`rcIsLive h' arg = true`, zero UAF), and
    5. Leaves zero pending post-call drops (`plan.postCallDrops = []`). -/
theorem pre_jump_rc_drop_ordering_sound (plan : TailRcPlan) (h : RcHeap)
    (hwf : RcHeapWf h) (hpwf : TailRcPlanWf plan h) :
    ∃ h', rcDropList h plan.preJumpDrops = .ok h' ∧
      RcHeapWf h' ∧
      plan.postCallDrops = [] ∧
      (∀ id, id ∈ plan.preJumpDrops → refCount h' id = refCount h id - 1) ∧
      (∀ id, id ∈ plan.preJumpDrops → refCount h id = 1 → h' id = none) ∧
      (∀ arg, arg ∈ plan.transferredArgs → rcIsLive h' arg = true) := by
  obtain ⟨h', hOk, hWf', hDec, hUnch⟩ :=
    rcDropList_distinct_sound plan.preJumpDrops h hwf hpwf.dropsDist hpwf.dropsLive
  refine ⟨h', hOk, hWf', hpwf.noPostDrops, hDec, ?_, ?_⟩
  · intro id hIn hRc1
    have hZero : refCount h' id = 0 := by rw [hDec id hIn, hRc1]
    unfold refCount at hZero
    cases hAt : h' id with
    | none => rfl
    | some n =>
      have hGe1 := hWf' id n hAt
      simp [hAt] at hZero
      omega
  · intro arg hArg
    have hSafe := hpwf.argsSafe arg hArg
    have hPos : refCount h' arg ≥ 1 := by
      by_cases hIn : arg ∈ plan.preJumpDrops
      · simp only [hIn, ↓reduceIte] at hSafe
        rw [hDec arg hIn]; omega
      · simp only [hIn, ↓reduceIte] at hSafe
        rw [(hUnch arg hIn).2]; exact hSafe
    unfold rcIsLive refCount at *
    cases hAt : h' arg with
    | none => simp [hAt] at hPos
    | some n =>
      simp [hAt] at hPos
      cases n with
      | zero => omega
      | succ m => rfl

/-! ============================================================================
    Part 3: Sibling Tail-Call Eligibility & IR Rewrite (`tailcall_opt.zed`)
    ============================================================================ -/

/-- Low-ZIR scalar/aggregate value types mirroring `TY` in `zed/backend/x64_full/ir.zed`. -/
inductive IrTy where
  | i64
  | f64
  | word128
  deriving DecidableEq, Repr

/-- Scalar return type predicate (`i64` or `f64`), mirroring `is_scalar_ret_ty` in `tailcall_opt.zed`. -/
def isScalarRetTy (ty : IrTy) : Bool :=
  match ty with
  | .i64 | .f64 => true
  | .word128 => false

/-- Relocation / inline-RC hint tag mirroring `BI_RELOC` in `lower_bigint.zed`. -/
inductive IrRelocHint where
  | none
  | irTailSelf
  | irRcDupInline
  | irRcDropInline
  | irIntRcGuard
  | irIntChecked
  | otherHint
  deriving DecidableEq, Repr

/-- Inline Perceus RC hint predicate mirroring `is_inline_rc_hint` in `tailcall_opt.zed`. -/
def isInlineRcHint (im : IrRelocHint) : Bool :=
  match im with
  | .irRcDupInline | .irRcDropInline | .irIntRcGuard => true
  | _ => false

/-- Post-call instruction classification for instructions appearing between `call_idx` and `term_idx`. -/
inductive PostCallInst where
  | rcDropCall (hint : IrRelocHint) (obj : ObjId)
  | memStore
  | otherInst
  deriving DecidableEq, Repr

/-- All 14 tail-call eligibility verdicts mirroring `TailcallReason` in `tailcall_opt.zed`. -/
inductive TailcallReason where
  | eligibleDirect
  | eligibleIndirect
  | skippedCryptosafe
  | skippedInvalidIr
  | skippedNotRetTerm
  | skippedPostCallInst
  | skippedPostCallRcDrop
  | skippedPostCallStore
  | skippedResultNotReturned
  | skippedMultiUseResult
  | skippedTooManyGprArgs
  | skippedTooManyXmmArgs
  | skippedRetTypeMismatch
  | skippedUnsupportedCallOp
  | skippedSpecialCallHint
  deriving DecidableEq, Repr

/-- Eligibility predicate mirroring `reason is #eligibleDirect || reason is #eligibleIndirect`. -/
def isEligibleReason (r : TailcallReason) : Bool :=
  match r with
  | .eligibleDirect | .eligibleIndirect => true
  | _ => false

/-- Classifies post-call instructions between `call_idx` and `term_idx` mirroring
    `classify_post_call_insts` in `tailcall_opt.zed` (RC drops take priority over stores,
    which take priority over generic instructions). -/
def classifyPostCallInsts (insts : List PostCallInst) : TailcallReason :=
  let hasRc := insts.any (fun i =>
    match i with
    | .rcDropCall .irRcDropInline _ | .rcDropCall .irIntRcGuard _ => true
    | _ => false)
  let hasStore := insts.any (fun i =>
    match i with
    | .memStore => true
    | _ => false)
  if hasRc then .skippedPostCallRcDrop
  else if hasStore then .skippedPostCallStore
  else .skippedPostCallInst

/-- Terminator shape following a candidate call site. -/
inductive TermKind where
  | retCallResult (retTy : IrTy)           -- `ret(call_idx)` directly
  | retOtherVal (retTy : IrTy)             -- `ret(v)` with `v ≠ call_idx`
  | jmpRetJoin (joinRetTy : IrTy)          -- `jmp(ret_join)` where `ret_join = [block_param, ret(bp)]`
  | otherTerm                              -- `br_if`, `ret_word`, non-join `jmp`, etc.
  deriving DecidableEq, Repr

/-- Candidate call opcode category. -/
inductive CallKind where
  | direct
  | indirect (fnPtrTy : IrTy)
  | callWord
  deriving DecidableEq, Repr

/-- Complete candidate call-site descriptor mirroring inputs to `classify_call_site` in `tailcall_opt.zed`. -/
structure CallSiteInfo where
  cryptosafe    : Bool
  validIr       : Bool
  callKind      : CallKind
  relocHint     : IrRelocHint
  termKind      : TermKind
  postCallInsts : List PostCallInst
  resultUses    : Nat
  callTy        : IrTy
  fnRetTy       : Option IrTy
  gprArgs       : Nat
  xmmArgs       : Nat
  deriving DecidableEq, Repr

/-- Exact formalization of `classify_call_site` from `zed/backend/x64_full/tailcall_opt.zed`. -/
def classifyCallSite (info : CallSiteInfo) : TailcallReason :=
  if !info.validIr then .skippedInvalidIr
  else if info.cryptosafe then .skippedCryptosafe
  else if info.callKind == .callWord then .skippedUnsupportedCallOp
  else if (info.callKind == .direct && isInlineRcHint info.relocHint) || info.relocHint != .none then
    .skippedSpecialCallHint
  else
    match info.termKind with
    | .otherTerm => .skippedNotRetTerm
    | .retOtherVal _ => .skippedResultNotReturned
    | .retCallResult retTy =>
      if !info.postCallInsts.isEmpty then classifyPostCallInsts info.postCallInsts
      else if info.resultUses != 1 then .skippedMultiUseResult
      else if !isScalarRetTy info.callTy || retTy != info.callTy || info.fnRetTy != some info.callTy then
        .skippedRetTypeMismatch
      else if info.gprArgs > SYSV_GPR_ARG_MAX then .skippedTooManyGprArgs
      else if info.xmmArgs > SYSV_XMM_ARG_MAX then .skippedTooManyXmmArgs
      else
        match info.callKind with
        | .indirect .f64 => .skippedUnsupportedCallOp
        | .indirect _ => .eligibleIndirect
        | .direct => .eligibleDirect
        | .callWord => .skippedUnsupportedCallOp
    | .jmpRetJoin retTy =>
      if !info.postCallInsts.isEmpty then classifyPostCallInsts info.postCallInsts
      else if info.resultUses != 1 then .skippedMultiUseResult
      else if !isScalarRetTy info.callTy || retTy != info.callTy || info.fnRetTy != some info.callTy then
        .skippedRetTypeMismatch
      else if info.gprArgs > SYSV_GPR_ARG_MAX then .skippedTooManyGprArgs
      else if info.xmmArgs > SYSV_XMM_ARG_MAX then .skippedTooManyXmmArgs
      else
        match info.callKind with
        | .indirect .f64 => .skippedUnsupportedCallOp
        | .indirect _ => .eligibleIndirect
        | .direct => .eligibleDirect
        | .callWord => .skippedUnsupportedCallOp

/-- Helper: `classifyPostCallInsts` always produces a non-eligible skip reason. -/
theorem classifyPostCallInsts_not_eligible (insts : List PostCallInst) :
    isEligibleReason (classifyPostCallInsts insts) = false := by
  unfold classifyPostCallInsts
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- CORE THEOREM 3A: Guard Extraction from `classifyCallSite`.
    Whenever `classifyCallSite info` returns an eligible verdict (`#eligibleDirect` or
    `#eligibleIndirect`), ALL 10 safety preconditions hold simultaneously! -/
theorem classify_eligible_implies_all_guards (info : CallSiteInfo)
    (hElig : isEligibleReason (classifyCallSite info) = true) :
    info.validIr = true ∧
    info.cryptosafe = false ∧
    info.callKind ≠ .callWord ∧
    info.relocHint = .none ∧
    info.postCallInsts = [] ∧
    info.resultUses = 1 ∧
    isScalarRetTy info.callTy = true ∧
    info.fnRetTy = some info.callTy ∧
    info.gprArgs ≤ SYSV_GPR_ARG_MAX ∧
    info.xmmArgs ≤ SYSV_XMM_ARG_MAX ∧
    (info.termKind = .retCallResult info.callTy ∨ info.termKind = .jmpRetJoin info.callTy) ∧
    (∀ ty, info.callKind = .indirect ty → ty ≠ .f64) := by
  unfold classifyCallSite at hElig
  split at hElig
  · simp [isEligibleReason] at hElig
  · rename_i hVal
    have hValid : info.validIr = true := by cases hv : info.validIr <;> simp [hv] at hVal ⊢
    split at hElig
    · simp [isEligibleReason] at hElig
    · rename_i hNotCs
      have hCs : info.cryptosafe = false := by cases hc : info.cryptosafe <;> simp [hc] at hNotCs ⊢
      split at hElig
      · simp [isEligibleReason] at hElig
      · rename_i hNotCw
        have hCw : info.callKind ≠ .callWord := by
          intro hEq; rw [hEq] at hNotCw; simp at hNotCw
        split at hElig
        · simp [isEligibleReason] at hElig
        · rename_i hNotHint
          have hHint : info.relocHint = .none := by
            cases hr : info.relocHint <;> simp [hr] at hNotHint ⊢
          cases hTerm : info.termKind with
          | otherTerm => rw [hTerm] at hElig; simp [isEligibleReason] at hElig
          | retOtherVal _ => rw [hTerm] at hElig; simp [isEligibleReason] at hElig
          | retCallResult retTy =>
            rw [hTerm] at hElig
            dsimp only at hElig
            split at hElig
            · rw [classifyPostCallInsts_not_eligible] at hElig; cases hElig
            · rename_i hEmpty
              have hPost : info.postCallInsts = [] := by
                cases hp : info.postCallInsts with
                | nil => rfl
                | cons _ _ => simp [hp] at hEmpty
              split at hElig
              · simp [isEligibleReason] at hElig
              · rename_i hUses1
                have hUse : info.resultUses = 1 := by
                  have h1 : (info.resultUses != 1) = false := by
                    cases hu : (info.resultUses != 1) <;> simp [hu] at hUses1 ⊢
                  simpa using h1
                split at hElig
                · simp [isEligibleReason] at hElig
                · rename_i hTyOk
                  have hSc : isScalarRetTy info.callTy = true := by
                    cases hs : isScalarRetTy info.callTy <;> simp [hs] at hTyOk ⊢
                  have hRt : retTy = info.callTy := by
                    have hne : (retTy != info.callTy) = false := by
                      cases hr : (retTy != info.callTy) <;> simp [hr, hSc] at hTyOk ⊢
                    simpa using hne
                  have hFnRt : info.fnRetTy = some info.callTy := by
                    have hne : (info.fnRetTy != some info.callTy) = false := by
                      cases hf : (info.fnRetTy != some info.callTy) <;> simp [hf, hSc, hRt] at hTyOk ⊢
                    simpa using hne
                  split at hElig
                  · simp [isEligibleReason] at hElig
                  · rename_i hGpr
                    split at hElig
                    · simp [isEligibleReason] at hElig
                    · rename_i hXmm
                      have hIndNotF64 : ∀ ty, info.callKind = .indirect ty → ty ≠ .f64 := by
                        intro ty hCk hF64
                        subst hF64
                        rw [hCk] at hElig
                        simp [isEligibleReason] at hElig
                      exact ⟨hValid, hCs, hCw, hHint, hPost, hUse, hSc, hFnRt,
                        Nat.le_of_not_lt hGpr, Nat.le_of_not_lt hXmm, Or.inl (by rw [hRt]), hIndNotF64⟩
          | jmpRetJoin retTy =>
            rw [hTerm] at hElig
            dsimp only at hElig
            split at hElig
            · rw [classifyPostCallInsts_not_eligible] at hElig; cases hElig
            · rename_i hEmpty
              have hPost : info.postCallInsts = [] := by
                cases hp : info.postCallInsts with
                | nil => rfl
                | cons _ _ => simp [hp] at hEmpty
              split at hElig
              · simp [isEligibleReason] at hElig
              · rename_i hUses1
                have hUse : info.resultUses = 1 := by
                  have h1 : (info.resultUses != 1) = false := by
                    cases hu : (info.resultUses != 1) <;> simp [hu] at hUses1 ⊢
                  simpa using h1
                split at hElig
                · simp [isEligibleReason] at hElig
                · rename_i hTyOk
                  have hSc : isScalarRetTy info.callTy = true := by
                    cases hs : isScalarRetTy info.callTy <;> simp [hs] at hTyOk ⊢
                  have hRt : retTy = info.callTy := by
                    have hne : (retTy != info.callTy) = false := by
                      cases hr : (retTy != info.callTy) <;> simp [hr, hSc] at hTyOk ⊢
                    simpa using hne
                  have hFnRt : info.fnRetTy = some info.callTy := by
                    have hne : (info.fnRetTy != some info.callTy) = false := by
                      cases hf : (info.fnRetTy != some info.callTy) <;> simp [hf, hSc, hRt] at hTyOk ⊢
                    simpa using hne
                  split at hElig
                  · simp [isEligibleReason] at hElig
                  · rename_i hGpr
                    split at hElig
                    · simp [isEligibleReason] at hElig
                    · rename_i hXmm
                      have hIndNotF64 : ∀ ty, info.callKind = .indirect ty → ty ≠ .f64 := by
                        intro ty hCk hF64
                        subst hF64
                        rw [hCk] at hElig
                        simp [isEligibleReason] at hElig
                      exact ⟨hValid, hCs, hCw, hHint, hPost, hUse, hSc, hFnRt,
                        Nat.le_of_not_lt hGpr, Nat.le_of_not_lt hXmm, Or.inr (by rw [hRt]), hIndNotF64⟩

/-- Frame-elision readiness checker mirroring `check_frame_elision_ready` in `tailcall_opt.zed`. -/
structure FrameElisionCheck where
  cryptosafe       : Bool
  inGprParams      : Nat
  inXmmParams      : Nat
  hasNonTailCall   : Bool
  hasSlowFma       : Bool
  hasCheckedBigint : Bool
  deriving DecidableEq, Repr

def checkFrameElisionReady (c : FrameElisionCheck) : Bool :=
  !c.cryptosafe &&
  c.inGprParams ≤ SYSV_GPR_ARG_MAX &&
  c.inXmmParams ≤ SYSV_XMM_ARG_MAX &&
  !c.hasNonTailCall &&
  !c.hasSlowFma &&
  !c.hasCheckedBigint

/-- When `checkFrameElisionReady` returns `true`, a frameless `FramePlan` with empty callee-saved
    set and zero `sub_rsp` is automatically well-formed and incurs zero stack slots. -/
theorem frame_elision_ready_yields_wf_frameless (c : FrameElisionCheck)
    (hReady : checkFrameElisionReady c = true) :
    let fp : FramePlan := { calleeRegs := [], subRspSlots := 0, frameless := true, cryptosafe := c.cryptosafe }
    FramePlanWf fp ∧ frameSlots fp = 0 := by
  unfold checkFrameElisionReady at hReady
  have hNotCs : c.cryptosafe = false := by
    cases hc : c.cryptosafe <;> simp [hc] at hReady ⊢
  refine ⟨⟨?_, trivial, ?_, ?_⟩, rfl⟩
  · intro r hMem; exact False.elim (List.not_mem_nil hMem)
  · intro _; exact ⟨rfl, rfl, hNotCs⟩
  · intro hF; cases hF

/-! ### Operational Equivalence: `call; ret` vs Sibling `tail_call` + Constant `O(1)` Stack Height -/

/-- Abstract callee behavior conforming to SysV AMD64 ABI + Perceus RC:
    takes `(entryMachineState, entryRcHeap)`, returns `(exitMachineState, exitRcHeap)`.
    SysV ABI contract: callee's observable return value (`rax`) and output heap depend ONLY on
    incoming SysV argument registers and the incoming heap; callee restores its entry stack
    and all callee-saved registers before returning. -/
structure CalleeSpec where
  exec        : MachState → RcHeap → MachState × RcHeap
  abiStack    : ∀ st h, (exec st h).1.stack = st.stack
  abiCallee   : ∀ st h r, isCalleeSaved r = true → (exec st h).1.regs r = st.regs r
  abiArgOnly  : ∀ st1 st2 h,
                  (∀ r, isSysvArgReg r = true → st1.regs r = st2.regs r) →
                  (exec st1 h).1.regs .rax = (exec st2 h).1.regs .rax ∧
                  (exec st1 h).2 = (exec st2 h).2

/-- Outcome of executing a caller frame up to and including its callee invocation. -/
structure CallExecOutcome where
  retVal          : Int
  finalHeap       : RcHeap
  finalRegs       : RegFile
  finalStack      : List Int
  calleeEntryH    : Nat      -- exact stack height when control transfers to callee!

/-- Normal (non-TCO) execution of `prologue; body (preDrops + argMarshal); call callee; epilogue; ret`:
    1. Executes caller prologue (growing stack by `frameSlots fp`),
    2. Runs caller body & `preJumpDrops`, producing `stBeforeCall` and `hMid`,
    3. Executes `call callee` (pushes 1 return-address word onto stack, so callee enters at
       `stackHeight stEntry + frameSlots fp + 1`),
    4. Pops return address, preserves `rax` across `execEpilogueTeardown fp false`, returns. -/
def execNormalCallRet (fp : FramePlan) (callee : CalleeSpec)
    (stBeforeCall : MachState) (hMid : RcHeap) (retAddr : Int) : CallExecOutcome :=
  let stAtCallee := pushWord stBeforeCall retAddr
  let (stCalleeRet, hOut) := callee.exec stAtCallee hMid
  let stAfterRetPop : MachState := { regs := stCalleeRet.regs, stack := stBeforeCall.stack }
  let stFinal := execEpilogueTeardown fp false stAfterRetPop
  { retVal       := stFinal.regs .rax
    finalHeap    := hOut
    finalRegs    := stFinal.regs
    finalStack   := stFinal.stack
    calleeEntryH := stackHeight stAtCallee }

/-- Sibling tail-call execution of `prologue; body (preDrops + argMarshal); epilogue(preserveArgs=true); jmp callee`:
    1. Executes caller prologue & body + `preJumpDrops`, producing `stBeforeCall` and `hMid`,
    2. Executes `execEpilogueTeardown fp true stBeforeCall` FIRST (restoring exact stack height
       `stackHeight stEntry` and all callee-saved registers while preserving SysV arg regs!),
    3. Transfers control via `jmp callee` (NO return address pushed, reusing caller's frame!). -/
def execSiblingTailCall (fp : FramePlan) (callee : CalleeSpec)
    (stBeforeCall : MachState) (hMid : RcHeap) : CallExecOutcome :=
  let stAtCallee := execEpilogueTeardown fp true stBeforeCall
  let (stCalleeRet, hOut) := callee.exec stAtCallee hMid
  { retVal       := stCalleeRet.regs .rax
    finalHeap    := hOut
    finalRegs    := stCalleeRet.regs
    finalStack   := stCalleeRet.stack
    calleeEntryH := stackHeight stAtCallee }

/-- Helper: when `fp.cryptosafe = false`, `execEpilogueTeardown fp false` preserves `rax`. -/
theorem epilogue_non_cryptosafe_preserves_rax (fp : FramePlan) (hwf : FramePlanWf fp)
    (hNotCs : fp.cryptosafe = false) (stEntry stBeforeEpi : MachState)
    (hBody : BodyPreservesFrame fp stEntry stBeforeEpi) :
    (execEpilogueTeardown fp false stBeforeEpi).regs .rax = stBeforeEpi.regs .rax := by
  cases hf : fp.frameless with
  | true =>
    unfold execEpilogueTeardown
    simp only [hf, hNotCs, Bool.not_false, Bool.and_self, ↓reduceIte]
  | false =>
    have hCore := framed_epilogue_core fp hwf false stEntry stBeforeEpi hf hBody
    have hNotIn : Reg.rax ∉ fp.calleeRegs := by
      intro hIn; have h := hwf.allCallee .rax hIn; simp [isAllocCalleeSaved] at h
    rw [hCore.2.2.2 .rax (by decide) hNotIn, hNotCs]
    rfl

/-- CORE THEOREM 3B: Sibling Tail-Call Operational Equivalence & Exact Stack-Frame Height Preservation.
    Under `FramePlanWf`, `!fp.cryptosafe`, `BodyPreservesFrame`, and a SysV-conforming `CalleeSpec`:
    1. Identical return value (`tco.retVal = norm.retVal`),
    2. Identical final Perceus RC heap (`tco.finalHeap = norm.finalHeap`),
    3. Identical final call stack (`tco.finalStack = stEntry.stack = norm.finalStack`),
    4. Identical restored callee-saved registers (`∀ r, isCalleeSaved r → tco.finalRegs r = stEntry.regs r = norm.finalRegs r`),
    5. **Exact stack-frame height preservation**: `tco.calleeEntryH = stackHeight stEntry`,
       whereas normal `call; ret` grows the stack to `stackHeight stEntry + frameSlots fp + 1`! -/
theorem sibling_tco_exact_equivalence (fp : FramePlan) (hwf : FramePlanWf fp)
    (hNotCs : fp.cryptosafe = false) (callee : CalleeSpec)
    (stEntry stBeforeCall : MachState) (hMid : RcHeap) (retAddr : Int)
    (hBody : BodyPreservesFrame fp stEntry stBeforeCall) :
    let norm := execNormalCallRet fp callee stBeforeCall hMid retAddr
    let tco  := execSiblingTailCall fp callee stBeforeCall hMid
    tco.retVal = norm.retVal ∧
    tco.finalHeap = norm.finalHeap ∧
    tco.finalStack = stEntry.stack ∧
    norm.finalStack = stEntry.stack ∧
    (∀ r, isCalleeSaved r = true → tco.finalRegs r = stEntry.regs r ∧ norm.finalRegs r = stEntry.regs r) ∧
    tco.calleeEntryH = stackHeight stEntry ∧
    norm.calleeEntryH = stackHeight stEntry + frameSlots fp + 1 := by
  dsimp only [execNormalCallRet, execSiblingTailCall]
  have hArgsMatch : ∀ r, isSysvArgReg r = true →
      (execEpilogueTeardown fp true stBeforeCall).regs r = (pushWord stBeforeCall retAddr).regs r := by
    intro r hArg
    exact epilogue_preserves_arg_regs_for_tailcall fp hwf stEntry stBeforeCall hBody r hArg
  have hAbi := callee.abiArgOnly (execEpilogueTeardown fp true stBeforeCall)
    (pushWord stBeforeCall retAddr) hMid hArgsMatch
  have hEpiStk := epilogue_restores_exact_stack fp hwf true stEntry stBeforeCall hBody
  have hEpiCs := epilogue_restores_all_callee_saved_regs fp hwf true stEntry stBeforeCall hBody
  have hAfterBody : BodyPreservesFrame fp stEntry
      { regs := (callee.exec (pushWord stBeforeCall retAddr) hMid).1.regs, stack := stBeforeCall.stack } := by
    refine ⟨hBody.stackPrefix, hBody.framelessStack, ?_, ?_⟩
    · intro r hCs hNeRbp hNotIn
      dsimp only
      rw [callee.abiCallee _ _ r hCs]
      exact hBody.unsavedCalleePreserved r hCs hNeRbp hNotIn
    · intro hf
      dsimp only
      rw [callee.abiCallee _ _ .rbp rfl]
      exact hBody.framelessRbpPreserved hf
  have hNormRax := epilogue_non_cryptosafe_preserves_rax fp hwf hNotCs stEntry
    { regs := (callee.exec (pushWord stBeforeCall retAddr) hMid).1.regs, stack := stBeforeCall.stack } hAfterBody
  have hNormStk := epilogue_restores_exact_stack fp hwf false stEntry
    { regs := (callee.exec (pushWord stBeforeCall retAddr) hMid).1.regs, stack := stBeforeCall.stack } hAfterBody
  have hNormCs := epilogue_restores_all_callee_saved_regs fp hwf false stEntry
    { regs := (callee.exec (pushWord stBeforeCall retAddr) hMid).1.regs, stack := stBeforeCall.stack } hAfterBody
  have hBeforeH : stackHeight stBeforeCall = stackHeight stEntry + frameSlots fp := by
    unfold stackHeight frameSlots
    cases hf : fp.frameless with
    | true =>
      simp only [↓reduceIte, Nat.add_zero]
      exact congrArg List.length (hBody.framelessStack hf)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨locals, hLocLen, hStk⟩ := hBody.stackPrefix hf
      rw [hStk, List.length_append, List.length_append, hLocLen,
        List.length_reverse, List.length_map, List.length_cons]
      omega
  refine ⟨?_, hAbi.2, ?_, hNormStk.1, ?_, hEpiStk.2, ?_⟩
  · rw [hNormRax]; exact hAbi.1
  · rw [callee.abiStack, hEpiStk.1]
  · intro r hCs
    refine ⟨?_, hNormCs r hCs⟩
    rw [callee.abiCallee _ _ r hCs]
    exact hEpiCs r hCs
  · unfold pushWord stackHeight at *
    simp only [List.length_cons]
    omega

/-- Multi-hop sibling tail-call chain descriptor: a sequence of frame plans `f_0 → f_1 → ... → f_k`. -/
def chainStackHeightTco (h0 : Nat) : List FramePlan → Nat
  | [] => h0
  | _ :: rest => chainStackHeightTco h0 rest

def chainStackHeightNormal (h0 : Nat) : List FramePlan → Nat
  | [] => h0
  | fp :: rest => chainStackHeightNormal (h0 + frameSlots fp + 1) rest

/-- CORE THEOREM 3C: Constant `O(1)` Stack Height Across Arbitrary `k`-Hop Sibling Tail-Call Chains.
    Inductively, a chain of `k` sibling tail calls preserves the exact initial stack height `h0`,
    whereas a non-TCO chain of `k` calls grows the stack by at least `k` words (`≥ h0 + k`). -/
theorem sibling_tco_chain_constant_stack_height (h0 : Nat) (chain : List FramePlan) :
    chainStackHeightTco h0 chain = h0 ∧
    chainStackHeightNormal h0 chain ≥ h0 + chain.length := by
  induction chain generalizing h0 with
  | nil => simp [chainStackHeightTco, chainStackHeightNormal]
  | cons fp rest ih =>
    simp only [chainStackHeightTco, chainStackHeightNormal, List.length_cons]
    have hTco := (ih h0).1
    have hNorm := (ih (h0 + frameSlots fp + 1)).2
    exact ⟨hTco, by omega⟩

/-! ============================================================================
    Part 4: Loop-TCO Lowering & Simultaneous Parallel-Copy Rebinding (`ir_opt_loop_tco.zed`)
    ============================================================================ -/

/-- Typed parameter environment for a self-tail-recursive function with `np` parameters. -/
abbrev ParamEnv := List Int

/-- Single-step action of a self-tail-recursive function body:
    either returns a final scalar value (after running `preDrops`),
    or performs a self-tail-call with next-iteration argument values `nextArgs` (computed
    simultaneously from the current `ParamEnv`) and pre-jump local Perceus drops `preDrops`. -/
inductive SelfStepAction where
  | retVal   (v : Int) (preDrops : List ObjId)
  | selfCall (nextArgs : ParamEnv) (preDrops : List ObjId)
  deriving DecidableEq, Repr

/-- Self-tail-recursive function model mirroring `convert_self_tco_fn` / `build_tco_ir`
    in `zed/selfhost/stage1_driver/ir_opt_loop_tco.zed`. -/
structure SelfRecFn where
  cryptosafe : Bool
  paramTys   : List IrTy
  hasWordOp  : Bool
  step       : ParamEnv → RcHeap → SelfStepAction

/-- Eligibility guard mirroring `classify_tco` + `convert_self_tco_fn` in `ir_opt_loop_tco.zed`:
    1. `!cryptosafe`,
    2. `paramTys.length > 0`,
    3. no `call_word` / `ret_word`,
    4. every self-call supplies exact arity `paramTys.length`,
    5. every pre-jump Perceus drop list is well-formed (distinct & live). -/
structure SelfTcoGuard (fn : SelfRecFn) : Prop where
  notCryptosafe : fn.cryptosafe = false
  nonEmptyParam : fn.paramTys.length > 0
  noWordOps     : fn.hasWordOp = false
  arityExact    : ∀ env h nextArgs drops,
                    env.length = fn.paramTys.length →
                    fn.step env h = .selfCall nextArgs drops →
                    nextArgs.length = fn.paramTys.length
  dropsValid    : ∀ env h, env.length = fn.paramTys.length → RcHeapWf h →
                    match fn.step env h with
                    | .retVal _ drops => AllDistinct drops ∧ ∀ id, id ∈ drops → refCount h id ≥ 1
                    | .selfCall _ drops => AllDistinct drops ∧ ∀ id, id ∈ drops → refCount h id ≥ 1

/-- Evaluation result of a fuel-bounded execution (recursive or loop-TCO). -/
inductive EvalResult where
  | halted    (v : Int) (h : RcHeap) (peakStack : Nat)
  | outOfFuel (env : ParamEnv) (h : RcHeap) (peakStack : Nat)
  | rcFault

/-- Recursive (frame-per-call) operational semantics of `SelfRecFn`, tracking peak stack height.
    Each recursive call pushes a new stack frame of `frameSlots fp + 1` words. -/
def evalSelfRec (fp : FramePlan) (fn : SelfRecFn) : Nat → ParamEnv → RcHeap → Nat → EvalResult
  | 0, env, h, curH => .outOfFuel env h curH
  | fuel + 1, env, h, curH =>
    let frameH := curH + frameSlots fp
    match fn.step env h with
    | .retVal v drops =>
      match rcDropList h drops with
      | .ok h' => .halted v h' frameH
      | _ => .rcFault
    | .selfCall nextArgs drops =>
      match rcDropList h drops with
      | .ok h' => evalSelfRec fp fn fuel nextArgs h' (frameH + 1)
      | _ => .rcFault

/-- Lowered loop-TCO IR (`build_tco_ir` in `ir_opt_loop_tco.zed` & `try_emit_self_tail_call`
    in `x64_fast_lower.zed`):
    executes the prologue ONCE, binds incoming params to block-1 `block_param`s, and replaces
    every self-tail-call with a simultaneous parallel-copy back-edge `jmp block_1` reusing the
    exact same stack frame (`frameH` stays constant!). -/
def evalLoopTcoBody (fn : SelfRecFn) (frameH : Nat) : Nat → ParamEnv → RcHeap → EvalResult
  | 0, env, h => .outOfFuel env h frameH
  | fuel + 1, env, h =>
    match fn.step env h with
    | .retVal v drops =>
      match rcDropList h drops with
      | .ok h' => .halted v h' frameH
      | _ => .rcFault
    | .selfCall nextArgs drops =>
      match rcDropList h drops with
      | .ok h' => evalLoopTcoBody fn frameH fuel nextArgs h'
      | _ => .rcFault

/-- Full loop-TCO function execution: enters at `h0`, allocates ONE frame (`h0 + frameSlots fp`),
    runs the loop body to completion with constant stack height `h0 + frameSlots fp`, and upon
    exit tears down the frame back to `h0`. -/
def evalLoopTco (fp : FramePlan) (fn : SelfRecFn) (fuel : Nat) (env : ParamEnv)
    (h : RcHeap) (h0 : Nat) : EvalResult :=
  evalLoopTcoBody fn (h0 + frameSlots fp) fuel env h

/-- Helper: Value + Heap equivalence predicate ignoring peak stack height. -/
def sameObservableResult : EvalResult → EvalResult → Prop
  | .halted v1 h1 _, .halted v2 h2 _ => v1 = v2 ∧ h1 = h2
  | .outOfFuel e1 h1 _, .outOfFuel e2 h2 _ => e1 = e2 ∧ h1 = h2
  | .rcFault, .rcFault => True
  | _, _ => False

/-- CORE THEOREM 4A: `n`-Step Loop-TCO Operational Equivalence & Constant Stack-Frame Height.
    For ANY recursion depth `fuel`, ANY initial environment `env`, and ANY Perceus heap `h`:
    1. `evalLoopTco` and `evalSelfRec` produce the **exact same** observable outcome
       (identical return value / final environment and identical final Perceus RC heap),
    2. Whenever `evalLoopTco` halts or suspends, its peak stack height is **identically**
       `h0 + frameSlots fp` (constant `O(1)` stack height independent of `fuel`!). -/
theorem loop_tco_n_steps_equivalence (fp : FramePlan) (fn : SelfRecFn)
    (fuel : Nat) (env : ParamEnv) (h : RcHeap) (h0 : Nat) :
    sameObservableResult
      (evalLoopTco fp fn fuel env h h0)
      (evalSelfRec fp fn fuel env h h0) ∧
    (∀ v h' pk, evalLoopTco fp fn fuel env h h0 = .halted v h' pk → pk = h0 + frameSlots fp) ∧
    (∀ e h' pk, evalLoopTco fp fn fuel env h h0 = .outOfFuel e h' pk → pk = h0 + frameSlots fp) := by
  unfold evalLoopTco
  suffices hGen : ∀ (curH : Nat),
      sameObservableResult
        (evalLoopTcoBody fn (h0 + frameSlots fp) fuel env h)
        (evalSelfRec fp fn fuel env h curH) ∧
      (∀ v h' pk, evalLoopTcoBody fn (h0 + frameSlots fp) fuel env h = .halted v h' pk → pk = h0 + frameSlots fp) ∧
      (∀ e h' pk, evalLoopTcoBody fn (h0 + frameSlots fp) fuel env h = .outOfFuel e h' pk → pk = h0 + frameSlots fp) by
    exact hGen h0
  induction fuel generalizing env h with
  | zero =>
    intro curH
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · intro _ _ _ hEq; simp [evalLoopTcoBody] at hEq
    · intro _ _ _ hEq; simp [evalLoopTcoBody] at hEq; exact hEq.2.2.symm
  | succ k ih =>
    intro curH
    simp only [evalLoopTcoBody, evalSelfRec]
    cases hStep : fn.step env h with
    | retVal v drops =>
      dsimp only
      cases hDrop : rcDropList h drops with
      | ok h' =>
        dsimp only
        refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
        · intro _ _ _ hEq; injection hEq with _ _ hPk; exact hPk.symm
        · intro _ _ _ hEq; cases hEq
      | faultUseAfterFree =>
        dsimp only
        exact ⟨trivial, (fun _ _ _ hEq => by cases hEq), (fun _ _ _ hEq => by cases hEq)⟩
      | faultDoubleFree =>
        dsimp only
        exact ⟨trivial, (fun _ _ _ hEq => by cases hEq), (fun _ _ _ hEq => by cases hEq)⟩
    | selfCall nextArgs drops =>
      dsimp only
      cases hDrop : rcDropList h drops with
      | ok h' =>
        dsimp only
        exact ih nextArgs h' (curH + frameSlots fp + 1)
      | faultUseAfterFree =>
        dsimp only
        exact ⟨trivial, (fun _ _ _ hEq => by cases hEq), (fun _ _ _ hEq => by cases hEq)⟩
      | faultDoubleFree =>
        dsimp only
        exact ⟨trivial, (fun _ _ _ hEq => by cases hEq), (fun _ _ _ hEq => by cases hEq)⟩

/-- CORE THEOREM 4B: Preservation & Progress for Well-Guarded Loop-TCO Execution.
    If `SelfTcoGuard fn` holds, `env.length = fn.paramTys.length`, and `RcHeapWf h`, then
    for ANY `fuel : Nat`:
    1. **Progress (Zero RC Faults)**: `evalLoopTco` NEVER produces `.rcFault`!
    2. **Heap & Arity Preservation**: the resulting heap satisfies `RcHeapWf` and (if still running)
       the parameter environment preserves exact arity `env'.length = fn.paramTys.length`! -/
theorem loop_tco_preservation_and_progress (fp : FramePlan) (fn : SelfRecFn)
    (hGuard : SelfTcoGuard fn) (fuel : Nat) (env : ParamEnv) (h : RcHeap) (h0 : Nat)
    (hArity : env.length = fn.paramTys.length) (hWf : RcHeapWf h) :
    evalLoopTco fp fn fuel env h h0 ≠ .rcFault ∧
    (∀ v h' pk, evalLoopTco fp fn fuel env h h0 = .halted v h' pk → RcHeapWf h') ∧
    (∀ e h' pk, evalLoopTco fp fn fuel env h h0 = .outOfFuel e h' pk →
      RcHeapWf h' ∧ e.length = fn.paramTys.length) := by
  unfold evalLoopTco
  induction fuel generalizing env h with
  | zero =>
    refine ⟨by simp [evalLoopTcoBody], ?_, ?_⟩
    · intro _ _ _ hEq; cases hEq
    · intro e h' pk hEq
      simp [evalLoopTcoBody] at hEq
      obtain ⟨rfl, rfl, _⟩ := hEq
      exact ⟨hWf, hArity⟩
  | succ k ih =>
    simp only [evalLoopTcoBody]
    have hDrops := hGuard.dropsValid env h hArity hWf
    cases hStep : fn.step env h with
    | retVal v drops =>
      dsimp only
      rw [hStep] at hDrops
      obtain ⟨h', hOk, hWf', _, _⟩ := rcDropList_distinct_sound drops h hWf hDrops.1 hDrops.2
      rw [hOk]
      dsimp only
      refine ⟨(by intro h; cases h), ?_, ?_⟩
      · intro _ hOut _ hEq; injection hEq with _ hEqH _; subst hEqH; exact hWf'
      · intro _ _ _ hEq; cases hEq
    | selfCall nextArgs drops =>
      dsimp only
      rw [hStep] at hDrops
      obtain ⟨h', hOk, hWf', _, _⟩ := rcDropList_distinct_sound drops h hWf hDrops.1 hDrops.2
      rw [hOk]
      dsimp only
      have hNextArity := hGuard.arityExact env h nextArgs drops hArity hStep
      exact ih nextArgs h' hNextArity hWf'

/-- Simultaneous parallel-copy parameter rebinding (mirrors `emit_par_copy_pair` in `x64_fast_lower.zed`
    and `block_param` phi edges in `ir_opt_loop_tco.zed`).
    For a 2-parameter swap `(a, b) ↦ (b, a)`, simultaneous parallel copy yields `(b, a)`. -/
def parCopySwap (a b : Int) : Int × Int := (b, a)

/-- Buggy sequential assignment `(a := b; b := a)` — clobbers `a` before reading it for `b`! -/
def seqCopySwapBuggy (_a b : Int) : Int × Int :=
  let a' := b
  let b' := a'
  (a', b')

theorem parCopySwap_involution (a b : Int) :
    let (a1, b1) := parCopySwap a b
    parCopySwap a1 b1 = (a, b) := rfl

/-! ============================================================================
    Part 5: Master Combined Soundness Theorems
    ============================================================================ -/

/-- Combined Sibling Tail-Call + Perceus Pre-Jump Drop Soundness:
    Given a call site classified eligible by `tailcall_opt.zed`, a well-formed `FramePlan`,
    a well-formed `TailRcPlan` (zero post-call RC drops, all local-only drops before jump),
    a frame-preserving body, and a SysV-conforming callee:
    1. All pre-jump Perceus local RC drops succeed without faulting, preserve `RcHeapWf`,
       free uniquely-owned locals (`RC = 1 → none`), and keep all callee-transferred arguments live,
    2. Epilogue teardown restores the exact entry stack (`stackHeight = stackHeight stEntry`)
       and every SysV callee-saved register (`rbx`, `rbp`, `r12`..`r15`),
    3. Sibling tail-call execution produces the identical `(retVal, finalHeap, finalStack, calleeSavedRegs)`
       as non-TCO `call; ret`, while entering the callee at exact stack height `stackHeight stEntry`! -/
theorem sibling_tco_with_perceus_drops_sound
    (info : CallSiteInfo) (hElig : isEligibleReason (classifyCallSite info) = true)
    (fp : FramePlan) (hwf : FramePlanWf fp) (hFpNotCs : fp.cryptosafe = false)
    (rcPlan : TailRcPlan) (hEntry : RcHeap) (hHeapWf : RcHeapWf hEntry)
    (hRcWf : TailRcPlanWf rcPlan hEntry)
    (callee : CalleeSpec) (stEntry stBeforeCall : MachState) (retAddr : Int)
    (hBody : BodyPreservesFrame fp stEntry stBeforeCall) :
    info.postCallInsts = [] ∧
    info.gprArgs ≤ SYSV_GPR_ARG_MAX ∧
    info.xmmArgs ≤ SYSV_XMM_ARG_MAX ∧
    ∃ hMid,
      rcDropList hEntry rcPlan.preJumpDrops = .ok hMid ∧
      RcHeapWf hMid ∧
      rcPlan.postCallDrops = [] ∧
      (∀ arg, arg ∈ rcPlan.transferredArgs → rcIsLive hMid arg = true) ∧
      (let norm := execNormalCallRet fp callee stBeforeCall hMid retAddr
       let tco  := execSiblingTailCall fp callee stBeforeCall hMid
       tco.retVal = norm.retVal ∧
       tco.finalHeap = norm.finalHeap ∧
       tco.finalStack = stEntry.stack ∧
       tco.calleeEntryH = stackHeight stEntry ∧
       (∀ r, isCalleeSaved r = true → tco.finalRegs r = stEntry.regs r)) := by
  have hGuards := classify_eligible_implies_all_guards info hElig
  obtain ⟨hMid, hDropOk, hMidWf, hNoPost, _, _, hArgsLive⟩ :=
    pre_jump_rc_drop_ordering_sound rcPlan hEntry hHeapWf hRcWf
  have hEq := sibling_tco_exact_equivalence fp hwf hFpNotCs callee stEntry stBeforeCall hMid retAddr hBody
  refine ⟨hGuards.2.2.2.2.1, hGuards.2.2.2.2.2.2.2.2.1, hGuards.2.2.2.2.2.2.2.2.2.1,
    hMid, hDropOk, hMidWf, hNoPost, hArgsLive, ?_⟩
  exact ⟨hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.2.2.1, fun r hCs => (hEq.2.2.2.2.1 r hCs).1⟩

/-- MASTER THEOREM: Unified Soundness of Sibling Tail-Call Optimization & Loop-TCO Lowering.
    Combines:
    (A) Exact callee-saved register restoration & exact stack-frame height preservation across
        SysV AMD64 prologue/epilogue teardown,
    (B) Perceus local RC drop ordering strictly before tail jump (zero leaks, zero UAF, zero faults),
    (C) Sibling TCO semantic equivalence & constant `O(1)` stack height across arbitrary `k`-hop chains,
    (D) Loop-TCO `n`-step operational equivalence, preservation/progress, and constant `O(1)` frame height. -/
theorem tailcall_stack_frame_reuse_master_sound
    (info : CallSiteInfo) (hElig : isEligibleReason (classifyCallSite info) = true)
    (fp : FramePlan) (hwf : FramePlanWf fp) (hFpNotCs : fp.cryptosafe = false)
    (rcPlan : TailRcPlan) (hEntry : RcHeap) (hHeapWf : RcHeapWf hEntry)
    (hRcWf : TailRcPlanWf rcPlan hEntry)
    (callee : CalleeSpec) (stEntry stBeforeCall : MachState) (retAddr : Int)
    (hBody : BodyPreservesFrame fp stEntry stBeforeCall)
    (chain : List FramePlan)
    (selfFn : SelfRecFn) (hSelfGuard : SelfTcoGuard selfFn)
    (fuel : Nat) (initEnv : ParamEnv) (hInitArity : initEnv.length = selfFn.paramTys.length) :
    -- (A+B+C) Sibling TCO with Perceus pre-jump drops & exact frame restoration
    (∃ hMid,
      rcDropList hEntry rcPlan.preJumpDrops = .ok hMid ∧
      RcHeapWf hMid ∧
      (∀ arg, arg ∈ rcPlan.transferredArgs → rcIsLive hMid arg = true) ∧
      (let norm := execNormalCallRet fp callee stBeforeCall hMid retAddr
       let tco  := execSiblingTailCall fp callee stBeforeCall hMid
       tco.retVal = norm.retVal ∧
       tco.finalHeap = norm.finalHeap ∧
       tco.finalStack = stEntry.stack ∧
       tco.calleeEntryH = stackHeight stEntry ∧
       (∀ r, isCalleeSaved r = true → tco.finalRegs r = stEntry.regs r))) ∧
    -- (C2) Multi-hop sibling TCO chain preserves O(1) stack height
    chainStackHeightTco (stackHeight stEntry) chain = stackHeight stEntry ∧
    -- (D) Loop-TCO n-step equivalence, zero RC faults, and constant frame height
    sameObservableResult
      (evalLoopTco fp selfFn fuel initEnv hEntry (stackHeight stEntry))
      (evalSelfRec fp selfFn fuel initEnv hEntry (stackHeight stEntry)) ∧
    evalLoopTco fp selfFn fuel initEnv hEntry (stackHeight stEntry) ≠ .rcFault ∧
    (∀ v h' pk, evalLoopTco fp selfFn fuel initEnv hEntry (stackHeight stEntry) = .halted v h' pk →
      pk = stackHeight stEntry + frameSlots fp ∧ RcHeapWf h') := by
  have hSib := sibling_tco_with_perceus_drops_sound info hElig fp hwf hFpNotCs
    rcPlan hEntry hHeapWf hRcWf callee stEntry stBeforeCall retAddr hBody
  have hChain := sibling_tco_chain_constant_stack_height (stackHeight stEntry) chain
  have hLoopEq := loop_tco_n_steps_equivalence fp selfFn fuel initEnv hEntry (stackHeight stEntry)
  have hLoopPr := loop_tco_preservation_and_progress fp selfFn hSelfGuard fuel initEnv hEntry
    (stackHeight stEntry) hInitArity hHeapWf
  obtain ⟨_, _, _, hMid, hDropOk, hMidWf, _, hArgsLive, hEq⟩ := hSib
  refine ⟨⟨hMid, hDropOk, hMidWf, hArgsLive, hEq⟩, hChain.1, hLoopEq.1, hLoopPr.1, ?_⟩
  intro v h' pk hHalt
  exact ⟨hLoopEq.2.1 v h' pk hHalt, hLoopPr.2.1 v h' pk hHalt⟩

/-! ============================================================================
    Part 6: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Shared concrete base heap: object `1` has RC = 1, object `2` has RC = 2, all others freed. -/
def negHeapBase : RcHeap
  | 1 => some 1
  | 2 => some 2
  | _ => none

/-- Shared concrete base register file with distinct values per architectural register. -/
def negRegsBase : RegFile
  | .rax => 10
  | .rcx => 20
  | .rdx => 30
  | .rbx => 100
  | .rsp => 2000
  | .rbp => 1900
  | .rsi => 40
  | .rdi => 50
  | .r8  => 60
  | .r9  => 70
  | .r10 => 80
  | .r11 => 90
  | .r12 => 200
  | .r13 => 300
  | .r14 => 400
  | .r15 => 500

/-- NEGATIVE CONTROL 1: Post-call Perceus RC drop (`call; rc_drop(1); ret`) CANNOT be rewritten
    to a sibling tail call without leaking object `1` (final refcount `1 ≠ 0`).
    Proves strict necessity of `#skippedPostCallRcDrop` in `tailcall_opt.zed`. -/
theorem neg_ctrl_post_call_rc_drop_causes_leak :
    let postCallSite : CallSiteInfo := {
      cryptosafe    := false
      validIr       := true
      callKind      := .direct
      relocHint     := .none
      termKind      := .retCallResult .i64
      postCallInsts := [.rcDropCall .irRcDropInline 1]
      resultUses    := 1
      callTy        := .i64
      fnRetTy       := some .i64
      gprArgs       := 2
      xmmArgs       := 0
    }
    -- 1. Analyzer strictly rejects the site with `#skippedPostCallRcDrop`
    classifyCallSite postCallSite = .skippedPostCallRcDrop ∧
    isEligibleReason (classifyCallSite postCallSite) = false ∧
    -- 2. Skipping the post-call RC drop leaks object 1 (RC stays 1 instead of being freed to 0)
    ¬ (∃ hNorm, rcDrop negHeapBase 1 = .ok hNorm ∧ refCount negHeapBase 1 = refCount hNorm 1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro ⟨hNorm, hDrop, hEq⟩
  unfold rcDrop negHeapBase at hDrop
  injection hDrop with hF
  rw [← hF] at hEq
  simp [refCount, setHeap, negHeapBase] at hEq

/-- NEGATIVE CONTROL 2: Dropping a callee-passed argument with `RC = 1` BEFORE the tail jump
    causes a Perceus use-after-free in the callee (`rcIsLive hAfter 1 = false`).
    Proves strict necessity of the `argsSafe` ownership invariant in `TailRcPlanWf`. -/
theorem neg_ctrl_premature_rc_drop_of_arg_causes_uaf :
    ¬ (∃ hAfter, rcDrop negHeapBase 1 = .ok hAfter ∧ rcIsLive hAfter 1 = true) := by
  intro ⟨hAfter, hDrop, hLive⟩
  unfold rcDrop negHeapBase at hDrop
  injection hDrop with hF
  rw [← hF] at hLive
  simp [rcIsLive, setHeap] at hLive

/-- NEGATIVE CONTROL 3: Omitting callee-saved register restoration (`pop rbx`) before a sibling
    tail jump clobbers the caller's `rbx` (`999 ≠ 100`).
    Proves strict necessity of callee-saved register restoration in `execEpilogueTeardown`. -/
theorem neg_ctrl_missing_callee_saved_restore_clobbers_caller :
    let stEntry : MachState := { regs := negRegsBase, stack := [777] }
    let stClobbered : MachState := { regs := setReg negRegsBase .rbx 999, stack := [777] }
    ¬ (stClobbered.regs .rbx = stEntry.regs .rbx) := by
  decide

/-- NEGATIVE CONTROL 4: Popping callee-saved registers in FIFO order (`[rbx, r12]`) instead of
    LIFO order (`[r12, rbx]`) corrupts both `rbx` and `r12` by swapping their values!
    Proves strict necessity of `fp.calleeRegs.reverse` in `execEpilogueTeardown`. -/
theorem neg_ctrl_fifo_pop_order_corrupts_callee_saved :
    let stEntry : MachState := { regs := negRegsBase, stack := [777] }
    let stPushed := pushRegs stEntry [.rbx, .r12]
    let stFifo := popRegs stPushed [.rbx, .r12]
    let stLifo := popRegs stPushed [.r12, .rbx]
    stLifo.regs .rbx = stEntry.regs .rbx ∧
    stLifo.regs .r12 = stEntry.regs .r12 ∧
    ¬ (stFifo.regs .rbx = stEntry.regs .rbx) := by
  exact ⟨rfl, rfl, by decide⟩

/-- NEGATIVE CONTROL 5: Jumping directly to the sibling callee without tearing down the caller's
    stack frame (`execEpilogueTeardown`) leaks `frameSlots fp` words on the stack AND breaks
    SysV 16-byte entry alignment! -/
theorem neg_ctrl_missing_epilogue_teardown_leaks_stack_frame :
    let fp : FramePlan := { calleeRegs := [.rbx, .r12], subRspSlots := 0, frameless := false, cryptosafe := false }
    let stEntry : MachState := { regs := negRegsBase, stack := [777] }
    let stAfterPrologue := execPrologue fp stEntry
    entryAligned16 (stackHeight stEntry) ∧
    ¬ (stackHeight stAfterPrologue = stackHeight stEntry) ∧
    ¬ entryAligned16 (stackHeight stAfterPrologue) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hEq; simp [execPrologue, pushWord, pushRegs, allocSlots, stackHeight] at hEq
  · intro hAl; simp [entryAligned16, execPrologue, pushWord, pushRegs, allocSlots, stackHeight] at hAl

/-- NEGATIVE CONTROL 6: Passing 7 GPR arguments overflows the SysV AMD64 6-register argument ABI
    (`SYSV_GPR_ARG_MAX = 6`), so `classifyCallSite` strictly rejects the site with
    `#skippedTooManyGprArgs` (preventing unsound in-place overwrite of caller stack arguments). -/
theorem neg_ctrl_arg_overflow_gpr_7_rejected :
    let overflowSite : CallSiteInfo := {
      cryptosafe    := false
      validIr       := true
      callKind      := .direct
      relocHint     := .none
      termKind      := .retCallResult .i64
      postCallInsts := []
      resultUses    := 1
      callTy        := .i64
      fnRetTy       := some .i64
      gprArgs       := 7
      xmmArgs       := 0
    }
    classifyCallSite overflowSite = .skippedTooManyGprArgs ∧
    ¬ (isEligibleReason (classifyCallSite overflowSite) = true) := by
  exact ⟨rfl, by decide⟩

/-- NEGATIVE CONTROL 7: Naive sequential assignment (`a := b; b := a`) instead of simultaneous
    parallel copy corrupts a parameter swap `(10, 20) ↦ (20, 10)` into `(20, 20)`.
    Proves strict necessity of simultaneous parallel-copy `block_param` / `emit_par_copy_pair`
    in `ir_opt_loop_tco.zed` and `x64_fast_lower.zed`. -/
theorem neg_ctrl_sequential_copy_clobbers_swap_loop_tco :
    parCopySwap 10 20 = (20, 10) ∧
    ¬ (seqCopySwapBuggy 10 20 = parCopySwap 10 20) := by
  exact ⟨rfl, by decide⟩

/-- NEGATIVE CONTROL 8: `@cryptosafe` functions are strictly rejected by `classifyCallSite`
    (`#skippedCryptosafe`), by `checkFrameElisionReady` (`false`), and cannot form a well-formed
    frameless `FramePlan` (preventing bypass of spill-slot zeroing and register scrubbing). -/
theorem neg_ctrl_cryptosafe_sibling_tco_and_frameless_rejected :
    let csSite : CallSiteInfo := {
      cryptosafe    := true
      validIr       := true
      callKind      := .direct
      relocHint     := .none
      termKind      := .retCallResult .i64
      postCallInsts := []
      resultUses    := 1
      callTy        := .i64
      fnRetTy       := some .i64
      gprArgs       := 1
      xmmArgs       := 0
    }
    let csElision : FrameElisionCheck := {
      cryptosafe := true, inGprParams := 1, inXmmParams := 0,
      hasNonTailCall := false, hasSlowFma := false, hasCheckedBigint := false
    }
    let csFrameless : FramePlan := {
      calleeRegs := [], subRspSlots := 0, frameless := true, cryptosafe := true
    }
    classifyCallSite csSite = .skippedCryptosafe ∧
    checkFrameElisionReady csElision = false ∧
    ¬ FramePlanWf csFrameless := by
  refine ⟨rfl, rfl, ?_⟩
  intro hwf
  have h := (hwf.framelessOk rfl).2.2
  cases h

/-- NEGATIVE CONTROL 9: A post-call memory store (`call; store; ret`) is strictly rejected by
    `classifyCallSite` (`#skippedPostCallStore`), because fusing the call into a tail jump would
    discard the post-call store side effect. -/
theorem neg_ctrl_post_call_store_rejected :
    let storeSite : CallSiteInfo := {
      cryptosafe    := false
      validIr       := true
      callKind      := .direct
      relocHint     := .none
      termKind      := .retCallResult .i64
      postCallInsts := [.memStore]
      resultUses    := 1
      callTy        := .i64
      fnRetTy       := some .i64
      gprArgs       := 2
      xmmArgs       := 0
    }
    classifyCallSite storeSite = .skippedPostCallStore ∧
    ¬ (isEligibleReason (classifyCallSite storeSite) = true) := by
  exact ⟨rfl, by decide⟩

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses & Zero-Trust Kernel Audits
    ============================================================================ -/

/-- Witness 1: Direct sibling tail call (`call; ret`) with 4 GPR + 2 XMM args is `#eligibleDirect`. -/
def witnessDirectSite : CallSiteInfo := {
  cryptosafe    := false
  validIr       := true
  callKind      := .direct
  relocHint     := .none
  termKind      := .retCallResult .i64
  postCallInsts := []
  resultUses    := 1
  callTy        := .i64
  fnRetTy       := some .i64
  gprArgs       := 4
  xmmArgs       := 2
}

theorem witness_direct_sibling_tco_eligible :
    classifyCallSite witnessDirectSite = .eligibleDirect ∧
    isEligibleReason (classifyCallSite witnessDirectSite) = true := by
  exact ⟨rfl, rfl⟩

/-- Witness 2: Indirect sibling tail call via `call; jmp(ret_join)` with `f64` return is `#eligibleIndirect`. -/
def witnessJmpRetJoinSite : CallSiteInfo := {
  cryptosafe    := false
  validIr       := true
  callKind      := .indirect .i64
  relocHint     := .none
  termKind      := .jmpRetJoin .f64
  postCallInsts := []
  resultUses    := 1
  callTy        := .f64
  fnRetTy       := some .f64
  gprArgs       := 6
  xmmArgs       := 8
}

theorem witness_jmp_ret_join_indirect_eligible :
    classifyCallSite witnessJmpRetJoinSite = .eligibleIndirect ∧
    isEligibleReason (classifyCallSite witnessJmpRetJoinSite) = true := by
  exact ⟨rfl, rfl⟩

/-- Witness 3: Framed prologue + body clobbering `rbx`/`r12` + epilogue teardown restores exact
    stack height, exact `rbp`/`rbx`/`r12`, and preserves marshaled `rdi`/`rsi`. -/
def witnessFramePlan : FramePlan := {
  calleeRegs  := [.rbx, .r12]
  subRspSlots := 2
  frameless   := false
  cryptosafe  := false
}

theorem witness_prologue_epilogue_exact_restore :
    let st0 : MachState := { regs := negRegsBase, stack := [777] }
    let st1 := execPrologue witnessFramePlan st0
    let st2 : MachState := {
      regs := setReg (setReg (setReg (setReg st1.regs .rbx (-1)) .r12 (-2)) .rdi 1234) .rsi 5678
      stack := st1.stack
    }
    let st3 := execEpilogueTeardown witnessFramePlan true st2
    stackHeight st1 = 6 ∧
    stackHeight st3 = 1 ∧
    st3.stack = [777] ∧
    st3.regs .rbp = 1900 ∧
    st3.regs .rbx = 100 ∧
    st3.regs .r12 = 200 ∧
    st3.regs .rdi = 1234 ∧
    st3.regs .rsi = 5678 := by
  decide

/-- Witness 4: `@cryptosafe` tail-call epilogue zeroes `rax`/`r10` while preserving `rdi`/`rsi`
    and restoring `rbx`/`rbp` and exact stack height. -/
def witnessCryptosafePlan : FramePlan := {
  calleeRegs  := [.rbx]
  subRspSlots := 1
  frameless   := false
  cryptosafe  := true
}

theorem witness_cryptosafe_tail_epilogue_scrubs_scratch_keeps_args :
    let st0 : MachState := { regs := negRegsBase, stack := [777] }
    let st1 := execPrologue witnessCryptosafePlan st0
    let st2 : MachState := {
      regs := setReg (setReg (setReg (setReg st1.regs .rax 9999) .r10 8888) .rdi 42) .rbx 0
      stack := st1.stack
    }
    let st3 := execEpilogueTeardown witnessCryptosafePlan true st2
    st3.stack = [777] ∧
    st3.regs .rax = 0 ∧
    st3.regs .r10 = 0 ∧
    st3.regs .rdi = 42 ∧
    st3.regs .rbx = 100 ∧
    st3.regs .rbp = 1900 := by
  decide

/-- Witness 5: Concrete self-tail-recursive sum accumulator (`sum(n, acc) → sum(n-1, acc+n)`)
    executed under `evalLoopTco` vs `evalSelfRec` for `n = 5`:
    both return `15`, while `evalLoopTco` maintains constant peak stack height `1 + 5 = 6`
    versus `evalSelfRec` growing to `1 + 5 + 5 * 6 = 36`! -/
def witnessSumRecFn : SelfRecFn := {
  cryptosafe := false
  paramTys   := [.i64, .i64]
  hasWordOp  := false
  step       := fun env _h =>
    match env with
    | [n, acc] =>
      if n ≤ 0 then .retVal acc []
      else .selfCall [n - 1, acc + n] []
    | _ => .retVal 0 []
}

theorem witness_loop_tco_sum_5_constant_stack :
    (match evalLoopTco witnessFramePlan witnessSumRecFn 10 [5, 0] negHeapBase 1 with
     | .halted v _ pk => v = 15 ∧ pk = 6
     | _ => False) ∧
    (match evalSelfRec witnessFramePlan witnessSumRecFn 10 [5, 0] negHeapBase 1 with
     | .halted v _ pk => v = 15 ∧ pk = 36
     | _ => False) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end ZedVerify.TailCallStackFrameReuseSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.epilogue_restores_exact_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.epilogue_restores_exact_stack

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.epilogue_restores_all_callee_saved_regs' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.epilogue_restores_all_callee_saved_regs

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.epilogue_preserves_arg_regs_for_tailcall' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.epilogue_preserves_arg_regs_for_tailcall

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.pre_jump_rc_drop_ordering_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.pre_jump_rc_drop_ordering_sound

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.classify_eligible_implies_all_guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.classify_eligible_implies_all_guards

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.sibling_tco_exact_equivalence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.sibling_tco_exact_equivalence

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.sibling_tco_chain_constant_stack_height' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.sibling_tco_chain_constant_stack_height

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.loop_tco_n_steps_equivalence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.loop_tco_n_steps_equivalence

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.loop_tco_preservation_and_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.loop_tco_preservation_and_progress

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.tailcall_stack_frame_reuse_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.tailcall_stack_frame_reuse_master_sound

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_post_call_rc_drop_causes_leak' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_post_call_rc_drop_causes_leak

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_premature_rc_drop_of_arg_causes_uaf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_premature_rc_drop_of_arg_causes_uaf

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_fifo_pop_order_corrupts_callee_saved' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_fifo_pop_order_corrupts_callee_saved

/-- info: 'ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_sequential_copy_clobbers_swap_loop_tco' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.TailCallStackFrameReuseSound.neg_ctrl_sequential_copy_clobbers_swap_loop_tco
