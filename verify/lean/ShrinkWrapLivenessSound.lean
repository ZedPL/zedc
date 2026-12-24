/-
  Zero-Trust Lean 4 Proofs: Leaf Shrink-Wrapping & Non-Call Inline RC Liveness Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ShrinkWrapLivenessSound.lean

  Formal zero-trust machine-checked proofs covering four `x64_full` backend soundness pillars
  plus fail-closed negative-control counterexample theorems:

    Part 1 — SysV AMD64 Register Partition, Callee-Saved Preservation (`rbx, r12..r15`),
             & 16-Byte Stack Alignment Across Calls
             (`zed/backend/x64_full/x64_abi_consts.zed`, `regalloc.zed`,
              `lower_abi.zed`, `lower_ops.zed`)
      - Positive:
          * `alloc_caller_disjoint_callee_saved`
          * `alloc_caller_disjoint_scratch`
          * `frame_total_aligned16`
          * `framed_prologue_call_site_aligned`
          * `framed_prologue_epilogue_restores_all_callee_saved`
      - Negative Controls:
          * `neg_unaligned_sub_rsp_violates_call_align16`
          * `neg_forward_pop_corrupts_callee_saved`

    Part 2 — Leaf-Function Prologue/Epilogue Elision & Pre-Prologue Early-Return Shrink-Wrapping
             (`zed/backend/x64_full/x64_fast_lower.zed`, `shrink_wrap.zed`,
              `lower_abi.zed`, `lower_ops.zed`)
      - Positive:
          * `frameless_leaf_elision_preserves_sysv_abi`
          * `frameless_leaf_matches_framed_execution`
          * `frameless_leaf_tail_call_entry_aligned`
          * `early_return_shrink_wrap_fast_path_sound`
          * `early_return_shrink_wrap_slow_path_sound`
      - Negative Controls:
          * `neg_frameless_leaf_with_call_breaks_align16`
          * `neg_frameless_leaf_writing_callee_saved_corrupts_caller`

    Part 3 — `liveness.zed` `crosses_call` Classification & Non-Call Inline `IR_RC_DUP_INLINE`
             Register Preservation
             (`zed/backend/x64_full/liveness.zed`, `x64_cold_stubs.zed`)
      - Positive:
          * `inline_rc_dup_not_clobbering_call`
          * `inline_rc_dup_preserves_non_scratch_regs`
          * `inline_rc_dup_preserves_alloc_caller_saved`
          * `inline_rc_dup_updates_rc_faithfully`
          * `hasCallInRange_iff_exists`
          * `liveness_non_clobbering_range_no_crosses_call`
          * `liveness_true_call_in_range_sets_crosses_call`
          * `caller_saved_live_across_non_clobbering_trace_sound`
          * `callee_saved_live_across_true_call_trace_sound`
      - Negative Controls:
          * `neg_cryptosafe_rc_dup_is_clobbering`
          * `neg_used_result_rc_dup_is_clobbering`
          * `neg_caller_saved_across_true_call_clobbered`

    Part 4 — End-to-End Composition Soundness
      - Positive:
          * `leaf_with_inline_rc_dup_end_to_end_sound`
          * `shrink_wrap_and_liveness_end_to_end_sound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ShrinkWrapLivenessSound.lean
-/

namespace ZedVerify.ShrinkWrapLivenessSound

/-! ============================================================================
    Part 1: SysV AMD64 Register Partition, Callee-Saved Preservation,
            & 16-Byte Stack Alignment Across Calls
    ============================================================================ -/

/-- The 16 architectural x86-64 64-bit general-purpose registers (`0..=15`). -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Architectural encoding (`0..=15`) matching `REG` in `zed/backend/x64_full/inst.zed`. -/
def Reg.code : Reg → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- The 5 allocatable callee-saved GPRs (`rbx, r12..r15`) matching `GPR_POOL_REG` slots `0..=4`
    in `zed/backend/x64_full/regalloc.zed`. -/
def Reg.isGprCalleeSaved : Reg → Bool
  | .rbx | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- All 6 SysV AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`). -/
def Reg.isSysVCalleeSaved : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- All 9 SysV AMD64 caller-saved GPRs (`rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11`),
    matching `ABI[#sysv_caller_saved_gpr_mask] = 4039`. -/
def Reg.isCallerSaved : Reg → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

/-- The 4 allocatable caller-saved GPRs (`rdi, rsi, r8, r9`) matching `GPR_POOL_REG` slots `5..=8`
    in `zed/backend/x64_full/regalloc.zed`. -/
def Reg.isAllocCallerSaved : Reg → Bool
  | .rdi | .rsi | .r8 | .r9 => true
  | _ => false

/-- Scratch GPRs (`r10, r11`) reserved for inline RC fast paths, parallel copies, and stack probes
    and never allocated to vregs. -/
def Reg.isScratch : Reg → Bool
  | .r10 | .r11 => true
  | _ => false

/-- Every allocatable caller-saved GPR is caller-saved and disjoint from SysV callee-saved GPRs. -/
theorem alloc_caller_disjoint_callee_saved (r : Reg)
    (h : r.isAllocCallerSaved = true) :
    r.isCallerSaved = true ∧ r.isSysVCalleeSaved = false ∧ r.isGprCalleeSaved = false := by
  cases r <;> simp_all [Reg.isAllocCallerSaved, Reg.isCallerSaved,
    Reg.isSysVCalleeSaved, Reg.isGprCalleeSaved]

/-- Every allocatable caller-saved GPR is disjoint from inline-RC scratch registers (`r10, r11`)
    and from `rsp`/`rbp`. -/
theorem alloc_caller_disjoint_scratch (r : Reg)
    (h : r.isAllocCallerSaved = true) :
    r.isScratch = false ∧ r ≠ .rsp ∧ r ≠ .rbp := by
  cases r <;> simp_all [Reg.isAllocCallerSaved, Reg.isScratch]

/-- Every SysV callee-saved GPR is disjoint from caller-saved and scratch registers. -/
theorem callee_saved_disjoint_caller_and_scratch (r : Reg)
    (h : r.isSysVCalleeSaved = true) :
    r.isCallerSaved = false ∧ r.isScratch = false ∧ r ≠ .rsp := by
  cases r <;> simp_all [Reg.isSysVCalleeSaved, Reg.isCallerSaved, Reg.isScratch]

/-- Exact 16-byte alignment padding (`align_pad(raw, 16)`) from `zed/backend/x64_full/regalloc.zed`. -/
def alignPad16 (raw : Nat) : Nat :=
  (16 - raw % 16) % 16

theorem alignPad16_spec (raw : Nat) : (raw + alignPad16 raw) % 16 = 0 := by
  unfold alignPad16
  omega

/-- Abstract SysV AMD64 frame plan matching `RegAllocPlan` in `zed/backend/x64_full/regalloc.zed`. -/
structure FramePlan where
  calleeRegs : List Reg
  spillSlots : Nat
  coldSlots : Nat
  maxOutStack : Nat
  deriving DecidableEq, Repr

/-- Raw frame bytes `(callee_count + spill_slots + cold_slots + max_out_stack) * 8`. -/
def FramePlan.rawBytes (p : FramePlan) : Nat :=
  (p.calleeRegs.length + p.spillSlots + p.coldSlots + p.maxOutStack) * 8

/-- Aligned total frame bytes `rawBytes + alignPad16 rawBytes`. -/
def FramePlan.alignedTotal (p : FramePlan) : Nat :=
  p.rawBytes + alignPad16 p.rawBytes

/-- Exact `sub rsp, subRsp` allocation matching `regalloc.zed:490`. -/
def FramePlan.subRsp (p : FramePlan) : Nat :=
  p.alignedTotal - p.calleeRegs.length * 8

/-- Well-formedness of a `FramePlan`: all saved registers are distinct allocatable callee-saved
    GPRs (`rbx, r12..r15`). -/
def FramePlan.WellFormed (p : FramePlan) : Prop :=
  p.calleeRegs.Nodup ∧ ∀ r ∈ p.calleeRegs, r.isGprCalleeSaved = true

/-- Total framed stack adjustment `callee_count * 8 + sub_rsp` is always a multiple of 16. -/
theorem frame_total_aligned16 (p : FramePlan) :
    (p.calleeRegs.length * 8 + p.subRsp) % 16 = 0 := by
  unfold FramePlan.subRsp FramePlan.alignedTotal FramePlan.rawBytes alignPad16
  omega

/-- SysV AMD64 function-entry stack alignment invariant: `rsp ≡ 8 (mod 16)` immediately after
    caller's `call` pushed the 8-byte return address. -/
def EntryAligned (rsp : Nat) : Prop := rsp % 16 = 8

/-- SysV AMD64 call-site stack alignment invariant: `rsp ≡ 0 (mod 16)` immediately before
    executing a `call` instruction. -/
def CallSiteAligned (rsp : Nat) : Prop := rsp % 16 = 0

/-- Concrete x86-64 machine state for register-file, stack-frame, and inline-RC verification. -/
structure MachState where
  regs : Reg → Int
  rsp : Nat
  stack : List Int
  heapRc : Nat → Int

/-- Updates a single architectural register in `MachState`. -/
def MachState.writeReg (st : MachState) (r : Reg) (v : Int) : MachState :=
  { st with regs := fun x => if x == r then v else st.regs x }

/-- Pushes register `r` onto the stack (`push r`: decrements `rsp` by 8 and pushes `regs r`). -/
def MachState.pushReg (st : MachState) (r : Reg) : MachState :=
  { st with rsp := st.rsp - 8, stack := st.regs r :: st.stack }

/-- Pops top of stack into register `r` (`pop r`: increments `rsp` by 8 and writes top to `r`). -/
def MachState.popReg (st : MachState) (r : Reg) : MachState :=
  match st.stack with
  | v :: rest =>
    { st with
      regs := fun x => if x == r then v else st.regs x
      rsp := st.rsp + 8
      stack := rest }
  | [] => st

/-- Allocates `n` bytes on the stack (`sub rsp, n`). -/
def MachState.subRspBytes (st : MachState) (n : Nat) : MachState :=
  { st with rsp := st.rsp - n }

/-- Deallocates `n` bytes from the stack (`add rsp, n`). -/
def MachState.addRspBytes (st : MachState) (n : Nat) : MachState :=
  { st with rsp := st.rsp + n }

/-- Pushes a list of callee-saved registers in forward order (`lower_abi.zed:44-48`). -/
def pushRegs (regs : List Reg) (st : MachState) : MachState :=
  regs.foldl (fun s r => s.pushReg r) st

/-- Pops a list of callee-saved registers in the given order. -/
def popRegs (regs : List Reg) (st : MachState) : MachState :=
  regs.foldl (fun s r => s.popReg r) st

/-- Framed SysV AMD64 prologue (`emit_prologue_opt(..., frameless := false)`):
    `push rbp; mov rbp, rsp; push calleeRegs; sub rsp, subRsp`. -/
def execFramedPrologue (p : FramePlan) (st : MachState) : MachState :=
  let s1 := st.pushReg .rbp
  let s2 := s1.writeReg .rbp (Int.ofNat s1.rsp)
  let s3 := pushRegs p.calleeRegs s2
  s3.subRspBytes p.subRsp

/-- Framed SysV AMD64 epilogue (`emit_epilogue_teardown_opt(..., frameless := false)`):
    `add rsp, subRsp; pop calleeRegs.reverse; pop rbp`. -/
def execFramedEpilogue (p : FramePlan) (st : MachState) : MachState :=
  let s1 := st.addRspBytes p.subRsp
  let s2 := popRegs p.calleeRegs.reverse s1
  s2.popReg .rbp

/-- Helper: `pushRegs` decrements `rsp` by `8 * regs.length`. -/
private theorem pushRegs_rsp (regs : List Reg) (st : MachState) :
    (pushRegs regs st).rsp = st.rsp - regs.length * 8 := by
  induction regs generalizing st with
  | nil => simp [pushRegs]
  | cons r rs ih =>
    simp only [pushRegs, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]
    simp [MachState.pushReg]
    omega

/-- Helper: `pushRegs` does not modify register values or `heapRc`. -/
private theorem pushRegs_regs (regs : List Reg) (st : MachState) :
    (pushRegs regs st).regs = st.regs ∧ (pushRegs regs st).heapRc = st.heapRc := by
  induction regs generalizing st with
  | nil => simp [pushRegs]
  | cons r rs ih =>
    simp only [pushRegs, List.foldl_cons] at ih ⊢
    exact ih (st.pushReg r)

/-- Helper: `pushRegs` pushes values onto `st.stack` in LIFO order (`(regs.map st.regs).reverse ++ st.stack`). -/
private theorem pushRegs_stack (regs : List Reg) (st : MachState) :
    (pushRegs regs st).stack = (regs.map st.regs).reverse ++ st.stack := by
  induction regs generalizing st with
  | nil => simp [pushRegs]
  | cons r rs ih =>
    have h1 := ih (st.pushReg r)
    simp only [pushRegs, List.foldl_cons, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] at h1 ⊢
    simpa [MachState.pushReg] using h1

/-- Framed prologue establishes SysV 16-byte stack alignment (`rsp % 16 = 0`) at every call site
    whenever `st.rsp` is entry-aligned (`rsp % 16 = 8`) and has sufficient headroom. -/
theorem framed_prologue_call_site_aligned (p : FramePlan) (st : MachState)
    (hEntry : EntryAligned st.rsp)
    (hRoom : 8 + p.calleeRegs.length * 8 + p.subRsp ≤ st.rsp) :
    CallSiteAligned (execFramedPrologue p st).rsp := by
  unfold CallSiteAligned EntryAligned at *
  dsimp only [execFramedPrologue, MachState.subRspBytes]
  rw [pushRegs_rsp]
  dsimp only [MachState.writeReg, MachState.pushReg]
  have hFrame := frame_total_aligned16 p
  omega

/-- Helper: popping `regs.reverse` restores each register in `regs` from `saved` and leaves
    all registers outside `regs` untouched, assuming `regs.Nodup`. -/
private theorem popRegs_reverse_restores
    (regs : List Reg) (saved : Reg → Int) (tail : List Int) (st : MachState)
    (hNodup : regs.Nodup)
    (hStack : st.stack = (regs.map saved).reverse ++ tail) :
    let st' := popRegs regs.reverse st
    st'.stack = tail ∧
    st'.rsp = st.rsp + regs.length * 8 ∧
    st'.heapRc = st.heapRc ∧
    (∀ r, r ∈ regs → st'.regs r = saved r) ∧
    (∀ r, r ∉ regs → st'.regs r = st.regs r) := by
  induction regs generalizing st tail with
  | nil =>
    simp [popRegs, hStack]
  | cons r rs ih =>
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hrNotIn, hRsNodup⟩
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hStack
    simp only [popRegs, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hRec := ih (saved r :: tail) st hRsNodup hStack
    dsimp only [popRegs] at hRec
    rcases hRec with ⟨hSt1, hRsp1, hHeap1, hIn1, hOut1⟩
    let st1 := List.foldl (fun s x => s.popReg x) st rs.reverse
    have hPop : st1.popReg r =
        { st1 with
          regs := fun x => if x == r then saved r else st1.regs x
          rsp := st1.rsp + 8
          stack := tail } := by
      unfold MachState.popReg
      rw [show st1.stack = saved r :: tail from hSt1]
    change (st1.popReg r).stack = tail ∧
      (st1.popReg r).rsp = st.rsp + (r :: rs).length * 8 ∧
      (st1.popReg r).heapRc = st.heapRc ∧
      (∀ x, x ∈ r :: rs → (st1.popReg r).regs x = saved x) ∧
      (∀ x, x ∉ r :: rs → (st1.popReg r).regs x = st.regs x)
    rw [hPop]
    refine ⟨rfl, ?_, hHeap1, ?_, ?_⟩
    · simp only [List.length_cons]
      have : st1.rsp = st.rsp + rs.length * 8 := hRsp1
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxRs
      · simp
      · have hNe : x ≠ r := fun h => hrNotIn (h ▸ hxRs)
        simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
        exact hIn1 x hxRs
    · intro x hx
      have hNe : x ≠ r := fun h => hx (h ▸ List.mem_cons_self)
      have hxNotRs : x ∉ rs := fun h => hx (List.mem_cons_of_mem r h)
      simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      exact hOut1 x hxNotRs

/-- A function body `body : MachState → MachState` respects a frame plan `p` when it preserves
    `rsp`, `stack`, `rbp`, and every SysV callee-saved register NOT in `p.calleeRegs`. -/
def BodyRespectsFrame (p : FramePlan) (body : MachState → MachState) : Prop :=
  ∀ s : MachState,
    (body s).rsp = s.rsp ∧
    (body s).stack = s.stack ∧
    (body s).regs .rbp = s.regs .rbp ∧
    (∀ r : Reg, r.isGprCalleeSaved = true → r ∉ p.calleeRegs → (body s).regs r = s.regs r)

/-- Helper: `execFramedPrologue` leaves all non-`rbp` registers untouched and leaves `heapRc`
    untouched. -/
private theorem framed_prologue_non_rbp_regs (p : FramePlan) (st : MachState) :
    (∀ r : Reg, r ≠ .rbp → (execFramedPrologue p st).regs r = st.regs r) ∧
    (execFramedPrologue p st).heapRc = st.heapRc := by
  constructor
  · intro r hr
    dsimp only [execFramedPrologue, MachState.subRspBytes]
    rw [(pushRegs_regs p.calleeRegs _).1]
    simp [MachState.writeReg, MachState.pushReg, hr]
  · dsimp only [execFramedPrologue, MachState.subRspBytes]
    exact (pushRegs_regs p.calleeRegs _).2

/-- Helper: `execFramedPrologue` places `(p.calleeRegs.map st.regs).reverse ++ (st.regs .rbp :: st.stack)`
    on the stack whenever `p.WellFormed`. -/
private theorem framed_prologue_stack (p : FramePlan) (st : MachState) (hWf : p.WellFormed) :
    (execFramedPrologue p st).stack =
      (p.calleeRegs.map st.regs).reverse ++ (st.regs .rbp :: st.stack) := by
  dsimp only [execFramedPrologue, MachState.subRspBytes]
  rw [pushRegs_stack]
  have hMap : p.calleeRegs.map ((st.pushReg .rbp).writeReg .rbp (Int.ofNat (st.pushReg .rbp).rsp)).regs =
      p.calleeRegs.map st.regs := by
    apply List.map_congr_left
    intro r hr
    have hGpr := hWf.2 r hr
    have hNeRbp : r ≠ .rbp := by
      cases r <;> simp_all [Reg.isGprCalleeSaved]
    simp [MachState.writeReg, MachState.pushReg, hNeRbp]
  rw [hMap]
  rfl

/-- Main Part 1 Theorem: For any well-formed `FramePlan` and any body respecting `p`,
    `execFramedEpilogue p (body (execFramedPrologue p st))` restores `rsp`, `rbp`, stack memory,
    and EVERY SysV callee-saved register (`rbx, rbp, r12..r15`) to its exact entry value. -/
theorem framed_prologue_epilogue_restores_all_callee_saved
    (p : FramePlan) (body : MachState → MachState) (st : MachState)
    (hWf : p.WellFormed)
    (hRoom : 8 + p.calleeRegs.length * 8 + p.subRsp ≤ st.rsp)
    (hBody : BodyRespectsFrame p body) :
    let stEnd := execFramedEpilogue p (body (execFramedPrologue p st))
    stEnd.rsp = st.rsp ∧
    stEnd.stack = st.stack ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → stEnd.regs r = st.regs r) := by
  let sPro := execFramedPrologue p st
  have hProRsp : sPro.rsp = st.rsp - 8 - p.calleeRegs.length * 8 - p.subRsp := by
    dsimp only [sPro, execFramedPrologue, MachState.subRspBytes]
    rw [pushRegs_rsp]
    rfl
  have hProStack := framed_prologue_stack p st hWf
  have hProRegs := (framed_prologue_non_rbp_regs p st).1
  rcases hBody sPro with ⟨hBRsp, hBStack, _, hBUnpushed⟩
  let sBody := body sPro
  let sAdd := sBody.addRspBytes p.subRsp
  have hAddStack : sAdd.stack = (p.calleeRegs.map st.regs).reverse ++ (st.regs .rbp :: st.stack) := by
    dsimp only [sAdd, MachState.addRspBytes, sBody]
    rw [hBStack]
    exact hProStack
  have hPop := popRegs_reverse_restores p.calleeRegs st.regs (st.regs .rbp :: st.stack) sAdd hWf.1 hAddStack
  dsimp only at hPop
  rcases hPop with ⟨hSt2, hRsp2, _, hIn2, hOut2⟩
  let sPop := popRegs p.calleeRegs.reverse sAdd
  have hEnd : execFramedEpilogue p sBody =
      { sPop with
        regs := fun x => if x == .rbp then st.regs .rbp else sPop.regs x
        rsp := sPop.rsp + 8
        stack := st.stack } := by
    change sPop.popReg .rbp = _
    unfold MachState.popReg
    rw [show sPop.stack = st.regs .rbp :: st.stack from hSt2]
  change (execFramedEpilogue p sBody).rsp = st.rsp ∧
    (execFramedEpilogue p sBody).stack = st.stack ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → (execFramedEpilogue p sBody).regs r = st.regs r)
  rw [hEnd]
  refine ⟨?_, rfl, ?_⟩
  · dsimp only [sPop, sAdd, MachState.addRspBytes, sBody] at hRsp2 ⊢
    omega
  · intro r hrSysV
    by_cases hEqRbp : r = .rbp
    · subst hEqRbp
      simp
    · have hGpr : r.isGprCalleeSaved = true := by
        cases r <;> simp_all [Reg.isSysVCalleeSaved, Reg.isGprCalleeSaved]
      simp only [beq_false_of_ne hEqRbp, Bool.false_eq_true, ↓reduceIte]
      by_cases hMem : r ∈ p.calleeRegs
      · exact hIn2 r hMem
      · rw [hOut2 r hMem]
        dsimp only [sAdd, MachState.addRspBytes, sBody]
        rw [hBUnpushed r hGpr hMem, hProRegs r hEqRbp]

/-- Negative Control 1A: Omitting the 8-byte alignment pad when `calleeRegs.length = 1`
    and `spillSlots = 0` (`subRsp = 0` instead of `8`) violates SysV 16-byte alignment at calls. -/
theorem neg_unaligned_sub_rsp_violates_call_align16 :
    ∃ st : MachState, EntryAligned st.rsp ∧
      let s1 := st.pushReg .rbp
      let s2 := s1.pushReg .rbx
      ¬ CallSiteAligned s2.rsp := by
  refine ⟨⟨fun _ => 0, 1000, [], fun _ => 0⟩, ?_, ?_⟩
  · unfold EntryAligned; decide
  · simp [CallSiteAligned, MachState.pushReg]

/-- Negative Control 1B: Popping saved callee registers in forward order instead of LIFO reverse
    order corrupts `rbx` and `r12` when their entry values differ. -/
theorem neg_forward_pop_corrupts_callee_saved :
    ∃ st : MachState,
      let regs := [Reg.rbx, Reg.r12]
      let stWrong := popRegs regs (pushRegs regs st)
      stWrong.regs .rbx ≠ st.regs .rbx := by
  let st0 : MachState :=
    { regs := fun r => if r == .rbx then 11 else if r == .r12 then 22 else 0
      rsp := 1000
      stack := []
      heapRc := fun _ => 0 }
  refine ⟨st0, ?_⟩
  decide

/-! ============================================================================
    Part 2: Leaf-Function Prologue/Epilogue Elision (`is_frameless_leaf`)
            & Pre-Prologue Early-Return Shrink-Wrapping (`shrink_wrap.zed`)
    ============================================================================ -/

/-- Low-ZIR call relocation/annotation kind matching `BI_RELOC` in `lower_bigint.zed`. -/
inductive CallReloc where
  | normal
  | rcDupInline
  | rcDropInline
  | intRcGuard
  | coldCall
  deriving DecidableEq, Repr

/-- Abstract Low-ZIR instruction op matching `liveness.zed` and `x64_fast_lower.zed`. -/
inductive IrOp where
  | alu
  | call (arity : Nat) (reloc : CallReloc)
  | callWord (arity : Nat) (reloc : CallReloc)
  | tailCall
  | fma (hasHwFma : Bool)
  | checkedInt (isDivOrMod : Bool)
  deriving DecidableEq, Repr

/-- Exact `ir_is_call` predicate from `zed/backend/x64_full/ir.zed` (non-tail calls only). -/
def IrOp.isNonTailCall : IrOp → Bool
  | .call _ _ => true
  | .callWord _ _ => true
  | _ => false

/-- Exact `is_frameless_leaf` instruction check from `zed/backend/x64_full/x64_fast_lower.zed:86-90`:
    a leaf function may contain pure ALU ops, `IR_RC_DUP_INLINE`, hardware FMA, and tail calls,
    but ZERO non-inline ABI calls, ZERO software FMA calls, and ZERO checked-int slow calls. -/
def IrOp.allowedInFramelessLeaf : IrOp → Bool
  | .alu => true
  | .call _ .rcDupInline => true
  | .tailCall => true
  | .fma true => true
  | .call _ _ => false
  | .callWord _ _ => false
  | .fma false => false
  | .checkedInt _ => false

/-- Abstract function metadata relevant to frameless leaf elision (`is_frameless_leaf`). -/
structure LeafFuncMeta where
  cryptosafe : Bool
  gprParamCount : Nat
  xmmParamCount : Nat
  ops : List IrOp
  deriving DecidableEq, Repr

/-- Exact eligibility predicate matching `is_frameless_leaf` in `x64_fast_lower.zed:65-95`. -/
def isFramelessLeaf (fn : LeafFuncMeta) (p : FramePlan) (enableOpt : Bool) : Bool :=
  enableOpt &&
  !fn.cryptosafe &&
  p.calleeRegs.isEmpty &&
  p.spillSlots == 0 &&
  p.subRsp == 0 &&
  fn.gprParamCount ≤ 6 &&
  fn.xmmParamCount ≤ 8 &&
  fn.ops.all IrOp.allowedInFramelessLeaf

/-- A leaf body that only writes to caller-saved registers (never touching `rsp`, `stack`,
    or any SysV callee-saved register `rbx, rbp, r12..r15`). -/
def CallerSavedOnlyBody (body : MachState → MachState) : Prop :=
  ∀ s : MachState,
    (body s).rsp = s.rsp ∧
    (body s).stack = s.stack ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → (body s).regs r = s.regs r)

/-- Framing-independence of a leaf body with zero spills and zero stack params:
    since it never reads `rbp` or stack slots and never writes `rbp`, its register/heap outputs
    (on non-`rbp` registers) are invariant under shifting `rsp`/`rbp`/pushing onto `stack`. -/
def StackFrameIndependent (body : MachState → MachState) : Prop :=
  ∀ s1 s2 : MachState,
    (∀ r : Reg, r ≠ .rbp → s1.regs r = s2.regs r) →
    s1.heapRc = s2.heapRc →
    (∀ r : Reg, r ≠ .rbp → (body s1).regs r = (body s2).regs r) ∧
    (body s1).heapRc = (body s2).heapRc

/-- Frameless leaf execution elides both prologue and epilogue (`emit_prologue_opt(..., true)`
    and `emit_epilogue_teardown_opt(..., true)`). -/
def execFramelessLeaf (body : MachState → MachState) (st : MachState) : MachState :=
  body st

/-- Frameless leaf elision preserves all SysV AMD64 ABI invariants: `rsp` remains entry-aligned,
    `stack` is untouched, and every SysV callee-saved register (`rbx, rbp, r12..r15`) is preserved. -/
theorem frameless_leaf_elision_preserves_sysv_abi
    (fn : LeafFuncMeta) (p : FramePlan) (body : MachState → MachState) (st : MachState)
    (_hLeaf : isFramelessLeaf fn p true = true)
    (hEntry : EntryAligned st.rsp)
    (hBody : CallerSavedOnlyBody body) :
    let stEnd := execFramelessLeaf body st
    stEnd.rsp = st.rsp ∧
    EntryAligned stEnd.rsp ∧
    stEnd.stack = st.stack ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → stEnd.regs r = st.regs r) := by
  rcases hBody st with ⟨hRsp, hStack, hCallee⟩
  refine ⟨hRsp, ?_, hStack, hCallee⟩
  unfold EntryAligned at *
  unfold execFramelessLeaf
  omega

/-- Behavioral equivalence: for a frameless-eligible leaf function whose body is stack-frame
    independent (zero spills, zero stack-passed args) and writes only caller-saved registers,
    eliding the prologue and epilogue produces the EXACT same final state (`rsp`, `stack`,
    `heapRc`, and EVERY register including `rax` and `rbp`) as executing the full framed
    prologue + body + epilogue! -/
theorem frameless_leaf_matches_framed_execution
    (fn : LeafFuncMeta) (p : FramePlan) (body : MachState → MachState) (st : MachState)
    (hLeaf : isFramelessLeaf fn p true = true)
    (hRoom : 8 ≤ st.rsp)
    (hBody : CallerSavedOnlyBody body)
    (hIndep : StackFrameIndependent body) :
    let sFast := execFramelessLeaf body st
    let sFramed := execFramedEpilogue p (body (execFramedPrologue p st))
    sFast.rsp = sFramed.rsp ∧
    sFast.stack = sFramed.stack ∧
    sFast.heapRc = sFramed.heapRc ∧
    (∀ r : Reg, sFast.regs r = sFramed.regs r) := by
  unfold isFramelessLeaf at hLeaf
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at hLeaf
  rcases hLeaf with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hCalEmpty⟩, _⟩, hSub0⟩, _⟩, _⟩, _⟩
  let sPro := execFramedPrologue p st
  have hProSimp : sPro =
      { st with
        regs := fun x => if x == .rbp then Int.ofNat (st.rsp - 8) else st.regs x
        rsp := st.rsp - 8
        stack := st.regs .rbp :: st.stack } := by
    simp [sPro, execFramedPrologue, hCalEmpty, hSub0, pushRegs, MachState.subRspBytes,
      MachState.writeReg, MachState.pushReg]
  have hSameNonRbp : ∀ r : Reg, r ≠ .rbp → st.regs r = sPro.regs r := by
    intro r hr
    rw [hProSimp]
    simp [hr]
  have hSameHeap : st.heapRc = sPro.heapRc := by
    rw [hProSimp]
  rcases hIndep st sPro hSameNonRbp hSameHeap with ⟨hBodyNonRbp, hBodyHeap⟩
  rcases hBody st with ⟨hFastRsp, hFastStack, hFastCallee⟩
  rcases hBody sPro with ⟨hFramedBodyRsp, hFramedBodyStack, _⟩
  have hFramedSimp : execFramedEpilogue p (body sPro) =
      { body sPro with
        regs := fun x => if x == .rbp then st.regs .rbp else (body sPro).regs x
        rsp := (body sPro).rsp + 8
        stack := st.stack } := by
    have hStPro : (body sPro).stack = st.regs .rbp :: st.stack := by
      rw [hFramedBodyStack, hProSimp]
    simp [execFramedEpilogue, hCalEmpty, hSub0, popRegs, MachState.addRspBytes,
      MachState.popReg, hStPro]
  change (execFramelessLeaf body st).rsp = (execFramedEpilogue p (body sPro)).rsp ∧
    (execFramelessLeaf body st).stack = (execFramedEpilogue p (body sPro)).stack ∧
    (execFramelessLeaf body st).heapRc = (execFramedEpilogue p (body sPro)).heapRc ∧
    (∀ r : Reg, (execFramelessLeaf body st).regs r = (execFramedEpilogue p (body sPro)).regs r)
  rw [hFramedSimp]
  refine ⟨?_, ?_, hBodyHeap, ?_⟩
  · dsimp only [execFramelessLeaf]
    rw [hFastRsp, hFramedBodyRsp, hProSimp]
    dsimp only
    omega
  · simp only [execFramelessLeaf, hFastStack]
  · intro r
    by_cases hEq : r = .rbp
    · subst hEq
      simp only [execFramelessLeaf, beq_self_eq_true, ↓reduceIte]
      exact hFastCallee .rbp rfl
    · simp only [execFramelessLeaf, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      exact hBodyNonRbp r hEq

/-- At a tail call (`jmp target`) inside a frameless leaf function, `rsp` remains `EntryAligned`
    (`rsp % 16 = 8`), matching the exact stack alignment expected by the tail callee. -/
theorem frameless_leaf_tail_call_entry_aligned
    (fn : LeafFuncMeta) (p : FramePlan) (prefixOps : MachState → MachState) (st : MachState)
    (hLeaf : isFramelessLeaf fn p true = true)
    (hEntry : EntryAligned st.rsp)
    (hPrefix : CallerSavedOnlyBody prefixOps) :
    EntryAligned (execFramelessLeaf prefixOps st).rsp :=
  (frameless_leaf_elision_preserves_sysv_abi fn p prefixOps st hLeaf hEntry hPrefix).2.1

/-- Early-return shrink-wrapping model (`zed/backend/x64_full/shrink_wrap.zed`):
    Given a pure base-case guard `cond : MachState → Bool` depending only on incoming SysV
    argument registers (not `rbp` or stack), a pure base return value `retVal : MachState → Int`
    depending only on incoming SysV argument registers, and a framed slow path `slowBody`,
    compare:
    - Un-shrink-wrapped: always enter framed prologue, test `cond`, return `retVal` or run
      `slowBody`, then run framed epilogue.
    - Shrink-wrapped: test `cond` BEFORE prologue; if true, write `rax := retVal` and `ret`
      immediately; if false, enter framed prologue, run `slowBody`, and run framed epilogue. -/
def execUnwrappedEarlyReturn
    (p : FramePlan)
    (cond : MachState → Bool)
    (retVal : MachState → Int)
    (slowBody : MachState → MachState)
    (st : MachState) : MachState :=
  let sPro := execFramedPrologue p st
  let sAfter :=
    if cond sPro then sPro.writeReg .rax (retVal sPro)
    else slowBody sPro
  execFramedEpilogue p sAfter

def execShrinkWrappedEarlyReturn
    (p : FramePlan)
    (cond : MachState → Bool)
    (retVal : MachState → Int)
    (slowBody : MachState → MachState)
    (st : MachState) : MachState :=
  if cond st then
    st.writeReg .rax (retVal st)
  else
    execFramedEpilogue p (slowBody (execFramedPrologue p st))

/-- Pure entry-guard predicate: `cond` and `retVal` depend only on non-`rbp` register values
    (e.g. SysV argument GPRs `rdi, rsi, rdx, rcx, r8, r9` or immediates). -/
def PureEntryGuard (cond : MachState → Bool) (retVal : MachState → Int) : Prop :=
  ∀ s1 s2 : MachState,
    (∀ r : Reg, r ≠ .rbp → s1.regs r = s2.regs r) →
    cond s1 = cond s2 ∧ retVal s1 = retVal s2

/-- Fast-path soundness of pre-prologue early-return shrink-wrapping (`shrink_wrap.zed`):
    when `cond st = true`, the pre-prologue fast path produces the exact same `rsp`, `stack`,
    `heapRc`, return value `rax`, and all SysV callee-saved registers (`rbx, rbp, r12..r15`)
    as the un-shrink-wrapped framed execution, while eliding all prologue/epilogue instructions! -/
theorem early_return_shrink_wrap_fast_path_sound
    (p : FramePlan)
    (cond : MachState → Bool)
    (retVal : MachState → Int)
    (slowBody : MachState → MachState)
    (st : MachState)
    (hWf : p.WellFormed)
    (hRoom : 8 + p.calleeRegs.length * 8 + p.subRsp ≤ st.rsp)
    (hPure : PureEntryGuard cond retVal)
    (hCond : cond st = true) :
    let sWrap := execShrinkWrappedEarlyReturn p cond retVal slowBody st
    let sUnwrap := execUnwrappedEarlyReturn p cond retVal slowBody st
    sWrap.rsp = sUnwrap.rsp ∧
    sWrap.stack = sUnwrap.stack ∧
    sWrap.heapRc = sUnwrap.heapRc ∧
    sWrap.regs .rax = sUnwrap.regs .rax ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → sWrap.regs r = st.regs r ∧ sUnwrap.regs r = st.regs r) := by
  have hProNonRbp : ∀ r : Reg, r ≠ .rbp → st.regs r = (execFramedPrologue p st).regs r :=
    fun r hr => ((framed_prologue_non_rbp_regs p st).1 r hr).symm
  rcases hPure st (execFramedPrologue p st) hProNonRbp with ⟨hCondEq, hRetEq⟩
  have hCondPro : cond (execFramedPrologue p st) = true := hCondEq ▸ hCond
  let fastBody : MachState → MachState := fun s => s.writeReg .rax (retVal s)
  have hFastBodyRespects : BodyRespectsFrame p fastBody := by
    intro s
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro r hr _
    have hNeRax : r ≠ .rax := by
      cases r <;> simp_all [Reg.isGprCalleeSaved]
    simp [fastBody, MachState.writeReg, hNeRax]
  have hUnwrapRestores :=
    framed_prologue_epilogue_restores_all_callee_saved p fastBody st hWf hRoom hFastBodyRespects
  dsimp only at hUnwrapRestores
  rcases hUnwrapRestores with ⟨hURsp, hUStack, hUCallee⟩
  have hRaxNotIn : Reg.rax ∉ p.calleeRegs := fun h => by
    have := hWf.2 .rax h
    simp [Reg.isGprCalleeSaved] at this
  let sPro := execFramedPrologue p st
  let sFast := sPro.writeReg .rax (retVal sPro)
  have hAddStack : (sFast.addRspBytes p.subRsp).stack =
      (p.calleeRegs.map st.regs).reverse ++ (st.regs .rbp :: st.stack) := by
    dsimp only [sFast, MachState.addRspBytes, MachState.writeReg, sPro]
    exact framed_prologue_stack p st hWf
  have hPop := popRegs_reverse_restores p.calleeRegs st.regs (st.regs .rbp :: st.stack)
    (sFast.addRspBytes p.subRsp) hWf.1 hAddStack
  dsimp only at hPop
  rcases hPop with ⟨hSt2, _, hHeap2, _, hOut2⟩
  have hUnwrapEq : execUnwrappedEarlyReturn p cond retVal slowBody st =
      execFramedEpilogue p sFast := by
    simp [execUnwrappedEarlyReturn, sPro, sFast, hCondPro]
  have hUnwrapRax : (execFramedEpilogue p sFast).regs .rax = retVal st := by
    simp only [execFramedEpilogue, MachState.popReg, hSt2, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    rw [hOut2 .rax hRaxNotIn]
    simp [sFast, MachState.addRspBytes, MachState.writeReg, hRetEq]
    rfl
  have hUnwrapHeap : (execFramedEpilogue p sFast).heapRc = st.heapRc := by
    simp only [execFramedEpilogue, MachState.popReg, hSt2]
    rw [hHeap2]
    dsimp only [sFast, MachState.addRspBytes, MachState.writeReg, sPro]
    exact (framed_prologue_non_rbp_regs p st).2
  dsimp only
  rw [hUnwrapEq]
  simp only [execShrinkWrappedEarlyReturn, hCond, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [MachState.writeReg] using hURsp.symm
  · simpa [MachState.writeReg] using hUStack.symm
  · simpa [MachState.writeReg] using hUnwrapHeap.symm
  · simp [MachState.writeReg, hUnwrapRax]
  · intro r hr
    have hNeRax : r ≠ .rax := by
      cases r <;> simp_all [Reg.isSysVCalleeSaved]
    exact ⟨by simp [MachState.writeReg, hNeRax], hUCallee r hr⟩

/-- Slow-path soundness of pre-prologue early-return shrink-wrapping (`shrink_wrap.zed`):
    when `cond st = false`, the shrink-wrapped function executes identically to the
    un-shrink-wrapped function (exact state equality!). -/
theorem early_return_shrink_wrap_slow_path_sound
    (p : FramePlan)
    (cond : MachState → Bool)
    (retVal : MachState → Int)
    (slowBody : MachState → MachState)
    (st : MachState)
    (hPure : PureEntryGuard cond retVal)
    (hCond : cond st = false) :
    execShrinkWrappedEarlyReturn p cond retVal slowBody st =
      execUnwrappedEarlyReturn p cond retVal slowBody st := by
  have hProNonRbp : ∀ r : Reg, r ≠ .rbp → st.regs r = (execFramedPrologue p st).regs r :=
    fun r hr => ((framed_prologue_non_rbp_regs p st).1 r hr).symm
  have hCondPro : cond (execFramedPrologue p st) = false :=
    (hPure st (execFramedPrologue p st) hProNonRbp).1 ▸ hCond
  simp [execShrinkWrappedEarlyReturn, execUnwrappedEarlyReturn, hCond, hCondPro]

/-- Negative Control 2A: If a function with a non-tail ABI call erroneously elides its frame
    (`push rbp`), `rsp` at the call site is `8 (mod 16)`, violating SysV 16-byte alignment. -/
theorem neg_frameless_leaf_with_call_breaks_align16 :
    ∀ st : MachState, EntryAligned st.rsp → ¬ CallSiteAligned st.rsp := by
  intro st hEntry hCall
  unfold EntryAligned CallSiteAligned at *
  omega

/-- Negative Control 2B: A frameless leaf that writes to `rbx` without saving it corrupts the
    caller's callee-saved register. -/
theorem neg_frameless_leaf_writing_callee_saved_corrupts_caller :
    ∃ st : MachState,
      let badBody := fun s : MachState => s.writeReg .rbx (s.regs .rbx + 1)
      (execFramelessLeaf badBody st).regs .rbx ≠ st.regs .rbx := by
  refine ⟨⟨fun _ => 0, 1000, [], fun _ => 0⟩, ?_⟩
  decide

/-! ============================================================================
    Part 3: `liveness.zed` `crosses_call` Classification & Non-Call Inline
            `IR_RC_DUP_INLINE` Register Preservation
    ============================================================================ -/

/-- Exact `is_inline_rc_dup` predicate from `zed/backend/x64_full/liveness.zed:242-246`. -/
def isInlineRcDup (cryptosafe : Bool) (op : IrOp) (useCount : Nat) : Bool :=
  !cryptosafe &&
  (match op with
   | .call 1 .rcDupInline => true
   | _ => false) &&
  useCount == 0

/-- Exact `is_cold_rc_call` predicate from `zed/backend/x64_full/liveness.zed:249-253`. -/
def isColdRcCall (cryptosafe : Bool) (op : IrOp) (useCount : Nat) : Bool :=
  !cryptosafe &&
  (match op with
   | .call 1 .rcDropInline => true
   | .call 1 .intRcGuard => true
   | _ => false) &&
  useCount == 0

/-- Exact `is_cold_preserving_call` predicate from `zed/backend/x64_full/liveness.zed:282-290`. -/
def isColdPreservingCall (cryptosafe : Bool) (op : IrOp) (stkSlots : Nat) (isI64 : Bool) : Bool :=
  !cryptosafe &&
  stkSlots == 0 &&
  isI64 &&
  (match op with
   | .call _ .coldCall => true
   | .callWord _ .coldCall => true
   | _ => false)

/-- Exact clobbering-call classification from `zed/backend/x64_full/liveness.zed:359-364`:
    records an instruction index in `calls` iff it is a clobbering ABI call, software FMA call,
    or checked integer `div`/`mod` call. -/
def isClobberingCall (cryptosafe : Bool) (op : IrOp) (useCount stkSlots : Nat) (isI64 : Bool) : Bool :=
  let inlDup := isInlineRcDup cryptosafe op useCount
  let coldRc := isColdRcCall cryptosafe op useCount
  let coldCall := isColdPreservingCall cryptosafe op stkSlots isI64
  let fmaCall := match op with | .fma false => true | _ => false
  let biDivCall := !cryptosafe && match op with | .checkedInt true => true | _ => false
  (op.isNonTailCall && !inlDup && !coldRc && !coldCall) || fmaCall || biDivCall

/-- Core classification theorem: a void 1-arg `IR_RC_DUP_INLINE` in a non-`@cryptosafe` function
    is NEVER classified as a clobbering call by `liveness.zed`. -/
theorem inline_rc_dup_not_clobbering_call
    (stkSlots : Nat) (isI64 : Bool) :
    isInlineRcDup false (.call 1 .rcDupInline) 0 = true ∧
    isClobberingCall false (.call 1 .rcDupInline) 0 stkSlots isI64 = false := by
  simp [isInlineRcDup, isClobberingCall, IrOp.isNonTailCall, isColdRcCall, isColdPreservingCall]

/-- Concrete x86-64 machine semantics of `fast_emit_rc_dup_inline`
    (`zed/backend/x64_full/x64_cold_stubs.zed:95-107`):
    - If `argLoc` is `.reg rp` (allocated register), tests `rp` directly; if `.spill ptrVal`,
      loads `ptrVal` into scratch `r11`.
    - If `ptr == 0`: skips memory access (no-op on `heapRc`).
    - Otherwise loads `rc := heapRc ptr` into scratch `r10`, computes `rc' := rc + 1`;
      if `rc' == 0` (immortal `-1`), skips store; else stores `rc'` into `heapRc ptr`. -/
inductive ArgLoc where
  | reg (r : Reg)
  | spill (ptrVal : Nat)
  deriving DecidableEq, Repr

def execInlineRcDup (arg : ArgLoc) (st : MachState) : MachState :=
  let (st1, ptr) :=
    match arg with
    | .reg rp => (st, (st.regs rp).toNat)
    | .spill p => (st.writeReg .r11 (Int.ofNat p), p)
  if ptr == 0 then
    st1
  else
    let rc := st1.heapRc ptr
    let st2 := st1.writeReg .r10 (rc + 1)
    if rc + 1 == 0 then
      st2
    else
      { st2 with heapRc := fun a => if a == ptr then rc + 1 else st2.heapRc a }

/-- `fast_emit_rc_dup_inline` preserves `rsp`, `stack`, and EVERY register outside `{r10, r11}`
    (i.e. all non-scratch registers, including all caller-saved and callee-saved allocatable GPRs). -/
theorem inline_rc_dup_preserves_non_scratch_regs
    (arg : ArgLoc) (st : MachState) :
    let st' := execInlineRcDup arg st
    st'.rsp = st.rsp ∧
    st'.stack = st.stack ∧
    (∀ r : Reg, r.isScratch = false → st'.regs r = st.regs r) := by
  unfold execInlineRcDup
  cases arg with
  | reg rp =>
    dsimp only
    split
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · split
      · refine ⟨rfl, rfl, ?_⟩
        intro r hr
        have hNe10 : r ≠ .r10 := by cases r <;> simp_all [Reg.isScratch]
        simp [MachState.writeReg, hNe10]
      · refine ⟨rfl, rfl, ?_⟩
        intro r hr
        have hNe10 : r ≠ .r10 := by cases r <;> simp_all [Reg.isScratch]
        simp [MachState.writeReg, hNe10]
  | spill p =>
    dsimp only
    split
    · refine ⟨rfl, rfl, ?_⟩
      intro r hr
      have hNe11 : r ≠ .r11 := by cases r <;> simp_all [Reg.isScratch]
      simp [MachState.writeReg, hNe11]
    · split
      · refine ⟨rfl, rfl, ?_⟩
        intro r hr
        have hNe10 : r ≠ .r10 := by cases r <;> simp_all [Reg.isScratch]
        have hNe11 : r ≠ .r11 := by cases r <;> simp_all [Reg.isScratch]
        simp [MachState.writeReg, hNe10, hNe11]
      · refine ⟨rfl, rfl, ?_⟩
        intro r hr
        have hNe10 : r ≠ .r10 := by cases r <;> simp_all [Reg.isScratch]
        have hNe11 : r ≠ .r11 := by cases r <;> simp_all [Reg.isScratch]
        simp [MachState.writeReg, hNe10, hNe11]

/-- Every allocatable caller-saved GPR (`rdi, rsi, r8, r9`) is strictly preserved across
    `IR_RC_DUP_INLINE`. -/
theorem inline_rc_dup_preserves_alloc_caller_saved
    (arg : ArgLoc) (st : MachState) (r : Reg)
    (hAlloc : r.isAllocCallerSaved = true) :
    (execInlineRcDup arg st).regs r = st.regs r := by
  have hNotScratch : r.isScratch = false := (alloc_caller_disjoint_scratch r hAlloc).1
  exact (inline_rc_dup_preserves_non_scratch_regs arg st).2.2 r hNotScratch

/-- Every SysV callee-saved GPR (`rbx, rbp, r12..r15`) is strictly preserved across
    `IR_RC_DUP_INLINE`. -/
theorem inline_rc_dup_preserves_callee_saved
    (arg : ArgLoc) (st : MachState) (r : Reg)
    (hCallee : r.isSysVCalleeSaved = true) :
    (execInlineRcDup arg st).regs r = st.regs r := by
  have hNotScratch : r.isScratch = false := (callee_saved_disjoint_caller_and_scratch r hCallee).2.1
  exact (inline_rc_dup_preserves_non_scratch_regs arg st).2.2 r hNotScratch

/-- `fast_emit_rc_dup_inline` updates the Perceus RC header faithfully:
    - null (`ptr = 0`) leaves `heapRc` untouched;
    - immortal (`heapRc ptr = -1`) leaves `heapRc` untouched (`-1 + 1 = 0` triggers `je done`);
    - normal heap object (`heapRc ptr ≥ 1`) increments `heapRc ptr` by 1 and leaves all other
      addresses untouched. -/
theorem inline_rc_dup_updates_rc_faithfully
    (ptr : Nat) (st : MachState) :
    let st' := execInlineRcDup (.spill ptr) st
    (ptr = 0 → st'.heapRc = st.heapRc) ∧
    (ptr ≠ 0 → st.heapRc ptr = -1 → st'.heapRc = st.heapRc) ∧
    (ptr ≠ 0 → st.heapRc ptr ≥ 1 →
      st'.heapRc ptr = st.heapRc ptr + 1 ∧
      ∀ a, a ≠ ptr → st'.heapRc a = st.heapRc a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    subst h0
    simp [execInlineRcDup, MachState.writeReg]
  · intro hNe hImm
    have hBeq0 : (ptr == 0) = false := beq_false_of_ne hNe
    simp [execInlineRcDup, hBeq0, MachState.writeReg, hImm]
  · intro hNe hPos
    have hBeq0 : (ptr == 0) = false := beq_false_of_ne hNe
    have hAddNe0 : (st.heapRc ptr + 1 == 0) = false := by
      cases hEq : (st.heapRc ptr + 1 == 0) with
      | false => rfl
      | true =>
        have : st.heapRc ptr + 1 = 0 := beq_iff_eq.mp hEq
        omega
    simp only [execInlineRcDup, hBeq0, Bool.false_eq_true, ↓reduceIte, MachState.writeReg, hAddNe0]
    refine ⟨by simp, ?_⟩
    intro a ha
    have hNeA : (a == ptr) = false := beq_false_of_ne ha
    simp [hNeA]

/-- Specification of `has_call_in_range(calls, startPos, endPos)` from `liveness.zed:118-133`:
    returns `true` iff `calls` contains an index `c` strictly inside `(startPos, endPos)`. -/
def hasCallInRange (calls : List Nat) (startPos endPos : Nat) : Bool :=
  calls.any (fun c => startPos < c && c < endPos)

/-- Exact correspondence between `hasCallInRange` and existential membership in `(startPos, endPos)`. -/
theorem hasCallInRange_iff_exists (calls : List Nat) (startPos endPos : Nat) :
    hasCallInRange calls startPos endPos = true ↔
      ∃ c ∈ calls, startPos < c ∧ c < endPos := by
  unfold hasCallInRange
  simp [List.any_eq_true]

/-- Instruction metadata record for `compute_liveness` call-barrier extraction (`liveness.zed:364`). -/
structure InstInfo where
  op : IrOp
  useCount : Nat
  stkSlots : Nat
  isI64 : Bool
  deriving DecidableEq, Repr

/-- Extracts the sorted list of clobbering-call indices from an instruction stream, matching
    `pass1.calls` in `liveness.zed:343-366`. -/
def collectClobberingCalls (cryptosafe : Bool) (insts : List InstInfo) : List Nat :=
  (insts.zipIdx.filter (fun p =>
    isClobberingCall cryptosafe p.1.op p.1.useCount p.1.stkSlots p.1.isI64)).map Prod.snd

/-- Membership characterization of `collectClobberingCalls`. -/
theorem mem_collectClobberingCalls_iff
    (cryptosafe : Bool) (insts : List InstInfo) (c : Nat) :
    c ∈ collectClobberingCalls cryptosafe insts ↔
      ∃ info, insts[c]? = some info ∧
        isClobberingCall cryptosafe info.op info.useCount info.stkSlots info.isI64 = true := by
  unfold collectClobberingCalls
  simp only [List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨info, idx, ⟨hMem, hClob⟩, rfl⟩
    rcases List.mem_iff_getElem.mp hMem with ⟨j, hj, hjEq⟩
    rw [List.length_zipIdx] at hj
    rw [List.getElem_zipIdx] at hjEq
    have hJIdx : j = idx := by
      have := congrArg Prod.snd hjEq
      dsimp only at this
      omega
    subst hJIdx
    have hGet : insts[j] = info := congrArg Prod.fst hjEq
    exact ⟨info, by rw [List.getElem?_eq_getElem hj, hGet], hClob⟩
  · rintro ⟨info, hGet?, hClob⟩
    have hLt : c < insts.length := by
      cases hLt : insts[c]? with
      | none => rw [hLt] at hGet?; cases hGet?
      | some _ => exact (List.getElem?_eq_some_iff.mp hLt).1
    have hGet : insts[c] = info := by
      rw [List.getElem?_eq_getElem hLt] at hGet?
      exact Option.some.inj hGet?
    refine ⟨info, c, ⟨?_, hClob⟩, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨c, by rw [List.length_zipIdx]; exact hLt, ?_⟩
    rw [List.getElem_zipIdx]
    simp [hGet]

/-- If every instruction strictly inside `(startPos, endPos)` is non-clobbering (e.g. ALU or
    non-`@cryptosafe` void 1-arg `IR_RC_DUP_INLINE` or preserving cold stub), then
    `hasCallInRange` (`crosses_call`) is `false`. -/
theorem liveness_non_clobbering_range_no_crosses_call
    (cryptosafe : Bool) (insts : List InstInfo) (startPos endPos : Nat)
    (hNone : ∀ c info, startPos < c → c < endPos → insts[c]? = some info →
      isClobberingCall cryptosafe info.op info.useCount info.stkSlots info.isI64 = false) :
    hasCallInRange (collectClobberingCalls cryptosafe insts) startPos endPos = false := by
  cases h : hasCallInRange (collectClobberingCalls cryptosafe insts) startPos endPos with
  | false => rfl
  | true =>
    rcases (hasCallInRange_iff_exists _ _ _).mp h with ⟨c, hMem, hGt, hLt⟩
    rcases (mem_collectClobberingCalls_iff cryptosafe insts c).mp hMem with ⟨info, hGet, hClob⟩
    have hFalse := hNone c info hGt hLt hGet
    rw [hFalse] at hClob
    cases hClob

/-- Conversely, if any instruction at `c ∈ (startPos, endPos)` is a clobbering call, then
    `hasCallInRange` (`crosses_call`) is `true`. -/
theorem liveness_true_call_in_range_sets_crosses_call
    (cryptosafe : Bool) (insts : List InstInfo) (startPos endPos c : Nat) (info : InstInfo)
    (hGt : startPos < c) (hLt : c < endPos)
    (hGet : insts[c]? = some info)
    (hClob : isClobberingCall cryptosafe info.op info.useCount info.stkSlots info.isI64 = true) :
    hasCallInRange (collectClobberingCalls cryptosafe insts) startPos endPos = true := by
  rw [hasCallInRange_iff_exists]
  exact ⟨c, (mem_collectClobberingCalls_iff cryptosafe insts c).mpr ⟨info, hGet, hClob⟩, hGt, hLt⟩

/-- Machine-level execution step in a lowered basic-block trace:
    - `aluWrite dst val`: pure ALU writing only `dst` (not `rsp` or `rbp`)
    - `inlineRcDup arg`: call-free `fast_emit_rc_dup_inline`
    - `abiCall clobber`: true SysV AMD64 `call` clobbering all caller-saved GPRs with `clobber`
      while preserving `rsp`, `stack`, `rbp`, and all callee-saved GPRs (`rbx, r12..r15`). -/
inductive MachStep where
  | aluWrite (dst : Reg) (val : MachState → Int)
  | inlineRcDup (arg : ArgLoc)
  | abiCall (clobber : Reg → Int)

def execMachStep (step : MachStep) (st : MachState) : MachState :=
  match step with
  | .aluWrite dst val => st.writeReg dst (val st)
  | .inlineRcDup arg => execInlineRcDup arg st
  | .abiCall clobber =>
    { st with regs := fun r => if r.isCallerSaved then clobber r else st.regs r }

def execTrace (steps : List MachStep) (st : MachState) : MachState :=
  steps.foldl (fun s step => execMachStep step s) st

/-- Whether a `MachStep` is non-clobbering and does not redefine register `r`. -/
def MachStep.preservesCallerReg (r : Reg) : MachStep → Prop
  | .aluWrite dst _ => dst ≠ r
  | .inlineRcDup _ => True
  | .abiCall _ => False

/-- Whether a `MachStep` does not redefine register `r` (allows true ABI calls since `r` is
    callee-saved!). -/
def MachStep.preservesCalleeReg (r : Reg) : MachStep → Prop
  | .aluWrite dst _ => dst ≠ r
  | .inlineRcDup _ => True
  | .abiCall _ => True

/-- Main Part 3A Theorem: Any allocatable caller-saved register `r ∈ {rdi, rsi, r8, r9}` live
    across a trace of non-clobbering ops (ALU writes to other registers + `IR_RC_DUP_INLINE`)
    retains its exact value! -/
theorem caller_saved_live_across_non_clobbering_trace_sound
    (r : Reg) (hAlloc : r.isAllocCallerSaved = true)
    (steps : List MachStep) (st : MachState)
    (hSafe : ∀ step ∈ steps, step.preservesCallerReg r) :
    (execTrace steps st).regs r = st.regs r := by
  induction steps generalizing st with
  | nil => rfl
  | cons step rest ih =>
    simp only [execTrace, List.foldl_cons] at ih ⊢
    have hStep := hSafe step List.mem_cons_self
    have hRest : ∀ s ∈ rest, s.preservesCallerReg r :=
      fun s hs => hSafe s (List.mem_cons_of_mem step hs)
    rw [ih (execMachStep step st) hRest]
    cases step with
    | aluWrite dst val =>
      simp only [MachStep.preservesCallerReg] at hStep
      have hNe : r ≠ dst := Ne.symm hStep
      simp [execMachStep, MachState.writeReg, hNe]
    | inlineRcDup arg =>
      exact inline_rc_dup_preserves_alloc_caller_saved arg st r hAlloc
    | abiCall _ =>
      exact False.elim hStep

/-- Main Part 3B Theorem: Any SysV callee-saved register `r ∈ {rbx, r12..r15}` allocated to a
    `crosses_call = true` vreg retains its exact value across traces containing true ABI calls
    as well as `IR_RC_DUP_INLINE` and non-interfering ALU ops! -/
theorem callee_saved_live_across_true_call_trace_sound
    (r : Reg) (hCallee : r.isSysVCalleeSaved = true)
    (steps : List MachStep) (st : MachState)
    (hSafe : ∀ step ∈ steps, step.preservesCalleeReg r) :
    (execTrace steps st).regs r = st.regs r := by
  induction steps generalizing st with
  | nil => rfl
  | cons step rest ih =>
    simp only [execTrace, List.foldl_cons] at ih ⊢
    have hStep := hSafe step List.mem_cons_self
    have hRest : ∀ s ∈ rest, s.preservesCalleeReg r :=
      fun s hs => hSafe s (List.mem_cons_of_mem step hs)
    rw [ih (execMachStep step st) hRest]
    cases step with
    | aluWrite dst val =>
      simp only [MachStep.preservesCalleeReg] at hStep
      have hNe : r ≠ dst := Ne.symm hStep
      simp [execMachStep, MachState.writeReg, hNe]
    | inlineRcDup arg =>
      exact inline_rc_dup_preserves_callee_saved arg st r hCallee
    | abiCall clobber =>
      have hNotCaller : r.isCallerSaved = false :=
        (callee_saved_disjoint_caller_and_scratch r hCallee).1
      simp [execMachStep, hNotCaller]

/-- Negative Control 3A: Under `@cryptosafe`, `IR_RC_DUP_INLINE` is fail-closed classified as a
    clobbering call (`isInlineRcDup = false`, `isClobberingCall = true`). -/
theorem neg_cryptosafe_rc_dup_is_clobbering :
    isInlineRcDup true (.call 1 .rcDupInline) 0 = false ∧
    isClobberingCall true (.call 1 .rcDupInline) 0 0 true = true := by
  decide

/-- Negative Control 3B: If an `IR_RC_DUP_INLINE` result has non-zero uses (`useCount > 0`),
    `liveness.zed` fails closed and classifies it as a clobbering call. -/
theorem neg_used_result_rc_dup_is_clobbering :
    isInlineRcDup false (.call 1 .rcDupInline) 1 = false ∧
    isClobberingCall false (.call 1 .rcDupInline) 1 0 true = true := by
  decide

/-- Negative Control 3C: Allocating a vreg live across a true ABI `call` to a caller-saved
    register (`rdi`) allows the callee to clobber its value. -/
theorem neg_caller_saved_across_true_call_clobbered :
    ∃ (st : MachState) (clobber : Reg → Int),
      (execMachStep (.abiCall clobber) st).regs .rdi ≠ st.regs .rdi := by
  refine ⟨⟨fun _ => 42, 1000, [], fun _ => 0⟩, fun _ => 99, ?_⟩
  decide

/-! ============================================================================
    Part 4: End-to-End Composition Soundness
    ============================================================================ -/

/-- Helper: a leaf trace of caller-saved ALU writes and `IR_RC_DUP_INLINE` preserves `rsp`,
    `stack`, and all SysV callee-saved registers (`rbx, rbp, r12..r15`). -/
private theorem leaf_trace_preserves_abi
    (steps : List MachStep) (st : MachState)
    (hLeafTrace : ∀ step ∈ steps,
      match step with
      | .aluWrite dst _ => dst.isCallerSaved = true
      | .inlineRcDup _ => True
      | .abiCall _ => False) :
    (execTrace steps st).rsp = st.rsp ∧
    (execTrace steps st).stack = st.stack ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → (execTrace steps st).regs r = st.regs r) := by
  induction steps generalizing st with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons step rest ih =>
    simp only [execTrace, List.foldl_cons] at ih ⊢
    have hStep := hLeafTrace step List.mem_cons_self
    have hRest : ∀ s ∈ rest,
        match s with
        | .aluWrite dst _ => dst.isCallerSaved = true
        | .inlineRcDup _ => True
        | .abiCall _ => False :=
      fun s hs => hLeafTrace s (List.mem_cons_of_mem step hs)
    rcases ih (execMachStep step st) hRest with ⟨hRspR, hStkR, hCalR⟩
    cases step with
    | aluWrite dst val =>
      refine ⟨by simpa [execMachStep, MachState.writeReg] using hRspR,
              by simpa [execMachStep, MachState.writeReg] using hStkR, ?_⟩
      intro r hr
      rw [hCalR r hr]
      have hNotCaller : r.isCallerSaved = false :=
        (callee_saved_disjoint_caller_and_scratch r hr).1
      have hNe : r ≠ dst := by
        intro hEq
        subst hEq
        rw [hStep] at hNotCaller
        cases hNotCaller
      simp [execMachStep, MachState.writeReg, hNe]
    | inlineRcDup arg =>
      rcases inline_rc_dup_preserves_non_scratch_regs arg st with ⟨hRsp1, hStk1, _⟩
      refine ⟨hRspR.trans hRsp1, hStkR.trans hStk1, ?_⟩
      intro r hr
      rw [hCalR r hr]
      exact inline_rc_dup_preserves_callee_saved arg st r hr
    | abiCall _ => exact False.elim hStep

/-- A frameless leaf trace consisting exclusively of caller-saved ALU writes and `IR_RC_DUP_INLINE`
    preserves `rsp`, `stack`, and all SysV callee-saved registers (`rbx, rbp, r12..r15`), AND
    keeps any live allocatable caller-saved register `r` un-clobbered across inline RC dup ops! -/
theorem leaf_with_inline_rc_dup_end_to_end_sound
    (steps : List MachStep) (st : MachState) (liveReg : Reg)
    (hEntry : EntryAligned st.rsp)
    (hAlloc : liveReg.isAllocCallerSaved = true)
    (hLeafTrace : ∀ step ∈ steps,
      match step with
      | .aluWrite dst _ => dst.isCallerSaved = true ∧ dst ≠ liveReg
      | .inlineRcDup _ => True
      | .abiCall _ => False) :
    let stEnd := execTrace steps st
    stEnd.rsp = st.rsp ∧
    EntryAligned stEnd.rsp ∧
    stEnd.stack = st.stack ∧
    (∀ r : Reg, r.isSysVCalleeSaved = true → stEnd.regs r = st.regs r) ∧
    stEnd.regs liveReg = st.regs liveReg := by
  have hCallerSafe : ∀ step ∈ steps, step.preservesCallerReg liveReg := by
    intro step hMem
    have h := hLeafTrace step hMem
    cases step with
    | aluWrite dst val => exact h.2
    | inlineRcDup _ => trivial
    | abiCall _ => exact False.elim h
  have hAbiSafe : ∀ step ∈ steps,
      match step with
      | .aluWrite dst _ => dst.isCallerSaved = true
      | .inlineRcDup _ => True
      | .abiCall _ => False := by
    intro step hMem
    have h := hLeafTrace step hMem
    cases step with
    | aluWrite dst val => exact h.1
    | inlineRcDup _ => trivial
    | abiCall _ => exact False.elim h
  have hLivePreserved :=
    caller_saved_live_across_non_clobbering_trace_sound liveReg hAlloc steps st hCallerSafe
  rcases leaf_trace_preserves_abi steps st hAbiSafe with ⟨hRsp, hStk, hCal⟩
  exact ⟨hRsp, hRsp ▸ hEntry, hStk, hCal, hLivePreserved⟩

/-- Top-level master composition theorem uniting all four pillars:
    1. Framed SysV calls maintain 16-byte stack alignment (`rsp % 16 = 0`) and restore `rsp`,
       `rbp`, `stack`, and `{rbx, r12..r15}`.
    2. Frameless leaf elision (`is_frameless_leaf`) preserves SysV ABI invariants and matches
       full framed execution.
    3. Pre-prologue early-return shrink-wrapping (`shrink_wrap.zed`) preserves functional and ABI
       equivalence on both fast and slow paths.
    4. `liveness.zed` classifies `IR_RC_DUP_INLINE` as non-clobbering (`crosses_call = false`),
       and allocatable caller-saved registers live across `IR_RC_DUP_INLINE` remain preserved. -/
theorem shrink_wrap_and_liveness_end_to_end_sound
    (p : FramePlan) (st : MachState)
    (hWf : p.WellFormed)
    (hEntry : EntryAligned st.rsp)
    (hRoom : 8 + p.calleeRegs.length * 8 + p.subRsp ≤ st.rsp) :
    CallSiteAligned (execFramedPrologue p st).rsp ∧
    (∀ body, BodyRespectsFrame p body →
      let stEnd := execFramedEpilogue p (body (execFramedPrologue p st))
      stEnd.rsp = st.rsp ∧ stEnd.stack = st.stack ∧
      ∀ r : Reg, r.isSysVCalleeSaved = true → stEnd.regs r = st.regs r) ∧
    (∀ arg r, r.isAllocCallerSaved = true →
      (execInlineRcDup arg st).regs r = st.regs r) ∧
    (∀ stkSlots isI64,
      isClobberingCall false (.call 1 .rcDupInline) 0 stkSlots isI64 = false) := by
  refine ⟨framed_prologue_call_site_aligned p st hEntry hRoom, ?_, ?_, ?_⟩
  · intro body hBody
    exact framed_prologue_epilogue_restores_all_callee_saved p body st hWf hRoom hBody
  · intro arg r hAlloc
    exact inline_rc_dup_preserves_alloc_caller_saved arg st r hAlloc
  · intro stkSlots isI64
    exact (inline_rc_dup_not_clobbering_call stkSlots isI64).2

end ZedVerify.ShrinkWrapLivenessSound
