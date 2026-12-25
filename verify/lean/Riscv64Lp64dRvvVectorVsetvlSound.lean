/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V 64 LP64D ABI Preservation & RVV vsetvli Strip-Mining Termination Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Riscv64Lp64dRvvVectorVsetvlSound.lean

  Standalone zero-trust proof (Lean 4 `Init` only; zero external imports,
  zero sorry/admit, zero custom axioms, zero native_decide, zero partial,
  zero unsafe, zero opaque, zero implemented_by).

  Pillars proved:
    Part 1 — RV64 LP64D Register Partitions (s0..s11, fs0..fs11, ra, sp) &
             16-Byte Stack Frame Alignment
    Part 2 — Prologue/Epilogue Memory Framing, Callee-Save Restoration &
             Caller-Stack Non-Interference
    Part 3 — RVV 1.0 vsetvli Policy Specification, VLMAX Positivity & Progress
    Part 4 — Strip-Mining Termination, Exact Iteration Count, [0..n) Element
             Coverage, Zero Out-of-Bounds Vector Lanes & Policy Equivalence
    Part 5 — End-to-End LP64D-Wrapped RVV Kernel Soundness
-/

namespace ZedVerify.Riscv64Lp64dRvvVectorVsetvlSound

/-! ============================================================================
    Part 1: RV64 LP64D Register Partitions & 16-Byte Stack Alignment
    ============================================================================ -/

abbrev Gpr  := Fin 32
abbrev Fpr  := Fin 32
abbrev Vreg := Fin 32

def REG_ZERO : Gpr := ⟨0, by decide⟩
def REG_RA   : Gpr := ⟨1, by decide⟩
def REG_SP   : Gpr := ⟨2, by decide⟩
def REG_GP   : Gpr := ⟨3, by decide⟩
def REG_TP   : Gpr := ⟨4, by decide⟩

/-- LP64D callee-saved GPRs: `s0..s1` (`x8..x9`) and `s2..s11` (`x18..x27`). -/
def isCalleeSaveGpr (r : Gpr) : Bool :=
  (8 ≤ r.val && r.val ≤ 9) || (18 ≤ r.val && r.val ≤ 27)

/-- LP64D caller-saved GPRs: `t0..t2` (`x5..x7`), `a0..a7` (`x10..x17`), `t3..t6` (`x28..x31`). -/
def isCallerSaveGpr (r : Gpr) : Bool :=
  (5 ≤ r.val && r.val ≤ 7) || (10 ≤ r.val && r.val ≤ 17) || (28 ≤ r.val && r.val ≤ 31)

/-- LP64D callee-saved FPRs: `fs0..fs1` (`f8..f9`) and `fs2..fs11` (`f18..f27`). -/
def isCalleeSaveFpr (f : Fpr) : Bool :=
  (8 ≤ f.val && f.val ≤ 9) || (18 ≤ f.val && f.val ≤ 27)

/-- LP64D caller-saved FPRs: `ft0..ft7` (`f0..f7`), `fa0..fa7` (`f10..f17`), `ft8..ft11` (`f28..f31`). -/
def isCallerSaveFpr (f : Fpr) : Bool :=
  (f.val ≤ 7) || (10 ≤ f.val && f.val ≤ 17) || (28 ≤ f.val && f.val ≤ 31)

def calleeSaveGprList : List Gpr :=
  [ ⟨8, by decide⟩,  ⟨9, by decide⟩,  ⟨18, by decide⟩, ⟨19, by decide⟩,
    ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩,
    ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩ ]

def calleeSaveFprList : List Fpr :=
  [ ⟨8, by decide⟩,  ⟨9, by decide⟩,  ⟨18, by decide⟩, ⟨19, by decide⟩,
    ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩,
    ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩ ]

/-- Theorem 1: LP64D callee-save and caller-save GPR sets are strictly disjoint. -/
theorem calleeSaveGpr_callerSaveGpr_disjoint (r : Gpr) :
    ¬ (isCalleeSaveGpr r = true ∧ isCallerSaveGpr r = true) := by
  intro ⟨hc, ht⟩
  simp only [isCalleeSaveGpr, isCallerSaveGpr, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc ht
  omega

/-- Theorem 2: LP64D callee-save and caller-save FPR sets are strictly disjoint. -/
theorem calleeSaveFpr_callerSaveFpr_disjoint (f : Fpr) :
    ¬ (isCalleeSaveFpr f = true ∧ isCallerSaveFpr f = true) := by
  intro ⟨hc, ht⟩
  simp only [isCalleeSaveFpr, isCallerSaveFpr, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc ht
  omega

/-- Theorem 3: Every RV64 floating-point register is either callee-saved or caller-saved. -/
theorem fpr_partition_complete (f : Fpr) :
    isCalleeSaveFpr f = true ∨ isCallerSaveFpr f = true := by
  simp only [isCalleeSaveFpr, isCallerSaveFpr, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  have hlt : f.val < 32 := f.isLt; omega

/-- Theorem 4: Every non-special GPR (`x5..x31`) is either callee-saved or caller-saved. -/
theorem gpr_non_special_partition (r : Gpr) (hge : 5 ≤ r.val) :
    isCalleeSaveGpr r = true ∨ isCallerSaveGpr r = true := by
  simp only [isCalleeSaveGpr, isCallerSaveGpr, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  have hlt : r.val < 32 := r.isLt; omega

/-- Theorem 5: `calleeSaveGprList` contains exactly the 12 registers satisfying `isCalleeSaveGpr`. -/
theorem mem_calleeSaveGprList_iff (r : Gpr) :
    r ∈ calleeSaveGprList ↔ isCalleeSaveGpr r = true := by
  cases r with
  | mk v hv =>
    simp only [calleeSaveGprList, isCalleeSaveGpr, List.mem_cons, List.not_mem_nil, or_false,
      Fin.mk.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- Theorem 6: `calleeSaveFprList` contains exactly the 12 registers satisfying `isCalleeSaveFpr`. -/
theorem mem_calleeSaveFprList_iff (f : Fpr) :
    f ∈ calleeSaveFprList ↔ isCalleeSaveFpr f = true := by
  cases f with
  | mk v hv =>
    simp only [calleeSaveFprList, isCalleeSaveFpr, List.mem_cons, List.not_mem_nil, or_false,
      Fin.mk.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- Theorem 7: `x0`, `ra`, `sp`, `gp`, `tp` are never in the `s0..s11` callee-save set. -/
theorem special_gprs_not_in_s_regs (r : Gpr) (hlt : r.val < 5) :
    isCalleeSaveGpr r = false := by
  simp only [isCalleeSaveGpr, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]; omega

/-- Theorem 8: `calleeSaveGprList` and `calleeSaveFprList` are duplicate-free of length 12. -/
theorem calleeSaveLists_nodup_and_len :
    calleeSaveGprList.Nodup ∧ calleeSaveGprList.length = 12 ∧
    calleeSaveFprList.Nodup ∧ calleeSaveFprList.length = 12 := by
  refine ⟨?_, rfl, ?_, rfl⟩ <;> decide

def isAligned16 (addr : Nat) : Prop := addr % 16 = 0
def alignUp16 (bytes : Nat) : Nat := ((bytes + 15) / 16) * 16

structure FrameLayout where
  localBytes : Nat
  savedGprs  : List Gpr
  savedFprs  : List Fpr
  saveRa     : Bool

def saveSlotCount (fl : FrameLayout) : Nat :=
  fl.savedGprs.length + fl.savedFprs.length + (if fl.saveRa then 1 else 0)

def frameSize (fl : FrameLayout) : Nat :=
  alignUp16 (fl.localBytes + 8 * saveSlotCount fl)

/-- Theorem 9: `alignUp16` always produces a 16-byte aligned size. -/
theorem alignUp16_aligned (n : Nat) : isAligned16 (alignUp16 n) := by
  unfold isAligned16 alignUp16; exact Nat.mul_mod_left ((n + 15) / 16) 16

/-- Theorem 10: `alignUp16` never under-allocates and adds at most 15 bytes of padding. -/
theorem alignUp16_bounds (n : Nat) : n ≤ alignUp16 n ∧ alignUp16 n < n + 16 := by
  unfold alignUp16; omega

/-- Theorem 11: `alignUp16` is idempotent. -/
theorem alignUp16_idempotent (n : Nat) : alignUp16 (alignUp16 n) = alignUp16 n := by
  unfold alignUp16; omega

/-- Theorem 12: Every LP64D `frameSize` is 16-byte aligned and covers locals + save area. -/
theorem frameSize_aligned_and_sufficient (fl : FrameLayout) :
    isAligned16 (frameSize fl) ∧ fl.localBytes + 8 * saveSlotCount fl ≤ frameSize fl :=
  ⟨alignUp16_aligned _, (alignUp16_bounds _).1⟩

/-- Theorem 13: Subtracting a 16-byte aligned frame preserves 16-byte `sp` alignment and
    restores `sp` exactly on epilogue addition. -/
theorem sp_prologue_epilogue_aligned16 (sp fsz : Nat)
    (hsp : isAligned16 sp) (hfsz : isAligned16 fsz) (hfit : fsz ≤ sp) :
    isAligned16 (sp - fsz) ∧ (sp - fsz) + fsz = sp := by
  unfold isAligned16 at hsp hfsz ⊢; omega

/-! ============================================================================
    Part 2: Machine State, Prologue/Epilogue & LP64D ABI Preservation
    ============================================================================ -/

structure MachineState where
  gpr  : Gpr → Nat
  fpr  : Fpr → Nat
  vreg : Vreg → Nat
  sp   : Nat
  ra   : Nat
  mem  : Nat → Nat

def readGpr (st : MachineState) (r : Gpr) : Nat :=
  if r = REG_ZERO then 0 else st.gpr r

def writeGpr (st : MachineState) (r : Gpr) (v : Nat) : MachineState :=
  if r = REG_ZERO then st
  else { st with gpr := fun r' => if r' = r then v else st.gpr r' }

def writeMemWord (mem : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  fun a => if a = addr then val else mem a

/-- Theorem 14: `x0` always reads zero and writing to `x0` leaves the machine state unchanged. -/
theorem x0_hardwired_zero (st : MachineState) (v : Nat) :
    readGpr (writeGpr st REG_ZERO v) REG_ZERO = 0 ∧ writeGpr st REG_ZERO v = st := by
  simp [readGpr, writeGpr]

/-- Save a list of registers (GPR or FPR) to consecutive 8-byte stack slots starting at `base`. -/
def saveRegSlots {ι : Type} (regs : List ι) (base : Nat) (rf : ι → Nat) (mem : Nat → Nat) : Nat → Nat :=
  match regs with
  | [] => mem
  | r :: rs => saveRegSlots rs (base + 8) rf (writeMemWord mem base (rf r))

/-- Restore a list of registers (GPR or FPR) from consecutive 8-byte stack slots starting at `base`. -/
def restoreRegSlots {ι : Type} [DecidableEq ι] (regs : List ι) (base : Nat)
    (mem : Nat → Nat) (rf : ι → Nat) : ι → Nat :=
  match regs with
  | [] => rf
  | r :: rs => restoreRegSlots rs (base + 8) mem (fun r' => if r' = r then mem base else rf r')

/-- Theorem 15: `saveRegSlots` only writes within `[base, base + 8 * regs.length)`. -/
theorem saveRegSlots_mem_outside {ι : Type} (regs : List ι) (base : Nat)
    (rf : ι → Nat) (mem : Nat → Nat) (a : Nat)
    (hout : a < base ∨ base + 8 * regs.length ≤ a) :
    saveRegSlots regs base rf mem a = mem a := by
  induction regs generalizing base mem with
  | nil => rfl
  | cons r rs ih =>
    simp only [saveRegSlots]
    have hout' : a < base + 8 ∨ (base + 8) + 8 * rs.length ≤ a := by
      simp only [List.length_cons] at hout; omega
    rw [ih (base + 8) (writeMemWord mem base (rf r)) hout']
    have hne : a ≠ base := by simp only [List.length_cons] at hout; omega
    simp [writeMemWord, hne]

/-- Theorem 16: `restoreRegSlots` leaves any register not in `regs` untouched. -/
theorem restoreRegSlots_not_mem {ι : Type} [DecidableEq ι] (regs : List ι) (base : Nat)
    (mem : Nat → Nat) (rf : ι → Nat) (r : ι) (hnot : r ∉ regs) :
    restoreRegSlots regs base mem rf r = rf r := by
  induction regs generalizing base rf with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hnot
    simp only [restoreRegSlots]
    rw [ih (base + 8) _ hnot.2]; simp [hnot.1]

/-- Theorem 17: Saving a duplicate-free register list and restoring from any memory agreeing on
    the save region recovers every saved register exactly, regardless of body clobbers. -/
theorem restoreRegSlots_recovers_saved {ι : Type} [DecidableEq ι] (regs : List ι) (base : Nat)
    (rfInit rfBody : ι → Nat) (memInit memAfter : Nat → Nat)
    (hnodup : regs.Nodup)
    (hagree : ∀ a, base ≤ a → a < base + 8 * regs.length →
      memAfter a = saveRegSlots regs base rfInit memInit a)
    (r : ι) (hmem : r ∈ regs) :
    restoreRegSlots regs base memAfter rfBody r = rfInit r := by
  induction regs generalizing base rfBody memInit with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    simp only [restoreRegSlots]
    cases hmem with
    | inl heq =>
      subst heq
      rw [restoreRegSlots_not_mem xs (base + 8) memAfter _ r hnodup.1]
      simp only [ite_true]
      rw [hagree base (Nat.le_refl base) (by simp only [List.length_cons]; omega)]
      simp only [saveRegSlots]
      rw [saveRegSlots_mem_outside xs (base + 8) rfInit (writeMemWord memInit base (rfInit r))
        base (Or.inl (by omega))]
      simp [writeMemWord]
    | inr htail =>
      exact ih (base + 8) _ (writeMemWord memInit base (rfInit x)) hnodup.2
        (fun a hlo hhi => hagree a (by omega) (by simp only [List.length_cons]; omega)) htail

def standardFullFrame (localBytes : Nat) : FrameLayout :=
  { localBytes := localBytes, savedGprs := calleeSaveGprList,
    savedFprs := calleeSaveFprList, saveRa := true }

def gprSaveBase (spNew : Nat) (fl : FrameLayout) : Nat := spNew + fl.localBytes
def fprSaveBase (spNew : Nat) (fl : FrameLayout) : Nat := spNew + fl.localBytes + 8 * fl.savedGprs.length
def raSaveAddr  (spNew : Nat) (fl : FrameLayout) : Nat :=
  spNew + fl.localBytes + 8 * fl.savedGprs.length + 8 * fl.savedFprs.length

def execPrologue (fl : FrameLayout) (st : MachineState) : MachineState :=
  let spNew := st.sp - frameSize fl
  let m1 := saveRegSlots fl.savedGprs (gprSaveBase spNew fl) st.gpr st.mem
  let m2 := saveRegSlots fl.savedFprs (fprSaveBase spNew fl) st.fpr m1
  let m3 := if fl.saveRa then writeMemWord m2 (raSaveAddr spNew fl) st.ra else m2
  { st with sp := spNew, mem := m3 }

def execEpilogue (fl : FrameLayout) (st : MachineState) : MachineState :=
  let spNew := st.sp
  let gpr' := restoreRegSlots fl.savedGprs (gprSaveBase spNew fl) st.mem st.gpr
  let fpr' := restoreRegSlots fl.savedFprs (fprSaveBase spNew fl) st.mem st.fpr
  let ra'  := if fl.saveRa then st.mem (raSaveAddr spNew fl) else st.ra
  { st with gpr := gpr', fpr := fpr', ra := ra', sp := spNew + frameSize fl }

/-- Well-behaved body contract at `stPro`: preserves `sp` and never overwrites the
    prologue save area or caller stack (`a ≥ stPro.sp + fl.localBytes`). -/
structure ValidBodyAt (fl : FrameLayout) (body : MachineState → MachineState)
    (stPro : MachineState) : Prop where
  preserves_sp   : (body stPro).sp = stPro.sp
  preserves_save : ∀ a, stPro.sp + fl.localBytes ≤ a → (body stPro).mem a = stPro.mem a

def execWrappedCall (fl : FrameLayout) (body : MachineState → MachineState)
    (st : MachineState) : MachineState :=
  execEpilogue fl (body (execPrologue fl st))

/-- Theorem 19: General LP64D callee-saved GPR preservation for any duplicate-free frame layout. -/
theorem lp64d_saved_gpr_preservation (fl : FrameLayout)
    (body : MachineState → MachineState) (st : MachineState)
    (hbody : ValidBodyAt fl body (execPrologue fl st))
    (hnodup : fl.savedGprs.Nodup) (r : Gpr) (hr : r ∈ fl.savedGprs) :
    (execWrappedCall fl body st).gpr r = st.gpr r := by
  have hspBody : (body (execPrologue fl st)).sp = st.sp - frameSize fl := hbody.preserves_sp
  simp only [execWrappedCall, execEpilogue, hspBody]
  apply restoreRegSlots_recovers_saved fl.savedGprs (gprSaveBase (st.sp - frameSize fl) fl)
    st.gpr (body (execPrologue fl st)).gpr st.mem (body (execPrologue fl st)).mem hnodup
  · intro a hlo hhi
    rw [hbody.preserves_save a hlo]
    simp only [execPrologue]
    have houtFpr : a < fprSaveBase (st.sp - frameSize fl) fl ∨
        fprSaveBase (st.sp - frameSize fl) fl + 8 * fl.savedFprs.length ≤ a := by
      left; simp only [gprSaveBase, fprSaveBase] at hhi ⊢; exact hhi
    cases hsave : fl.saveRa with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact saveRegSlots_mem_outside _ _ _ _ a houtFpr
    | true =>
      have hneRa : a ≠ raSaveAddr (st.sp - frameSize fl) fl := by
        simp only [gprSaveBase, raSaveAddr] at hhi ⊢; omega
      simp only [ite_true, writeMemWord, hneRa, ite_false]
      exact saveRegSlots_mem_outside _ _ _ _ a houtFpr
  · exact hr

/-- Theorem 20: General LP64D callee-saved FPR preservation for any duplicate-free frame layout. -/
theorem lp64d_saved_fpr_preservation (fl : FrameLayout)
    (body : MachineState → MachineState) (st : MachineState)
    (hbody : ValidBodyAt fl body (execPrologue fl st))
    (hnodup : fl.savedFprs.Nodup) (f : Fpr) (hf : f ∈ fl.savedFprs) :
    (execWrappedCall fl body st).fpr f = st.fpr f := by
  have hspBody : (body (execPrologue fl st)).sp = st.sp - frameSize fl := hbody.preserves_sp
  simp only [execWrappedCall, execEpilogue, hspBody]
  apply restoreRegSlots_recovers_saved fl.savedFprs (fprSaveBase (st.sp - frameSize fl) fl)
    st.fpr (body (execPrologue fl st)).fpr
    (saveRegSlots fl.savedGprs (gprSaveBase (st.sp - frameSize fl) fl) st.gpr st.mem)
    (body (execPrologue fl st)).mem hnodup
  · intro a hlo hhi
    have hloLocal : (execPrologue fl st).sp + fl.localBytes ≤ a := by
      simp only [execPrologue, fprSaveBase] at hlo ⊢; omega
    rw [hbody.preserves_save a hloLocal]
    simp only [execPrologue]
    cases hsave : fl.saveRa with
    | false => simp only [Bool.false_eq_true, ite_false]
    | true =>
      have hneRa : a ≠ raSaveAddr (st.sp - frameSize fl) fl := by
        simp only [fprSaveBase, raSaveAddr] at hhi ⊢; omega
      simp only [ite_true, writeMemWord, hneRa, ite_false]
  · exact hf

/-- Theorem 21: LP64D `ra` preservation and 16-byte aligned `sp` restoration at prologue and epilogue. -/
theorem lp64d_ra_and_sp_preservation (fl : FrameLayout)
    (body : MachineState → MachineState) (st : MachineState)
    (hbody : ValidBodyAt fl body (execPrologue fl st))
    (hsaveRa : fl.saveRa = true) (hsp : isAligned16 st.sp) (hfit : frameSize fl ≤ st.sp) :
    isAligned16 (execPrologue fl st).sp ∧
    (execWrappedCall fl body st).sp = st.sp ∧
    isAligned16 (execWrappedCall fl body st).sp ∧
    (execWrappedCall fl body st).ra = st.ra := by
  have hfsz : isAligned16 (frameSize fl) := (frameSize_aligned_and_sufficient fl).1
  have hspBoth := sp_prologue_epilogue_aligned16 st.sp (frameSize fl) hsp hfsz hfit
  have hspBody : (body (execPrologue fl st)).sp = st.sp - frameSize fl := hbody.preserves_sp
  refine ⟨hspBoth.1, ?_, ?_, ?_⟩
  · simp only [execWrappedCall, execEpilogue, hspBody]; exact hspBoth.2
  · simp only [execWrappedCall, execEpilogue, hspBody, hspBoth.2]; exact hsp
  · simp only [execWrappedCall, execEpilogue, hspBody, hsaveRa, ite_true]
    have hlo : (execPrologue fl st).sp + fl.localBytes ≤ raSaveAddr (st.sp - frameSize fl) fl := by
      simp only [execPrologue, raSaveAddr]; omega
    rw [hbody.preserves_save _ hlo]
    simp [execPrologue, hsaveRa, writeMemWord]

/-- Theorem 22: Prologue memory non-interference outside the register save area
    `[spNew + localBytes, spNew + localBytes + 8 * saveSlotCount fl)`. -/
theorem execPrologue_mem_outside_save (fl : FrameLayout) (st : MachineState) (a : Nat)
    (hout : a < (st.sp - frameSize fl) + fl.localBytes ∨
            (st.sp - frameSize fl) + fl.localBytes + 8 * saveSlotCount fl ≤ a) :
    (execPrologue fl st).mem a = st.mem a := by
  simp only [execPrologue]
  have houtFpr : a < fprSaveBase (st.sp - frameSize fl) fl ∨
      fprSaveBase (st.sp - frameSize fl) fl + 8 * fl.savedFprs.length ≤ a := by
    cases hout with
    | inl h => left; simp only [fprSaveBase]; omega
    | inr h => right; simp only [fprSaveBase, saveSlotCount] at h ⊢; omega
  have houtGpr : a < gprSaveBase (st.sp - frameSize fl) fl ∨
      gprSaveBase (st.sp - frameSize fl) fl + 8 * fl.savedGprs.length ≤ a := by
    cases hout with
    | inl h => left; simp only [gprSaveBase]; exact h
    | inr h => right; simp only [gprSaveBase, saveSlotCount] at h ⊢; omega
  cases hsave : fl.saveRa with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [saveRegSlots_mem_outside _ _ _ _ a houtFpr]
    exact saveRegSlots_mem_outside _ _ _ _ a houtGpr
  | true =>
    have hneRa : a ≠ raSaveAddr (st.sp - frameSize fl) fl := by
      simp only [raSaveAddr, saveSlotCount, hsave, ite_true] at hout ⊢; omega
    simp only [ite_true, writeMemWord, hneRa, ite_false]
    rw [saveRegSlots_mem_outside _ _ _ _ a houtFpr]
    exact saveRegSlots_mem_outside _ _ _ _ a houtGpr

/-- Theorem 23: Caller-stack non-interference: executing prologue + valid body + epilogue
    never modifies any memory address `a ≥ st.sp` in the caller's stack frame. -/
theorem lp64d_caller_stack_non_interference (fl : FrameLayout)
    (body : MachineState → MachineState) (st : MachineState)
    (hbody : ValidBodyAt fl body (execPrologue fl st))
    (hfit : frameSize fl ≤ st.sp) (a : Nat) (hcaller : st.sp ≤ a) :
    (execWrappedCall fl body st).mem a = st.mem a := by
  have hbound : fl.localBytes + 8 * saveSlotCount fl ≤ frameSize fl :=
    (frameSize_aligned_and_sufficient fl).2
  have hloLocal : (execPrologue fl st).sp + fl.localBytes ≤ a := by
    simp only [execPrologue]; omega
  simp only [execWrappedCall, execEpilogue]
  rw [hbody.preserves_save a hloLocal]
  exact execPrologue_mem_outside_save fl st a (Or.inr (by omega))

/-! ============================================================================
    Part 3: RVV 1.0 `vsetvli` Semantics, `VLMAX` Positivity & Progress
    ============================================================================ -/

inductive Sew where | e8 | e16 | e32 | e64 deriving DecidableEq, Repr

def Sew.bits : Sew → Nat
  | .e8 => 8 | .e16 => 16 | .e32 => 32 | .e64 => 64

inductive Lmul where | mf8 | mf4 | mf2 | m1 | m2 | m4 | m8 deriving DecidableEq, Repr

def Lmul.num : Lmul → Nat
  | .mf8 => 1 | .mf4 => 1 | .mf2 => 1 | .m1 => 1 | .m2 => 2 | .m4 => 4 | .m8 => 8

def Lmul.den : Lmul → Nat
  | .mf8 => 8 | .mf4 => 4 | .mf2 => 2 | .m1 => 1 | .m2 => 1 | .m4 => 1 | .m8 => 1

structure VType where
  sew  : Sew
  lmul : Lmul
  deriving DecidableEq, Repr

/-- Architectural `VLMAX = (VLEN * LMUL) / SEW`. -/
def vlmax (vlen : Nat) (vt : VType) : Nat :=
  (vlen * vt.lmul.num) / (vt.sew.bits * vt.lmul.den)

/-- RVV 1.0 legal `(VLEN, vtype)` configuration: `VLEN ≥ 64` and `SEW / LMUL ≤ VLEN`. -/
def ValidVConfig (vlen : Nat) (vt : VType) : Prop :=
  64 ≤ vlen ∧ vt.sew.bits * vt.lmul.den ≤ vlen * vt.lmul.num

/-- Theorem 24: Every legal RVV 1.0 configuration has `VLMAX ≥ 1`. -/
theorem vlmax_pos_of_valid (vlen : Nat) (vt : VType) (h : ValidVConfig vlen vt) :
    1 ≤ vlmax vlen vt := by
  unfold vlmax
  have hdenPos : 0 < vt.sew.bits * vt.lmul.den := by
    cases vt.sew <;> cases vt.lmul <;> simp [Sew.bits, Lmul.den]
  exact Nat.div_pos h.2 hdenPos

/-- Theorem 25: Every `VLEN ≥ 64` with `LMUL ≥ 1` (`m1..m8`) and any `SEW ∈ {8,16,32,64}`
    is automatically a valid RVV 1.0 configuration with `VLMAX ≥ 1`. -/
theorem vlmax_pos_integral_lmul (vlen : Nat) (hvlen : 64 ≤ vlen) (s : Sew) (l : Lmul)
    (hden : l.den = 1) :
    1 ≤ vlmax vlen { sew := s, lmul := l } := by
  apply vlmax_pos_of_valid
  refine ⟨hvlen, ?_⟩
  cases s <;> cases l <;> simp [Sew.bits, Lmul.num, Lmul.den] at hden ⊢ <;> omega

/-- Abstract RVV 1.0 `vsetvli` selection policy (RVV 1.0 Spec Section 6.3). -/
structure VsetvlPolicy where
  select : Nat → Nat → Nat
  zero_avl : ∀ vmax, select 0 vmax = 0
  small_avl : ∀ avl vmax, avl ≤ vmax → select avl vmax = avl
  mid_avl : ∀ avl vmax, 0 < vmax → vmax < avl → avl < 2 * vmax →
    (avl + 1) / 2 ≤ select avl vmax ∧ select avl vmax ≤ vmax
  large_avl : ∀ avl vmax, 2 * vmax ≤ avl → select avl vmax = vmax

/-- Canonical greedy RVV `vsetvli` policy: `vl = min avl vmax`. -/
def greedyPolicy : VsetvlPolicy where
  select := fun avl vmax => min avl vmax
  zero_avl := fun _ => Nat.zero_min _
  small_avl := fun _ _ h => Nat.min_eq_left h
  mid_avl := fun avl vmax _ h1 h2 => by rw [Nat.min_eq_right (Nat.le_of_lt h1)]; omega
  large_avl := fun avl vmax h => Nat.min_eq_right (by omega)

/-- Balanced RVV 1.0 `vsetvli` policy: splits `vmax < avl < 2 * vmax` as `⌈avl / 2⌉`. -/
def balancedPolicy : VsetvlPolicy where
  select := fun avl vmax =>
    if avl ≤ vmax then avl else if avl < 2 * vmax then (avl + 1) / 2 else vmax
  zero_avl := fun _ => by simp
  small_avl := fun avl vmax h => by simp [h]
  mid_avl := fun avl vmax _ h1 h2 => by
    have hnot : ¬ avl ≤ vmax := Nat.not_le_of_gt h1
    simp only [hnot, ite_false, h2, ite_true]; omega
  large_avl := fun avl vmax h => by
    cases vmax with
    | zero => cases avl <;> simp
    | succ k =>
      have h1 : ¬ avl ≤ k + 1 := by omega
      have h2 : ¬ avl < 2 * (k + 1) := by omega
      simp [h1, h2]

/-- Theorem 26 (Strip-Mining Progress Bound): Under ANY RVV 1.0 `vsetvli` policy,
    whenever `rem > 0` and `vmax > 0`, the selected `vl` satisfies `1 ≤ vl ≤ min rem vmax`. -/
theorem vsetvl_bounds (pol : VsetvlPolicy) (rem vmax : Nat)
    (hrem : 0 < rem) (hvmax : 0 < vmax) :
    1 ≤ pol.select rem vmax ∧ pol.select rem vmax ≤ min rem vmax := by
  by_cases h1 : rem ≤ vmax
  · rw [pol.small_avl rem vmax h1, Nat.min_eq_left h1]; omega
  · by_cases h2 : rem < 2 * vmax
    · have hmid := pol.mid_avl rem vmax hvmax (Nat.lt_of_not_ge h1) h2
      rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h1))]; omega
    · rw [pol.large_avl rem vmax (Nat.le_of_not_gt h2), Nat.min_eq_right (by omega)]; omega

/-- Theorem 27 (Strict Variant Decrease): Under ANY RVV 1.0 `vsetvli` policy,
    when `rem > 0` and `vmax > 0`, `rem - vl < rem`. -/
theorem vsetvl_strict_decrease (pol : VsetvlPolicy) (rem vmax : Nat)
    (hrem : 0 < rem) (hvmax : 0 < vmax) :
    rem - pol.select rem vmax < rem := by
  have hb := vsetvl_bounds pol rem vmax hrem hvmax; omega

/-! ============================================================================
    Part 4: Strip-Mining Termination, Exact `[0..n)` Coverage & Zero OOB Lanes
    ============================================================================ -/

structure StripState where
  n   : Nat
  idx : Nat
  rem : Nat
  deriving DecidableEq, Repr

/-- Single `vsetvli` strip-mining step: `idx' = idx + vl`, `rem' = rem - vl`. -/
def stripStep (pol : VsetvlPolicy) (vmax : Nat) (st : StripState) : StripState :=
  let vl := pol.select st.rem vmax
  { n := st.n, idx := st.idx + vl, rem := st.rem - vl }

/-- Theorem 28 (Loop Invariant Preservation): `stripStep` preserves `idx + rem = n`. -/
theorem stripStep_preserves_invariant (pol : VsetvlPolicy) (vmax : Nat) (st : StripState)
    (hvmax : 0 < vmax) (hinv : st.idx + st.rem = st.n) :
    (stripStep pol vmax st).idx + (stripStep pol vmax st).rem = (stripStep pol vmax st).n := by
  simp only [stripStep]
  cases hrem : st.rem with
  | zero => rw [pol.zero_avl vmax]; omega
  | succ k =>
    have hb := vsetvl_bounds pol (k + 1) vmax (Nat.succ_pos k) hvmax
    have hle : pol.select (k + 1) vmax ≤ k + 1 := Nat.le_trans hb.2 (Nat.min_le_left _ _)
    omega

/-- Total, well-founded RVV strip-mining loop returning `(finalState, iterCount)`. -/
def runStripLoop (pol : VsetvlPolicy) (vmax : Nat) (hvmax : 0 < vmax)
    (st : StripState) : StripState × Nat :=
  if hrem : 0 < st.rem then
    let _ := hrem
    let (finSt, k) := runStripLoop pol vmax hvmax (stripStep pol vmax st)
    (finSt, k + 1)
  else
    (st, 0)
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease pol st.rem vmax hrem hvmax

/-- Theorem 29 (Termination & Exact Final State): Starting from `idx + rem = n`,
    `runStripLoop` terminates with `final.idx = n`, `final.rem = 0`, and at most `st.rem` steps. -/
theorem runStripLoop_final_and_bound (pol : VsetvlPolicy) (vmax : Nat) (hvmax : 0 < vmax)
    (st : StripState) (hinv : st.idx + st.rem = st.n) :
    let res := runStripLoop pol vmax hvmax st
    res.1.n = st.n ∧ res.1.idx = st.n ∧ res.1.rem = 0 ∧ res.2 ≤ st.rem := by
  by_cases hpos : 0 < st.rem
  · unfold runStripLoop
    simp only [hpos, dite_true]
    have hinv' := stripStep_preserves_invariant pol vmax st hvmax hinv
    have hrec := runStripLoop_final_and_bound pol vmax hvmax (stripStep pol vmax st) hinv'
    have hdec := vsetvl_strict_decrease pol st.rem vmax hpos hvmax
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
    exact Nat.le_trans (Nat.add_le_add_right hrec.2.2.2 1) hdec
  · unfold runStripLoop
    simp only [hpos, dite_false]
    have hzero : st.rem = 0 := Nat.eq_zero_of_not_pos hpos
    refine ⟨trivial, ?_, hzero, Nat.zero_le _⟩; omega
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease pol st.rem vmax hpos hvmax

/-- Theorem 30 (Exact Greedy Iteration Count): Under `greedyPolicy`, the strip-mining loop
    executes in exactly `⌈rem / vmax⌉ = (rem + vmax - 1) / vmax` iterations. -/
theorem greedy_strip_iters_exact (vmax : Nat) (hvmax : 0 < vmax) (st : StripState) :
    (runStripLoop greedyPolicy vmax hvmax st).2 = (st.rem + vmax - 1) / vmax := by
  by_cases hpos : 0 < st.rem
  · unfold runStripLoop
    simp only [hpos, dite_true]
    rw [greedy_strip_iters_exact vmax hvmax (stripStep greedyPolicy vmax st)]
    simp only [stripStep, greedyPolicy]
    by_cases hle : st.rem ≤ vmax
    · rw [Nat.min_eq_left hle, Nat.sub_self, Nat.zero_add]
      have hzero : (vmax - 1) / vmax = 0 := Nat.div_eq_of_lt (by omega)
      have hone : (st.rem + vmax - 1) / vmax = 1 := by
        have hstep : st.rem + vmax - 1 = (st.rem - 1) + vmax := by omega
        rw [hstep, Nat.add_div_right _ hvmax, Nat.div_eq_of_lt (by omega)]
      omega
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hle))]
      have hstep : st.rem + vmax - 1 = (st.rem - vmax + vmax - 1) + vmax := by omega
      rw [hstep, Nat.add_div_right _ hvmax]
  · unfold runStripLoop
    simp only [hpos, dite_false]
    have hzero : st.rem = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hzero, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease greedyPolicy st.rem vmax hpos hvmax

/-- Single RVV vector chunk over active lanes `0 ≤ k < vl` (tail lanes `vl ≤ k < vmax`
    are tail-undisturbed / masked off, writing zero out-of-bounds elements). -/
def applyVectorChunk {α : Type} (src dst : Nat → α) (f : α → α) (idx vl : Nat) : Nat → α :=
  fun j => if idx ≤ j ∧ j < idx + vl then f (src j) else dst j

/-- Theorem 31 (Active Lane Exactness): Every active vector lane `k < vl` computes `f (src (idx + k))`. -/
theorem applyVectorChunk_active_lane {α : Type} (src dst : Nat → α) (f : α → α)
    (idx vl k : Nat) (hk : k < vl) :
    applyVectorChunk src dst f idx vl (idx + k) = f (src (idx + k)) := by
  unfold applyVectorChunk
  have h : idx ≤ idx + k ∧ idx + k < idx + vl := by omega
  simp [h]

/-- Theorem 32 (Zero Out-of-Bounds / Tail-Undisturbed Lanes): Every lane outside `[idx, idx + vl)`
    — including tail lanes `idx + vl ≤ j < idx + vlmax` and any `j ≥ n` — is untouched. -/
theorem applyVectorChunk_zero_oob {α : Type} (src dst : Nat → α) (f : α → α)
    (idx vl j : Nat) (hout : j < idx ∨ idx + vl ≤ j) :
    applyVectorChunk src dst f idx vl j = dst j := by
  unfold applyVectorChunk
  have h : ¬ (idx ≤ j ∧ j < idx + vl) := by omega
  simp [h]

/-- Full RVV `vsetvli` strip-mined elementwise map over `[st.idx, st.idx + st.rem)`. -/
def runStripMap {α : Type} (pol : VsetvlPolicy) (vmax : Nat) (hvmax : 0 < vmax)
    (src dst : Nat → α) (f : α → α) (st : StripState) : Nat → α :=
  if hrem : 0 < st.rem then
    let _ := hrem
    let vl := pol.select st.rem vmax
    let dst' := applyVectorChunk src dst f st.idx vl
    runStripMap pol vmax hvmax src dst' f (stripStep pol vmax st)
  else
    dst
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease pol st.rem vmax hrem hvmax

/-- Theorem 33 (Inductive Chunk Coverage & Zero OOB Invariant): Starting from any intermediate
    state `st`, `runStripMap` transforms exactly `[st.idx, st.idx + st.rem)` and leaves all
    indices `< st.idx` and `≥ st.idx + st.rem` untouched. -/
theorem runStripMap_spec {α : Type} (pol : VsetvlPolicy) (vmax : Nat) (hvmax : 0 < vmax)
    (src dst : Nat → α) (f : α → α) (st : StripState) (j : Nat) :
    runStripMap pol vmax hvmax src dst f st j =
      if st.idx ≤ j ∧ j < st.idx + st.rem then f (src j) else dst j := by
  by_cases hpos : 0 < st.rem
  · unfold runStripMap
    simp only [hpos, dite_true]
    have hb := vsetvl_bounds pol st.rem vmax hpos hvmax
    have hvlLe : pol.select st.rem vmax ≤ st.rem := Nat.le_trans hb.2 (Nat.min_le_left _ _)
    let dst' := applyVectorChunk src dst f st.idx (pol.select st.rem vmax)
    rw [runStripMap_spec pol vmax hvmax src dst' f (stripStep pol vmax st) j]
    have hsum : st.idx + pol.select st.rem vmax + (st.rem - pol.select st.rem vmax) = st.idx + st.rem := by omega
    simp only [stripStep, hsum]
    by_cases h1 : st.idx + pol.select st.rem vmax ≤ j ∧ j < st.idx + st.rem
    · have h2 : st.idx ≤ j ∧ j < st.idx + st.rem := by omega
      simp [h1, h2]
    · simp only [h1, ite_false]
      by_cases h0 : st.idx ≤ j ∧ j < st.idx + pol.select st.rem vmax
      · have h2 : st.idx ≤ j ∧ j < st.idx + st.rem := by omega
        simp [dst', applyVectorChunk, h0, h2]
      · have h2 : ¬ (st.idx ≤ j ∧ j < st.idx + st.rem) := by omega
        simp [dst', applyVectorChunk, h0, h2]
  · unfold runStripMap
    simp only [hpos, dite_false]
    have hzero : st.rem = 0 := Nat.eq_zero_of_not_pos hpos
    have hfalse : ¬ (st.idx ≤ j ∧ j < st.idx + st.rem) := by omega
    simp [hfalse]
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease pol st.rem vmax hpos hvmax

/-- Theorem 34 (Exact `[0..n)` Element Coverage & Zero Out-of-Bounds Vector Lanes):
    Running the strip-mining loop from `idx = 0, rem = n` under ANY RVV 1.0 `vsetvli` policy
    covers every element `j ∈ [0..n)` exactly and never modifies any element `j ≥ n`. -/
theorem stripMap_exact_coverage_and_zero_oob {α : Type} (pol : VsetvlPolicy)
    (vmax : Nat) (hvmax : 0 < vmax) (src init : Nat → α) (f : α → α) (n : Nat) :
    let out := runStripMap pol vmax hvmax src init f { n := n, idx := 0, rem := n }
    (∀ j, j < n → out j = f (src j)) ∧ (∀ j, n ≤ j → out j = init j) := by
  refine ⟨?_, ?_⟩
  · intro j hj; rw [runStripMap_spec]; simp [hj]
  · intro j hj; rw [runStripMap_spec]; simp [Nat.not_lt_of_ge hj]

/-- Theorem 35 (Policy & VLEN Equivalence): Any two RVV 1.0 `vsetvli` policies
    (e.g., greedy vs. balanced) and any two positive `VLMAX` hardware widths produce
    observationally identical outputs on every index `j`. -/
theorem stripMap_policy_and_vlen_equivalence {α : Type}
    (pol1 pol2 : VsetvlPolicy) (vmax1 vmax2 : Nat)
    (hv1 : 0 < vmax1) (hv2 : 0 < vmax2)
    (src init : Nat → α) (f : α → α) (n j : Nat) :
    runStripMap pol1 vmax1 hv1 src init f { n := n, idx := 0, rem := n } j =
    runStripMap pol2 vmax2 hv2 src init f { n := n, idx := 0, rem := n } j := by
  rw [runStripMap_spec, runStripMap_spec]

/-- Record the exact list of `(idx, vl)` chunks visited by `runStripLoop`. -/
def stripChunkTrace (pol : VsetvlPolicy) (vmax : Nat) (hvmax : 0 < vmax)
    (st : StripState) : List (Nat × Nat) :=
  if hrem : 0 < st.rem then
    let _ := hrem
    let vl := pol.select st.rem vmax
    (st.idx, vl) :: stripChunkTrace pol vmax hvmax (stripStep pol vmax st)
  else
    []
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease pol st.rem vmax hrem hvmax

def traceTotalElems (tr : List (Nat × Nat)) : Nat :=
  tr.foldl (fun acc p => acc + p.2) 0

private theorem foldl_add_shift (tr : List (Nat × Nat)) (acc : Nat) :
    tr.foldl (fun a p => a + p.2) acc = acc + tr.foldl (fun a p => a + p.2) 0 := by
  induction tr generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + p.2), ih p.2]; omega

/-- Theorem 36 (Exact Chunk Partition Sum & Positive Bounded Lanes):
    The sum of `vl` across all chunks equals `st.rem` and every chunk has `1 ≤ vl ≤ vmax`. -/
theorem stripChunkTrace_sum_and_positive (pol : VsetvlPolicy) (vmax : Nat) (hvmax : 0 < vmax)
    (st : StripState) :
    traceTotalElems (stripChunkTrace pol vmax hvmax st) = st.rem ∧
    ∀ p ∈ stripChunkTrace pol vmax hvmax st, 1 ≤ p.2 ∧ p.2 ≤ vmax := by
  by_cases hpos : 0 < st.rem
  · unfold stripChunkTrace
    simp only [hpos, dite_true]
    have hb := vsetvl_bounds pol st.rem vmax hpos hvmax
    have hvlLeRem : pol.select st.rem vmax ≤ st.rem := Nat.le_trans hb.2 (Nat.min_le_left _ _)
    have hvlLeVmax : pol.select st.rem vmax ≤ vmax := Nat.le_trans hb.2 (Nat.min_le_right _ _)
    have hrec := stripChunkTrace_sum_and_positive pol vmax hvmax (stripStep pol vmax st)
    refine ⟨?_, ?_⟩
    · unfold traceTotalElems at hrec ⊢
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, hrec.1]
      simp only [stripStep]; omega
    · intro p hp
      simp only [List.mem_cons] at hp
      cases hp with
      | inl heq => subst heq; exact ⟨hb.1, hvlLeVmax⟩
      | inr htail => exact hrec.2 p htail
  · unfold stripChunkTrace
    simp only [hpos, dite_false]
    have hzero : st.rem = 0 := Nat.eq_zero_of_not_pos hpos
    refine ⟨by simp [traceTotalElems, hzero], fun p hp => nomatch hp⟩
termination_by st.rem
decreasing_by
  exact vsetvl_strict_decrease pol st.rem vmax hpos hvmax

/-! ============================================================================
    Part 5: End-to-End LP64D-Wrapped RVV Kernel Soundness
    ============================================================================ -/

/-- RVV strip-mining kernel running inside an LP64D function body: clobbers arbitrary
    scalar and vector registers (`v0..v31`) and transforms `[bufBase, bufBase + n)`. -/
def rvvKernelBody (pol : VsetvlPolicy) (vlen : Nat) (vt : VType)
    (hcfg : ValidVConfig vlen vt)
    (bufBase n : Nat) (src : Nat → Nat) (f : Nat → Nat)
    (clobberGpr : Gpr → Nat) (clobberFpr : Fpr → Nat) (clobberVreg : Vreg → Nat)
    (st : MachineState) : MachineState :=
  let hvmax : 0 < vlmax vlen vt :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (vlmax_pos_of_valid vlen vt hcfg)
  let outSlice := runStripMap pol (vlmax vlen vt) hvmax src
    (fun j => st.mem (bufBase + j)) f { n := n, idx := 0, rem := n }
  let mem' : Nat → Nat := fun a =>
    if bufBase ≤ a ∧ a < bufBase + n then outSlice (a - bufBase) else st.mem a
  { st with gpr := clobberGpr, fpr := clobberFpr, vreg := clobberVreg, mem := mem' }

/-- Theorem 37 (End-to-End LP64D + RVV Strip-Mining Kernel Soundness):
    Wrapping `rvvKernelBody` in an LP64D `standardFullFrame` simultaneously guarantees:
    (1) all 12 callee-save GPRs (`s0..s11`) preserved,
    (2) all 12 callee-save FPRs (`fs0..fs11`) preserved,
    (3) `ra` preserved and `sp` restored with 16-byte alignment,
    (4) caller stack (`≥ st.sp`) untouched,
    (5) exact `[0..n)` buffer element coverage, and
    (6) zero out-of-bounds vector lanes outside `[bufBase, bufBase + n)`. -/
theorem end_to_end_rv64_lp64d_rvv_kernel_sound
    (pol : VsetvlPolicy) (vlen : Nat) (vt : VType) (hcfg : ValidVConfig vlen vt)
    (localBytes bufBase n : Nat) (src : Nat → Nat) (f : Nat → Nat)
    (clobberGpr : Gpr → Nat) (clobberFpr : Fpr → Nat) (clobberVreg : Vreg → Nat)
    (st : MachineState)
    (hsp : isAligned16 st.sp)
    (hfit : frameSize (standardFullFrame localBytes) ≤ st.sp)
    (hbufDisjoint : bufBase + n ≤ (st.sp - frameSize (standardFullFrame localBytes)) + localBytes) :
    let fl := standardFullFrame localBytes
    let body := rvvKernelBody pol vlen vt hcfg bufBase n src f clobberGpr clobberFpr clobberVreg
    let stEnd := execWrappedCall fl body st
    (∀ r, isCalleeSaveGpr r = true → stEnd.gpr r = st.gpr r) ∧
    (∀ fr, isCalleeSaveFpr fr = true → stEnd.fpr fr = st.fpr fr) ∧
    stEnd.ra = st.ra ∧
    stEnd.sp = st.sp ∧
    isAligned16 stEnd.sp ∧
    (∀ a, st.sp ≤ a → stEnd.mem a = st.mem a) ∧
    (∀ j, j < n → stEnd.mem (bufBase + j) = f (src j)) ∧
    (∀ a, (a < bufBase ∨ bufBase + n ≤ a) →
      a < (st.sp - frameSize fl) + localBytes → stEnd.mem a = st.mem a) := by
  have hvalid : ValidBodyAt (standardFullFrame localBytes)
      (rvvKernelBody pol vlen vt hcfg bufBase n src f clobberGpr clobberFpr clobberVreg)
      (execPrologue (standardFullFrame localBytes) st) := by
    refine ⟨rfl, ?_⟩
    intro a ha
    have hspPro : (execPrologue (standardFullFrame localBytes) st).sp +
        (standardFullFrame localBytes).localBytes =
        (st.sp - frameSize (standardFullFrame localBytes)) + localBytes := rfl
    rw [hspPro] at ha
    simp only [rvvKernelBody]
    have hnot : ¬ (bufBase ≤ a ∧ a < bufBase + n) := by omega
    simp [hnot]
  have hraSp := lp64d_ra_and_sp_preservation (standardFullFrame localBytes) _ st hvalid rfl hsp hfit
  have hvmax : 0 < vlmax vlen vt :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (vlmax_pos_of_valid vlen vt hcfg)
  refine ⟨?_, ?_, hraSp.2.2.2, hraSp.2.1, hraSp.2.2.1, ?_, ?_, ?_⟩
  · intro r hr
    exact lp64d_saved_gpr_preservation (standardFullFrame localBytes) _ st hvalid
      calleeSaveLists_nodup_and_len.1 r ((mem_calleeSaveGprList_iff r).2 hr)
  · intro fr hfr
    exact lp64d_saved_fpr_preservation (standardFullFrame localBytes) _ st hvalid
      calleeSaveLists_nodup_and_len.2.2.1 fr ((mem_calleeSaveFprList_iff fr).2 hfr)
  · intro a hcaller
    exact lp64d_caller_stack_non_interference (standardFullFrame localBytes) _ st hvalid hfit a hcaller
  · intro j hj
    simp only [execWrappedCall, execEpilogue, rvvKernelBody]
    have hin : bufBase ≤ bufBase + j ∧ bufBase + j < bufBase + n := by omega
    simp only [hin, and_self, ite_true, Nat.add_sub_cancel_left]
    exact (stripMap_exact_coverage_and_zero_oob pol (vlmax vlen vt) hvmax src _ f n).1 j hj
  · intro a hout hbelow
    simp only [execWrappedCall, execEpilogue, rvvKernelBody]
    have hnot : ¬ (bufBase ≤ a ∧ a < bufBase + n) := by omega
    simp only [hnot, ite_false]
    exact execPrologue_mem_outside_save (standardFullFrame localBytes) st a (Or.inl hbelow)

end ZedVerify.Riscv64Lp64dRvvVectorVsetvlSound
