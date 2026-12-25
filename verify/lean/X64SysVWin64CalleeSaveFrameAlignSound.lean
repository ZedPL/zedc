/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 SysV AMD64 & Win64 ABI Callee-Save, 16-Byte RSP Alignment
  & Shadow Space Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64SysVWin64CalleeSaveFrameAlignSound.lean

  Formalizes x86-64 machine state (16 GPRs, 16 XMMs, RSP, byte-addressed stack)
  under both System V AMD64 ABI (`rbx, rbp, r12..r15`) and Microsoft Win64 ABI
  (`rbx, rbp, rdi, rsi, r12..r15`, `xmm6..xmm15`, 32-byte shadow/home space).
-/

namespace ZedVerify.X64SysVWin64CalleeSaveFrameAlignSound

/-! ============================================================================
    Part 1: Calling Convention (ABI), Registers, and Machine State
    ============================================================================ -/

inductive Abi where
  | sysv
  | win64
  deriving DecidableEq, Repr

inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

inductive Xmm where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr

/-- Callee-saved GPR predicate: SysV (`rbx,rbp,r12..r15`), Win64 (`rbx,rbp,rdi,rsi,r12..r15`). -/
def isCalleeSavedGpr (abi : Abi) (r : Gpr) : Bool :=
  match abi, r with
  | .sysv,  .rbx | .sysv,  .rbp | .sysv,  .r12 | .sysv,  .r13
  | .sysv,  .r14 | .sysv,  .r15 => true
  | .win64, .rbx | .win64, .rbp | .win64, .rdi | .win64, .rsi
  | .win64, .r12 | .win64, .r13 | .win64, .r14 | .win64, .r15 => true
  | _, _ => false

/-- Callee-saved XMM predicate: SysV (none), Win64 (`xmm6..xmm15`). -/
def isCalleeSavedXmm (abi : Abi) (x : Xmm) : Bool :=
  match abi, x with
  | .win64, .xmm6  | .win64, .xmm7  | .win64, .xmm8  | .win64, .xmm9
  | .win64, .xmm10 | .win64, .xmm11 | .win64, .xmm12 | .win64, .xmm13
  | .win64, .xmm14 | .win64, .xmm15 => true
  | _, _ => false
def calleeSavedGprs : Abi → List Gpr
  | .sysv  => [.rbx, .rbp, .r12, .r13, .r14, .r15]
  | .win64 => [.rbx, .rbp, .rdi, .rsi, .r12, .r13, .r14, .r15]
def calleeSavedXmms : Abi → List Xmm
  | .sysv  => []
  | .win64 => [.xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]
def shadowSpaceBytes : Abi → Nat
  | .sysv  => 0
  | .win64 => 32
theorem calleeSavedGprs_mem_iff (abi : Abi) (r : Gpr) :
    r ∈ calleeSavedGprs abi ↔ isCalleeSavedGpr abi r = true := by
  cases abi <;> cases r <;> decide
theorem calleeSavedXmms_mem_iff (abi : Abi) (x : Xmm) :
    x ∈ calleeSavedXmms abi ↔ isCalleeSavedXmm abi x = true := by
  cases abi <;> cases x <;> decide
theorem calleeSavedGprs_nodup (abi : Abi) : (calleeSavedGprs abi).Nodup := by
  cases abi <;> decide
theorem calleeSavedXmms_nodup (abi : Abi) : (calleeSavedXmms abi).Nodup := by
  cases abi <;> decide
theorem sysv_calleeSavedGpr_subset_win64 (r : Gpr) :
    isCalleeSavedGpr .sysv r = true → isCalleeSavedGpr .win64 r = true := by
  cases r <;> decide
theorem rsp_not_in_calleeSavedGprs (abi : Abi) : Gpr.rsp ∉ calleeSavedGprs abi := by
  cases abi <;> decide

/-- Abstract x86-64 machine state: 16 GPRs, 16 XMMs, dedicated RSP, and stack memory. -/
structure MachineState where
  gpr : Gpr → Nat
  xmm : Xmm → Nat
  rsp : Nat
  mem : Nat → Nat
def updateFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x
private theorem updateFn_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    updateFn f k v k = v := by simp [updateFn]
private theorem updateFn_other {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (v : β)
    (h : x ≠ k) : updateFn f k v x = f x := by simp [updateFn, h]

/-! ============================================================================
    Part 2: Frame Layout, 16-Byte Alignment Arithmetic & Region Disjointness
    ============================================================================ -/
def roundUp16 (n : Nat) : Nat := ((n + 15) / 16) * 16

theorem roundUp16_ge (n : Nat) : n ≤ roundUp16 n := by unfold roundUp16; omega
theorem roundUp16_mod16 (n : Nat) : roundUp16 n % 16 = 0 := by unfold roundUp16; omega

structure FrameSpec where
  abi        : Abi
  savedGprs  : List Gpr
  savedXmms  : List Xmm
  localBytes : Nat
  hasCalls   : Bool
  deriving DecidableEq, Repr

structure FrameWellFormed (f : FrameSpec) : Prop where
  gprsNodup : f.savedGprs.Nodup
  xmmsNodup : f.savedXmms.Nodup
  noRspPush : Gpr.rsp ∉ f.savedGprs
def gprSaveBytes (f : FrameSpec) : Nat := 8 * f.savedGprs.length
def xmmSaveBytes (f : FrameSpec) : Nat := 16 * f.savedXmms.length
def shadowBytes (f : FrameSpec) : Nat := if f.hasCalls then shadowSpaceBytes f.abi else 0
def localAlignedBytes (f : FrameSpec) : Nat := roundUp16 f.localBytes
def xmmBaseOff (f : FrameSpec) : Nat := shadowBytes f + localAlignedBytes f
def rawSubBytes (f : FrameSpec) : Nat := xmmBaseOff f + xmmSaveBytes f
def alignPadBytes (numGprs : Nat) : Nat := if numGprs % 2 = 0 then 8 else 0
def allocBytes (f : FrameSpec) : Nat := rawSubBytes f + alignPadBytes f.savedGprs.length
def totalFrameBytes (f : FrameSpec) : Nat := gprSaveBytes f + allocBytes f

theorem shadowBytes_mod16 (f : FrameSpec) : shadowBytes f % 16 = 0 := by
  unfold shadowBytes shadowSpaceBytes; cases f.hasCalls <;> cases f.abi <;> decide
theorem xmmBaseOff_mod16 (f : FrameSpec) : xmmBaseOff f % 16 = 0 := by
  unfold xmmBaseOff localAlignedBytes
  have h1 := shadowBytes_mod16 f; have h2 := roundUp16_mod16 f.localBytes; omega
theorem rawSubBytes_mod16 (f : FrameSpec) : rawSubBytes f % 16 = 0 := by
  unfold rawSubBytes xmmSaveBytes; have h1 := xmmBaseOff_mod16 f; omega
theorem allocBytes_ge_raw (f : FrameSpec) : rawSubBytes f ≤ allocBytes f := by
  unfold allocBytes; omega
theorem totalFrameBytes_mod16_eq_8 (f : FrameSpec) : totalFrameBytes f % 16 = 8 := by
  unfold totalFrameBytes gprSaveBytes allocBytes alignPadBytes
  have hraw := rawSubBytes_mod16 f; split <;> omega
theorem prologue_rsp_aligned_16 (f : FrameSpec) (rsp0 : Nat)
    (hEntry : rsp0 % 16 = 8) (hBound : totalFrameBytes f ≤ rsp0) :
    (rsp0 - totalFrameBytes f) % 16 = 0 := by
  have hMod := totalFrameBytes_mod16_eq_8 f; omega
theorem xmmSlot_aligned_16 (f : FrameSpec) (rspBody i : Nat) (hAligned : rspBody % 16 = 0) :
    (rspBody + (xmmBaseOff f + 16 * i)) % 16 = 0 := by
  have hBase := xmmBaseOff_mod16 f; omega
theorem frame_regions_disjoint_shadow (f : FrameSpec) (rspBody a : Nat)
    (hShadow : a < rspBody + shadowBytes f) :
    a < rspBody + xmmBaseOff f ∧ a < rspBody + allocBytes f := by
  unfold allocBytes rawSubBytes xmmBaseOff xmmSaveBytes; omega
theorem frame_regions_disjoint_xmm_gpr (f : FrameSpec) (rspBody a : Nat)
    (hXmm : a < rspBody + xmmBaseOff f + xmmSaveBytes f) :
    a < rspBody + allocBytes f := by
  unfold allocBytes rawSubBytes; omega

/-! ============================================================================
    Part 3: Instruction Language, Callee Effect & Operational Semantics
    ============================================================================ -/

/-- Effect of an ABI-compliant callee: may clobber caller-saved GPRs, caller-saved XMMs,
    and (under Win64) the 32-byte shadow/home space `[rsp, rsp + 32)`. -/
structure CalleeEffect where
  clobberGpr    : Gpr → Nat
  clobberXmm    : Xmm → Nat
  clobberShadow : Nat → Nat

inductive Instr where
  | push       (r : Gpr)
  | pop        (r : Gpr)
  | subRsp     (n : Nat)
  | addRsp     (n : Nat)
  | saveXmm    (off : Nat) (x : Xmm)
  | restoreXmm (off : Nat) (x : Xmm)
  | movGpr     (dst : Gpr) (val : Nat)
  | movXmm     (dst : Xmm) (val : Nat)
  | storeLocal (off : Nat) (val : Nat)
  | call       (abi : Abi) (eff : CalleeEffect)
def applyCallEffect (abi : Abi) (eff : CalleeEffect) (s : MachineState) : MachineState :=
  { gpr := fun r => if isCalleeSavedGpr abi r || r == .rsp then s.gpr r else eff.clobberGpr r
    xmm := fun x => if isCalleeSavedXmm abi x then s.xmm x else eff.clobberXmm x
    rsp := s.rsp
    mem := fun a =>
      if s.rsp ≤ a ∧ a < s.rsp + shadowSpaceBytes abi then eff.clobberShadow (a - s.rsp)
      else s.mem a }
def execInstr (s : MachineState) : Instr → MachineState
  | .push r           => { s with rsp := s.rsp - 8, mem := updateFn s.mem (s.rsp - 8) (s.gpr r) }
  | .pop r            => { s with rsp := s.rsp + 8, gpr := updateFn s.gpr r (s.mem s.rsp) }
  | .subRsp n         => { s with rsp := s.rsp - n }
  | .addRsp n         => { s with rsp := s.rsp + n }
  | .saveXmm off x    => { s with mem := updateFn s.mem (s.rsp + off) (s.xmm x) }
  | .restoreXmm off x => { s with xmm := updateFn s.xmm x (s.mem (s.rsp + off)) }
  | .movGpr dst val   => { s with gpr := updateFn s.gpr dst val }
  | .movXmm dst val   => { s with xmm := updateFn s.xmm dst val }
  | .storeLocal off v => { s with mem := updateFn s.mem (s.rsp + off) v }
  | .call abi eff     => applyCallEffect abi eff s
def execProg (s : MachineState) (p : List Instr) : MachineState := p.foldl execInstr s

/-- Alignment- and underflow-checked execution semantics (traps with `none` on fault). -/
def safeExecInstr (abi : Abi) (s : MachineState) : Instr → Option MachineState
  | .push r           => if 8 ≤ s.rsp then some (execInstr s (.push r)) else none
  | .pop r            => some (execInstr s (.pop r))
  | .subRsp n         => if n ≤ s.rsp then some (execInstr s (.subRsp n)) else none
  | .addRsp n         => some (execInstr s (.addRsp n))
  | .saveXmm off x    => if (s.rsp + off) % 16 = 0 then some (execInstr s (.saveXmm off x)) else none
  | .restoreXmm off x => if (s.rsp + off) % 16 = 0 then some (execInstr s (.restoreXmm off x)) else none
  | .movGpr dst val   => some (execInstr s (.movGpr dst val))
  | .movXmm dst val   => some (execInstr s (.movXmm dst val))
  | .storeLocal off v => some (execInstr s (.storeLocal off v))
  | .call callAbi eff => if callAbi = abi ∧ s.rsp % 16 = 0 then some (execInstr s (.call callAbi eff)) else none
def safeExecProg (abi : Abi) (s : MachineState) : List Instr → Option MachineState
  | []        => some s
  | i :: rest => (safeExecInstr abi s i).bind (fun s' => safeExecProg abi s' rest)
def stepN : Nat → MachineState → List Instr → Option MachineState
  | _, s, []              => some s
  | 0, _, _ :: _          => none
  | fuel + 1, s, i :: rst => stepN fuel (execInstr s i) rst
private theorem execProg_nil (s : MachineState) : execProg s [] = s := rfl
private theorem execProg_cons (s : MachineState) (i : Instr) (p : List Instr) :
    execProg s (i :: p) = execProg (execInstr s i) p := rfl
theorem execProg_append (s : MachineState) (p1 p2 : List Instr) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, execProg_cons]; exact ih (execInstr s i)
theorem safeExecProg_append (abi : Abi) (s : MachineState) (p1 p2 : List Instr) :
    safeExecProg abi s (p1 ++ p2) =
      (safeExecProg abi s p1).bind (fun s' => safeExecProg abi s' p2) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, safeExecProg]
      cases safeExecInstr abi s i with
      | none => rfl
      | some s' => exact ih s'
theorem stepN_terminates_equiv (s : MachineState) (p : List Instr) :
    stepN p.length s p = some (execProg s p) := by
  induction p generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.length_cons, stepN, execProg_cons]; exact ih (execInstr s i)

/-! ============================================================================
    Part 4: Prologue & Epilogue Synthesis and Symmetry Proofs
    ============================================================================ -/
def emitPushGprs : List Gpr → List Instr
  | []      => []
  | g :: gs => Instr.push g :: emitPushGprs gs
def emitPopGprs : List Gpr → List Instr
  | []      => []
  | g :: gs => emitPopGprs gs ++ [Instr.pop g]
def emitSaveXmmsAux (base : Nat) : Nat → List Xmm → List Instr
  | _, []        => []
  | idx, x :: xs => Instr.saveXmm (base + 16 * idx) x :: emitSaveXmmsAux base (idx + 1) xs
def emitRestoreXmmsAux (base : Nat) : Nat → List Xmm → List Instr
  | _, []        => []
  | idx, x :: xs => Instr.restoreXmm (base + 16 * idx) x :: emitRestoreXmmsAux base (idx + 1) xs
def emitSaveXmms (base : Nat) (xs : List Xmm) : List Instr := emitSaveXmmsAux base 0 xs
def emitRestoreXmms (base : Nat) (xs : List Xmm) : List Instr := emitRestoreXmmsAux base 0 xs

def emitPrologue (f : FrameSpec) : List Instr :=
  emitPushGprs f.savedGprs ++ [Instr.subRsp (allocBytes f)] ++ emitSaveXmms (xmmBaseOff f) f.savedXmms
def emitEpilogue (f : FrameSpec) : List Instr :=
  emitRestoreXmms (xmmBaseOff f) f.savedXmms ++ [Instr.addRsp (allocBytes f)] ++ emitPopGprs f.savedGprs
theorem pushGprs_state (s : MachineState) (gs : List Gpr) :
    (execProg s (emitPushGprs gs)).rsp = s.rsp - 8 * gs.length ∧
    (∀ r, (execProg s (emitPushGprs gs)).gpr r = s.gpr r) ∧
    (∀ x, (execProg s (emitPushGprs gs)).xmm x = s.xmm x) := by
  induction gs generalizing s with
  | nil => simp [emitPushGprs, execProg]
  | cons g rest ih =>
      simp only [emitPushGprs, execProg_cons, List.length_cons]
      have ⟨h1, h2, h3⟩ := ih (execInstr s (.push g))
      refine ⟨by rw [h1]; simp only [execInstr]; omega, h2, h3⟩
theorem pushGprs_mem_outside (s : MachineState) (gs : List Gpr) (a : Nat)
    (hBound : 8 * gs.length ≤ s.rsp)
    (hOut : a ≥ s.rsp ∨ a < s.rsp - 8 * gs.length) :
    (execProg s (emitPushGprs gs)).mem a = s.mem a := by
  induction gs generalizing s with
  | nil => simp [emitPushGprs, execProg]
  | cons g rest ih =>
      simp only [emitPushGprs, execProg_cons]
      simp only [List.length_cons] at hBound hOut
      have hB' : 8 * rest.length ≤ (execInstr s (.push g)).rsp := by simp only [execInstr]; omega
      have hR' : a ≥ (execInstr s (.push g)).rsp ∨ a < (execInstr s (.push g)).rsp - 8 * rest.length := by
        simp only [execInstr]; omega
      rw [ih (execInstr s (.push g)) hB' hR']
      exact updateFn_other s.mem (s.gpr g) (by omega)
theorem pushGprs_safe (abi : Abi) (s : MachineState) (gs : List Gpr)
    (hBound : 8 * gs.length ≤ s.rsp) :
    safeExecProg abi s (emitPushGprs gs) = some (execProg s (emitPushGprs gs)) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.length_cons] at hBound
      simp only [emitPushGprs, safeExecProg, safeExecInstr, execProg_cons]
      have h8 : 8 ≤ s.rsp := by omega
      simp only [h8, ite_true, Option.bind_some]
      exact ih (execInstr s (.push g)) (by simp only [execInstr]; omega)
theorem popGprs_state (s : MachineState) (gs : List Gpr) :
    (execProg s (emitPopGprs gs)).rsp = s.rsp + 8 * gs.length ∧
    (∀ a, (execProg s (emitPopGprs gs)).mem a = s.mem a) ∧
    (∀ x, (execProg s (emitPopGprs gs)).xmm x = s.xmm x) := by
  induction gs generalizing s with
  | nil => simp [emitPopGprs, execProg]
  | cons g rest ih =>
      simp only [emitPopGprs, execProg_append, execProg_cons, execProg_nil, execInstr, List.length_cons]
      have ⟨h1, h2, h3⟩ := ih s
      exact ⟨by rw [h1]; omega, h2, h3⟩
theorem popGprs_safe (abi : Abi) (s : MachineState) (gs : List Gpr) :
    safeExecProg abi s (emitPopGprs gs) = some (execProg s (emitPopGprs gs)) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
      simp only [emitPopGprs, safeExecProg_append, execProg_append]; rw [ih s]; rfl
theorem popGprs_gpr_not_mem (s : MachineState) (gs : List Gpr) (r : Gpr) (hNot : r ∉ gs) :
    (execProg s (emitPopGprs gs)).gpr r = s.gpr r := by
  induction gs generalizing s with
  | nil => simp [emitPopGprs, execProg]
  | cons g rest ih =>
      simp only [emitPopGprs, execProg_append, execProg_cons, execProg_nil, execInstr]
      rw [updateFn_other _ _ (fun h => hNot (by simp [h]))]
      exact ih s (fun h => hNot (List.mem_cons_of_mem g h))

/-- Core GPR push/pop symmetry: pushing `gs`, reaching any `sMid` with matching `rsp`
    and intact GPR save area, then popping in reverse restores `rsp` and every `r ∈ gs`. -/
theorem push_pop_gprs_symmetry (s0 sMid : MachineState) (gs : List Gpr)
    (hBound : 8 * gs.length ≤ s0.rsp)
    (hRsp : sMid.rsp = s0.rsp - 8 * gs.length)
    (hMem : ∀ a, s0.rsp - 8 * gs.length ≤ a → a < s0.rsp →
      sMid.mem a = (execProg s0 (emitPushGprs gs)).mem a) :
    (execProg sMid (emitPopGprs gs)).rsp = s0.rsp ∧
    (∀ r, r ∈ gs → (execProg sMid (emitPopGprs gs)).gpr r = s0.gpr r) := by
  induction gs generalizing s0 sMid with
  | nil => exact ⟨by simp [emitPopGprs, execProg, hRsp], fun _ hr => nomatch hr⟩
  | cons g rest ih =>
      let s1 := execInstr s0 (.push g)
      simp only [List.length_cons] at hBound hRsp
      have hBound1 : 8 * rest.length ≤ s1.rsp := by simp only [s1, execInstr]; omega
      have hRsp1 : sMid.rsp = s1.rsp - 8 * rest.length := by simp only [s1, execInstr]; omega
      have hMem1 : ∀ a, s1.rsp - 8 * rest.length ≤ a → a < s1.rsp →
          sMid.mem a = (execProg s1 (emitPushGprs rest)).mem a := by
        intro a ha1 ha2
        simp only [s1, execInstr] at ha1 ha2
        have hm := hMem a (by simp only [List.length_cons]; omega) (by omega)
        simpa only [emitPushGprs, execProg_cons] using hm
      have ⟨hPopRsp, hPopGpr⟩ := ih s1 sMid hBound1 hRsp1 hMem1
      have hMidTop : sMid.mem (s0.rsp - 8) = s0.gpr g := by
        rw [hMem (s0.rsp - 8) (by simp only [List.length_cons]; omega) (by omega)]
        simp only [emitPushGprs, execProg_cons]
        rw [pushGprs_mem_outside s1 rest (s0.rsp - 8) hBound1 (Or.inl (by simp only [s1, execInstr]; omega))]
        simp [s1, execInstr, updateFn]
      simp only [emitPopGprs, execProg_append, execProg_cons, execProg_nil, execInstr]
      have hAfterRsp : (execProg sMid (emitPopGprs rest)).rsp = s0.rsp - 8 := by
        simpa [s1, execInstr] using hPopRsp
      have hAfterMem : (execProg sMid (emitPopGprs rest)).mem (s0.rsp - 8) = s0.gpr g := by
        rw [(popGprs_state sMid rest).2.1, hMidTop]
      refine ⟨by rw [hAfterRsp]; omega, fun r hr => ?_⟩
      by_cases hrg : r = g
      · subst hrg; rw [updateFn_same, hAfterRsp, hAfterMem]
      · rw [updateFn_other _ _ hrg]
        have hrRest : r ∈ rest := by cases hr with | head => exact absurd rfl hrg | tail _ h => exact h
        simpa [s1, execInstr] using hPopGpr r hrRest
theorem saveXmmsAux_state (s : MachineState) (base idx : Nat) (xs : List Xmm) :
    (execProg s (emitSaveXmmsAux base idx xs)).rsp = s.rsp ∧
    (∀ r, (execProg s (emitSaveXmmsAux base idx xs)).gpr r = s.gpr r) ∧
    (∀ x, (execProg s (emitSaveXmmsAux base idx xs)).xmm x = s.xmm x) := by
  induction xs generalizing s idx with
  | nil => simp [emitSaveXmmsAux, execProg]
  | cons y rest ih =>
      simp only [emitSaveXmmsAux, execProg_cons]
      exact ih (execInstr s (.saveXmm (base + 16 * idx) y)) (idx + 1)
theorem saveXmmsAux_mem_outside (s : MachineState) (base idx : Nat) (xs : List Xmm) (a : Nat)
    (hOut : a < s.rsp + base + 16 * idx ∨ a ≥ s.rsp + base + 16 * (idx + xs.length)) :
    (execProg s (emitSaveXmmsAux base idx xs)).mem a = s.mem a := by
  induction xs generalizing s idx with
  | nil => simp [emitSaveXmmsAux, execProg]
  | cons x rest ih =>
      simp only [emitSaveXmmsAux, execProg_cons]
      simp only [List.length_cons] at hOut
      rw [ih (execInstr s (.saveXmm (base + 16 * idx) x)) (idx + 1) (by simp only [execInstr]; omega)]
      exact updateFn_other s.mem (s.xmm x) (by omega)
theorem saveXmmsAux_safe (abi : Abi) (s : MachineState) (base idx : Nat) (xs : List Xmm)
    (hRsp : s.rsp % 16 = 0) (hBase : base % 16 = 0) :
    safeExecProg abi s (emitSaveXmmsAux base idx xs) =
      some (execProg s (emitSaveXmmsAux base idx xs)) := by
  induction xs generalizing s idx with
  | nil => rfl
  | cons x rest ih =>
      simp only [emitSaveXmmsAux, safeExecProg, safeExecInstr, execProg_cons]
      have hAl : (s.rsp + (base + 16 * idx)) % 16 = 0 := by omega
      simp only [hAl, ite_true, Option.bind_some]
      exact ih (execInstr s (.saveXmm (base + 16 * idx) x)) (idx + 1) hRsp
theorem restoreXmmsAux_state (s : MachineState) (base idx : Nat) (xs : List Xmm) :
    (execProg s (emitRestoreXmmsAux base idx xs)).rsp = s.rsp ∧
    (∀ r, (execProg s (emitRestoreXmmsAux base idx xs)).gpr r = s.gpr r) ∧
    (∀ a, (execProg s (emitRestoreXmmsAux base idx xs)).mem a = s.mem a) := by
  induction xs generalizing s idx with
  | nil => simp [emitRestoreXmmsAux, execProg]
  | cons x rest ih =>
      simp only [emitRestoreXmmsAux, execProg_cons]
      exact ih (execInstr s (.restoreXmm (base + 16 * idx) x)) (idx + 1)
theorem restoreXmmsAux_safe (abi : Abi) (s : MachineState) (base idx : Nat) (xs : List Xmm)
    (hRsp : s.rsp % 16 = 0) (hBase : base % 16 = 0) :
    safeExecProg abi s (emitRestoreXmmsAux base idx xs) =
      some (execProg s (emitRestoreXmmsAux base idx xs)) := by
  induction xs generalizing s idx with
  | nil => rfl
  | cons x rest ih =>
      simp only [emitRestoreXmmsAux, safeExecProg, safeExecInstr, execProg_cons]
      have hAl : (s.rsp + (base + 16 * idx)) % 16 = 0 := by omega
      simp only [hAl, ite_true, Option.bind_some]
      exact ih (execInstr s (.restoreXmm (base + 16 * idx) x)) (idx + 1) hRsp
theorem restoreXmmsAux_xmm_not_mem (s : MachineState) (base idx : Nat) (xs : List Xmm)
    (x : Xmm) (hNot : x ∉ xs) :
    (execProg s (emitRestoreXmmsAux base idx xs)).xmm x = s.xmm x := by
  induction xs generalizing s idx with
  | nil => simp [emitRestoreXmmsAux, execProg]
  | cons y rest ih =>
      simp only [emitRestoreXmmsAux, execProg_cons]
      rw [ih (execInstr s (.restoreXmm (base + 16 * idx) y)) (idx + 1) (fun h => hNot (List.mem_cons_of_mem y h))]
      exact updateFn_other s.xmm _ (fun h => hNot (by simp [h]))

/-- Core XMM save/restore symmetry: saving `xs` (`xs.Nodup`) at `base`, reaching any `sMid`
    with matching `rsp` and intact XMM save slots, then restoring restores every `x ∈ xs`. -/
theorem save_restore_xmmsAux_symmetry (s0 sMid : MachineState) (base idx : Nat) (xs : List Xmm)
    (hNodup : xs.Nodup) (hRsp : sMid.rsp = s0.rsp)
    (hMem : ∀ a, s0.rsp + base + 16 * idx ≤ a → a < s0.rsp + base + 16 * (idx + xs.length) →
      sMid.mem a = (execProg s0 (emitSaveXmmsAux base idx xs)).mem a) :
    ∀ x, x ∈ xs → (execProg sMid (emitRestoreXmmsAux base idx xs)).xmm x = s0.xmm x := by
  induction xs generalizing s0 sMid idx with
  | nil => intro _ hx; cases hx
  | cons y rest ih =>
      have ⟨hNotIn, hRestNodup⟩ := List.nodup_cons.mp hNodup
      let s1 := execInstr s0 (.saveXmm (base + 16 * idx) y)
      let sMid1 := execInstr sMid (.restoreXmm (base + 16 * idx) y)
      have hSlotVal : sMid.mem (sMid.rsp + (base + 16 * idx)) = s0.xmm y := by
        rw [hRsp, hMem (s0.rsp + (base + 16 * idx)) (by omega) (by simp only [List.length_cons]; omega)]
        simp only [emitSaveXmmsAux, execProg_cons]
        rw [saveXmmsAux_mem_outside s1 base (idx + 1) rest _ (Or.inl (by simp only [s1, execInstr]; omega))]
        simp [s1, execInstr, updateFn]
      intro x hx
      simp only [emitRestoreXmmsAux, execProg_cons]
      by_cases hxy : x = y
      · subst hxy
        rw [restoreXmmsAux_xmm_not_mem sMid1 base (idx + 1) rest x hNotIn]
        simp only [sMid1, execInstr, updateFn_same, hSlotVal]
      · have hxRest : x ∈ rest := by cases hx with | head => exact absurd rfl hxy | tail _ h => exact h
        have hMem1 : ∀ a, s1.rsp + base + 16 * (idx + 1) ≤ a →
            a < s1.rsp + base + 16 * ((idx + 1) + rest.length) →
            sMid1.mem a = (execProg s1 (emitSaveXmmsAux base (idx + 1) rest)).mem a := by
          intro a ha1 ha2
          simp only [s1, execInstr] at ha1 ha2
          have hm := hMem a (by omega) (by simp only [List.length_cons]; omega)
          simpa only [sMid1, s1, emitSaveXmmsAux, execProg_cons, execInstr] using hm
        exact ih s1 sMid1 (idx + 1) hRestNodup (by simpa [s1, sMid1, execInstr] using hRsp) hMem1 x hxRest
theorem save_restore_xmms_symmetry (s0 sMid : MachineState) (base : Nat) (xs : List Xmm)
    (hNodup : xs.Nodup) (hRsp : sMid.rsp = s0.rsp)
    (hMem : ∀ a, s0.rsp + base ≤ a → a < s0.rsp + base + 16 * xs.length →
      sMid.mem a = (execProg s0 (emitSaveXmms base xs)).mem a) :
    ∀ x, x ∈ xs → (execProg sMid (emitRestoreXmms base xs)).xmm x = s0.xmm x :=
  save_restore_xmmsAux_symmetry s0 sMid base 0 xs hNodup hRsp
    (fun a ha1 ha2 => hMem a (by omega) (by omega))

/-! ============================================================================
    Part 5: Body Validity, Non-Interference & Call-Site 16-Byte Alignment
    ============================================================================ -/
def ValidBodyInstr (f : FrameSpec) : Instr → Prop
  | .movGpr dst _     => dst ≠ .rsp ∧ (isCalleeSavedGpr f.abi dst = true → dst ∈ f.savedGprs)
  | .movXmm dst _     => isCalleeSavedXmm f.abi dst = true → dst ∈ f.savedXmms
  | .storeLocal off _ => shadowBytes f ≤ off ∧ off < xmmBaseOff f
  | .call callAbi _   => callAbi = f.abi ∧ f.hasCalls = true
  | _                 => False
def ValidBody (f : FrameSpec) (body : List Instr) : Prop :=
  ∀ i, i ∈ body → ValidBodyInstr f i
theorem validBodyInstr_preserves_rsp (f : FrameSpec) (s : MachineState) (i : Instr)
    (h : ValidBodyInstr f i) : (execInstr s i).rsp = s.rsp := by
  cases i <;> simp [ValidBodyInstr] at h <;> simp [execInstr, applyCallEffect]
theorem validBody_preserves_rsp (f : FrameSpec) (s : MachineState) (body : List Instr)
    (h : ValidBody f body) : (execProg s body).rsp = s.rsp := by
  induction body generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [execProg_cons]
      rw [ih (execInstr s i) (fun j hj => h j (List.mem_cons_of_mem i hj)),
          validBodyInstr_preserves_rsp f s i (h i (List.mem_cons_self ..))]
theorem validBodyInstr_preserves_mem_ge_xmmBase (f : FrameSpec) (s : MachineState) (i : Instr)
    (h : ValidBodyInstr f i) (a : Nat) (ha : s.rsp + xmmBaseOff f ≤ a) :
    (execInstr s i).mem a = s.mem a := by
  cases i with
  | movGpr _ _ | movXmm _ _ => rfl
  | storeLocal off val =>
      simp only [ValidBodyInstr] at h; simp only [execInstr]
      exact updateFn_other s.mem val (by omega)
  | call callAbi eff =>
      simp only [ValidBodyInstr] at h; rcases h with ⟨rfl, hCalls⟩
      simp only [execInstr, applyCallEffect]
      have hNotIn : ¬ (s.rsp ≤ a ∧ a < s.rsp + shadowSpaceBytes f.abi) := by
        unfold xmmBaseOff shadowBytes at ha; rw [hCalls] at ha; simp only [ite_true] at ha; omega
      simp only [hNotIn, ite_false]
  | push _ | pop _ | subRsp _ | addRsp _ | saveXmm _ _ | restoreXmm _ _ =>
      simp [ValidBodyInstr] at h
theorem validBody_preserves_mem_ge_xmmBase (f : FrameSpec) (s : MachineState) (body : List Instr)
    (h : ValidBody f body) (a : Nat) (ha : s.rsp + xmmBaseOff f ≤ a) :
    (execProg s body).mem a = s.mem a := by
  induction body generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [execProg_cons]
      have hi := h i (List.mem_cons_self ..)
      rw [ih (execInstr s i) (fun j hj => h j (List.mem_cons_of_mem i hj))
            (by rw [validBodyInstr_preserves_rsp f s i hi]; exact ha)]
      exact validBodyInstr_preserves_mem_ge_xmmBase f s i hi a ha
theorem validBody_preserves_unsaved_callee_gpr (f : FrameSpec) (s : MachineState)
    (body : List Instr) (h : ValidBody f body) (r : Gpr)
    (hCallee : isCalleeSavedGpr f.abi r = true) (hNotSaved : r ∉ f.savedGprs) :
    (execProg s body).gpr r = s.gpr r := by
  induction body generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [execProg_cons]
      have hi := h i (List.mem_cons_self ..)
      rw [ih (execInstr s i) (fun j hj => h j (List.mem_cons_of_mem i hj))]
      cases i with
      | movGpr dst val =>
          simp only [ValidBodyInstr] at hi; simp only [execInstr]
          exact updateFn_other s.gpr val (fun heq => by subst heq; exact hNotSaved (hi.2 hCallee))
      | movXmm _ _ | storeLocal _ _ => rfl
      | call callAbi eff =>
          simp only [ValidBodyInstr] at hi; rcases hi with ⟨rfl, _⟩
          simp [execInstr, applyCallEffect, hCallee]
      | push _ | pop _ | subRsp _ | addRsp _ | saveXmm _ _ | restoreXmm _ _ =>
          simp [ValidBodyInstr] at hi
theorem validBody_preserves_unsaved_callee_xmm (f : FrameSpec) (s : MachineState)
    (body : List Instr) (h : ValidBody f body) (x : Xmm)
    (hCallee : isCalleeSavedXmm f.abi x = true) (hNotSaved : x ∉ f.savedXmms) :
    (execProg s body).xmm x = s.xmm x := by
  induction body generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [execProg_cons]
      have hi := h i (List.mem_cons_self ..)
      rw [ih (execInstr s i) (fun j hj => h j (List.mem_cons_of_mem i hj))]
      cases i with
      | movXmm dst val =>
          simp only [ValidBodyInstr] at hi; simp only [execInstr]
          exact updateFn_other s.xmm val (fun heq => by subst heq; exact hNotSaved (hi hCallee))
      | movGpr _ _ | storeLocal _ _ => rfl
      | call callAbi eff =>
          simp only [ValidBodyInstr] at hi; rcases hi with ⟨rfl, _⟩
          simp [execInstr, applyCallEffect, hCallee]
      | push _ | pop _ | subRsp _ | addRsp _ | saveXmm _ _ | restoreXmm _ _ =>
          simp [ValidBodyInstr] at hi

/-- At EVERY `call` site reachable inside a valid body, `rsp % 16 = 0` holds. -/
theorem call_site_16byte_aligned (f : FrameSpec) (s0 : MachineState)
    (pre suf : List Instr) (callAbi : Abi) (eff : CalleeEffect)
    (hEntry : s0.rsp % 16 = 8) (hBound : totalFrameBytes f ≤ s0.rsp)
    (hValid : ValidBody f (pre ++ Instr.call callAbi eff :: suf)) :
    (execProg (execProg s0 (emitPrologue f)) pre).rsp % 16 = 0 := by
  rw [validBody_preserves_rsp f _ pre (fun i hi => hValid i (List.mem_append_left _ hi))]
  unfold emitPrologue emitSaveXmms
  rw [execProg_append, execProg_append, (saveXmmsAux_state ..).1]
  simp only [execProg_cons, execProg_nil, execInstr]
  rw [(pushGprs_state s0 f.savedGprs).1]
  have hEq : s0.rsp - 8 * f.savedGprs.length - allocBytes f = s0.rsp - totalFrameBytes f := by
    unfold totalFrameBytes gprSaveBytes; omega
  rw [hEq]; exact prologue_rsp_aligned_16 f s0.rsp hEntry hBound

/-- Win64 shadow-space isolation: a compliant Win64 `call` preserves all memory at `a ≥ s.rsp + 32`. -/
theorem win64_call_shadow_space_safe (f : FrameSpec) (s : MachineState) (eff : CalleeEffect)
    (hWin : f.abi = .win64) (a : Nat) (ha : s.rsp + 32 ≤ a) :
    (execInstr s (.call f.abi eff)).mem a = s.mem a := by
  simp only [execInstr, applyCallEffect, hWin, shadowSpaceBytes]
  have hNot : ¬ (s.rsp ≤ a ∧ a < s.rsp + 32) := by omega
  simp only [hNot, ite_false]
theorem validBody_safe (f : FrameSpec) (s : MachineState) (body : List Instr)
    (hValid : ValidBody f body) (hAligned : s.rsp % 16 = 0) :
    safeExecProg f.abi s body = some (execProg s body) := by
  induction body generalizing s with
  | nil => rfl
  | cons i rest ih =>
      have hi := hValid i (List.mem_cons_self ..)
      have hStep : safeExecInstr f.abi s i = some (execInstr s i) := by
        cases i with
        | movGpr _ _ | movXmm _ _ | storeLocal _ _ => rfl
        | call callAbi eff =>
            simp only [ValidBodyInstr] at hi; rcases hi with ⟨rfl, _⟩; simp [safeExecInstr, hAligned]
        | push _ | pop _ | subRsp _ | addRsp _ | saveXmm _ _ | restoreXmm _ _ =>
            simp [ValidBodyInstr] at hi
      simp only [safeExecProg, execProg_cons, hStep, Option.bind_some]
      exact ih (execInstr s i) (fun j hj => hValid j (List.mem_cons_of_mem i hj))
        (by rw [validBodyInstr_preserves_rsp f s i hi]; exact hAligned)

/-! ============================================================================
    Part 6: End-to-End ABI Soundness, Safety (Progress) & Equivalence
    ============================================================================ -/
def compileFunction (f : FrameSpec) (body : List Instr) : List Instr :=
  emitPrologue f ++ body ++ emitEpilogue f
private theorem prologue_state_invariants (f : FrameSpec) (s0 : MachineState)
    (hBound : totalFrameBytes f ≤ s0.rsp) :
    let sP := execProg s0 (emitPrologue f)
    sP.rsp = s0.rsp - totalFrameBytes f ∧
    (∀ r, sP.gpr r = s0.gpr r) ∧
    (∀ x, sP.xmm x = s0.xmm x) ∧
    (∀ a, a ≥ s0.rsp → sP.mem a = s0.mem a) ∧
    (∀ a, s0.rsp - gprSaveBytes f ≤ a → a < s0.rsp →
      sP.mem a = (execProg s0 (emitPushGprs f.savedGprs)).mem a) := by
  unfold emitPrologue emitSaveXmms
  rw [execProg_append, execProg_append]
  let sPush := execProg s0 (emitPushGprs f.savedGprs)
  let sSub  := execProg sPush [Instr.subRsp (allocBytes f)]
  have ⟨hPushRsp, hPushGpr, hPushXmm⟩ := pushGprs_state s0 f.savedGprs
  have hSubRsp : sSub.rsp = s0.rsp - totalFrameBytes f := by
    simp only [sSub, execProg_cons, execProg_nil, execInstr, sPush, hPushRsp, totalFrameBytes, gprSaveBytes]
    omega
  have hBoundGpr : 8 * f.savedGprs.length ≤ s0.rsp := by
    unfold totalFrameBytes gprSaveBytes at hBound; omega
  refine ⟨by rw [(saveXmmsAux_state ..).1, hSubRsp],
          fun r => by rw [(saveXmmsAux_state ..).2.1]; exact hPushGpr r,
          fun x => by rw [(saveXmmsAux_state ..).2.2]; exact hPushXmm x,
          ?_, ?_⟩
  · intro a ha
    have hOutXmm : a < sSub.rsp + xmmBaseOff f + 16 * 0 ∨
                   a ≥ sSub.rsp + xmmBaseOff f + 16 * (0 + f.savedXmms.length) := by
      right; rw [hSubRsp]
      unfold totalFrameBytes gprSaveBytes allocBytes rawSubBytes xmmSaveBytes at hBound ⊢; omega
    rw [saveXmmsAux_mem_outside sSub (xmmBaseOff f) 0 f.savedXmms a hOutXmm]
    exact pushGprs_mem_outside s0 f.savedGprs a hBoundGpr (Or.inl ha)
  · intro a ha1 ha2
    unfold gprSaveBytes at ha1
    have hOutXmm : a < sSub.rsp + xmmBaseOff f + 16 * 0 ∨
                   a ≥ sSub.rsp + xmmBaseOff f + 16 * (0 + f.savedXmms.length) := by
      right; rw [hSubRsp]
      unfold totalFrameBytes gprSaveBytes allocBytes rawSubBytes xmmSaveBytes at hBound ⊢; omega
    rw [saveXmmsAux_mem_outside sSub (xmmBaseOff f) 0 f.savedXmms a hOutXmm]
    rfl

/-- **Main Theorem 1 (RSP Symmetry):** Any compiled function restores `RSP` identically. -/
theorem function_preserves_rsp (f : FrameSpec) (s0 : MachineState) (body : List Instr)
    (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body) :
    (execProg s0 (compileFunction f body)).rsp = s0.rsp := by
  have ⟨hProRsp, _, _, _, _⟩ := prologue_state_invariants f s0 hBound
  unfold compileFunction emitEpilogue emitRestoreXmms
  rw [execProg_append, execProg_append, execProg_append, execProg_append, (popGprs_state ..).1]
  simp only [execProg_cons, execProg_nil, execInstr]
  rw [(restoreXmmsAux_state ..).1, validBody_preserves_rsp f _ body hValid, hProRsp]
  unfold totalFrameBytes gprSaveBytes at hBound ⊢; omega

/-- General GPR preservation: any GPR saved in `f.savedGprs` or untouched by `body` is preserved. -/
theorem function_preserves_gpr_gen (f : FrameSpec) (s0 : MachineState)
    (body : List Instr) (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body) (r : Gpr)
    (hUntouched : r ∉ f.savedGprs →
      (execProg (execProg s0 (emitPrologue f)) body).gpr r = (execProg s0 (emitPrologue f)).gpr r) :
    (execProg s0 (compileFunction f body)).gpr r = s0.gpr r := by
  have ⟨hProRsp, hProGpr, _, _, hProGprMem⟩ := prologue_state_invariants f s0 hBound
  unfold compileFunction emitEpilogue emitRestoreXmms
  rw [execProg_append, execProg_append, execProg_append, execProg_append]
  let sPro := execProg s0 (emitPrologue f)
  let sBody := execProg sPro body
  let sRestXmm := execProg sBody (emitRestoreXmmsAux (xmmBaseOff f) 0 f.savedXmms)
  let sAdd := execProg sRestXmm [Instr.addRsp (allocBytes f)]
  have hBodyRsp : sBody.rsp = s0.rsp - totalFrameBytes f := by
    rw [validBody_preserves_rsp f sPro body hValid, hProRsp]
  have hAddRsp : sAdd.rsp = s0.rsp - 8 * f.savedGprs.length := by
    simp only [sAdd, execProg_cons, execProg_nil, execInstr, sRestXmm]
    rw [(restoreXmmsAux_state ..).1, hBodyRsp]; unfold totalFrameBytes gprSaveBytes at hBound ⊢; omega
  by_cases hSaved : r ∈ f.savedGprs
  · have hAddMem : ∀ a, s0.rsp - 8 * f.savedGprs.length ≤ a → a < s0.rsp →
        sAdd.mem a = (execProg s0 (emitPushGprs f.savedGprs)).mem a := by
      intro a ha1 ha2
      simp only [sAdd, execProg_cons, execProg_nil, execInstr, sRestXmm]
      rw [(restoreXmmsAux_state ..).2.2]
      have haGe : sPro.rsp + xmmBaseOff f ≤ a := by
        rw [hProRsp]; unfold totalFrameBytes gprSaveBytes allocBytes rawSubBytes xmmSaveBytes at hBound ⊢; omega
      rw [validBody_preserves_mem_ge_xmmBase f sPro body hValid a haGe]; exact hProGprMem a ha1 ha2
    have hBoundGpr : 8 * f.savedGprs.length ≤ s0.rsp := by unfold totalFrameBytes gprSaveBytes at hBound; omega
    exact (push_pop_gprs_symmetry s0 sAdd f.savedGprs hBoundGpr hAddRsp hAddMem).2 r hSaved
  · rw [popGprs_gpr_not_mem sAdd f.savedGprs r hSaved]
    simp only [sAdd, execProg_cons, execProg_nil, execInstr, sRestXmm]
    rw [(restoreXmmsAux_state ..).2.1, hUntouched hSaved]; exact hProGpr r

/-- **Main Theorem 2 (Callee-Saved GPR Preservation — SysV & Win64):** -/
theorem function_preserves_all_callee_saved_gprs (f : FrameSpec) (s0 : MachineState)
    (body : List Instr) (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body)
    (r : Gpr) (hCallee : isCalleeSavedGpr f.abi r = true) :
    (execProg s0 (compileFunction f body)).gpr r = s0.gpr r :=
  function_preserves_gpr_gen f s0 body hBound hValid r
    (validBody_preserves_unsaved_callee_gpr f _ body hValid r hCallee)

/-- General XMM preservation: any XMM saved in `f.savedXmms` or untouched by `body` is preserved. -/
theorem function_preserves_xmm_gen (f : FrameSpec) (s0 : MachineState)
    (body : List Instr) (hWf : FrameWellFormed f)
    (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body) (x : Xmm)
    (hUntouched : x ∉ f.savedXmms →
      (execProg (execProg s0 (emitPrologue f)) body).xmm x = (execProg s0 (emitPrologue f)).xmm x) :
    (execProg s0 (compileFunction f body)).xmm x = s0.xmm x := by
  have ⟨hProRsp, _, hProXmm, _, _⟩ := prologue_state_invariants f s0 hBound
  unfold compileFunction emitEpilogue
  rw [execProg_append, execProg_append, execProg_append, execProg_append, (popGprs_state ..).2.2]
  simp only [execProg_cons, execProg_nil, execInstr]
  let sPro := execProg s0 (emitPrologue f)
  let sBody := execProg sPro body
  let sSub := execProg (execProg s0 (emitPushGprs f.savedGprs)) [Instr.subRsp (allocBytes f)]
  have hSubRsp : sSub.rsp = s0.rsp - totalFrameBytes f := by
    simp only [sSub, execProg_cons, execProg_nil, execInstr]
    rw [(pushGprs_state s0 f.savedGprs).1]; unfold totalFrameBytes gprSaveBytes; omega
  have hSubXmm : sSub.xmm x = s0.xmm x := (pushGprs_state s0 f.savedGprs).2.2 x
  by_cases hSaved : x ∈ f.savedXmms
  · have hBodyRsp : sBody.rsp = sSub.rsp := by rw [validBody_preserves_rsp f sPro body hValid, hProRsp, hSubRsp]
    have hBodyMem : ∀ a, sSub.rsp + xmmBaseOff f ≤ a →
        a < sSub.rsp + xmmBaseOff f + 16 * f.savedXmms.length →
        sBody.mem a = (execProg sSub (emitSaveXmms (xmmBaseOff f) f.savedXmms)).mem a := by
      intro a ha1 _
      rw [validBody_preserves_mem_ge_xmmBase f sPro body hValid a (by rw [hProRsp, ← hSubRsp]; exact ha1)]
      simp only [sPro, emitPrologue, execProg_append, sSub]
    rw [save_restore_xmms_symmetry sSub sBody (xmmBaseOff f) f.savedXmms hWf.xmmsNodup hBodyRsp hBodyMem x hSaved,
        hSubXmm]
  · unfold emitRestoreXmms
    rw [restoreXmmsAux_xmm_not_mem sBody (xmmBaseOff f) 0 f.savedXmms x hSaved, hUntouched hSaved]
    exact hProXmm x

/-- **Main Theorem 3 (Callee-Saved XMM Preservation — Win64 XMM6..XMM15):** -/
theorem function_preserves_all_callee_saved_xmms (f : FrameSpec) (s0 : MachineState)
    (body : List Instr) (hWf : FrameWellFormed f)
    (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body)
    (x : Xmm) (hCallee : isCalleeSavedXmm f.abi x = true) :
    (execProg s0 (compileFunction f body)).xmm x = s0.xmm x :=
  function_preserves_xmm_gen f s0 body hWf hBound hValid x
    (validBody_preserves_unsaved_callee_xmm f _ body hValid x hCallee)

/-- **Main Theorem 4 (Caller Stack Non-Interference):** -/
theorem function_preserves_caller_stack (f : FrameSpec) (s0 : MachineState)
    (body : List Instr) (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body)
    (a : Nat) (hCaller : s0.rsp ≤ a) :
    (execProg s0 (compileFunction f body)).mem a = s0.mem a := by
  have ⟨hProRsp, _, _, hProCaller, _⟩ := prologue_state_invariants f s0 hBound
  unfold compileFunction emitEpilogue emitRestoreXmms
  rw [execProg_append, execProg_append, execProg_append, execProg_append, (popGprs_state ..).2.1]
  simp only [execProg_cons, execProg_nil, execInstr]
  rw [(restoreXmmsAux_state ..).2.2]
  have haGe : (execProg s0 (emitPrologue f)).rsp + xmmBaseOff f ≤ a := by
    rw [hProRsp]
    unfold totalFrameBytes gprSaveBytes allocBytes rawSubBytes xmmSaveBytes at hBound ⊢; omega
  rw [validBody_preserves_mem_ge_xmmBase f _ body hValid a haGe]
  exact hProCaller a hCaller

/-- **Main Theorem 5 (Progress & Alignment Safety):**
    Checked execution never faults (`#GP` misalignment, misaligned `call`, or underflow). -/
theorem function_safe_no_alignment_fault (f : FrameSpec) (s0 : MachineState)
    (body : List Instr) (hEntry : s0.rsp % 16 = 8)
    (hBound : totalFrameBytes f ≤ s0.rsp) (hValid : ValidBody f body) :
    safeExecProg f.abi s0 (compileFunction f body) =
      some (execProg s0 (compileFunction f body)) := by
  have hBoundGpr : 8 * f.savedGprs.length ≤ s0.rsp := by
    unfold totalFrameBytes gprSaveBytes at hBound; omega
  have hBoundSub : allocBytes f ≤ (execProg s0 (emitPushGprs f.savedGprs)).rsp := by
    rw [(pushGprs_state s0 f.savedGprs).1]; unfold totalFrameBytes gprSaveBytes at hBound; omega
  let sPush := execProg s0 (emitPushGprs f.savedGprs)
  let sSub  := execProg sPush [Instr.subRsp (allocBytes f)]
  have hSubRsp : sSub.rsp = s0.rsp - totalFrameBytes f := by
    simp only [sSub, execProg_cons, execProg_nil, execInstr, sPush]
    rw [(pushGprs_state s0 f.savedGprs).1]; unfold totalFrameBytes gprSaveBytes; omega
  have hSubAligned : sSub.rsp % 16 = 0 := by rw [hSubRsp]; exact prologue_rsp_aligned_16 f s0.rsp hEntry hBound
  have hProSafe : safeExecProg f.abi s0 (emitPrologue f) = some (execProg s0 (emitPrologue f)) := by
    unfold emitPrologue emitSaveXmms
    rw [safeExecProg_append, safeExecProg_append, execProg_append, execProg_append,
        pushGprs_safe f.abi s0 f.savedGprs hBoundGpr]
    simp only [Option.bind_some, safeExecProg, safeExecInstr, hBoundSub, ite_true]
    exact saveXmmsAux_safe f.abi sSub (xmmBaseOff f) 0 f.savedXmms hSubAligned (xmmBaseOff_mod16 f)
  have hProAligned : (execProg s0 (emitPrologue f)).rsp % 16 = 0 := by
    unfold emitPrologue emitSaveXmms
    rw [execProg_append, execProg_append, (saveXmmsAux_state ..).1]; exact hSubAligned
  have hBodySafe := validBody_safe f (execProg s0 (emitPrologue f)) body hValid hProAligned
  let sBody := execProg (execProg s0 (emitPrologue f)) body
  have hBodyAligned : sBody.rsp % 16 = 0 := by
    rw [validBody_preserves_rsp f _ body hValid]; exact hProAligned
  have hEpiSafe : safeExecProg f.abi sBody (emitEpilogue f) = some (execProg sBody (emitEpilogue f)) := by
    unfold emitEpilogue emitRestoreXmms
    rw [safeExecProg_append, safeExecProg_append, execProg_append, execProg_append,
        restoreXmmsAux_safe f.abi sBody (xmmBaseOff f) 0 f.savedXmms hBodyAligned (xmmBaseOff_mod16 f)]
    simp only [Option.bind_some, safeExecProg, safeExecInstr]
    exact popGprs_safe f.abi _ f.savedGprs
  unfold compileFunction
  rw [safeExecProg_append, safeExecProg_append, execProg_append, execProg_append,
      hProSafe, Option.bind_some, hBodySafe, Option.bind_some, hEpiSafe]

/-- **Main Theorem 6 (Empty-Body Equivalence):**
    `prologue ++ epilogue` with empty body is observationally equivalent to identity on
    `rsp`, ALL 16 GPRs, ALL 16 XMMs, and all caller stack slots `a ≥ s0.rsp`. -/
theorem prologue_epilogue_empty_body_identity (f : FrameSpec) (s0 : MachineState)
    (hWf : FrameWellFormed f) (hBound : totalFrameBytes f ≤ s0.rsp) :
    let sEnd := execProg s0 (compileFunction f [])
    sEnd.rsp = s0.rsp ∧ (∀ r, sEnd.gpr r = s0.gpr r) ∧
    (∀ x, sEnd.xmm x = s0.xmm x) ∧ (∀ a, s0.rsp ≤ a → sEnd.mem a = s0.mem a) := by
  have hValidNil : ValidBody f [] := fun _ h => nomatch h
  exact ⟨function_preserves_rsp f s0 [] hBound hValidNil,
         fun r => function_preserves_gpr_gen f s0 [] hBound hValidNil r (fun _ => rfl),
         fun x => function_preserves_xmm_gen f s0 [] hWf hBound hValidNil x (fun _ => rfl),
         function_preserves_caller_stack f s0 [] hBound hValidNil⟩

/-! ============================================================================
    Part 7: Fail-Closed Negative Counterexamples
    ============================================================================ -/

private def zeroState (rsp0 : Nat) : MachineState :=
  { gpr := fun _ => 0, xmm := fun _ => 0, rsp := rsp0, mem := fun _ => 0 }

private def dummyCallee (val : Nat) : CalleeEffect :=
  { clobberGpr := fun _ => val, clobberXmm := fun _ => val, clobberShadow := fun _ => val }

/-- **Negative Control 1 (Missing 8-Byte Alignment Pad):**
    Even GPR pushes (`rbx, rbp`) + 32-byte sub without 8-byte pad leaves `RSP % 16 = 8`,
    trapping (`none`) at the `call` site under `safeExecProg`. -/
theorem neg_even_pushes_without_pad_misaligns_call :
    let s0 := zeroState 1016
    let badProg : List Instr :=
      [Instr.push .rbx, Instr.push .rbp, Instr.subRsp 32, Instr.call .sysv (dummyCallee 7)]
    s0.rsp % 16 = 8 ∧ safeExecProg .sysv s0 badProg = none := by
  exact ⟨by decide, by simp [zeroState, safeExecProg, safeExecInstr, execInstr]⟩

/-- **Negative Control 2 (Missing Win64 32-Byte Shadow Space):**
    Placing a local at `rsp + 0` without reserving the 32-byte shadow space allows a
    compliant Win64 callee to overwrite the local (`42` → `999`). -/
theorem neg_win64_missing_shadow_space_corrupts_local :
    let s0 := zeroState 1024
    let badProg : List Instr :=
      [Instr.storeLocal 0 42, Instr.call .win64 (dummyCallee 999)]
    (execProg s0 badProg).mem 1024 = 999 ∧ (execProg s0 badProg).mem 1024 ≠ 42 := by
  simp [zeroState, dummyCallee, execProg, execInstr, applyCallEffect, shadowSpaceBytes, updateFn]

/-- **Negative Control 3 (SysV Save Set Insufficient Under Win64):**
    Saving only SysV callee-saved GPRs and mutating `rdi` & `xmm6` violates Win64 ABI. -/
theorem neg_sysv_save_set_violates_win64 :
    let f : FrameSpec :=
      { abi := .win64, savedGprs := calleeSavedGprs .sysv, savedXmms := [],
        localBytes := 0, hasCalls := false }
    let s0 := zeroState 1016
    let badBody : List Instr := [Instr.movGpr .rdi 77, Instr.movXmm .xmm6 88]
    (execProg s0 (compileFunction f badBody)).gpr .rdi ≠ s0.gpr .rdi ∧
    (execProg s0 (compileFunction f badBody)).xmm .xmm6 ≠ s0.xmm .xmm6 := by
  simp [compileFunction, emitPrologue, emitEpilogue, emitPushGprs, emitPopGprs,
        emitSaveXmms, emitSaveXmmsAux, emitRestoreXmms, emitRestoreXmmsAux,
        calleeSavedGprs, allocBytes, rawSubBytes, xmmBaseOff, shadowBytes,
        localAlignedBytes, roundUp16, xmmSaveBytes, alignPadBytes,
        zeroState, execProg, execInstr, updateFn]

end ZedVerify.X64SysVWin64CalleeSaveFrameAlignSound
