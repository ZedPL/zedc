/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  x86-64 Nested-Loop Callee-Saved Spill Promotion Soundness & Preheader-Only Clobber Counterexample

  Mirrors:
    - `zed/backend/x64_full/x64_v7_avx2_sib_loop.zed`
      (`x64_v7_loop_spill_promote`, `mark_loop`, `scan_loop_inv`, `plan_hoist`, `pick_reg`, `pcg`, `pcx`)
    - `zed/backend/x64_full/tests/audit_s17_s18_s19_spill_crypto_nan_rtg_tests.zed` (`Audit S17`)

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64NestedLoopSpillPromoteSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/X64NestedLoopSpillPromoteSound.lean
-/

namespace ZedVerify.X64NestedLoopSpillPromoteSound

/-! ## 1. x86-64 Register File, SysV AMD64 ABI Masks, and `pick_reg` Allocator -/

/-- 16 architectural x86-64 GPRs (and 16 XMMs) indexed `0..15`. -/
abbrev Reg := Fin 16

/-- Basic block index in a machine CFG. -/
abbrev BlockId := Nat

/-- Negative `[rbp - 8 * slot]` stack spill slot identifier. -/
abbrev Slot := Nat

def REG_RAX : Reg := ⟨0, by decide⟩
def REG_RCX : Reg := ⟨1, by decide⟩
def REG_RDX : Reg := ⟨2, by decide⟩
def REG_RBX : Reg := ⟨3, by decide⟩
def REG_RSP : Reg := ⟨4, by decide⟩
def REG_RBP : Reg := ⟨5, by decide⟩
def REG_RSI : Reg := ⟨6, by decide⟩
def REG_RDI : Reg := ⟨7, by decide⟩
def REG_R8  : Reg := ⟨8, by decide⟩
def REG_R9  : Reg := ⟨9, by decide⟩
def REG_R10 : Reg := ⟨10, by decide⟩
def REG_R11 : Reg := ⟨11, by decide⟩
def REG_R12 : Reg := ⟨12, by decide⟩
def REG_R13 : Reg := ⟨13, by decide⟩
def REG_R14 : Reg := ⟨14, by decide⟩
def REG_R15 : Reg := ⟨15, by decide⟩

/-- Single-register bitmask `rb(r) = 1 <<< r.val` (mirrors `x64_v7_avx2_sib_loop.zed:11`). -/
def regBit (r : Reg) : Nat := 1 <<< r.val

/-- Full 16-register mask `0xFFFF = 65535`. -/
def ALL_REGS_MASK : Nat := 65535

/-- Frame/stack pointer mask `48 = (1 <<< 4) ||| (1 <<< 5)` (`rsp`, `rbp`). -/
def FP_MASK : Nat := 48

/-- SysV AMD64 caller-saved GPR mask `4039 = 0x0FC7` (`rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11`). -/
def CALLER_SAVED_MASK : Nat := 4039

/-- Clear bitmask `w` from 16-bit mask `m` (`clr_b` in `x64_v7_avx2_sib_loop.zed:15`). -/
def clrB (m w : Nat) : Nat := m &&& (ALL_REGS_MASK ^^^ w)

/-- SysV AMD64 callee-saved GPR predicate (`rbx, r12, r13, r14, r15`). -/
def isCalleeSaved (r : Reg) : Bool :=
  r == REG_RBX || r == REG_R12 || r == REG_R13 || r == REG_R14 || r == REG_R15

/-- Exact GPR allocation priority list from `plan_hoist` (`x64_v7_avx2_sib_loop.zed:233`). -/
def GPR_PICK_ORDER : List Reg :=
  [REG_RCX, REG_RDX, REG_RAX, REG_R10, REG_R11, REG_R9, REG_R8,
   REG_RSI, REG_RDI, REG_R12, REG_R13, REG_R14, REG_R15, REG_RBX]

/-- Exact XMM allocation priority list from `plan_hoist` (`x64_v7_avx2_sib_loop.zed:235`). -/
def XMM_PICK_ORDER : List Reg :=
  [REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15,
   REG_RDI, REG_RSI, REG_RBP, REG_RSP, REG_RBX, REG_RDX, REG_RCX, REG_RAX]

/-- First register in `ord` whose bit is set in `av` (mirrors `pick_reg`, line 166). -/
def pickReg (av : Nat) : List Reg → Option Reg
  | [] => none
  | r :: rs => if (av &&& regBit r) != 0 then some r else pickReg av rs

/-! ## 2. Block-Indexed `pcg`/`pcx` Busy Maps: Full `mark_loop` vs. Preheader-Only Marking -/

/-- Per-block promoted-register busy mask (`pcg` / `pcx` in `x64_v7_loop_spill_promote`). -/
abbrev BusyMap := BlockId → Nat

/-- Fixed Audit S17 `mark_loop`: marks mask `m` busy in BOTH the preheader `pre` AND every block
    `b` with `inL b = true` (`x64_v7_avx2_sib_loop.zed:282-291`). -/
def markLoop (xs : BusyMap) (inL : BlockId → Bool) (pre : BlockId) (m : Nat) : BusyMap :=
  if m == 0 then xs
  else fun b => if b == pre || inL b then xs b ||| m else xs b

/-- Buggy pre-S17 preheader-only marking: marks `m` busy ONLY at `pre`, omitting `b ∈ inL`. -/
def markPreheaderOnly (xs : BusyMap) (pre : BlockId) (m : Nat) : BusyMap :=
  if m == 0 then xs
  else fun b => if b == pre then xs b ||| m else xs b

/-- Union of `pcg[b]` across a list of loop blocks `blocks` (mirrors `scan_loop_inv` loop over
    `b ∈ in_l`, lines 129-162). -/
def scanBusy (pc : BusyMap) : List BlockId → Nat
  | [] => 0
  | b :: bs => pc b ||| scanBusy pc bs

/-- Exact GPR availability bitmask `av_g` computed in `x64_v7_loop_spill_promote` (lines 326-329):
    clears `usedMask` (body RW + exits), `scanBusy pcg loopBlocks`, `FP_MASK` (`rsp`/`rbp`),
    `pcg pre`, and `CALLER_SAVED_MASK` when `hasCall = true`. -/
def availGpr (usedMask : Nat) (pcg : BusyMap) (loopBlocks : List BlockId) (pre : BlockId)
    (hasCall : Bool) : Nat :=
  let callMask := if hasCall then CALLER_SAVED_MASK else 0
  let busy := usedMask ||| scanBusy pcg loopBlocks ||| FP_MASK ||| pcg pre ||| callMask
  clrB ALL_REGS_MASK busy

/-- Exact XMM availability bitmask `av_x` computed in `x64_v7_loop_spill_promote` (line 330). -/
def availXmm (usedMask : Nat) (pcx : BusyMap) (loopBlocks : List BlockId) (pre : BlockId)
    (hasCall : Bool) : Nat :=
  if hasCall then 0
  else clrB ALL_REGS_MASK (usedMask ||| scanBusy pcx loopBlocks ||| pcx pre)

/-! ## 3. Bitmask & Allocator Disjointness Theorems -/

private theorem all_regs_testBit (r : Reg) : ALL_REGS_MASK.testBit r.val = true := by
  revert r; decide

private theorem callee_saved_of_not_fp_not_caller (r : Reg)
    (hfp : FP_MASK.testBit r.val = false)
    (hcs : CALLER_SAVED_MASK.testBit r.val = false) :
    isCalleeSaved r = true := by
  revert r hfp hcs; decide

private theorem regBit_testBit_self (r : Reg) : (regBit r).testBit r.val = true := by
  simp [regBit, Nat.testBit_shiftLeft]

private theorem testBit_one_succ (k : Nat) : (1 : Nat).testBit (k + 1) = false := by
  rw [Nat.testBit_succ]
  simp

private theorem testBit_of_and_regBit_ne_zero {av : Nat} {r : Reg}
    (h : (av &&& regBit r) != 0) : av.testBit r.val = true := by
  by_cases hb : av.testBit r.val = true
  · exact hb
  · exfalso
    have hbf : av.testBit r.val = false := Bool.eq_false_iff.mpr hb
    have hzero : (av &&& regBit r) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, regBit, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hi : i = r.val
      · subst hi; simp [hbf]
      · cases hle : decide (r.val ≤ i)
        · simp
        · have hle' : r.val ≤ i := of_decide_eq_true hle
          have hsub_pos : i - r.val > 0 := by omega
          have h1f : (1 : Nat).testBit (i - r.val) = false := by
            cases hd : i - r.val with
            | zero => omega
            | succ k => exact testBit_one_succ k
          simp [h1f]
    simp [hzero] at h

theorem pickReg_testBit_true {av : Nat} {ord : List Reg} {r : Reg}
    (hp : pickReg av ord = some r) : av.testBit r.val = true := by
  induction ord with
  | nil => simp [pickReg] at hp
  | cons x xs ih =>
      simp only [pickReg] at hp
      split at hp
      · rename_i hne
        injection hp with hxr
        subst hxr
        exact testBit_of_and_regBit_ne_zero hne
      · exact ih hp

theorem clrB_clears_bit {w : Nat} {r : Reg} (hw : w.testBit r.val = true) :
    (clrB ALL_REGS_MASK w).testBit r.val = false := by
  simp [clrB, Nat.testBit_and, Nat.testBit_xor, all_regs_testBit r, hw]

theorem scanBusy_testBit_of_mem {pc : BusyMap} {bs : List BlockId} {b : BlockId} {i : Nat}
    (hmem : b ∈ bs) (hbit : (pc b).testBit i = true) :
    (scanBusy pc bs).testBit i = true := by
  induction bs with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [scanBusy, Nat.testBit_or]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp [hbit]
      · simp [ih hrest]

/-- `markLoop` sets every bit of `m` at the preheader `pre` AND at every block `b ∈ inL`. -/
theorem markLoop_sets_bit {xs : BusyMap} {inL : BlockId → Bool} {pre b : BlockId} {m : Nat}
    {i : Nat} (hcov : b = pre ∨ inL b = true) (hm : m.testBit i = true) :
    (markLoop xs inL pre m b).testBit i = true := by
  have hm_ne : m ≠ 0 := by
    intro h0; subst h0; simp at hm
  have hbeq : (m == 0) = false := beq_false_of_ne hm_ne
  have hcond : (b == pre || inL b) = true := by
    rcases hcov with rfl | hin
    · simp
    · simp [hin]
  simp [markLoop, hbeq, hcond, Nat.testBit_or, hm]

/-- `markLoop` is monotone: existing busy bits at any block `b` are never cleared. -/
theorem markLoop_monotone {xs : BusyMap} {inL : BlockId → Bool} {pre b : BlockId} {m : Nat}
    {i : Nat} (hbit : (xs b).testBit i = true) :
    (markLoop xs inL pre m b).testBit i = true := by
  simp only [markLoop]
  split
  · exact hbit
  · dsimp only
    split
    · simp [Nat.testBit_or, hbit]
    · exact hbit

/-- **Theorem 1 (Audit S17 Core Disjointness — Multi-Register Mask)**:
    If an outer loop marks its promoted GPR mask `mOut` busy across BOTH `preOut` AND every
    `b ∈ inOut` via `markLoop`, then for ANY inner loop that overlaps the outer loop
    (either `preIn = preOut`, `preIn ∈ inOut`, or some `b ∈ innerBlocks` satisfies `b ∈ inOut`),
    every bit set in `mOut` is cleared in the inner loop's `availGpr`, so `pickReg` CANNOT
    select any register in `mOut`. -/
theorem markLoop_forbids_outer_mask_gpr
    (pcg : BusyMap) (inOut : BlockId → Bool) (preOut : BlockId) (mOut : Nat)
    (usedIn : Nat) (innerBlocks : List BlockId) (preIn : BlockId) (hasCallIn : Bool)
    (hNest : (preIn = preOut ∨ inOut preIn = true) ∨
             ∃ b, b ∈ innerBlocks ∧ (b = preOut ∨ inOut b = true))
    (r : Reg) (hrOut : mOut.testBit r.val = true) :
    (availGpr usedIn (markLoop pcg inOut preOut mOut) innerBlocks preIn hasCallIn).testBit r.val =
      false := by
  apply clrB_clears_bit
  simp only [Nat.testBit_or]
  rcases hNest with hpre | ⟨b, hbmem, hbcov⟩
  · have hb : (markLoop pcg inOut preOut mOut preIn).testBit r.val = true :=
      markLoop_sets_bit hpre hrOut
    simp [hb]
  · have hb : (markLoop pcg inOut preOut mOut b).testBit r.val = true :=
      markLoop_sets_bit hbcov hrOut
    have hsc : (scanBusy (markLoop pcg inOut preOut mOut) innerBlocks).testBit r.val = true :=
      scanBusy_testBit_of_mem hbmem hb
    simp [hsc]

/-- **Theorem 2 (Audit S17 Strict Inner/Outer GPR Disjointness)**:
    When an outer loop promotes `rOut` and records `regBit rOut` with `markLoop` across BOTH
    `preOut` and `inOut`, ANY register `rIn` chosen by `pickReg` for an overlapping inner loop
    satisfies `rIn ≠ rOut`. -/
theorem markLoop_guarantees_disjoint_inner_gpr
    (pcg : BusyMap) (inOut : BlockId → Bool) (preOut : BlockId) (rOut : Reg)
    (usedIn : Nat) (innerBlocks : List BlockId) (preIn : BlockId) (hasCallIn : Bool)
    (ord : List Reg) (rIn : Reg)
    (hNest : (preIn = preOut ∨ inOut preIn = true) ∨
             ∃ b, b ∈ innerBlocks ∧ (b = preOut ∨ inOut b = true))
    (hPick : pickReg (availGpr usedIn (markLoop pcg inOut preOut (regBit rOut))
                        innerBlocks preIn hasCallIn) ord = some rIn) :
    rIn ≠ rOut := by
  intro heq
  subst heq
  have htrue := pickReg_testBit_true hPick
  have hfalse :=
    markLoop_forbids_outer_mask_gpr pcg inOut preOut (regBit rIn)
      usedIn innerBlocks preIn hasCallIn hNest rIn (regBit_testBit_self rIn)
  rw [hfalse] at htrue
  cases htrue

/-- **Theorem 3 (Audit S17 Strict Inner/Outer XMM Disjointness)**:
    Identical guarantee for XMM spill promotion via `pcx` and `availXmm`. -/
theorem markLoop_guarantees_disjoint_inner_xmm
    (pcx : BusyMap) (inOut : BlockId → Bool) (preOut : BlockId) (rOut : Reg)
    (usedIn : Nat) (innerBlocks : List BlockId) (preIn : BlockId) (hasCallIn : Bool)
    (ord : List Reg) (rIn : Reg)
    (hNest : (preIn = preOut ∨ inOut preIn = true) ∨
             ∃ b, b ∈ innerBlocks ∧ (b = preOut ∨ inOut b = true))
    (hPick : pickReg (availXmm usedIn (markLoop pcx inOut preOut (regBit rOut))
                        innerBlocks preIn hasCallIn) ord = some rIn) :
    rIn ≠ rOut := by
  intro heq
  subst heq
  have htrue := pickReg_testBit_true hPick
  simp only [availXmm] at htrue
  cases hasCallIn with
  | true => simp at htrue
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htrue
      have hfalse :
          (clrB ALL_REGS_MASK (usedIn ||| scanBusy (markLoop pcx inOut preOut (regBit rIn)) innerBlocks |||
            markLoop pcx inOut preOut (regBit rIn) preIn)).testBit rIn.val = false := by
        apply clrB_clears_bit
        simp only [Nat.testBit_or]
        rcases hNest with hpre | ⟨b, hbmem, hbcov⟩
        · have hb := markLoop_sets_bit (xs := pcx) hpre (regBit_testBit_self rIn)
          simp [hb]
        · have hb := markLoop_sets_bit (xs := pcx) hbcov (regBit_testBit_self rIn)
          have hsc := scanBusy_testBit_of_mem hbmem hb
          simp [hsc]
      rw [hfalse] at htrue
      cases htrue

/-- **Theorem 4 (Callee-Saved ABI Soundness for Call-Containing Loops)**:
    Whenever `hasCall = true`, `availGpr` masks out both `FP_MASK` (`rsp`/`rbp`) and
    `CALLER_SAVED_MASK` (`4039`), so ANY register `r` chosen by `pickReg` is strictly a
    SysV AMD64 callee-saved GPR (`rbx, r12, r13, r14, r15`). -/
theorem availGpr_with_call_selects_callee_saved
    (usedMask : Nat) (pcg : BusyMap) (loopBlocks : List BlockId) (pre : BlockId)
    (ord : List Reg) (r : Reg)
    (hPick : pickReg (availGpr usedMask pcg loopBlocks pre true) ord = some r) :
    isCalleeSaved r = true := by
  have htrue := pickReg_testBit_true hPick
  apply callee_saved_of_not_fp_not_caller
  · cases hfp : FP_MASK.testBit r.val with
    | false => rfl
    | true =>
        exfalso
        have hfalse : (availGpr usedMask pcg loopBlocks pre true).testBit r.val = false := by
          apply clrB_clears_bit
          simp [Nat.testBit_or, hfp]
        rw [hfalse] at htrue; cases htrue
  · cases hcs : CALLER_SAVED_MASK.testBit r.val with
    | false => rfl
    | true =>
        exfalso
        have hfalse : (availGpr usedMask pcg loopBlocks pre true).testBit r.val = false := by
          apply clrB_clears_bit
          simp [Nat.testBit_or, hcs]
        rw [hfalse] at htrue; cases htrue

/-- Any register chosen by `pickReg` from `availGpr` is disjoint from `usedMask`. -/
theorem availGpr_pick_not_in_used
    (usedMask : Nat) (pcg : BusyMap) (loopBlocks : List BlockId) (pre : BlockId)
    (hasCall : Bool) (ord : List Reg) (r : Reg)
    (hPick : pickReg (availGpr usedMask pcg loopBlocks pre hasCall) ord = some r) :
    usedMask.testBit r.val = false := by
  have htrue := pickReg_testBit_true hPick
  cases hu : usedMask.testBit r.val with
  | false => rfl
  | true =>
      exfalso
      have hfalse : (availGpr usedMask pcg loopBlocks pre hasCall).testBit r.val = false := by
        apply clrB_clears_bit
        simp [Nat.testBit_or, hu]
      rw [hfalse] at htrue; cases htrue

/-! ## 4. x86-64 Machine Operational Semantics with SysV Calls & Spill Promotion -/

/-- Machine architectural state: 16 GPRs + stack spill frame slots. -/
structure MachState where
  regs : Reg → Int
  mem  : Slot → Int

def setReg (s : MachState) (r : Reg) (v : Int) : MachState :=
  { s with regs := fun r' => if r' == r then v else s.regs r' }

def setSlot (s : MachState) (sl : Slot) (v : Int) : MachState :=
  { s with mem := fun sl' => if sl' == sl then v else s.mem sl' }

/-- Abstract callee behavior modeling a SysV AMD64 function call:
    takes current caller state and produces post-call state (may clobber caller-saved GPRs
    arbitrarily while preserving callee-saved GPRs and caller's spill slots). -/
abbrev CalleeFn := MachState → MachState

/-- SysV AMD64 ABI preservation contract for a callee function:
    1. Every callee-saved GPR (`rbx, r12, r13, r14, r15`) is preserved verbatim.
    2. Caller stack frame spill slots are preserved verbatim.
    3. Post-call outputs on any non-scratch register depend only on non-scratch inputs & memory. -/
def CalleeRespectsAbi (scratch : Reg → Bool) (f : CalleeFn) : Prop :=
  (∀ s r, isCalleeSaved r = true → (f s).regs r = s.regs r) ∧
  (∀ s, (f s).mem = s.mem) ∧
  (∀ s1 s2,
    ((∀ r, scratch r = false → s1.regs r = s2.regs r) ∧ s1.mem = s2.mem) →
    (∀ r, scratch r = false → (f s1).regs r = (f s2).regs r))

/-- x86-64 loop instructions including spill loads/stores, register ops, and SysV calls. -/
inductive Inst where
  | loadSpill (dst : Reg) (slot : Slot)
  | storeSpill (slot : Slot) (src : Reg)
  | movReg (dst src : Reg)
  | addReg (dst src : Reg)
  | addImm (dst : Reg) (k : Int)
  | call (callee : CalleeFn)
  | nop

def execInst (s : MachState) : Inst → MachState
  | .loadSpill dst sl  => setReg s dst (s.mem sl)
  | .storeSpill sl src => setSlot s sl (s.regs src)
  | .movReg dst src    => setReg s dst (s.regs src)
  | .addReg dst src    => setReg s dst (s.regs dst + s.regs src)
  | .addImm dst k      => setReg s dst (s.regs dst + k)
  | .call f            => f s
  | .nop               => s

def execSeq (s : MachState) : List Inst → MachState
  | []      => s
  | i :: is => execSeq (execInst s i) is

def execRepeat (body : List Inst) : Nat → MachState → MachState
  | 0, s     => s
  | n + 1, s => execRepeat body n (execSeq s body)

def execNested (outerPre innerPre innerBody outerPost : List Inst) (innerN : Nat) :
    Nat → MachState → MachState
  | 0, s     => s
  | n + 1, s =>
      let s1 := execSeq s outerPre
      let s2 := execSeq s1 innerPre
      let s3 := execRepeat innerBody innerN s2
      execNested outerPre innerPre innerBody outerPost innerN n (execSeq s3 outerPost)

/-- True iff instruction `inst` directly reads or writes GPR `r` (excluding implicit calls). -/
def instUsesReg (r : Reg) : Inst → Bool
  | .loadSpill dst _ => dst == r
  | .storeSpill _ src => src == r
  | .movReg dst src => dst == r || src == r
  | .addReg dst src => dst == r || src == r
  | .addImm dst _ => dst == r
  | .call _ => false
  | .nop => false

def seqUsesReg (r : Reg) (seq : List Inst) : Bool :=
  seq.any (instUsesReg r)

def instIsCall : Inst → Bool
  | .call _ => true
  | _ => false

def seqHasCall (seq : List Inst) : Bool :=
  seq.any instIsCall

def instWritesSlot (sl : Slot) : Inst → Bool
  | .storeSpill s _ => s == sl
  | _ => false

def seqWritesSlot (sl : Slot) (seq : List Inst) : Bool :=
  seq.any (instWritesSlot sl)

/-- Rewrites every `loadSpill dst sl` into `movReg dst rProm`. -/
def promoteInst (sl : Slot) (rProm : Reg) : Inst → Inst
  | .loadSpill dst s => if s == sl then .movReg dst rProm else .loadSpill dst s
  | i => i

def promoteSeq (sl : Slot) (rProm : Reg) (seq : List Inst) : List Inst :=
  seq.map (promoteInst sl rProm)

/-- Architectural state equivalence on all stack slots and all non-scratch registers. -/
def AgreeOutside (scratch : Reg → Bool) (s1 s2 : MachState) : Prop :=
  (∀ r, scratch r = false → s1.regs r = s2.regs r) ∧ s1.mem = s2.mem

/-- Instruction `inst` never touches any register in `scratch` and every call respects SysV ABI. -/
def InstSafeFor (scratch : Reg → Bool) (inst : Inst) : Prop :=
  (∀ r, scratch r = true → instUsesReg r inst = false) ∧
  (∀ f, inst = .call f → CalleeRespectsAbi scratch f)

def SeqSafeFor (scratch : Reg → Bool) (seq : List Inst) : Prop :=
  ∀ inst ∈ seq, InstSafeFor scratch inst

/-- Call safety for promoted register `rProm`: either `seq` has no calls, or `rProm` is callee-saved. -/
def RegSurvivesCalls (rProm : Reg) (seq : List Inst) : Prop :=
  seqHasCall seq = false ∨ isCalleeSaved rProm = true

private theorem reg_not_in_scratch {scratch : Reg → Bool} {inst : Inst} {r : Reg}
    (hs : InstSafeFor scratch inst) (hu : instUsesReg r inst = true) :
    scratch r = false := by
  cases hsr : scratch r
  · rfl
  · exact absurd hu (by rw [hs.1 r hsr]; decide)

private theorem execSeq_append (a b : List Inst) (s : MachState) :
    execSeq s (a ++ b) = execSeq (execSeq s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (execInst s x)

theorem execInst_promote_step (sl : Slot) (rProm : Reg) (scratch : Reg → Bool)
    (hscr : scratch rProm = true) (inst : Inst)
    (hsafe : InstSafeFor scratch inst)
    (hcall : instIsCall inst = false ∨ isCalleeSaved rProm = true)
    (hsw : instWritesSlot sl inst = false)
    {s1 s2 : MachState} (hag : AgreeOutside scratch s1 s2) (hhold : s2.regs rProm = s1.mem sl) :
    AgreeOutside scratch (execInst s1 inst) (execInst s2 (promoteInst sl rProm inst)) ∧
    (execInst s2 (promoteInst sl rProm inst)).regs rProm = (execInst s1 inst).mem sl := by
  rcases hag with ⟨hregs, hmem⟩
  have hru : instUsesReg rProm inst = false := hsafe.1 rProm hscr
  cases inst with
  | nop => exact ⟨⟨hregs, hmem⟩, hhold⟩
  | call f =>
      have hcs : isCalleeSaved rProm = true := by
        rcases hcall with hc | hcs
        · simp [instIsCall] at hc
        · exact hcs
      have habi := hsafe.2 f rfl
      rcases habi with ⟨hpresReg, hpresMem, hcong⟩
      refine ⟨⟨hcong s1 s2 ⟨hregs, hmem⟩, ?_⟩, ?_⟩
      · simp only [promoteInst, execInst]
        rw [hpresMem s1, hpresMem s2, hmem]
      · simp only [promoteInst, execInst]
        rw [hpresReg s2 rProm hcs, hpresMem s1, hhold]
  | loadSpill dst s =>
      simp only [instUsesReg, beq_eq_false_iff_ne] at hru
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru)
      cases hs : (s == sl)
      · simp only [promoteInst, hs, Bool.false_eq_true, ↓reduceIte, execInst, setReg]
        refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
        by_cases hrd : r = dst
        · subst hrd; simp [hmem]
        · simp [beq_false_of_ne hrd, hregs r hr]
      · have heq : s = sl := beq_iff_eq.mp hs; subst heq
        simp only [promoteInst, hs, ↓reduceIte, execInst, setReg]
        refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
        by_cases hrd : r = dst
        · subst hrd; simp [hhold]
        · simp [beq_false_of_ne hrd, hregs r hr]
  | storeSpill s src =>
      simp only [instWritesSlot, beq_eq_false_iff_ne] at hsw
      have hsrc : s1.regs src = s2.regs src :=
        hregs src (reg_not_in_scratch hsafe (by simp [instUsesReg]))
      simp only [promoteInst, execInst, setSlot]
      refine ⟨⟨hregs, ?_⟩, ?_⟩
      · funext sl'; simp [hsrc, hmem]
      · have hne : (sl == s) = false := beq_false_of_ne (Ne.symm hsw)
        simp [hne, hhold]
  | movReg dst src =>
      simp only [instUsesReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hru
      have hsrc : s1.regs src = s2.regs src :=
        hregs src (reg_not_in_scratch hsafe (by simp [instUsesReg]))
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru.1)
      simp only [promoteInst, execInst, setReg]
      refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
      by_cases hrd : r = dst
      · subst hrd; simp [hsrc]
      · simp [beq_false_of_ne hrd, hregs r hr]
  | addReg dst src =>
      simp only [instUsesReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hru
      have hdst : s1.regs dst = s2.regs dst :=
        hregs dst (reg_not_in_scratch hsafe (by simp [instUsesReg]))
      have hsrc : s1.regs src = s2.regs src :=
        hregs src (reg_not_in_scratch hsafe (by simp [instUsesReg]))
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru.1)
      simp only [promoteInst, execInst, setReg]
      refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
      by_cases hrd : r = dst
      · subst hrd; simp [hdst, hsrc]
      · simp [beq_false_of_ne hrd, hregs r hr]
  | addImm dst k =>
      simp only [instUsesReg, beq_eq_false_iff_ne] at hru
      have hdst : s1.regs dst = s2.regs dst :=
        hregs dst (reg_not_in_scratch hsafe (by simp [instUsesReg]))
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru)
      simp only [promoteInst, execInst, setReg]
      refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
      by_cases hrd : r = dst
      · subst hrd; simp [hdst]
      · simp [beq_false_of_ne hrd, hregs r hr]

theorem execSeq_promote_inv (sl : Slot) (rProm : Reg) (scratch : Reg → Bool)
    (hscr : scratch rProm = true) (seq : List Inst)
    (hsafe : SeqSafeFor scratch seq)
    (hcall : RegSurvivesCalls rProm seq)
    (hsw : seqWritesSlot sl seq = false) :
    ∀ s1 s2, AgreeOutside scratch s1 s2 → s2.regs rProm = s1.mem sl →
      AgreeOutside scratch (execSeq s1 seq) (execSeq s2 (promoteSeq sl rProm seq)) ∧
      (execSeq s2 (promoteSeq sl rProm seq)).regs rProm = (execSeq s1 seq).mem sl := by
  induction seq with
  | nil => intro s1 s2 hag hhold; exact ⟨hag, hhold⟩
  | cons inst rest ih =>
      intro s1 s2 hag hhold
      simp only [seqWritesSlot, List.any_cons, Bool.or_eq_false_iff] at hsw
      have hs1 : InstSafeFor scratch inst := hsafe inst (List.mem_cons_self ..)
      have hs2 : SeqSafeFor scratch rest := fun x hx => hsafe x (List.mem_cons_of_mem _ hx)
      have hc1 : instIsCall inst = false ∨ isCalleeSaved rProm = true := by
        rcases hcall with hnc | hcs
        · simp only [seqHasCall, List.any_cons, Bool.or_eq_false_iff] at hnc
          exact Or.inl hnc.1
        · exact Or.inr hcs
      have hc2 : RegSurvivesCalls rProm rest := by
        rcases hcall with hnc | hcs
        · simp only [seqHasCall, List.any_cons, Bool.or_eq_false_iff] at hnc
          exact Or.inl hnc.2
        · exact Or.inr hcs
      have ⟨hag1, hhold1⟩ := execInst_promote_step sl rProm scratch hscr inst hs1 hc1 hsw.1 hag hhold
      exact ih hs2 hc2 hsw.2 (execInst s1 inst) (execInst s2 (promoteInst sl rProm inst)) hag1 hhold1

/-- Any slot `sl` never stored by `seq` (with ABI-respecting calls) retains its exact value. -/
theorem execSeq_preserves_unwritten_slot (sl : Slot) (scratch : Reg → Bool) (seq : List Inst)
    (hsafe : SeqSafeFor scratch seq) (hsw : seqWritesSlot sl seq = false) :
    ∀ s, (execSeq s seq).mem sl = s.mem sl := by
  induction seq with
  | nil => intro _; rfl
  | cons inst rest ih =>
      intro s
      simp only [seqWritesSlot, List.any_cons, Bool.or_eq_false_iff] at hsw
      have hs1 : InstSafeFor scratch inst := hsafe inst (List.mem_cons_self ..)
      have hs2 : SeqSafeFor scratch rest := fun x hx => hsafe x (List.mem_cons_of_mem _ hx)
      rw [execSeq, ih hs2 hsw.2]
      cases inst with
      | storeSpill s0 _ =>
          simp only [instWritesSlot, beq_eq_false_iff_ne] at hsw
          simp [execInst, setSlot, Ne.symm hsw.1]
      | call f =>
          simp only [execInst]
          rw [(hs1.2 f rfl).2.1 s]
      | _ => rfl

private theorem promoteSeq_preserves_unused_other (sl : Slot) (rProm rOther : Reg)
    (hne : rOther ≠ rProm) (seq : List Inst) (hu : seqUsesReg rOther seq = false) :
    seqUsesReg rOther (promoteSeq sl rProm seq) = false := by
  induction seq with
  | nil => rfl
  | cons inst rest ih =>
      simp only [seqUsesReg, List.any_cons, Bool.or_eq_false_iff] at hu
      simp only [promoteSeq, List.map_cons, seqUsesReg, List.any_cons, Bool.or_eq_false_iff]
      refine ⟨?_, ih hu.2⟩
      cases inst with
      | loadSpill dst s =>
          simp only [instUsesReg] at hu
          cases hs : (s == sl)
          · simp [promoteInst, hs, instUsesReg, hu.1]
          · simp [promoteInst, hs, instUsesReg, hu.1, beq_false_of_ne hne.symm]
      | _ => exact hu.1

private theorem promoteSeq_preserves_seqHasCall (sl : Slot) (rProm : Reg) (seq : List Inst) :
    seqHasCall (promoteSeq sl rProm seq) = seqHasCall seq := by
  induction seq with
  | nil => rfl
  | cons inst rest ih =>
      simp only [promoteSeq, List.map_cons, seqHasCall, List.any_cons]
      simp only [promoteSeq, seqHasCall] at ih
      rw [ih]
      cases inst with
      | loadSpill dst s =>
          cases hs : (s == sl) <;> simp [promoteInst, hs, instIsCall]
      | _ => rfl

private theorem promoteSeq_safe_for_other (sl : Slot) (rProm : Reg) (scratch : Reg → Bool)
    (seq : List Inst) (hsafe : SeqSafeFor scratch seq) :
    ∀ inst ∈ promoteSeq sl rProm seq, ∀ f, inst = .call f → CalleeRespectsAbi scratch f := by
  intro inst hmem f heq
  subst heq
  rcases List.mem_map.mp hmem with ⟨orig, horig, hpeq⟩
  cases orig with
  | call g =>
      simp only [promoteInst] at hpeq
      injection hpeq with hgf
      subst hgf
      exact (hsafe (.call g) horig).2 g rfl
  | loadSpill dst s =>
      simp only [promoteInst] at hpeq
      split at hpeq <;> cases hpeq
  | storeSpill _ _ | movReg _ _ | addReg _ _ | addImm _ _ | nop =>
      simp only [promoteInst] at hpeq
      cases hpeq

private theorem execSeq_promote_preserves_other_reg (sl : Slot) (rProm rOther : Reg)
    (scratch : Reg → Bool) (hne : rOther ≠ rProm) (seq : List Inst)
    (hsafe : SeqSafeFor scratch seq)
    (hru : seqUsesReg rOther seq = false)
    (hcall : RegSurvivesCalls rOther seq) :
    ∀ s, (execSeq s (promoteSeq sl rProm seq)).regs rOther = s.regs rOther := by
  have hru' := promoteSeq_preserves_unused_other sl rProm rOther hne seq hru
  have hcall' : RegSurvivesCalls rOther (promoteSeq sl rProm seq) := by
    rw [RegSurvivesCalls, promoteSeq_preserves_seqHasCall]
    exact hcall
  have hcallsSafe := promoteSeq_safe_for_other sl rProm scratch seq hsafe
  induction seq with
  | nil => intro _; rfl
  | cons inst rest ih =>
      intro s
      change (execSeq (execInst s (promoteInst sl rProm inst)) (promoteSeq sl rProm rest)).regs rOther =
        s.regs rOther
      simp only [promoteSeq, List.map_cons, seqUsesReg, List.any_cons, Bool.or_eq_false_iff] at hru'
      have hru_rest : seqUsesReg rOther rest = false := by
        simp only [seqUsesReg, List.any_cons, Bool.or_eq_false_iff] at hru; exact hru.2
      have hsafe_rest : SeqSafeFor scratch rest := fun x hx => hsafe x (List.mem_cons_of_mem _ hx)
      have hcall_rest : RegSurvivesCalls rOther rest := by
        rcases hcall with hnc | hcs
        · simp only [seqHasCall, List.any_cons, Bool.or_eq_false_iff] at hnc
          exact Or.inl hnc.2
        · exact Or.inr hcs
      have hcallsSafe_rest : ∀ i ∈ promoteSeq sl rProm rest, ∀ f, i = .call f → CalleeRespectsAbi scratch f :=
        fun i hi => hcallsSafe i (List.mem_cons_of_mem _ hi)
      rw [ih hsafe_rest hru_rest hcall_rest hru'.2
            (by rw [RegSurvivesCalls, promoteSeq_preserves_seqHasCall]; exact hcall_rest)
            hcallsSafe_rest]
      cases hp : promoteInst sl rProm inst with
      | nop => rfl
      | storeSpill _ _ => rfl
      | call f =>
          have hcs : isCalleeSaved rOther = true := by
            rcases hcall' with hnc | hcs
            · simp [promoteSeq, seqHasCall, hp, instIsCall] at hnc
            · exact hcs
          have habi := hcallsSafe (.call f) (by rw [← hp]; exact List.mem_cons_self ..) f rfl
          exact habi.1 s rOther hcs
      | loadSpill dst _ | movReg dst _ | addReg dst _ | addImm dst _ =>
          rw [hp] at hru'
          simp only [instUsesReg, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at hru'
          have hneDst : rOther ≠ dst := by
            rcases hru' with ⟨h1, _⟩
            first | exact Ne.symm h1 | exact Ne.symm h1.1
          simp [execInst, setReg, hneDst]

/-! ## 5. End-to-End Nested-Loop Callee-Saved Spill Promotion Soundness -/

/-- **Theorem 5 (End-to-End `x64_v7_loop_spill_promote` / `mark_loop` Soundness)**:
    Connects the block-level `mark_loop` + `availGpr` + `pickReg` allocator directly to the
    operational semantics of a nested loop with optional SysV calls:
    1. Outer loop selects `rOut` from `availGpr` (callee-saved if `hasCallOut = true`).
    2. `markLoop` marks `regBit rOut` busy across BOTH `preOut` AND every `b ∈ inOut`.
    3. Inner loop (nested inside `inOut`) selects `rIn` from `availGpr` using the updated `pcg'`.
    Then:
    - `rIn ≠ rOut` is **proven** (not assumed!) from `markLoop`,
    - `rOut` and `rIn` are proven callee-saved whenever their enclosing loop contains a call, and
    - for ALL trip counts `(outerN, innerN)` and ALL initial states `s`, the promoted nested loop
      preserves **exact register-state equivalence** on all non-scratch registers (`r ≠ rOut ∧ r ≠ rIn`)
      and **exact memory equivalence** on all stack slots! -/
theorem nested_loop_spill_promote_end_to_end_sound
    -- Allocator / CFG inputs
    (pcg0 : BusyMap)
    (inOut : BlockId → Bool) (outerBlocks : List BlockId) (preOut : BlockId) (usedOut : Nat)
    (hasCallOut : Bool)
    (innerBlocks : List BlockId) (preIn : BlockId) (usedIn : Nat) (hasCallIn : Bool)
    (ord : List Reg)
    (rOut rIn : Reg)
    -- Nesting witness: inner preheader or an inner loop block lies in the outer loop
    (hNest : (preIn = preOut ∨ inOut preIn = true) ∨
             ∃ b, b ∈ innerBlocks ∧ (b = preOut ∨ inOut b = true))
    -- Allocator selections using `markLoop`
    (hPickOut : pickReg (availGpr usedOut pcg0 outerBlocks preOut hasCallOut) ord = some rOut)
    (hPickIn  : pickReg (availGpr usedIn (markLoop pcg0 inOut preOut (regBit rOut))
                           innerBlocks preIn hasCallIn) ord = some rIn)
    -- Code & invariance hypotheses
    (sOut sIn : Slot) (outerPre innerPre innerBody outerPost : List Inst)
    (hSafeOP : SeqSafeFor (fun r => r == rOut || r == rIn) outerPre)
    (hSafeIP : SeqSafeFor (fun r => r == rOut || r == rIn) innerPre)
    (hSafeIB : SeqSafeFor (fun r => r == rOut || r == rIn) innerBody)
    (hSafeOE : SeqSafeFor (fun r => r == rOut || r == rIn) outerPost)
    (hCallOP : seqHasCall outerPre = true → hasCallOut = true)
    (hCallIP : seqHasCall innerPre = true → hasCallOut = true)
    (hCallIB_out : seqHasCall innerBody = true → hasCallOut = true)
    (hCallIB_in  : seqHasCall innerBody = true → hasCallIn = true)
    (hCallOE : seqHasCall outerPost = true → hasCallOut = true)
    (hSwOutOP : seqWritesSlot sOut outerPre = false)
    (hSwOutIP : seqWritesSlot sOut innerPre = false)
    (hSwOutIB : seqWritesSlot sOut innerBody = false)
    (hSwOutOE : seqWritesSlot sOut outerPost = false)
    (hSwInIB  : seqWritesSlot sIn innerBody = false)
    (outerN innerN : Nat) (s : MachState) :
    let scr := fun r => r == rOut || r == rIn
    let orig := execNested outerPre innerPre innerBody outerPost innerN outerN s
    let prom := execNested (promoteSeq sOut rOut outerPre)
                           (promoteSeq sOut rOut innerPre ++ [.loadSpill rIn sIn])
                           (promoteSeq sIn rIn innerBody)
                           (promoteSeq sOut rOut outerPost)
                           innerN outerN (execInst s (.loadSpill rOut sOut))
    rIn ≠ rOut ∧
    (hasCallOut = true → isCalleeSaved rOut = true) ∧
    (hasCallIn  = true → isCalleeSaved rIn = true) ∧
    AgreeOutside scr orig prom := by
  intro scr
  have hneqInOut : rIn ≠ rOut :=
    markLoop_guarantees_disjoint_inner_gpr pcg0 inOut preOut rOut
      usedIn innerBlocks preIn hasCallIn ord rIn hNest hPickIn
  have hneq : rOut ≠ rIn := Ne.symm hneqInOut
  have hOutCallee : hasCallOut = true → isCalleeSaved rOut = true := by
    intro hc; subst hc
    exact availGpr_with_call_selects_callee_saved usedOut pcg0 outerBlocks preOut ord rOut hPickOut
  have hInCallee : hasCallIn = true → isCalleeSaved rIn = true := by
    intro hc; subst hc
    exact availGpr_with_call_selects_callee_saved usedIn
      (markLoop pcg0 inOut preOut (regBit rOut)) innerBlocks preIn ord rIn hPickIn
  refine ⟨hneqInOut, hOutCallee, hInCallee, ?_⟩
  have hscrOut : scr rOut = true := by simp [scr]
  have hscrIn  : scr rIn = true  := by simp [scr]
  have mkSurvOut : ∀ seq, (seqHasCall seq = true → hasCallOut = true) → RegSurvivesCalls rOut seq := by
    intro seq h
    cases hc : seqHasCall seq
    · exact Or.inl hc
    · exact Or.inr (hOutCallee (h hc))
  have mkSurvIn : ∀ seq, (seqHasCall seq = true → hasCallIn = true) → RegSurvivesCalls rIn seq := by
    intro seq h
    cases hc : seqHasCall seq
    · exact Or.inl hc
    · exact Or.inr (hInCallee (h hc))
  have hSurvOP : RegSurvivesCalls rOut outerPre  := mkSurvOut outerPre hCallOP
  have hSurvIP : RegSurvivesCalls rOut innerPre  := mkSurvOut innerPre hCallIP
  have hSurvIB_out : RegSurvivesCalls rOut innerBody := mkSurvOut innerBody hCallIB_out
  have hSurvIB_in  : RegSurvivesCalls rIn  innerBody := mkSurvIn  innerBody hCallIB_in
  have hSurvOE : RegSurvivesCalls rOut outerPost := mkSurvOut outerPost hCallOE
  have hIB_no_out : seqUsesReg rOut innerBody = false := by
    rw [seqUsesReg, List.any_eq_false]
    intro i hi; simpa using (hSafeIB i hi).1 rOut hscrOut
  have hstepInner : ∀ k s1 s2, AgreeOutside scr s1 s2 →
      s2.regs rIn = s1.mem sIn → s2.regs rOut = s1.mem sOut →
      AgreeOutside scr (execRepeat innerBody k s1) (execRepeat (promoteSeq sIn rIn innerBody) k s2) ∧
      (execRepeat (promoteSeq sIn rIn innerBody) k s2).regs rOut =
        (execRepeat innerBody k s1).mem sOut := by
    intro k; induction k with
    | zero => intro _ _ hag _ hout; exact ⟨hag, hout⟩
    | succ k ih =>
        intro s1 s2 hag hin hout
        have ⟨hag1, hin1⟩ :=
          execSeq_promote_inv sIn rIn scr hscrIn innerBody hSafeIB hSurvIB_in hSwInIB s1 s2 hag hin
        have hout1 : (execSeq s2 (promoteSeq sIn rIn innerBody)).regs rOut =
            (execSeq s1 innerBody).mem sOut := by
          rw [execSeq_promote_preserves_other_reg sIn rIn rOut scr hneq innerBody hSafeIB
                hIB_no_out hSurvIB_out s2,
              execSeq_preserves_unwritten_slot sOut scr innerBody hSafeIB hSwOutIB s1]
          exact hout
        exact ih _ _ hag1 hin1 hout1
  have hstepOuter : ∀ n s1 s2, AgreeOutside scr s1 s2 → s2.regs rOut = s1.mem sOut →
      AgreeOutside scr
        (execNested outerPre innerPre innerBody outerPost innerN n s1)
        (execNested (promoteSeq sOut rOut outerPre)
                    (promoteSeq sOut rOut innerPre ++ [.loadSpill rIn sIn])
                    (promoteSeq sIn rIn innerBody)
                    (promoteSeq sOut rOut outerPost) innerN n s2) := by
    intro n; induction n with
    | zero => intro _ _ hag _; exact hag
    | succ n ih =>
        intro s1 s2 hag hout
        have ⟨hag1, hout1⟩ :=
          execSeq_promote_inv sOut rOut scr hscrOut outerPre hSafeOP hSurvOP hSwOutOP s1 s2 hag hout
        have ⟨hag2, hout2⟩ :=
          execSeq_promote_inv sOut rOut scr hscrOut innerPre hSafeIP hSurvIP hSwOutIP _ _ hag1 hout1
        have h2p : execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
            (promoteSeq sOut rOut innerPre ++ [.loadSpill rIn sIn]) =
            execInst (execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
              (promoteSeq sOut rOut innerPre)) (.loadSpill rIn sIn) := by
          rw [execSeq_append]; rfl
        have hag2' : AgreeOutside scr
            (execSeq (execSeq s1 outerPre) innerPre)
            (execInst (execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
              (promoteSeq sOut rOut innerPre)) (.loadSpill rIn sIn)) := by
          rcases hag2 with ⟨hr2, hm2⟩
          refine ⟨fun r hr => ?_, hm2⟩
          have hrIn : r ≠ rIn := by
            simp only [scr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr; exact hr.2
          simp [execInst, setReg, hrIn, hr2 r hr]
        have hin2' : (execInst (execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
            (promoteSeq sOut rOut innerPre)) (.loadSpill rIn sIn)).regs rIn =
            (execSeq (execSeq s1 outerPre) innerPre).mem sIn := by
          simp [execInst, setReg, hag2.2]
        have hout2' : (execInst (execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
            (promoteSeq sOut rOut innerPre)) (.loadSpill rIn sIn)).regs rOut =
            (execSeq (execSeq s1 outerPre) innerPre).mem sOut := by
          simp [execInst, setReg, hneq, hout2]
        have ⟨hag3, hout3⟩ := hstepInner innerN _ _ hag2' hin2' hout2'
        have ⟨hag4, hout4⟩ :=
          execSeq_promote_inv sOut rOut scr hscrOut outerPost hSafeOE hSurvOE hSwOutOE _ _ hag3 hout3
        simp only [execNested, h2p]
        exact ih _ _ hag4 hout4
  apply hstepOuter outerN s (execInst s (.loadSpill rOut sOut))
  · refine ⟨fun r hr => ?_, rfl⟩
    have hrOut : r ≠ rOut := by
      simp only [scr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr; exact hr.1
    simp [execInst, setReg, hrOut]
  · simp [execInst, setReg]

/-! ## 6. Counterexample: Preheader-Only Marking Allows Inner-Loop Register Clobber -/

/-- A concrete SysV-compliant callee that clobbers every caller-saved GPR to `-1` while
    preserving all callee-saved GPRs (`rbx, r12, r13, r14, r15`), `rsp`, `rbp`, and stack slots. -/
def clobberCallerSavedCallee : CalleeFn :=
  fun s =>
    { s with regs := fun r => if isCalleeSaved r || r == REG_RSP || r == REG_RBP then s.regs r else -1 }

/-- **Theorem 6 (Preheader-Only Marking Clobber Counterexample — Audit S17 Necessity)**:
    Exact 7-block Audit S17 nested-loop CFG (`mk_s17_nested_callee_ctx` in
    `audit_s17_s18_s19_spill_crypto_nan_rtg_tests.zed:93-133`):
    - Outer loop: `preOut = 0`, `inOut = {1, 2, 3, 4, 5}`, `outerBlocks = [1, 2, 3, 4, 5]`
    - Inner loop: `preIn  = 3`, `inIn  = {4}`, `innerBlocks = [4]`
    - Both loops contain a SysV call (`hasCall = true`) and use callee-saved `rbx`, `r14`, `r15`
      (leaving `r12` and `r13` free).
    - **Fixed `markLoop`**: outer picks `r12`, marks `pcg[0..5] |= 1<<12`, so inner sees `pcg[3]`
      and `pcg[4]` busy on `r12` and picks `r13 ≠ r12`. Execution preserves `r14 = 201`!
    - **Buggy `markPreheaderOnly`**: outer picks `r12`, marks ONLY `pcg[0] |= 1<<12`, leaving
      `pcg[3] = 0` and `pcg[4] = 0`! Inner loop selects `rIn = r12 = rOut` (collision!),
      clobbering outer `r12` on iteration 1 so outer iteration 2 reads `0` instead of `100`,
      producing `r14 = 101 ≠ 201`! -/
theorem counterexample_preheader_only_allows_clobber :
    let pcg0 : BusyMap := fun _ => 0
    let inOut : BlockId → Bool := fun b => b == 1 || b == 2 || b == 3 || b == 4 || b == 5
    let outerBlocks : List BlockId := [1, 2, 3, 4, 5]
    let innerBlocks : List BlockId := [4]
    let preOut : BlockId := 0
    let preIn  : BlockId := 3
    let usedMask : Nat := regBit REG_RBX ||| regBit REG_R14 ||| regBit REG_R15 ||| regBit REG_RCX
    -- Outer loop allocation (both fixed and buggy pick `r12`)
    let rOutOpt := pickReg (availGpr usedMask pcg0 outerBlocks preOut true) GPR_PICK_ORDER
    -- Fixed `markLoop` marks preheader 0 AND blocks 1..5 -> inner picks `r13`
    let pcgFixed := markLoop pcg0 inOut preOut (regBit REG_R12)
    let rInFixedOpt := pickReg (availGpr usedMask pcgFixed innerBlocks preIn true) GPR_PICK_ORDER
    -- Buggy `markPreheaderOnly` marks ONLY preheader 0 -> inner ALSO picks `r12`!
    let pcgBuggy := markPreheaderOnly pcg0 preOut (regBit REG_R12)
    let rInBuggyOpt := pickReg (availGpr usedMask pcgBuggy innerBlocks preIn true) GPR_PICK_ORDER
    -- Concrete nested-loop execution with SysV calls
    let outerPre  : List Inst :=
      [.call clobberCallerSavedCallee, .loadSpill REG_RCX 1, .addReg REG_R14 REG_RCX]
    let innerPre  : List Inst := [.storeSpill 2 REG_RBX]
    let innerBody : List Inst :=
      [.call clobberCallerSavedCallee, .loadSpill REG_RCX 2, .addReg REG_R14 REG_RCX]
    let outerPost : List Inst := [.addImm REG_RBX 1]
    let s0 : MachState := { regs := fun _ => 0, mem := fun sl => if sl == 1 then 100 else 0 }
    let orig := execNested outerPre innerPre innerBody outerPost 1 2 s0
    let fixedProm := execNested
      (promoteSeq 1 REG_R12 outerPre)
      (promoteSeq 1 REG_R12 innerPre ++ [.loadSpill REG_R13 2])
      (promoteSeq 2 REG_R13 innerBody)
      (promoteSeq 1 REG_R12 outerPost) 1 2 (execInst s0 (.loadSpill REG_R12 1))
    let buggyProm := execNested
      (promoteSeq 1 REG_R12 outerPre)
      (promoteSeq 1 REG_R12 innerPre ++ [.loadSpill REG_R12 2])
      (promoteSeq 2 REG_R12 innerBody)
      (promoteSeq 1 REG_R12 outerPost) 1 2 (execInst s0 (.loadSpill REG_R12 1))
    rOutOpt = some REG_R12 ∧
    rInFixedOpt = some REG_R13 ∧
    rInBuggyOpt = some REG_R12 ∧
    orig.regs REG_R14 = 201 ∧
    fixedProm.regs REG_R14 = 201 ∧
    buggyProm.regs REG_R14 = 101 ∧
    buggyProm.regs REG_R14 ≠ orig.regs REG_R14 := by
  decide

end ZedVerify.X64NestedLoopSpillPromoteSound

#print axioms ZedVerify.X64NestedLoopSpillPromoteSound.markLoop_forbids_outer_mask_gpr
#print axioms ZedVerify.X64NestedLoopSpillPromoteSound.markLoop_guarantees_disjoint_inner_gpr
#print axioms ZedVerify.X64NestedLoopSpillPromoteSound.markLoop_guarantees_disjoint_inner_xmm
#print axioms ZedVerify.X64NestedLoopSpillPromoteSound.availGpr_with_call_selects_callee_saved
#print axioms ZedVerify.X64NestedLoopSpillPromoteSound.nested_loop_spill_promote_end_to_end_sound
#print axioms ZedVerify.X64NestedLoopSpillPromoteSound.counterexample_preheader_only_allows_clobber
