/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Codex B11 AArch64 Intra-Block Load+Bitcast Fusion & Memory-Fence Soundness

  Mirrors:
    - `zed/backend/arm64_full/arm64_direct_regs_ext.zed`
      (`p1_no_mem_write_between`, `match_p1_f64_mem`, `p1_val_avail`)
    - `zed/backend/arm64_full/tests/p1_rea_arm64_direct_regs_fuse_ext_tests.zed`
      (`test_p1_b11_no_reorder_past_store_or_call`)

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB11Arm64LoadAcrossStoreFenceSound.lean
-/

namespace ZedVerify.CodexB11Arm64LoadAcrossStoreFenceSound

/-! ## Section 1: AArch64 Architectural State & Load Addressing Modes -/

abbrev Reg := Fin 32
abbrev Word64 := BitVec 64
abbrev Addr := Nat

/-- Sequential AArch64 architectural state: GPRs, FPRs, memory, trap flag, and effect trace. -/
structure A64State where
  gpr : Reg → Word64
  fpr : Reg → Word64
  mem : Addr → Word64
  trapped : Bool
  trace : List Nat

def setGpr (s : A64State) (r : Reg) (w : Word64) : A64State :=
  { s with gpr := fun r' => if r' == r then w else s.gpr r' }

def setFpr (s : A64State) (d : Reg) (w : Word64) : A64State :=
  { s with fpr := fun d' => if d' == d then w else s.fpr d' }

def setMem (s : A64State) (a : Addr) (w : Word64) : A64State :=
  { s with mem := fun a' => if a' == a then w else s.mem a' }

/-- AArch64 `f64` load addressing modes supported by `match_p1_f64_mem`:
    - `uoff base off` : `LDR Dd, [Xn, #off]` (`load_off`)
    - `lsl3 base idx` : `LDR Dd, [Xn, Xm, LSL #3]` (`load_idx` / `addr_lsl3`) -/
inductive LoadAddrMode where
  | uoff (base : Reg) (off : Nat)
  | lsl3 (base idx : Reg)
  deriving Repr, DecidableEq

/-- Effective address calculation for a `LoadAddrMode`. -/
def evalAddr (s : A64State) : LoadAddrMode → Addr
  | .uoff base off => (s.gpr base).toNat + off
  | .lsl3 base idx => (s.gpr base).toNat + (s.gpr idx).toNat * 8

/-! ## Section 2: Intra-Block AArch64 Instructions & Operational Semantics -/

/-- Intra-block AArch64 instructions covering pure ALU, loads, bitcasts, stores,
    external calls, memory barriers, crypto-safe wipes, and trapping division. -/
inductive Inst where
  | addGpr (dst a b : Reg)
  | subGpr (dst a b : Reg)
  | movImm (dst : Reg) (imm : Word64)
  | faddFpr (dst a b : Reg)
  | fmulFpr (dst a b : Reg)
  | ldrGpr (dst : Reg) (am : LoadAddrMode)
  | ldrFpr (dst : Reg) (am : LoadAddrMode)
  | fmovI2F (dst src : Reg)
  | strGpr (src : Reg) (am : LoadAddrMode)
  | callExt (tag : Nat) (clobberAddr : Addr) (clobberVal : Word64)
  | memBarrier (tag : Nat)
  | wipeGpr (dst : Reg)
  | sdivTrap (dst a b : Reg)
  deriving Repr, DecidableEq

/-- Single-step sequential operational semantics. Trapped states halt cleanly. -/
def execInst (s : A64State) (inst : Inst) : A64State :=
  if s.trapped then s
  else
    match inst with
    | .addGpr dst a b => setGpr s dst (s.gpr a + s.gpr b)
    | .subGpr dst a b => setGpr s dst (s.gpr a - s.gpr b)
    | .movImm dst imm => setGpr s dst imm
    | .faddFpr dst a b => setFpr s dst (s.fpr a + s.fpr b)
    | .fmulFpr dst a b => setFpr s dst (s.fpr a * s.fpr b)
    | .ldrGpr dst am => setGpr s dst (s.mem (evalAddr s am))
    | .ldrFpr dst am => setFpr s dst (s.mem (evalAddr s am))
    | .fmovI2F dst src => setFpr s dst (s.gpr src)
    | .strGpr src am => setMem s (evalAddr s am) (s.gpr src)
    | .callExt tag addr val => { setMem s addr val with trace := s.trace ++ [tag] }
    | .memBarrier tag => { s with trace := s.trace ++ [tag] }
    | .wipeGpr dst => setGpr s dst 0#64
    | .sdivTrap dst a b =>
        if s.gpr b == 0#64 then { s with trapped := true }
        else setGpr s dst (s.gpr a / s.gpr b)

/-- Sequential execution of a basic-block instruction list. -/
def execBlock (s : A64State) : List Inst → A64State
  | [] => s
  | i :: is => execBlock (execInst s i) is

theorem execBlock_append (s : A64State) (xs ys : List Inst) :
    execBlock s (xs ++ ys) = execBlock (execBlock s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (execInst s x)

/-! ## Section 3: B11 Fence Predicate & Intra-Block Load+Bitcast Fusion -/

/-- Memory-hazard or control/synchronization fence predicate mirroring `p1_no_mem_write_between`:
    forbids fusion across any store, call, memory barrier, wipe, or trapping op. -/
def isMemOrControlHazard : Inst → Bool
  | .strGpr _ _ | .callExt _ _ _ | .memBarrier _ | .wipeGpr _ | .sdivTrap _ _ _ => true
  | .addGpr _ _ _ | .subGpr _ _ _ | .movImm _ _ | .faddFpr _ _ _ | .fmulFpr _ _ _
  | .ldrGpr _ _ | .ldrFpr _ _ | .fmovI2F _ _ => false

def writesGpr (r : Reg) : Inst → Bool
  | .addGpr dst _ _ | .subGpr dst _ _ | .movImm dst _ | .ldrGpr dst _
  | .wipeGpr dst | .sdivTrap dst _ _ => dst == r
  | _ => false

def readsGpr (r : Reg) : Inst → Bool
  | .addGpr _ a b | .subGpr _ a b | .sdivTrap _ a b => a == r || b == r
  | .ldrGpr _ (.uoff base _) | .ldrFpr _ (.uoff base _) => base == r
  | .ldrGpr _ (.lsl3 base idx) | .ldrFpr _ (.lsl3 base idx) => base == r || idx == r
  | .fmovI2F _ src => src == r
  | .strGpr src (.uoff base _) => src == r || base == r
  | .strGpr src (.lsl3 base idx) => src == r || base == r || idx == r
  | _ => false

/-- Returns `true` iff `inst` overwrites any base or index register used by `am`. -/
def writesAddrBase (am : LoadAddrMode) (inst : Inst) : Bool :=
  match am with
  | .uoff base _ => writesGpr base inst
  | .lsl3 base idx => writesGpr base inst || writesGpr idx inst

/-- Single-instruction B11 fence check for an intervening instruction `inst`. -/
def instAllowedInWindow (am : LoadAddrMode) (rTmp : Reg) (inst : Inst) : Bool :=
  !isMemOrControlHazard inst &&
  !writesAddrBase am inst &&
  !readsGpr rTmp inst &&
  !writesGpr rTmp inst

/-- Full intra-block B11 fence predicate for fusing `ldrGpr rTmp am; mid; fmovI2F dDst rTmp`
    into `mid; ldrFpr dDst am`:
    1. No intervening store, call, memory barrier, wipe, or trapping instruction.
    2. No intervening write to any base/index register of `am` (`p1_val_avail`).
    3. Single-use temporary `rTmp` is neither read nor written in `mid` (`uses[u0] == 1`). -/
def fenceAllowsFusion (am : LoadAddrMode) (rTmp : Reg) (mid : List Inst) : Bool :=
  mid.all (instAllowedInWindow am rTmp)

def origSeq (am : LoadAddrMode) (rTmp dDst : Reg) (mid : List Inst) : List Inst :=
  [.ldrGpr rTmp am] ++ mid ++ [.fmovI2F dDst rTmp]

def fusedSeq (am : LoadAddrMode) (dDst : Reg) (mid : List Inst) : List Inst :=
  mid ++ [.ldrFpr dDst am]

/-- Guarded B11 compiler transformation: fuses iff `fenceAllowsFusion` holds. -/
def applyB11Fusion (am : LoadAddrMode) (rTmp dDst : Reg) (mid : List Inst) : List Inst :=
  if fenceAllowsFusion am rTmp mid then fusedSeq am dDst mid else origSeq am rTmp dDst mid

/-! ## Section 4: Sequential Memory Semantics Preservation & Soundness Theorems -/

/-- Exact observable equivalence of AArch64 states modulo dead single-use temporary `rTmp`. -/
def ObsEquiv (rTmp : Reg) (s1 s2 : A64State) : Prop :=
  (∀ r, r ≠ rTmp → s1.gpr r = s2.gpr r) ∧
  s1.fpr = s2.fpr ∧
  s1.mem = s2.mem ∧
  s1.trapped = s2.trapped ∧
  s1.trace = s2.trace

theorem ObsEquiv.refl (rTmp : Reg) (s : A64State) : ObsEquiv rTmp s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem evalAddr_agree (rTmp : Reg) (am : LoadAddrMode) {s1 s2 : A64State}
    (hgpr : ∀ r, r ≠ rTmp → s1.gpr r = s2.gpr r)
    (hnr : readsGpr rTmp (.ldrGpr rTmp am) = false) :
    evalAddr s1 am = evalAddr s2 am := by
  cases am with
  | uoff base off =>
      simp only [readsGpr, beq_eq_false_iff_ne] at hnr
      simp only [evalAddr, hgpr base hnr]
  | lsl3 base idx =>
      simp only [readsGpr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnr
      simp only [evalAddr, hgpr base hnr.1, hgpr idx hnr.2]

theorem evalAddr_setGpr_disjoint (s : A64State) (am : LoadAddrMode) (dst : Reg) (w : Word64)
    (hdisj : writesAddrBase am (.movImm dst w) = false) :
    evalAddr (setGpr s dst w) am = evalAddr s am := by
  cases am with
  | uoff base off =>
      simp only [writesAddrBase, writesGpr, beq_eq_false_iff_ne] at hdisj
      simp only [evalAddr, setGpr, beq_false_of_ne (Ne.symm hdisj), Bool.false_eq_true, ↓reduceIte]
  | lsl3 base idx =>
      simp only [writesAddrBase, writesGpr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hdisj
      simp only [evalAddr, setGpr, beq_false_of_ne (Ne.symm hdisj.1),
        beq_false_of_ne (Ne.symm hdisj.2), Bool.false_eq_true, ↓reduceIte]

private theorem setGpr_step_inv (am : LoadAddrMode) (rTmp dst : Reg) (w1 w2 : Word64)
    {s1 s2 : A64State}
    (hgpr : ∀ r, r ≠ rTmp → s1.gpr r = s2.gpr r)
    (hfpr : s1.fpr = s2.fpr) (hmem : s1.mem = s2.mem)
    (htrap : s1.trapped = s2.trapped) (htrc : s1.trace = s2.trace)
    (hw : w1 = w2) (htw : dst ≠ rTmp)
    (hdisj : writesAddrBase am (.movImm dst w2) = false)
    (hld : s1.gpr rTmp = s2.mem (evalAddr s2 am)) :
    ObsEquiv rTmp (setGpr s1 dst w1) (setGpr s2 dst w2) ∧
    (setGpr s1 dst w1).gpr rTmp = (setGpr s2 dst w2).mem (evalAddr (setGpr s2 dst w2) am) := by
  refine ⟨⟨fun r hr => ?_, hfpr, hmem, htrap, htrc⟩, ?_⟩
  · simp only [setGpr]; by_cases hrd : r = dst
    · subst hrd; simp [hw]
    · simp [beq_false_of_ne hrd, hgpr r hr]
  · rw [evalAddr_setGpr_disjoint s2 am dst w2 hdisj]
    simp only [setGpr, beq_false_of_ne (Ne.symm htw), Bool.false_eq_true, ↓reduceIte]
    exact hld

/-- Core step simulation invariant: any single instruction permitted by `instAllowedInWindow`
    preserves `ObsEquiv rTmp` and the delayed-load invariant `s1.gpr rTmp = s2.mem (evalAddr s2 am)`. -/
theorem execInst_preserves_fusion_inv (am : LoadAddrMode) (rTmp : Reg) (inst : Inst)
    (hallow : instAllowedInWindow am rTmp inst = true)
    {s1 s2 : A64State}
    (heq : ObsEquiv rTmp s1 s2)
    (hload : s2.trapped = false → s1.gpr rTmp = s2.mem (evalAddr s2 am)) :
    ObsEquiv rTmp (execInst s1 inst) (execInst s2 inst) ∧
    ((execInst s2 inst).trapped = false →
      (execInst s1 inst).gpr rTmp = (execInst s2 inst).mem (evalAddr (execInst s2 inst) am)) := by
  simp only [instAllowedInWindow, Bool.and_eq_true, Bool.not_eq_true'] at hallow
  rcases hallow with ⟨⟨⟨hhaz, hbase⟩, htr⟩, htw⟩
  rcases heq with ⟨hgpr, hfpr, hmem, htrap, htrc⟩
  unfold execInst
  rw [htrap]
  cases htrp : s2.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hld : s1.gpr rTmp = s2.mem (evalAddr s2 am) := hload htrp
    cases inst with
    | addGpr dst a b =>
        simp only [writesGpr, beq_eq_false_iff_ne] at htw
        simp only [readsGpr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at htr
        have hdisj : writesAddrBase am (.movImm dst (s2.gpr a + s2.gpr b)) = false := by
          cases am <;> simpa [writesAddrBase, writesGpr] using hbase
        have h := setGpr_step_inv am rTmp dst (s1.gpr a + s1.gpr b) (s2.gpr a + s2.gpr b)
          hgpr hfpr hmem htrap htrc (by rw [hgpr a htr.1, hgpr b htr.2]) htw hdisj hld
        exact ⟨h.1, fun _ => h.2⟩
    | subGpr dst a b =>
        simp only [writesGpr, beq_eq_false_iff_ne] at htw
        simp only [readsGpr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at htr
        have hdisj : writesAddrBase am (.movImm dst (s2.gpr a - s2.gpr b)) = false := by
          cases am <;> simpa [writesAddrBase, writesGpr] using hbase
        have h := setGpr_step_inv am rTmp dst (s1.gpr a - s1.gpr b) (s2.gpr a - s2.gpr b)
          hgpr hfpr hmem htrap htrc (by rw [hgpr a htr.1, hgpr b htr.2]) htw hdisj hld
        exact ⟨h.1, fun _ => h.2⟩
    | movImm dst imm =>
        simp only [writesGpr, beq_eq_false_iff_ne] at htw
        have h := setGpr_step_inv am rTmp dst imm imm
          hgpr hfpr hmem htrap htrc rfl htw hbase hld
        exact ⟨h.1, fun _ => h.2⟩
    | faddFpr dst a b =>
        exact ⟨⟨hgpr, by simp only [setFpr, hfpr], hmem, htrap, htrc⟩, fun _ => hld⟩
    | fmulFpr dst a b =>
        exact ⟨⟨hgpr, by simp only [setFpr, hfpr], hmem, htrap, htrc⟩, fun _ => hld⟩
    | ldrGpr dst am' =>
        simp only [writesGpr, beq_eq_false_iff_ne] at htw
        have ham : evalAddr s1 am' = evalAddr s2 am' :=
          evalAddr_agree rTmp am' hgpr (by cases am' <;> simpa [readsGpr] using htr)
        have hdisj : writesAddrBase am (.movImm dst (s2.mem (evalAddr s2 am'))) = false := by
          cases am <;> simpa [writesAddrBase, writesGpr] using hbase
        have h := setGpr_step_inv am rTmp dst (s1.mem (evalAddr s1 am')) (s2.mem (evalAddr s2 am'))
          hgpr hfpr hmem htrap htrc (by rw [hmem, ham]) htw hdisj hld
        exact ⟨h.1, fun _ => h.2⟩
    | ldrFpr dst am' =>
        have ham : evalAddr s1 am' = evalAddr s2 am' :=
          evalAddr_agree rTmp am' hgpr (by cases am' <;> simpa [readsGpr] using htr)
        exact ⟨⟨hgpr, by simp only [setFpr, hfpr, hmem, ham], hmem, htrap, htrc⟩, fun _ => hld⟩
    | fmovI2F dst src =>
        simp only [readsGpr, beq_eq_false_iff_ne] at htr
        have hsrc : s1.gpr src = s2.gpr src := hgpr src htr
        exact ⟨⟨hgpr, by simp only [setFpr, hfpr, hsrc], hmem, htrap, htrc⟩, fun _ => hld⟩
    | strGpr _ _ | callExt _ _ _ | memBarrier _ | wipeGpr _ | sdivTrap _ _ _ =>
        simp [isMemOrControlHazard] at hhaz
  · simp only [↓reduceIte]
    exact ⟨⟨hgpr, hfpr, hmem, htrap, htrc⟩, fun h => by rw [htrp] at h; cases h⟩

/-- Multi-step induction over an arbitrary intervening window `mid : List Inst`. -/
theorem execBlock_preserves_fusion_inv (am : LoadAddrMode) (rTmp : Reg) (mid : List Inst)
    (hfence : fenceAllowsFusion am rTmp mid = true)
    {s1 s2 : A64State}
    (heq : ObsEquiv rTmp s1 s2)
    (hload : s2.trapped = false → s1.gpr rTmp = s2.mem (evalAddr s2 am)) :
    ObsEquiv rTmp (execBlock s1 mid) (execBlock s2 mid) ∧
    ((execBlock s2 mid).trapped = false →
      (execBlock s1 mid).gpr rTmp =
        (execBlock s2 mid).mem (evalAddr (execBlock s2 mid) am)) := by
  induction mid generalizing s1 s2 with
  | nil => exact ⟨heq, hload⟩
  | cons i is ih =>
      simp only [fenceAllowsFusion, List.all_cons, Bool.and_eq_true] at hfence
      have hstep := execInst_preserves_fusion_inv am rTmp i hfence.1 heq hload
      exact ih hfence.2 hstep.1 hstep.2

/-- **Main Soundness Theorem**:
    Whenever `fenceAllowsFusion am rTmp mid = true` (no intervening store, call, memory barrier,
    wipe, trap, base/index write, or `rTmp` access), fusing `ldrGpr rTmp am; mid; fmovI2F dDst rTmp`
    into `mid; ldrFpr dDst am` preserves exact sequential AArch64 semantics modulo dead `rTmp`. -/
theorem b11_load_bitcast_fusion_sound (am : LoadAddrMode) (rTmp dDst : Reg) (mid : List Inst)
    (hfence : fenceAllowsFusion am rTmp mid = true) (s : A64State) :
    ObsEquiv rTmp
      (execBlock s (origSeq am rTmp dDst mid)) (execBlock s (fusedSeq am dDst mid)) := by
  simp only [origSeq, fusedSeq, execBlock_append]
  have hinitEq : ObsEquiv rTmp (execBlock s [.ldrGpr rTmp am]) s := by
    simp only [execBlock, execInst]
    cases htrp : s.trapped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
      simp [setGpr, hr]
    · simp only [↓reduceIte]
      exact ObsEquiv.refl rTmp s
  have hinitLoad : s.trapped = false →
      (execBlock s [.ldrGpr rTmp am]).gpr rTmp = s.mem (evalAddr s am) := by
    intro htrp
    simp [execBlock, execInst, htrp, setGpr]
  have hmid := execBlock_preserves_fusion_inv am rTmp mid hfence hinitEq hinitLoad
  rcases hmid with ⟨⟨hgpr, hfpr, hmem, htrap, htrc⟩, hld⟩
  generalize execBlock (execBlock s [.ldrGpr rTmp am]) mid = s1 at hgpr hfpr hmem htrap htrc hld ⊢
  generalize execBlock s mid = s2 at hgpr hfpr hmem htrap htrc hld ⊢
  simp only [execBlock, execInst]
  rw [htrap]
  cases htrp2 : s2.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hval := hld htrp2
    exact ⟨hgpr, by simp only [setFpr, hfpr, hval], hmem, htrap, htrc⟩
  · simp only [↓reduceIte]
    exact ⟨hgpr, hfpr, hmem, htrap, htrc⟩

/-- **Unconditional Pass Soundness Theorem**:
    `applyB11Fusion` preserves exact sequential semantics for EVERY instruction window `mid`. -/
theorem applyB11Fusion_sound (am : LoadAddrMode) (rTmp dDst : Reg) (mid : List Inst)
    (s : A64State) :
    ObsEquiv rTmp
      (execBlock s (origSeq am rTmp dDst mid)) (execBlock s (applyB11Fusion am rTmp dDst mid)) := by
  unfold applyB11Fusion
  cases hf : fenceAllowsFusion am rTmp mid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ObsEquiv.refl rTmp _
  · simp only [↓reduceIte]
    exact b11_load_bitcast_fusion_sound am rTmp dDst mid hf s

/-- **Corollary**: Under `fenceAllowsFusion`, the fused sequence produces the exact same
    destination FPR value, memory state, trap status, and observable trace. -/
theorem b11_fusion_exact_fpr_mem_trace (am : LoadAddrMode) (rTmp dDst : Reg) (mid : List Inst)
    (hfence : fenceAllowsFusion am rTmp mid = true) (s : A64State) :
    let sOrig := execBlock s (origSeq am rTmp dDst mid)
    let sFused := execBlock s (fusedSeq am dDst mid)
    sOrig.fpr dDst = sFused.fpr dDst ∧
    sOrig.mem = sFused.mem ∧
    sOrig.trapped = sFused.trapped ∧
    sOrig.trace = sFused.trace := by
  have h := b11_load_bitcast_fusion_sound am rTmp dDst mid hfence s
  rcases h with ⟨_, hfpr, hmem, htrap, htrc⟩
  exact ⟨congrFun hfpr dDst, hmem, htrap, htrc⟩

/-- **Contextual Block Soundness**:
    Splicing `applyB11Fusion` after any prefix `pre` preserves `ObsEquiv rTmp`. -/
theorem b11_fusion_contextual_prefix_sound (pre mid : List Inst)
    (am : LoadAddrMode) (rTmp dDst : Reg) (s : A64State) :
    ObsEquiv rTmp
      (execBlock s (pre ++ origSeq am rTmp dDst mid)) (execBlock s (pre ++ applyB11Fusion am rTmp dDst mid)) := by
  rw [execBlock_append, execBlock_append]
  exact applyB11Fusion_sound am rTmp dDst mid (execBlock s pre)

/-! ## Section 5: Negative-Control Counterexamples (Necessity of Each Precondition) -/

private def r0 : Reg := ⟨0, by decide⟩
private def r1 : Reg := ⟨1, by decide⟩
private def r2 : Reg := ⟨2, by decide⟩
private def r3 : Reg := ⟨3, by decide⟩
private def r4 : Reg := ⟨4, by decide⟩

private def baseState (m : Addr → Word64) (g : Reg → Word64) : A64State :=
  { gpr := g, fpr := fun _ => 0#64, mem := m, trapped := false, trace := [] }

/-- **Counterexample 1 (Intervening Store Breaks Soundness)**:
    Reordering `ldrGpr` across an aliasing `strGpr` to `[X1, #0]` changes `D0` from
    `0x1111` (pre-store) to `0x2222` (post-store). `fenceAllowsFusion` rejects it. -/
theorem counterexample_store_breaks_soundness :
    let am := LoadAddrMode.uoff r1 0
    let mid : List Inst := [.strGpr r2 am]
    let s0 := baseState
      (fun a => if a == 64 then 0x1111#64 else 0#64)
      (fun r => if r == r1 then 64#64 else if r == r2 then 0x2222#64 else 0#64)
    fenceAllowsFusion am r3 mid = false ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 = 0x1111#64 ∧
    (execBlock s0 (fusedSeq am r0 mid)).fpr r0 = 0x2222#64 ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 ≠ (execBlock s0 (fusedSeq am r0 mid)).fpr r0 := by decide

/-- **Counterexample 2 (Intervening Call Breaks Soundness)**:
    Reordering `ldrGpr` across an external call that mutates `[X1, #0]` changes `D0` from
    `0xAAAA` to `0xBBBB`. `fenceAllowsFusion` rejects it. -/
theorem counterexample_call_breaks_soundness :
    let am := LoadAddrMode.uoff r1 0
    let mid : List Inst := [.callExt 7 64 0xBBBB#64]
    let s0 := baseState
      (fun a => if a == 64 then 0xAAAA#64 else 0#64)
      (fun r => if r == r1 then 64#64 else 0#64)
    fenceAllowsFusion am r3 mid = false ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 = 0xAAAA#64 ∧
    (execBlock s0 (fusedSeq am r0 mid)).fpr r0 = 0xBBBB#64 ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 ≠ (execBlock s0 (fusedSeq am r0 mid)).fpr r0 := by decide

/-- **Counterexample 3 (Intervening Memory Barrier Rejected)**:
    `fenceAllowsFusion` forbids sinking a load across `memBarrier`, so `applyB11Fusion`
    strictly preserves the unfused instruction sequence. -/
theorem counterexample_barrier_forbids_fusion :
    let am := LoadAddrMode.uoff r1 0
    let mid : List Inst := [.memBarrier 99]
    fenceAllowsFusion am r3 mid = false ∧
    applyB11Fusion am r3 r0 mid = origSeq am r3 r0 mid := by decide

/-- **Counterexample 4 (Intervening Base-Register Write Breaks Soundness)**:
    Overwriting base register `X1` from `64` to `128` between `ldrGpr` and `fmovI2F` causes
    unfenced fusion to read `mem[128]` (`0x4444`) instead of `mem[64]` (`0x3333`). -/
theorem counterexample_base_write_breaks_soundness :
    let am := LoadAddrMode.uoff r1 0
    let mid : List Inst := [.movImm r1 128#64]
    let s0 := baseState
      (fun a => if a == 64 then 0x3333#64 else if a == 128 then 0x4444#64 else 0#64)
      (fun r => if r == r1 then 64#64 else 0#64)
    fenceAllowsFusion am r3 mid = false ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 = 0x3333#64 ∧
    (execBlock s0 (fusedSeq am r0 mid)).fpr r0 = 0x4444#64 ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 ≠ (execBlock s0 (fusedSeq am r0 mid)).fpr r0 := by decide

/-- **Counterexample 5 (Intervening Index-Register Write in `LSL #3` Breaks Soundness)**:
    Overwriting index register `X2` in `LDR D0, [X1, X2, LSL #3]` shifts the effective address
    from `64 + 0*8 = 64` (`0x5555`) to `64 + 2*8 = 80` (`0x6666`). -/
theorem counterexample_index_write_breaks_soundness :
    let am := LoadAddrMode.lsl3 r1 r2
    let mid : List Inst := [.movImm r2 2#64]
    let s0 := baseState
      (fun a => if a == 64 then 0x5555#64 else if a == 80 then 0x6666#64 else 0#64)
      (fun r => if r == r1 then 64#64 else if r == r2 then 0#64 else 0#64)
    fenceAllowsFusion am r3 mid = false ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 = 0x5555#64 ∧
    (execBlock s0 (fusedSeq am r0 mid)).fpr r0 = 0x6666#64 ∧
    (execBlock s0 (origSeq am r3 r0 mid)).fpr r0 ≠ (execBlock s0 (fusedSeq am r0 mid)).fpr r0 := by decide

/-- **Counterexample 6 (Live `rTmp` Read in Window Breaks Soundness)**:
    If an intervening instruction reads `rTmp`, eliding `ldrGpr rTmp am` corrupts `X4`
    (`0x7777` vs `0x0000`). `fenceAllowsFusion` rejects non-single-use `rTmp`. -/
theorem counterexample_tmp_read_breaks_soundness :
    let am := LoadAddrMode.uoff r1 0
    let mid : List Inst := [.addGpr r4 r3 r2]
    let s0 := baseState
      (fun a => if a == 64 then 0x7777#64 else 0#64)
      (fun r => if r == r1 then 64#64 else 0#64)
    fenceAllowsFusion am r3 mid = false ∧
    (execBlock s0 (origSeq am r3 r0 mid)).gpr r4 = 0x7777#64 ∧
    (execBlock s0 (fusedSeq am r0 mid)).gpr r4 = 0#64 ∧
    (execBlock s0 (origSeq am r3 r0 mid)).gpr r4 ≠ (execBlock s0 (fusedSeq am r0 mid)).gpr r4 := by decide

/-- **Counterexample 7 (Intervening Trapping Op Rejected)**:
    `fenceAllowsFusion` forbids sinking a load across a potentially trapping `sdivTrap`. -/
theorem counterexample_trap_forbids_fusion :
    let am := LoadAddrMode.uoff r1 0
    let mid : List Inst := [.sdivTrap r4 r2 r2]
    fenceAllowsFusion am r3 mid = false ∧
    applyB11Fusion am r3 r0 mid = origSeq am r3 r0 mid := by decide

end ZedVerify.CodexB11Arm64LoadAcrossStoreFenceSound
