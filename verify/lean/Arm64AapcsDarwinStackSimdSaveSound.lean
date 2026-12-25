/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 AAPCS64 & macOS Darwin Callee-Save, `x18` Inviolability &
  16-Byte `SP` Alignment Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/Arm64AapcsDarwinStackSimdSaveSound.lean

  Pure Lean 4 core + `Init` (ZERO external imports), zero-trust
  (`--trust=0 -DwarningAsError=true`), kernel-checked formal proofs
  (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `partial`,
   0 `unsafe`, 0 `opaque`, 0 `implemented_by`, 0 warnings).
-/

namespace Arm64AapcsDarwinStackSimdSaveSound

/-! ## Part 1: ARM64 Register File (`x0..x30`, `sp`, `v0..v31`), Memory, & ABI Classification -/
abbrev Gpr := Fin 31
abbrev SimdReg := Fin 32
/-- 128-bit SIMD register value split into callee-saved low 64-bit scalar lane `d_k` (`lo`)
    and caller-saved upper 64-bit lane (`hi`). -/
structure SimdVal where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr
def x18 : Gpr := ⟨18, by omega⟩
def x29 : Gpr := ⟨29, by omega⟩
def x30 : Gpr := ⟨30, by omega⟩
def v8  : SimdReg := ⟨8, by omega⟩
/-- AAPCS64 callee-saved GPRs `x19..x28`. -/
def isCalleeSavedGpr (r : Gpr) : Bool := 19 ≤ r.val && r.val ≤ 28
/-- Frame record registers `x29` (FP) and `x30` (LR). -/
def isFrameReg (r : Gpr) : Bool := r.val == 29 || r.val == 30
/-- Darwin reserved platform register `x18`. -/
def isDarwinPlatformReg (r : Gpr) : Bool := r.val == 18
/-- Caller-saved scratch/argument GPRs `x0..x17`. -/
def isCallerSavedGpr (r : Gpr) : Bool := r.val ≤ 17
/-- AAPCS64 callee-saved scalar FP/SIMD registers `d8..d15` (low 64 bits of `v8..v15`). -/
def isCalleeSavedSimd (v : SimdReg) : Bool := 8 ≤ v.val && v.val ≤ 15
structure MachineState where
  gpr  : Gpr → Nat
  simd : SimdReg → SimdVal
  sp   : Nat
  mem  : Nat → Nat
def writeGpr (s : MachineState) (r : Gpr) (v : Nat) : MachineState :=
  { s with gpr := fun r' => if r' = r then v else s.gpr r' }
def writeSimd (s : MachineState) (r : SimdReg) (v : SimdVal) : MachineState :=
  { s with simd := fun r' => if r' = r then v else s.simd r' }
def writeSimdHi (s : MachineState) (r : SimdReg) (hiVal : Nat) : MachineState :=
  writeSimd s r { lo := (s.simd r).lo, hi := hiVal }
def store64 (m : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  fun a => if a = addr then val else m a
def storePair (m : Nat → Nat) (addr v1 v2 : Nat) : Nat → Nat :=
  store64 (store64 m addr v1) (addr + 8) v2
theorem writeGpr_same (s : MachineState) (r : Gpr) (v : Nat) :
    (writeGpr s r v).gpr r = v := by simp [writeGpr]
theorem writeGpr_ne (s : MachineState) (r r' : Gpr) (v : Nat) (h : r' ≠ r) :
    (writeGpr s r v).gpr r' = s.gpr r' := by simp [writeGpr, h]
theorem writeSimd_ne (s : MachineState) (r r' : SimdReg) (v : SimdVal) (h : r' ≠ r) :
    (writeSimd s r v).simd r' = s.simd r' := by simp [writeSimd, h]
theorem writeSimdHi_preserves_lo (s : MachineState) (r r' : SimdReg) (hiVal : Nat) :
    ((writeSimdHi s r hiVal).simd r').lo = (s.simd r').lo := by
  unfold writeSimdHi writeSimd
  by_cases h : r' = r
  · subst h; simp
  · simp [h]
theorem storePair_load_fst (m : Nat → Nat) (addr v1 v2 : Nat) :
    storePair m addr v1 v2 addr = v1 := by simp [storePair, store64]
theorem storePair_load_snd (m : Nat → Nat) (addr v1 v2 : Nat) :
    storePair m addr v1 v2 (addr + 8) = v2 := by simp [storePair, store64]
theorem storePair_load_outside (m : Nat → Nat) (addr v1 v2 a : Nat)
    (h1 : a ≠ addr) (h2 : a ≠ addr + 8) :
    storePair m addr v1 v2 a = m a := by simp [storePair, store64, h1, h2]
theorem calleeSaved_disjoint_x18 (r : Gpr) (h : isCalleeSavedGpr r = true) : r ≠ x18 := by
  intro heq; subst heq; exact absurd h (by decide)
theorem calleeSaved_disjoint_frameReg (r : Gpr) (h : isCalleeSavedGpr r = true) :
    r ≠ x29 ∧ r ≠ x30 := by
  exact ⟨fun heq => by subst heq; exact absurd h (by decide),
         fun heq => by subst heq; exact absurd h (by decide)⟩
theorem frameReg_disjoint_x18 (r : Gpr) (h : isFrameReg r = true) : r ≠ x18 := by
  intro heq; subst heq; exact absurd h (by decide)
theorem not_frameReg_ne_29_30 {r : Gpr} (h : isFrameReg r = false) :
    x29 ≠ r ∧ x30 ≠ r := by
  exact ⟨fun heq => by subst heq; exact absurd h (by decide),
         fun heq => by subst heq; exact absurd h (by decide)⟩
theorem callerSaved_disjoint_calleeSaved_and_x18 (r : Gpr) (h : isCallerSavedGpr r = true) :
    isCalleeSavedGpr r = false ∧ isFrameReg r = false ∧ r ≠ x18 := by
  simp only [isCallerSavedGpr, decide_eq_true_eq] at h
  refine ⟨by simp [isCalleeSavedGpr]; omega, by simp [isFrameReg]; omega, ?_⟩
  intro heq; subst heq; exact absurd h (by decide)

/-! ## Part 2: ARM64 Instruction Semantics, Determinism, & Termination -/
inductive Inst where
  | movGpr         (dst src : Gpr)
  | movImm         (dst : Gpr) (imm : Nat)
  | addGpr         (dst src1 src2 : Gpr)
  | movFpSp
  | subSp          (imm : Nat)
  | addSp          (imm : Nat)
  | stpGpr         (r1 r2 : Gpr) (off : Nat)
  | ldpGpr         (r1 r2 : Gpr) (off : Nat)
  | stpGprPre      (r1 r2 : Gpr) (dec : Nat)
  | ldpGprPost     (r1 r2 : Gpr) (inc : Nat)
  | stpD           (v1 v2 : SimdReg) (off : Nat)
  | ldpD           (v1 v2 : SimdReg) (off : Nat)
  | writeSimdFull  (dst : SimdReg) (val : SimdVal)
  | writeSimdUpper (dst : SimdReg) (hiVal : Nat)
  | strLocal       (src : Gpr) (off : Nat)
  | ldrLocal       (dst : Gpr) (off : Nat)
  deriving DecidableEq, Repr
/-- Single-instruction semantics. `ldpD` restores `d_v` (`lo`) and zeroes `hi` per AArch64. -/
def stepInst (inst : Inst) (s : MachineState) : MachineState :=
  match inst with
  | .movGpr dst src        => writeGpr s dst (s.gpr src)
  | .movImm dst imm        => writeGpr s dst imm
  | .addGpr dst src1 src2  => writeGpr s dst (s.gpr src1 + s.gpr src2)
  | .movFpSp               => writeGpr s x29 s.sp
  | .subSp imm             => { s with sp := s.sp - imm }
  | .addSp imm             => { s with sp := s.sp + imm }
  | .stpGpr r1 r2 off      => { s with mem := storePair s.mem (s.sp + off) (s.gpr r1) (s.gpr r2) }
  | .ldpGpr r1 r2 off      => writeGpr (writeGpr s r1 (s.mem (s.sp + off))) r2 (s.mem (s.sp + off + 8))
  | .stpGprPre r1 r2 dec   =>
      let sp' := s.sp - dec
      { s with sp := sp', mem := storePair s.mem sp' (s.gpr r1) (s.gpr r2) }
  | .ldpGprPost r1 r2 inc  =>
      let s1 := writeGpr (writeGpr s r1 (s.mem s.sp)) r2 (s.mem (s.sp + 8))
      { s1 with sp := s.sp + inc }
  | .stpD v1 v2 off        => { s with mem := storePair s.mem (s.sp + off) (s.simd v1).lo (s.simd v2).lo }
  | .ldpD v1 v2 off        =>
      writeSimd (writeSimd s v1 { lo := s.mem (s.sp + off), hi := 0 })
                v2 { lo := s.mem (s.sp + off + 8), hi := 0 }
  | .writeSimdFull dst val => writeSimd s dst val
  | .writeSimdUpper dst hi => writeSimdHi s dst hi
  | .strLocal src off      => { s with mem := store64 s.mem (s.sp + off) (s.gpr src) }
  | .ldrLocal dst off      => writeGpr s dst (s.mem (s.sp + off))
def execProg : List Inst → MachineState → MachineState
  | [], s => s
  | i :: rest, s => execProg rest (stepInst i s)
inductive ExecSteps : List Inst → MachineState → Nat → MachineState → Prop where
  | nil  (s : MachineState) : ExecSteps [] s 0 s
  | cons (i : Inst) (rest : List Inst) (s s' : MachineState) (n : Nat) :
      ExecSteps rest (stepInst i s) n s' → ExecSteps (i :: rest) s (n + 1) s'
theorem execProg_append (p1 p2 : List Inst) (s : MachineState) :
    execProg (p1 ++ p2) s = execProg p2 (execProg p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, execProg]; exact ih (stepInst i s)
theorem execSteps_terminates_exact (prog : List Inst) (s : MachineState) :
    ExecSteps prog s prog.length (execProg prog s) := by
  induction prog generalizing s with
  | nil => exact ExecSteps.nil s
  | cons i rest ih =>
      exact ExecSteps.cons i rest s (execProg rest (stepInst i s)) rest.length (ih (stepInst i s))
theorem execSteps_deterministic {prog : List Inst} {s s1 s2 : MachineState} {n1 n2 : Nat}
    (h1 : ExecSteps prog s n1 s1) (h2 : ExecSteps prog s n2 s2) :
    n1 = n2 ∧ s1 = s2 := by
  induction h1 generalizing n2 s2 with
  | nil _ => cases h2; exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ ih =>
      cases h2 with
      | cons _ _ _ _ _ h2' =>
          obtain ⟨hn, hs⟩ := ih h2'
          exact ⟨by omega, hs⟩
theorem execSteps_iff_execProg (prog : List Inst) (s s' : MachineState) (n : Nat) :
    ExecSteps prog s n s' ↔ n = prog.length ∧ s' = execProg prog s := by
  constructor
  · intro h; exact execSteps_deterministic h (execSteps_terminates_exact prog s)
  · rintro ⟨rfl, rfl⟩; exact execSteps_terminates_exact prog s

/-! ## Part 3: 16-Byte SP Alignment Safety & Darwin Frame Layout -/
/-- Darwin ABI safety for a single instruction: no writes to `x18`, and 16-byte aligned `SP` deltas. -/
def DarwinSafeInst (inst : Inst) : Prop :=
  match inst with
  | .movGpr dst _         => dst ≠ x18
  | .movImm dst _         => dst ≠ x18
  | .addGpr dst _ _       => dst ≠ x18
  | .movFpSp              => True
  | .subSp imm            => imm % 16 = 0
  | .addSp imm            => imm % 16 = 0
  | .stpGpr _ _ _         => True
  | .ldpGpr r1 r2 _       => r1 ≠ x18 ∧ r2 ≠ x18
  | .stpGprPre _ _ dec    => dec % 16 = 0
  | .ldpGprPost r1 r2 inc => r1 ≠ x18 ∧ r2 ≠ x18 ∧ inc % 16 = 0
  | .stpD _ _ _           => True
  | .ldpD _ _ _           => True
  | .writeSimdFull _ _    => True
  | .writeSimdUpper _ _   => True
  | .strLocal _ _         => True
  | .ldrLocal dst _       => dst ≠ x18
def SpNoUnderflow (inst : Inst) (sp : Nat) : Prop :=
  match inst with
  | .subSp imm         => imm ≤ sp
  | .stpGprPre _ _ dec => dec ≤ sp
  | _                  => True
def ProgSpNoUnderflow : List Inst → MachineState → Prop
  | [], _ => True
  | i :: rest, s => SpNoUnderflow i s.sp ∧ ProgSpNoUnderflow rest (stepInst i s)
/-- AAPCS64/Darwin stack frame layout:
    `[sp, sp+16)` = `(x29, x30)`, `[sp+16, sp+simdBase)` = saved GPR pairs,
    `[sp+simdBase, sp+saveAreaBytes)` = saved `d8..d15` pairs,
    `[sp+saveAreaBytes, sp+frameSize)` = 16-byte aligned locals. -/
structure FrameLayout where
  gprPairs     : List (Gpr × Gpr)
  simdPairs    : List (SimdReg × SimdReg)
  localBytes   : Nat
  localAligned : localBytes % 16 = 0
def FrameLayout.simdBase (f : FrameLayout) : Nat := 16 + 16 * f.gprPairs.length
def FrameLayout.saveAreaBytes (f : FrameLayout) : Nat := f.simdBase + 16 * f.simdPairs.length
def FrameLayout.frameSize (f : FrameLayout) : Nat := f.saveAreaBytes + f.localBytes
theorem align16_sub {sp n : Nat} (hsp : sp % 16 = 0) (hn : n % 16 = 0) (hle : n ≤ sp) :
    (sp - n) % 16 = 0 := by omega
theorem align16_add {sp n : Nat} (hsp : sp % 16 = 0) (hn : n % 16 = 0) :
    (sp + n) % 16 = 0 := by omega
theorem frameSize_aligned16 (f : FrameLayout) : f.frameSize % 16 = 0 := by
  have hloc := f.localAligned
  unfold FrameLayout.frameSize FrameLayout.saveAreaBytes FrameLayout.simdBase
  omega
theorem stepInst_preserves_sp_align16 (inst : Inst) (s : MachineState)
    (hsafe : DarwinSafeInst inst) (hnouf : SpNoUnderflow inst s.sp)
    (halign : s.sp % 16 = 0) :
    (stepInst inst s).sp % 16 = 0 := by
  cases inst with
  | subSp _          => exact align16_sub halign hsafe hnouf
  | addSp _          => exact align16_add halign hsafe
  | stpGprPre _ _ _  => exact align16_sub halign hsafe hnouf
  | ldpGprPost _ _ _ => exact align16_add halign hsafe.2.2
  | _                => exact halign
theorem execProg_preserves_sp_align16 (prog : List Inst) (s : MachineState)
    (hsafe : ∀ i ∈ prog, DarwinSafeInst i) (hnouf : ProgSpNoUnderflow prog s)
    (halign : s.sp % 16 = 0) :
    (execProg prog s).sp % 16 = 0 := by
  induction prog generalizing s with
  | nil => exact halign
  | cons i rest ih =>
      exact ih (stepInst i s)
        (fun j hj => hsafe j (List.Mem.tail i hj)) hnouf.2
        (stepInst_preserves_sp_align16 i s (hsafe i (List.Mem.head rest)) hnouf.1 halign)

/-! ## Part 4: Darwin Reserved Platform Register `x18` Inviolability -/
theorem stepInst_preserves_x18 (inst : Inst) (s : MachineState) (hsafe : DarwinSafeInst inst) :
    (stepInst inst s).gpr x18 = s.gpr x18 := by
  cases inst with
  | movGpr dst _         => exact writeGpr_ne s dst x18 _ (Ne.symm hsafe)
  | movImm dst _         => exact writeGpr_ne s dst x18 _ (Ne.symm hsafe)
  | addGpr dst _ _       => exact writeGpr_ne s dst x18 _ (Ne.symm hsafe)
  | movFpSp              => exact writeGpr_ne s x29 x18 _ (by decide)
  | ldpGpr r1 r2 _       => simp [stepInst, writeGpr, Ne.symm hsafe.1, Ne.symm hsafe.2]
  | ldpGprPost r1 r2 _   => simp [stepInst, writeGpr, Ne.symm hsafe.1, Ne.symm hsafe.2.1]
  | ldrLocal dst _       => exact writeGpr_ne s dst x18 _ (Ne.symm hsafe)
  | _                    => rfl
theorem execProg_preserves_x18 (prog : List Inst) (s : MachineState)
    (hsafe : ∀ i ∈ prog, DarwinSafeInst i) :
    (execProg prog s).gpr x18 = s.gpr x18 := by
  induction prog generalizing s with
  | nil => rfl
  | cons i rest ih =>
      rw [execProg, ih (stepInst i s) (fun j hj => hsafe j (List.Mem.tail i hj)),
          stepInst_preserves_x18 i s (hsafe i (List.Mem.head rest))]

/-! ## Part 5: Prologue/Epilogue Emission, Body Non-Interference, & Callee-Save Soundness -/
def flattenPairs {α : Type} : List (α × α) → List α
  | [] => []
  | (a, b) :: rest => a :: b :: flattenPairs rest
def emitSaveGprs : List (Gpr × Gpr) → Nat → List Inst
  | [], _ => []
  | (r1, r2) :: rest, off => .stpGpr r1 r2 off :: emitSaveGprs rest (off + 16)
def emitRestoreGprs : List (Gpr × Gpr) → Nat → List Inst
  | [], _ => []
  | (r1, r2) :: rest, off => .ldpGpr r1 r2 off :: emitRestoreGprs rest (off + 16)
def emitSaveSimds : List (SimdReg × SimdReg) → Nat → List Inst
  | [], _ => []
  | (v1, v2) :: rest, off => .stpD v1 v2 off :: emitSaveSimds rest (off + 16)
def emitRestoreSimds : List (SimdReg × SimdReg) → Nat → List Inst
  | [], _ => []
  | (v1, v2) :: rest, off => .ldpD v1 v2 off :: emitRestoreSimds rest (off + 16)
def emitPrologue (f : FrameLayout) : List Inst :=
  [.subSp f.frameSize, .stpGpr x29 x30 0, .movFpSp]
    ++ emitSaveGprs f.gprPairs 16
    ++ emitSaveSimds f.simdPairs f.simdBase
def emitEpilogue (f : FrameLayout) : List Inst :=
  emitRestoreSimds f.simdPairs f.simdBase
    ++ emitRestoreGprs f.gprPairs 16
    ++ [.ldpGpr x29 x30 0, .addSp f.frameSize]
structure ValidFrame (f : FrameLayout) : Prop where
  gprNodup   : (flattenPairs f.gprPairs).Nodup
  gprCallee  : ∀ r ∈ flattenPairs f.gprPairs, isCalleeSavedGpr r = true
  simdNodup  : (flattenPairs f.simdPairs).Nodup
  simdCallee : ∀ v ∈ flattenPairs f.simdPairs, isCalleeSavedSimd v = true
def BodySafeInst (f : FrameLayout) (inst : Inst) : Prop :=
  DarwinSafeInst inst ∧
  match inst with
  | .movGpr dst _        => isFrameReg dst = false ∧ (isCalleeSavedGpr dst = true → dst ∈ flattenPairs f.gprPairs)
  | .movImm dst _        => isFrameReg dst = false ∧ (isCalleeSavedGpr dst = true → dst ∈ flattenPairs f.gprPairs)
  | .addGpr dst _ _      => isFrameReg dst = false ∧ (isCalleeSavedGpr dst = true → dst ∈ flattenPairs f.gprPairs)
  | .movFpSp             => False
  | .subSp _             => False
  | .addSp _             => False
  | .stpGpr _ _ off      => f.saveAreaBytes ≤ off ∧ off + 16 ≤ f.frameSize
  | .ldpGpr r1 r2 _      => isFrameReg r1 = false ∧ isFrameReg r2 = false ∧
                            (isCalleeSavedGpr r1 = true → r1 ∈ flattenPairs f.gprPairs) ∧
                            (isCalleeSavedGpr r2 = true → r2 ∈ flattenPairs f.gprPairs)
  | .stpGprPre _ _ _     => False
  | .ldpGprPost _ _ _    => False
  | .stpD _ _ off        => f.saveAreaBytes ≤ off ∧ off + 16 ≤ f.frameSize
  | .ldpD v1 v2 _        => (isCalleeSavedSimd v1 = true → v1 ∈ flattenPairs f.simdPairs) ∧
                            (isCalleeSavedSimd v2 = true → v2 ∈ flattenPairs f.simdPairs)
  | .writeSimdFull dst _ => isCalleeSavedSimd dst = true → dst ∈ flattenPairs f.simdPairs
  | .writeSimdUpper _ _  => True
  | .strLocal _ off      => f.saveAreaBytes ≤ off ∧ off + 8 ≤ f.frameSize
  | .ldrLocal dst _      => isFrameReg dst = false ∧ (isCalleeSavedGpr dst = true → dst ∈ flattenPairs f.gprPairs)
def GprSlotsIntact (pairs : List (Gpr × Gpr)) (sp off : Nat) (s0 : MachineState)
    (m : Nat → Nat) : Prop :=
  match pairs with
  | [] => True
  | (r1, r2) :: rest =>
      m (sp + off) = s0.gpr r1 ∧ m (sp + off + 8) = s0.gpr r2 ∧
      GprSlotsIntact rest sp (off + 16) s0 m
def SimdSlotsIntact (pairs : List (SimdReg × SimdReg)) (sp off : Nat) (s0 : MachineState)
    (m : Nat → Nat) : Prop :=
  match pairs with
  | [] => True
  | (v1, v2) :: rest =>
      m (sp + off) = (s0.simd v1).lo ∧ m (sp + off + 8) = (s0.simd v2).lo ∧
      SimdSlotsIntact rest sp (off + 16) s0 m
theorem gprSlotsIntact_congr_state {pairs : List (Gpr × Gpr)} {sp off : Nat}
    {s1 s2 : MachineState} {m : Nat → Nat}
    (h : GprSlotsIntact pairs sp off s1 m)
    (heq : ∀ r ∈ flattenPairs pairs, s1.gpr r = s2.gpr r) :
    GprSlotsIntact pairs sp off s2 m := by
  induction pairs generalizing off with
  | nil => trivial
  | cons p rest ih =>
      rcases p with ⟨r1, r2⟩; rcases h with ⟨h1, h2, hrest⟩
      exact ⟨by rw [h1]; exact heq r1 (by simp [flattenPairs]),
             by rw [h2]; exact heq r2 (by simp [flattenPairs]),
             ih hrest (fun r hr => heq r (by simp [flattenPairs, hr]))⟩
theorem simdSlotsIntact_congr_state {pairs : List (SimdReg × SimdReg)} {sp off : Nat}
    {s1 s2 : MachineState} {m : Nat → Nat}
    (h : SimdSlotsIntact pairs sp off s1 m)
    (heq : ∀ v ∈ flattenPairs pairs, (s1.simd v).lo = (s2.simd v).lo) :
    SimdSlotsIntact pairs sp off s2 m := by
  induction pairs generalizing off with
  | nil => trivial
  | cons p rest ih =>
      rcases p with ⟨v1, v2⟩; rcases h with ⟨h1, h2, hrest⟩
      exact ⟨by rw [h1]; exact heq v1 (by simp [flattenPairs]),
             by rw [h2]; exact heq v2 (by simp [flattenPairs]),
             ih hrest (fun v hv => heq v (by simp [flattenPairs, hv]))⟩
theorem gprSlotsIntact_mono {pairs : List (Gpr × Gpr)} {sp off : Nat} {s0 : MachineState}
    {m1 m2 : Nat → Nat} (h : GprSlotsIntact pairs sp off s0 m1)
    (heq : ∀ a, sp + off ≤ a → a < sp + off + 16 * pairs.length → m2 a = m1 a) :
    GprSlotsIntact pairs sp off s0 m2 := by
  induction pairs generalizing off with
  | nil => trivial
  | cons p rest ih =>
      rcases p with ⟨r1, r2⟩; rcases h with ⟨h1, h2, hrest⟩
      have hlen : ((r1, r2) :: rest).length = rest.length + 1 := rfl
      exact ⟨by rw [heq (sp + off) (by omega) (by rw [hlen]; omega)]; exact h1,
             by rw [heq (sp + off + 8) (by omega) (by rw [hlen]; omega)]; exact h2,
             ih hrest (fun a ha1 ha2 => heq a (by omega) (by rw [hlen]; omega))⟩
theorem simdSlotsIntact_mono {pairs : List (SimdReg × SimdReg)} {sp off : Nat} {s0 : MachineState}
    {m1 m2 : Nat → Nat} (h : SimdSlotsIntact pairs sp off s0 m1)
    (heq : ∀ a, sp + off ≤ a → a < sp + off + 16 * pairs.length → m2 a = m1 a) :
    SimdSlotsIntact pairs sp off s0 m2 := by
  induction pairs generalizing off with
  | nil => trivial
  | cons p rest ih =>
      rcases p with ⟨v1, v2⟩; rcases h with ⟨h1, h2, hrest⟩
      have hlen : ((v1, v2) :: rest).length = rest.length + 1 := rfl
      exact ⟨by rw [heq (sp + off) (by omega) (by rw [hlen]; omega)]; exact h1,
             by rw [heq (sp + off + 8) (by omega) (by rw [hlen]; omega)]; exact h2,
             ih hrest (fun a ha1 ha2 => heq a (by omega) (by rw [hlen]; omega))⟩
theorem emitSaveGprs_effects (pairs : List (Gpr × Gpr)) (off : Nat) (s : MachineState) :
    let s' := execProg (emitSaveGprs pairs off) s
    s'.gpr = s.gpr ∧ s'.simd = s.simd ∧ s'.sp = s.sp ∧
    (∀ a, a < s.sp + off ∨ s.sp + off + 16 * pairs.length ≤ a → s'.mem a = s.mem a) ∧
    GprSlotsIntact pairs s.sp off s s'.mem := by
  induction pairs generalizing off s with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl, trivial⟩
  | cons p rest ih =>
      rcases p with ⟨r1, r2⟩
      simp only [emitSaveGprs, execProg]
      let s1 := stepInst (.stpGpr r1 r2 off) s
      obtain ⟨hgpr, hsimd, hsp, hout, hintact⟩ := ih (off + 16) s1
      refine ⟨hgpr, hsimd, hsp, ?_, ?_⟩
      · intro a ha
        have hlen : ((r1, r2) :: rest).length = rest.length + 1 := rfl
        have ha1 : a < s1.sp + (off + 16) ∨ s1.sp + (off + 16) + 16 * rest.length ≤ a := by
          change a < s.sp + (off + 16) ∨ s.sp + (off + 16) + 16 * rest.length ≤ a
          rw [hlen] at ha; omega
        rw [hout a ha1]
        exact storePair_load_outside s.mem (s.sp + off) (s.gpr r1) (s.gpr r2) a
          (by rw [hlen] at ha; omega) (by rw [hlen] at ha; omega)
      · refine ⟨?_, ?_, ?_⟩
        · rw [hout (s.sp + off) (Or.inl (by change s.sp + off < s.sp + (off + 16); omega))]
          exact storePair_load_fst s.mem (s.sp + off) (s.gpr r1) (s.gpr r2)
        · rw [hout (s.sp + off + 8) (Or.inl (by change s.sp + off + 8 < s.sp + (off + 16); omega))]
          exact storePair_load_snd s.mem (s.sp + off) (s.gpr r1) (s.gpr r2)
        · exact gprSlotsIntact_congr_state hintact (fun _ _ => rfl)
theorem emitSaveSimds_effects (pairs : List (SimdReg × SimdReg)) (off : Nat) (s : MachineState) :
    let s' := execProg (emitSaveSimds pairs off) s
    s'.gpr = s.gpr ∧ s'.simd = s.simd ∧ s'.sp = s.sp ∧
    (∀ a, a < s.sp + off ∨ s.sp + off + 16 * pairs.length ≤ a → s'.mem a = s.mem a) ∧
    SimdSlotsIntact pairs s.sp off s s'.mem := by
  induction pairs generalizing off s with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl, trivial⟩
  | cons p rest ih =>
      rcases p with ⟨v1, v2⟩
      simp only [emitSaveSimds, execProg]
      let s1 := stepInst (.stpD v1 v2 off) s
      obtain ⟨hgpr, hsimd, hsp, hout, hintact⟩ := ih (off + 16) s1
      refine ⟨hgpr, hsimd, hsp, ?_, ?_⟩
      · intro a ha
        have hlen : ((v1, v2) :: rest).length = rest.length + 1 := rfl
        have ha1 : a < s1.sp + (off + 16) ∨ s1.sp + (off + 16) + 16 * rest.length ≤ a := by
          change a < s.sp + (off + 16) ∨ s.sp + (off + 16) + 16 * rest.length ≤ a
          rw [hlen] at ha; omega
        rw [hout a ha1]
        exact storePair_load_outside s.mem (s.sp + off) (s.simd v1).lo (s.simd v2).lo a
          (by rw [hlen] at ha; omega) (by rw [hlen] at ha; omega)
      · refine ⟨?_, ?_, ?_⟩
        · rw [hout (s.sp + off) (Or.inl (by change s.sp + off < s.sp + (off + 16); omega))]
          exact storePair_load_fst s.mem (s.sp + off) (s.simd v1).lo (s.simd v2).lo
        · rw [hout (s.sp + off + 8) (Or.inl (by change s.sp + off + 8 < s.sp + (off + 16); omega))]
          exact storePair_load_snd s.mem (s.sp + off) (s.simd v1).lo (s.simd v2).lo
        · exact simdSlotsIntact_congr_state hintact (fun _ _ => rfl)
theorem emitRestoreGprs_effects (pairs : List (Gpr × Gpr)) (off : Nat) (s0 s : MachineState)
    (hnodup : (flattenPairs pairs).Nodup) (hintact : GprSlotsIntact pairs s.sp off s0 s.mem) :
    let s' := execProg (emitRestoreGprs pairs off) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.simd = s.simd ∧
    (∀ r ∈ flattenPairs pairs, s'.gpr r = s0.gpr r) ∧
    (∀ r, r ∉ flattenPairs pairs → s'.gpr r = s.gpr r) := by
  induction pairs generalizing off s with
  | nil => exact ⟨rfl, rfl, rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | cons p rest ih =>
      rcases p with ⟨r1, r2⟩
      simp only [flattenPairs, List.nodup_cons, List.mem_cons, not_or] at hnodup
      rcases hnodup with ⟨⟨hr1_ne_r2, hr1_not_rest⟩, hr2_not_rest, hnodup_rest⟩
      rcases hintact with ⟨hm1, hm2, hintact_rest⟩
      simp only [emitRestoreGprs, execProg]
      let s1 := stepInst (.ldpGpr r1 r2 off) s
      obtain ⟨hsp, hmem, hsimd, hrec, hpres⟩ := ih (off + 16) s1 hnodup_rest hintact_rest
      refine ⟨hsp, hmem, hsimd, ?_, ?_⟩
      · intro r hr
        simp only [flattenPairs, List.mem_cons] at hr
        rcases hr with rfl | rfl | hmem_rest
        · rw [hpres r hr1_not_rest]; simp [s1, stepInst, writeGpr, hr1_ne_r2, hm1]
        · rw [hpres r hr2_not_rest]; simp [s1, stepInst, writeGpr, hm2]
        · exact hrec r hmem_rest
      · intro r hr
        simp only [flattenPairs, List.mem_cons, not_or] at hr
        rcases hr with ⟨hne1, hne2, hnot_rest⟩
        rw [hpres r hnot_rest]; simp [s1, stepInst, writeGpr, hne1, hne2]
theorem emitRestoreSimds_effects (pairs : List (SimdReg × SimdReg)) (off : Nat) (s0 s : MachineState)
    (hnodup : (flattenPairs pairs).Nodup) (hintact : SimdSlotsIntact pairs s.sp off s0 s.mem) :
    let s' := execProg (emitRestoreSimds pairs off) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.gpr = s.gpr ∧
    (∀ v ∈ flattenPairs pairs, (s'.simd v).lo = (s0.simd v).lo) ∧
    (∀ v, v ∉ flattenPairs pairs → s'.simd v = s.simd v) := by
  induction pairs generalizing off s with
  | nil => exact ⟨rfl, rfl, rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | cons p rest ih =>
      rcases p with ⟨v1, v2⟩
      simp only [flattenPairs, List.nodup_cons, List.mem_cons, not_or] at hnodup
      rcases hnodup with ⟨⟨hv1_ne_v2, hv1_not_rest⟩, hv2_not_rest, hnodup_rest⟩
      rcases hintact with ⟨hm1, hm2, hintact_rest⟩
      simp only [emitRestoreSimds, execProg]
      let s1 := stepInst (.ldpD v1 v2 off) s
      obtain ⟨hsp, hmem, hgpr, hrec, hpres⟩ := ih (off + 16) s1 hnodup_rest hintact_rest
      refine ⟨hsp, hmem, hgpr, ?_, ?_⟩
      · intro v hv
        simp only [flattenPairs, List.mem_cons] at hv
        rcases hv with rfl | rfl | hmem_rest
        · rw [hpres v hv1_not_rest]; simp [s1, stepInst, writeSimd, hv1_ne_v2, hm1]
        · rw [hpres v hv2_not_rest]; simp [s1, stepInst, writeSimd, hm2]
        · exact hrec v hmem_rest
      · intro v hv
        simp only [flattenPairs, List.mem_cons, not_or] at hv
        rcases hv with ⟨hne1, hne2, hnot_rest⟩
        rw [hpres v hnot_rest]; simp [s1, stepInst, writeSimd, hne1, hne2]
theorem emitSaveGprs_darwinSafe (pairs : List (Gpr × Gpr)) (off : Nat) :
    ∀ i ∈ emitSaveGprs pairs off, DarwinSafeInst i := by
  induction pairs generalizing off with
  | nil => intro _ hi; cases hi
  | cons p rest ih =>
      rcases p with ⟨_, _⟩; intro i hi
      simp only [emitSaveGprs, List.mem_cons] at hi
      rcases hi with rfl | hrest
      · trivial
      · exact ih (off + 16) i hrest
theorem emitSaveSimds_darwinSafe (pairs : List (SimdReg × SimdReg)) (off : Nat) :
    ∀ i ∈ emitSaveSimds pairs off, DarwinSafeInst i := by
  induction pairs generalizing off with
  | nil => intro _ hi; cases hi
  | cons p rest ih =>
      rcases p with ⟨_, _⟩; intro i hi
      simp only [emitSaveSimds, List.mem_cons] at hi
      rcases hi with rfl | hrest
      · trivial
      · exact ih (off + 16) i hrest
theorem emitRestoreGprs_darwinSafe (pairs : List (Gpr × Gpr)) (off : Nat)
    (hcallee : ∀ r ∈ flattenPairs pairs, isCalleeSavedGpr r = true) :
    ∀ i ∈ emitRestoreGprs pairs off, DarwinSafeInst i := by
  induction pairs generalizing off with
  | nil => intro _ hi; cases hi
  | cons p rest ih =>
      rcases p with ⟨r1, r2⟩; intro i hi
      simp only [emitRestoreGprs, List.mem_cons] at hi
      rcases hi with rfl | hrest
      · exact ⟨calleeSaved_disjoint_x18 r1 (hcallee r1 (by simp [flattenPairs])),
               calleeSaved_disjoint_x18 r2 (hcallee r2 (by simp [flattenPairs]))⟩
      · exact ih (off + 16) (fun r hr => hcallee r (by simp [flattenPairs, hr])) i hrest
theorem emitRestoreSimds_darwinSafe (pairs : List (SimdReg × SimdReg)) (off : Nat) :
    ∀ i ∈ emitRestoreSimds pairs off, DarwinSafeInst i := by
  induction pairs generalizing off with
  | nil => intro _ hi; cases hi
  | cons p rest ih =>
      rcases p with ⟨_, _⟩; intro i hi
      simp only [emitRestoreSimds, List.mem_cons] at hi
      rcases hi with rfl | hrest
      · trivial
      · exact ih (off + 16) i hrest
theorem prologue_darwinSafe (f : FrameLayout) :
    ∀ i ∈ emitPrologue f, DarwinSafeInst i := by
  intro i hi
  simp only [emitPrologue, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((rfl | rfl | rfl) | hgpr) | hsimd
  · exact frameSize_aligned16 f
  · trivial
  · trivial
  · exact emitSaveGprs_darwinSafe f.gprPairs 16 i hgpr
  · exact emitSaveSimds_darwinSafe f.simdPairs f.simdBase i hsimd
theorem epilogue_darwinSafe (f : FrameLayout) (hvf : ValidFrame f) :
    ∀ i ∈ emitEpilogue f, DarwinSafeInst i := by
  intro i hi
  simp only [emitEpilogue, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (hsimd | hgpr) | (rfl | rfl)
  · exact emitRestoreSimds_darwinSafe f.simdPairs f.simdBase i hsimd
  · exact emitRestoreGprs_darwinSafe f.gprPairs 16 hvf.gprCallee i hgpr
  · exact ⟨by decide, by decide⟩
  · exact frameSize_aligned16 f
theorem prologue_sound (f : FrameLayout) (hvf : ValidFrame f) (s0 : MachineState)
    (hsp_bound : f.frameSize ≤ s0.sp) (hsp_align : s0.sp % 16 = 0) :
    let sP := execProg (emitPrologue f) s0
    sP.sp = s0.sp - f.frameSize ∧ sP.sp % 16 = 0 ∧ sP.gpr x29 = sP.sp ∧
    sP.gpr x18 = s0.gpr x18 ∧ (∀ r, r ≠ x29 → sP.gpr r = s0.gpr r) ∧
    sP.simd = s0.simd ∧ sP.mem sP.sp = s0.gpr x29 ∧ sP.mem (sP.sp + 8) = s0.gpr x30 ∧
    GprSlotsIntact f.gprPairs sP.sp 16 s0 sP.mem ∧
    SimdSlotsIntact f.simdPairs sP.sp f.simdBase s0 sP.mem ∧
    (∀ a, s0.sp ≤ a → sP.mem a = s0.mem a) := by
  let s1 := stepInst (.subSp f.frameSize) s0
  let s2 := stepInst (.stpGpr x29 x30 0) s1
  let s3 := stepInst .movFpSp s2
  let s4 := execProg (emitSaveGprs f.gprPairs 16) s3
  let s5 := execProg (emitSaveSimds f.simdPairs f.simdBase) s4
  have hprol : execProg (emitPrologue f) s0 = s5 := by
    simp [emitPrologue, execProg_append, execProg, s1, s2, s3, s4, s5]
  rw [hprol]
  have hs3_sp : s3.sp = s0.sp - f.frameSize := rfl
  have hs3_simd : s3.simd = s0.simd := rfl
  have hs3_gpr_ne : ∀ r, r ≠ x29 → s3.gpr r = s0.gpr r := fun r hne => writeGpr_ne s2 x29 r _ hne
  have hs3_gpr_fp : s3.gpr x29 = s3.sp := writeGpr_same s2 x29 s2.sp
  have hs3_mem0 : s3.mem s3.sp = s0.gpr x29 := by
    have : s1.sp + 0 = s3.sp := by simp [s1, s2, s3, stepInst, writeGpr]
    rw [← this]; exact storePair_load_fst s0.mem (s1.sp + 0) (s0.gpr x29) (s0.gpr x30)
  have hs3_mem8 : s3.mem (s3.sp + 8) = s0.gpr x30 := by
    have : s1.sp + 0 + 8 = s3.sp + 8 := by simp [s1, s2, s3, stepInst, writeGpr]
    rw [← this]; exact storePair_load_snd s0.mem (s1.sp + 0) (s0.gpr x29) (s0.gpr x30)
  have hs3_mem_caller : ∀ a, s0.sp ≤ a → s3.mem a = s0.mem a := by
    intro a ha
    have hfs : 16 ≤ f.frameSize := by
      unfold FrameLayout.frameSize FrameLayout.saveAreaBytes FrameLayout.simdBase; omega
    exact storePair_load_outside s0.mem (s1.sp + 0) (s0.gpr x29) (s0.gpr x30) a
      (by simp [s1, stepInst]; omega) (by simp [s1, stepInst]; omega)
  obtain ⟨h4_gpr, h4_simd, h4_sp, h4_out, h4_intact⟩ := emitSaveGprs_effects f.gprPairs 16 s3
  obtain ⟨h5_gpr, h5_simd, h5_sp, h5_out, h5_intact⟩ := emitSaveSimds_effects f.simdPairs f.simdBase s4
  have h5_sp_eq : s5.sp = s0.sp - f.frameSize := by rw [h5_sp, h4_sp, hs3_sp]
  have h5_gpr_ne : ∀ r, r ≠ x29 → s5.gpr r = s0.gpr r := fun r hne => by
    rw [h5_gpr, h4_gpr]; exact hs3_gpr_ne r hne
  refine ⟨h5_sp_eq, by rw [h5_sp_eq]; exact align16_sub hsp_align (frameSize_aligned16 f) hsp_bound,
          by rw [h5_gpr, h4_gpr, hs3_gpr_fp, h5_sp, h4_sp], h5_gpr_ne x18 (by decide),
          h5_gpr_ne, by rw [h5_simd, h4_simd, hs3_simd], ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5_sp, h4_sp]
    rw [h5_out s3.sp (Or.inl (by rw [h4_sp]; unfold FrameLayout.simdBase; omega)),
        h4_out s3.sp (Or.inl (by omega)), hs3_mem0]
  · rw [h5_sp, h4_sp]
    rw [h5_out (s3.sp + 8) (Or.inl (by rw [h4_sp]; unfold FrameLayout.simdBase; omega)),
        h4_out (s3.sp + 8) (Or.inl (by omega)), hs3_mem8]
  · rw [h5_sp, h4_sp]
    have h4_s0 := gprSlotsIntact_congr_state h4_intact
      (fun r hr => hs3_gpr_ne r (calleeSaved_disjoint_frameReg r (hvf.gprCallee r hr)).1)
    exact gprSlotsIntact_mono h4_s0 (fun a _ ha2 =>
      h5_out a (Or.inl (by rw [h4_sp]; unfold FrameLayout.simdBase; omega)))
  · rw [h5_sp]
    exact simdSlotsIntact_congr_state h5_intact (fun _ _ => by rw [h4_simd, hs3_simd])
  · intro a ha
    have hfs_def : f.frameSize = 16 + 16 * f.gprPairs.length + 16 * f.simdPairs.length + f.localBytes := rfl
    have hsb_def : f.simdBase = 16 + 16 * f.gprPairs.length := rfl
    have hge5 : s4.sp + f.simdBase + 16 * f.simdPairs.length ≤ a := by
      rw [h4_sp, hs3_sp, hsb_def]; omega
    have hge4 : s3.sp + 16 + 16 * f.gprPairs.length ≤ a := by
      rw [hs3_sp]; omega
    rw [h5_out a (Or.inr hge5), h4_out a (Or.inr hge4), hs3_mem_caller a ha]
theorem bodyStep_invariants (f : FrameLayout) (inst : Inst) (s : MachineState)
    (hbody : BodySafeInst f inst) :
    let s' := stepInst inst s
    s'.sp = s.sp ∧ s'.gpr x18 = s.gpr x18 ∧ s'.gpr x29 = s.gpr x29 ∧ s'.gpr x30 = s.gpr x30 ∧
    (∀ r, isCalleeSavedGpr r = true → r ∉ flattenPairs f.gprPairs → s'.gpr r = s.gpr r) ∧
    (∀ v, isCalleeSavedSimd v = true → v ∉ flattenPairs f.simdPairs → (s'.simd v).lo = (s.simd v).lo) ∧
    (∀ a, a < s.sp + f.saveAreaBytes ∨ s.sp + f.frameSize ≤ a → s'.mem a = s.mem a) := by
  rcases hbody with ⟨hdarwin, hspec⟩
  have hx18 := stepInst_preserves_x18 inst s hdarwin
  cases inst with
  | movGpr dst _ | movImm dst _ | addGpr dst _ _ | ldrLocal dst _ =>
      rcases hspec with ⟨hnf, hcs⟩
      have ⟨hne29, hne30⟩ := not_frameReg_ne_29_30 hnf
      refine ⟨rfl, hx18, writeGpr_ne s dst x29 _ hne29, writeGpr_ne s dst x30 _ hne30,
              fun r hr hnot => writeGpr_ne s dst r _ (fun h => by subst h; exact hnot (hcs hr)),
              fun _ _ _ => rfl, fun _ _ => rfl⟩
  | movFpSp | subSp _ | addSp _ | stpGprPre _ _ _ | ldpGprPost _ _ _ => exact False.elim hspec
  | stpGpr r1 r2 off =>
      rcases hspec with ⟨hlo, hhi⟩
      refine ⟨rfl, hx18, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun a ha => ?_⟩
      exact storePair_load_outside s.mem (s.sp + off) (s.gpr r1) (s.gpr r2) a (by omega) (by omega)
  | ldpGpr r1 r2 _ =>
      rcases hspec with ⟨hnf1, hnf2, hcs1, hcs2⟩
      have ⟨h29_1, h30_1⟩ := not_frameReg_ne_29_30 hnf1
      have ⟨h29_2, h30_2⟩ := not_frameReg_ne_29_30 hnf2
      refine ⟨rfl, hx18, by simp [stepInst, writeGpr, h29_1, h29_2],
              by simp [stepInst, writeGpr, h30_1, h30_2], ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
      intro r hr hnot
      have h1 : r ≠ r1 := fun h => by subst h; exact hnot (hcs1 hr)
      have h2 : r ≠ r2 := fun h => by subst h; exact hnot (hcs2 hr)
      simp [stepInst, writeGpr, h1, h2]
  | stpD v1 v2 off =>
      rcases hspec with ⟨hlo, hhi⟩
      refine ⟨rfl, hx18, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun a ha => ?_⟩
      exact storePair_load_outside s.mem (s.sp + off) (s.simd v1).lo (s.simd v2).lo a (by omega) (by omega)
  | ldpD v1 v2 _ =>
      rcases hspec with ⟨hcs1, hcs2⟩
      refine ⟨rfl, hx18, rfl, rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl⟩
      intro v hv hnot
      have h1 : v ≠ v1 := fun h => by subst h; exact hnot (hcs1 hv)
      have h2 : v ≠ v2 := fun h => by subst h; exact hnot (hcs2 hv)
      simp [stepInst, writeSimd, h1, h2]
  | writeSimdFull dst _ =>
      refine ⟨rfl, hx18, rfl, rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl⟩
      intro v hv hnot
      have hne : v ≠ dst := fun h => by subst h; exact hnot (hspec hv)
      simp [stepInst, writeSimd, hne]
  | writeSimdUpper dst hiVal =>
      exact ⟨rfl, hx18, rfl, rfl, fun _ _ _ => rfl, fun v _ _ => writeSimdHi_preserves_lo s dst v hiVal,
             fun _ _ => rfl⟩
  | strLocal _ off =>
      rcases hspec with ⟨hlo, hhi⟩
      refine ⟨rfl, hx18, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun a ha => ?_⟩
      have hne : a ≠ s.sp + off := by omega
      simp [stepInst, store64, hne]
theorem bodyExec_invariants (f : FrameLayout) (body : List Inst) (s : MachineState)
    (hbody : ∀ i ∈ body, BodySafeInst f i) :
    let s' := execProg body s
    s'.sp = s.sp ∧ s'.gpr x18 = s.gpr x18 ∧ s'.gpr x29 = s.gpr x29 ∧ s'.gpr x30 = s.gpr x30 ∧
    (∀ r, isCalleeSavedGpr r = true → r ∉ flattenPairs f.gprPairs → s'.gpr r = s.gpr r) ∧
    (∀ v, isCalleeSavedSimd v = true → v ∉ flattenPairs f.simdPairs → (s'.simd v).lo = (s.simd v).lo) ∧
    (∀ a, a < s.sp + f.saveAreaBytes ∨ s.sp + f.frameSize ≤ a → s'.mem a = s.mem a) := by
  induction body generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons i rest ih =>
      simp only [execProg]
      obtain ⟨hsp1, hx18_1, hx29_1, hx30_1, hcs1, hsimd1, hmem1⟩ :=
        bodyStep_invariants f i s (hbody i (List.Mem.head rest))
      obtain ⟨hsp2, hx18_2, hx29_2, hx30_2, hcs2, hsimd2, hmem2⟩ :=
        ih (stepInst i s) (fun j hj => hbody j (List.Mem.tail i hj))
      refine ⟨by rw [hsp2, hsp1], by rw [hx18_2, hx18_1], by rw [hx29_2, hx29_1],
              by rw [hx30_2, hx30_1],
              fun r hr hnot => by rw [hcs2 r hr hnot, hcs1 r hr hnot],
              fun v hv hnot => by rw [hsimd2 v hv hnot, hsimd1 v hv hnot],
              fun a ha => by rw [hmem2 a (by rw [hsp1]; exact ha), hmem1 a ha]⟩
theorem epilogue_sound (f : FrameLayout) (hvf : ValidFrame f) (s0 sB : MachineState)
    (hsp_eq : sB.sp = s0.sp - f.frameSize) (hsp_bound : f.frameSize ≤ s0.sp)
    (hmem0 : sB.mem sB.sp = s0.gpr x29) (hmem8 : sB.mem (sB.sp + 8) = s0.gpr x30)
    (hgpr_intact : GprSlotsIntact f.gprPairs sB.sp 16 s0 sB.mem)
    (hsimd_intact : SimdSlotsIntact f.simdPairs sB.sp f.simdBase s0 sB.mem) :
    let sE := execProg (emitEpilogue f) sB
    sE.sp = s0.sp ∧ sE.mem = sB.mem ∧ sE.gpr x29 = s0.gpr x29 ∧ sE.gpr x30 = s0.gpr x30 ∧
    sE.gpr x18 = sB.gpr x18 ∧
    (∀ r ∈ flattenPairs f.gprPairs, sE.gpr r = s0.gpr r) ∧
    (∀ r, isCalleeSavedGpr r = true → r ∉ flattenPairs f.gprPairs → sE.gpr r = sB.gpr r) ∧
    (∀ v ∈ flattenPairs f.simdPairs, (sE.simd v).lo = (s0.simd v).lo) ∧
    (∀ v, v ∉ flattenPairs f.simdPairs → sE.simd v = sB.simd v) := by
  let s1 := execProg (emitRestoreSimds f.simdPairs f.simdBase) sB
  let s2 := execProg (emitRestoreGprs f.gprPairs 16) s1
  let s3 := stepInst (.ldpGpr x29 x30 0) s2
  let s4 := stepInst (.addSp f.frameSize) s3
  have hepi : execProg (emitEpilogue f) sB = s4 := by
    simp [emitEpilogue, execProg_append, execProg, s1, s2, s3, s4]
  rw [hepi]
  obtain ⟨h1_sp, h1_mem, h1_gpr, h1_rec, h1_pres⟩ :=
    emitRestoreSimds_effects f.simdPairs f.simdBase s0 sB hvf.simdNodup hsimd_intact
  obtain ⟨h2_sp, h2_mem, h2_simd, h2_rec, h2_pres⟩ :=
    emitRestoreGprs_effects f.gprPairs 16 s0 s1 hvf.gprNodup (by rw [h1_sp, h1_mem]; exact hgpr_intact)
  have h2_sp_B : s2.sp = sB.sp := by rw [h2_sp, h1_sp]
  have h2_mem_B : s2.mem = sB.mem := by rw [h2_mem, h1_mem]
  have hx18_not_saved : x18 ∉ flattenPairs f.gprPairs := fun hm =>
    calleeSaved_disjoint_x18 x18 (hvf.gprCallee x18 hm) rfl
  refine ⟨by change s2.sp + f.frameSize = s0.sp; rw [h2_sp_B, hsp_eq]; omega,
          h2_mem_B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : x29 ≠ x30 := by decide
    have haddr : s2.sp + 0 = sB.sp := by rw [h2_sp_B]; omega
    change s3.gpr x29 = s0.gpr x29
    simp [s3, stepInst, writeGpr, hne, haddr, h2_mem_B, hmem0]
  · have haddr : s2.sp + 0 + 8 = sB.sp + 8 := by rw [h2_sp_B]
    change s3.gpr x30 = s0.gpr x30
    simp [s3, stepInst, writeGpr, haddr, h2_mem_B, hmem8]
  · have hne29 : x18 ≠ x29 := by decide
    have hne30 : x18 ≠ x30 := by decide
    change s3.gpr x18 = sB.gpr x18
    have h3 : s3.gpr x18 = s2.gpr x18 := by simp [s3, stepInst, writeGpr, hne29, hne30]
    rw [h3, h2_pres x18 hx18_not_saved, h1_gpr]
  · intro r hr
    have ⟨hne29, hne30⟩ := calleeSaved_disjoint_frameReg r (hvf.gprCallee r hr)
    change s3.gpr r = s0.gpr r
    have h3 : s3.gpr r = s2.gpr r := by simp [s3, stepInst, writeGpr, hne29, hne30]
    rw [h3, h2_rec r hr]
  · intro r hr hnot
    have ⟨hne29, hne30⟩ := calleeSaved_disjoint_frameReg r hr
    change s3.gpr r = sB.gpr r
    have h3 : s3.gpr r = s2.gpr r := by simp [s3, stepInst, writeGpr, hne29, hne30]
    rw [h3, h2_pres r hnot, h1_gpr]
  · intro v hv; change (s2.simd v).lo = (s0.simd v).lo; rw [h2_simd]; exact h1_rec v hv
  · intro v hv; change s2.simd v = sB.simd v; rw [h2_simd]; exact h1_pres v hv

/-! ## Part 6: Pre/Post-Index Equivalence, Master ABI Soundness, Composition, & Negative Controls -/
theorem stpPre_equiv_subSp_stp (r1 r2 : Gpr) (dec : Nat) (s : MachineState) :
    stepInst (.stpGprPre r1 r2 dec) s = execProg [.subSp dec, .stpGpr r1 r2 0] s := by
  simp [stepInst, execProg]
theorem ldpPost_equiv_ldp_addSp (r1 r2 : Gpr) (inc : Nat) (s : MachineState) :
    stepInst (.ldpGprPost r1 r2 inc) s = execProg [.ldpGpr r1 r2 0, .addSp inc] s := by
  simp [stepInst, execProg, writeGpr]
def compileFunction (f : FrameLayout) (body : List Inst) : List Inst :=
  emitPrologue f ++ body ++ emitEpilogue f
/-- Master AAPCS64 & macOS Darwin ABI Soundness Theorem:
    Proves SP restoration & 16-byte alignment, `(x29, x30)` frame-record preservation,
    `x18` inviolability, `x19..x28` preservation, `d8..d15` low-64-bit preservation,
    and caller-stack memory non-interference. -/
theorem arm64_aapcs_darwin_abi_master_soundness
    (f : FrameLayout) (hvf : ValidFrame f) (body : List Inst)
    (hbody : ∀ i ∈ body, BodySafeInst f i)
    (s0 : MachineState) (hsp_bound : f.frameSize ≤ s0.sp) (hsp_align : s0.sp % 16 = 0) :
    let sEnd := execProg (compileFunction f body) s0
    sEnd.sp = s0.sp ∧ sEnd.sp % 16 = 0 ∧
    sEnd.gpr x29 = s0.gpr x29 ∧ sEnd.gpr x30 = s0.gpr x30 ∧ sEnd.gpr x18 = s0.gpr x18 ∧
    (∀ r, isCalleeSavedGpr r = true → sEnd.gpr r = s0.gpr r) ∧
    (∀ v, isCalleeSavedSimd v = true → (sEnd.simd v).lo = (s0.simd v).lo) ∧
    (∀ a, s0.sp ≤ a → sEnd.mem a = s0.mem a) := by
  let sP := execProg (emitPrologue f) s0
  let sB := execProg body sP
  let sE := execProg (emitEpilogue f) sB
  have hcomp : execProg (compileFunction f body) s0 = sE := by
    simp [compileFunction, execProg_append, sP, sB, sE]
  rw [hcomp]
  obtain ⟨hP_sp, _, _, hP_x18, hP_gpr_ne, hP_simd, hP_mem0, hP_mem8,
          hP_gpr_slots, hP_simd_slots, hP_caller⟩ :=
    prologue_sound f hvf s0 hsp_bound hsp_align
  obtain ⟨hB_sp, hB_x18, _, _, hB_unsaved_gpr, hB_unsaved_simd, hB_mem⟩ :=
    bodyExec_invariants f body sP hbody
  have hB_mem0 : sB.mem sB.sp = s0.gpr x29 := by
    rw [hB_sp, hB_mem sP.sp (Or.inl (by unfold FrameLayout.saveAreaBytes FrameLayout.simdBase; omega)), hP_mem0]
  have hB_mem8 : sB.mem (sB.sp + 8) = s0.gpr x30 := by
    rw [hB_sp, hB_mem (sP.sp + 8) (Or.inl (by unfold FrameLayout.saveAreaBytes FrameLayout.simdBase; omega)), hP_mem8]
  have hB_gpr_slots : GprSlotsIntact f.gprPairs sB.sp 16 s0 sB.mem := by
    rw [hB_sp]
    exact gprSlotsIntact_mono hP_gpr_slots (fun a _ ha2 =>
      hB_mem a (Or.inl (by unfold FrameLayout.saveAreaBytes FrameLayout.simdBase; omega)))
  have hB_simd_slots : SimdSlotsIntact f.simdPairs sB.sp f.simdBase s0 sB.mem := by
    rw [hB_sp]
    exact simdSlotsIntact_mono hP_simd_slots (fun a _ ha2 =>
      hB_mem a (Or.inl (by unfold FrameLayout.saveAreaBytes; omega)))
  obtain ⟨hE_sp, hE_mem, hE_x29, hE_x30, hE_x18, hE_saved_gpr, hE_unsaved_gpr,
          hE_saved_simd, hE_unsaved_simd⟩ :=
    epilogue_sound f hvf s0 sB (by rw [hB_sp, hP_sp]) hsp_bound hB_mem0 hB_mem8 hB_gpr_slots hB_simd_slots
  refine ⟨hE_sp, by rw [hE_sp]; exact hsp_align, hE_x29, hE_x30,
          by rw [hE_x18, hB_x18, hP_x18], ?_, ?_, ?_⟩
  · intro r hr
    by_cases hmem : r ∈ flattenPairs f.gprPairs
    · exact hE_saved_gpr r hmem
    · rw [hE_unsaved_gpr r hr hmem, hB_unsaved_gpr r hr hmem]
      exact hP_gpr_ne r (calleeSaved_disjoint_frameReg r hr).1
  · intro v hv
    by_cases hmem : v ∈ flattenPairs f.simdPairs
    · exact hE_saved_simd v hmem
    · rw [hE_unsaved_simd v hmem, hB_unsaved_simd v hv hmem, hP_simd]
  · intro a ha
    rw [hE_mem, hB_mem a (Or.inr (by rw [hP_sp]; omega)), hP_caller a ha]
theorem sequential_abi_calls_compose
    (f1 f2 : FrameLayout) (hvf1 : ValidFrame f1) (hvf2 : ValidFrame f2)
    (b1 b2 : List Inst)
    (hb1 : ∀ i ∈ b1, BodySafeInst f1 i) (hb2 : ∀ i ∈ b2, BodySafeInst f2 i)
    (s0 : MachineState) (hsp1 : f1.frameSize ≤ s0.sp) (hsp2 : f2.frameSize ≤ s0.sp)
    (halign : s0.sp % 16 = 0) :
    let sFinal := execProg (compileFunction f1 b1 ++ compileFunction f2 b2) s0
    sFinal.sp = s0.sp ∧ sFinal.sp % 16 = 0 ∧
    sFinal.gpr x29 = s0.gpr x29 ∧ sFinal.gpr x30 = s0.gpr x30 ∧ sFinal.gpr x18 = s0.gpr x18 ∧
    (∀ r, isCalleeSavedGpr r = true → sFinal.gpr r = s0.gpr r) ∧
    (∀ v, isCalleeSavedSimd v = true → (sFinal.simd v).lo = (s0.simd v).lo) ∧
    (∀ a, s0.sp ≤ a → sFinal.mem a = s0.mem a) := by
  rw [execProg_append]
  let sMid := execProg (compileFunction f1 b1) s0
  obtain ⟨m_sp, m_align, m_29, m_30, m_18, m_gpr, m_simd, m_mem⟩ :=
    arm64_aapcs_darwin_abi_master_soundness f1 hvf1 b1 hb1 s0 hsp1 halign
  obtain ⟨e_sp, e_align, e_29, e_30, e_18, e_gpr, e_simd, e_mem⟩ :=
    arm64_aapcs_darwin_abi_master_soundness f2 hvf2 b2 hb2 sMid (by rw [m_sp]; exact hsp2) m_align
  exact ⟨by rw [e_sp, m_sp], e_align, by rw [e_29, m_29], by rw [e_30, m_30],
         by rw [e_18, m_18], fun r hr => by rw [e_gpr r hr, m_gpr r hr],
         fun v hv => by rw [e_simd v hv, m_simd v hv],
         fun a ha => by rw [e_mem a (by rw [m_sp]; exact ha), m_mem a ha]⟩
/-- Negative Control 1: unaligned 8-byte `SUB sp, sp, #8` breaks 16-byte SP alignment. -/
theorem neg_unaligned_subSp_breaks_align16 (s0 : MachineState)
    (halign : s0.sp % 16 = 0) (hle : 8 ≤ s0.sp) :
    (stepInst (.subSp 8) s0).sp % 16 ≠ 0 := by
  simp only [stepInst]; omega
/-- Negative Control 2: writing any distinct value to `x18` violates `DarwinSafeInst` and `x18` preservation. -/
theorem neg_writing_x18_violates_darwin_inviolability (s0 : MachineState) (v : Nat)
    (hne : v ≠ s0.gpr x18) :
    ¬ DarwinSafeInst (.movImm x18 v) ∧ (stepInst (.movImm x18 v) s0).gpr x18 ≠ s0.gpr x18 := by
  exact ⟨by simp [DarwinSafeInst], by simp [stepInst, writeGpr, hne]⟩
/-- Negative Control 3: clobbering unsaved `d8` (`v8.lo`) violates `BodySafeInst` and callee-save ABI. -/
theorem neg_clobbering_unsaved_d8_violates_abi (f : FrameLayout) (s0 : MachineState)
    (val : SimdVal) (hnot : v8 ∉ flattenPairs f.simdPairs)
    (hne : val.lo ≠ (s0.simd v8).lo) :
    ¬ BodySafeInst f (.writeSimdFull v8 val) ∧
    ((stepInst (.writeSimdFull v8 val) s0).simd v8).lo ≠ (s0.simd v8).lo := by
  refine ⟨fun h => hnot (h.2 (by decide)), ?_⟩
  simp only [stepInst, writeSimd, ↓reduceIte]
  exact hne

end Arm64AapcsDarwinStackSimdSaveSound
