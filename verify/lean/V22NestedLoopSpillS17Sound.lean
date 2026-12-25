/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#348):
  `v22` S17 Nested-Loop Spill-Slot Register Promotion Soundness & Clobber Counterexample

  Mirrors:
    - `zed/backend/x64_full/x64_v7_avx2_sib_loop.zed` (`x64_v7_loop_spill_promote`, `mark_loop`, `pcg`)
    - `zed/backend/x64_full/tests/audit_s17_s18_s19_spill_crypto_nan_rtg_tests.zed` (`S17`)
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22NestedLoopSpillS17Sound.lean
-/

namespace ZedVerify.V22NestedLoopSpillS17Sound

/-! ## 1. x86-64 Call-Free Machine Loop Model -/

/-- 16 architectural x86-64 GPRs (`0 = rax, ..., 4 = rsp, 5 = rbp, 10 = r10, 11 = r11, ...`). -/
abbrev Reg := Fin 16

def REG_RAX : Reg := ⟨0, by decide⟩
def REG_RCX : Reg := ⟨1, by decide⟩
def REG_RDX : Reg := ⟨2, by decide⟩
def REG_R10 : Reg := ⟨10, by decide⟩
def REG_R11 : Reg := ⟨11, by decide⟩

/-- Negative `[rbp - 8 * slot]` stack spill slot identifier. -/
abbrev Slot := Nat

/-- Call-free x86-64 loop instructions operating on GPRs and `[rbp - disp]` spill slots. -/
inductive Inst where
  | loadSpill (dst : Reg) (slot : Slot)
  | storeSpill (slot : Slot) (src : Reg)
  | movReg (dst src : Reg)
  | addReg (dst src : Reg)
  | addImm (dst : Reg) (k : Int)
  | nop
  deriving Repr, DecidableEq

/-- Machine architectural state: 16 GPRs + stack spill frame slots. -/
structure MachState where
  regs : Reg → Int
  mem : Slot → Int

def setReg (s : MachState) (r : Reg) (v : Int) : MachState :=
  { s with regs := fun r' => if r' == r then v else s.regs r' }
def setSlot (s : MachState) (sl : Slot) (v : Int) : MachState :=
  { s with mem := fun sl' => if sl' == sl then v else s.mem sl' }
def execInst (s : MachState) : Inst → MachState
  | .loadSpill dst sl => setReg s dst (s.mem sl)
  | .storeSpill sl src => setSlot s sl (s.regs src)
  | .movReg dst src => setReg s dst (s.regs src)
  | .addReg dst src => setReg s dst (s.regs dst + s.regs src)
  | .addImm dst k => setReg s dst (s.regs dst + k)
  | .nop => s
def execSeq (s : MachState) : List Inst → MachState
  | [] => s
  | i :: is => execSeq (execInst s i) is
def execRepeat (body : List Inst) : Nat → MachState → MachState
  | 0, s => s
  | n + 1, s => execRepeat body n (execSeq s body)
def execNested (outerPre innerPre innerBody outerPost : List Inst) (innerN : Nat) :
    Nat → MachState → MachState
  | 0, s => s
  | n + 1, s =>
      let s1 := execSeq s outerPre
      let s2 := execSeq s1 innerPre
      let s3 := execRepeat innerBody innerN s2
      execNested outerPre innerPre innerBody outerPost innerN n (execSeq s3 outerPost)

/-! ## 2. Live/Used-Register & Slot-Invariance Predicates and Spill Promotion -/

/-- True iff instruction `inst` reads OR writes register `r`. -/
def instUsesReg (r : Reg) : Inst → Bool
  | .loadSpill dst _ => dst == r
  | .storeSpill _ src => src == r
  | .movReg dst src => dst == r || src == r
  | .addReg dst src => dst == r || src == r
  | .addImm dst _ => dst == r
  | .nop => false

def seqUsesReg (r : Reg) (seq : List Inst) : Bool :=
  seq.any (instUsesReg r)

/-- True iff `inst` writes spill slot `sl`. -/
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

/-- Agreement on all stack slots and all registers outside the `scratch` mask. -/
def AgreeOutside (scratch : Reg → Bool) (s1 s2 : MachState) : Prop :=
  (∀ r, scratch r = false → s1.regs r = s2.regs r) ∧ s1.mem = s2.mem

/-- Register `r` is excluded from `scratch` whenever `inst` uses it. -/
def InstDisjointFrom (scratch : Reg → Bool) (inst : Inst) : Prop :=
  ∀ r, scratch r = true → instUsesReg r inst = false

def SeqDisjointFrom (scratch : Reg → Bool) (seq : List Inst) : Prop :=
  ∀ inst ∈ seq, InstDisjointFrom scratch inst

theorem reg_not_in_scratch {scratch : Reg → Bool} {inst : Inst} {r : Reg}
    (hd : InstDisjointFrom scratch inst) (hu : instUsesReg r inst = true) :
    scratch r = false := by
  cases hsr : scratch r
  · rfl
  · exact absurd hu (by rw [hd r hsr]; decide)

/-! ## 3. Single-Loop & Nested-Loop Spill Promotion Soundness -/

theorem execInst_promote_step (sl : Slot) (rProm : Reg) (scratch : Reg → Bool)
    (hscr : scratch rProm = true) (inst : Inst)
    (hdisj : InstDisjointFrom scratch inst) (hsw : instWritesSlot sl inst = false)
    {s1 s2 : MachState} (hag : AgreeOutside scratch s1 s2) (hhold : s2.regs rProm = s1.mem sl) :
    AgreeOutside scratch (execInst s1 inst) (execInst s2 (promoteInst sl rProm inst)) ∧
    (execInst s2 (promoteInst sl rProm inst)).regs rProm = (execInst s1 inst).mem sl := by
  rcases hag with ⟨hregs, hmem⟩
  have hru : instUsesReg rProm inst = false := hdisj rProm hscr
  cases inst with
  | nop => exact ⟨⟨hregs, hmem⟩, hhold⟩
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
        hregs src (reg_not_in_scratch hdisj (by simp [instUsesReg]))
      simp only [promoteInst, execInst, setSlot]
      refine ⟨⟨hregs, ?_⟩, ?_⟩
      · funext sl'; simp [hsrc, hmem]
      · have hne : (sl == s) = false := beq_false_of_ne (Ne.symm hsw)
        simp [hne, hhold]
  | movReg dst src =>
      simp only [instUsesReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hru
      have hsrc : s1.regs src = s2.regs src :=
        hregs src (reg_not_in_scratch hdisj (by simp [instUsesReg]))
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru.1)
      simp only [promoteInst, execInst, setReg]
      refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
      by_cases hrd : r = dst
      · subst hrd; simp [hsrc]
      · simp [beq_false_of_ne hrd, hregs r hr]
  | addReg dst src =>
      simp only [instUsesReg, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hru
      have hdst : s1.regs dst = s2.regs dst :=
        hregs dst (reg_not_in_scratch hdisj (by simp [instUsesReg]))
      have hsrc : s1.regs src = s2.regs src :=
        hregs src (reg_not_in_scratch hdisj (by simp [instUsesReg]))
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru.1)
      simp only [promoteInst, execInst, setReg]
      refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
      by_cases hrd : r = dst
      · subst hrd; simp [hdst, hsrc]
      · simp [beq_false_of_ne hrd, hregs r hr]
  | addImm dst k =>
      simp only [instUsesReg, beq_eq_false_iff_ne] at hru
      have hdst : s1.regs dst = s2.regs dst :=
        hregs dst (reg_not_in_scratch hdisj (by simp [instUsesReg]))
      have hne : (rProm == dst) = false := beq_false_of_ne (Ne.symm hru)
      simp only [promoteInst, execInst, setReg]
      refine ⟨⟨fun r hr => ?_, hmem⟩, by simp [hne, hhold]⟩
      by_cases hrd : r = dst
      · subst hrd; simp [hdst]
      · simp [beq_false_of_ne hrd, hregs r hr]

/-- Sequence lift of `execInst_promote_step` (also preserves any secondary outer register `rOther`
    disjoint from `inst` and `sOther` if `sOther` is not written). -/
theorem execSeq_promote_inv (sl : Slot) (rProm : Reg) (scratch : Reg → Bool)
    (hscr : scratch rProm = true) (seq : List Inst)
    (hdisj : SeqDisjointFrom scratch seq) (hsw : seqWritesSlot sl seq = false) :
    ∀ s1 s2, AgreeOutside scratch s1 s2 → s2.regs rProm = s1.mem sl →
      AgreeOutside scratch (execSeq s1 seq) (execSeq s2 (promoteSeq sl rProm seq)) ∧
      (execSeq s2 (promoteSeq sl rProm seq)).regs rProm = (execSeq s1 seq).mem sl := by
  induction seq with
  | nil => intro s1 s2 hag hhold; exact ⟨hag, hhold⟩
  | cons inst rest ih =>
      intro s1 s2 hag hhold
      simp only [seqWritesSlot, List.any_cons, Bool.or_eq_false_iff] at hsw
      have hd1 : InstDisjointFrom scratch inst := hdisj inst (List.mem_cons_self ..)
      have hd2 : SeqDisjointFrom scratch rest := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
      have ⟨hag1, hhold1⟩ := execInst_promote_step sl rProm scratch hscr inst hd1 hsw.1 hag hhold
      exact ih hd2 hsw.2 (execInst s1 inst) (execInst s2 (promoteInst sl rProm inst)) hag1 hhold1

/-- Any register `r` untouched by every instruction in `seq` retains its exact value. -/
theorem execSeq_preserves_unused_reg (r : Reg) (seq : List Inst)
    (hru : seqUsesReg r seq = false) :
    ∀ s, (execSeq s seq).regs r = s.regs r := by
  induction seq with
  | nil => intro _; rfl
  | cons inst rest ih =>
      intro s
      simp only [seqUsesReg, List.any_cons, Bool.or_eq_false_iff] at hru
      rw [execSeq, ih hru.2]
      cases inst with
      | nop => rfl
      | storeSpill _ _ => rfl
      | loadSpill dst _ | movReg dst _ | addReg dst _ | addImm dst _ =>
          simp only [instUsesReg, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at hru
          have hne : r ≠ dst := by
            rcases hru with ⟨h1, _⟩
            first | exact Ne.symm h1 | exact Ne.symm h1.1
          simp [execInst, setReg, hne]

/-- Any slot `sl` never stored by `seq` retains its exact value. -/
theorem execSeq_preserves_unwritten_slot (sl : Slot) (seq : List Inst)
    (hsw : seqWritesSlot sl seq = false) :
    ∀ s, (execSeq s seq).mem sl = s.mem sl := by
  induction seq with
  | nil => intro _; rfl
  | cons inst rest ih =>
      intro s
      simp only [seqWritesSlot, List.any_cons, Bool.or_eq_false_iff] at hsw
      rw [execSeq, ih hsw.2]
      cases inst with
      | storeSpill s0 _ =>
          simp only [instWritesSlot, beq_eq_false_iff_ne] at hsw
          simp [execInst, setSlot, Ne.symm hsw.1]
      | _ => rfl

/-- Helper: promoting `sl` into `rProm` never introduces uses of any OTHER register `rOther ≠ rProm`. -/
theorem promoteSeq_preserves_unused_other (sl : Slot) (rProm rOther : Reg)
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

/-- **Theorem 1: Single-Loop Call-Free Spill Promotion Soundness**:
    Hoisting `loadSpill rProm sl` into the preheader and replacing `loadSpill dst sl` with
    `movReg dst rProm` preserves exact state on ALL live registers (`r ≠ rProm`) and ALL
    stack slots across arbitrary trip count `n`! -/
theorem single_loop_spill_promote_sound (sl : Slot) (rProm : Reg) (body : List Inst)
    (hru : seqUsesReg rProm body = false) (hsw : seqWritesSlot sl body = false) (n : Nat) :
    ∀ s, AgreeOutside (· == rProm)
      (execRepeat body n s)
      (execRepeat (promoteSeq sl rProm body) n (execInst s (.loadSpill rProm sl))) := by
  have hdisj : SeqDisjointFrom (· == rProm) body := by
    intro inst hmem r hr
    have hr' : r = rProm := beq_iff_eq.mp hr
    subst hr'
    have hall := List.any_eq_false.mp hru inst hmem
    simpa using hall
  have hinv : ∀ k s1 s2, AgreeOutside (· == rProm) s1 s2 → s2.regs rProm = s1.mem sl →
      AgreeOutside (· == rProm) (execRepeat body k s1) (execRepeat (promoteSeq sl rProm body) k s2) := by
    intro k; induction k with
    | zero => intro _ _ hag _; exact hag
    | succ k ih =>
        intro s1 s2 hag hhold
        have ⟨hag1, hhold1⟩ :=
          execSeq_promote_inv sl rProm (· == rProm) (by simp) body hdisj hsw s1 s2 hag hhold
        exact ih _ _ hag1 hhold1
  intro s
  apply hinv n s (execInst s (.loadSpill rProm sl))
  · refine ⟨fun r hr => ?_, rfl⟩
    simp [execInst, setReg, beq_eq_false_iff_ne.mp hr]
  · simp [execInst, setReg]

/-- **Theorem 2: S17 Nested-Loop Spill Promotion Soundness (Sufficiency)**:
    Outer loop promotes `(sOut, rOut)` and inner loop promotes `(sIn, rIn)`.
    When `rOut ≠ rIn` and BOTH `rOut`, `rIn` are disjoint from ALL instructions across the
    inner AND enclosing outer loop (`outerPre`, `innerPre`, `innerBody`, `outerPost`),
    promoting BOTH loops preserves exact architectural state on all non-scratch registers
    and all stack slots for ALL `(outerN, innerN)`! -/
theorem nested_loop_spill_promote_sound
    (sOut sIn : Slot) (rOut rIn : Reg) (outerPre innerPre innerBody outerPost : List Inst)
    (hneq : rOut ≠ rIn)
    (hDisjOP : SeqDisjointFrom (fun r => r == rOut || r == rIn) outerPre)
    (hDisjIP : SeqDisjointFrom (fun r => r == rOut || r == rIn) innerPre)
    (hDisjIB : SeqDisjointFrom (fun r => r == rOut || r == rIn) innerBody)
    (hDisjOE : SeqDisjointFrom (fun r => r == rOut || r == rIn) outerPost)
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
    AgreeOutside scr orig prom := by
  intro scr
  have hscrOut : scr rOut = true := by simp [scr]
  have hscrIn : scr rIn = true := by simp [scr]
  have hIB_no_out : seqUsesReg rOut innerBody = false := by
    rw [seqUsesReg, List.any_eq_false]
    intro i hi; simpa using hDisjIB i hi rOut hscrOut
  have hIB_prom_no_out : seqUsesReg rOut (promoteSeq sIn rIn innerBody) = false :=
    promoteSeq_preserves_unused_other sIn rIn rOut hneq innerBody hIB_no_out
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
          execSeq_promote_inv sIn rIn scr hscrIn innerBody hDisjIB hSwInIB s1 s2 hag hin
        have hout1 : (execSeq s2 (promoteSeq sIn rIn innerBody)).regs rOut =
            (execSeq s1 innerBody).mem sOut := by
          rw [execSeq_preserves_unused_reg rOut _ hIB_prom_no_out s2,
              execSeq_preserves_unwritten_slot sOut _ hSwOutIB s1]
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
          execSeq_promote_inv sOut rOut scr hscrOut outerPre hDisjOP hSwOutOP s1 s2 hag hout
        have ⟨hag2, hout2⟩ :=
          execSeq_promote_inv sOut rOut scr hscrOut innerPre hDisjIP hSwOutIP _ _ hag1 hout1
        have hcat : ∀ a b st, execSeq st (a ++ b) = execSeq (execSeq st a) b := by
          intro a; induction a with
          | nil => intro _ _; rfl
          | cons x xs iha => intro b st; exact iha b (execInst st x)
        have h2p : execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
            (promoteSeq sOut rOut innerPre ++ [.loadSpill rIn sIn]) =
            execInst (execSeq (execSeq s2 (promoteSeq sOut rOut outerPre))
              (promoteSeq sOut rOut innerPre)) (.loadSpill rIn sIn) := by
          rw [hcat]; rfl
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
          execSeq_promote_inv sOut rOut scr hscrOut outerPost hDisjOE hSwOutOE _ _ hag3 hout3
        simp only [execNested, h2p]
        exact ih _ _ hag4 hout4
  apply hstepOuter outerN s (execInst s (.loadSpill rOut sOut))
  · refine ⟨fun r hr => ?_, rfl⟩
    have hrOut : r ≠ rOut := by
      simp only [scr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr; exact hr.1
    simp [execInst, setReg, hrOut]
  · simp [execInst, setReg]

/-! ## 4. `mark_loop` / `pcg` Bitmask Guard & Mechanized S17 Counterexample -/

/-- Exact `x64_v7_avx2_sib_loop.zed` `pcg` availability mask check:
    once `rOut` is marked in `pcg`, `av_g` clears bit `rOut`, so `rIn` can never equal `rOut`. -/
def availAfterMark (usedMask pcgMask : Nat) : Nat :=
  (65535 &&& (65535 ^^^ (usedMask ||| pcgMask)))

theorem markLoop_forbids_outer_reg (usedMask : Nat) (rOut : Reg) :
    (availAfterMark usedMask (1 <<< rOut.val)).testBit rOut.val = false := by
  have hlt : rOut.val < 16 := rOut.isLt
  have h16 : (65535 : Nat).testBit rOut.val = true := by
    revert rOut; decide
  simp [availAfterMark, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
        Nat.testBit_shiftLeft, h16]

/-- **Mechanized S17 Nested-Loop Clobber Counterexample (Necessity)**:
    Outer loop reloads `sOut = 1` (`[rbp-8] = 100`) and accumulates into `rax`.
    Inner preheader stores outer counter `rdx` (`0, 1`) into `sIn = 2` (`[rbp-16]`),
    and inner loop reloads `sIn` and adds to `rax`.
    - Original unpromoted nested loop (`outerN = 2, innerN = 1`): `rax = 100 + 0 + 100 + 1 = 201`.
    - Safe S17-guarded promotion (`rOut = r10, rIn = r11`): `rax = 201` (exact!).
    - Buggy S17 promotion violating outer live-set guard (`rOut = r10, rIn = r10`):
      inner preheader clobbers `r10 := [rbp-16] = 0`, so outer iteration 2 reads `0` instead
      of `100`, producing `rax = 101 ≠ 201`! -/
theorem counterexample_s17_nested_loop_clobber :
    let outerPre  : List Inst := [.loadSpill REG_RCX 1, .addReg REG_RAX REG_RCX]
    let innerPre  : List Inst := [.storeSpill 2 REG_RDX]
    let innerBody : List Inst := [.loadSpill REG_RCX 2, .addReg REG_RAX REG_RCX]
    let outerPost : List Inst := [.addImm REG_RDX 1]
    let s0 : MachState := { regs := fun _ => 0, mem := fun sl => if sl == 1 then 100 else 0 }
    let orig := execNested outerPre innerPre innerBody outerPost 1 2 s0
    let safeProm := execNested
      (promoteSeq 1 REG_R10 outerPre)
      (promoteSeq 1 REG_R10 innerPre ++ [.loadSpill REG_R11 2])
      (promoteSeq 2 REG_R11 innerBody)
      (promoteSeq 1 REG_R10 outerPost) 1 2 (execInst s0 (.loadSpill REG_R10 1))
    let buggyProm := execNested
      (promoteSeq 1 REG_R10 outerPre)
      (promoteSeq 1 REG_R10 innerPre ++ [.loadSpill REG_R10 2])
      (promoteSeq 2 REG_R10 innerBody)
      (promoteSeq 1 REG_R10 outerPost) 1 2 (execInst s0 (.loadSpill REG_R10 1))
    orig.regs REG_RAX = 201 ∧
    safeProm.regs REG_RAX = 201 ∧
    buggyProm.regs REG_RAX = 101 ∧
    buggyProm.regs REG_RAX ≠ orig.regs REG_RAX := by
  decide

end ZedVerify.V22NestedLoopSpillS17Sound

#print axioms ZedVerify.V22NestedLoopSpillS17Sound.single_loop_spill_promote_sound
#print axioms ZedVerify.V22NestedLoopSpillS17Sound.nested_loop_spill_promote_sound
#print axioms ZedVerify.V22NestedLoopSpillS17Sound.markLoop_forbids_outer_reg
#print axioms ZedVerify.V22NestedLoopSpillS17Sound.counterexample_s17_nested_loop_clobber
