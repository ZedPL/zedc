/-
  Zero-Trust Lean 4.36.0 Proof: Stage1 `@cryptosafe` Constant-Time Non-Interference
  (PC & Memory Address Trace Independence)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Stage1CryptosafeNonInterferenceSound.lean
  Pure Lean 4 core + Init only. Zero external dependencies, fully zero-trust verified.
-/

namespace ZedVerify.Stage1CryptosafeNonInterferenceSound

/-! ============================================================================
    Part 1: Security Lattice, Abstract Taint State, and Low Equivalence
    ============================================================================ -/
abbrev PC   := Nat
abbrev Reg  := Nat
abbrev Addr := Nat
abbrev Word := UInt64
/-- Two-point information-flow security lattice: `pub ⊑ sec` (`#public ⊑ #secret`). -/
inductive SecLevel where | pub | sec deriving DecidableEq, Repr

namespace SecLevel
def join : SecLevel → SecLevel → SecLevel | .pub, .pub => .pub | _, _ => .sec
def le : SecLevel → SecLevel → Bool | .pub, _ => true | .sec, .sec => true | .sec, .pub => false
theorem le_trans {a b c : SecLevel} (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by cases a <;> cases b <;> cases c <;> simp_all [le]
theorem le_antisymm {a b : SecLevel} (hab : le a b = true) (hba : le b a = true) :
    a = b := by cases a <;> cases b <;> simp_all [le]
theorem join_eq_pub_iff {a b : SecLevel} : join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [join]
theorem le_pub_iff {a : SecLevel} : le a .pub = true ↔ a = .pub := by
  cases a <;> simp [le]
theorem join_lub {a b c : SecLevel} (ha : le a c = true) (hb : le b c = true) :
    le (join a b) c = true := by cases a <;> cases b <;> cases c <;> simp_all [join, le]

end SecLevel

/-- Abstract security state for a machine configuration with `numRegs` registers. -/
structure SecState (numRegs : Nat) where
  regSec : Reg → SecLevel
  memSec : SecLevel

namespace SecState
def setReg {n : Nat} (s : SecState n) (r : Reg) (lvl : SecLevel) : SecState n :=
  { s with regSec := fun r' => if r' = r then lvl else s.regSec r' }
def taintMem {n : Nat} (s : SecState n) (lvl : SecLevel) : SecState n :=
  { s with memSec := SecLevel.join s.memSec lvl }
def Le {n : Nat} (s1 s2 : SecState n) : Prop :=
  (∀ r, r < n → SecLevel.le (s1.regSec r) (s2.regSec r) = true) ∧
  SecLevel.le s1.memSec s2.memSec = true
def leRegsAux {n : Nat} (s1 s2 : SecState n) : Nat → Bool
  | 0 => true | k + 1 => SecLevel.le (s1.regSec k) (s2.regSec k) && leRegsAux s1 s2 k
def leBool {n : Nat} (s1 s2 : SecState n) : Bool :=
  leRegsAux s1 s2 n && SecLevel.le s1.memSec s2.memSec
theorem leRegsAux_true_iff {n : Nat} (s1 s2 : SecState n) (k : Nat) :
    leRegsAux s1 s2 k = true ↔ ∀ r, r < k → SecLevel.le (s1.regSec r) (s2.regSec r) = true := by
  induction k with
  | zero => simp [leRegsAux]
  | succ k ih =>
    simp only [leRegsAux, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ r hr
      by_cases heq : r = k
      · subst heq; exact hk
      · exact hlt r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) heq)
    · intro hall
      exact ⟨hall k (Nat.lt_succ_self k), fun r hr => hall r (Nat.lt_trans hr (Nat.lt_succ_self k))⟩
theorem leBool_true_iff {n : Nat} (s1 s2 : SecState n) : leBool s1 s2 = true ↔ Le s1 s2 := by
  simp only [leBool, Le, Bool.and_eq_true, leRegsAux_true_iff]
theorem le_trans {n : Nat} {s1 s2 s3 : SecState n}
    (h12 : Le s1 s2) (h23 : Le s2 s3) : Le s1 s3 :=
  ⟨fun r hr => SecLevel.le_trans (h12.1 r hr) (h23.1 r hr), SecLevel.le_trans h12.2 h23.2⟩

end SecState

/-! ============================================================================
    Part 2: Stage1 Machine Syntax, Observable Leakage Traces, and Semantics
    ============================================================================ -/
inductive CtAluOp where | add | sub | mul | xor | band | bor deriving DecidableEq, Repr
def evalCtAlu : CtAluOp → Word → Word → Word
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b
  | .xor, a, b => a ^^^ b | .band, a, b => a &&& b | .bor, a, b => a ||| b
/-- Stage1 machine instructions separating constant-time ops from timing-sensitive ops. -/
inductive Instr where
  | const    (dst : Reg) (imm : Word)
  | mov      (dst src : Reg)
  | ctAlu    (dst : Reg) (op : CtAluOp) (lhs rhs : Reg)
  | ctSelect (dst : Reg) (cond tReg fReg : Reg)
  | shift    (dst : Reg) (isLeft : Bool) (val amt : Reg)
  | divMod   (dst : Reg) (isMod : Bool) (num den : Reg)
  | load     (dst : Reg) (addrReg : Reg) (offset : Nat)
  | store    (addrReg valReg : Reg) (offset : Nat)
  | jmp      (target : PC)
  | brIf     (cond : Reg) (thenPC elsePC : PC)
  | halt     (retReg : Reg)
  deriving DecidableEq, Repr
abbrev Program := List Instr
/-- Single-step observable side-channel leakage: executed PC and optional memory address. -/
structure StepObs where
  pc : PC
  memAddr : Option Addr
  deriving DecidableEq, Repr
/-- Multi-step observable leakage trace `(PC_trace, MemAddr_trace)`. -/
structure LeakageTrace where
  pcTrace : List PC
  memAddrTrace : List Addr
  deriving DecidableEq, Repr

namespace LeakageTrace
def empty : LeakageTrace := ⟨[], []⟩
def ofStepObs (obs : StepObs) : LeakageTrace :=
  match obs.memAddr with | none => ⟨[obs.pc], []⟩ | some a => ⟨[obs.pc], [a]⟩
def append (t1 t2 : LeakageTrace) : LeakageTrace :=
  ⟨t1.pcTrace ++ t2.pcTrace, t1.memAddrTrace ++ t2.memAddrTrace⟩
def consObs (obs : StepObs) (t : LeakageTrace) : LeakageTrace := append (ofStepObs obs) t
theorem append_empty (t : LeakageTrace) : append t empty = t := by
  cases t; simp [append, empty]
theorem append_assoc (t1 t2 t3 : LeakageTrace) :
    append (append t1 t2) t3 = append t1 (append t2 t3) := by
  cases t1; cases t2; cases t3; simp [append, List.append_assoc]

end LeakageTrace

structure MachineState where
  pc : PC
  regs : Reg → Word
  mem : Addr → Word
  halted : Bool
  retVal : Word
def MachineState.writeReg (st : MachineState) (r : Reg) (v : Word) : MachineState :=
  { st with regs := fun r' => if r' = r then v else st.regs r' }
def MachineState.writeMem (st : MachineState) (a : Addr) (v : Word) : MachineState :=
  { st with mem := fun a' => if a' = a then v else st.mem a' }
/-- Low-equivalence between two concrete states under abstract security state `s`. -/
def LowEquiv {n : Nat} (s : SecState n) (st1 st2 : MachineState) : Prop :=
  st1.pc = st2.pc ∧ st1.halted = st2.halted ∧
  (∀ r, r < n → s.regSec r = .pub → st1.regs r = st2.regs r) ∧
  (s.memSec = .pub → ∀ a, st1.mem a = st2.mem a)
theorem lowEquiv_symm {n : Nat} {s : SecState n} {st1 st2 : MachineState}
    (h : LowEquiv s st1 st2) : LowEquiv s st2 st1 :=
  ⟨h.1.symm, h.2.1.symm, fun r hr hp => (h.2.2.1 r hr hp).symm, fun hm a => (h.2.2.2 hm a).symm⟩
theorem lowEquiv_trans {n : Nat} {s : SecState n} {st1 st2 st3 : MachineState}
    (h12 : LowEquiv s st1 st2) (h23 : LowEquiv s st2 st3) : LowEquiv s st1 st3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
   fun r hr hp => (h12.2.2.1 r hr hp).trans (h23.2.2.1 r hr hp),
   fun hm a => (h12.2.2.2 hm a).trans (h23.2.2.2 hm a)⟩
theorem lowEquiv_mono {n : Nat} {s1 s2 : SecState n} {st1 st2 : MachineState}
    (hle : SecState.Le s1 s2) (heq : LowEquiv s1 st1 st2) : LowEquiv s2 st1 st2 := by
  refine ⟨heq.1, heq.2.1, ?_, ?_⟩
  · intro r hr hpub2
    have hleR := hle.1 r hr; rw [hpub2, SecLevel.le_pub_iff] at hleR
    exact heq.2.2.1 r hr hleR
  · intro hmem2 a
    have hleM := hle.2; rw [hmem2, SecLevel.le_pub_iff] at hleM
    exact heq.2.2.2 hleM a
def evalShift (isLeft : Bool) (v amt : Word) : Word :=
  if isLeft then v <<< (amt &&& 63) else v >>> (amt &&& 63)
def evalDivMod (isMod : Bool) (num den : Word) : Word :=
  if den = 0 then 0 else if isMod then num % den else num / den
def execInstr (st : MachineState) (instr : Instr) : MachineState × StepObs :=
  match instr with
  | .const dst imm => ({ st.writeReg dst imm with pc := st.pc + 1 }, ⟨st.pc, none⟩)
  | .mov dst src => ({ st.writeReg dst (st.regs src) with pc := st.pc + 1 }, ⟨st.pc, none⟩)
  | .ctAlu dst op lhs rhs =>
    ({ st.writeReg dst (evalCtAlu op (st.regs lhs) (st.regs rhs)) with pc := st.pc + 1 }, ⟨st.pc, none⟩)
  | .ctSelect dst cond tReg fReg =>
    ({ st.writeReg dst (if st.regs cond != 0 then st.regs tReg else st.regs fReg) with pc := st.pc + 1 }, ⟨st.pc, none⟩)
  | .shift dst isLeft val amt =>
    ({ st.writeReg dst (evalShift isLeft (st.regs val) (st.regs amt)) with pc := st.pc + 1 }, ⟨st.pc, none⟩)
  | .divMod dst isMod num den =>
    ({ st.writeReg dst (evalDivMod isMod (st.regs num) (st.regs den)) with pc := st.pc + 1 }, ⟨st.pc, none⟩)
  | .load dst addrReg offset =>
    let a := (st.regs addrReg).toNat + offset
    ({ st.writeReg dst (st.mem a) with pc := st.pc + 1 }, ⟨st.pc, some a⟩)
  | .store addrReg valReg offset =>
    let a := (st.regs addrReg).toNat + offset
    ({ st.writeMem a (st.regs valReg) with pc := st.pc + 1 }, ⟨st.pc, some a⟩)
  | .jmp target => ({ st with pc := target }, ⟨st.pc, none⟩)
  | .brIf cond thenPC elsePC =>
    ({ st with pc := if st.regs cond != 0 then thenPC else elsePC }, ⟨st.pc, none⟩)
  | .halt retReg => ({ st with halted := true, retVal := st.regs retReg }, ⟨st.pc, none⟩)
def step (prog : Program) (st : MachineState) : Option (MachineState × StepObs) :=
  if st.halted then none
  else match prog[st.pc]? with | none => none | some instr => some (execInstr st instr)
inductive SmallStep (prog : Program) : MachineState → StepObs → MachineState → Prop where
  | mk {st : MachineState} {instr : Instr}
      (hNotHalted : st.halted = false) (hFetch : prog[st.pc]? = some instr) :
      SmallStep prog st (execInstr st instr).2 (execInstr st instr).1
def runSteps (prog : Program) : Nat → MachineState → MachineState × LeakageTrace
  | 0, st     => (st, LeakageTrace.empty)
  | k + 1, st =>
    match step prog st with
    | none => (st, LeakageTrace.empty)
    | some (st', obs) =>
      let (stFinal, restTrace) := runSteps prog k st'
      (stFinal, LeakageTrace.consObs obs restTrace)
inductive MultiStep (prog : Program) :
    Nat → MachineState → LeakageTrace → MachineState → Prop where
  | zero (st : MachineState) : MultiStep prog 0 st LeakageTrace.empty st
  | stuck {k : Nat} {st : MachineState} (hNone : step prog st = none) :
      MultiStep prog (k + 1) st LeakageTrace.empty st
  | step {k : Nat} {st st' st'' : MachineState} {obs : StepObs} {tr : LeakageTrace}
      (hStep : SmallStep prog st obs st') (hRest : MultiStep prog k st' tr st'') :
      MultiStep prog (k + 1) st (LeakageTrace.consObs obs tr) st''

/-! ============================================================================
    Part 3: Determinism, Progress, Equivalence, Composition, and Termination
    ============================================================================ -/
theorem step_iff_smallStep (prog : Program) (st st' : MachineState) (obs : StepObs) :
    step prog st = some (st', obs) ↔ SmallStep prog st obs st' := by
  constructor
  · intro h; unfold step at h
    cases hHalted : st.halted with
    | true => simp [hHalted] at h
    | false =>
      simp only [hHalted, Bool.false_eq_true, ↓reduceIte] at h
      cases hFetch : prog[st.pc]? with
      | none => simp [hFetch] at h
      | some instr =>
        simp only [hFetch, Option.some.injEq] at h
        have h1 : st' = (execInstr st instr).1 := by
          cases he : execInstr st instr; simp [he] at h; exact h.1.symm
        have h2 : obs = (execInstr st instr).2 := by
          cases he : execInstr st instr; simp [he] at h; exact h.2.symm
        subst h1; subst h2; exact SmallStep.mk hHalted hFetch
  · intro h; cases h with | mk hNotHalted hFetch => simp [step, hNotHalted, hFetch]
theorem smallStep_deterministic {prog : Program} {st st1 st2 : MachineState}
    {obs1 obs2 : StepObs}
    (h1 : SmallStep prog st obs1 st1) (h2 : SmallStep prog st obs2 st2) :
    st1 = st2 ∧ obs1 = obs2 := by
  rw [← step_iff_smallStep] at h1 h2; rw [h1] at h2
  injection h2 with hpair; exact Prod.mk.inj hpair
theorem progress {prog : Program} {st : MachineState}
    (hNotHalted : st.halted = false) (hInBounds : st.pc < prog.length) :
    ∃ st' obs, SmallStep prog st obs st' :=
  ⟨(execInstr st prog[st.pc]).1, (execInstr st prog[st.pc]).2,
   SmallStep.mk hNotHalted (List.getElem?_eq_getElem hInBounds)⟩
theorem halted_no_step {prog : Program} {st : MachineState} (hHalted : st.halted = true) :
    step prog st = none := by simp [step, hHalted]
theorem runSteps_iff_multiStep (prog : Program) (k : Nat) (st st' : MachineState)
    (tr : LeakageTrace) :
    runSteps prog k st = (st', tr) ↔ MultiStep prog k st tr st' := by
  induction k generalizing st st' tr with
  | zero =>
    constructor
    · intro h; simp only [runSteps, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact MultiStep.zero st
    · intro h; cases h; rfl
  | succ k ih =>
    constructor
    · intro h; simp only [runSteps] at h
      cases hStep : step prog st with
      | none =>
        simp only [hStep, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact MultiStep.stuck hStep
      | some p =>
        rcases p with ⟨st1, obs⟩; simp only [hStep] at h
        cases hRec : runSteps prog k st1 with
        | mk stF trF =>
          simp only [hRec, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact MultiStep.step ((step_iff_smallStep prog st st1 obs).mp hStep)
            ((ih st1 stF trF).mp hRec)
    · intro h
      cases h with
      | stuck hNone => simp [runSteps, hNone]
      | step hS hRest =>
        simp [runSteps, (step_iff_smallStep prog st _ _).mpr hS, (ih _ st' _).mpr hRest]
theorem multiStep_deterministic {prog : Program} {k : Nat} {st st1 st2 : MachineState}
    {tr1 tr2 : LeakageTrace}
    (h1 : MultiStep prog k st tr1 st1) (h2 : MultiStep prog k st tr2 st2) :
    st1 = st2 ∧ tr1 = tr2 := by
  rw [← runSteps_iff_multiStep] at h1 h2; rw [h1] at h2; exact Prod.mk.inj h2
theorem runSteps_halted_stable (prog : Program) (k : Nat) (st : MachineState)
    (hHalted : st.halted = true) :
    runSteps prog k st = (st, LeakageTrace.empty) := by
  cases k with | zero => rfl | succ _ => simp [runSteps, halted_no_step hHalted]
theorem pcTrace_length_le_fuel (prog : Program) (k : Nat) (st : MachineState) :
    (runSteps prog k st).2.pcTrace.length ≤ k := by
  induction k generalizing st with
  | zero => simp [runSteps, LeakageTrace.empty]
  | succ k ih =>
    simp only [runSteps]
    cases hStep : step prog st with
    | none => simp [LeakageTrace.empty]
    | some p =>
      rcases p with ⟨st', obs⟩; have hIh := ih st'
      cases hObs : obs.memAddr <;>
        simp only [LeakageTrace.consObs, LeakageTrace.append, LeakageTrace.ofStepObs, hObs,
          List.singleton_append, List.length_cons] <;> omega
theorem memAddrTrace_length_le_pcTrace (prog : Program) (k : Nat) (st : MachineState) :
    (runSteps prog k st).2.memAddrTrace.length ≤ (runSteps prog k st).2.pcTrace.length := by
  induction k generalizing st with
  | zero => simp [runSteps, LeakageTrace.empty]
  | succ k ih =>
    simp only [runSteps]
    cases hStep : step prog st with
    | none => simp [LeakageTrace.empty]
    | some p =>
      rcases p with ⟨st', obs⟩; have hIh := ih st'
      cases hObs : obs.memAddr with
      | none =>
        simp only [LeakageTrace.consObs, LeakageTrace.append, LeakageTrace.ofStepObs, hObs,
          List.nil_append, List.singleton_append, List.length_cons]; omega
      | some a =>
        simp only [LeakageTrace.consObs, LeakageTrace.append, LeakageTrace.ofStepObs, hObs,
          List.singleton_append, List.length_cons]; omega
theorem runSteps_add (prog : Program) (m n : Nat) (st : MachineState) :
    let (st1, tr1) := runSteps prog m st
    let (st2, tr2) := runSteps prog n st1
    runSteps prog (m + n) st = (st2, LeakageTrace.append tr1 tr2) := by
  induction m generalizing st with
  | zero => simp only [Nat.zero_add, runSteps, LeakageTrace.append, LeakageTrace.empty, List.nil_append]
  | succ m ih =>
    simp only [Nat.succ_add, runSteps]
    cases hStep : step prog st with
    | none =>
      simp only [LeakageTrace.append, LeakageTrace.empty, List.nil_append]
      cases n with | zero => rfl | succ _ => simp [runSteps, hStep, LeakageTrace.empty]
    | some p =>
      rcases p with ⟨st', obs⟩; have hIh := ih st'
      cases hM : runSteps prog m st' with
      | mk st1 tr1 =>
        simp only [hM] at hIh
        cases hN : runSteps prog n st1 with
        | mk st2 tr2 =>
          simp only [hN] at hIh
          simp only [hM, hN, hIh, LeakageTrace.consObs, LeakageTrace.append_assoc]
def IsAcyclicProgram (prog : Program) : Prop :=
  ∀ (pc : PC) (instr : Instr), prog[pc]? = some instr →
    match instr with | .jmp target => pc < target | .brIf _ tPC ePC => pc < tPC ∧ pc < ePC | _ => True
private theorem sub_lt_step {len a b d : Nat} (hle : len - a ≤ d + 1) (hab : a < b) :
    len - b ≤ d := by omega
/-- Termination: every acyclic Stage1 program reaches a terminal state within `d + 1` steps. -/
theorem acyclic_terminates {prog : Program} (hAcyc : IsAcyclicProgram prog) :
    ∀ (d : Nat) (st : MachineState), prog.length - st.pc ≤ d →
      let stF := (runSteps prog (d + 1) st).1
      stF.halted = true ∨ prog.length ≤ stF.pc := by
  intro d; induction d with
  | zero =>
    intro st hle
    by_cases hH : st.halted = true
    · rw [runSteps_halted_stable prog 1 st hH]; exact Or.inl hH
    · have hGe : prog.length ≤ st.pc := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hle)
      have hNone : step prog st = none := by simp [step, hH, List.getElem?_eq_none hGe]
      simp [runSteps, hNone]; exact Or.inr hGe
  | succ d ih =>
    intro st hle
    by_cases hH : st.halted = true
    · rw [runSteps_halted_stable prog (d + 2) st hH]; exact Or.inl hH
    · by_cases hLt : st.pc < prog.length
      · have hFetch : prog[st.pc]? = some prog[st.pc] := List.getElem?_eq_getElem hLt
        have hStep : step prog st = some (execInstr st prog[st.pc]) := by
          simp [step, Bool.eq_false_iff.mpr hH, hFetch]
        have hProp := hAcyc st.pc prog[st.pc] hFetch
        have hUnfold : (runSteps prog (d + 2) st).1 =
            (runSteps prog (d + 1) (execInstr st prog[st.pc]).1).1 := by simp [runSteps, hStep]
        rw [hUnfold]
        cases hI : prog[st.pc] with
        | halt retReg => rw [runSteps_halted_stable prog (d + 1) _ rfl]; exact Or.inl rfl
        | jmp target =>
          have hTgt : st.pc < target := by simpa [hI] using hProp
          exact ih _ (by simpa [execInstr] using sub_lt_step hle hTgt)
        | brIf cond tPC ePC =>
          have hBr : st.pc < tPC ∧ st.pc < ePC := by simpa [hI] using hProp
          apply ih _
          by_cases hc : (st.regs cond != 0) = true
          · simpa [execInstr, hc] using sub_lt_step hle hBr.1
          · simpa [execInstr, hc] using sub_lt_step hle hBr.2
        | const _ _ | mov _ _ | ctAlu _ _ _ _ | ctSelect _ _ _ _
        | shift _ _ _ _ | divMod _ _ _ _ | load _ _ _ | store _ _ _ =>
          exact ih _ (by simpa [execInstr] using sub_lt_step hle (Nat.lt_succ_self st.pc))
      · have hGe : prog.length ≤ st.pc := Nat.le_of_not_lt hLt
        have hNone : step prog st = none := by simp [step, hH, List.getElem?_eq_none hGe]
        simp [runSteps, hNone]; exact Or.inr hGe

/-! ============================================================================
    Part 4: Stage1 `@cryptosafe` Validator (Declarative & Executable)
    ============================================================================ -/
def instrRegsValid (numRegs : Nat) : Instr → Bool
  | .const dst _        => dst < numRegs
  | .mov dst src        => dst < numRegs && src < numRegs
  | .ctAlu dst _ l r    => dst < numRegs && l < numRegs && r < numRegs
  | .ctSelect dst c t f => dst < numRegs && c < numRegs && t < numRegs && f < numRegs
  | .shift dst _ v a    => dst < numRegs && v < numRegs && a < numRegs
  | .divMod dst _ n d   => dst < numRegs && n < numRegs && d < numRegs
  | .load dst a _       => dst < numRegs && a < numRegs
  | .store a v _        => a < numRegs && v < numRegs
  | .jmp _              => true
  | .brIf c _ _         => c < numRegs
  | .halt r             => r < numRegs
/-- Abstract `@cryptosafe` transfer function rejecting secret branches, addresses,
    shift amounts, and division/modulo operands. -/
def checkInstr {n : Nat} (s : SecState n) (instr : Instr) : Option (SecState n) :=
  if !instrRegsValid n instr then none
  else match instr with
    | .const dst _ => some (s.setReg dst .pub)
    | .mov dst src => some (s.setReg dst (s.regSec src))
    | .ctAlu dst _ lhs rhs => some (s.setReg dst (SecLevel.join (s.regSec lhs) (s.regSec rhs)))
    | .ctSelect dst cond tReg fReg =>
      some (s.setReg dst (SecLevel.join (s.regSec cond)
        (SecLevel.join (s.regSec tReg) (s.regSec fReg))))
    | .shift dst _ val amt =>
      if s.regSec amt == .pub then some (s.setReg dst (s.regSec val)) else none
    | .divMod dst _ num den =>
      if s.regSec num == .pub && s.regSec den == .pub then some (s.setReg dst .pub) else none
    | .load dst addrReg _ =>
      if s.regSec addrReg == .pub then some (s.setReg dst s.memSec) else none
    | .store addrReg valReg _ =>
      if s.regSec addrReg == .pub then some (s.taintMem (s.regSec valReg)) else none
    | .jmp _ => some s
    | .brIf cond _ _ => if s.regSec cond == .pub then some s else none
    | .halt _ => some s
def succPCs (pc : PC) : Instr → List PC
  | .jmp target => [target] | .brIf _ tPC ePC => [tPC, ePC]
  | .halt _     => []       | _               => [pc + 1]
def CryptosafeAccepted {n : Nat} (prog : Program) (inv : PC → SecState n) : Prop :=
  ∀ (pc : PC) (instr : Instr), prog[pc]? = some instr →
    ∃ post, checkInstr (inv pc) instr = some post ∧
      ∀ q, q ∈ succPCs pc instr → SecState.Le post (inv q)
def checkPCBool {n : Nat} (inv : PC → SecState n) (pc : PC) (instr : Instr) : Bool :=
  match checkInstr (inv pc) instr with
  | none => false | some post => (succPCs pc instr).all (fun q => SecState.leBool post (inv q))
def cryptosafeCheckAux {n : Nat} (prog : Program) (inv : PC → SecState n) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (match prog[k]? with | none => true | some instr => checkPCBool inv k instr) &&
    cryptosafeCheckAux prog inv k
def cryptosafeCheckBool {n : Nat} (prog : Program) (inv : PC → SecState n) : Bool :=
  cryptosafeCheckAux prog inv prog.length
theorem checkPCBool_true_iff {n : Nat} (inv : PC → SecState n) (pc : PC) (instr : Instr) :
    checkPCBool inv pc instr = true ↔
      ∃ post, checkInstr (inv pc) instr = some post ∧
        ∀ q, q ∈ succPCs pc instr → SecState.Le post (inv q) := by
  unfold checkPCBool
  cases checkInstr (inv pc) instr with
  | none => simp
  | some post =>
    simp only [List.all_eq_true, SecState.leBool_true_iff, Option.some.injEq, exists_eq_left']
theorem cryptosafeCheckAux_true_iff {n : Nat} (prog : Program) (inv : PC → SecState n) (k : Nat) :
    cryptosafeCheckAux prog inv k = true ↔
      ∀ (pc : PC) (instr : Instr), pc < k → prog[pc]? = some instr →
        ∃ post, checkInstr (inv pc) instr = some post ∧
          ∀ q, q ∈ succPCs pc instr → SecState.Le post (inv q) := by
  induction k with
  | zero => simp [cryptosafeCheckAux]
  | succ k ih =>
    simp only [cryptosafeCheckAux, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hCur, hPrev⟩ pc instr hlt hFetch
      by_cases heq : pc = k
      · subst heq; rw [hFetch] at hCur; exact (checkPCBool_true_iff inv pc instr).mp hCur
      · exact hPrev pc instr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) heq) hFetch
    · intro hall
      refine ⟨?_, fun pc instr hlt hFetch =>
        hall pc instr (Nat.lt_trans hlt (Nat.lt_succ_self k)) hFetch⟩
      cases hFetch : prog[k]? with
      | none => rfl
      | some instr =>
        exact (checkPCBool_true_iff inv k instr).mpr (hall k instr (Nat.lt_succ_self k) hFetch)
/-- Soundness and completeness: `cryptosafeCheckBool` decides `CryptosafeAccepted`. -/
theorem cryptosafeCheckBool_iff_accepted {n : Nat} (prog : Program) (inv : PC → SecState n) :
    cryptosafeCheckBool prog inv = true ↔ CryptosafeAccepted prog inv := by
  unfold cryptosafeCheckBool CryptosafeAccepted
  rw [cryptosafeCheckAux_true_iff]
  constructor
  · intro h pc instr hFetch
    cases Nat.lt_or_ge pc prog.length with
    | inl hlt => exact h pc instr hlt hFetch
    | inr hGe => rw [List.getElem?_eq_none hGe] at hFetch; cases hFetch
  · intro h pc instr _ hFetch; exact h pc instr hFetch

/-! ============================================================================
    Part 5: Single-Step Preservation and Multi-Step Non-Interference
    ============================================================================ -/
private theorem checkInstr_valid {n : Nat} {s post : SecState n} {instr : Instr}
    (h : checkInstr s instr = some post) : instrRegsValid n instr = true := by
  unfold checkInstr at h
  cases hV : instrRegsValid n instr with | false => simp [hV] at h | true => rfl
theorem lowEquiv_writeReg {n : Nat} {s : SecState n} {st1 st2 : MachineState}
    {dst : Reg} {lvl : SecLevel} {v1 v2 : Word} {pc' : PC}
    (heq : LowEquiv s st1 st2) (hVal : lvl = .pub → v1 = v2) :
    LowEquiv (s.setReg dst lvl)
      { st1.writeReg dst v1 with pc := pc' } { st2.writeReg dst v2 with pc := pc' } := by
  refine ⟨rfl, heq.2.1, ?_, heq.2.2.2⟩
  intro r hr hpub; simp only [SecState.setReg, MachineState.writeReg] at hpub ⊢
  by_cases hEq : r = dst
  · subst hEq; simp only [↓reduceIte] at hpub ⊢; exact hVal hpub
  · simp only [hEq, ↓reduceIte] at hpub ⊢; exact heq.2.2.1 r hr hpub
theorem lowEquiv_writeMem {n : Nat} {s : SecState n} {st1 st2 : MachineState}
    {a : Addr} {lvl : SecLevel} {v1 v2 : Word} {pc' : PC}
    (heq : LowEquiv s st1 st2) (hVal : lvl = .pub → v1 = v2) :
    LowEquiv (s.taintMem lvl)
      { st1.writeMem a v1 with pc := pc' } { st2.writeMem a v2 with pc := pc' } := by
  refine ⟨rfl, heq.2.1, heq.2.2.1, ?_⟩
  intro hmem a'; simp only [SecState.taintMem, SecLevel.join_eq_pub_iff] at hmem
  simp only [MachineState.writeMem]
  by_cases hEq : a' = a
  · subst hEq; simp only [↓reduceIte]; exact hVal hmem.2
  · simp only [hEq, ↓reduceIte]; exact heq.2.2.2 hmem.1 a'
theorem execInstr_pc_mem_succPCs (st : MachineState) (instr : Instr)
    (hNotHalt : ∀ r, instr ≠ .halt r) :
    (execInstr st instr).1.pc ∈ succPCs st.pc instr := by
  cases instr with
  | halt r => exact absurd rfl (hNotHalt r)
  | jmp target => simp [execInstr, succPCs]
  | brIf cond tPC ePC => simp only [execInstr, succPCs, List.mem_cons]; split <;> simp
  | const _ _ | mov _ _ | ctAlu _ _ _ _ | ctSelect _ _ _ _
  | shift _ _ _ _ | divMod _ _ _ _ | load _ _ _ | store _ _ _ => simp [execInstr, succPCs]
/-- Single-instruction preservation and observation equality:
    any `@cryptosafe`-checked instruction preserves `LowEquiv` and emits identical
    `(pc, memAddr)` observations on low-equivalent states. -/
theorem execInstr_lowEquiv_preservation {n : Nat} {s post : SecState n}
    {instr : Instr} {st1 st2 : MachineState}
    (hCheck : checkInstr s instr = some post) (heq : LowEquiv s st1 st2) :
    (execInstr st1 instr).2 = (execInstr st2 instr).2 ∧
    LowEquiv post (execInstr st1 instr).1 (execInstr st2 instr).1 := by
  have hV := checkInstr_valid hCheck
  unfold checkInstr at hCheck
  simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCheck
  cases instr with
  | const dst imm =>
    simp only [Option.some.injEq] at hCheck; subst hCheck
    refine ⟨by simp [execInstr, heq.1], ?_⟩
    simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq (fun _ => rfl)
  | mov dst src =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV
    simp only [Option.some.injEq] at hCheck; subst hCheck
    refine ⟨by simp [execInstr, heq.1], ?_⟩
    simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq
      (fun hp => heq.2.2.1 src hV.2 hp)
  | ctAlu dst op lhs rhs =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV
    simp only [Option.some.injEq] at hCheck; subst hCheck
    refine ⟨by simp [execInstr, heq.1], ?_⟩
    simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq (fun hp => by
      rw [SecLevel.join_eq_pub_iff] at hp
      rw [heq.2.2.1 lhs hV.1.2 hp.1, heq.2.2.1 rhs hV.2 hp.2])
  | ctSelect dst cond tReg fReg =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV
    simp only [Option.some.injEq] at hCheck; subst hCheck
    refine ⟨by simp [execInstr, heq.1], ?_⟩
    simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq (fun hp => by
      rw [SecLevel.join_eq_pub_iff, SecLevel.join_eq_pub_iff] at hp
      rw [heq.2.2.1 cond hV.1.1.2 hp.1, heq.2.2.1 tReg hV.1.2 hp.2.1, heq.2.2.1 fReg hV.2 hp.2.2])
  | shift dst isLeft val amt =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV; dsimp only at hCheck
    split at hCheck
    · next hAmtPub =>
      simp only [beq_iff_eq] at hAmtPub; simp only [Option.some.injEq] at hCheck; subst hCheck
      have hAmtEq := heq.2.2.1 amt hV.2 hAmtPub
      refine ⟨by simp [execInstr, heq.1], ?_⟩
      simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq
        (fun hp => by rw [heq.2.2.1 val hV.1.2 hp, hAmtEq])
    · cases hCheck
  | divMod dst isMod num den =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV; dsimp only at hCheck
    split at hCheck
    · next hBoth =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hBoth
      simp only [Option.some.injEq] at hCheck; subst hCheck
      refine ⟨by simp [execInstr, heq.1], ?_⟩
      simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq
        (fun _ => by rw [heq.2.2.1 num hV.1.2 hBoth.1, heq.2.2.1 den hV.2 hBoth.2])
    · cases hCheck
  | load dst addrReg offset =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV; dsimp only at hCheck
    split at hCheck
    · next hAddrPub =>
      simp only [beq_iff_eq] at hAddrPub; simp only [Option.some.injEq] at hCheck; subst hCheck
      have hAddrEq := heq.2.2.1 addrReg hV.2 hAddrPub
      refine ⟨by simp [execInstr, heq.1, hAddrEq], ?_⟩
      simpa [execInstr, heq.1] using lowEquiv_writeReg (pc' := st2.pc + 1) heq
        (fun hm => by rw [hAddrEq]; exact heq.2.2.2 hm _)
    · cases hCheck
  | store addrReg valReg offset =>
    simp only [instrRegsValid, Bool.and_eq_true, decide_eq_true_eq] at hV; dsimp only at hCheck
    split at hCheck
    · next hAddrPub =>
      simp only [beq_iff_eq] at hAddrPub; simp only [Option.some.injEq] at hCheck; subst hCheck
      have hAddrEq := heq.2.2.1 addrReg hV.1 hAddrPub
      refine ⟨by simp [execInstr, heq.1, hAddrEq], ?_⟩
      simpa [execInstr, heq.1, hAddrEq] using
        lowEquiv_writeMem (a := (st2.regs addrReg).toNat + offset) (pc' := st2.pc + 1) heq
          (fun hp => heq.2.2.1 valReg hV.2 hp)
    · cases hCheck
  | jmp target =>
    simp only [Option.some.injEq] at hCheck; subst hCheck
    exact ⟨by simp [execInstr, heq.1], ⟨rfl, heq.2.1, heq.2.2.1, heq.2.2.2⟩⟩
  | brIf cond thenPC elsePC =>
    simp only [instrRegsValid, decide_eq_true_eq] at hV; dsimp only at hCheck
    split at hCheck
    · next hCondPub =>
      simp only [beq_iff_eq] at hCondPub; simp only [Option.some.injEq] at hCheck; subst hCheck
      exact ⟨by simp [execInstr, heq.1],
             ⟨by simp [execInstr, heq.2.2.1 cond hV hCondPub], heq.2.1, heq.2.2.1, heq.2.2.2⟩⟩
    · cases hCheck
  | halt retReg =>
    simp only [Option.some.injEq] at hCheck; subst hCheck
    exact ⟨by simp [execInstr, heq.1], ⟨heq.1, rfl, heq.2.2.1, heq.2.2.2⟩⟩
/-- Single-step lockstep non-interference for a `@cryptosafe`-accepted program. -/
theorem single_step_noninterference {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hAcc : CryptosafeAccepted prog inv) {st1 st2 : MachineState}
    (heq : LowEquiv (inv st1.pc) st1 st2) :
    (step prog st1 = none ∧ step prog st2 = none) ∨
    (∃ st1' st2' obs,
      step prog st1 = some (st1', obs) ∧ step prog st2 = some (st2', obs) ∧
      LowEquiv (inv st1'.pc) st1' st2') := by
  by_cases hH : st1.halted = true
  · exact Or.inl ⟨halted_no_step hH, halted_no_step (heq.2.1.symm.trans hH)⟩
  · have hHf1 : st1.halted = false := Bool.eq_false_iff.mpr hH
    have hHf2 : st2.halted = false := heq.2.1.symm.trans hHf1
    cases hFetch : prog[st1.pc]? with
    | none =>
      have hFetch2 : prog[st2.pc]? = none := by rw [← heq.1]; exact hFetch
      exact Or.inl ⟨by simp [step, hHf1, hFetch], by simp [step, hHf2, hFetch2]⟩
    | some instr =>
      have hFetch2 : prog[st2.pc]? = some instr := by rw [← heq.1]; exact hFetch
      rcases hAcc st1.pc instr hFetch with ⟨post, hCheck, hSucc⟩
      rcases execInstr_lowEquiv_preservation hCheck heq with ⟨hObsEq, hPostEq⟩
      right
      refine ⟨(execInstr st1 instr).1, (execInstr st2 instr).1, (execInstr st1 instr).2,
        by simp [step, hHf1, hFetch], by simp [step, hHf2, hFetch2, hObsEq], ?_⟩
      cases instr with
      | halt r =>
        have hV := checkInstr_valid hCheck
        simp only [checkInstr, hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hCheck
        subst hCheck; simpa [execInstr] using hPostEq
      | const _ _ | mov _ _ | ctAlu _ _ _ _ | ctSelect _ _ _ _
      | shift _ _ _ _ | divMod _ _ _ _ | load _ _ _ | store _ _ _
      | jmp _ | brIf _ _ _ =>
        exact lowEquiv_mono (hSucc _ (execInstr_pc_mem_succPCs st1 _ (by intro r h; cases h))) hPostEq
/-- Main Theorem: Multi-step Observational Non-Interference for `@cryptosafe`. -/
theorem cryptosafe_noninterference_runSteps {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hAcc : CryptosafeAccepted prog inv) (k : Nat) :
    ∀ {st1 st2 : MachineState}, LowEquiv (inv st1.pc) st1 st2 →
      (runSteps prog k st1).2 = (runSteps prog k st2).2 ∧
      LowEquiv (inv (runSteps prog k st1).1.pc) (runSteps prog k st1).1 (runSteps prog k st2).1 := by
  induction k with
  | zero => intro _ _ heq; exact ⟨rfl, heq⟩
  | succ k ih =>
    intro st1 st2 heq
    rcases single_step_noninterference hAcc heq with
      ⟨hNone1, hNone2⟩ | ⟨st1', st2', obs, hS1, hS2, hNextEq⟩
    · simp [runSteps, hNone1, hNone2, heq]
    · simp only [runSteps, hS1, hS2]
      rcases ih hNextEq with ⟨hTrEq, hFinEq⟩
      exact ⟨by simp [hTrEq], hFinEq⟩
/-- Dedicated Corollary: PC Trace Independence. -/
theorem cryptosafe_pc_trace_independence {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hAcc : CryptosafeAccepted prog inv) (k : Nat) {st1 st2 : MachineState}
    (heq : LowEquiv (inv st1.pc) st1 st2) :
    (runSteps prog k st1).2.pcTrace = (runSteps prog k st2).2.pcTrace :=
  congrArg LeakageTrace.pcTrace (cryptosafe_noninterference_runSteps hAcc k heq).1
/-- Dedicated Corollary: Memory Address Trace Independence. -/
theorem cryptosafe_mem_addr_trace_independence {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hAcc : CryptosafeAccepted prog inv) (k : Nat) {st1 st2 : MachineState}
    (heq : LowEquiv (inv st1.pc) st1 st2) :
    (runSteps prog k st1).2.memAddrTrace = (runSteps prog k st2).2.memAddrTrace :=
  congrArg LeakageTrace.memAddrTrace (cryptosafe_noninterference_runSteps hAcc k heq).1
/-- Relational `MultiStep` Non-Interference Theorem. -/
theorem cryptosafe_noninterference_multiStep {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hAcc : CryptosafeAccepted prog inv) {k : Nat}
    {st1 st2 st1' st2' : MachineState} {tr1 tr2 : LeakageTrace}
    (heq : LowEquiv (inv st1.pc) st1 st2)
    (hRun1 : MultiStep prog k st1 tr1 st1') (hRun2 : MultiStep prog k st2 tr2 st2') :
    tr1 = tr2 ∧ tr1.pcTrace = tr2.pcTrace ∧ tr1.memAddrTrace = tr2.memAddrTrace ∧
    LowEquiv (inv st1'.pc) st1' st2' := by
  have h1 := (runSteps_iff_multiStep prog k st1 st1' tr1).mpr hRun1
  have h2 := (runSteps_iff_multiStep prog k st2 st2' tr2).mpr hRun2
  have hNI := cryptosafe_noninterference_runSteps hAcc k heq
  rw [h1, h2] at hNI
  exact ⟨hNI.1, congrArg LeakageTrace.pcTrace hNI.1, congrArg LeakageTrace.memAddrTrace hNI.1, hNI.2⟩
/-- End-to-End Executable Soundness for `cryptosafeCheckBool`. -/
theorem cryptosafeCheckBool_sound {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hBool : cryptosafeCheckBool prog inv = true) (k : Nat)
    {st1 st2 : MachineState} (heq : LowEquiv (inv st1.pc) st1 st2) :
    (runSteps prog k st1).2.pcTrace = (runSteps prog k st2).2.pcTrace ∧
    (runSteps prog k st1).2.memAddrTrace = (runSteps prog k st2).2.memAddrTrace := by
  have hAcc := (cryptosafeCheckBool_iff_accepted prog inv).mp hBool
  exact ⟨cryptosafe_pc_trace_independence hAcc k heq,
         cryptosafe_mem_addr_trace_independence hAcc k heq⟩
/-- Public-output non-interference on `halt retReg` when `retReg` is `#public`. -/
theorem cryptosafe_public_output_noninterference {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hAcc : CryptosafeAccepted prog inv) (k : Nat) {st1 st2 : MachineState}
    (heq : LowEquiv (inv st1.pc) st1 st2) {retReg : Reg} (hRetLt : retReg < n)
    (hRetPub : (inv (runSteps prog k st1).1.pc).regSec retReg = .pub) :
    (execInstr (runSteps prog k st1).1 (.halt retReg)).1.retVal =
    (execInstr (runSteps prog k st2).1 (.halt retReg)).1.retVal :=
  (cryptosafe_noninterference_runSteps hAcc k heq).2.2.2.1 retReg hRetLt hRetPub
def mkInitState {n : Nat} (inv0 : SecState n)
    (pubRegs secRegs : Reg → Word) (pubMem secMem : Addr → Word) : MachineState :=
  { pc := 0, regs := fun r => if inv0.regSec r == .pub then pubRegs r else secRegs r
    mem := fun a => if inv0.memSec == .pub then pubMem a else secMem a
    halted := false, retVal := 0 }
theorem mkInitState_lowEquiv {n : Nat} (inv0 : SecState n)
    (pubRegs secRegs1 secRegs2 : Reg → Word) (pubMem secMem1 secMem2 : Addr → Word) :
    LowEquiv inv0
      (mkInitState inv0 pubRegs secRegs1 pubMem secMem1)
      (mkInitState inv0 pubRegs secRegs2 pubMem secMem2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro r _ hpub; simp [mkInitState, hpub]
  · intro hmem a; simp [mkInitState, hmem]
/-- Secret-Input Independence Corollary: varying only `#secret` inputs yields
    bit-identical PC and memory-address leakage traces for any `@cryptosafe` program. -/
theorem cryptosafe_secret_input_independence {n : Nat} {prog : Program} {inv : PC → SecState n}
    (hBool : cryptosafeCheckBool prog inv = true) (k : Nat)
    (pubRegs secRegs1 secRegs2 : Reg → Word) (pubMem secMem1 secMem2 : Addr → Word) :
    let st1 := mkInitState (inv 0) pubRegs secRegs1 pubMem secMem1
    let st2 := mkInitState (inv 0) pubRegs secRegs2 pubMem secMem2
    (runSteps prog k st1).2.pcTrace = (runSteps prog k st2).2.pcTrace ∧
    (runSteps prog k st1).2.memAddrTrace = (runSteps prog k st2).2.memAddrTrace :=
  cryptosafeCheckBool_sound hBool k
    (mkInitState_lowEquiv (inv 0) pubRegs secRegs1 secRegs2 pubMem secMem1 secMem2)

/-! ============================================================================
    Part 6: Constructive Positive Witness & Fail-Closed Negative Counterexamples
    ============================================================================ -/
def mkSec4 (r0 r1 r2 r3 m : SecLevel) : SecState 4 :=
  ⟨fun r => match r with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => .pub, m⟩
/-- Positive Witness: Constant-time masked load/select/store program (`@cryptosafe`). -/
def ctPositiveProg : Program :=
  [ .load 3 0 0, .ctAlu 3 .xor 3 1, .ctSelect 3 2 3 1, .store 0 3 1, .halt 3 ]
def ctPositiveInv : PC → SecState 4
  | 0 => mkSec4 .pub .sec .sec .pub .pub | 1 => mkSec4 .pub .sec .sec .pub .pub
  | 2 => mkSec4 .pub .sec .sec .sec .pub | 3 => mkSec4 .pub .sec .sec .sec .pub
  | _ => mkSec4 .pub .sec .sec .sec .sec
theorem ctPositiveProg_accepted :
    cryptosafeCheckBool ctPositiveProg ctPositiveInv = true := by decide
theorem ctPositiveProg_trace_independent (k : Nat)
    (pubRegs secRegs1 secRegs2 : Reg → Word) (pubMem secMem1 secMem2 : Addr → Word) :
    let st1 := mkInitState (ctPositiveInv 0) pubRegs secRegs1 pubMem secMem1
    let st2 := mkInitState (ctPositiveInv 0) pubRegs secRegs2 pubMem secMem2
    (runSteps ctPositiveProg k st1).2.pcTrace = (runSteps ctPositiveProg k st2).2.pcTrace ∧
    (runSteps ctPositiveProg k st1).2.memAddrTrace = (runSteps ctPositiveProg k st2).2.memAddrTrace :=
  cryptosafe_secret_input_independence ctPositiveProg_accepted k
    pubRegs secRegs1 secRegs2 pubMem secMem1 secMem2
/-- Negative Control 1 (Secret Branch PC Leak). -/
def negSecretBranchProg : Program := [ .brIf 1 1 2, .halt 0, .halt 0 ]
theorem negSecretBranch_rejected (inv : PC → SecState 4) (hSec : (inv 0).regSec 1 = .sec) :
    cryptosafeCheckBool negSecretBranchProg inv = false := by
  cases hB : cryptosafeCheckBool negSecretBranchProg inv with | false => rfl | true =>
    rcases (cryptosafeCheckBool_iff_accepted _ _).mp hB 0 (.brIf 1 1 2) rfl with ⟨_, hChk, _⟩
    simp [checkInstr, instrRegsValid, hSec] at hChk
theorem negSecretBranch_pc_trace_diverges :
    let st1 : MachineState := ⟨0, fun r => if r = 1 then 1 else 0, fun _ => 0, false, 0⟩
    let st2 : MachineState := ⟨0, fun _ => 0, fun _ => 0, false, 0⟩
    (runSteps negSecretBranchProg 2 st1).2.pcTrace ≠
    (runSteps negSecretBranchProg 2 st2).2.pcTrace := by decide
/-- Negative Control 2 (Secret Memory Address Leak). -/
def negSecretMemAddrProg : Program := [ .load 0 1 0, .halt 0 ]
theorem negSecretMemAddr_rejected (inv : PC → SecState 4) (hSec : (inv 0).regSec 1 = .sec) :
    cryptosafeCheckBool negSecretMemAddrProg inv = false := by
  cases hB : cryptosafeCheckBool negSecretMemAddrProg inv with | false => rfl | true =>
    rcases (cryptosafeCheckBool_iff_accepted _ _).mp hB 0 (.load 0 1 0) rfl with ⟨_, hChk, _⟩
    simp [checkInstr, instrRegsValid, hSec] at hChk
theorem negSecretMemAddr_trace_diverges :
    let st1 : MachineState := ⟨0, fun r => if r = 1 then 16 else 0, fun _ => 0, false, 0⟩
    let st2 : MachineState := ⟨0, fun r => if r = 1 then 64 else 0, fun _ => 0, false, 0⟩
    (runSteps negSecretMemAddrProg 2 st1).2.memAddrTrace ≠
    (runSteps negSecretMemAddrProg 2 st2).2.memAddrTrace := by decide
/-- Negative Control 3 (Indirect Secret-Through-Memory Address Leak). -/
def negIndirectMemLeakProg : Program := [ .store 0 1 0, .load 2 0 0, .load 3 2 0, .halt 3 ]
theorem negIndirectMemLeak_rejected (inv : PC → SecState 4) (hSec : (inv 0).regSec 1 = .sec) :
    cryptosafeCheckBool negIndirectMemLeakProg inv = false := by
  cases hB : cryptosafeCheckBool negIndirectMemLeakProg inv with
  | false => rfl
  | true =>
    have hAcc := (cryptosafeCheckBool_iff_accepted negIndirectMemLeakProg inv).mp hB
    rcases hAcc 0 (.store 0 1 0) rfl with ⟨post0, hChk0, hSucc0⟩
    simp [checkInstr, instrRegsValid] at hChk0; rcases hChk0 with ⟨_, hPost0⟩; subst hPost0
    have hMem1 : (inv 1).memSec = .sec := by
      have hm := (hSucc0 1 (by simp [succPCs])).2; simp only [SecState.taintMem, hSec] at hm
      cases hM0 : (inv 0).memSec <;> cases hM1 : (inv 1).memSec <;>
        simp [hM0, hM1, SecLevel.join, SecLevel.le] at hm ⊢
    rcases hAcc 1 (.load 2 0 0) rfl with ⟨post1, hChk1, hSucc1⟩
    simp [checkInstr, instrRegsValid] at hChk1; rcases hChk1 with ⟨_, hPost1⟩; subst hPost1
    have hR2 : (inv 2).regSec 2 = .sec := by
      have hr := (hSucc1 2 (by simp [succPCs])).1 2 (by omega)
      simp only [SecState.setReg, ↓reduceIte, hMem1] at hr
      cases h2 : (inv 2).regSec 2 <;> simp [h2, SecLevel.le] at hr ⊢
    rcases hAcc 2 (.load 3 2 0) rfl with ⟨_, hChk2, _⟩
    simp [checkInstr, instrRegsValid, hR2] at hChk2
theorem negIndirectMemLeak_trace_diverges :
    let st1 : MachineState := ⟨0, fun r => if r = 1 then 8 else 0, fun _ => 0, false, 0⟩
    let st2 : MachineState := ⟨0, fun r => if r = 1 then 32 else 0, fun _ => 0, false, 0⟩
    (runSteps negIndirectMemLeakProg 4 st1).2.memAddrTrace ≠
    (runSteps negIndirectMemLeakProg 4 st2).2.memAddrTrace := by decide
/-- Negative Control 4 (Variable-Time Division & Secret Shift Rejection). -/
def negSecretDivProg : Program := [ .divMod 2 false 0 1, .halt 2 ]
def negSecretShiftProg : Program := [ .shift 2 true 0 1, .halt 2 ]
theorem negSecretDiv_rejected (inv : PC → SecState 4) (hSec : (inv 0).regSec 1 = .sec) :
    cryptosafeCheckBool negSecretDivProg inv = false := by
  cases hB : cryptosafeCheckBool negSecretDivProg inv with | false => rfl | true =>
    rcases (cryptosafeCheckBool_iff_accepted _ _).mp hB 0 (.divMod 2 false 0 1) rfl with ⟨_, hChk, _⟩
    simp [checkInstr, instrRegsValid, hSec] at hChk
theorem negSecretShift_rejected (inv : PC → SecState 4) (hSec : (inv 0).regSec 1 = .sec) :
    cryptosafeCheckBool negSecretShiftProg inv = false := by
  cases hB : cryptosafeCheckBool negSecretShiftProg inv with | false => rfl | true =>
    rcases (cryptosafeCheckBool_iff_accepted _ _).mp hB 0 (.shift 2 true 0 1) rfl with ⟨_, hChk, _⟩
    simp [checkInstr, instrRegsValid, hSec] at hChk

end ZedVerify.Stage1CryptosafeNonInterferenceSound
