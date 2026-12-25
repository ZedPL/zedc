/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w39_lean_branchless_cmov_nan_sound`):
  x86-64 Branchless `cmp + cmovcc` Diamond If-Conversion & Canonical-NaN `f64` Min/Max Lowering

  Mirrors:
    - `zed/backend/x64_full/x64_branchless_cmov.zed` (`x64_bcmov_op_is_pure`, `X64BranchlessSite`)
    - `zed/backend/x64_full/if_convert.zed` (`X64IfConvSite`, `x64_if_conv_site_ra_safe`)
    - `zed/backend/x64_full/lower_ops_direct.zed` (`direct_lower_fcmp` via `ucomisd`)
    - `zed/selfhost/num/float.zed` (`CANON_F64_NAN_BITS`, `canon_f64_from_bits`)

  Scope:
    1. x86-64 `RFlags`, condition codes (`X64CC`), `cmp`, and `cmovcc` operational semantics.
    2. Semantic equivalence between branching 1-target / 2-target CFG diamonds and speculative
       `cmp + cmovcc` lowering under purity (`isPureArm`) and register non-clobbering guards.
    3. IEEE-754 binary64 canonical-NaN (`0x7ff8000000000000`) and signed-zero (`-0.0` vs `+0.0`)
       branchless `ucomisd + cmovcc` lowering soundness for `fmin` / `fmax`, including exact
       commutativity and universal NaN canonicalization.
    4. Constructive negative-control counterexamples proving soundness failure when guards are
       omitted: trapping null/OOB loads, Perceus RC-mutating `rcDup`/`rcDrop` arms, trapping
       division-by-zero, and raw x86 `minsd`/`maxsd` signed-zero & NaN non-commutativity.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64BranchlessCmovNanSound.lean
-/

namespace ZedVerify.X64BranchlessCmovNanSound

/-! ## Part 1: x86-64 Machine State, `RFlags`, Condition Codes, and `cmp + cmovcc` -/

/-- General-purpose register / SSA value environment. -/
abbrev RegEnv := Nat → Int

/-- Partial byte/word memory map (`none` models an unmapped/null/OOB address that traps). -/
abbrev MemMap := Nat → Option Int

/-- Perceus reference-count heap map (`rc ptr = 0` denotes unallocated/freed; `rc ptr ≥ 1` live). -/
abbrev RcHeap := Nat → Nat

/-- Combined x86-64 abstract machine state for branch vs. branchless lowering. -/
structure MachState where
  regs : RegEnv
  mem  : MemMap
  rc   : RcHeap

/-- Update register `r` to value `v`. -/
def updReg (regs : RegEnv) (r : Nat) (v : Int) : RegEnv :=
  fun k => if k == r then v else regs k

/-- Update memory slot `addr` to `some v`. -/
def updMem (mem : MemMap) (addr : Nat) (v : Int) : MemMap :=
  fun k => if k == addr then some v else mem k

/-- Update reference count at heap pointer `ptr` to `c`. -/
def updRc (rc : RcHeap) (ptr : Nat) (c : Nat) : RcHeap :=
  fun k => if k == ptr then c else rc k

/-- Relevant x86-64 `RFLAGS` bits produced by integer `cmp` or SSE2 `ucomisd`. -/
structure RFlags where
  zf : Bool
  cf : Bool
  pf : Bool
  sf : Bool
  of : Bool
  deriving Repr, DecidableEq

/-- x86-64 condition codes used by `jcc` / `cmovcc` / `setcc`. -/
inductive X64CC where
  | e   -- ZF = 1
  | ne  -- ZF = 0
  | l   -- SF ≠ OF
  | ge  -- SF = OF
  | le  -- ZF = 1 ∨ SF ≠ OF
  | g   -- ZF = 0 ∧ SF = OF
  | b   -- CF = 1
  | ae  -- CF = 0
  | be  -- CF = 1 ∨ ZF = 1
  | a   -- CF = 0 ∧ ZF = 0
  | p   -- PF = 1
  | np  -- PF = 0
  deriving Repr, DecidableEq

/-- Architectural evaluation of x86-64 condition code `cc` on `RFlags`. -/
def evalCC (cc : X64CC) (f : RFlags) : Bool :=
  match cc with
  | .e  => f.zf
  | .ne => !f.zf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)
  | .b  => f.cf
  | .ae => !f.cf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .p  => f.pf
  | .np => !f.pf

/-- Bitwise condition-code inversion (`cc ^ 1` in `zed/backend/x64_full/if_convert.zed`). -/
def invertCC : X64CC → X64CC
  | .e  => .ne
  | .ne => .e
  | .l  => .ge
  | .ge => .l
  | .le => .g
  | .g  => .le
  | .b  => .ae
  | .ae => .b
  | .be => .a
  | .a  => .be
  | .p  => .np
  | .np => .p

/-- Condition-code inversion is exact boolean negation for every `cc` and `RFlags`. -/
theorem evalCC_invertCC (cc : X64CC) (f : RFlags) :
    evalCC (invertCC cc) f = !evalCC cc f := by
  rcases f with ⟨zf, cf, pf, sf, of⟩
  cases cc <;> cases zf <;> cases cf <;> cases pf <;> cases sf <;> cases of <;> rfl

/-- Exact mathematical flags produced by signed/unsigned 64-bit integer `cmp a b`. -/
def cmpIntFlags (a b : Int) : RFlags :=
  { zf := decide (a = b)
    cf := decide (a.toNat < b.toNat)
    pf := false
    sf := decide (a < b)
    of := false }

/-- Architectural `cmovcc`: conditionally moves `src` into `dst` iff `evalCC cc flags = true`. -/
def cmovcc (cc : X64CC) (flags : RFlags) (dst src : Int) : Int :=
  if evalCC cc flags then src else dst

theorem evalCC_cmpInt_e (a b : Int) : evalCC .e (cmpIntFlags a b) = decide (a = b) := rfl
theorem evalCC_cmpInt_ne (a b : Int) : evalCC .ne (cmpIntFlags a b) = decide (a ≠ b) := by
  simp [evalCC, cmpIntFlags]
theorem evalCC_cmpInt_l (a b : Int) : evalCC .l (cmpIntFlags a b) = decide (a < b) := by
  simp [evalCC, cmpIntFlags]
theorem evalCC_cmpInt_ge (a b : Int) : evalCC .ge (cmpIntFlags a b) = decide (a ≥ b) := by
  simp only [evalCC, cmpIntFlags]
  by_cases h : a < b
  · have hge : ¬(a ≥ b) := by omega
    simp [h, hge]
  · have hge : a ≥ b := by omega
    simp [h, hge]
theorem evalCC_cmpInt_le (a b : Int) : evalCC .le (cmpIntFlags a b) = decide (a ≤ b) := by
  simp only [evalCC, cmpIntFlags]
  by_cases heq : a = b
  · subst heq; simp
  · by_cases hlt : a < b
    · have hle : a ≤ b := by omega
      simp [heq, hlt, hle]
    · have hle : ¬(a ≤ b) := by omega
      simp [heq, hlt, hle]
theorem evalCC_cmpInt_g (a b : Int) : evalCC .g (cmpIntFlags a b) = decide (a > b) := by
  simp only [evalCC, cmpIntFlags]
  by_cases heq : a = b
  · subst heq; simp
  · by_cases hlt : a < b
    · have hgt : ¬(a > b) := by omega
      simp [heq, hlt, hgt]
    · have hgt : a > b := by omega
      simp [heq, hlt, hgt]

/-- `cmovcc` with inverted condition swaps its `dst`/`src` selection. -/
theorem cmovcc_invertCC (cc : X64CC) (flags : RFlags) (a b : Int) :
    cmovcc (invertCC cc) flags a b = cmovcc cc flags b a := by
  simp only [cmovcc, evalCC_invertCC]
  cases evalCC cc flags <;> rfl

/-! ## Part 2: Pure Diamond Branches vs. Speculative `cmp + cmovcc` If-Conversion -/

/-- Low-ZIR arm instructions covering pure arithmetic, trapping memory/div ops, and Perceus RC ops. -/
inductive ArmInstr where
  | constI     (dst : Nat) (k : Int)
  | addI       (dst a b : Nat)
  | subI       (dst a b : Nat)
  | mulI       (dst a b : Nat)
  | cmpI       (dst a b : Nat) (cc : X64CC)
  | selI       (dst c t e : Nat)
  | loadMem    (dst addrReg : Nat)
  | storeMem   (addrReg valReg : Nat)
  | sdivTrap   (dst a b : Nat)
  | checkedAdd (dst a b : Nat)
  | rcDup      (ptrReg : Nat)
  | rcDrop     (ptrReg : Nat)
  | trap
  deriving Repr, DecidableEq

/-- Purity guard mirroring `x64_bcmov_op_is_pure` in `zed/backend/x64_full/x64_branchless_cmov.zed`:
    accepts ONLY total, memory-free, RC-free pure scalar instructions; rejects loads, stores,
    trapping division/checked arithmetic, Perceus RC mutations, and traps. -/
def isPureArmInstr : ArmInstr → Bool
  | .constI _ _ | .addI _ _ _ | .subI _ _ _ | .mulI _ _ _
  | .cmpI _ _ _ _ | .selI _ _ _ _ => true
  | .loadMem _ _ | .storeMem _ _ | .sdivTrap _ _ _ | .checkedAdd _ _ _
  | .rcDup _ | .rcDrop _ | .trap => false

/-- An arm body is pure iff every instruction in it satisfies `isPureArmInstr`. -/
def isPureArm (ops : List ArmInstr) : Bool :=
  ops.all isPureArmInstr

/-- Destination register written by an instruction, if any. -/
def instrDef : ArmInstr → Option Nat
  | .constI d _      => some d
  | .addI d _ _      => some d
  | .subI d _ _      => some d
  | .mulI d _ _      => some d
  | .cmpI d _ _ _    => some d
  | .selI d _ _ _    => some d
  | .loadMem d _     => some d
  | .sdivTrap d _ _  => some d
  | .checkedAdd d _ _ => some d
  | .storeMem _ _ | .rcDup _ | .rcDrop _ | .trap => none

/-- Registers read by an instruction. -/
def instrUses : ArmInstr → List Nat
  | .constI _ _      => []
  | .addI _ a b      => [a, b]
  | .subI _ a b      => [a, b]
  | .mulI _ a b      => [a, b]
  | .cmpI _ a b _    => [a, b]
  | .selI _ c t e    => [c, t, e]
  | .loadMem _ a     => [a]
  | .storeMem a v    => [a, v]
  | .sdivTrap _ a b  => [a, b]
  | .checkedAdd _ a b => [a, b]
  | .rcDup p         => [p]
  | .rcDrop p        => [p]
  | .trap            => []

/-- All registers written by an arm. -/
def armDefs : List ArmInstr → List Nat
  | [] => []
  | op :: rest =>
      match instrDef op with
      | some d => d :: armDefs rest
      | none   => armDefs rest

/-- All registers read by an arm. -/
def armUses : List ArmInstr → List Nat
  | [] => []
  | op :: rest => instrUses op ++ armUses rest

/-- Operational semantics for a single instruction (`none` = hardware trap / fault / UAF). -/
def evalInstr (st : MachState) : ArmInstr → Option MachState
  | .constI d k =>
      some { st with regs := updReg st.regs d k }
  | .addI d a b =>
      some { st with regs := updReg st.regs d (st.regs a + st.regs b) }
  | .subI d a b =>
      some { st with regs := updReg st.regs d (st.regs a - st.regs b) }
  | .mulI d a b =>
      some { st with regs := updReg st.regs d (st.regs a * st.regs b) }
  | .cmpI d a b cc =>
      let bval : Int := if evalCC cc (cmpIntFlags (st.regs a) (st.regs b)) then 1 else 0
      some { st with regs := updReg st.regs d bval }
  | .selI d c t e =>
      let v := if st.regs c != 0 then st.regs t else st.regs e
      some { st with regs := updReg st.regs d v }
  | .loadMem d addrReg =>
      let a := st.regs addrReg
      if a ≥ 0 then
        match st.mem a.toNat with
        | some v => some { st with regs := updReg st.regs d v }
        | none   => none
      else
        none
  | .storeMem addrReg valReg =>
      let a := st.regs addrReg
      if a ≥ 0 then
        match st.mem a.toNat with
        | some _ => some { st with mem := updMem st.mem a.toNat (st.regs valReg) }
        | none   => none
      else
        none
  | .sdivTrap d a b =>
      let bv := st.regs b
      let av := st.regs a
      if bv == 0 || (av == -9223372036854775808 && bv == -1) then none
      else some { st with regs := updReg st.regs d (av / bv) }
  | .checkedAdd d a b =>
      let s := st.regs a + st.regs b
      if -9223372036854775808 ≤ s ∧ s ≤ 9223372036854775807 then
        some { st with regs := updReg st.regs d s }
      else
        none
  | .rcDup ptrReg =>
      let p := st.regs ptrReg
      if p ≥ 0 then
        let c := st.rc p.toNat
        if c ≥ 1 then some { st with rc := updRc st.rc p.toNat (c + 1) } else none
      else
        none
  | .rcDrop ptrReg =>
      let p := st.regs ptrReg
      if p ≥ 0 then
        let c := st.rc p.toNat
        if c ≥ 1 then some { st with rc := updRc st.rc p.toNat (c - 1) } else none
      else
        none
  | .trap => none

/-- Sequential evaluation of an instruction list. -/
def evalArm (st : MachState) : List ArmInstr → Option MachState
  | [] => some st
  | op :: rest =>
      match evalInstr st op with
      | none => none
      | some st' => evalArm st' rest

/-- Pure instructions are total (never trap) and leave `mem` and `rc` bit-for-bit identical. -/
theorem pure_instr_total_mem_rc_inv (op : ArmInstr) (hp : isPureArmInstr op = true) (st : MachState) :
    ∃ regs', evalInstr st op = some { regs := regs', mem := st.mem, rc := st.rc } := by
  cases op with
  | constI d k => exact ⟨_, rfl⟩
  | addI d a b => exact ⟨_, rfl⟩
  | subI d a b => exact ⟨_, rfl⟩
  | mulI d a b => exact ⟨_, rfl⟩
  | cmpI d a b cc => exact ⟨_, rfl⟩
  | selI d c t e => exact ⟨_, rfl⟩
  | loadMem _ _ | storeMem _ _ | sdivTrap _ _ _ | checkedAdd _ _ _
  | rcDup _ | rcDrop _ | trap => simp [isPureArmInstr] at hp

/-- Pure arms are total (never trap) and preserve both `mem` and `rc` identically. -/
theorem pure_arm_total_mem_rc_inv (ops : List ArmInstr) (hp : isPureArm ops = true) :
    ∀ st : MachState, ∃ regs', evalArm st ops = some { regs := regs', mem := st.mem, rc := st.rc } := by
  induction ops with
  | nil =>
      intro st
      exact ⟨st.regs, rfl⟩
  | cons op rest ih =>
      intro st
      simp only [isPureArm, List.all_cons, Bool.and_eq_true] at hp
      rcases pure_instr_total_mem_rc_inv op hp.1 st with ⟨regs1, hstep⟩
      simp only [evalArm, hstep]
      exact ih hp.2 { regs := regs1, mem := st.mem, rc := st.rc }

/-- Evaluating a single pure instruction leaves any register distinct from its `instrDef` untouched. -/
theorem evalInstr_preserves_nondef (op : ArmInstr) (hp : isPureArmInstr op = true)
    (st st' : MachState) (he : evalInstr st op = some st')
    (r : Nat) (hnd : instrDef op ≠ some r) :
    st'.regs r = st.regs r := by
  cases op with
  | constI d k =>
      simp only [evalInstr, Option.some.injEq] at he
      subst he
      have hne : (r == d) = false := by
        simp only [instrDef, ne_eq, Option.some.injEq] at hnd
        exact beq_false_of_ne (fun h => hnd h.symm)
      simp [updReg, hne]
  | addI d a b =>
      simp only [evalInstr, Option.some.injEq] at he
      subst he
      have hne : (r == d) = false := by
        simp only [instrDef, ne_eq, Option.some.injEq] at hnd
        exact beq_false_of_ne (fun h => hnd h.symm)
      simp [updReg, hne]
  | subI d a b =>
      simp only [evalInstr, Option.some.injEq] at he
      subst he
      have hne : (r == d) = false := by
        simp only [instrDef, ne_eq, Option.some.injEq] at hnd
        exact beq_false_of_ne (fun h => hnd h.symm)
      simp [updReg, hne]
  | mulI d a b =>
      simp only [evalInstr, Option.some.injEq] at he
      subst he
      have hne : (r == d) = false := by
        simp only [instrDef, ne_eq, Option.some.injEq] at hnd
        exact beq_false_of_ne (fun h => hnd h.symm)
      simp [updReg, hne]
  | cmpI d a b cc =>
      simp only [evalInstr, Option.some.injEq] at he
      subst he
      have hne : (r == d) = false := by
        simp only [instrDef, ne_eq, Option.some.injEq] at hnd
        exact beq_false_of_ne (fun h => hnd h.symm)
      simp [updReg, hne]
  | selI d c t e =>
      simp only [evalInstr, Option.some.injEq] at he
      subst he
      have hne : (r == d) = false := by
        simp only [instrDef, ne_eq, Option.some.injEq] at hnd
        exact beq_false_of_ne (fun h => hnd h.symm)
      simp [updReg, hne]
  | loadMem _ _ | storeMem _ _ | sdivTrap _ _ _ | checkedAdd _ _ _
  | rcDup _ | rcDrop _ | trap => simp [isPureArmInstr] at hp

/-- Evaluating a pure arm leaves any register not in `armDefs ops` completely unchanged. -/
theorem evalArm_preserves_nondef (ops : List ArmInstr) (hp : isPureArm ops = true) :
    ∀ (st st' : MachState), evalArm st ops = some st' →
      ∀ r : Nat, r ∉ armDefs ops → st'.regs r = st.regs r := by
  induction ops with
  | nil =>
      intro st st' he r _
      simp only [evalArm, Option.some.injEq] at he
      rw [he]
  | cons op rest ih =>
      intro st st' he r hnot
      simp only [isPureArm, List.all_cons, Bool.and_eq_true] at hp
      rcases pure_instr_total_mem_rc_inv op hp.1 st with ⟨regs1, hstep⟩
      simp only [evalArm, hstep] at he
      have hnd_op : instrDef op ≠ some r := by
        intro heq
        simp only [armDefs, heq, List.mem_cons] at hnot
        exact hnot (Or.inl trivial)
      have hnd_rest : r ∉ armDefs rest := by
        intro hmem
        apply hnot
        cases hd : instrDef op with
        | none => simp [armDefs, hd, hmem]
        | some d => simp [armDefs, hd, hmem]
      have hr1 : regs1 r = st.regs r :=
        evalInstr_preserves_nondef op hp.1 st { regs := regs1, mem := st.mem, rc := st.rc } hstep r hnd_op
      have hr2 : st'.regs r = regs1 r := ih hp.2 { regs := regs1, mem := st.mem, rc := st.rc } st' he r hnd_rest
      rw [hr2, hr1]

/-- Pure instruction evaluation depends only on the registers in `instrUses op`. -/
theorem evalInstr_congr_uses (op : ArmInstr) (hp : isPureArmInstr op = true)
    (st1 st2 : MachState) (hmem : st1.mem = st2.mem) (hrc : st1.rc = st2.rc)
    (huses : ∀ r, r ∈ instrUses op → st1.regs r = st2.regs r) :
    ∀ st1' st2', evalInstr st1 op = some st1' → evalInstr st2 op = some st2' →
      (∀ r, (r ∈ instrUses op ∨ instrDef op = some r) → st1'.regs r = st2'.regs r) ∧
      (∀ r, instrDef op ≠ some r → st1'.regs r = st1.regs r ∧ st2'.regs r = st2.regs r) ∧
      st1'.mem = st2'.mem ∧ st1'.rc = st2'.rc := by
  intro st1' st2' h1 h2
  have hpres : ∀ r, instrDef op ≠ some r → st1'.regs r = st1.regs r ∧ st2'.regs r = st2.regs r := by
    intro r hnd
    exact ⟨evalInstr_preserves_nondef op hp st1 st1' h1 r hnd,
           evalInstr_preserves_nondef op hp st2 st2' h2 r hnd⟩
  cases op with
  | constI d k =>
      simp only [evalInstr, Option.some.injEq] at h1 h2
      subst h1; subst h2
      refine ⟨?_, hpres, hmem, hrc⟩
      intro r hr
      rcases hr with hu | hd
      · simp [instrUses] at hu
      · simp only [instrDef, Option.some.injEq] at hd; subst hd; simp [updReg]
  | addI d a b =>
      simp only [evalInstr, Option.some.injEq] at h1 h2
      subst h1; subst h2
      have ha : st1.regs a = st2.regs a := huses a (by simp [instrUses])
      have hb : st1.regs b = st2.regs b := huses b (by simp [instrUses])
      refine ⟨?_, hpres, hmem, hrc⟩
      intro r hr
      by_cases hrd : r = d
      · subst hrd; simp [updReg, ha, hb]
      · rcases hr with hu | hd
        · simp [updReg, beq_false_of_ne hrd, huses r hu]
        · simp only [instrDef, Option.some.injEq] at hd; exact absurd hd.symm hrd
  | subI d a b =>
      simp only [evalInstr, Option.some.injEq] at h1 h2
      subst h1; subst h2
      have ha : st1.regs a = st2.regs a := huses a (by simp [instrUses])
      have hb : st1.regs b = st2.regs b := huses b (by simp [instrUses])
      refine ⟨?_, hpres, hmem, hrc⟩
      intro r hr
      by_cases hrd : r = d
      · subst hrd; simp [updReg, ha, hb]
      · rcases hr with hu | hd
        · simp [updReg, beq_false_of_ne hrd, huses r hu]
        · simp only [instrDef, Option.some.injEq] at hd; exact absurd hd.symm hrd
  | mulI d a b =>
      simp only [evalInstr, Option.some.injEq] at h1 h2
      subst h1; subst h2
      have ha : st1.regs a = st2.regs a := huses a (by simp [instrUses])
      have hb : st1.regs b = st2.regs b := huses b (by simp [instrUses])
      refine ⟨?_, hpres, hmem, hrc⟩
      intro r hr
      by_cases hrd : r = d
      · subst hrd; simp [updReg, ha, hb]
      · rcases hr with hu | hd
        · simp [updReg, beq_false_of_ne hrd, huses r hu]
        · simp only [instrDef, Option.some.injEq] at hd; exact absurd hd.symm hrd
  | cmpI d a b cc =>
      simp only [evalInstr, Option.some.injEq] at h1 h2
      subst h1; subst h2
      have ha : st1.regs a = st2.regs a := huses a (by simp [instrUses])
      have hb : st1.regs b = st2.regs b := huses b (by simp [instrUses])
      refine ⟨?_, hpres, hmem, hrc⟩
      intro r hr
      by_cases hrd : r = d
      · subst hrd; simp [updReg, ha, hb]
      · rcases hr with hu | hd
        · simp [updReg, beq_false_of_ne hrd, huses r hu]
        · simp only [instrDef, Option.some.injEq] at hd; exact absurd hd.symm hrd
  | selI d c t e =>
      simp only [evalInstr, Option.some.injEq] at h1 h2
      subst h1; subst h2
      have hc : st1.regs c = st2.regs c := huses c (by simp [instrUses])
      have ht : st1.regs t = st2.regs t := huses t (by simp [instrUses])
      have he : st1.regs e = st2.regs e := huses e (by simp [instrUses])
      refine ⟨?_, hpres, hmem, hrc⟩
      intro r hr
      by_cases hrd : r = d
      · subst hrd; simp [updReg, hc, ht, he]
      · rcases hr with hu | hd
        · simp [updReg, beq_false_of_ne hrd, huses r hu]
        · simp only [instrDef, Option.some.injEq] at hd; exact absurd hd.symm hrd
  | loadMem _ _ | storeMem _ _ | sdivTrap _ _ _ | checkedAdd _ _ _
  | rcDup _ | rcDrop _ | trap => simp [isPureArmInstr] at hp

/-- Frame congruence for a pure arm: if two initial states agree on all registers not in a
    disjoint set `S` (and `armUses ops` is disjoint from `S`), then after executing `ops`
    the resulting states still agree on all registers not in `S` (in particular, all results
    produced or read by `ops`). -/
theorem evalArm_agree_outside (ops : List ArmInstr) (hp : isPureArm ops = true) :
    ∀ (S : List Nat),
      (∀ r, r ∈ armUses ops → r ∉ S) →
      ∀ (st1 st2 st1' st2' : MachState),
      st1.mem = st2.mem → st1.rc = st2.rc →
      (∀ r, r ∉ S → st1.regs r = st2.regs r) →
      evalArm st1 ops = some st1' → evalArm st2 ops = some st2' →
      (∀ r, r ∉ S ∨ r ∈ armDefs ops → st1'.regs r = st2'.regs r) ∧
      st1'.mem = st2'.mem ∧ st1'.rc = st2'.rc := by
  induction ops with
  | nil =>
      intro S _ st1 st2 st1' st2' hmem hrc hagree h1 h2
      simp only [evalArm, Option.some.injEq] at h1 h2
      subst h1; subst h2
      refine ⟨?_, hmem, hrc⟩
      intro r hr
      rcases hr with hns | hd
      · exact hagree r hns
      · simp [armDefs] at hd
  | cons op rest ih =>
      intro S hdisj st1 st2 st1' st2' hmem hrc hagree h1 h2
      simp only [isPureArm, List.all_cons, Bool.and_eq_true] at hp
      rcases pure_instr_total_mem_rc_inv op hp.1 st1 with ⟨r1, hs1⟩
      rcases pure_instr_total_mem_rc_inv op hp.1 st2 with ⟨r2, hs2⟩
      simp only [evalArm, hs1] at h1
      simp only [evalArm, hs2] at h2
      have huses_op : ∀ r, r ∈ instrUses op → st1.regs r = st2.regs r := by
        intro r hr
        exact hagree r (hdisj r (by simp [armUses, hr]))
      have hstep := evalInstr_congr_uses op hp.1 st1 st2 hmem hrc huses_op
        { regs := r1, mem := st1.mem, rc := st1.rc }
        { regs := r2, mem := st2.mem, rc := st2.rc } hs1 hs2
      -- Now define S' = S with instrDef op removed (since both states now agree on instrDef op)
      let S' := match instrDef op with
                | some d => S.filter (fun x => x != d)
                | none   => S
      have hdisj_rest : ∀ r, r ∈ armUses rest → r ∉ S' := by
        intro r hr hmemS'
        have hnotS : r ∉ S := hdisj r (by simp [armUses, hr])
        cases hd : instrDef op with
        | none =>
            simp [S', hd] at hmemS'
            exact hnotS hmemS'
        | some d =>
            simp [S', hd, List.mem_filter] at hmemS'
            exact hnotS hmemS'.1
      have hagree' : ∀ r, r ∉ S' → r1 r = r2 r := by
        intro r hnotS'
        cases hd : instrDef op with
        | none =>
            have hnotS : r ∉ S := by simpa [S', hd] using hnotS'
            have hnd : instrDef op ≠ some r := by simp [hd]
            have hpr := hstep.2.1 r hnd
            dsimp only at hpr
            rw [hpr.1, hpr.2]
            exact hagree r hnotS
        | some d =>
            by_cases hrd : r = d
            · subst hrd
              exact hstep.1 r (Or.inr hd)
            · have hnotS : r ∉ S := by
                intro hmemS
                apply hnotS'
                simp [S', hd, List.mem_filter, hmemS, hrd]
              have hnd : instrDef op ≠ some r := by
                simp only [hd, ne_eq, Option.some.injEq]
                exact fun h => hrd h.symm
              have hpr := hstep.2.1 r hnd
              dsimp only at hpr
              rw [hpr.1, hpr.2]
              exact hagree r hnotS
      have hrec := ih hp.2 S' hdisj_rest
        { regs := r1, mem := st1.mem, rc := st1.rc }
        { regs := r2, mem := st2.mem, rc := st2.rc }
        st1' st2' hmem hrc hagree' h1 h2
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      intro r hr
      rcases hr with hns | hdef
      · apply hrec.1 r (Or.inl ?_)
        cases hd : instrDef op with
        | none => simpa [S', hd] using hns
        | some d =>
            simp only [S', hd, List.mem_filter, bne_iff_ne, ne_eq, not_and]
            intro hmemS
            exact absurd hmemS hns
      · cases hd : instrDef op with
        | none =>
            simp [armDefs, hd] at hdef
            exact hrec.1 r (Or.inr hdef)
        | some d =>
            simp [armDefs, hd] at hdef
            rcases hdef with rfl | hrest
            · apply hrec.1 r (Or.inl ?_)
              simp [S', hd, List.mem_filter]
            · exact hrec.1 r (Or.inr hrest)

/-- Specification of a 1-target CFG diamond rooted at `cmp lhs rhs; jcc thenArm; elseArm`. -/
structure DiamondSite where
  cmpLhs  : Nat
  cmpRhs  : Nat
  cc      : X64CC
  thenArm : List ArmInstr
  elseArm : List ArmInstr
  resT    : Nat
  resE    : Nat

/-- Standard branching CFG semantics for a 1-target diamond: evaluates ONLY the taken arm. -/
def evalDiamondBranch (site : DiamondSite) (st : MachState) : Option (Int × MemMap × RcHeap) :=
  let flags := cmpIntFlags (st.regs site.cmpLhs) (st.regs site.cmpRhs)
  if evalCC site.cc flags then
    match evalArm st site.thenArm with
    | some stT => some (stT.regs site.resT, stT.mem, stT.rc)
    | none     => none
  else
    match evalArm st site.elseArm with
    | some stE => some (stE.regs site.resE, stE.mem, stE.rc)
    | none     => none

/-- Speculative x86-64 `cmp + cmovcc` lowering for a 1-target diamond:
    1. Evaluates `thenArm` on `st` producing `stT`.
    2. Evaluates `elseArm` on `stT` producing `stE` (straight-line hoisting before `cmp`).
    3. Executes `cmp cmpLhs cmpRhs` on `stE` and selects `cmovcc cc flags (stE.regs resE) (stE.regs resT)`. -/
def evalDiamondCmpCmov (site : DiamondSite) (st : MachState) : Option (Int × MemMap × RcHeap) :=
  match evalArm st site.thenArm with
  | none     => none
  | some stT =>
      match evalArm stT site.elseArm with
      | none     => none
      | some stE =>
          let flags := cmpIntFlags (stE.regs site.cmpLhs) (stE.regs site.cmpRhs)
          let res := cmovcc site.cc flags (stE.regs site.resE) (stE.regs site.resT)
          some (res, stE.mem, stE.rc)

/-- Register non-clobbering guard mirroring `x64_if_conv_site_ra_safe` in `zed/backend/x64_full/if_convert.zed`:
    - Neither arm overwrites `cmpLhs` or `cmpRhs` (since `cmp` runs after both arms).
    - `elseArm` does not overwrite `resT` (the `thenArm` result held live across `elseArm`).
    - `thenArm` does not overwrite any register read by `elseArm` or `resE` (so `elseArm` sees the
      exact same inputs whether run after `thenArm` or directly on `st`). -/
def siteRaSafe (site : DiamondSite) : Prop :=
  site.cmpLhs ∉ armDefs site.thenArm ∧
  site.cmpRhs ∉ armDefs site.thenArm ∧
  site.cmpLhs ∉ armDefs site.elseArm ∧
  site.cmpRhs ∉ armDefs site.elseArm ∧
  site.resT ∉ armDefs site.elseArm ∧
  (∀ r, r ∈ armUses site.elseArm → r ∉ armDefs site.thenArm) ∧
  (site.resE ∉ armDefs site.thenArm ∨ site.resE ∈ armDefs site.elseArm)

/-- **Master Theorem 1 (1-Target Pure Diamond `cmp + cmovcc` Equivalence)**:
    When both arms satisfy `isPureArm` and `siteRaSafe`, speculative straight-line
    `thenArm; elseArm; cmp; cmovcc` is bit-for-bit semantically equivalent to the branching
    diamond CFG (identical scalar result, memory, and Perceus RC heap, and zero new traps). -/
theorem diamond_branch_equiv_cmp_cmov_single
    (site : DiamondSite)
    (hpT : isPureArm site.thenArm = true)
    (hpE : isPureArm site.elseArm = true)
    (hra : siteRaSafe site)
    (st : MachState) :
    evalDiamondCmpCmov site st = evalDiamondBranch site st := by
  rcases hra with ⟨hL_T, hR_T, hL_E, hR_E, hResT_E, hDisjET, hResE_ok⟩
  rcases pure_arm_total_mem_rc_inv site.thenArm hpT st with ⟨regsT, hEvalT⟩
  rcases pure_arm_total_mem_rc_inv site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc } with ⟨regsTE, hEvalTE⟩
  rcases pure_arm_total_mem_rc_inv site.elseArm hpE st with ⟨regsE, hEvalE⟩
  -- Condition operands are untouched by both arms
  have hL1 : regsT site.cmpLhs = st.regs site.cmpLhs :=
    evalArm_preserves_nondef site.thenArm hpT st { regs := regsT, mem := st.mem, rc := st.rc } hEvalT site.cmpLhs hL_T
  have hL2 : regsTE site.cmpLhs = regsT site.cmpLhs :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.cmpLhs hL_E
  have hR1 : regsT site.cmpRhs = st.regs site.cmpRhs :=
    evalArm_preserves_nondef site.thenArm hpT st { regs := regsT, mem := st.mem, rc := st.rc } hEvalT site.cmpRhs hR_T
  have hR2 : regsTE site.cmpRhs = regsT site.cmpRhs :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.cmpRhs hR_E
  -- resT is untouched by elseArm
  have hResT : regsTE site.resT = regsT site.resT :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.resT hResT_E
  -- elseArm run on stT agrees with elseArm run on st on resE
  have hAgreeT : ∀ r, r ∉ armDefs site.thenArm → regsT r = st.regs r := by
    intro r hr
    exact evalArm_preserves_nondef site.thenArm hpT st { regs := regsT, mem := st.mem, rc := st.rc } hEvalT r hr
  have hElseCongr := evalArm_agree_outside site.elseArm hpE (armDefs site.thenArm) hDisjET
    { regs := regsT, mem := st.mem, rc := st.rc } st
    { regs := regsTE, mem := st.mem, rc := st.rc }
    { regs := regsE, mem := st.mem, rc := st.rc } rfl rfl hAgreeT hEvalTE hEvalE
  have hResE : regsTE site.resE = regsE site.resE := hElseCongr.1 site.resE hResE_ok
  -- Unfold both sides and match
  simp only [evalDiamondCmpCmov, evalDiamondBranch, hEvalT, hEvalTE, hEvalE, cmovcc,
             hL2, hL1, hR2, hR1, hResT, hResE]
  cases evalCC site.cc (cmpIntFlags (st.regs site.cmpLhs) (st.regs site.cmpRhs)) <;> rfl

/-- Specification of a 2-target CFG diamond (mirroring `if_convert.zed`'s `num_targets == 2`). -/
structure DualDiamondSite where
  cmpLhs  : Nat
  cmpRhs  : Nat
  cc      : X64CC
  thenArm : List ArmInstr
  elseArm : List ArmInstr
  resTX   : Nat
  resEX   : Nat
  resTY   : Nat
  resEY   : Nat

/-- Branching CFG semantics for a 2-target diamond returning `(x, y, mem, rc)`. -/
def evalDualDiamondBranch (site : DualDiamondSite) (st : MachState) :
    Option (Int × Int × MemMap × RcHeap) :=
  let flags := cmpIntFlags (st.regs site.cmpLhs) (st.regs site.cmpRhs)
  if evalCC site.cc flags then
    match evalArm st site.thenArm with
    | some stT => some (stT.regs site.resTX, stT.regs site.resTY, stT.mem, stT.rc)
    | none     => none
  else
    match evalArm st site.elseArm with
    | some stE => some (stE.regs site.resEX, stE.regs site.resEY, stE.mem, stE.rc)
    | none     => none

/-- Branchless 2-target `cmp + cmovcc` lowering emitting 2 `cmovcc`s sharing one `cmp` flag state. -/
def evalDualDiamondCmpCmov (site : DualDiamondSite) (st : MachState) :
    Option (Int × Int × MemMap × RcHeap) :=
  match evalArm st site.thenArm with
  | none     => none
  | some stT =>
      match evalArm stT site.elseArm with
      | none     => none
      | some stE =>
          let flags := cmpIntFlags (stE.regs site.cmpLhs) (stE.regs site.cmpRhs)
          let x := cmovcc site.cc flags (stE.regs site.resEX) (stE.regs site.resTX)
          let y := cmovcc site.cc flags (stE.regs site.resEY) (stE.regs site.resTY)
          some (x, y, stE.mem, stE.rc)

/-- Non-clobbering guard for a 2-target diamond. -/
def dualSiteRaSafe (site : DualDiamondSite) : Prop :=
  site.cmpLhs ∉ armDefs site.thenArm ∧
  site.cmpRhs ∉ armDefs site.thenArm ∧
  site.cmpLhs ∉ armDefs site.elseArm ∧
  site.cmpRhs ∉ armDefs site.elseArm ∧
  site.resTX ∉ armDefs site.elseArm ∧
  site.resTY ∉ armDefs site.elseArm ∧
  (∀ r, r ∈ armUses site.elseArm → r ∉ armDefs site.thenArm) ∧
  (site.resEX ∉ armDefs site.thenArm ∨ site.resEX ∈ armDefs site.elseArm) ∧
  (site.resEY ∉ armDefs site.thenArm ∨ site.resEY ∈ armDefs site.elseArm)

/-- **Master Theorem 2 (2-Target Pure Diamond `cmp + 2x cmovcc` Equivalence)**. -/
theorem diamond_branch_equiv_cmp_cmov_dual
    (site : DualDiamondSite)
    (hpT : isPureArm site.thenArm = true)
    (hpE : isPureArm site.elseArm = true)
    (hra : dualSiteRaSafe site)
    (st : MachState) :
    evalDualDiamondCmpCmov site st = evalDualDiamondBranch site st := by
  rcases hra with ⟨hL_T, hR_T, hL_E, hR_E, hTX_E, hTY_E, hDisjET, hEX_ok, hEY_ok⟩
  rcases pure_arm_total_mem_rc_inv site.thenArm hpT st with ⟨regsT, hEvalT⟩
  rcases pure_arm_total_mem_rc_inv site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc } with ⟨regsTE, hEvalTE⟩
  rcases pure_arm_total_mem_rc_inv site.elseArm hpE st with ⟨regsE, hEvalE⟩
  have hL1 : regsT site.cmpLhs = st.regs site.cmpLhs :=
    evalArm_preserves_nondef site.thenArm hpT st { regs := regsT, mem := st.mem, rc := st.rc } hEvalT site.cmpLhs hL_T
  have hL2 : regsTE site.cmpLhs = regsT site.cmpLhs :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.cmpLhs hL_E
  have hR1 : regsT site.cmpRhs = st.regs site.cmpRhs :=
    evalArm_preserves_nondef site.thenArm hpT st { regs := regsT, mem := st.mem, rc := st.rc } hEvalT site.cmpRhs hR_T
  have hR2 : regsTE site.cmpRhs = regsT site.cmpRhs :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.cmpRhs hR_E
  have hTX : regsTE site.resTX = regsT site.resTX :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.resTX hTX_E
  have hTY : regsTE site.resTY = regsT site.resTY :=
    evalArm_preserves_nondef site.elseArm hpE { regs := regsT, mem := st.mem, rc := st.rc }
      { regs := regsTE, mem := st.mem, rc := st.rc } hEvalTE site.resTY hTY_E
  have hAgreeT : ∀ r, r ∉ armDefs site.thenArm → regsT r = st.regs r := by
    intro r hr
    exact evalArm_preserves_nondef site.thenArm hpT st { regs := regsT, mem := st.mem, rc := st.rc } hEvalT r hr
  have hElseCongr := evalArm_agree_outside site.elseArm hpE (armDefs site.thenArm) hDisjET
    { regs := regsT, mem := st.mem, rc := st.rc } st
    { regs := regsTE, mem := st.mem, rc := st.rc }
    { regs := regsE, mem := st.mem, rc := st.rc } rfl rfl hAgreeT hEvalTE hEvalE
  have hEX : regsTE site.resEX = regsE site.resEX := hElseCongr.1 site.resEX hEX_ok
  have hEY : regsTE site.resEY = regsE site.resEY := hElseCongr.1 site.resEY hEY_ok
  simp only [evalDualDiamondCmpCmov, evalDualDiamondBranch, hEvalT, hEvalTE, hEvalE, cmovcc,
             hL2, hL1, hR2, hR1, hTX, hTY, hEX, hEY]
  cases evalCC site.cc (cmpIntFlags (st.regs site.cmpLhs) (st.regs site.cmpRhs)) <;> rfl

/-! ## Part 3: IEEE-754 `f64` Canonical-NaN & Signed-Zero Min/Max Lowering Soundness -/

/-- Canonical positive quiet NaN bit pattern (`+0x7ff8000000000000`, `zed/selfhost/num/float.zed`). -/
def CANON_F64_NAN_BITS : UInt64 := 0x7ff8000000000000

/-- IEEE-754 `f64` `+0.0` (`0x0000000000000000`). -/
def F64_POS_ZERO_BITS : UInt64 := 0x0000000000000000

/-- IEEE-754 `f64` `-0.0` (`0x8000000000000000`). -/
def F64_NEG_ZERO_BITS : UInt64 := 0x8000000000000000

/-- IEEE-754 `f64` `+Inf` (`0x7ff0000000000000`). -/
def F64_POS_INF_BITS : UInt64 := 0x7ff0000000000000

/-- IEEE-754 `f64` `-Inf` (`0xfff0000000000000`). -/
def F64_NEG_INF_BITS : UInt64 := 0xfff0000000000000

/-- IEEE-754 `f64` `+1.0` (`0x3ff0000000000000`). -/
def F64_POS_ONE_BITS : UInt64 := 0x3ff0000000000000

/-- x86-64 default indefinite negative quiet NaN (`0xfff8000000000000`). -/
def X86_64_IND_NAN_BITS : UInt64 := 0xfff8000000000000

/-- IEEE-754 signaling NaN example (`0x7ff0000000000001`). -/
def F64_SNAN_BITS : UInt64 := 0x7ff0000000000001

/-- 2^52 (fraction field modulus). -/
def F64_FRAC_MOD : Nat := 4503599627370496

/-- 2^63 (sign bit position). -/
def F64_SIGN_POW : Nat := 9223372036854775808

/-- 2^64 (total 64-bit modulus). -/
def F64_BITS_MOD : Nat := 18446744073709551616

/-- Sign bit of an IEEE-754 `f64` bit pattern (`false` = `+`, `true` = `-`). -/
def signBit (x : UInt64) : Bool :=
  decide (x.toNat ≥ F64_SIGN_POW)

/-- Lower 63-bit magnitude field (`x & 0x7fffffffffffffff`). -/
def absBits (x : UInt64) : Nat :=
  x.toNat % F64_SIGN_POW

/-- IEEE-754 `f64` NaN predicate: `absBits x > 0x7ff0000000000000`. -/
def isNaN (x : UInt64) : Bool :=
  decide (absBits x > F64_POS_INF_BITS.toNat)

/-- IEEE-754 `f64` zero predicate (`+0.0` or `-0.0`): `absBits x == 0`. -/
def isZero (x : UInt64) : Bool :=
  decide (absBits x = 0)

theorem uint64_toNat_lt (x : UInt64) : x.toNat < F64_BITS_MOD := by
  simpa [F64_BITS_MOD] using x.toBitVec.isLt

theorem f64_sign_abs_decomp (x : UInt64) :
    x.toNat = (if signBit x then F64_SIGN_POW else 0) + absBits x := by
  have hlt := uint64_toNat_lt x
  simp only [signBit, absBits, F64_SIGN_POW, F64_BITS_MOD] at hlt ⊢
  by_cases h : x.toNat ≥ 9223372036854775808 <;> simp [h] <;> omega

theorem isZero_iff_pos_or_neg (x : UInt64) :
    isZero x = true ↔ x = F64_POS_ZERO_BITS ∨ x = F64_NEG_ZERO_BITS := by
  constructor
  · intro hz
    have habs : absBits x = 0 := by simpa [isZero] using hz
    have hdec := f64_sign_abs_decomp x
    rw [habs, Nat.add_zero] at hdec
    cases hs : signBit x
    · left
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp only [UInt64.toNat] at hdec
      simpa [hs, F64_POS_ZERO_BITS] using hdec
    · right
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp only [UInt64.toNat] at hdec
      simpa [hs, F64_NEG_ZERO_BITS, F64_SIGN_POW] using hdec
  · intro h
    rcases h with rfl | rfl <;> decide

theorem isNaN_not_isZero (x : UInt64) (h : isNaN x = true) : isZero x = false := by
  simp only [isNaN, decide_eq_true_eq] at h
  simp only [isZero, decide_eq_false_iff_not]
  have hinf : F64_POS_INF_BITS.toNat = 0x7ff0000000000000 := rfl
  omega

/-- Strict IEEE-754 numeric order `a < b` for non-NaN `f64` values (where `-0.0` and `+0.0` are equal).
    Uses exact signed-magnitude key: negative values map to `-(absBits x)`, non-negative to `+(absBits x)`. -/
def f64NumKey (x : UInt64) : Int :=
  if signBit x then -(Int.ofNat (absBits x)) else Int.ofNat (absBits x)

/-- IEEE-754 ordered strict less-than (`a < b`): false if either operand is NaN or if both are `±0.0`. -/
def f64NumLt (a b : UInt64) : Bool :=
  !isNaN a && !isNaN b && decide (f64NumKey a < f64NumKey b)

/-- IEEE-754 ordered equality (`a == b`): false if either operand is NaN; true for `-0.0 == +0.0`. -/
def f64NumEq (a b : UInt64) : Bool :=
  !isNaN a && !isNaN b && decide (f64NumKey a = f64NumKey b)

theorem f64NumKey_eq_iff (a b : UInt64) :
    f64NumKey a = f64NumKey b ↔ (isZero a = true ∧ isZero b = true) ∨ a = b := by
  constructor
  · intro h
    by_cases hza : absBits a = 0
    · have hka : f64NumKey a = 0 := by simp [f64NumKey, hza]
      have hkb : f64NumKey b = 0 := by omega
      have hzb : absBits b = 0 := by
        simp only [f64NumKey] at hkb
        cases hsb : signBit b <;> simp [hsb] at hkb <;> omega
      left
      exact ⟨by simp [isZero, hza], by simp [isZero, hzb]⟩
    · right
      have hsign : signBit a = signBit b ∧ absBits a = absBits b := by
        simp only [f64NumKey] at h
        cases hsa : signBit a <;> cases hsb : signBit b <;> simp [hsa, hsb] at h
        · exact ⟨rfl, by omega⟩
        · exfalso; omega
        · exfalso; omega
        · exact ⟨rfl, by omega⟩
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      have ha := f64_sign_abs_decomp a
      have hb := f64_sign_abs_decomp b
      simp only [UInt64.toNat] at ha hb
      rw [ha, hb, hsign.1, hsign.2]
  · intro h
    rcases h with ⟨hza, hzb⟩ | rfl
    · have ha : absBits a = 0 := by simpa [isZero] using hza
      have hb : absBits b = 0 := by simpa [isZero] using hzb
      simp [f64NumKey, ha, hb]
    · rfl

/-- Exact x86-64 SSE2 `ucomisd a b` flag behavior (Intel SDM Vol. 2C `UCOMISD`):
    - Unordered (either `a` or `b` is NaN): `ZF = 1, PF = 1, CF = 1`
    - Equal (`a == b`, including `-0.0 == +0.0`): `ZF = 1, PF = 0, CF = 0`
    - Less-than (`a < b`): `ZF = 0, PF = 0, CF = 1`
    - Greater-than (`a > b`): `ZF = 0, PF = 0, CF = 0` -/
def ucomisdFlags (a b : UInt64) : RFlags :=
  if isNaN a || isNaN b then
    { zf := true, cf := true, pf := true, sf := false, of := false }
  else if f64NumKey a = f64NumKey b then
    { zf := true, cf := false, pf := false, sf := false, of := false }
  else if f64NumKey a < f64NumKey b then
    { zf := false, cf := true, pf := false, sf := false, of := false }
  else
    { zf := false, cf := false, pf := false, sf := false, of := false }

/-- Bitwise `cmovcc` on 64-bit IEEE bit patterns. -/
def cmov64 (cc : X64CC) (flags : RFlags) (dst src : UInt64) : UInt64 :=
  if evalCC cc flags then src else dst

/-- **Specification**: Canonical-NaN IEEE-754 `fmin` (`minimum` with canonical NaN `0x7ff8000000000000`
    and `-0.0 < +0.0` signed-zero tie-breaking). -/
def specCanonFMin (a b : UInt64) : UInt64 :=
  if isNaN a || isNaN b then
    CANON_F64_NAN_BITS
  else if isZero a && isZero b then
    if a == F64_NEG_ZERO_BITS || b == F64_NEG_ZERO_BITS then F64_NEG_ZERO_BITS else F64_POS_ZERO_BITS
  else if f64NumLt a b then
    a
  else
    b

/-- **Specification**: Canonical-NaN IEEE-754 `fmax` (`maximum` with canonical NaN `0x7ff8000000000000`
    and `-0.0 < +0.0` signed-zero tie-breaking). -/
def specCanonFMax (a b : UInt64) : UInt64 :=
  if isNaN a || isNaN b then
    CANON_F64_NAN_BITS
  else if isZero a && isZero b then
    if a == F64_POS_ZERO_BITS || b == F64_POS_ZERO_BITS then F64_POS_ZERO_BITS else F64_NEG_ZERO_BITS
  else if f64NumLt b a then
    a
  else
    b

/-- **Branchless x86-64 Lowering** for Canonical-NaN `fmin` using ONE `ucomisd` + 3 `cmovcc`s:
    1. `flags := ucomisd a b`
    2. `ord   := cmovb flags b a`                 (`CF=1` selects `a`, else `b`)
    3. `tie   := cmove flags ord (a ||| b)`       (`ZF=1` selects `a ||| b`, preserving `-0.0` on `±0.0` tie and `a` on `a = a`)
    4. `res   := cmovp flags tie 0x7ff8000000000000` (`PF=1` unconditionally canonicalizes any NaN) -/
def lowerX64CanonFMin (a b : UInt64) : UInt64 :=
  let flags := ucomisdFlags a b
  let ord   := cmov64 .b flags b a
  let tie   := cmov64 .e flags ord (a ||| b)
  cmov64 .p flags tie CANON_F64_NAN_BITS

/-- **Branchless x86-64 Lowering** for Canonical-NaN `fmax` using ONE `ucomisd` + 3 `cmovcc`s:
    1. `flags := ucomisd a b`
    2. `ord   := cmova flags b a`                 (`CF=0 ∧ ZF=0` selects `a`, else `b`)
    3. `tie   := cmove flags ord (a &&& b)`       (`ZF=1` selects `a &&& b`, preserving `+0.0` on `±0.0` tie and `a` on `a = a`)
    4. `res   := cmovp flags tie 0x7ff8000000000000` (`PF=1` unconditionally canonicalizes any NaN) -/
def lowerX64CanonFMax (a b : UInt64) : UInt64 :=
  let flags := ucomisdFlags a b
  let ord   := cmov64 .a flags b a
  let tie   := cmov64 .e flags ord (a &&& b)
  cmov64 .p flags tie CANON_F64_NAN_BITS

private theorem uint64_or_self (x : UInt64) : x ||| x = x := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.or_self

private theorem uint64_and_self (x : UInt64) : x &&& x = x := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_self

/-- Helper: bitwise OR of two IEEE zeros selects `-0.0` iff either operand is `-0.0`. -/
private theorem zero_or_selects_neg_zero (a b : UInt64)
    (ha : isZero a = true) (hb : isZero b = true) :
    (a ||| b) = (if a == F64_NEG_ZERO_BITS || b == F64_NEG_ZERO_BITS then F64_NEG_ZERO_BITS else F64_POS_ZERO_BITS) := by
  rcases (isZero_iff_pos_or_neg a).mp ha with rfl | rfl <;>
  rcases (isZero_iff_pos_or_neg b).mp hb with rfl | rfl <;> decide

/-- Helper: bitwise AND of two IEEE zeros selects `+0.0` iff either operand is `+0.0`. -/
private theorem zero_and_selects_pos_zero (a b : UInt64)
    (ha : isZero a = true) (hb : isZero b = true) :
    (a &&& b) = (if a == F64_POS_ZERO_BITS || b == F64_POS_ZERO_BITS then F64_POS_ZERO_BITS else F64_NEG_ZERO_BITS) := by
  rcases (isZero_iff_pos_or_neg a).mp ha with rfl | rfl <;>
  rcases (isZero_iff_pos_or_neg b).mp hb with rfl | rfl <;> decide

/-- **Master Theorem 3 (`ucomisd + cmovcc` Canonical-NaN `fmin` Lowering Soundness)**:
    For EVERY pair of 64-bit IEEE-754 bit patterns `(a, b)`, the branchless `ucomisd + cmovb + cmove + cmovp`
    sequence equals `specCanonFMin a b` bit-for-bit. -/
theorem lowerX64CanonFMin_eq_spec (a b : UInt64) :
    lowerX64CanonFMin a b = specCanonFMin a b := by
  unfold lowerX64CanonFMin specCanonFMin
  by_cases hnan : (isNaN a || isNaN b) = true
  · simp [hnan, ucomisdFlags, cmov64, evalCC]
  · have hnanF : (isNaN a || isNaN b) = false := Bool.eq_false_iff.mpr hnan
    have hna : isNaN a = false := by
      cases ha : isNaN a <;> simp [ha] at hnanF; rfl
    have hnb : isNaN b = false := by
      cases hb : isNaN b <;> simp [hna, hb] at hnanF; rfl
    by_cases heq : f64NumKey a = f64NumKey b
    · simp only [hnanF, ucomisdFlags, heq, ↓reduceIte, cmov64, evalCC, Bool.false_eq_true]
      rcases (f64NumKey_eq_iff a b).mp heq with ⟨hza, hzb⟩ | rfl
      · simp only [hza, hzb, Bool.and_self, ↓reduceIte]
        exact zero_or_selects_neg_zero a b hza hzb
      · by_cases hza : isZero a = true
        · simp only [hza, Bool.and_self, ↓reduceIte]
          exact zero_or_selects_neg_zero a a hza hza
        · have hzaF : isZero a = false := Bool.eq_false_iff.mpr hza
          simp only [hzaF, Bool.and_self, Bool.false_eq_true, ↓reduceIte, f64NumLt, hna,
                     Bool.not_false, Bool.true_and, Int.lt_irrefl, decide_false]
          exact uint64_or_self a
    · have hnotbothzero : (isZero a && isZero b) = false := by
        cases hza : isZero a <;> cases hzb : isZero b <;> try rfl
        exfalso
        exact heq ((f64NumKey_eq_iff a b).mpr (Or.inl ⟨hza, hzb⟩))
      by_cases hlt : f64NumKey a < f64NumKey b
      · simp [ucomisdFlags, heq, hlt, cmov64, evalCC, hnotbothzero, f64NumLt, hna, hnb]
      · simp [ucomisdFlags, heq, hlt, cmov64, evalCC, hnotbothzero, f64NumLt, hna, hnb]

/-- **Master Theorem 4 (`ucomisd + cmovcc` Canonical-NaN `fmax` Lowering Soundness)**:
    For EVERY pair of 64-bit IEEE-754 bit patterns `(a, b)`, the branchless `ucomisd + cmova + cmove + cmovp`
    sequence equals `specCanonFMax a b` bit-for-bit. -/
theorem lowerX64CanonFMax_eq_spec (a b : UInt64) :
    lowerX64CanonFMax a b = specCanonFMax a b := by
  unfold lowerX64CanonFMax specCanonFMax
  by_cases hnan : (isNaN a || isNaN b) = true
  · simp [hnan, ucomisdFlags, cmov64, evalCC]
  · have hnanF : (isNaN a || isNaN b) = false := Bool.eq_false_iff.mpr hnan
    have hna : isNaN a = false := by
      cases ha : isNaN a <;> simp [ha] at hnanF; rfl
    have hnb : isNaN b = false := by
      cases hb : isNaN b <;> simp [hna, hb] at hnanF; rfl
    by_cases heq : f64NumKey a = f64NumKey b
    · simp only [hnanF, ucomisdFlags, heq, ↓reduceIte, cmov64, evalCC, Bool.false_eq_true]
      rcases (f64NumKey_eq_iff a b).mp heq with ⟨hza, hzb⟩ | rfl
      · simp only [hza, hzb, Bool.and_self, ↓reduceIte]
        exact zero_and_selects_pos_zero a b hza hzb
      · by_cases hza : isZero a = true
        · simp only [hza, Bool.and_self, ↓reduceIte]
          exact zero_and_selects_pos_zero a a hza hza
        · have hzaF : isZero a = false := Bool.eq_false_iff.mpr hza
          simp only [hzaF, Bool.and_self, Bool.false_eq_true, ↓reduceIte, f64NumLt, hna,
                     Bool.not_false, Bool.true_and, Int.lt_irrefl, decide_false]
          exact uint64_and_self a
    · have hnotbothzero : (isZero a && isZero b) = false := by
        cases hza : isZero a <;> cases hzb : isZero b <;> try rfl
        exfalso
        exact heq ((f64NumKey_eq_iff a b).mpr (Or.inl ⟨hza, hzb⟩))
      by_cases hlt : f64NumKey a < f64NumKey b
      · have hnotgt : ¬(f64NumKey b < f64NumKey a) := by omega
        simp [ucomisdFlags, heq, hlt, hnotgt, cmov64, evalCC, hnotbothzero, f64NumLt, hna, hnb]
      · have hgt : f64NumKey b < f64NumKey a := by omega
        simp [ucomisdFlags, heq, hlt, hgt, cmov64, evalCC, hnotbothzero, f64NumLt, hna, hnb]

/-- **Exact Bit-for-Bit Commutativity of Lowered Canonical-NaN `fmin`**. -/
theorem lowerX64CanonFMin_comm (a b : UInt64) :
    lowerX64CanonFMin a b = lowerX64CanonFMin b a := by
  rw [lowerX64CanonFMin_eq_spec, lowerX64CanonFMin_eq_spec]
  unfold specCanonFMin
  by_cases hnan : (isNaN a || isNaN b) = true
  · have hnan' : (isNaN b || isNaN a) = true := by rw [Bool.or_comm]; exact hnan
    simp [hnan, hnan']
  · have hnanF : (isNaN a || isNaN b) = false := Bool.eq_false_iff.mpr hnan
    have hnanF' : (isNaN b || isNaN a) = false := by rw [Bool.or_comm]; exact hnanF
    have hna : isNaN a = false := by cases ha : isNaN a <;> simp [ha] at hnanF; rfl
    have hnb : isNaN b = false := by cases hb : isNaN b <;> simp [hna, hb] at hnanF; rfl
    simp only [hnanF, hnanF', Bool.false_eq_true, ↓reduceIte]
    by_cases hz : (isZero a && isZero b) = true
    · have hz' : (isZero b && isZero a) = true := by rw [Bool.and_comm]; exact hz
      simp only [hz, hz', ↓reduceIte, Bool.or_comm]
    · have hzF : (isZero a && isZero b) = false := Bool.eq_false_iff.mpr hz
      have hzF' : (isZero b && isZero a) = false := by rw [Bool.and_comm]; exact hzF
      simp only [hzF, hzF', Bool.false_eq_true, ↓reduceIte, f64NumLt, hna, hnb,
                 Bool.not_false, Bool.true_and]
      by_cases hlt : f64NumKey a < f64NumKey b
      · have hngt : ¬(f64NumKey b < f64NumKey a) := by omega
        simp [hlt, hngt]
      · by_cases hgt : f64NumKey b < f64NumKey a
        · simp [hlt, hgt]
        · have heq : f64NumKey a = f64NumKey b := by omega
          rcases (f64NumKey_eq_iff a b).mp heq with ⟨hza, hzb⟩ | rfl
          · simp [hza, hzb] at hzF
          · simp

/-- **Exact Bit-for-Bit Commutativity of Lowered Canonical-NaN `fmax`**. -/
theorem lowerX64CanonFMax_comm (a b : UInt64) :
    lowerX64CanonFMax a b = lowerX64CanonFMax b a := by
  rw [lowerX64CanonFMax_eq_spec, lowerX64CanonFMax_eq_spec]
  unfold specCanonFMax
  by_cases hnan : (isNaN a || isNaN b) = true
  · have hnan' : (isNaN b || isNaN a) = true := by rw [Bool.or_comm]; exact hnan
    simp [hnan, hnan']
  · have hnanF : (isNaN a || isNaN b) = false := Bool.eq_false_iff.mpr hnan
    have hnanF' : (isNaN b || isNaN a) = false := by rw [Bool.or_comm]; exact hnanF
    have hna : isNaN a = false := by cases ha : isNaN a <;> simp [ha] at hnanF; rfl
    have hnb : isNaN b = false := by cases hb : isNaN b <;> simp [hna, hb] at hnanF; rfl
    simp only [hnanF, hnanF', Bool.false_eq_true, ↓reduceIte]
    by_cases hz : (isZero a && isZero b) = true
    · have hz' : (isZero b && isZero a) = true := by rw [Bool.and_comm]; exact hz
      simp only [hz, hz', ↓reduceIte, Bool.or_comm]
    · have hzF : (isZero a && isZero b) = false := Bool.eq_false_iff.mpr hz
      have hzF' : (isZero b && isZero a) = false := by rw [Bool.and_comm]; exact hzF
      simp only [hzF, hzF', Bool.false_eq_true, ↓reduceIte, f64NumLt, hna, hnb,
                 Bool.not_false, Bool.true_and]
      by_cases hlt : f64NumKey a < f64NumKey b
      · have hngt : ¬(f64NumKey b < f64NumKey a) := by omega
        simp [hlt, hngt]
      · by_cases hgt : f64NumKey b < f64NumKey a
        · simp [hlt, hgt]
        · have heq : f64NumKey a = f64NumKey b := by omega
          rcases (f64NumKey_eq_iff a b).mp heq with ⟨hza, hzb⟩ | rfl
          · simp [hza, hzb] at hzF
          · simp

/-- Exact signed-zero behavior for both operand orders (`-0.0` wins `fmin`, `+0.0` wins `fmax`). -/
theorem lowerX64CanonFMinMax_signed_zeros :
    lowerX64CanonFMin F64_NEG_ZERO_BITS F64_POS_ZERO_BITS = F64_NEG_ZERO_BITS ∧
    lowerX64CanonFMin F64_POS_ZERO_BITS F64_NEG_ZERO_BITS = F64_NEG_ZERO_BITS ∧
    lowerX64CanonFMin F64_POS_ZERO_BITS F64_POS_ZERO_BITS = F64_POS_ZERO_BITS ∧
    lowerX64CanonFMin F64_NEG_ZERO_BITS F64_NEG_ZERO_BITS = F64_NEG_ZERO_BITS ∧
    lowerX64CanonFMax F64_NEG_ZERO_BITS F64_POS_ZERO_BITS = F64_POS_ZERO_BITS ∧
    lowerX64CanonFMax F64_POS_ZERO_BITS F64_NEG_ZERO_BITS = F64_POS_ZERO_BITS ∧
    lowerX64CanonFMax F64_POS_ZERO_BITS F64_POS_ZERO_BITS = F64_POS_ZERO_BITS ∧
    lowerX64CanonFMax F64_NEG_ZERO_BITS F64_NEG_ZERO_BITS = F64_NEG_ZERO_BITS := by
  decide

/-- Universal NaN propagation & canonicalization to `+0x7ff8000000000000` (sign bit = 0)
    whenever EITHER operand is ANY IEEE-754 NaN (quiet, signaling, negative indefinite, any payload). -/
theorem lowerX64CanonFMinMax_nan_canonical (a b : UInt64)
    (h : isNaN a = true ∨ isNaN b = true) :
    lowerX64CanonFMin a b = CANON_F64_NAN_BITS ∧
    lowerX64CanonFMax a b = CANON_F64_NAN_BITS ∧
    signBit (lowerX64CanonFMin a b) = false ∧
    signBit (lowerX64CanonFMax a b) = false := by
  have hor : (isNaN a || isNaN b) = true := by
    rcases h with ha | hb
    · simp [ha]
    · simp [hb]
  have hmin : lowerX64CanonFMin a b = CANON_F64_NAN_BITS := by
    rw [lowerX64CanonFMin_eq_spec]; simp [specCanonFMin, hor]
  have hmax : lowerX64CanonFMax a b = CANON_F64_NAN_BITS := by
    rw [lowerX64CanonFMax_eq_spec]; simp [specCanonFMax, hor]
  refine ⟨hmin, hmax, ?_, ?_⟩
  · rw [hmin]; decide
  · rw [hmax]; decide

/-! ## Part 4: Constructive Negative-Control Counterexamples (What Breaks Without Guards!) -/

/-- Baseline register file with `r0 = 0` (null ptr / zero divisor), `r1 = 0`, `r2 = 100`. -/
def ncRegsNull : RegEnv := fun r => if r == 2 then 100 else 0

/-- Partial memory map where address `0` (NULL) is unmapped (`none`) and address `1` holds `7`. -/
def ncMemNullUnmapped : MemMap := fun a => if a == 1 then some 7 else none

/-- Perceus RC heap where object `1` is live with `rc = 1` and object `0` is unallocated (`rc = 0`). -/
def ncRcLive1 : RcHeap := fun p => if p == 1 then 1 else 0

/-- **Negative Control 1 (Trapping Null Load Speculation)**:
    Diamond: `if r0 != 0 then (r3 := loadMem [r0]) else (r4 := 42)` at `r0 = 0` (NULL unmapped).
    - Branching CFG takes the `else` arm cleanly and returns `some (42, mem, rc)`.
    - Unguarded `cmp + cmovcc` speculatively executes `loadMem [0]` and **traps (`none`)**!
    - The purity guard `isPureArm` correctly rejects `thenArm`. -/
def ncTrappingLoadSite : DiamondSite :=
  { cmpLhs  := 0
    cmpRhs  := 1
    cc      := .ne
    thenArm := [.loadMem 3 0]
    elseArm := [.constI 4 42]
    resT    := 3
    resE    := 4 }

theorem neg_control_trapping_load_breaks_cmov :
    let st : MachState := { regs := ncRegsNull, mem := ncMemNullUnmapped, rc := ncRcLive1 }
    isPureArm ncTrappingLoadSite.thenArm = false ∧
    evalDiamondBranch ncTrappingLoadSite st = some (42, ncMemNullUnmapped, ncRcLive1) ∧
    evalDiamondCmpCmov ncTrappingLoadSite st = none ∧
    evalDiamondCmpCmov ncTrappingLoadSite st ≠ evalDiamondBranch ncTrappingLoadSite st := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  cases h

/-- **Negative Control 2a (Perceus `rcDup` Speculation Leaks Reference Count)**:
    Diamond: `if r0 != 0 then (rcDup [r5]; r3 := 1) else (r4 := 0)` with `r0 = 0`, `r5 = 1`, `rc[1] = 1`.
    - Branching CFG takes the `else` arm and preserves `rc[1] = 1`.
    - Unguarded `cmp + cmovcc` speculatively executes `rcDup [1]`, corrupting the heap to `rc[1] = 2`!
    - The purity guard `isPureArm` correctly rejects `thenArm`. -/
def ncRegsRcPtr1 : RegEnv := fun r => if r == 5 then 1 else 0

def ncRcDupSite : DiamondSite :=
  { cmpLhs  := 0
    cmpRhs  := 1
    cc      := .ne
    thenArm := [.rcDup 5, .constI 3 1]
    elseArm := [.constI 4 0]
    resT    := 3
    resE    := 4 }

theorem neg_control_rc_dup_mutates_heap_breaks_cmov :
    let st : MachState := { regs := ncRegsRcPtr1, mem := ncMemNullUnmapped, rc := ncRcLive1 }
    isPureArm ncRcDupSite.thenArm = false ∧
    (∃ vB mB rcB vC mC rcC,
      evalDiamondBranch ncRcDupSite st = some (vB, mB, rcB) ∧
      evalDiamondCmpCmov ncRcDupSite st = some (vC, mC, rcC) ∧
      rcB 1 = 1 ∧ rcC 1 = 2 ∧ rcC 1 ≠ rcB 1) := by
  refine ⟨rfl, 0, ncMemNullUnmapped, ncRcLive1, 0, ncMemNullUnmapped, updRc ncRcLive1 1 2,
          rfl, rfl, rfl, rfl, by decide⟩

/-- **Negative Control 2b (Perceus `rcDrop` Speculation Causes Premature Free / Use-After-Free)**:
    Diamond: `if r0 != 0 then (rcDrop [r5]; r3 := 1) else (r4 := 0)` with `r0 = 0`, `r5 = 1`, `rc[1] = 1`.
    - Branching CFG takes the `else` arm and keeps live object `1` alive (`rc[1] = 1`).
    - Unguarded `cmp + cmovcc` speculatively executes `rcDrop [1]`, dropping `rc[1]` to `0` (premature free)!
    - The purity guard `isPureArm` correctly rejects `thenArm`. -/
def ncRcDropSite : DiamondSite :=
  { cmpLhs  := 0
    cmpRhs  := 1
    cc      := .ne
    thenArm := [.rcDrop 5, .constI 3 1]
    elseArm := [.constI 4 0]
    resT    := 3
    resE    := 4 }

theorem neg_control_rc_drop_premature_free_breaks_cmov :
    let st : MachState := { regs := ncRegsRcPtr1, mem := ncMemNullUnmapped, rc := ncRcLive1 }
    isPureArm ncRcDropSite.thenArm = false ∧
    (∃ vB mB rcB vC mC rcC,
      evalDiamondBranch ncRcDropSite st = some (vB, mB, rcB) ∧
      evalDiamondCmpCmov ncRcDropSite st = some (vC, mC, rcC) ∧
      rcB 1 = 1 ∧ rcC 1 = 0 ∧ rcC 1 ≠ rcB 1) := by
  refine ⟨rfl, 0, ncMemNullUnmapped, ncRcLive1, 0, ncMemNullUnmapped, updRc ncRcLive1 1 0,
          rfl, rfl, rfl, rfl, by decide⟩

/-- **Negative Control 3 (Trapping Signed Division-by-Zero Speculation)**:
    Diamond: `if r0 != 0 then (r3 := r2 / r0) else (r4 := 0)` with `r0 = 0`, `r2 = 100`.
    - Branching CFG returns `some (0, mem, rc)`.
    - Unguarded `cmp + cmovcc` speculatively divides by `0` and traps (`none`). -/
def ncSdivTrapSite : DiamondSite :=
  { cmpLhs  := 0
    cmpRhs  := 1
    cc      := .ne
    thenArm := [.sdivTrap 3 2 0]
    elseArm := [.constI 4 0]
    resT    := 3
    resE    := 4 }

theorem neg_control_sdiv_by_zero_breaks_cmov :
    let st : MachState := { regs := ncRegsNull, mem := ncMemNullUnmapped, rc := ncRcLive1 }
    isPureArm ncSdivTrapSite.thenArm = false ∧
    evalDiamondBranch ncSdivTrapSite st = some (0, ncMemNullUnmapped, ncRcLive1) ∧
    evalDiamondCmpCmov ncSdivTrapSite st = none ∧
    evalDiamondCmpCmov ncSdivTrapSite st ≠ evalDiamondBranch ncSdivTrapSite st := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  cases h

/-- Raw x86-64 SSE2 `MINSD a, b` hardware semantics (Intel SDM Vol. 2B):
    returns `a` if `a < b`, otherwise ALWAYS returns the second operand `b` (including on `±0.0` ties
    and whenever either operand is NaN!). -/
def rawX86MinSD (a b : UInt64) : UInt64 :=
  if f64NumLt a b then a else b

/-- **Negative Control 4a (Raw x86 `MINSD` Breaks Signed-Zero Min & Commutativity)**:
    `MINSD(-0.0, +0.0) = +0.0 ≠ -0.0 = MINSD(+0.0, -0.0)`, violating both signed-zero min and commutativity. -/
theorem neg_control_raw_minsd_breaks_signed_zero_and_comm :
    rawX86MinSD F64_NEG_ZERO_BITS F64_POS_ZERO_BITS = F64_POS_ZERO_BITS ∧
    rawX86MinSD F64_POS_ZERO_BITS F64_NEG_ZERO_BITS = F64_NEG_ZERO_BITS ∧
    rawX86MinSD F64_NEG_ZERO_BITS F64_POS_ZERO_BITS ≠ specCanonFMin F64_NEG_ZERO_BITS F64_POS_ZERO_BITS ∧
    rawX86MinSD F64_NEG_ZERO_BITS F64_POS_ZERO_BITS ≠ rawX86MinSD F64_POS_ZERO_BITS F64_NEG_ZERO_BITS := by
  decide

/-- **Negative Control 4b (Raw x86 `MINSD` Swallows or Leaks Non-Canonical NaN)**:
    - `MINSD(x86_ind_nan, 1.0) = 1.0` (swallows NaN completely!)
    - `MINSD(1.0, x86_ind_nan) = 0xfff8000000000000 ≠ 0x7ff8000000000000` (leaks negative NaN sign bit!)
    - `MINSD(1.0, sNaN) = 0x7ff0000000000001 ≠ 0x7ff8000000000000` (leaks non-canonical sNaN payload!) -/
theorem neg_control_raw_minsd_breaks_canonical_nan :
    rawX86MinSD X86_64_IND_NAN_BITS F64_POS_ONE_BITS = F64_POS_ONE_BITS ∧
    rawX86MinSD F64_POS_ONE_BITS X86_64_IND_NAN_BITS = X86_64_IND_NAN_BITS ∧
    rawX86MinSD F64_POS_ONE_BITS X86_64_IND_NAN_BITS ≠ CANON_F64_NAN_BITS ∧
    rawX86MinSD F64_POS_ONE_BITS F64_SNAN_BITS ≠ CANON_F64_NAN_BITS ∧
    lowerX64CanonFMin X86_64_IND_NAN_BITS F64_POS_ONE_BITS = CANON_F64_NAN_BITS ∧
    lowerX64CanonFMin F64_POS_ONE_BITS X86_64_IND_NAN_BITS = CANON_F64_NAN_BITS ∧
    lowerX64CanonFMin F64_POS_ONE_BITS F64_SNAN_BITS = CANON_F64_NAN_BITS := by
  decide

/-! ## Part 5: Master Combined Soundness Theorem -/

/-- **Master Soundness Theorem (`x64_branchless_cmov_nan_master_sound`)**:
    Combines all positive preservation theorems and negative-control boundary witnesses:
    1. 1-target pure diamond `cmp + cmovcc` exact semantic equivalence.
    2. 2-target pure diamond `cmp + 2x cmovcc` exact semantic equivalence.
    3. Canonical-NaN `fmin` / `fmax` branchless `ucomisd + cmovcc` exact equivalence to specification.
    4. Exact bit-for-bit commutativity, `-0.0` vs `+0.0` tie-breaking, and universal `0x7ff8000000000000`
       NaN canonicalization.
    5. Constructive counterexamples showing trapping loads, `rcDup` leaks, `rcDrop` premature frees,
       trapping division, and unguarded raw `minsd` break soundness when guards are omitted. -/
theorem x64_branchless_cmov_nan_master_sound :
    (∀ (site : DiamondSite) (st : MachState),
      isPureArm site.thenArm = true → isPureArm site.elseArm = true → siteRaSafe site →
      evalDiamondCmpCmov site st = evalDiamondBranch site st) ∧
    (∀ (site : DualDiamondSite) (st : MachState),
      isPureArm site.thenArm = true → isPureArm site.elseArm = true → dualSiteRaSafe site →
      evalDualDiamondCmpCmov site st = evalDualDiamondBranch site st) ∧
    (∀ a b : UInt64, lowerX64CanonFMin a b = specCanonFMin a b ∧
                     lowerX64CanonFMax a b = specCanonFMax a b) ∧
    (∀ a b : UInt64, lowerX64CanonFMin a b = lowerX64CanonFMin b a ∧
                     lowerX64CanonFMax a b = lowerX64CanonFMax b a) ∧
    (lowerX64CanonFMin F64_NEG_ZERO_BITS F64_POS_ZERO_BITS = F64_NEG_ZERO_BITS ∧
     lowerX64CanonFMin F64_POS_ZERO_BITS F64_NEG_ZERO_BITS = F64_NEG_ZERO_BITS ∧
     lowerX64CanonFMax F64_NEG_ZERO_BITS F64_POS_ZERO_BITS = F64_POS_ZERO_BITS ∧
     lowerX64CanonFMax F64_POS_ZERO_BITS F64_NEG_ZERO_BITS = F64_POS_ZERO_BITS) ∧
    (∀ a b : UInt64, isNaN a = true ∨ isNaN b = true →
      lowerX64CanonFMin a b = CANON_F64_NAN_BITS ∧
      lowerX64CanonFMax a b = CANON_F64_NAN_BITS) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro site st hpT hpE hra
    exact diamond_branch_equiv_cmp_cmov_single site hpT hpE hra st
  · intro site st hpT hpE hra
    exact diamond_branch_equiv_cmp_cmov_dual site hpT hpE hra st
  · intro a b
    exact ⟨lowerX64CanonFMin_eq_spec a b, lowerX64CanonFMax_eq_spec a b⟩
  · intro a b
    exact ⟨lowerX64CanonFMin_comm a b, lowerX64CanonFMax_comm a b⟩
  · have h := lowerX64CanonFMinMax_signed_zeros
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro a b hnan
    have h := lowerX64CanonFMinMax_nan_canonical a b hnan
    exact ⟨h.1, h.2.1⟩

end ZedVerify.X64BranchlessCmovNanSound

#print axioms ZedVerify.X64BranchlessCmovNanSound.evalCC_invertCC
#print axioms ZedVerify.X64BranchlessCmovNanSound.cmovcc_invertCC
#print axioms ZedVerify.X64BranchlessCmovNanSound.pure_arm_total_mem_rc_inv
#print axioms ZedVerify.X64BranchlessCmovNanSound.diamond_branch_equiv_cmp_cmov_single
#print axioms ZedVerify.X64BranchlessCmovNanSound.diamond_branch_equiv_cmp_cmov_dual
#print axioms ZedVerify.X64BranchlessCmovNanSound.lowerX64CanonFMin_eq_spec
#print axioms ZedVerify.X64BranchlessCmovNanSound.lowerX64CanonFMax_eq_spec
#print axioms ZedVerify.X64BranchlessCmovNanSound.lowerX64CanonFMin_comm
#print axioms ZedVerify.X64BranchlessCmovNanSound.lowerX64CanonFMax_comm
#print axioms ZedVerify.X64BranchlessCmovNanSound.lowerX64CanonFMinMax_signed_zeros
#print axioms ZedVerify.X64BranchlessCmovNanSound.lowerX64CanonFMinMax_nan_canonical
#print axioms ZedVerify.X64BranchlessCmovNanSound.neg_control_trapping_load_breaks_cmov
#print axioms ZedVerify.X64BranchlessCmovNanSound.neg_control_rc_dup_mutates_heap_breaks_cmov
#print axioms ZedVerify.X64BranchlessCmovNanSound.neg_control_rc_drop_premature_free_breaks_cmov
#print axioms ZedVerify.X64BranchlessCmovNanSound.neg_control_sdiv_by_zero_breaks_cmov
#print axioms ZedVerify.X64BranchlessCmovNanSound.neg_control_raw_minsd_breaks_signed_zero_and_comm
#print axioms ZedVerify.X64BranchlessCmovNanSound.neg_control_raw_minsd_breaks_canonical_nan
#print axioms ZedVerify.X64BranchlessCmovNanSound.x64_branchless_cmov_nan_master_sound
