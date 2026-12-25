/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v18b PGO Cold-Stub Outlining, Branch-Probability Hot-Trace Layout,
  and Monotonic Optimistic `rel8`/`rel32` Branch Relaxation Preserving
  Control-Flow and Instruction Semantics
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SuperoptPgoRelaxSound.lean
  Mirrors:
    - zed/backend/x64_full/x64_cold_stubs.zed
        (`ColdStub`, `LowerSt`, `fast_emit_rc_dup_inline`, `fast_emit_rc_drop_inline`,
         `fast_emit_bi_active_guard`, `lower_call_fast`, `lower_br_if_fast`)
    - zed/backend/x64_full/x64_superopt_relax_ext.zed
        (`SinkBlks`, `build_sink_blks`, `plan_cold_sink`, `emit_reordered_blks`)
    - zed/backend/x64_full/pgo_layout.zed
        (`PgoStatus`, `PgoBlockProfile`, `PgoBlockLayout`, `pgo_verify_layout_perm`,
         `pgo_invert_perm`, `pgo_validate_graph_profile`)
    - zed/selfhost/stage1_driver/ir_opt_cold_layout.zed
        (`ColdLayoutStats`, cold-block classification, entry pinning, `@cryptosafe` skip)
    - zed/backend/x64_full/branch_relax.zed
        (`BR_K`, `X64BranchBuf`, `X64RelaxResult`, `x64_disp_fits_rel8`,
         `x64_encode_branch`, `x64_relax_and_emit`, `verify_x64_relaxed`,
         `x64_prune_branch_sites`)
    - zed/backend/x64_full/mach_relax.zed
        (`MachRelaxOut`, post-superopt relaxation bridge & relocation offset remapping)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) covering:

    Part 1 — Machine State, Registers, RFLAGS, Memory, Condition Codes & Instruction Semantics
    Part 2 — Structured CFG with Branch-Probability Weights, Inline Cold Guards & Small-Step Semantics
    Part 3 — v18b PGO Cold-Stub Outlining & Live-Register Save/Restore Simulation
    Part 4 — PGO Branch-Probability Hot-Trace Layout, Polarity Inversion & Peephole Branch Pruning
    Part 5 — Monotonic Optimistic `rel8`/`rel32` Branch Relaxation, Fixed-Point Termination & Optimality
    Part 6 — Byte-Addressed x86-64 Machine Emission, Target Decoding & Operational Simulation
    Part 7 — End-to-End Composed v18b Pipeline Soundness Theorem (`superopt_pgo_relax_e2e_sound`)
    Part 8 — Negative-Control Counterexamples, Executable Positive Witnesses & Zero-Trust Axiom Audit

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/SuperoptPgoRelaxSound.lean
-/

namespace ZedVerify.SuperoptPgoRelaxSound

/-! ============================================================================
    Part 1: Machine State, Registers, RFLAGS, Memory, Condition Codes &
            Instruction Semantics
    ============================================================================ -/

/-- Physical x86-64 general-purpose register identifier (`0..=15`: RAX..R15). -/
abbrev Gpr := Fin 16

/-- Stack frame base pointer (`RBP = 5`) and stack pointer (`RSP = 4`). -/
def REG_RAX : Gpr := ⟨0, by decide⟩
def REG_RCX : Gpr := ⟨1, by decide⟩
def REG_RDX : Gpr := ⟨2, by decide⟩
def REG_RBX : Gpr := ⟨3, by decide⟩
def REG_RSP : Gpr := ⟨4, by decide⟩
def REG_RBP : Gpr := ⟨5, by decide⟩
def REG_RSI : Gpr := ⟨6, by decide⟩
def REG_RDI : Gpr := ⟨7, by decide⟩
def REG_R8  : Gpr := ⟨8, by decide⟩
def REG_R9  : Gpr := ⟨9, by decide⟩
def REG_R10 : Gpr := ⟨10, by decide⟩
def REG_R11 : Gpr := ⟨11, by decide⟩

/-- 4-bit x86-64 `Jcc` condition code (`0..=15`: JO..JG). -/
abbrev CondCode := Fin 16

/-- Standard x86-64 condition code constants matching `zed/backend/x64_full/inst.zed`. -/
def CC_O  : CondCode := ⟨0, by decide⟩
def CC_NO : CondCode := ⟨1, by decide⟩
def CC_B  : CondCode := ⟨2, by decide⟩
def CC_AE : CondCode := ⟨3, by decide⟩
def CC_E  : CondCode := ⟨4, by decide⟩
def CC_NE : CondCode := ⟨5, by decide⟩
def CC_BE : CondCode := ⟨6, by decide⟩
def CC_A  : CondCode := ⟨7, by decide⟩
def CC_S  : CondCode := ⟨8, by decide⟩
def CC_NS : CondCode := ⟨9, by decide⟩
def CC_P  : CondCode := ⟨10, by decide⟩
def CC_NP : CondCode := ⟨11, by decide⟩
def CC_L  : CondCode := ⟨12, by decide⟩
def CC_GE : CondCode := ⟨13, by decide⟩
def CC_LE : CondCode := ⟨14, by decide⟩
def CC_G  : CondCode := ⟨15, by decide⟩

/-- Condition-code polarity inversion (`cc ^^^ 1`), matching `bitXor(a.c, 1)` in `branch_relax.zed`. -/
def invertCc (cc : CondCode) : CondCode :=
  if h : cc.val % 2 = 0 then
    ⟨cc.val + 1, by have := cc.isLt; omega⟩
  else
    ⟨cc.val - 1, by have := cc.isLt; omega⟩

/-- `invertCc` agrees identically with bitwise `Nat.xor cc.val 1` on all 16 condition codes. -/
theorem invertCc_eq_xor (cc : CondCode) : (invertCc cc).val = Nat.xor cc.val 1 := by
  revert cc
  decide

/-- x86-64 architectural RFLAGS subset governing `Jcc` condition evaluation. -/
structure Flags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  pf : Bool
  deriving DecidableEq, Repr

/-- Default cleared RFLAGS. -/
def Flags.zero : Flags := ⟨false, false, false, false, false⟩

/-- Exact x86-64 condition-code evaluation over `Flags`. -/
def evalCond (cc : CondCode) (fl : Flags) : Bool :=
  match cc.val with
  | 0  => fl.of
  | 1  => !fl.of
  | 2  => fl.cf
  | 3  => !fl.cf
  | 4  => fl.zf
  | 5  => !fl.zf
  | 6  => fl.cf || fl.zf
  | 7  => !(fl.cf || fl.zf)
  | 8  => fl.sf
  | 9  => !fl.sf
  | 10 => fl.pf
  | 11 => !fl.pf
  | 12 => fl.sf != fl.of
  | 13 => !(fl.sf != fl.of)
  | 14 => fl.zf || (fl.sf != fl.of)
  | _  => !(fl.zf || (fl.sf != fl.of))

/-- `invertCc` is an involution on all 16 x86-64 condition codes. -/
theorem invertCc_involutive (cc : CondCode) : invertCc (invertCc cc) = cc := by
  revert cc
  decide

/-- `invertCc` never fixes a condition code. -/
theorem invertCc_ne_self (cc : CondCode) : invertCc cc ≠ cc := by
  revert cc
  decide

/-- Evaluating an inverted condition code produces the exact boolean negation. -/
theorem evalCond_invertCc (cc : CondCode) (fl : Flags) :
    evalCond (invertCc cc) fl = !evalCond cc fl := by
  rcases fl with ⟨zf, sf, of, cf, pf⟩
  revert cc zf sf of cf pf
  decide

/-- Register file mapping each 64-bit GPR to a signed integer value. -/
abbrev RegFile := Gpr → Int

/-- Update a single register in `RegFile`. -/
def RegFile.set (rf : RegFile) (r : Gpr) (v : Int) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem RegFile.set_eq (rf : RegFile) (r : Gpr) (v : Int) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (r r' : Gpr) (v : Int) (hne : r' ≠ r) :
    (rf.set r v) r' = rf r' := by
  simp [RegFile.set, hne]

/-- Word-addressed linear memory mapping signed addresses to 64-bit values. -/
abbrev Mem := Int → Int

/-- Update a single memory address in `Mem`. -/
def Mem.set (m : Mem) (addr : Int) (v : Int) : Mem :=
  fun a => if a = addr then v else m a

theorem Mem.set_eq (m : Mem) (addr : Int) (v : Int) :
    (m.set addr v) addr = v := by
  simp [Mem.set]

theorem Mem.set_ne (m : Mem) (addr a : Int) (v : Int) (hne : a ≠ addr) :
    (m.set addr v) a = m a := by
  simp [Mem.set, hne]

/-- Runtime symbol identifier for cold slow-path calls (e.g., `s1_rc_drop`, `s1_int_add_slow`). -/
abbrev SymId := Nat

/-- Architectural machine state (registers, RFLAGS, memory, termination status). -/
structure MachState where
  regs     : RegFile
  flags    : Flags
  mem      : Mem
  halted   : Bool
  retVal   : Int
  trapped  : Bool
  trapCode : Nat

/-- Initial running machine state with given registers and memory. -/
def MachState.init (regs : RegFile) (mem : Mem) : MachState :=
  { regs := regs
    flags := Flags.zero
    mem := mem
    halted := false
    retVal := 0
    trapped := false
    trapCode := 0 }

/-- Flags computed from signed comparison `a - b` (exact mathematical model for `cmp`/`sub`). -/
def flagsOfCmp (a b : Int) : Flags :=
  { zf := decide (a = b)
    sf := decide (a < b)
    of := false
    cf := decide (a < b)
    pf := decide ((a - b) % 2 = 0) }

/-- Flags computed from `test a, b` (`a == 0` when `a = b`, modeling `test rp, rp`). -/
def flagsOfTest (a b : Int) : Flags :=
  let v := if a = b then a else a * b
  { zf := decide (v = 0)
    sf := decide (v < 0)
    of := false
    cf := false
    pf := decide (v % 2 = 0) }

/-- Abstract external runtime effect of invoking a cold runtime helper `sym(argVal, mem)`.
    Returns `(newMem, clobberValFn, didTrap, trapCode)`.
    Crucially, a well-behaved runtime helper does NOT modify the caller's saved cold-stub
    spill area `[frameBase, frameBase + 8 * saveCount)` — formalized via `RuntimeFrameSafe`. -/
structure RuntimeEnv where
  callEffect : SymId → Int → Mem → Mem × (Gpr → Int) × Bool × Nat

/-- Predicate stating that runtime symbol `sym` leaves caller cold-stub save slots untouched. -/
def RuntimeFrameSafe (env : RuntimeEnv) (sym : SymId) (frameLo frameHi : Int) : Prop :=
  ∀ (argVal : Int) (m : Mem) (addr : Int),
    frameLo ≤ addr → addr < frameHi →
    (env.callEffect sym argVal m).1 addr = m addr

/-- Predicate stating that a runtime helper's effect depends only on memory outside the
    caller's cold-stub save region (so saving registers into `[frameLo, frameHi)` does not
    perturb the cold call's observable result on non-frame memory). -/
def RuntimeFrameIndep (env : RuntimeEnv) (sym : SymId) (frameLo frameHi : Int) : Prop :=
  ∀ (argVal : Int) (m₁ m₂ : Mem),
    (∀ a, (a < frameLo ∨ frameHi ≤ a) → m₁ a = m₂ a) →
    let r₁ := env.callEffect sym argVal m₁
    let r₂ := env.callEffect sym argVal m₂
    (∀ a, (a < frameLo ∨ frameHi ≤ a) → r₁.1 a = r₂.1 a) ∧
    r₁.2.1 = r₂.2.1 ∧ r₁.2.2.1 = r₂.2.2.1 ∧ r₁.2.2.2 = r₂.2.2.2

/-- Non-branching x86-64 machine instructions mirroring `zed/backend/x64_full/inst.zed`
    and `x64_cold_stubs.zed`. -/
inductive Instr where
  | nop
  | movRR       (dst src : Gpr)
  | movImm      (dst : Gpr) (imm : Int)
  | addRR       (dst src : Gpr)
  | subRR       (dst src : Gpr)
  | addImm      (dst : Gpr) (imm : Int)
  | subImm      (dst : Gpr) (imm : Int)
  | cmpRR       (a b : Gpr)
  | cmpImm      (a : Gpr) (imm : Int)
  | testRR      (a b : Gpr)
  | loadMem     (dst base : Gpr) (disp : Int)
  | storeMem    (base src : Gpr) (disp : Int)
  | saveRegs    (regs : List Gpr) (baseDisp : Int)
  | restoreRegs (regs : List Gpr) (baseDisp : Int)
  | coldCall    (sym : SymId) (arg : Gpr) (clobbers : List Gpr)
  | trap        (code : Nat)
  deriving DecidableEq, Repr

/-- Save a list of registers into consecutive 8-byte stack slots `[rbp + baseDisp + 8*i]`. -/
def saveRegList (rf : RegFile) (rbpVal baseDisp : Int) : List Gpr → Nat → Mem → Mem
  | [], _, m => m
  | r :: rs, idx, m =>
      let m' := m.set (rbpVal + baseDisp + ((8 * idx : Nat) : Int)) (rf r)
      saveRegList rf rbpVal baseDisp rs (idx + 1) m'

/-- Restore a list of registers from consecutive 8-byte stack slots `[rbp + baseDisp + 8*i]`. -/
def restoreRegList (m : Mem) (rbpVal baseDisp : Int) : List Gpr → Nat → RegFile → RegFile
  | [], _, rf => rf
  | r :: rs, idx, rf =>
      let rf' := rf.set r (m (rbpVal + baseDisp + ((8 * idx : Nat) : Int)))
      restoreRegList m rbpVal baseDisp rs (idx + 1) rf'

/-- Apply caller-saved register clobbers from a runtime call. -/
def applyClobbers (rf : RegFile) (clobVal : Gpr → Int) : List Gpr → RegFile
  | [] => rf
  | r :: rs => applyClobbers (rf.set r (clobVal r)) clobVal rs

/-- Single-instruction operational semantics over `MachState`. -/
def execInstr (env : RuntimeEnv) (ins : Instr) (st : MachState) : MachState :=
  if st.halted || st.trapped then st
  else match ins with
  | .nop => st
  | .movRR dst src =>
      { st with regs := st.regs.set dst (st.regs src) }
  | .movImm dst imm =>
      { st with regs := st.regs.set dst imm }
  | .addRR dst src =>
      let res := st.regs dst + st.regs src
      { st with regs := st.regs.set dst res, flags := flagsOfCmp res 0 }
  | .subRR dst src =>
      let res := st.regs dst - st.regs src
      { st with regs := st.regs.set dst res, flags := flagsOfCmp (st.regs dst) (st.regs src) }
  | .addImm dst imm =>
      let res := st.regs dst + imm
      { st with regs := st.regs.set dst res, flags := flagsOfCmp res 0 }
  | .subImm dst imm =>
      let res := st.regs dst - imm
      { st with regs := st.regs.set dst res, flags := flagsOfCmp (st.regs dst) imm }
  | .cmpRR a b =>
      { st with flags := flagsOfCmp (st.regs a) (st.regs b) }
  | .cmpImm a imm =>
      { st with flags := flagsOfCmp (st.regs a) imm }
  | .testRR a b =>
      { st with flags := flagsOfTest (st.regs a) (st.regs b) }
  | .loadMem dst base disp =>
      { st with regs := st.regs.set dst (st.mem (st.regs base + disp)) }
  | .storeMem base src disp =>
      { st with mem := st.mem.set (st.regs base + disp) (st.regs src) }
  | .saveRegs regs baseDisp =>
      { st with mem := saveRegList st.regs (st.regs REG_RBP) baseDisp regs 0 st.mem }
  | .restoreRegs regs baseDisp =>
      { st with regs := restoreRegList st.mem (st.regs REG_RBP) baseDisp regs 0 st.regs }
  | .coldCall sym arg clobbers =>
      let (m', clobVal, didTrap, tCode) := env.callEffect sym (st.regs arg) st.mem
      if didTrap then
        { st with mem := m', trapped := true, trapCode := tCode }
      else
        { st with regs := applyClobbers st.regs clobVal clobbers, mem := m' }
  | .trap code =>
      { st with trapped := true, trapCode := code }

/-- Execute a sequential list of instructions. -/
def execInstrs (env : RuntimeEnv) : List Instr → MachState → MachState
  | [], st => st
  | i :: is, st => execInstrs env is (execInstr env i st)

@[simp] theorem execInstrs_nil (env : RuntimeEnv) (st : MachState) :
    execInstrs env [] st = st := rfl

@[simp] theorem execInstrs_cons (env : RuntimeEnv) (i : Instr) (is : List Instr) (st : MachState) :
    execInstrs env (i :: is) st = execInstrs env is (execInstr env i st) := rfl

theorem execInstrs_append (env : RuntimeEnv) (xs ys : List Instr) (st : MachState) :
    execInstrs env (xs ++ ys) st = execInstrs env ys (execInstrs env xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem execInstr_nop (env : RuntimeEnv) (st : MachState) :
    execInstr env .nop st = st := by
  unfold execInstr
  cases st.halted <;> cases st.trapped <;> rfl

theorem execInstr_halted (env : RuntimeEnv) (ins : Instr) (st : MachState)
    (h : st.halted = true) : execInstr env ins st = st := by
  simp [execInstr, h]

theorem execInstr_trapped (env : RuntimeEnv) (ins : Instr) (st : MachState)
    (h : st.trapped = true) : execInstr env ins st = st := by
  simp [execInstr, h]

/-- `saveRegList` only writes to addresses in `[rbpVal + baseDisp + 8*idx, rbpVal + baseDisp + 8*(idx + len))`. -/
theorem saveRegList_outside (rf : RegFile) (rbpVal baseDisp : Int)
    (rs : List Gpr) (idx : Nat) (m : Mem) (a : Int)
    (hOut : a < rbpVal + baseDisp + ((8 * idx : Nat) : Int) ∨
            rbpVal + baseDisp + ((8 * (idx + rs.length) : Nat) : Int) ≤ a) :
    saveRegList rf rbpVal baseDisp rs idx m a = m a := by
  induction rs generalizing idx m with
  | nil => rfl
  | cons r rs ih =>
      simp only [saveRegList, List.length_cons] at hOut ⊢
      have hne : a ≠ rbpVal + baseDisp + ((8 * idx : Nat) : Int) := by omega
      have hOut' : a < rbpVal + baseDisp + ((8 * (idx + 1) : Nat) : Int) ∨
                   rbpVal + baseDisp + ((8 * (idx + 1 + rs.length) : Nat) : Int) ≤ a := by
        cases hOut with
        | inl hlt => left; omega
        | inr hge => right; omega
      rw [ih (idx + 1) (m.set (rbpVal + baseDisp + ((8 * idx : Nat) : Int)) (rf r)) hOut']
      exact Mem.set_ne m _ a _ hne

/-- Reading back the `k`-th slot written by `saveRegList` recovers `rf r` exactly. -/
theorem saveRegList_lookup (rf : RegFile) (rbpVal baseDisp : Int)
    (rs : List Gpr) (idx : Nat) (m : Mem) (k : Nat) (hk : k < rs.length) :
    saveRegList rf rbpVal baseDisp rs idx m
      (rbpVal + baseDisp + ((8 * (idx + k) : Nat) : Int)) = rf rs[k] := by
  induction rs generalizing idx m k with
  | nil => cases hk
  | cons r rs ih =>
      cases k with
      | zero =>
          simp only [saveRegList, Nat.add_zero, List.getElem_cons_zero]
          have hOut : rbpVal + baseDisp + ((8 * idx : Nat) : Int) <
                        rbpVal + baseDisp + ((8 * (idx + 1) : Nat) : Int) ∨
                      rbpVal + baseDisp + ((8 * (idx + 1 + rs.length) : Nat) : Int) ≤
                        rbpVal + baseDisp + ((8 * idx : Nat) : Int) := by
            left; omega
          rw [saveRegList_outside rf rbpVal baseDisp rs (idx + 1) _ _ hOut]
          exact Mem.set_eq m _ _
      | succ k' =>
          simp only [saveRegList, List.getElem_cons_succ]
          have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
          have heq : idx + (k' + 1) = (idx + 1) + k' := by omega
          rw [heq]
          exact ih (idx + 1) _ k' hk'

/-- `restoreRegList` does not modify registers outside `rs`. -/
theorem restoreRegList_not_mem (m : Mem) (rbpVal baseDisp : Int)
    (rs : List Gpr) (idx : Nat) (rf : RegFile) (x : Gpr) (hNot : x ∉ rs) :
    restoreRegList m rbpVal baseDisp rs idx rf x = rf x := by
  induction rs generalizing idx rf with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.mem_cons, not_or] at hNot
      simp only [restoreRegList]
      rw [ih (idx + 1) _ hNot.2]
      exact RegFile.set_ne rf r x _ hNot.1

/-- `restoreRegList` restores every register in a duplicate-free `rs` from its corresponding slot. -/
theorem restoreRegList_lookup (m : Mem) (rbpVal baseDisp : Int)
    (rs : List Gpr) (idx : Nat) (rf : RegFile) (hNodup : rs.Nodup)
    (k : Nat) (hk : k < rs.length) :
    restoreRegList m rbpVal baseDisp rs idx rf rs[k] =
      m (rbpVal + baseDisp + ((8 * (idx + k) : Nat) : Int)) := by
  induction rs generalizing idx rf k with
  | nil => cases hk
  | cons r rs ih =>
      have hNotIn : r ∉ rs := (List.nodup_cons.mp hNodup).1
      have hNodup' : rs.Nodup := (List.nodup_cons.mp hNodup).2
      cases k with
      | zero =>
          simp only [restoreRegList, Nat.add_zero, List.getElem_cons_zero]
          rw [restoreRegList_not_mem m rbpVal baseDisp rs (idx + 1) _ r hNotIn]
          exact RegFile.set_eq rf r _
      | succ k' =>
          simp only [restoreRegList, List.getElem_cons_succ]
          have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
          have heq : idx + (k' + 1) = (idx + 1) + k' := by omega
          rw [heq]
          exact ih (idx + 1) _ hNodup' k' hk'

/-- `applyClobbers` leaves every register not in `clobbers` unchanged. -/
theorem applyClobbers_not_mem (rf : RegFile) (clobVal : Gpr → Int)
    (clobbers : List Gpr) (x : Gpr) (hNot : x ∉ clobbers) :
    applyClobbers rf clobVal clobbers x = rf x := by
  induction clobbers generalizing rf with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.mem_cons, not_or] at hNot
      simp only [applyClobbers]
      rw [ih _ hNot.2]
      exact RegFile.set_ne rf r x _ hNot.1

/-- Key Cold-Stub Register Preservation Theorem:
    Executing `[saveRegs live baseDisp, coldCall sym arg clobbers, restoreRegs live baseDisp]`
    when `REG_RBP ∉ clobbers`, `live` is duplicate-free, and the runtime helper is frame-safe
    preserves EVERY register in `live` identically on non-trapping calls! -/
theorem save_call_restore_preserves_live_regs
    (env : RuntimeEnv) (st : MachState) (live clobbers : List Gpr)
    (sym : SymId) (arg : Gpr) (baseDisp : Int)
    (hRun : st.halted = false ∧ st.trapped = false)
    (hNodup : live.Nodup)
    (hRbp : REG_RBP ∉ clobbers)
    (hSafe : RuntimeFrameSafe env sym
      (st.regs REG_RBP + baseDisp)
      (st.regs REG_RBP + baseDisp + ((8 * live.length : Nat) : Int)))
    (r : Gpr) (hLive : r ∈ live) :
    let st' := execInstrs env
      [.saveRegs live baseDisp, .coldCall sym arg clobbers, .restoreRegs live baseDisp] st
    st'.trapped = false → st'.regs r = st.regs r := by
  intro st' hNoTrap
  have hmem : ∃ k, ∃ (hk : k < live.length), live[k] = r := List.getElem_of_mem hLive
  rcases hmem with ⟨k, hk, hkr⟩
  subst hkr
  rcases env with ⟨callFn⟩
  dsimp only [st', execInstrs, execInstr, RuntimeFrameSafe] at hNoTrap hSafe ⊢
  simp only [hRun.1, hRun.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hNoTrap ⊢
  let m1 := saveRegList st.regs (st.regs REG_RBP) baseDisp live 0 st.mem
  revert hNoTrap
  cases hCall : callFn sym (st.regs arg) m1 with
  | mk m' rest =>
    rcases rest with ⟨clobVal, didTrap, tCode⟩
    intro hNoTrap
    cases didTrap with
  | true =>
      simp at hNoTrap
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hNoTrap ⊢
      have hRbpEq : applyClobbers st.regs clobVal clobbers REG_RBP = st.regs REG_RBP :=
        applyClobbers_not_mem st.regs clobVal clobbers REG_RBP hRbp
      rw [hRbpEq]
      rw [restoreRegList_lookup m' (st.regs REG_RBP) baseDisp live 0 _ hNodup k hk]
      have hLo : st.regs REG_RBP + baseDisp ≤
                 st.regs REG_RBP + baseDisp + ((8 * (0 + k) : Nat) : Int) := by omega
      have hHi : st.regs REG_RBP + baseDisp + ((8 * (0 + k) : Nat) : Int) <
                 st.regs REG_RBP + baseDisp + ((8 * live.length : Nat) : Int) := by omega
      have hPres := hSafe (st.regs arg) m1
        (st.regs REG_RBP + baseDisp + ((8 * (0 + k) : Nat) : Int)) hLo hHi
      rw [hCall] at hPres
      dsimp only at hPres
      rw [hPres]
      exact saveRegList_lookup st.regs (st.regs REG_RBP) baseDisp live 0 st.mem k hk

/-- Two machine states are observably equivalent outside a caller's cold-stub save region
    `[frameLo, frameHi)` and on a set of live registers `live` (or all non-clobbered registers). -/
def StateObsEq (live : List Gpr) (frameLo frameHi : Int) (s₁ s₂ : MachState) : Prop :=
  s₁.halted = s₂.halted ∧
  s₁.retVal = s₂.retVal ∧
  s₁.trapped = s₂.trapped ∧
  s₁.trapCode = s₂.trapCode ∧
  s₁.flags = s₂.flags ∧
  (∀ r, r ∈ live → s₁.regs r = s₂.regs r) ∧
  (∀ a, (a < frameLo ∨ frameHi ≤ a) → s₁.mem a = s₂.mem a)

theorem StateObsEq.refl (live : List Gpr) (lo hi : Int) (s : MachState) :
    StateObsEq live lo hi s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem StateObsEq.symm {live : List Gpr} {lo hi : Int} {s₁ s₂ : MachState}
    (h : StateObsEq live lo hi s₁ s₂) : StateObsEq live lo hi s₂ s₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
   fun r hr => (h.2.2.2.2.2.1 r hr).symm,
   fun a ha => (h.2.2.2.2.2.2 a ha).symm⟩

theorem StateObsEq.trans {live : List Gpr} {lo hi : Int} {s₁ s₂ s₃ : MachState}
    (h₁ : StateObsEq live lo hi s₁ s₂) (h₂ : StateObsEq live lo hi s₂ s₃) :
    StateObsEq live lo hi s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
   h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
   fun r hr => (h₁.2.2.2.2.2.1 r hr).trans (h₂.2.2.2.2.2.1 r hr),
   fun a ha => (h₁.2.2.2.2.2.2 a ha).trans (h₂.2.2.2.2.2.2 a ha)⟩

/-! ============================================================================
    Part 2: Structured CFG with Branch-Probability Weights, Inline Cold Guards
            & Small-Step Operational Semantics
    ============================================================================ -/

/-- Logical CFG basic-block identifier (invariant under physical layout reordering). -/
abbrev BlockId := Nat

/-- Profile-guided branch probability in per-mille (`0..=1000`). -/
abbrev BranchProb := Nat

/-- CFG block terminator with optional PGO branch-probability annotation. -/
inductive Term where
  | jmp      (tgt : BlockId)
  | jcc      (cc : CondCode) (taken fall : BlockId) (takenProb : BranchProb)
  | ret      (reg : Gpr)
  | trapTerm (code : Nat)
  deriving DecidableEq, Repr

/-- Specification of a cold slow-path call (e.g. `ir_rc_drop_inline`, `ir_int_rc_guard`,
    or `ir_cold_call` in `zed/backend/x64_full/x64_cold_stubs.zed`). -/
structure ColdCallSpec where
  sym      : SymId
  arg      : Gpr
  clobbers : List Gpr
  liveSave : List Gpr
  baseDisp : Int
  deriving DecidableEq, Repr

/-- Basic-block body before cold-stub outlining: either plain straight-line instructions
    or a fast-path check guarding an inline cold slow-path call followed by `fastPost`. -/
inductive BlockBody where
  | plain   (instrs : List Instr)
  | guarded (pre : List Instr) (slowCond : CondCode) (slow : ColdCallSpec) (post : List Instr)
  deriving DecidableEq, Repr

/-- A CFG basic block with logical identifier, body, terminator, and coldness flag. -/
structure CfgBlock where
  id     : BlockId
  body   : BlockBody
  term   : Term
  isCold : Bool
  deriving DecidableEq, Repr

/-- A CFG function prior to v18b cold-stub outlining and PGO layout. -/
structure CfgFunc where
  blocks     : List CfgBlock
  entry      : BlockId
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Lookup a basic block by logical `BlockId`. -/
def CfgFunc.getBlock (fn : CfgFunc) (bid : BlockId) : Option CfgBlock :=
  fn.blocks.find? (fun b => b.id == bid)

/-- Evaluate a `BlockBody` on `MachState`.
    For a guarded body, `pre` runs first; if `evalCond slowCond flags` is true,
    the cold slow-path call executes (with live-register save/restore) before `post`;
    otherwise `post` executes directly on the hot fast path. -/
def execBlockBody (env : RuntimeEnv) (body : BlockBody) (st : MachState) : MachState :=
  match body with
  | .plain instrs => execInstrs env instrs st
  | .guarded pre slowCond slow post =>
      let st1 := execInstrs env pre st
      if st1.halted || st1.trapped then st1
      else if evalCond slowCond st1.flags then
        let st2 := execInstrs env
          [.saveRegs slow.liveSave slow.baseDisp,
           .coldCall slow.sym slow.arg slow.clobbers,
           .restoreRegs slow.liveSave slow.baseDisp] st1
        execInstrs env post st2
      else
        execInstrs env post st1

/-- Outcome of executing a terminator: either continue at `nextBlk` or terminate (`none`). -/
def evalTerm (t : Term) (st : MachState) : Option BlockId × MachState :=
  if st.halted || st.trapped then (none, st)
  else match t with
  | .jmp tgt => (some tgt, st)
  | .jcc cc taken fall _ =>
      if evalCond cc st.flags then (some taken, st) else (some fall, st)
  | .ret reg =>
      (none, { st with halted := true, retVal := st.regs reg })
  | .trapTerm code =>
      (none, { st with trapped := true, trapCode := code })

/-- Small-step operational semantics for `CfgFunc` over `(Option BlockId × MachState)`.
    `some bid` means execution is about to enter block `bid`; `none` means halted or trapped. -/
inductive CfgStep (env : RuntimeEnv) (fn : CfgFunc) :
    (Option BlockId × MachState) → (Option BlockId × MachState) → Prop where
  | execBlock
      (bid : BlockId) (blk : CfgBlock) (st st1 st2 : MachState) (nxt : Option BlockId)
      (hGet : fn.getBlock bid = some blk)
      (hRun : st.halted = false ∧ st.trapped = false)
      (hBody : st1 = execBlockBody env blk.body st)
      (hTerm : evalTerm blk.term st1 = (nxt, st2)) :
      CfgStep env fn (some bid, st) (nxt, st2)

/-- Reflexive-transitive closure (multi-step execution) of `CfgStep`. -/
inductive CfgSteps (env : RuntimeEnv) (fn : CfgFunc) :
    (Option BlockId × MachState) → (Option BlockId × MachState) → Prop where
  | refl (s : Option BlockId × MachState) : CfgSteps env fn s s
  | step {s₁ s₂ s₃ : Option BlockId × MachState}
      (h1 : CfgStep env fn s₁ s₂) (h2 : CfgSteps env fn s₂ s₃) :
      CfgSteps env fn s₁ s₃

/-- `CfgStep` is strictly deterministic. -/
theorem cfgStep_deterministic (env : RuntimeEnv) (fn : CfgFunc)
    {s s₁ s₂ : Option BlockId × MachState}
    (h₁ : CfgStep env fn s s₁) (h₂ : CfgStep env fn s s₂) : s₁ = s₂ := by
  cases h₁ with
  | execBlock bid blk st st1a st2a nxta hGeta _ hBodya hTerma =>
    cases h₂ with
    | execBlock _ blk' _ st1b st2b nxtb hGetb _ hBodyb hTermb =>
      rw [hGeta] at hGetb
      injection hGetb with hBlk
      subst hBlk
      subst hBodya
      subst hBodyb
      rw [hTerma] at hTermb
      injection hTermb with hNxt hSt
      subst hNxt
      subst hSt
      rfl

theorem CfgSteps.trans {env : RuntimeEnv} {fn : CfgFunc}
    {s₁ s₂ s₃ : Option BlockId × MachState}
    (h₁ : CfgSteps env fn s₁ s₂) (h₂ : CfgSteps env fn s₂ s₃) :
    CfgSteps env fn s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- `evalTerm` ignores branch-probability annotations (`takenProb`). -/
theorem evalTerm_prob_irrelevant (cc : CondCode) (taken fall : BlockId)
    (p₁ p₂ : BranchProb) (st : MachState) :
    evalTerm (.jcc cc taken fall p₁) st = evalTerm (.jcc cc taken fall p₂) st := by
  unfold evalTerm
  cases st.halted <;> cases st.trapped <;> rfl

/-- `evalTerm` is invariant under inverting the condition code and swapping `taken`/`fall`. -/
theorem evalTerm_invert_swap (cc : CondCode) (taken fall : BlockId)
    (p₁ p₂ : BranchProb) (st : MachState) :
    evalTerm (.jcc (invertCc cc) fall taken p₂) st = evalTerm (.jcc cc taken fall p₁) st := by
  unfold evalTerm
  cases st.halted <;> cases st.trapped
  · simp [evalCond_invertCc]
    cases evalCond cc st.flags <;> rfl
  · rfl
  · rfl
  · rfl

/-! ============================================================================
    Part 3: v18b PGO Cold-Stub Outlining & Live-Register Save/Restore Simulation
            (Mirrors `zed/backend/x64_full/x64_cold_stubs.zed` &
             `zed/backend/x64_full/x64_superopt_relax_ext.zed`)
    ============================================================================ -/

/-- A lowered CFG basic block with purely straight-line instructions (all inline cold
    guards have been outlined into post-epilogue cold stubs). -/
structure PlainBlock where
  id     : BlockId
  instrs : List Instr
  term   : Term
  isCold : Bool
  deriving DecidableEq, Repr

/-- A plain CFG function produced by v18b cold-stub outlining.
    `numHot` marks the hot/cold block-ID boundary: every outlined cold stub has `id ≥ numHot`. -/
structure PlainCfg where
  blocks     : List PlainBlock
  entry      : BlockId
  numHot     : Nat
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Lookup a `PlainBlock` by logical `BlockId`. -/
def PlainCfg.getBlock (cfg : PlainCfg) (bid : BlockId) : Option PlainBlock :=
  cfg.blocks.find? (fun b => b.id == bid)

/-- Small-step operational semantics for `PlainCfg`. -/
inductive PlainStep (env : RuntimeEnv) (cfg : PlainCfg) :
    (Option BlockId × MachState) → (Option BlockId × MachState) → Prop where
  | execBlock
      (bid : BlockId) (blk : PlainBlock) (st st1 st2 : MachState) (nxt : Option BlockId)
      (hGet : cfg.getBlock bid = some blk)
      (hRun : st.halted = false ∧ st.trapped = false)
      (hBody : st1 = execInstrs env blk.instrs st)
      (hTerm : evalTerm blk.term st1 = (nxt, st2)) :
      PlainStep env cfg (some bid, st) (nxt, st2)

/-- Multi-step operational semantics for `PlainCfg`. -/
inductive PlainSteps (env : RuntimeEnv) (cfg : PlainCfg) :
    (Option BlockId × MachState) → (Option BlockId × MachState) → Prop where
  | refl (s : Option BlockId × MachState) : PlainSteps env cfg s s
  | step {s₁ s₂ s₃ : Option BlockId × MachState}
      (h1 : PlainStep env cfg s₁ s₂) (h2 : PlainSteps env cfg s₂ s₃) :
      PlainSteps env cfg s₁ s₃

theorem PlainSteps.trans {env : RuntimeEnv} {cfg : PlainCfg}
    {s₁ s₂ s₃ : Option BlockId × MachState}
    (h₁ : PlainSteps env cfg s₁ s₂) (h₂ : PlainSteps env cfg s₂ s₃) :
    PlainSteps env cfg s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- `PlainStep` is strictly deterministic. -/
theorem plainStep_deterministic (env : RuntimeEnv) (cfg : PlainCfg)
    {s s₁ s₂ : Option BlockId × MachState}
    (h₁ : PlainStep env cfg s s₁) (h₂ : PlainStep env cfg s s₂) : s₁ = s₂ := by
  cases h₁ with
  | execBlock bid blk st st1a st2a nxta hGeta _ hBodya hTerma =>
    cases h₂ with
    | execBlock _ blk' _ st1b st2b nxtb hGetb _ hBodyb hTermb =>
      rw [hGeta] at hGetb
      injection hGetb with hBlk
      subst hBlk
      subst hBodya
      subst hBodyb
      rw [hTerma] at hTermb
      injection hTermb with hNxt hSt
      subst hNxt
      subst hSt
      rfl

/-- Default cold-branch probability (1% = 10 per-mille) assigned to outlined cold-stub edges. -/
def COLD_STUB_PROB : BranchProb := 10

/-- Cold-stub instruction sequence mirroring `emit_cold_save_regs` + call + restore in
    `zed/backend/x64_full/x64_cold_stubs.zed`. -/
def coldStubInstrs (slow : ColdCallSpec) : List Instr :=
  [.saveRegs slow.liveSave slow.baseDisp,
   .coldCall slow.sym slow.arg slow.clobbers,
   .restoreRegs slow.liveSave slow.baseDisp]

/-- Structural relation specifying that `out : PlainCfg` is a valid v18b cold-stub outlining
    of `fn : CfgFunc`:
    - Entry block is preserved (`out.entry = fn.entry`) and `@cryptosafe` flag is preserved.
    - Every plain block in `fn` appears verbatim in `out`.
    - Every guarded block in `fn` is split into:
      1. Hot head block `b.id` running `pre` and branching `jcc slowCond stubId resumeId 10`,
      2. Hot resume block `resumeId` running `post` and original `b.term`,
      3. Post-epilogue cold stub block `stubId ≥ out.numHot` (`isCold = true`) running
         `coldStubInstrs slow` and jumping unconditionally back to `resumeId`.
    - For `@cryptosafe` functions, no cold stub outlining is permitted (`out.blocks` contains
      no newly synthesized cold stubs for guarded blocks; guarded blocks are rejected or absent). -/
structure OutlineRel (fn : CfgFunc) (out : PlainCfg) : Prop where
  entry_eq : out.entry = fn.entry
  crypto_eq : out.cryptosafe = fn.cryptosafe
  plain_preserved :
    ∀ bid instrs term isCold,
      fn.getBlock bid = some ⟨bid, .plain instrs, term, isCold⟩ →
      out.getBlock bid = some ⟨bid, instrs, term, isCold⟩
  guarded_outlined :
    ∀ bid pre slowCond slow post term isCold,
      fn.getBlock bid = some ⟨bid, .guarded pre slowCond slow post, term, isCold⟩ →
      ∃ resumeId stubId,
        stubId ≥ out.numHot ∧
        out.getBlock bid = some ⟨bid, pre, .jcc slowCond stubId resumeId COLD_STUB_PROB, isCold⟩ ∧
        out.getBlock resumeId = some ⟨resumeId, post, term, isCold⟩ ∧
        out.getBlock stubId = some ⟨stubId, coldStubInstrs slow, .jmp resumeId, true⟩

/-- Helper: `execInstrs` preserves `halted = true` and `trapped = true`. -/
theorem execInstrs_halted (env : RuntimeEnv) (is : List Instr) (st : MachState)
    (h : st.halted = true) : execInstrs env is st = st := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih =>
      simp only [execInstrs_cons, execInstr_halted env i st h]
      exact ih st h

theorem execInstrs_trapped (env : RuntimeEnv) (is : List Instr) (st : MachState)
    (h : st.trapped = true) : execInstrs env is st = st := by
  induction is generalizing st with
  | nil => rfl
  | cons i is ih =>
      simp only [execInstrs_cons, execInstr_trapped env i st h]
      exact ih st h

/-- Helper: if `st1` is already halted or trapped, `evalTerm` returns `(none, st1)`. -/
theorem evalTerm_stopped (t : Term) (st : MachState)
    (h : (st.halted || st.trapped) = true) : evalTerm t st = (none, st) := by
  unfold evalTerm
  simp [h]

/-- Plain-block 1-step exact simulation under `OutlineRel`. -/
theorem outline_plain_step_exact (env : RuntimeEnv) {fn : CfgFunc} {out : PlainCfg}
    (hRel : OutlineRel fn out)
    (bid : BlockId) (instrs : List Instr) (term : Term) (isCold : Bool)
    (st st2 : MachState) (nxt : Option BlockId)
    (hGet : fn.getBlock bid = some ⟨bid, .plain instrs, term, isCold⟩)
    (hRun : st.halted = false ∧ st.trapped = false)
    (hTerm : evalTerm term (execInstrs env instrs st) = (nxt, st2)) :
    PlainSteps env out (some bid, st) (nxt, st2) := by
  have hOut := hRel.plain_preserved bid instrs term isCold hGet
  exact .step (.execBlock bid _ st _ st2 nxt hOut hRun rfl hTerm) (.refl _)

/-- Guarded-block fast-path simulation under `OutlineRel`:
    when `evalCond slowCond st1.flags = false` and `st1` is still running, the outlined
    function executes `hot head -> resume block` in 2 steps without entering the cold stub,
    yielding the exact same `(nxt, st2)`. -/
theorem outline_fast_path_exact (env : RuntimeEnv) {fn : CfgFunc} {out : PlainCfg}
    (hRel : OutlineRel fn out)
    (bid : BlockId) (pre : List Instr) (slowCond : CondCode) (slow : ColdCallSpec)
    (post : List Instr) (term : Term) (isCold : Bool)
    (st st2 : MachState) (nxt : Option BlockId)
    (hGet : fn.getBlock bid = some ⟨bid, .guarded pre slowCond slow post, term, isCold⟩)
    (hRun : st.halted = false ∧ st.trapped = false)
    (hSt1Run : (execInstrs env pre st).halted = false ∧ (execInstrs env pre st).trapped = false)
    (hFast : evalCond slowCond (execInstrs env pre st).flags = false)
    (hTerm : evalTerm term (execInstrs env post (execInstrs env pre st)) = (nxt, st2)) :
    PlainSteps env out (some bid, st) (nxt, st2) := by
  rcases hRel.guarded_outlined bid pre slowCond slow post term isCold hGet with
    ⟨resumeId, stubId, _, hHead, hRes, _⟩
  have hHeadTerm :
      evalTerm (.jcc slowCond stubId resumeId COLD_STUB_PROB) (execInstrs env pre st) =
      (some resumeId, execInstrs env pre st) := by
    unfold evalTerm
    simp [hSt1Run.1, hSt1Run.2, hFast]
  have step1 : PlainStep env out (some bid, st) (some resumeId, execInstrs env pre st) :=
    .execBlock bid _ st _ _ (some resumeId) hHead hRun rfl hHeadTerm
  have step2 : PlainStep env out (some resumeId, execInstrs env pre st) (nxt, st2) :=
    .execBlock resumeId _ _ _ st2 nxt hRes hSt1Run rfl hTerm
  exact .step step1 (.step step2 (.refl _))

/-- Guarded-block slow-path simulation under `OutlineRel`:
    when `evalCond slowCond st1.flags = true` and `st1` is still running, the outlined
    function executes `hot head -> post-epilogue cold stub -> resume block` (or halts/traps
    immediately inside the cold stub if the runtime call traps), yielding the exact same
    `(nxt, st2)` as inline execution! -/
theorem outline_slow_path_exact (env : RuntimeEnv) {fn : CfgFunc} {out : PlainCfg}
    (hRel : OutlineRel fn out)
    (bid : BlockId) (pre : List Instr) (slowCond : CondCode) (slow : ColdCallSpec)
    (post : List Instr) (term : Term) (isCold : Bool)
    (st st2 : MachState) (nxt : Option BlockId)
    (hGet : fn.getBlock bid = some ⟨bid, .guarded pre slowCond slow post, term, isCold⟩)
    (hRun : st.halted = false ∧ st.trapped = false)
    (hSt1Run : (execInstrs env pre st).halted = false ∧ (execInstrs env pre st).trapped = false)
    (hSlow : evalCond slowCond (execInstrs env pre st).flags = true)
    (hTerm : evalTerm term
      (execInstrs env post (execInstrs env (coldStubInstrs slow) (execInstrs env pre st))) =
      (nxt, st2)) :
    PlainSteps env out (some bid, st) (nxt, st2) := by
  rcases hRel.guarded_outlined bid pre slowCond slow post term isCold hGet with
    ⟨resumeId, stubId, _, hHead, hRes, hStub⟩
  let st1 := execInstrs env pre st
  let stStub := execInstrs env (coldStubInstrs slow) st1
  have hHeadTerm :
      evalTerm (.jcc slowCond stubId resumeId COLD_STUB_PROB) st1 = (some stubId, st1) := by
    unfold evalTerm
    simp [st1, hSt1Run.1, hSt1Run.2, hSlow]
  have step1 : PlainStep env out (some bid, st) (some stubId, st1) :=
    .execBlock bid _ st st1 st1 (some stubId) hHead hRun rfl hHeadTerm
  cases hHalt : stStub.halted with
  | true =>
      have hPostEq : execInstrs env post stStub = stStub := execInstrs_halted env post stStub hHalt
      have hTermEq : evalTerm term (execInstrs env post stStub) = (none, stStub) := by
        rw [hPostEq]; exact evalTerm_stopped term stStub (by simp [hHalt])
      rw [hTermEq] at hTerm
      injection hTerm with hNxt hSt
      subst hNxt; subst hSt
      have hStubTerm : evalTerm (.jmp resumeId) stStub = (none, stStub) :=
        evalTerm_stopped _ stStub (by simp [hHalt])
      have step2 : PlainStep env out (some stubId, st1) (none, stStub) :=
        .execBlock stubId _ st1 stStub stStub none hStub hSt1Run rfl hStubTerm
      exact .step step1 (.step step2 (.refl _))
  | false =>
      cases hTrap : stStub.trapped with
      | true =>
          have hPostEq : execInstrs env post stStub = stStub := execInstrs_trapped env post stStub hTrap
          have hTermEq : evalTerm term (execInstrs env post stStub) = (none, stStub) := by
            rw [hPostEq]; exact evalTerm_stopped term stStub (by simp [hTrap])
          rw [hTermEq] at hTerm
          injection hTerm with hNxt hSt
          subst hNxt; subst hSt
          have hStubTerm : evalTerm (.jmp resumeId) stStub = (none, stStub) :=
            evalTerm_stopped _ stStub (by simp [hTrap])
          have step2 : PlainStep env out (some stubId, st1) (none, stStub) :=
            .execBlock stubId _ st1 stStub stStub none hStub hSt1Run rfl hStubTerm
          exact .step step1 (.step step2 (.refl _))
      | false =>
          have hStubTerm : evalTerm (.jmp resumeId) stStub = (some resumeId, stStub) := by
            unfold evalTerm; simp [hHalt, hTrap]
          have step2 : PlainStep env out (some stubId, st1) (some resumeId, stStub) :=
            .execBlock stubId _ st1 stStub stStub (some resumeId) hStub hSt1Run rfl hStubTerm
          have step3 : PlainStep env out (some resumeId, stStub) (nxt, st2) :=
            .execBlock resumeId _ stStub (execInstrs env post stStub) st2 nxt hRes
              ⟨hHalt, hTrap⟩ rfl hTerm
          exact .step step1 (.step step2 (.step step3 (.refl _)))

/-- Complete single-step simulation for v18b cold-stub outlining:
    every `CfgStep` is simulated by 1, 2, or 3 `PlainStep`s with exact state & target equality. -/
theorem outline_step_sim (env : RuntimeEnv) {fn : CfgFunc} {out : PlainCfg}
    (hRel : OutlineRel fn out) {s₁ s₂ : Option BlockId × MachState}
    (hStep : CfgStep env fn s₁ s₂) :
    PlainSteps env out s₁ s₂ := by
  cases hStep with
  | execBlock bid blk st st1 st2 nxt hGet hRun hBody hTerm =>
    rcases blk with ⟨bid', body, term, isCold⟩
    have hId : bid' = bid := by
      unfold CfgFunc.getBlock at hGet
      have hPred := List.find?_some hGet
      simp only [beq_iff_eq] at hPred
      exact hPred
    subst hId
    subst hBody
    cases body with
    | plain instrs =>
        exact outline_plain_step_exact env hRel bid' instrs term isCold st st2 nxt hGet hRun hTerm
    | guarded pre slowCond slow post =>
        dsimp only [execBlockBody] at hTerm
        let stPre := execInstrs env pre st
        cases hHalt : stPre.halted with
        | true =>
            have hStop : (stPre.halted || stPre.trapped) = true := by simp [hHalt]
            simp only [stPre, hHalt, Bool.true_or, ↓reduceIte] at hTerm
            rw [evalTerm_stopped term stPre hStop] at hTerm
            injection hTerm with hNxt hSt
            subst hNxt; subst hSt
            rcases hRel.guarded_outlined bid' pre slowCond slow post term isCold hGet with
              ⟨resumeId, stubId, _, hHead, _, _⟩
            have hHeadTerm :
                evalTerm (.jcc slowCond stubId resumeId COLD_STUB_PROB) stPre = (none, stPre) :=
              evalTerm_stopped _ stPre hStop
            exact .step (.execBlock bid' _ st stPre stPre none hHead hRun rfl hHeadTerm) (.refl _)
        | false =>
            cases hTrap : stPre.trapped with
            | true =>
                have hStop : (stPre.halted || stPre.trapped) = true := by simp [hTrap]
                simp only [stPre, hHalt, hTrap, Bool.false_or, ↓reduceIte] at hTerm
                rw [evalTerm_stopped term stPre hStop] at hTerm
                injection hTerm with hNxt hSt
                subst hNxt; subst hSt
                rcases hRel.guarded_outlined bid' pre slowCond slow post term isCold hGet with
                  ⟨resumeId, stubId, _, hHead, _, _⟩
                have hHeadTerm :
                    evalTerm (.jcc slowCond stubId resumeId COLD_STUB_PROB) stPre = (none, stPre) :=
                  evalTerm_stopped _ stPre hStop
                exact .step (.execBlock bid' _ st stPre stPre none hHead hRun rfl hHeadTerm) (.refl _)
            | false =>
                simp only [stPre, hHalt, hTrap, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hTerm
                cases hCond : evalCond slowCond (execInstrs env pre st).flags with
                | false =>
                    simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hTerm
                    exact outline_fast_path_exact env hRel bid' pre slowCond slow post term isCold
                      st st2 nxt hGet hRun ⟨hHalt, hTrap⟩ hCond hTerm
                | true =>
                    simp only [hCond, ↓reduceIte] at hTerm
                    exact outline_slow_path_exact env hRel bid' pre slowCond slow post term isCold
                      st st2 nxt hGet hRun ⟨hHalt, hTrap⟩ hCond hTerm

/-- Multi-step simulation theorem for v18b PGO cold-stub outlining. -/
theorem outline_multistep_sim (env : RuntimeEnv) {fn : CfgFunc} {out : PlainCfg}
    (hRel : OutlineRel fn out) {s₁ s₂ : Option BlockId × MachState}
    (hSteps : CfgSteps env fn s₁ s₂) :
    PlainSteps env out s₁ s₂ := by
  induction hSteps with
  | refl _ => exact .refl _
  | step hs _ ih => exact PlainSteps.trans (outline_step_sim env hRel hs) ih

/-! ============================================================================
    Part 4: PGO Branch-Probability Hot-Trace Layout, Polarity Inversion &
            Peephole Branch Pruning
            (Mirrors `zed/backend/x64_full/pgo_layout.zed`,
             `zed/selfhost/stage1_driver/ir_opt_cold_layout.zed`, and
             `x64_prune_branch_sites` in `zed/backend/x64_full/branch_relax.zed`)
    ============================================================================ -/

/-- Untrusted `.zprof` PGO ingestion status matching `PgoStatus` in `pgo_layout.zed`. -/
inductive PgoStatus where
  | applied
  | fallbackEmpty
  | fallbackBadMagic
  | fallbackBadVersion
  | fallbackStaleFingerprint
  | fallbackMalformed
  deriving DecidableEq, Repr

/-- Wire constants matching `PGO_K` in `zed/backend/x64_full/pgo_layout.zed`. -/
def PGO_MAGIC   : Nat := 1515210575
def PGO_VERSION : Nat := 1

/-- Untrusted intra-function PGO profile header & edge weights. -/
structure PgoProfile where
  magic       : Nat
  version     : Nat
  fingerprint : Nat
  numBlocks   : Nat
  edgeWeights : List (BlockId × BlockId × Nat)
  deriving DecidableEq, Repr

/-- Fail-closed profile validator matching `pgo_validate_graph_profile` in `pgo_layout.zed`. -/
def validatePgoProfile (expectedFp : Nat) (n : Nat) (p : PgoProfile) : PgoStatus :=
  if p.magic != PGO_MAGIC then .fallbackBadMagic
  else if p.version != PGO_VERSION then .fallbackBadVersion
  else if expectedFp != 0 && p.fingerprint != expectedFp then .fallbackStaleFingerprint
  else if p.numBlocks != n then .fallbackMalformed
  else if !(p.edgeWeights.all (fun e => e.1 < n && e.2.1 < n)) then .fallbackMalformed
  else if n ≤ 1 || !(p.edgeWeights.any (fun e => e.2.2 > 0)) then .fallbackEmpty
  else .applied

theorem validatePgoProfile_applied_bounds {expectedFp n : Nat} {p : PgoProfile}
    (h : validatePgoProfile expectedFp n p = .applied) :
    p.magic = PGO_MAGIC ∧ p.version = PGO_VERSION ∧
    (expectedFp = 0 ∨ p.fingerprint = expectedFp) ∧
    p.numBlocks = n ∧ n > 1 := by
  unfold validatePgoProfile at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        split at h
        · cases h
        · rename_i h4
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i _ h6
              simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.and_eq_true,
                         Bool.or_eq_true, decide_eq_true_eq, not_and, not_or] at h1 h2 h3 h4 h6
              have h3' : expectedFp = 0 ∨ p.fingerprint = expectedFp := by
                by_cases he : expectedFp = 0
                · exact Or.inl he
                · exact Or.inr (h3 he)
              exact ⟨h1, h2, h3', h4, by omega⟩

/-- Physical basic-block layout permutation with hot/cold split index.
    Mirrors `PgoBlockLayout` in `zed/backend/x64_full/pgo_layout.zed`. -/
structure LayoutPerm where
  order        : List BlockId
  posOf        : BlockId → Nat
  coldSplitIdx : Nat

/-- Well-formedness of a PGO layout permutation (independent TCB invariant matching
    `pgo_verify_layout_perm` and `pgo_invert_perm`):
    1. `order` has length `n`,
    2. `posOf` is a bijection inverse to `order` on `0 ..< n`,
    3. Entry block `0` is pinned at physical position `0`,
    4. Hot blocks lie in `[0, coldSplitIdx)` and cold blocks lie in `[coldSplitIdx, n)`. -/
structure LayoutPermWf (n : Nat) (isColdFn : BlockId → Bool) (lp : LayoutPerm) : Prop where
  len_eq : lp.order.length = n
  pos_lt : ∀ b, b < n → lp.posOf b < n
  order_lt : ∀ i (hi : i < lp.order.length), lp.order[i] < n
  left_inv : ∀ i (hi : i < lp.order.length), lp.posOf lp.order[i] = i
  right_inv : ∀ b (hb : b < n),
    lp.order[lp.posOf b]'(by rw [len_eq]; exact pos_lt b hb) = b
  pin_entry : 0 < n → lp.posOf 0 = 0
  hot_cold_partition : ∀ b, b < n →
    (isColdFn b = false → lp.posOf b < lp.coldSplitIdx) ∧
    (isColdFn b = true  → lp.coldSplitIdx ≤ lp.posOf b)

/-- Entry pinning implies `order[0] = 0`. -/
theorem LayoutPermWf.order_zero_eq_zero {n : Nat} {isColdFn : BlockId → Bool} {lp : LayoutPerm}
    (hwf : LayoutPermWf n isColdFn lp) (h0 : 0 < n) :
    lp.order[0]'(by rw [hwf.len_eq]; exact h0) = 0 := by
  have hr := hwf.right_inv 0 h0
  have hp := hwf.pin_entry h0
  simp only [hp] at hr
  exact hr

/-- `posOf` is injective on `0 ..< n`. -/
theorem LayoutPermWf.posOf_injective {n : Nat} {isColdFn : BlockId → Bool} {lp : LayoutPerm}
    (hwf : LayoutPermWf n isColdFn lp) {a b : BlockId} (ha : a < n) (hb : b < n)
    (heq : lp.posOf a = lp.posOf b) : a = b := by
  have ha' := hwf.right_inv a ha
  have hb' := hwf.right_inv b hb
  rw [← ha', ← hb']
  congr 1

/-- Identity layout permutation (used for `@cryptosafe` functions and PGO fallback). -/
def identityLayout (n : Nat) : LayoutPerm :=
  { order := List.range n
    posOf := fun b => b
    coldSplitIdx := n }

theorem identityLayout_wf (n : Nat) :
    LayoutPermWf n (fun _ => false) (identityLayout n) where
  len_eq := List.length_range
  pos_lt := fun _ hb => hb
  order_lt := fun i hi => by
    simp only [identityLayout, List.getElem_range]
    simp only [identityLayout, List.length_range] at hi
    exact hi
  left_inv := fun i hi => by
    simp only [identityLayout, List.getElem_range]
  right_inv := fun b hb => by
    simp only [identityLayout, List.getElem_range]
  pin_entry := fun _ => rfl
  hot_cold_partition := fun b hb => ⟨fun _ => hb, fun h => by cases h⟩

/-- Physical next block following block `b` in layout `lp`, if `b` is not the last block. -/
def nextPhysBlock (lp : LayoutPerm) (b : BlockId) : Option BlockId :=
  lp.order[lp.posOf b + 1]?

/-- Lowered linear-stream terminator items emitted after a basic block's instructions. -/
inductive TermItem where
  | jmp  (tgt : BlockId)
  | jcc  (cc : CondCode) (tgt : BlockId)
  | ret  (reg : Gpr)
  | trap (code : Nat)
  deriving DecidableEq, Repr

/-- Lower a CFG terminator into linear `TermItem`s using the physically adjacent next block
    `nextPhys`, applying:
    1. Fallthrough jump elision (`jmp L` when `nextPhys = some L` -> `[]`),
    2. Hot fallthrough preservation (`jcc cc T F` when `nextPhys = some F` -> `[jcc cc T]`),
    3. PGO branch-probability polarity inversion (`jcc cc T F` when `nextPhys = some T` ->
       `[jcc (invertCc cc) F]`),
    4. General two-branch lowering (`[jcc cc T, jmp F]`). -/
def lowerTermToLayout (t : Term) (nextPhys : Option BlockId) : List TermItem :=
  match t with
  | .jmp tgt =>
      if nextPhys == some tgt then [] else [.jmp tgt]
  | .jcc cc taken fall _ =>
      if nextPhys == some fall then
        [.jcc cc taken]
      else if nextPhys == some taken then
        [.jcc (invertCc cc) fall]
      else
        [.jcc cc taken, .jmp fall]
  | .ret reg => [.ret reg]
  | .trapTerm code => [.trap code]

/-- Operational semantics of executing a linear sequence of `TermItem`s with fallthrough
    target `nextPhys`. -/
def execTermItems (items : List TermItem) (nextPhys : Option BlockId) (st : MachState) :
    Option BlockId × MachState :=
  if st.halted || st.trapped then (none, st)
  else match items with
  | [] => (nextPhys, st)
  | .jmp tgt :: _ => (some tgt, st)
  | .jcc cc tgt :: rest =>
      if evalCond cc st.flags then (some tgt, st)
      else execTermItems rest nextPhys st
  | .ret reg :: _ => (none, { st with halted := true, retVal := st.regs reg })
  | .trap code :: _ => (none, { st with trapped := true, trapCode := code })

/-- Fundamental Layout Terminator Equivalence Theorem:
    For EVERY terminator `t`, EVERY physical fallthrough `nextPhys`, and EVERY `MachState`,
    executing `lowerTermToLayout t nextPhys` yields the EXACT same `(nextBlock, newState)`
    as `evalTerm t st`! -/
theorem lowerTermToLayout_exact (t : Term) (nextPhys : Option BlockId) (st : MachState) :
    execTermItems (lowerTermToLayout t nextPhys) nextPhys st = evalTerm t st := by
  unfold evalTerm
  cases hHalt : st.halted with
  | true =>
      unfold execTermItems; simp [hHalt]
  | false =>
      cases hTrap : st.trapped with
      | true =>
          unfold execTermItems; simp [hHalt, hTrap]
      | false =>
          cases t with
          | jmp tgt =>
              unfold lowerTermToLayout
              by_cases hEq : nextPhys = some tgt
              · subst hEq
                unfold execTermItems; simp [hHalt, hTrap]
              · have hNe : (nextPhys == some tgt) = false := beq_false_of_ne hEq
                simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                unfold execTermItems; simp [hHalt, hTrap]
          | jcc cc taken fall prob =>
              unfold lowerTermToLayout
              by_cases hFall : nextPhys = some fall
              · subst hFall
                simp only [beq_self_eq_true, ↓reduceIte]
                unfold execTermItems
                simp only [hHalt, hTrap, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                cases evalCond cc st.flags with
                | true => rfl
                | false => unfold execTermItems; simp [hHalt, hTrap]
              · have hFallF : (nextPhys == some fall) = false := beq_false_of_ne hFall
                simp only [hFallF, Bool.false_eq_true, ↓reduceIte]
                by_cases hTaken : nextPhys = some taken
                · subst hTaken
                  simp only [beq_self_eq_true, ↓reduceIte]
                  unfold execTermItems
                  simp only [hHalt, hTrap, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                             evalCond_invertCc]
                  cases evalCond cc st.flags with
                  | true => unfold execTermItems; simp [hHalt, hTrap]
                  | false => rfl
                · have hTakenF : (nextPhys == some taken) = false := beq_false_of_ne hTaken
                  simp only [hTakenF, Bool.false_eq_true, ↓reduceIte]
                  unfold execTermItems
                  simp only [hHalt, hTrap, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                  cases evalCond cc st.flags with
                  | true => rfl
                  | false => unfold execTermItems; simp [hHalt, hTrap]
          | ret reg =>
              unfold lowerTermToLayout execTermItems; simp [hHalt, hTrap]
          | trapTerm code =>
              unfold lowerTermToLayout execTermItems; simp [hHalt, hTrap]

/-- Pre-relaxation peephole rule 1 (`x64_prune_branch_sites` in `branch_relax.zed`):
    `jcc cc L1; jmp L2` followed immediately by `L1:` folds into `jcc (invertCc cc) L2`. -/
theorem prune_jcc_jmp_invert_exact (cc : CondCode) (L1 L2 : BlockId) (st : MachState) :
    execTermItems [.jcc (invertCc cc) L2] (some L1) st =
    execTermItems [.jcc cc L1, .jmp L2] (some L1) st := by
  unfold execTermItems
  cases hHalt : st.halted <;> cases hTrap : st.trapped
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, evalCond_invertCc]
    cases evalCond cc st.flags with
    | true => unfold execTermItems; simp [hHalt, hTrap]
    | false => unfold execTermItems; simp [hHalt, hTrap]
  · simp
  · simp
  · simp

/-- Pre-relaxation peephole rule 2 (`x64_prune_branch_sites` in `branch_relax.zed`):
    `jcc cc L; jmp L` folds into `jmp L`. -/
theorem prune_jcc_jmp_same_exact (cc : CondCode) (L : BlockId) (nextPhys : Option BlockId)
    (st : MachState) :
    execTermItems [.jmp L] nextPhys st =
    execTermItems [.jcc cc L, .jmp L] nextPhys st := by
  unfold execTermItems
  cases hHalt : st.halted <;> cases hTrap : st.trapped
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases evalCond cc st.flags with
    | true => rfl
    | false => unfold execTermItems; simp [hHalt, hTrap]
  · simp
  · simp
  · simp

/-- Pre-relaxation peephole rule 3 (`x64_prune_branch_sites` in `branch_relax.zed`):
    fallthrough `jmp L` when `nextPhys = some L` is elided to `[]`. -/
theorem prune_fallthrough_jmp_exact (L : BlockId) (st : MachState) :
    execTermItems [] (some L) st = execTermItems [.jmp L] (some L) st := by
  unfold execTermItems
  cases st.halted <;> cases st.trapped <;> rfl

/-- A laid-out basic block in physical layout order. -/
structure LaidOutBlock where
  id        : BlockId
  instrs    : List Instr
  termItems : List TermItem
  nextPhys  : Option BlockId
  deriving DecidableEq, Repr

/-- A PGO-laid-out function pairing a `PlainCfg` with a verified `LayoutPerm`. -/
structure LaidOutFunc where
  blocks     : List LaidOutBlock
  entry      : BlockId
  perm       : LayoutPerm
  cryptosafe : Bool

/-- Apply a PGO layout permutation to a `PlainCfg`.
    `@cryptosafe` functions preserve identity layout order. -/
def applyPgoLayout (cfg : PlainCfg) (lp : LayoutPerm) : LaidOutFunc :=
  let effLp := if cfg.cryptosafe then identityLayout cfg.blocks.length else lp
  let lowered := effLp.order.filterMap fun bid =>
    match cfg.getBlock bid with
    | none => none
    | some blk =>
        let np := nextPhysBlock effLp bid
        some { id := blk.id
               instrs := blk.instrs
               termItems := lowerTermToLayout blk.term np
               nextPhys := np }
  { blocks := lowered
    entry := cfg.entry
    perm := effLp
    cryptosafe := cfg.cryptosafe }

/-- Lookup a `LaidOutBlock` by logical `BlockId`. -/
def LaidOutFunc.getBlock (lf : LaidOutFunc) (bid : BlockId) : Option LaidOutBlock :=
  lf.blocks.find? (fun b => b.id == bid)

/-- Small-step operational semantics for `LaidOutFunc`. -/
inductive LaidOutStep (env : RuntimeEnv) (lf : LaidOutFunc) :
    (Option BlockId × MachState) → (Option BlockId × MachState) → Prop where
  | execBlock
      (bid : BlockId) (blk : LaidOutBlock) (st st1 st2 : MachState) (nxt : Option BlockId)
      (hGet : lf.getBlock bid = some blk)
      (hRun : st.halted = false ∧ st.trapped = false)
      (hBody : st1 = execInstrs env blk.instrs st)
      (hTerm : execTermItems blk.termItems blk.nextPhys st1 = (nxt, st2)) :
      LaidOutStep env lf (some bid, st) (nxt, st2)

/-- Multi-step operational semantics for `LaidOutFunc`. -/
inductive LaidOutSteps (env : RuntimeEnv) (lf : LaidOutFunc) :
    (Option BlockId × MachState) → (Option BlockId × MachState) → Prop where
  | refl (s : Option BlockId × MachState) : LaidOutSteps env lf s s
  | step {s₁ s₂ s₃ : Option BlockId × MachState}
      (h1 : LaidOutStep env lf s₁ s₂) (h2 : LaidOutSteps env lf s₂ s₃) :
      LaidOutSteps env lf s₁ s₃

/-- Structural relation guaranteeing every block of `cfg` is present in `lf` with its
    exact instructions and layout-lowered terminator. -/
def LayoutBlockMatch (cfg : PlainCfg) (lf : LaidOutFunc) : Prop :=
  lf.entry = cfg.entry ∧
  ∀ bid blk, cfg.getBlock bid = some blk →
    ∃ np, lf.getBlock bid =
      some { id := blk.id
             instrs := blk.instrs
             termItems := lowerTermToLayout blk.term np
             nextPhys := np }

/-- Lockstep single-step bisimulation between `PlainCfg` and `LaidOutFunc`. -/
theorem pgo_layout_step_bisim (env : RuntimeEnv) {cfg : PlainCfg} {lf : LaidOutFunc}
    (hMatch : LayoutBlockMatch cfg lf) {s₁ s₂ : Option BlockId × MachState} :
    PlainStep env cfg s₁ s₂ → LaidOutStep env lf s₁ s₂ := by
  intro hStep
  cases hStep with
  | execBlock bid blk st st1 st2 nxt hGet hRun hBody hTerm =>
    rcases hMatch.2 bid blk hGet with ⟨np, hLf⟩
    have hTerm' : execTermItems (lowerTermToLayout blk.term np) np st1 = (nxt, st2) := by
      rw [lowerTermToLayout_exact]
      exact hTerm
    exact .execBlock bid _ st st1 st2 nxt hLf hRun hBody hTerm'

/-- Lockstep multi-step bisimulation between `PlainCfg` and `LaidOutFunc`. -/
theorem pgo_layout_multistep_bisim (env : RuntimeEnv) {cfg : PlainCfg} {lf : LaidOutFunc}
    (hMatch : LayoutBlockMatch cfg lf) {s₁ s₂ : Option BlockId × MachState} :
    PlainSteps env cfg s₁ s₂ → LaidOutSteps env lf s₁ s₂ := by
  intro hSteps
  induction hSteps with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (pgo_layout_step_bisim env hMatch hs) ih

/-- `@cryptosafe` non-interference: `applyPgoLayout` forces `identityLayout` on `@cryptosafe` functions. -/
theorem cryptosafe_layout_identity (cfg : PlainCfg) (lp : LayoutPerm)
    (hCrypto : cfg.cryptosafe = true) :
    (applyPgoLayout cfg lp).perm = identityLayout cfg.blocks.length := by
  unfold applyPgoLayout
  simp [hCrypto]

/-! ============================================================================
    Part 5: Monotonic Optimistic `rel8`/`rel32` Branch Relaxation,
            Two's-Complement Codec, Fixed-Point Termination & Optimality
            (Mirrors `zed/backend/x64_full/branch_relax.zed` &
             `zed/backend/x64_full/mach_relax.zed`)
    ============================================================================ -/

/-- Canonical x86-64 branch & NOP opcodes matching `zed/backend/x64_full/x64_enc_consts.zed`. -/
def OPC_JMP_REL8       : Nat := 0xEB
def OPC_JMP_REL32      : Nat := 0xE9
def OPC_JCC_REL8_BASE  : Nat := 0x70
def OPC_ESC_0F         : Nat := 0x0F
def OPC_JCC_REL32_BASE : Nat := 0x80
def OPC_NOP            : Nat := 0x90
def OPC_RET            : Nat := 0xC3
def OPC_UD2_B1         : Nat := 0x0B

/-- Relative branch encoding width lattice: `rel8 ≤ rel32` (optimistic promotion order). -/
inductive RelWidth where
  | rel8
  | rel32
  deriving DecidableEq, Repr

/-- Lattice partial order `rel8 ≤ rel32` for optimistic branch relaxation. -/
def WidthLe (w₁ w₂ : RelWidth) : Prop :=
  w₁ = .rel8 ∨ w₂ = .rel32

theorem WidthLe.refl (w : RelWidth) : WidthLe w w := by
  cases w <;> simp [WidthLe]

theorem WidthLe.trans {w₁ w₂ w₃ : RelWidth} (h₁ : WidthLe w₁ w₂) (h₂ : WidthLe w₂ w₃) :
    WidthLe w₁ w₃ := by
  cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all [WidthLe]

theorem WidthLe.antisymm {w₁ w₂ : RelWidth} (h₁ : WidthLe w₁ w₂) (h₂ : WidthLe w₂ w₁) :
    w₁ = w₂ := by
  cases w₁ <;> cases w₂ <;> simp_all [WidthLe]

/-- Signed 8-bit `rel8` displacement range check (`[-128, 127]`), matching `x64_disp_fits_rel8`. -/
def fitsRel8 (d : Int) : Bool :=
  decide (-128 ≤ d ∧ d ≤ 127)

/-- Signed 32-bit `rel32` displacement range check (`[-2^31, 2^31 - 1]`), matching `fits_i32`. -/
def fitsRel32 (d : Int) : Bool :=
  decide (-2147483648 ≤ d ∧ d ≤ 2147483647)

/-- Two's-complement 8-bit encoder matching `bitAnd(disp, 0xFF)` in `branch_relax.zed`. -/
def encodeRel8 (d : Int) : Nat :=
  (d % 256).toNat

/-- Two's-complement 8-bit decoder matching `sign_extend_8` in `branch_relax.zed`. -/
def decodeRel8 (b : Nat) : Int :=
  let v := b % 256
  if v < 128 then (v : Int) else (v : Int) - 256

/-- Exact `rel8` two's-complement round-trip theorem. -/
theorem decodeRel8_encodeRel8 (d : Int) (h : fitsRel8 d = true) :
    decodeRel8 (encodeRel8 d) = d := by
  unfold fitsRel8 at h
  simp only [decide_eq_true_eq] at h
  unfold decodeRel8 encodeRel8
  dsimp only
  omega

/-- Two's-complement 32-bit little-endian encoder matching `push_u32` in `bytes_util.zed`. -/
def encodeRel32 (d : Int) : List Nat :=
  let u := (d % 4294967296).toNat
  [u % 256, (u / 256) % 256, (u / 65536) % 256, (u / 16777216) % 256]

/-- Two's-complement 32-bit little-endian decoder matching `read_i32_le` in `bytes_util.zed`. -/
def decodeRel32 (bs : List Nat) : Int :=
  match bs with
  | [b0, b1, b2, b3] =>
      let u := (b0 % 256) + 256 * (b1 % 256) + 65536 * (b2 % 256) + 16777216 * (b3 % 256)
      if u < 2147483648 then (u : Int) else (u : Int) - 4294967296
  | _ => 0

/-- Exact `rel32` two's-complement round-trip theorem. -/
theorem decodeRel32_encodeRel32 (d : Int) (h : fitsRel32 d = true) :
    decodeRel32 (encodeRel32 d) = d := by
  unfold fitsRel32 at h
  simp only [decide_eq_true_eq] at h
  unfold decodeRel32 encodeRel32
  dsimp only
  omega

/-- Relaxable x86-64 machine-code stream item mirroring `X64BranchBuf` in `branch_relax.zed`. -/
inductive CodeItem where
  | instr  (i : Instr) (byteLen : Nat)
  | nopPad (n : Nat)
  | label  (bid : BlockId)
  | jmp    (tgt : BlockId)
  | jcc    (cc : CondCode) (tgt : BlockId)
  | ret    (reg : Gpr)
  | trap   (code : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying relaxable relative branch items. -/
def CodeItem.isBranch : CodeItem → Bool
  | .jmp _   => true
  | .jcc _ _ => true
  | _        => false

/-- Target `BlockId` of a relaxable branch item, if any. -/
def CodeItem.branchTarget : CodeItem → Option BlockId
  | .jmp tgt   => some tgt
  | .jcc _ tgt => some tgt
  | _          => none

/-- Emitted byte size of a `CodeItem` under encoding width `w`, matching `item_size` in
    `zed/backend/x64_full/branch_relax.zed`:
    - `jmp rel8` = 2 B, `jmp rel32` = 5 B,
    - `jcc rel8` = 2 B, `jcc rel32` = 6 B,
    - `label` = 0 B, `ret` = 1 B, `trap` (UD2) = 2 B. -/
def itemSize (it : CodeItem) (w : RelWidth) : Nat :=
  match it with
  | .instr _ len => len
  | .nopPad n    => n
  | .label _     => 0
  | .jmp _       => match w with | .rel8 => 2 | .rel32 => 5
  | .jcc _ _     => match w with | .rel8 => 2 | .rel32 => 6
  | .ret _       => 1
  | .trap _      => 2

/-- Promoting a branch from `rel8` to `rel32` monotonically increases (or preserves) `itemSize`. -/
theorem itemSize_mono (it : CodeItem) {w₁ w₂ : RelWidth} (h : WidthLe w₁ w₂) :
    itemSize it w₁ ≤ itemSize it w₂ := by
  cases it <;> cases w₁ <;> cases w₂ <;> simp_all [itemSize, WidthLe]

/-- Per-item branch width assignment. -/
abbrev WidthMap := Nat → RelWidth

/-- Initial optimistic width assignment: every branch starts at 2-byte `rel8`. -/
def allShort : WidthMap := fun _ => .rel8

/-- Pointwise lattice order on `WidthMap`. -/
def WidthMapLe (wm₁ wm₂ : WidthMap) : Prop :=
  ∀ i, WidthLe (wm₁ i) (wm₂ i)

theorem WidthMapLe.refl (wm : WidthMap) : WidthMapLe wm wm :=
  fun i => WidthLe.refl (wm i)

theorem WidthMapLe.trans {wm₁ wm₂ wm₃ : WidthMap}
    (h₁ : WidthMapLe wm₁ wm₂) (h₂ : WidthMapLe wm₂ wm₃) : WidthMapLe wm₁ wm₃ :=
  fun i => WidthLe.trans (h₁ i) (h₂ i)

theorem allShort_le (wm : WidthMap) : WidthMapLe allShort wm :=
  fun _ => Or.inl rfl

/-- Byte offset of item index `k` in `prog` under width assignment `wm`. -/
def offsetAtAux (wm : WidthMap) (baseIdx : Nat) : List CodeItem → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | it :: rest, k + 1 => itemSize it (wm baseIdx) + offsetAtAux wm (baseIdx + 1) rest k

/-- Byte offset of index `k` in `prog` under `wm`. -/
def offsetAt (prog : List CodeItem) (wm : WidthMap) (k : Nat) : Nat :=
  offsetAtAux wm 0 prog k

/-- Total emitted byte size of `prog` under `wm`. -/
def totalCodeSize (prog : List CodeItem) (wm : WidthMap) : Nat :=
  offsetAt prog wm prog.length

theorem offsetAtAux_mono (wm₁ wm₂ : WidthMap) (hLe : WidthMapLe wm₁ wm₂)
    (baseIdx : Nat) (prog : List CodeItem) (k : Nat) :
    offsetAtAux wm₁ baseIdx prog k ≤ offsetAtAux wm₂ baseIdx prog k := by
  induction prog generalizing baseIdx k with
  | nil => simp [offsetAtAux]
  | cons it rest ih =>
      cases k with
      | zero => simp [offsetAtAux]
      | succ k' =>
          simp only [offsetAtAux]
          have h1 := itemSize_mono it (hLe baseIdx)
          have h2 := ih (baseIdx + 1) k'
          omega

theorem offsetAt_mono (prog : List CodeItem) {wm₁ wm₂ : WidthMap} (hLe : WidthMapLe wm₁ wm₂)
    (k : Nat) : offsetAt prog wm₁ k ≤ offsetAt prog wm₂ k :=
  offsetAtAux_mono wm₁ wm₂ hLe 0 prog k

/-- Exact step equation for `offsetAtAux` at index `k < prog.length`. -/
theorem offsetAtAux_succ (wm : WidthMap) (baseIdx : Nat) (prog : List CodeItem)
    (k : Nat) (hk : k < prog.length) :
    offsetAtAux wm baseIdx prog (k + 1) =
      offsetAtAux wm baseIdx prog k + itemSize prog[k] (wm (baseIdx + k)) := by
  induction prog generalizing baseIdx k with
  | nil => cases hk
  | cons it rest ih =>
      cases k with
      | zero =>
          cases rest <;> simp [offsetAtAux]
      | succ k' =>
          simp only [offsetAtAux, List.getElem_cons_succ]
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have heq : baseIdx + 1 + k' = baseIdx + (k' + 1) := by omega
          rw [ih (baseIdx + 1) k' hk', heq]
          omega

theorem offsetAt_succ (prog : List CodeItem) (wm : WidthMap) (k : Nat) (hk : k < prog.length) :
    offsetAt prog wm (k + 1) = offsetAt prog wm k + itemSize prog[k] (wm k) := by
  simpa [offsetAt] using offsetAtAux_succ wm 0 prog k hk

/-- `offsetAt` is monotonically non-decreasing in index `k`. -/
theorem offsetAt_index_mono (prog : List CodeItem) (wm : WidthMap) {a b : Nat}
    (hab : a ≤ b) : offsetAt prog wm a ≤ offsetAt prog wm b := by
  unfold offsetAt
  suffices ∀ baseIdx (l : List CodeItem) (i j : Nat), i ≤ j →
      offsetAtAux wm baseIdx l i ≤ offsetAtAux wm baseIdx l j from
    this 0 prog a b hab
  intro baseIdx l
  induction l generalizing baseIdx with
  | nil => intro i j _; simp [offsetAtAux]
  | cons it rest ih =>
      intro i j hij
      cases i with
      | zero => simp [offsetAtAux]
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [offsetAtAux]
              have h := ih (baseIdx + 1) i' j' (by omega)
              omega

/-- Geometric Span Monotonicity Theorem:
    For any `a ≤ b`, promoting branches from `rel8` to `rel32` (`WidthMapLe wm₁ wm₂`) can
    only INCREASE (or preserve) the byte distance `offsetAt prog wm b - offsetAt prog wm a`! -/
theorem offsetAtAux_span_mono (wm₁ wm₂ : WidthMap) (hLe : WidthMapLe wm₁ wm₂)
    (baseIdx : Nat) (prog : List CodeItem) (a b : Nat) (hab : a ≤ b) :
    offsetAtAux wm₁ baseIdx prog b - offsetAtAux wm₁ baseIdx prog a ≤
    offsetAtAux wm₂ baseIdx prog b - offsetAtAux wm₂ baseIdx prog a := by
  induction prog generalizing baseIdx a b with
  | nil => simp [offsetAtAux]
  | cons it rest ih =>
      cases a with
      | zero =>
          simp only [offsetAtAux, Nat.sub_zero]
          exact offsetAtAux_mono wm₁ wm₂ hLe baseIdx (it :: rest) b
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              simp only [offsetAtAux]
              have h := ih (baseIdx + 1) a' b' (by omega)
              omega

theorem span_mono (prog : List CodeItem) {wm₁ wm₂ : WidthMap} (hLe : WidthMapLe wm₁ wm₂)
    {a b : Nat} (hab : a ≤ b) :
    offsetAt prog wm₁ b - offsetAt prog wm₁ a ≤
    offsetAt prog wm₂ b - offsetAt prog wm₂ a :=
  offsetAtAux_span_mono wm₁ wm₂ hLe 0 prog a b hab

/-- Lookup the item index of label `bid` in `prog`. -/
def labelIndexAux (bid : BlockId) (idx : Nat) : List CodeItem → Option Nat
  | [] => none
  | .label b :: rest => if b == bid then some idx else labelIndexAux bid (idx + 1) rest
  | _ :: rest => labelIndexAux bid (idx + 1) rest

def labelIndex (prog : List CodeItem) (bid : BlockId) : Option Nat :=
  labelIndexAux bid 0 prog

theorem labelIndexAux_lt (bid : BlockId) (idx : Nat) (prog : List CodeItem) (k : Nat)
    (h : labelIndexAux bid idx prog = some k) : idx ≤ k ∧ k < idx + prog.length := by
  induction prog generalizing idx with
  | nil => cases h
  | cons it rest ih =>
      cases it with
      | label b =>
          unfold labelIndexAux at h
          by_cases hEq : b = bid
          · simp only [hEq, beq_self_eq_true, ↓reduceIte] at h
            injection h with hk
            subst hk
            simp only [List.length_cons]
            omega
          · have hNe : (b == bid) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
            have ⟨h1, h2⟩ := ih (idx + 1) h
            simp only [List.length_cons]
            omega
      | instr _ _ | nopPad _ | jmp _ | jcc _ _ | ret _ | trap _ =>
          unfold labelIndexAux at h
          have ⟨h1, h2⟩ := ih (idx + 1) h
          simp only [List.length_cons]
          omega

theorem labelIndex_lt (prog : List CodeItem) (bid : BlockId) (k : Nat)
    (h : labelIndex prog bid = some k) : k < prog.length := by
  have ⟨_, h2⟩ := labelIndexAux_lt bid 0 prog k h
  omega

/-- Signed RIP-relative displacement of a branch at item index `idx` targeting `tgt` under `wm`:
    `disp = offsetAt prog wm tgtIdx - offsetAt prog wm (idx + 1)`. -/
def branchDisp (prog : List CodeItem) (wm : WidthMap) (idx : Nat) (tgt : BlockId) : Option Int :=
  match labelIndex prog tgt with
  | none => none
  | some tgtIdx =>
      some ((offsetAt prog wm tgtIdx : Int) - (offsetAt prog wm (idx + 1) : Int))

/-- Fundamental Displacement-Overflow Monotonicity Theorem:
    If branch at `idx` is currently `rel8` in both `wm₁` and `wm₂` with `WidthMapLe wm₁ wm₂`,
    and its displacement under `wm₁` already overflows `rel8` (`fitsRel8 d₁ = false`),
    then its displacement under `wm₂` ALSO overflows `rel8` (`fitsRel8 d₂ = false`)!
    This is the mathematical heart of why optimistic `rel8 -> rel32` relaxation is
    monotone and never oscillates. -/
theorem fitsRel8_false_mono (prog : List CodeItem) {wm₁ wm₂ : WidthMap}
    (hLe : WidthMapLe wm₁ wm₂) (idx : Nat) (tgt : BlockId) (d₁ d₂ : Int)
    (hDisp1 : branchDisp prog wm₁ idx tgt = some d₁)
    (hDisp2 : branchDisp prog wm₂ idx tgt = some d₂)
    (hOver : fitsRel8 d₁ = false) :
    fitsRel8 d₂ = false := by
  unfold branchDisp at hDisp1 hDisp2
  cases hIdx : labelIndex prog tgt with
  | none => simp [hIdx] at hDisp1
  | some tgtIdx =>
      simp only [hIdx] at hDisp1 hDisp2
      injection hDisp1 with hd1
      injection hDisp2 with hd2
      subst hd1; subst hd2
      unfold fitsRel8 at hOver ⊢
      simp only [decide_eq_false_iff_not, not_and] at hOver ⊢
      by_cases hFwd : idx + 1 ≤ tgtIdx
      · have hSpan := span_mono prog hLe hFwd
        have hGe1 := offsetAt_index_mono prog wm₁ hFwd
        have hGe2 := offsetAt_index_mono prog wm₂ hFwd
        intro _
        have hGt1 := hOver (by omega)
        omega
      · have hBack : tgtIdx ≤ idx + 1 := by omega
        have hSpan := span_mono prog hLe hBack
        have hGe1 := offsetAt_index_mono prog wm₁ hBack
        have hGe2 := offsetAt_index_mono prog wm₂ hBack
        have hNeg1 : (offsetAt prog wm₁ tgtIdx : Int) - (offsetAt prog wm₁ (idx + 1) : Int) ≤ 0 := by
          omega
        by_cases hLo : -128 ≤ (offsetAt prog wm₁ tgtIdx : Int) - (offsetAt prog wm₁ (idx + 1) : Int)
        · have hGt1 := hOver hLo
          omega
        · intro hLo2
          omega

/-- Single pass of optimistic monotone branch relaxation, matching the inner loop of
    `x64_relax_and_emit` in `zed/backend/x64_full/branch_relax.zed`:
    any `rel8` branch whose signed displacement overflows `[-128, 127]` is promoted to `rel32`. -/
def relaxStep (prog : List CodeItem) (wm : WidthMap) : WidthMap :=
  fun i =>
    match wm i with
    | .rel32 => .rel32
    | .rel8 =>
        match prog[i]? with
        | some it =>
            match it.branchTarget with
            | some tgt =>
                match branchDisp prog wm i tgt with
                | some d => if fitsRel8 d then .rel8 else .rel32
                | none   => .rel8
            | none => .rel8
        | none => .rel8

/-- `relaxStep` is extensive: `wm ≤ relaxStep prog wm`. -/
theorem relaxStep_extensive (prog : List CodeItem) (wm : WidthMap) :
    WidthMapLe wm (relaxStep prog wm) := by
  intro i
  unfold relaxStep WidthLe
  cases hw : wm i with
  | rel8 => left; rfl
  | rel32 => right; rfl

/-- `relaxStep` is monotone on the `WidthMap` lattice:
    `wm₁ ≤ wm₂ → relaxStep prog wm₁ ≤ relaxStep prog wm₂`. -/
theorem relaxStep_monotone (prog : List CodeItem) {wm₁ wm₂ : WidthMap}
    (hLe : WidthMapLe wm₁ wm₂) :
    WidthMapLe (relaxStep prog wm₁) (relaxStep prog wm₂) := by
  intro i
  unfold relaxStep WidthLe
  cases hw1 : wm₁ i with
  | rel32 =>
      have hi := hLe i
      rw [hw1] at hi
      cases hi with
      | inl h => cases h
      | inr h2 => simp [h2]
  | rel8 =>
      cases hw2 : wm₂ i with
      | rel32 => right; rfl
      | rel8 =>
          cases hGet : prog[i]? with
          | none => left; rfl
          | some it =>
              cases hTgt : it.branchTarget with
              | none => left; simp [hTgt]
              | some tgt =>
                  cases hD1 : branchDisp prog wm₁ i tgt with
                  | none => left; simp [hTgt, hD1]
                  | some d1 =>
                      cases hFit1 : fitsRel8 d1 with
                      | true => left; simp [hTgt, hD1, hFit1]
                      | false =>
                          cases hD2 : branchDisp prog wm₂ i tgt with
                          | none =>
                              unfold branchDisp at hD1 hD2
                              cases hL : labelIndex prog tgt <;> simp [hL] at hD1 hD2
                          | some d2 =>
                              have hFit2 := fitsRel8_false_mono prog hLe i tgt d1 d2 hD1 hD2 hFit1
                              right
                              simp [hTgt, hD2, hFit2]

/-- Count of branch items in `prog` currently encoded as `rel8` (termination measure). -/
def shortCountAux (wm : WidthMap) (baseIdx : Nat) : List CodeItem → Nat
  | [] => 0
  | it :: rest =>
      let here := if it.isBranch && wm baseIdx == .rel8 then 1 else 0
      here + shortCountAux wm (baseIdx + 1) rest

def shortCount (prog : List CodeItem) (wm : WidthMap) : Nat :=
  shortCountAux wm 0 prog

/-- Total number of branch items in `prog`. -/
def numBranches (prog : List CodeItem) : Nat :=
  shortCount prog allShort

/-- `shortCount` is antitone under `WidthMapLe`, and strictly decreases whenever any in-bounds
    branch is promoted from `rel8` to `rel32`. -/
theorem shortCountAux_antitone (wm₁ wm₂ : WidthMap) (hLe : WidthMapLe wm₁ wm₂)
    (baseIdx : Nat) (prog : List CodeItem) :
    shortCountAux wm₂ baseIdx prog ≤ shortCountAux wm₁ baseIdx prog := by
  induction prog generalizing baseIdx with
  | nil => simp [shortCountAux]
  | cons it rest ih =>
      simp only [shortCountAux]
      have hRest := ih (baseIdx + 1)
      have hHere :
          (if it.isBranch && wm₂ baseIdx == .rel8 then 1 else 0) ≤
          (if it.isBranch && wm₁ baseIdx == .rel8 then 1 else 0) := by
        have h := hLe baseIdx
        cases it.isBranch <;> cases h1 : wm₁ baseIdx <;> cases h2 : wm₂ baseIdx <;>
          simp_all [WidthLe]
      omega

theorem shortCountAux_strict_of_promote (wm₁ wm₂ : WidthMap) (hLe : WidthMapLe wm₁ wm₂)
    (baseIdx : Nat) (prog : List CodeItem) (k : Nat) (hk : k < prog.length)
    (hBr : prog[k].isBranch = true)
    (h1 : wm₁ (baseIdx + k) = .rel8) (h2 : wm₂ (baseIdx + k) = .rel32) :
    shortCountAux wm₂ baseIdx prog < shortCountAux wm₁ baseIdx prog := by
  induction prog generalizing baseIdx k with
  | nil => cases hk
  | cons it rest ih =>
      cases k with
      | zero =>
          simp only [Nat.add_zero] at h1 h2
          simp only [List.getElem_cons_zero] at hBr
          simp only [shortCountAux, hBr, h1, h2, Bool.true_and, beq_self_eq_true, ↓reduceIte]
          have hRest := shortCountAux_antitone wm₁ wm₂ hLe (baseIdx + 1) rest
          have hNe : (RelWidth.rel32 == RelWidth.rel8) = false := rfl
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          omega
      | succ k' =>
          simp only [shortCountAux]
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have hBr' : rest[k'].isBranch = true := by simpa using hBr
          have h1' : wm₁ (baseIdx + 1 + k') = .rel8 := by
            have heq : baseIdx + 1 + k' = baseIdx + (k' + 1) := by omega
            rw [heq]; exact h1
          have h2' : wm₂ (baseIdx + 1 + k') = .rel32 := by
            have heq : baseIdx + 1 + k' = baseIdx + (k' + 1) := by omega
            rw [heq]; exact h2
          have hStrict := ih (baseIdx + 1) k' hk' hBr' h1' h2'
          have hHere :
              (if it.isBranch && wm₂ baseIdx == .rel8 then 1 else 0) ≤
              (if it.isBranch && wm₁ baseIdx == .rel8 then 1 else 0) := by
            have h := hLe baseIdx
            cases it.isBranch <;> cases hw1 : wm₁ baseIdx <;> cases hw2 : wm₂ baseIdx <;>
              simp_all [WidthLe]
          omega

/-- If `relaxStep` changes any index, it must be an in-bounds branch promoted `rel8 -> rel32`. -/
theorem relaxStep_change_is_branch (prog : List CodeItem) (wm : WidthMap) (i : Nat)
    (hCh : relaxStep prog wm i ≠ wm i) :
    ∃ (hi : i < prog.length), prog[i].isBranch = true ∧
      wm i = .rel8 ∧ relaxStep prog wm i = .rel32 := by
  unfold relaxStep at hCh ⊢
  cases hw : wm i with
  | rel32 => simp [hw] at hCh
  | rel8 =>
      cases hGet : prog[i]? with
      | none => simp [hw, hGet] at hCh
      | some it =>
          have hi : i < prog.length := by
            by_cases hlt : i < prog.length
            · exact hlt
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hGet
              cases hGet
          have hIt : prog[i] = it := by
            rw [List.getElem?_eq_getElem hi] at hGet
            injection hGet
          cases hTgt : it.branchTarget with
          | none => simp [hw, hGet, hTgt] at hCh
          | some tgt =>
              have hBr : prog[i].isBranch = true := by
                rw [hIt]
                cases it <;> simp [CodeItem.branchTarget, CodeItem.isBranch] at hTgt ⊢
              cases hD : branchDisp prog wm i tgt with
              | none => simp [hw, hGet, hTgt, hD] at hCh
              | some d =>
                  cases hFit : fitsRel8 d with
                  | true => simp [hw, hGet, hTgt, hD, hFit] at hCh
                  | false =>
                      exact ⟨hi, hBr, rfl, by simp [hTgt, hD, hFit]⟩

/-- Strict measure decrease: if `relaxStep prog wm` changes any index, `shortCount` drops by `≥ 1`. -/
theorem shortCount_relaxStep_lt_of_change (prog : List CodeItem) (wm : WidthMap)
    (i : Nat) (hCh : relaxStep prog wm i ≠ wm i) :
    shortCount prog (relaxStep prog wm) < shortCount prog wm := by
  rcases relaxStep_change_is_branch prog wm i hCh with ⟨hi, hBr, hw1, hw2⟩
  exact shortCountAux_strict_of_promote wm (relaxStep prog wm)
    (relaxStep_extensive prog wm) 0 prog i hi hBr (by simpa using hw1) (by simpa using hw2)

/-- Iterated branch relaxation for `fuel` passes. -/
def relaxIter (prog : List CodeItem) : Nat → WidthMap → WidthMap
  | 0, wm => wm
  | k + 1, wm => relaxIter prog k (relaxStep prog wm)

/-- Canonical fixed-point relaxation starting from `allShort` with `numBranches prog` passes. -/
def relaxFixpoint (prog : List CodeItem) : WidthMap :=
  relaxIter prog (numBranches prog) allShort

theorem relaxIter_fixpoint_stable (prog : List CodeItem) (k : Nat) (wm : WidthMap)
    (hFix : ∀ i, relaxStep prog wm i = wm i) :
    ∀ i, relaxIter prog k wm i = wm i := by
  induction k with
  | zero => intro i; rfl
  | succ k' ih =>
      have hEq : relaxStep prog wm = wm := funext hFix
      simp only [relaxIter, hEq]
      exact ih

/-- Bounded Convergence Theorem (`≤ numBranches prog` passes):
    Whenever `shortCount prog wm ≤ fuel`, `relaxIter prog fuel wm` is a TRUE fixed point of
    `relaxStep prog`! -/
theorem relaxIter_converges (prog : List CodeItem) :
    ∀ (fuel : Nat) (wm : WidthMap), shortCount prog wm ≤ fuel →
    ∀ i, relaxStep prog (relaxIter prog fuel wm) i = relaxIter prog fuel wm i := by
  intro fuel
  induction fuel with
  | zero =>
      intro wm hLe i
      by_cases hCh : relaxStep prog wm i = wm i
      · exact hCh
      · have hLt := shortCount_relaxStep_lt_of_change prog wm i hCh
        omega
  | succ fuel' ih =>
      intro wm hLe i
      by_cases hAll : ∀ j, relaxStep prog wm j = wm j
      · have hStab : relaxStep prog wm = wm := funext hAll
        simp only [relaxIter, hStab]
        have hEq : relaxIter prog fuel' wm = wm :=
          funext (relaxIter_fixpoint_stable prog fuel' wm hAll)
        rw [hEq]
        exact hAll i
      · have hEx : ∃ j, relaxStep prog wm j ≠ wm j := by
          by_cases h : ∃ j, relaxStep prog wm j ≠ wm j
          · exact h
          · exfalso
            apply hAll
            intro j
            by_cases hj : relaxStep prog wm j = wm j
            · exact hj
            · exact absurd ⟨j, hj⟩ h
        rcases hEx with ⟨j, hj⟩
        have hLt := shortCount_relaxStep_lt_of_change prog wm j hj
        exact ih (relaxStep prog wm) (by omega) i

/-- Main Fixed-Point Convergence Theorem:
    `relaxFixpoint prog` converges in `≤ numBranches prog` passes to an exact fixed point! -/
theorem relaxFixpoint_is_fixpoint (prog : List CodeItem) :
    ∀ i, relaxStep prog (relaxFixpoint prog) i = relaxFixpoint prog i :=
  relaxIter_converges prog (numBranches prog) allShort (Nat.le_refl _)

/-- Soundness of Fixed-Point `rel8` Assignments:
    At `relaxFixpoint prog`, EVERY branch encoded as `rel8` has a signed displacement
    that strictly fits in `[-128, 127]`! -/
theorem relaxFixpoint_all_rel8_valid (prog : List CodeItem) (i : Nat) (hi : i < prog.length)
    (tgt : BlockId) (d : Int)
    (hTgt : prog[i].branchTarget = some tgt)
    (hShort : relaxFixpoint prog i = .rel8)
    (hDisp : branchDisp prog (relaxFixpoint prog) i tgt = some d) :
    fitsRel8 d = true := by
  have hFix := relaxFixpoint_is_fixpoint prog i
  unfold relaxStep at hFix
  simp only [hShort, List.getElem?_eq_getElem hi, hTgt, hDisp] at hFix
  cases hFit : fitsRel8 d with
  | true => rfl
  | false => simp [hFit] at hFix

/-- Predicate: `w` is a valid width assignment for `prog` (no `rel8` branch overflows `[-128, 127]`). -/
def ValidWidthMap (prog : List CodeItem) (w : WidthMap) : Prop :=
  ∀ i (hi : i < prog.length) tgt d,
    prog[i].branchTarget = some tgt →
    w i = .rel8 →
    branchDisp prog w i tgt = some d →
    fitsRel8 d = true

/-- A valid width assignment is a pre-fixed point of `relaxStep` (`relaxStep prog w ≤ w`). -/
theorem validWidthMap_prefixpoint (prog : List CodeItem) {w : WidthMap}
    (hValid : ValidWidthMap prog w) :
    WidthMapLe (relaxStep prog w) w := by
  intro i
  unfold relaxStep WidthLe
  cases hw : w i with
  | rel32 => right; rfl
  | rel8 =>
      cases hGet : prog[i]? with
      | none => left; rfl
      | some it =>
          have hi : i < prog.length := by
            by_cases hlt : i < prog.length
            · exact hlt
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hGet; cases hGet
          have hIt : prog[i] = it := by
            rw [List.getElem?_eq_getElem hi] at hGet; injection hGet
          cases hTgt : it.branchTarget with
          | none => left; simp [hTgt]
          | some tgt =>
              cases hD : branchDisp prog w i tgt with
              | none => left; simp [hTgt, hD]
              | some d =>
                  have hFit := hValid i hi tgt d (by rw [hIt]; exact hTgt) hw hD
                  left; simp [hTgt, hD, hFit]

/-- Knaster-Tarski Optimality Theorem:
    `relaxFixpoint prog` is the LEAST valid `WidthMap` for `prog` (minimum possible number
    of `rel32` promotions and global minimum total emitted code size!). -/
theorem relaxFixpoint_least_valid (prog : List CodeItem) {w : WidthMap}
    (hValid : ValidWidthMap prog w) :
    WidthMapLe (relaxFixpoint prog) w := by
  have hPre := validWidthMap_prefixpoint prog hValid
  unfold relaxFixpoint
  suffices ∀ k wm, WidthMapLe wm w → WidthMapLe (relaxIter prog k wm) w from
    this (numBranches prog) allShort (allShort_le w)
  intro k
  induction k with
  | zero => intro wm hLe; exact hLe
  | succ k' ih =>
      intro wm hLe
      exact ih (relaxStep prog wm) (WidthMapLe.trans (relaxStep_monotone prog hLe) hPre)

/-- Global Minimum Code-Size Corollary:
    No valid `rel8`/`rel32` width assignment produces a smaller byte stream than `relaxFixpoint prog`. -/
theorem relaxFixpoint_min_code_size (prog : List CodeItem) {w : WidthMap}
    (hValid : ValidWidthMap prog w) :
    totalCodeSize prog (relaxFixpoint prog) ≤ totalCodeSize prog w :=
  offsetAt_mono prog (relaxFixpoint_least_valid prog hValid) prog.length

/-! ============================================================================
    Part 6: Byte-Addressed x86-64 Machine Emission, Target Decoding &
            Operational Simulation
            (Mirrors `emit_relaxed` & `verify_x64_relaxed` in
             `zed/backend/x64_full/branch_relax.zed`)
    ============================================================================ -/

/-- Encode a relative x86-64 branch instruction (`jmp` or `jcc`) at width `w` with signed
    displacement `disp`, matching `x64_encode_branch` in `branch_relax.zed`. -/
def encodeBranchBytes (isJcc : Bool) (cc : CondCode) (w : RelWidth) (disp : Int) : List Nat :=
  match isJcc, w with
  | false, .rel8  => [OPC_JMP_REL8, encodeRel8 disp]
  | false, .rel32 => OPC_JMP_REL32 :: encodeRel32 disp
  | true,  .rel8  => [OPC_JCC_REL8_BASE + cc.val, encodeRel8 disp]
  | true,  .rel32 => OPC_ESC_0F :: (OPC_JCC_REL32_BASE + cc.val) :: encodeRel32 disp

/-- Decoded x86-64 relative branch descriptor: `(isJcc, ccVal, signedDisp, byteLen)`. -/
structure DecodedBranch where
  isJcc   : Bool
  ccVal   : Nat
  disp    : Int
  byteLen : Nat
  deriving DecidableEq, Repr

/-- Decode a canonical x86-64 relative branch byte sequence, matching `verify_x64_relaxed`. -/
def decodeBranchBytes (bs : List Nat) : Option DecodedBranch :=
  match bs with
  | [opc, b1] =>
      if opc == OPC_JMP_REL8 then
        some ⟨false, 0, decodeRel8 b1, 2⟩
      else if OPC_JCC_REL8_BASE ≤ opc && opc < OPC_JCC_REL8_BASE + 16 then
        some ⟨true, opc - OPC_JCC_REL8_BASE, decodeRel8 b1, 2⟩
      else
        none
  | [opc, b0, b1, b2, b3] =>
      if opc == OPC_JMP_REL32 then
        some ⟨false, 0, decodeRel32 [b0, b1, b2, b3], 5⟩
      else
        none
  | [esc, opc, b0, b1, b2, b3] =>
      if esc == OPC_ESC_0F && OPC_JCC_REL32_BASE ≤ opc && opc < OPC_JCC_REL32_BASE + 16 then
        some ⟨true, opc - OPC_JCC_REL32_BASE, decodeRel32 [b0, b1, b2, b3], 6⟩
      else
        none
  | _ => none

/-- Emitted byte length of `jmp` at width `w`. -/
def jmpByteLen : RelWidth → Nat
  | .rel8  => 2
  | .rel32 => 5

/-- Emitted byte length of `jcc` at width `w`. -/
def jccByteLen : RelWidth → Nat
  | .rel8  => 2
  | .rel32 => 6

/-- Exact `jmp` byte-codec round-trip theorem (both `rel8` and `rel32`). -/
theorem decodeBranchBytes_encodeJmp (w : RelWidth) (disp : Int)
    (hFit : match w with | .rel8 => fitsRel8 disp = true | .rel32 => fitsRel32 disp = true) :
    decodeBranchBytes (encodeBranchBytes false CC_O w disp) =
      some ⟨false, 0, disp, jmpByteLen w⟩ := by
  cases w with
  | rel8 =>
      simp only [encodeBranchBytes, decodeBranchBytes, OPC_JMP_REL8, jmpByteLen, beq_self_eq_true, ↓reduceIte]
      rw [decodeRel8_encodeRel8 disp hFit]
  | rel32 =>
      unfold encodeBranchBytes encodeRel32 jmpByteLen
      dsimp only
      unfold decodeBranchBytes
      simp only [OPC_JMP_REL32, beq_self_eq_true, ↓reduceIte]
      have hDec := decodeRel32_encodeRel32 disp hFit
      unfold encodeRel32 at hDec
      dsimp only at hDec
      rw [hDec]

/-- Exact `jcc` byte-codec round-trip theorem (both `rel8` and `rel32`, all 16 condition codes). -/
theorem decodeBranchBytes_encodeJcc (cc : CondCode) (w : RelWidth) (disp : Int)
    (hFit : match w with | .rel8 => fitsRel8 disp = true | .rel32 => fitsRel32 disp = true) :
    decodeBranchBytes (encodeBranchBytes true cc w disp) =
      some ⟨true, cc.val, disp, jccByteLen w⟩ := by
  have hlt := cc.isLt
  cases w with
  | rel8 =>
      unfold encodeBranchBytes decodeBranchBytes jccByteLen
      have hNe : (OPC_JCC_REL8_BASE + cc.val == OPC_JMP_REL8) = false := by
        simp only [OPC_JCC_REL8_BASE, OPC_JMP_REL8, beq_eq_false_iff_ne]; omega
      have hRange : (decide (OPC_JCC_REL8_BASE ≤ OPC_JCC_REL8_BASE + cc.val) &&
                     decide (OPC_JCC_REL8_BASE + cc.val < OPC_JCC_REL8_BASE + 16)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        unfold OPC_JCC_REL8_BASE; omega
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, hRange]
      rw [decodeRel8_encodeRel8 disp hFit]
      have hSub : OPC_JCC_REL8_BASE + cc.val - OPC_JCC_REL8_BASE = cc.val := by omega
      rw [hSub]
  | rel32 =>
      unfold encodeBranchBytes encodeRel32 jccByteLen
      dsimp only
      unfold decodeBranchBytes
      have hRange : ((OPC_ESC_0F == OPC_ESC_0F) &&
                     decide (OPC_JCC_REL32_BASE ≤ OPC_JCC_REL32_BASE + cc.val) &&
                     decide (OPC_JCC_REL32_BASE + cc.val < OPC_JCC_REL32_BASE + 16)) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]
        unfold OPC_ESC_0F OPC_JCC_REL32_BASE; exact ⟨⟨rfl, by omega⟩, by omega⟩
      simp only [hRange, ↓reduceIte]
      have hDec := decodeRel32_encodeRel32 disp hFit
      unfold encodeRel32 at hDec
      dsimp only at hDec
      rw [hDec]
      have hSub : OPC_JCC_REL32_BASE + cc.val - OPC_JCC_REL32_BASE = cc.val := by omega
      rw [hSub]

/-- RIP-relative target address computed by x86-64 hardware: `pc + byteLen + signedDisp`. -/
def ripTargetAddr (pc : Nat) (byteLen : Nat) (disp : Int) : Int :=
  (pc : Int) + (byteLen : Int) + disp

/-- Exact Target-Address Preservation Theorem for Fixed-Point Relaxed Branches:
    For any branch item at index `i < prog.length` targeting label `tgt` (located at `tgtIdx`),
    assuming total code size fits in signed 32-bit (`≤ 2147483647`), encoding the branch under
    `wm := relaxFixpoint prog` and decoding its machine bytes computes the EXACT byte offset
    `offsetAt prog wm tgtIdx`! -/
theorem relaxed_branch_exact_target (prog : List CodeItem) (i tgtIdx : Nat)
    (hi : i < prog.length) (tgt : BlockId)
    (hLbl : labelIndex prog tgt = some tgtIdx)
    (hSmall : totalCodeSize prog (relaxFixpoint prog) ≤ 2147483647)
    (hBranch : prog[i] = .jmp tgt ∨ ∃ cc, prog[i] = .jcc cc tgt) :
    let wm := relaxFixpoint prog
    let pc := offsetAt prog wm i
    let disp := (offsetAt prog wm tgtIdx : Int) - (offsetAt prog wm (i + 1) : Int)
    match prog[i] with
    | .jmp _ =>
        ∃ db, decodeBranchBytes (encodeBranchBytes false CC_O (wm i) disp) = some db ∧
          ripTargetAddr pc db.byteLen db.disp = (offsetAt prog wm tgtIdx : Int)
    | .jcc cc _ =>
        ∃ db, decodeBranchBytes (encodeBranchBytes true cc (wm i) disp) = some db ∧
          ripTargetAddr pc db.byteLen db.disp = (offsetAt prog wm tgtIdx : Int)
    | _ => True := by
  intro wm pc disp
  have hTgtLt : tgtIdx < prog.length := labelIndex_lt prog tgt tgtIdx hLbl
  have hTgtLe : offsetAt prog wm tgtIdx ≤ totalCodeSize prog wm :=
    offsetAt_index_mono prog wm (Nat.le_of_lt hTgtLt)
  have hNextLe : offsetAt prog wm (i + 1) ≤ totalCodeSize prog wm :=
    offsetAt_index_mono prog wm (Nat.succ_le_of_lt hi)
  have hSmall' : totalCodeSize prog wm ≤ 2147483647 := hSmall
  have hFits32 : fitsRel32 disp = true := by
    unfold fitsRel32
    simp only [decide_eq_true_eq, disp]
    omega
  have hStepOff := offsetAt_succ prog wm i hi
  have hDispEq : branchDisp prog wm i tgt = some disp := by
    unfold branchDisp
    simp [hLbl, disp]
  rcases hBranch with hJmp | ⟨cc, hJcc⟩
  · rw [hJmp]
    have hTgt : prog[i].branchTarget = some tgt := by rw [hJmp]; rfl
    have hFitW : match wm i with | .rel8 => fitsRel8 disp = true | .rel32 => fitsRel32 disp = true := by
      cases hw : wm i with
      | rel8 => exact relaxFixpoint_all_rel8_valid prog i hi tgt disp hTgt hw hDispEq
      | rel32 => exact hFits32
    refine ⟨⟨false, 0, disp, jmpByteLen (wm i)⟩,
            decodeBranchBytes_encodeJmp (wm i) disp hFitW, ?_⟩
    unfold ripTargetAddr jmpByteLen
    rw [hJmp] at hStepOff
    dsimp only [itemSize] at hStepOff
    dsimp only [pc, disp]
    cases hw : wm i <;> simp only [hw] at hStepOff ⊢ <;> omega
  · rw [hJcc]
    have hTgt : prog[i].branchTarget = some tgt := by rw [hJcc]; rfl
    have hFitW : match wm i with | .rel8 => fitsRel8 disp = true | .rel32 => fitsRel32 disp = true := by
      cases hw : wm i with
      | rel8 => exact relaxFixpoint_all_rel8_valid prog i hi tgt disp hTgt hw hDispEq
      | rel32 => exact hFits32
    refine ⟨⟨true, cc.val, disp, jccByteLen (wm i)⟩,
            decodeBranchBytes_encodeJcc cc (wm i) disp hFitW, ?_⟩
    unfold ripTargetAddr jccByteLen
    rw [hJcc] at hStepOff
    dsimp only [itemSize] at hStepOff
    dsimp only [pc, disp]
    cases hw : wm i <;> simp only [hw] at hStepOff ⊢ <;> omega

/-- Byte-addressed x86-64 machine-code operational semantics executing a relaxed `CodeItem`
    stream at exact byte PCs `offsetAt prog wm idx`. -/
inductive MachStep (env : RuntimeEnv) (prog : List CodeItem) (wm : WidthMap) :
    (Option Nat × MachState) → (Option Nat × MachState) → Prop where
  | execAt
      (idx : Nat) (pc : Nat) (st st' : MachState) (nxtPc : Option Nat)
      (hPc : pc = offsetAt prog wm idx)
      (hRun : st.halted = false ∧ st.trapped = false)
      (hTrans :
        match prog[idx]? with
        | some (.instr ins _) =>
            st' = execInstr env ins st ∧
            nxtPc = if st'.halted || st'.trapped then none else some (offsetAt prog wm (idx + 1))
        | some (.nopPad _) =>
            st' = st ∧ nxtPc = some (offsetAt prog wm (idx + 1))
        | some (.label _) =>
            st' = st ∧ nxtPc = some (offsetAt prog wm (idx + 1))
        | some (.jmp tgt) =>
            ∃ tgtIdx db,
              labelIndex prog tgt = some tgtIdx ∧
              decodeBranchBytes (encodeBranchBytes false CC_O (wm idx)
                ((offsetAt prog wm tgtIdx : Int) - (offsetAt prog wm (idx + 1) : Int))) = some db ∧
              ripTargetAddr pc db.byteLen db.disp = (offsetAt prog wm tgtIdx : Int) ∧
              st' = st ∧ nxtPc = some (offsetAt prog wm tgtIdx)
        | some (.jcc cc tgt) =>
            ∃ tgtIdx db,
              labelIndex prog tgt = some tgtIdx ∧
              decodeBranchBytes (encodeBranchBytes true cc (wm idx)
                ((offsetAt prog wm tgtIdx : Int) - (offsetAt prog wm (idx + 1) : Int))) = some db ∧
              ripTargetAddr pc db.byteLen db.disp = (offsetAt prog wm tgtIdx : Int) ∧
              st' = st ∧
              nxtPc = if evalCond cc st.flags
                      then some (offsetAt prog wm tgtIdx)
                      else some (offsetAt prog wm (idx + 1))
        | some (.ret reg) =>
            st' = { st with halted := true, retVal := st.regs reg } ∧ nxtPc = none
        | some (.trap code) =>
            st' = { st with trapped := true, trapCode := code } ∧ nxtPc = none
        | none => False) :
      MachStep env prog wm (some pc, st) (nxtPc, st')

/-- Multi-step byte-addressed x86-64 machine execution. -/
inductive MachSteps (env : RuntimeEnv) (prog : List CodeItem) (wm : WidthMap) :
    (Option Nat × MachState) → (Option Nat × MachState) → Prop where
  | refl (s : Option Nat × MachState) : MachSteps env prog wm s s
  | step {s₁ s₂ s₃ : Option Nat × MachState}
      (h1 : MachStep env prog wm s₁ s₂) (h2 : MachSteps env prog wm s₂ s₃) :
      MachSteps env prog wm s₁ s₃

theorem MachSteps.trans {env : RuntimeEnv} {prog : List CodeItem} {wm : WidthMap}
    {s₁ s₂ s₃ : Option Nat × MachState}
    (h₁ : MachSteps env prog wm s₁ s₂) (h₂ : MachSteps env prog wm s₂ s₃) :
    MachSteps env prog wm s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Map a `TermItem` to its corresponding `CodeItem`. -/
def termItemToCode : TermItem → CodeItem
  | .jmp tgt    => .jmp tgt
  | .jcc cc tgt => .jcc cc tgt
  | .ret reg    => .ret reg
  | .trap code  => .trap code

/-- Lift a `LaidOutBlock` to a concrete sequence of `CodeItem`s (`label`, instructions,
    terminator items). -/
def blockToCodeItems (instrLen : Instr → Nat) (blk : LaidOutBlock) : List CodeItem :=
  (.label blk.id) ::
  (blk.instrs.map (fun i => .instr i (instrLen i))) ++
  (blk.termItems.map termItemToCode)

/-- Lower an entire `LaidOutFunc` into a flat `List CodeItem` ready for `relaxFixpoint`. -/
def emitLaidOutProg (instrLen : Instr → Nat) (lf : LaidOutFunc) : List CodeItem :=
  lf.blocks.flatMap (blockToCodeItems instrLen)

/-- Helper: executing a contiguous slice of `.instr` items in `prog` from `idx` matches `execInstrs`. -/
theorem machSteps_execInstrs (env : RuntimeEnv) (prog : List CodeItem) (wm : WidthMap)
    (insList : List Instr) :
    ∀ (idx : Nat) (st : MachState),
      (∀ k (hk : k < insList.length),
        ∃ len, prog[idx + k]? = some (.instr insList[k] len)) →
      st.halted = false ∧ st.trapped = false →
      let st' := execInstrs env insList st
      MachSteps env prog wm (some (offsetAt prog wm idx), st)
        (if st'.halted || st'.trapped then none else some (offsetAt prog wm (idx + insList.length)), st') := by
  induction insList with
  | nil =>
      intro idx st _ hRun
      simp [execInstrs, hRun.1, hRun.2]
      exact .refl _
  | cons ins rest ih =>
      intro idx st hSlice hRun
      rcases hSlice 0 (by simp) with ⟨len, hAt0⟩
      simp only [Nat.add_zero, List.getElem_cons_zero] at hAt0
      let st1 := execInstr env ins st
      have step1 : MachStep env prog wm (some (offsetAt prog wm idx), st)
          (if st1.halted || st1.trapped then none else some (offsetAt prog wm (idx + 1)), st1) := by
        refine .execAt idx (offsetAt prog wm idx) st st1 _ rfl hRun ?_
        rw [hAt0]
        exact ⟨rfl, rfl⟩
      cases hHalt : st1.halted with
      | true =>
          have hRest : execInstrs env (ins :: rest) st = st1 := execInstrs_halted env rest st1 hHalt
          have hEqGoal : (if ((execInstrs env (ins :: rest) st).halted ||
                              (execInstrs env (ins :: rest) st).trapped) = true then none
                          else some (offsetAt prog wm (idx + (ins :: rest).length)),
                          execInstrs env (ins :: rest) st) = (none, st1) := by
            simp only [hRest, hHalt, Bool.true_or, ↓reduceIte]
          dsimp only
          rw [hEqGoal]
          simp only [st1, hHalt, Bool.true_or, ↓reduceIte] at step1
          exact .step step1 (.refl _)
      | false =>
          cases hTrap : st1.trapped with
          | true =>
              have hRest : execInstrs env (ins :: rest) st = st1 := execInstrs_trapped env rest st1 hTrap
              have hEqGoal : (if ((execInstrs env (ins :: rest) st).halted ||
                                  (execInstrs env (ins :: rest) st).trapped) = true then none
                              else some (offsetAt prog wm (idx + (ins :: rest).length)),
                              execInstrs env (ins :: rest) st) = (none, st1) := by
                simp only [hRest, hHalt, hTrap, Bool.false_or, ↓reduceIte]
              dsimp only
              rw [hEqGoal]
              simp only [st1, hHalt, hTrap, Bool.false_or, ↓reduceIte] at step1
              exact .step step1 (.refl _)
          | false =>
              simp only [st1, hHalt, hTrap, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at step1
              have hSlice' : ∀ k (hk : k < rest.length),
                  ∃ len', prog[(idx + 1) + k]? = some (.instr rest[k] len') := by
                intro k hk
                have hk' : k + 1 < (ins :: rest).length := by simp; omega
                rcases hSlice (k + 1) hk' with ⟨len', hAt⟩
                have hIdxEq : idx + (k + 1) = (idx + 1) + k := by omega
                rw [hIdxEq] at hAt
                exact ⟨len', hAt⟩
              have hTail := ih (idx + 1) st1 hSlice' ⟨hHalt, hTrap⟩
              have hLenEq : (idx + 1) + rest.length = idx + (ins :: rest).length := by
                simp only [List.length_cons]; omega
              rw [hLenEq] at hTail
              exact .step step1 hTail

/-- Structural correspondence between a `LaidOutFunc` and its relaxed `CodeItem` stream `prog`
    under `wm := relaxFixpoint prog`. -/
structure RelaxedProgWf (lf : LaidOutFunc) (prog : List CodeItem) : Prop where
  code_fits_rel32 : totalCodeSize prog (relaxFixpoint prog) ≤ 2147483647
  entry_has_label : ∃ idx, labelIndex prog lf.entry = some idx
  blocks_aligned :
    ∀ bid blk, lf.getBlock bid = some blk →
      ∃ lblIdx,
        labelIndex prog bid = some lblIdx ∧
        prog[lblIdx]? = some (.label bid) ∧
        (∀ k (hk : k < blk.instrs.length),
          ∃ len, prog[lblIdx + 1 + k]? = some (.instr blk.instrs[k] len)) ∧
        (∀ k (hk : k < blk.termItems.length),
          prog[lblIdx + 1 + blk.instrs.length + k]? = some (termItemToCode blk.termItems[k])) ∧
        (∀ tgt, (.jmp tgt ∈ blk.termItems ∨ ∃ cc, .jcc cc tgt ∈ blk.termItems) →
          ∃ tIdx, labelIndex prog tgt = some tIdx) ∧
        (blk.termItems = [] → blk.nextPhys.isSome = true) ∧
        (∀ k (hk : k < blk.termItems.length),
          (∃ cc tgt, blk.termItems[k] = .jcc cc tgt) →
          k + 1 = blk.termItems.length → blk.nextPhys.isSome = true) ∧
        (match blk.nextPhys with
         | some np =>
             ∃ npIdx,
               labelIndex prog np = some npIdx ∧
               offsetAt prog (relaxFixpoint prog) (lblIdx + 1 + blk.instrs.length + blk.termItems.length) =
                 offsetAt prog (relaxFixpoint prog) npIdx
         | none => True)

/-- Helper: executing `termItems` in the relaxed machine stream matches `execTermItems`. -/
theorem machSteps_execTermItems (env : RuntimeEnv) (prog : List CodeItem)
    (hSmall : totalCodeSize prog (relaxFixpoint prog) ≤ 2147483647)
    (items : List TermItem) (nextPhys : Option BlockId) :
    ∀ (baseIdx : Nat) (st : MachState),
      st.halted = false ∧ st.trapped = false →
      (∀ k (hk : k < items.length),
        prog[baseIdx + k]? = some (termItemToCode items[k])) →
      (∀ tgt, (.jmp tgt ∈ items ∨ ∃ cc, .jcc cc tgt ∈ items) →
        ∃ tIdx, labelIndex prog tgt = some tIdx) →
      (items = [] → nextPhys.isSome = true) →
      (∀ k (hk : k < items.length),
        (∃ cc tgt, items[k] = .jcc cc tgt) →
        k + 1 = items.length → nextPhys.isSome = true) →
      (match nextPhys with
       | some np =>
           ∃ npIdx, labelIndex prog np = some npIdx ∧
             offsetAt prog (relaxFixpoint prog) (baseIdx + items.length) =
               offsetAt prog (relaxFixpoint prog) npIdx
       | none => True) →
      let (nxt, st') := execTermItems items nextPhys st
      (match nxt with
       | none =>
           MachSteps env prog (relaxFixpoint prog)
             (some (offsetAt prog (relaxFixpoint prog) baseIdx), st) (none, st')
       | some tgt =>
           ∃ tIdx, labelIndex prog tgt = some tIdx ∧
             MachSteps env prog (relaxFixpoint prog)
               (some (offsetAt prog (relaxFixpoint prog) baseIdx), st)
               (some (offsetAt prog (relaxFixpoint prog) tIdx), st')) := by
  induction items with
  | nil =>
      intro baseIdx st hRun _ _ hNil _ hNext
      dsimp only [execTermItems]
      simp only [hRun.1, hRun.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases nextPhys with
      | none =>
          have hSome := hNil rfl
          simp at hSome
      | some np =>
          rcases hNext with ⟨npIdx, hLbl, hOff⟩
          simp only [List.length_nil, Nat.add_zero] at hOff
          exact ⟨npIdx, hLbl, by rw [hOff]; exact .refl _⟩
  | cons ti rest ih =>
      intro baseIdx st hRun hSlice hTgts _ hJccEnd hNext
      have hAt0 := hSlice 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hAt0
      have hLt0 : baseIdx < prog.length := by
        by_cases hlt : baseIdx < prog.length
        · exact hlt
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hAt0; cases hAt0
      have hGet0 : prog[baseIdx] = termItemToCode ti := by
        rw [List.getElem?_eq_getElem hLt0] at hAt0
        injection hAt0
      dsimp only
      unfold execTermItems
      simp only [hRun.1, hRun.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases ti with
      | jmp tgt =>
          simp only [termItemToCode] at hAt0 hGet0
          rcases hTgts tgt (Or.inl (by simp)) with ⟨tIdx, hLbl⟩
          have hExact := relaxed_branch_exact_target prog baseIdx tIdx hLt0 tgt hLbl hSmall
            (Or.inl hGet0)
          rw [hGet0] at hExact
          rcases hExact with ⟨db, hDec, hRip⟩
          have step1 : MachStep env prog (relaxFixpoint prog)
              (some (offsetAt prog (relaxFixpoint prog) baseIdx), st)
              (some (offsetAt prog (relaxFixpoint prog) tIdx), st) := by
            refine .execAt baseIdx (offsetAt prog (relaxFixpoint prog) baseIdx) st st _ rfl hRun ?_
            rw [hAt0]
            exact ⟨tIdx, db, hLbl, hDec, hRip, rfl, rfl⟩
          exact ⟨tIdx, hLbl, .step step1 (.refl _)⟩
      | jcc cc tgt =>
          simp only [termItemToCode] at hAt0 hGet0
          rcases hTgts tgt (Or.inr ⟨cc, by simp⟩) with ⟨tIdx, hLbl⟩
          have hExact := relaxed_branch_exact_target prog baseIdx tIdx hLt0 tgt hLbl hSmall
            (Or.inr ⟨cc, hGet0⟩)
          rw [hGet0] at hExact
          rcases hExact with ⟨db, hDec, hRip⟩
          cases hCond : evalCond cc st.flags with
          | true =>
              simp only [hCond, ↓reduceIte]
              have step1 : MachStep env prog (relaxFixpoint prog)
                  (some (offsetAt prog (relaxFixpoint prog) baseIdx), st)
                  (some (offsetAt prog (relaxFixpoint prog) tIdx), st) := by
                refine .execAt baseIdx (offsetAt prog (relaxFixpoint prog) baseIdx) st st _ rfl hRun ?_
                rw [hAt0]
                exact ⟨tIdx, db, hLbl, hDec, hRip, rfl, by simp [hCond]⟩
              exact ⟨tIdx, hLbl, .step step1 (.refl _)⟩
          | false =>
              simp only [hCond, Bool.false_eq_true, ↓reduceIte]
              have step1 : MachStep env prog (relaxFixpoint prog)
                  (some (offsetAt prog (relaxFixpoint prog) baseIdx), st)
                  (some (offsetAt prog (relaxFixpoint prog) (baseIdx + 1)), st) := by
                refine .execAt baseIdx (offsetAt prog (relaxFixpoint prog) baseIdx) st st _ rfl hRun ?_
                rw [hAt0]
                exact ⟨tIdx, db, hLbl, hDec, hRip, rfl, by simp [hCond]⟩
              have hSlice' : ∀ k (hk : k < rest.length),
                  prog[(baseIdx + 1) + k]? = some (termItemToCode rest[k]) := by
                intro k hk
                have hk' : k + 1 < (TermItem.jcc cc tgt :: rest).length := by simp; omega
                have h := hSlice (k + 1) hk'
                have hEq : baseIdx + (k + 1) = (baseIdx + 1) + k := by omega
                rw [hEq] at h
                exact h
              have hTgts' : ∀ t, (.jmp t ∈ rest ∨ ∃ c, .jcc c t ∈ rest) →
                  ∃ tIdx', labelIndex prog t = some tIdx' := by
                intro t ht
                apply hTgts t
                cases ht with
                | inl h1 => exact Or.inl (by simp [h1])
                | inr h2 => rcases h2 with ⟨c, hc⟩; exact Or.inr ⟨c, by simp [hc]⟩
              have hNil' : rest = [] → nextPhys.isSome = true := by
                intro hR
                subst hR
                exact hJccEnd 0 (by simp) ⟨cc, tgt, rfl⟩ (by simp)
              have hJccEnd' : ∀ k (hk : k < rest.length),
                  (∃ c t, rest[k] = .jcc c t) →
                  k + 1 = rest.length → nextPhys.isSome = true := by
                intro k hk hIs hEnd
                exact hJccEnd (k + 1) (by simp; omega) hIs (by simp; omega)
              have hNext' : match nextPhys with
                  | some np =>
                      ∃ npIdx, labelIndex prog np = some npIdx ∧
                        offsetAt prog (relaxFixpoint prog) ((baseIdx + 1) + rest.length) =
                          offsetAt prog (relaxFixpoint prog) npIdx
                  | none => True := by
                cases nextPhys with
                | none => trivial
                | some np =>
                    rcases hNext with ⟨npIdx, hNpLbl, hNpOff⟩
                    have hEq : (baseIdx + 1) + rest.length = baseIdx + (TermItem.jcc cc tgt :: rest).length := by
                      simp only [List.length_cons]; omega
                    rw [hEq]
                    exact ⟨npIdx, hNpLbl, hNpOff⟩
              have hTail := ih (baseIdx + 1) st hRun hSlice' hTgts' hNil' hJccEnd' hNext'
              cases hExec : execTermItems rest nextPhys st with
              | mk nxt' st' =>
                  rw [hExec] at hTail
                  cases nxt' with
                  | none => exact .step step1 hTail
                  | some tgt' =>
                      rcases hTail with ⟨tIdx', hLbl', hSteps'⟩
                      exact ⟨tIdx', hLbl', .step step1 hSteps'⟩
      | ret reg =>
          simp only [termItemToCode] at hAt0
          dsimp only
          have step1 : MachStep env prog (relaxFixpoint prog)
              (some (offsetAt prog (relaxFixpoint prog) baseIdx), st)
              (none, { st with halted := true, retVal := st.regs reg }) := by
            refine .execAt baseIdx (offsetAt prog (relaxFixpoint prog) baseIdx) st _ none rfl hRun ?_
            rw [hAt0]
            exact ⟨rfl, rfl⟩
          have hStEq : ({ st with halted := true, retVal := st.regs reg } : MachState) =
              { regs := st.regs, flags := st.flags, mem := st.mem,
                halted := true, retVal := st.regs reg, trapped := false, trapCode := st.trapCode } := by
            rcases st with ⟨r, f, m, h, rv, t, tc⟩
            simp only at hRun
            simp [hRun.2]
          rw [← hStEq]
          exact .step step1 (.refl _)
      | trap code =>
          simp only [termItemToCode] at hAt0
          dsimp only
          have step1 : MachStep env prog (relaxFixpoint prog)
              (some (offsetAt prog (relaxFixpoint prog) baseIdx), st)
              (none, { st with trapped := true, trapCode := code }) := by
            refine .execAt baseIdx (offsetAt prog (relaxFixpoint prog) baseIdx) st _ none rfl hRun ?_
            rw [hAt0]
            exact ⟨rfl, rfl⟩
          have hStEq : ({ st with trapped := true, trapCode := code } : MachState) =
              { regs := st.regs, flags := st.flags, mem := st.mem,
                halted := false, retVal := st.retVal, trapped := true, trapCode := code } := by
            rcases st with ⟨r, f, m, h, rv, t, tc⟩
            simp only at hRun
            simp [hRun.1]
          rw [← hStEq]
          exact .step step1 (.refl _)

/-- Single-step simulation from `LaidOutFunc` to byte-addressed `MachSteps` under `relaxFixpoint`. -/
theorem relax_step_simulation (env : RuntimeEnv) {lf : LaidOutFunc} {prog : List CodeItem}
    (hwf : RelaxedProgWf lf prog)
    {bid : BlockId} {st st' : MachState} {nxt : Option BlockId}
    (hStep : LaidOutStep env lf (some bid, st) (nxt, st')) :
    ∃ lblIdx, labelIndex prog bid = some lblIdx ∧
      match nxt with
      | none =>
          MachSteps env prog (relaxFixpoint prog)
            (some (offsetAt prog (relaxFixpoint prog) lblIdx), st) (none, st')
      | some nxtBid =>
          ∃ nxtIdx, labelIndex prog nxtBid = some nxtIdx ∧
            MachSteps env prog (relaxFixpoint prog)
              (some (offsetAt prog (relaxFixpoint prog) lblIdx), st)
              (some (offsetAt prog (relaxFixpoint prog) nxtIdx), st') := by
  cases hStep with
  | execBlock _ blk _ st1 _ _ hGet hRun hBody hTerm =>
    rcases hwf.blocks_aligned bid blk hGet with
      ⟨lblIdx, hLbl, hAtLbl, hIns, hTermSlice, hTgts, hNil, hJccEnd, hNext⟩
    refine ⟨lblIdx, hLbl, ?_⟩
    have stepLbl : MachStep env prog (relaxFixpoint prog)
        (some (offsetAt prog (relaxFixpoint prog) lblIdx), st)
        (some (offsetAt prog (relaxFixpoint prog) (lblIdx + 1)), st) := by
      refine .execAt lblIdx (offsetAt prog (relaxFixpoint prog) lblIdx) st st _ rfl hRun ?_
      rw [hAtLbl]
      exact ⟨rfl, rfl⟩
    have hInsSteps := machSteps_execInstrs env prog (relaxFixpoint prog) blk.instrs
      (lblIdx + 1) st hIns hRun
    rw [← hBody] at hInsSteps
    cases hHalt : st1.halted with
    | true =>
        simp only [hHalt, Bool.true_or, ↓reduceIte] at hInsSteps
        have hStop : execTermItems blk.termItems blk.nextPhys st1 = (none, st1) := by
          unfold execTermItems; simp [hHalt]
        rw [hStop] at hTerm
        injection hTerm with hNxt hSt
        subst hNxt; subst hSt
        exact .step stepLbl hInsSteps
    | false =>
        cases hTrap : st1.trapped with
        | true =>
            simp only [hHalt, hTrap, Bool.false_or, ↓reduceIte] at hInsSteps
            have hStop : execTermItems blk.termItems blk.nextPhys st1 = (none, st1) := by
              unfold execTermItems; simp [hTrap]
            rw [hStop] at hTerm
            injection hTerm with hNxt hSt
            subst hNxt; subst hSt
            exact .step stepLbl hInsSteps
        | false =>
            simp only [hHalt, hTrap, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hInsSteps
            have hTermSteps := machSteps_execTermItems env prog hwf.code_fits_rel32
              blk.termItems blk.nextPhys (lblIdx + 1 + blk.instrs.length) st1
              ⟨hHalt, hTrap⟩ hTermSlice hTgts hNil hJccEnd hNext
            rw [hTerm] at hTermSteps
            cases nxt with
            | none =>
                exact .step stepLbl (MachSteps.trans hInsSteps hTermSteps)
            | some nxtBid =>
                rcases hTermSteps with ⟨nxtIdx, hNxtLbl, hNxtSteps⟩
                exact ⟨nxtIdx, hNxtLbl, .step stepLbl (MachSteps.trans hInsSteps hNxtSteps)⟩

/-- Multi-step simulation from `LaidOutFunc` to byte-addressed `MachSteps` under `relaxFixpoint`. -/
theorem relax_multistep_simulation (env : RuntimeEnv) {lf : LaidOutFunc} {prog : List CodeItem}
    (hwf : RelaxedProgWf lf prog) :
    ∀ {s₁ s₂ : Option BlockId × MachState},
      LaidOutSteps env lf s₁ s₂ →
      match s₁.1, s₂.1 with
      | some b1, none =>
          ∃ idx1, labelIndex prog b1 = some idx1 ∧
            MachSteps env prog (relaxFixpoint prog)
              (some (offsetAt prog (relaxFixpoint prog) idx1), s₁.2) (none, s₂.2)
      | some b1, some b2 =>
          ∀ idx1, labelIndex prog b1 = some idx1 →
            ∃ idx2, labelIndex prog b2 = some idx2 ∧
              MachSteps env prog (relaxFixpoint prog)
                (some (offsetAt prog (relaxFixpoint prog) idx1), s₁.2)
                (some (offsetAt prog (relaxFixpoint prog) idx2), s₂.2)
      | none, none => s₁.2 = s₂.2
      | none, some _ => False := by
  intro s₁ s₂ hSteps
  induction hSteps with
  | refl s =>
      rcases s with ⟨ob, st⟩
      cases ob with
      | none => rfl
      | some b =>
          intro idx1 hLbl1
          exact ⟨idx1, hLbl1, .refl _⟩
  | step hs _ ih =>
      rename_i s1 s2 s3 hTail
      rcases s1 with ⟨ob1, st1⟩
      rcases s2 with ⟨ob2, st2⟩
      rcases s3 with ⟨ob3, st3⟩
      cases ob1 with
      | none => cases hs
      | some b1 =>
          rcases relax_step_simulation env hwf hs with ⟨idx1, hLbl1, hSim1⟩
          cases ob2 with
          | none =>
              cases ob3 with
              | none =>
                  dsimp only at ih
                  rw [← ih]
                  exact ⟨idx1, hLbl1, hSim1⟩
              | some _ => exact False.elim ih
          | some b2 =>
              rcases hSim1 with ⟨idx2, hLbl2, hM1⟩
              cases ob3 with
              | none =>
                  rcases ih with ⟨idx2', hLbl2', hM2⟩
                  rw [hLbl2] at hLbl2'
                  injection hLbl2' with hEq
                  subst hEq
                  exact ⟨idx1, hLbl1, MachSteps.trans hM1 hM2⟩
              | some b3 =>
                  intro idx1' hLbl1'
                  rw [hLbl1] at hLbl1'
                  injection hLbl1' with hEq
                  subst hEq
                  rcases ih idx2 hLbl2 with ⟨idx3, hLbl3, hM2⟩
                  exact ⟨idx3, hLbl3, MachSteps.trans hM1 hM2⟩

/-! ============================================================================
    Part 7: End-to-End Composed v18b Pipeline Soundness Theorem
            (Cold-Stub Outlining -> PGO Branch-Probability Layout ->
             Monotonic Optimistic `rel8`/`rel32` Branch Relaxation)
    ============================================================================ -/

/-- Master End-to-End Soundness Theorem for the v18b PGO + Cold-Stub + Branch-Relaxation Pipeline:
    Composing:
      1. v18b PGO cold-stub outlining (`OutlineRel fn outlined`),
      2. PGO branch-probability hot-trace layout & polarity inversion (`LayoutBlockMatch outlined lf`),
      3. Monotonic optimistic `rel8`/`rel32` fixed-point branch relaxation (`wm := relaxFixpoint prog`),
      4. x86-64 byte-addressed machine execution (`RelaxedProgWf lf prog`),
    guarantees ALL FOUR properties simultaneously:
      (A) Exact end-to-end control-flow and instruction semantics preservation:
          every terminating or trapping CFG execution from `fn.entry` is simulated by
          byte-addressed x86-64 machine execution from `offsetAt prog wm entryIdx` with
          identical final `MachState` (`regs`, `flags`, `mem`, `halted`, `retVal`, `trapped`, `trapCode`);
      (B) Bounded fixed-point convergence of branch relaxation (`relaxStep prog wm = wm`);
      (C) Global minimum emitted code size among all valid `rel8`/`rel32` width assignments;
      (D) Exact two's-complement RIP-relative target-address decoding for every relaxed branch. -/
theorem superopt_pgo_relax_e2e_sound
    (env : RuntimeEnv)
    (fn : CfgFunc) (outlined : PlainCfg) (lf : LaidOutFunc) (prog : List CodeItem)
    (hOutline : OutlineRel fn outlined)
    (hLayout  : LayoutBlockMatch outlined lf)
    (hRelaxWf : RelaxedProgWf lf prog)
    (st₀ stFinal : MachState)
    (hExec : CfgSteps env fn (some fn.entry, st₀) (none, stFinal)) :
    let wm := relaxFixpoint prog
    (∃ entryIdx,
      labelIndex prog fn.entry = some entryIdx ∧
      MachSteps env prog wm (some (offsetAt prog wm entryIdx), st₀) (none, stFinal)) ∧
    (∀ i, relaxStep prog wm i = wm i) ∧
    (∀ w, ValidWidthMap prog w → totalCodeSize prog wm ≤ totalCodeSize prog w) ∧
    (∀ i tgtIdx (hi : i < prog.length) (tgt : BlockId),
      labelIndex prog tgt = some tgtIdx →
      (prog[i] = .jmp tgt ∨ ∃ cc, prog[i] = .jcc cc tgt) →
      let pc := offsetAt prog wm i
      let disp := (offsetAt prog wm tgtIdx : Int) - (offsetAt prog wm (i + 1) : Int)
      match prog[i] with
      | .jmp _ =>
          ∃ db, decodeBranchBytes (encodeBranchBytes false CC_O (wm i) disp) = some db ∧
            ripTargetAddr pc db.byteLen db.disp = (offsetAt prog wm tgtIdx : Int)
      | .jcc cc _ =>
          ∃ db, decodeBranchBytes (encodeBranchBytes true cc (wm i) disp) = some db ∧
            ripTargetAddr pc db.byteLen db.disp = (offsetAt prog wm tgtIdx : Int)
      | _ => True) := by
  intro wm
  have hPlain : PlainSteps env outlined (some fn.entry, st₀) (none, stFinal) :=
    outline_multistep_sim env hOutline hExec
  have hLaid : LaidOutSteps env lf (some fn.entry, st₀) (none, stFinal) :=
    pgo_layout_multistep_bisim env hLayout hPlain
  have hMach := relax_multistep_simulation env hRelaxWf hLaid
  refine ⟨hMach, relaxFixpoint_is_fixpoint prog, ?_, ?_⟩
  · intro w hValid
    exact relaxFixpoint_min_code_size prog hValid
  · intro i tgtIdx hi tgt hLbl hBr
    exact relaxed_branch_exact_target prog i tgtIdx hi tgt hLbl hRelaxWf.code_fits_rel32 hBr

/-! ============================================================================
    Part 8: Negative-Control Counterexamples (`¬ ...`), Executable Positive
            Witnesses (`decide`), & Zero-Trust Axiom Audit
    ============================================================================ -/

/-! ### 8.1 Negative-Control Counterexample Theorems -/

/-- Counterexample 1: Dropping entry-block pinning (`posOf 0 ≠ 0`) violates `LayoutPermWf`. -/
theorem neg_drop_entry_pinning_fails :
    ¬ LayoutPermWf 2 (fun _ => false)
        { order := [1, 0], posOf := fun b => if b == 0 then 1 else 0, coldSplitIdx := 2 } := by
  intro hwf
  have hPin := hwf.pin_entry (by omega)
  simp at hPin

/-- Counterexample 2: Placing `taken` as the fallthrough WITHOUT inverting the condition code
    (`jcc CC_E fall` instead of `jcc CC_NE fall`) flips control flow when `zf = true`! -/
theorem neg_drop_branch_inversion_flips_cf :
    let st : MachState :=
      { MachState.init (fun _ => 0) (fun _ => 0) with flags := { Flags.zero with zf := true } }
    execTermItems [.jcc CC_E 2] (some 1) st ≠
    evalTerm (.jcc CC_E 1 2 950) st := by
  intro st hEq
  have h1 : (execTermItems [.jcc CC_E 2] (some 1) st).1 = some 2 := rfl
  have h2 : (evalTerm (.jcc CC_E 1 2 950) st).1 = some 1 := rfl
  rw [hEq] at h1
  rw [h2] at h1
  cases h1

/-- Concrete cascading relaxation program mirroring `test_x64_branch_relax_cascading_chain` in
    `zed/backend/x64_full/branch_relax.zed`:
    `[jcc CC_E L0, jmp L1, nopPad 124, label L0, nopPad 4, label L1]`.
    - Pass 0 (all short): `jcc` at 0..2, `jmp` at 2..4, `nop 124` at 4..128, `L0` at 128, `nop 4` at 128..132, `L1` at 132.
      `jcc -> L0`: disp = 128 - 2 = 126 (fits rel8!).
      `jmp -> L1`: disp = 132 - 4 = 128 (OVERFLOWS rel8! promoted to rel32 = 5 B).
    - Pass 1 (after 1 step): `jcc` at 0..2, `jmp` at 2..7, `nop 124` at 7..131, `L0` at 131.
      NOW `jcc -> L0` has disp = 131 - 2 = 129 (OVERFLOWS rel8!).
    - Pass 2 (fixpoint): BOTH branches are `rel32`, total size = 6 + 5 + 128 = 139 B! -/
def cascadingProg : List CodeItem :=
  [.jcc CC_E 0, .jmp 1, .nopPad 124, .label 0, .nopPad 4, .label 1]

/-- Counterexample 3: A single pass (`relaxStep cascadingProg allShort`) is NOT a valid width
    assignment because inner branch growth cascades into the outer `jcc`, pushing its
    displacement from `126` to `129 > 127`! -/
theorem neg_single_pass_relax_fails_cascade :
    ¬ ValidWidthMap cascadingProg (relaxStep cascadingProg allShort) := by
  intro hValid
  have hFit := hValid 0 (by decide) 0 129 rfl (by decide) (by decide)
  have hFalse : fitsRel8 129 = false := by decide
  rw [hFalse] at hFit
  cases hFit

/-- Counterexample 4: Omitting `saveRegs`/`restoreRegs` around a clobbering cold call
    corrupts live caller register `REG_RBX` (42 -> 999). -/
theorem neg_missing_cold_stub_save_corrupts_live_reg :
    let env : RuntimeEnv :=
      ⟨fun _ _ m => (m, fun r => if r == REG_RBX then 999 else 0, false, 0)⟩
    let st0 : MachState := MachState.init (fun r => if r == REG_RBX then 42 else 0) (fun _ => 0)
    (execInstr env (.coldCall 1 REG_RDI [REG_RBX]) st0).regs REG_RBX ≠ st0.regs REG_RBX := by
  decide

/-- Counterexample 5: Encoding `+128` as 8-bit two's-complement `rel8` wraps around to `-128`
    (jumping backward instead of forward!). -/
theorem neg_rel8_overflow_wraps_backward :
    decodeRel8 (encodeRel8 128) = -128 ∧ decodeRel8 (encodeRel8 128) ≠ 128 := by
  decide

/-- Counterexample 6: Omitting the x86-64 instruction length (`+5`) from RIP-relative target
    computation misses the target label address! -/
theorem neg_missing_rip_len_corrupts_target :
    let pc : Nat := 10
    let target : Nat := 200
    let disp : Int := (target : Int) - ((pc + 5 : Nat) : Int)
    (pc : Int) + disp ≠ (target : Int) := by
  decide

/-! ### 8.2 Executable Kernel-Checked Positive Witnesses (`decide`) -/

/-- Witness 1: Exact `rel8`/`rel32` displacement boundaries (`127`, `128`, `-128`, `-129`)
    and exact two's-complement round-trip, mirroring `test_x64_branch_relax_exact_boundaries`. -/
theorem witness_rel8_exact_boundaries :
    fitsRel8 127 = true ∧
    fitsRel8 128 = false ∧
    fitsRel8 (-128) = true ∧
    fitsRel8 (-129) = false ∧
    decodeRel8 (encodeRel8 127) = 127 ∧
    decodeRel8 (encodeRel8 (-128)) = -128 ∧
    decodeRel8 (encodeRel8 0) = 0 ∧
    decodeRel32 (encodeRel32 128) = 128 ∧
    decodeRel32 (encodeRel32 (-129)) = -129 := by
  decide

/-- Witness 2: Cascading multi-pass relaxation (`cascadingProg`) converges in 2 passes,
    promoting both branches to `rel32` with exact total size `6 + 5 + 128 = 139` bytes
    and exact decoded target addresses (`135` for `L0`, `139` for `L1`). -/
theorem witness_cascading_relax_converges :
    let wm := relaxFixpoint cascadingProg
    wm 0 = .rel32 ∧
    wm 1 = .rel32 ∧
    totalCodeSize cascadingProg wm = 139 ∧
    offsetAt cascadingProg wm 3 = 135 ∧
    offsetAt cascadingProg wm 5 = 139 ∧
    branchDisp cascadingProg wm 0 0 = some 129 ∧
    branchDisp cascadingProg wm 1 1 = some 128 := by
  decide

/-- Hot-loop program mirroring `test_x64_branch_relax_hot_loop_savings` in `branch_relax.zed`:
    4 branches (2 `jcc`, 2 `jmp`) with `8 + 8 + 4 = 20` bytes of body. -/
def hotLoopProg : List CodeItem :=
  [.label 0, .nopPad 8, .jcc CC_E 1, .nopPad 8, .jcc CC_NE 0, .nopPad 4, .jmp 0, .label 1, .jmp 0]

/-- Witness 3: All 4 branches in `hotLoopProg` stay 2-byte `rel8`, achieving total code size
    `28` bytes (saving `14` bytes vs `42` bytes all-`rel32`: `2*3 + 2*4 = 14`). -/
theorem witness_hot_loop_rel8_savings :
    let wm := relaxFixpoint hotLoopProg
    wm 2 = .rel8 ∧
    wm 4 = .rel8 ∧
    wm 6 = .rel8 ∧
    wm 8 = .rel8 ∧
    totalCodeSize hotLoopProg wm = 28 ∧
    totalCodeSize hotLoopProg (fun _ => .rel32) = 42 ∧
    totalCodeSize hotLoopProg (fun _ => .rel32) - totalCodeSize hotLoopProg wm = 14 := by
  decide

/-- Witness 4: PGO branch-probability layout places hot taken block `1` adjacent to entry `0`,
    inverting `jcc CC_E 1 2 990` into `[jcc CC_NE 2]` and eliding fallthrough `jmp 1` to `[]`. -/
theorem witness_pgo_polarity_inversion_and_fallthrough :
    lowerTermToLayout (.jcc CC_E 1 2 990) (some 1) = [.jcc CC_NE 2] ∧
    lowerTermToLayout (.jmp 1) (some 1) = [] ∧
    lowerTermToLayout (.jcc CC_E 1 2 10) (some 2) = [.jcc CC_E 1] := by
  decide

/-- Witness 5: Cold-stub outlining preserves live register `REG_RBX = 42` across a clobbering
    runtime slow-path call when `saveRegs`/`restoreRegs` wraps the call. -/
theorem witness_cold_stub_preserves_live_reg :
    let env : RuntimeEnv :=
      ⟨fun _ _ m => (m, fun r => if r == REG_RBX then 999 else 0, false, 0)⟩
    let st0 : MachState :=
      MachState.init (fun r => if r == REG_RBX then 42 else if r == REG_RBP then 1000 else 0)
                     (fun _ => 0)
    let stub := coldStubInstrs ⟨1, REG_RDI, [REG_RBX], [REG_RBX], -16⟩
    let st1 := execInstrs env stub st0
    st1.trapped = false ∧ st1.regs REG_RBX = 42 := by
  decide

/-- Witness 6: Fail-closed PGO profile validator accepts valid `.zprof` profiles and rejects
    bad magic, bad version, stale fingerprint, and malformed edge targets. -/
theorem witness_pgo_profile_validation :
    validatePgoProfile 12345 3 ⟨PGO_MAGIC, PGO_VERSION, 12345, 3, [(0, 1, 990), (0, 2, 10)]⟩ = .applied ∧
    validatePgoProfile 12345 3 ⟨999, PGO_VERSION, 12345, 3, [(0, 1, 990)]⟩ = .fallbackBadMagic ∧
    validatePgoProfile 12345 3 ⟨PGO_MAGIC, 2, 12345, 3, [(0, 1, 990)]⟩ = .fallbackBadVersion ∧
    validatePgoProfile 12345 3 ⟨PGO_MAGIC, PGO_VERSION, 777, 3, [(0, 1, 990)]⟩ = .fallbackStaleFingerprint ∧
    validatePgoProfile 12345 3 ⟨PGO_MAGIC, PGO_VERSION, 12345, 3, [(0, 99, 10)]⟩ = .fallbackMalformed := by
  decide

end ZedVerify.SuperoptPgoRelaxSound

/-! ### 8.3 Zero-Trust Axiom Audit (`#guard_msgs`) -/

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.save_call_restore_preserves_live_regs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.save_call_restore_preserves_live_regs

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.outline_multistep_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.outline_multistep_sim

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.lowerTermToLayout_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.lowerTermToLayout_exact

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.pgo_layout_multistep_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.pgo_layout_multistep_bisim

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.fitsRel8_false_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.fitsRel8_false_mono

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.relaxFixpoint_is_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.relaxFixpoint_is_fixpoint

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.relaxFixpoint_least_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.relaxFixpoint_least_valid

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.relaxed_branch_exact_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.relaxed_branch_exact_target

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.relax_multistep_simulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.relax_multistep_simulation

/--
info: 'ZedVerify.SuperoptPgoRelaxSound.superopt_pgo_relax_e2e_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPgoRelaxSound.superopt_pgo_relax_e2e_sound
