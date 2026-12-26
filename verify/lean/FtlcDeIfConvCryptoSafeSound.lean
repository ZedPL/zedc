/-
  Wave 62 — Formal Soundness of FTLC-Inspired De-If-Conversion
  (`branch_loaded_steps`, `branch_recurrent_selects`) and `RareChains` Guarding
  for `if_convert` with Fail-Closed `@cryptosafe` / `#secret` DOIT Barrier
  (`verify/lean/FtlcDeIfConvCryptoSafeSound.lean`).

  SCOPE & ALIGNMENT:
  This file is a standalone, zero-trust Lean 4.36 formalization proving:
    1. Security Lattice (`SecLabel`) & Fail-Closed Taint Map (`TaintMap`):
       unknown/unannotated SSA vregs default to `#secret`, never `#public`.
    2. Microarchitectural DOIT (Data Operand Independent Timing) Leakage-Trace
       Operational Semantics (`LeakEvent`, `ExecOutcome`, `DoitConstantTime`)
       and x86-64 Condition-Code Algebra (`CondCode`, `invertCC`).
    3. Pure/Trap-Free/DOIT-Compliant Arm Validation (`instrPureDoitOk`,
       `armPureDoitOk`) and 1- and 2-Target Diamond If-Conversion (`if_convert`),
       mirroring `zed/backend/x64_full/if_convert.zed`:
         - `x64_if_op_is_pure_trap_free`
         - `x64_if_arm_is_pure_trap_free` (`doit_ok`, `chk_ok`, `#max_arm_insns = 4`)
         - `x64_if_conv_site_ra_safe`
         - `x64_detect_if_conv_at` (including 1-arm inverted `bitXor(cc, 1)`)
         - `x64_lower_if_conv_site`
    4. FTLC De-If-Conversion Pass 1 (`branch_loaded_steps`):
       converts public load-fed selects into guarded conditional branches,
       proving semantic equivalence on valid public memory, trap avoidance on
       untaken invalid addresses, untaken-path step reduction, and fail-closed
       rejection under `@cryptosafe` or `#secret` (condition, address, or
       unannotated vreg).
    5. FTLC De-If-Conversion Pass 2 (`branch_recurrent_selects`):
       converts public loop-carried recurrent `select`/`cmov` chains into
       predicted branches to break serial loop-carried latency, proving single-
       iteration and arbitrary `n`-iteration inductive semantic equivalence on
       public inputs, plus fail-closed rejection and `n`-iteration DOIT
       non-interference under `@cryptosafe` / `#secret`.
    6. `RareChains` Guarding for `if_convert`:
       suppresses `if_convert` on skewed/rare public branch chains while
       strictly overriding suppression on `@cryptosafe` or `#secret` sites
       (converting to branchless `cmov` or failing closed with `#ctError`),
       proving chain-level semantic equivalence and chain-level DOIT
       non-interference by structural induction.
    7. Master End-to-End Pipeline Composition Theorems (Public Semantic
       Equivalence, `@cryptosafe` DOIT Non-Interference, and Zero-Branch
       Leakage Trace Absence).
    8. Concrete Counterexample Refutation Theorems (`¬ ...`) proving that
       omitting any `@cryptosafe`/`#secret` barrier, using fail-open taint,
       omitting anti-clobber or `doit_ok` shift guards, or omitting `invertCC`
       breaks either DOIT constant-time security or public semantic soundness.
    9. Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`).

  Zero external dependencies (pure Lean 4 `Init` only; self-contained).
  Zero trust assumptions: pure total definitions and constructive kernel
  proofs only (zero proof holes, zero postulates, zero escape hatches, zero warnings).
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.FtlcDeIfConvCryptoSafeSound

/-! ============================================================================
    Part 1: Machine Domain, Security Lattice (`SecLabel`), and Fail-Closed Taint
    ============================================================================ -/

/-- 64-bit architectural machine word (`i64` / `ptr` GPR value). -/
abbrev Word := BitVec 64

/-- 64-bit linear memory address. -/
abbrev Addr := BitVec 64

/-- SSA virtual register / instruction identifier. -/
abbrev VReg := Nat

/-- Basic block identifier. -/
abbrev BlockId := Nat

/-- Maximum pure arm length in `if_convert.zed` (`X64_IF_CONV_K[#max_arm_insns] = 4`). -/
def MAX_ARM_INSNS : Nat := 4

/-- Minimum load latency threshold (cycles) for profitable `branch_loaded_steps`. -/
def LOAD_LATENCY_THRESHOLD : Nat := 4

/-- Default rare-chain skew threshold in permille (`50` = 5% / 95% skewed). -/
def DEFAULT_RARE_THRESHOLD_PERMILLE : Nat := 50

/-- Two-point information-flow security lattice (`public ⊑ secret`). -/
inductive SecLabel where
  | pub    : SecLabel
  | secret : SecLabel
  deriving DecidableEq, Repr

/-- Lattice join (`⊔`) on `SecLabel`. -/
def SecLabel.join : SecLabel → SecLabel → SecLabel
  | .pub, .pub => .pub
  | _, _       => .secret

/-- Lattice order (`⊑`) on `SecLabel`. -/
def SecLabel.leq : SecLabel → SecLabel → Bool
  | .pub, _       => true
  | .secret, .secret => true
  | .secret, .pub => false

theorem SecLabel.join_comm (a b : SecLabel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem SecLabel.join_assoc (a b c : SecLabel) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem SecLabel.join_idem (a : SecLabel) : a.join a = a := by
  cases a <;> rfl

theorem SecLabel.join_pub_left (a : SecLabel) : SecLabel.pub.join a = a := by
  cases a <;> rfl

theorem SecLabel.join_pub_right (a : SecLabel) : a.join .pub = a := by
  cases a <;> rfl

theorem SecLabel.join_secret_left (a : SecLabel) : SecLabel.secret.join a = .secret := by
  cases a <;> rfl

theorem SecLabel.join_secret_right (a : SecLabel) : a.join .secret = .secret := by
  cases a <;> rfl

theorem SecLabel.join_eq_pub_iff (a b : SecLabel) :
    a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLabel.join]

theorem SecLabel.leq_refl (a : SecLabel) : a.leq a = true := by
  cases a <;> rfl

theorem SecLabel.leq_antisymm (a b : SecLabel)
    (hab : a.leq b = true) (hba : b.leq a = true) : a = b := by
  cases a <;> cases b <;> simp [SecLabel.leq] at hab hba ⊢

theorem SecLabel.leq_trans (a b c : SecLabel)
    (hab : a.leq b = true) (hbc : b.leq c = true) : a.leq c = true := by
  cases a <;> cases b <;> cases c <;> simp [SecLabel.leq] at hab hbc ⊢

theorem SecLabel.leq_join_left (a b : SecLabel) : a.leq (a.join b) = true := by
  cases a <;> cases b <;> rfl

theorem SecLabel.leq_join_right (a b : SecLabel) : b.leq (a.join b) = true := by
  cases a <;> cases b <;> rfl

/-- Total register file mapping SSA vregs to 64-bit words. -/
abbrev RegFile := VReg → Word

/-- Option-valued byte/word memory model (`none` = unmapped / faulting address). -/
abbrev Mem := Addr → Option Word

/-- Optional taint assignment for SSA vregs (`none` = unannotated / out-of-bounds). -/
abbrev TaintMap := VReg → Option SecLabel

/-- Fail-closed taint lookup: unannotated or out-of-bounds vregs are treated
    as `.secret`, NEVER `.pub`. -/
def lookupTaint (tm : TaintMap) (v : VReg) : SecLabel :=
  match tm v with
  | some lbl => lbl
  | none     => .secret

theorem lookupTaint_none (tm : TaintMap) (v : VReg) (h : tm v = none) :
    lookupTaint tm v = .secret := by
  simp [lookupTaint, h]

theorem lookupTaint_some (tm : TaintMap) (v : VReg) (lbl : SecLabel) (h : tm v = some lbl) :
    lookupTaint tm v = lbl := by
  simp [lookupTaint, h]

theorem lookupTaint_pub_implies_some (tm : TaintMap) (v : VReg)
    (h : lookupTaint tm v = .pub) : tm v = some .pub := by
  unfold lookupTaint at h
  cases hv : tm v with
  | none => simp [hv] at h
  | some lbl =>
    simp [hv] at h
    subst h
    rfl

/-- Function-level `@cryptosafe` and per-vreg `#secret` taint policy. -/
structure CryptoPolicy where
  cryptosafe : Bool
  taint      : TaintMap

/-- Convenience lookup of a vreg's fail-closed security label under `pol`. -/
def CryptoPolicy.vregLabel (pol : CryptoPolicy) (v : VReg) : SecLabel :=
  lookupTaint pol.taint v

/-- Strict fail-closed gate for introducing or retaining a data-dependent branch
    conditioned on `cond`: allowed ONLY when `pol.cryptosafe = false` AND
    `cond` is explicitly proven `.pub`. -/
def CryptoPolicy.mayIntroduceBranch (pol : CryptoPolicy) (cond : VReg) : Bool :=
  !pol.cryptosafe && (pol.vregLabel cond == .pub)

/-- Returns `true` iff `pol` requires constant-time (branchless DOIT) handling
    for a branch conditioned on `cond`. -/
def CryptoPolicy.requiresCt (pol : CryptoPolicy) (cond : VReg) : Bool :=
  pol.cryptosafe || (pol.vregLabel cond != .pub)

theorem CryptoPolicy.mayIntroduceBranch_eq_not_requiresCt (pol : CryptoPolicy) (cond : VReg) :
    pol.mayIntroduceBranch cond = !pol.requiresCt cond := by
  unfold CryptoPolicy.mayIntroduceBranch CryptoPolicy.requiresCt
  cases pol.cryptosafe <;> cases pol.vregLabel cond <;> rfl

theorem CryptoPolicy.mayIntroduceBranch_false_of_cryptosafe (pol : CryptoPolicy) (cond : VReg)
    (hcs : pol.cryptosafe = true) : pol.mayIntroduceBranch cond = false := by
  simp [CryptoPolicy.mayIntroduceBranch, hcs]

theorem CryptoPolicy.mayIntroduceBranch_false_of_secret (pol : CryptoPolicy) (cond : VReg)
    (hsec : pol.vregLabel cond = .secret) : pol.mayIntroduceBranch cond = false := by
  simp [CryptoPolicy.mayIntroduceBranch, hsec]

theorem CryptoPolicy.mayIntroduceBranch_false_of_unknown (pol : CryptoPolicy) (cond : VReg)
    (hunk : pol.taint cond = none) : pol.mayIntroduceBranch cond = false := by
  apply CryptoPolicy.mayIntroduceBranch_false_of_secret
  exact lookupTaint_none pol.taint cond hunk

theorem CryptoPolicy.mayIntroduceBranch_true_iff (pol : CryptoPolicy) (cond : VReg) :
    pol.mayIntroduceBranch cond = true ↔
      pol.cryptosafe = false ∧ pol.vregLabel cond = .pub := by
  unfold CryptoPolicy.mayIntroduceBranch
  cases pol.cryptosafe <;> cases pol.vregLabel cond <;> simp

theorem CryptoPolicy.requiresCt_true_of_cryptosafe (pol : CryptoPolicy) (cond : VReg)
    (hcs : pol.cryptosafe = true) : pol.requiresCt cond = true := by
  simp [CryptoPolicy.requiresCt, hcs]

theorem CryptoPolicy.requiresCt_true_of_secret (pol : CryptoPolicy) (cond : VReg)
    (hsec : pol.vregLabel cond = .secret) : pol.requiresCt cond = true := by
  simp [CryptoPolicy.requiresCt, hsec]

/-- Architectural machine state: register file, option-valued memory, and memory
    address security classification. -/
structure MachState where
  regs   : RegFile
  mem    : Mem
  memSec : Addr → SecLabel

/-- Pure functional update of register `v` in `MachState`. -/
def MachState.setReg (st : MachState) (v : VReg) (w : Word) : MachState :=
  { st with regs := fun r => if r = v then w else st.regs r }

theorem MachState.setReg_self (st : MachState) (v : VReg) (w : Word) :
    (st.setReg v w).regs v = w := by
  simp [MachState.setReg]

theorem MachState.setReg_other (st : MachState) (v r : VReg) (w : Word) (hne : r ≠ v) :
    (st.setReg v w).regs r = st.regs r := by
  simp [MachState.setReg, hne]

theorem MachState.setReg_mem (st : MachState) (v : VReg) (w : Word) :
    (st.setReg v w).mem = st.mem := rfl

theorem MachState.setReg_memSec (st : MachState) (v : VReg) (w : Word) :
    (st.setReg v w).memSec = st.memSec := rfl

/-- Public-equivalence (low-equivalence) relation `σ₁ ≈_pub σ₂` under `pol`:
    two states agree on every `.pub`-labeled register, every `.pub`-labeled
    memory cell, and the memory security classification. -/
def LowEquiv (pol : CryptoPolicy) (s1 s2 : MachState) : Prop :=
  (∀ v : VReg, pol.vregLabel v = .pub → s1.regs v = s2.regs v) ∧
  (∀ a : Addr, s1.memSec a = .pub → s1.mem a = s2.mem a) ∧
  s1.memSec = s2.memSec

theorem LowEquiv.refl (pol : CryptoPolicy) (s : MachState) : LowEquiv pol s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem LowEquiv.symm (pol : CryptoPolicy) {s1 s2 : MachState}
    (h : LowEquiv pol s1 s2) : LowEquiv pol s2 s1 := by
  rcases h with ⟨hr, hm, hms⟩
  refine ⟨fun v hv => (hr v hv).symm, ?_, hms.symm⟩
  intro a ha
  rw [← hms] at ha
  exact (hm a ha).symm

theorem LowEquiv.trans (pol : CryptoPolicy) {s1 s2 s3 : MachState}
    (h12 : LowEquiv pol s1 s2) (h23 : LowEquiv pol s2 s3) : LowEquiv pol s1 s3 := by
  rcases h12 with ⟨hr12, hm12, hms12⟩
  rcases h23 with ⟨hr23, hm23, hms23⟩
  refine ⟨fun v hv => (hr12 v hv).trans (hr23 v hv), ?_, hms12.trans hms23⟩
  intro a ha
  have ha2 : s2.memSec a = .pub := by rw [← hms12]; exact ha
  exact (hm12 a ha).trans (hm23 a ha2)

theorem LowEquiv.setReg_secret (pol : CryptoPolicy) {s1 s2 : MachState}
    (h : LowEquiv pol s1 s2) (v : VReg) (w1 w2 : Word)
    (hsec : pol.vregLabel v = .secret) :
    LowEquiv pol (s1.setReg v w1) (s2.setReg v w2) := by
  rcases h with ⟨hr, hm, hms⟩
  refine ⟨?_, hm, hms⟩
  intro r hrpub
  have hne : r ≠ v := by
    intro heq
    subst heq
    rw [hsec] at hrpub
    cases hrpub
  simp [MachState.setReg, hne, hr r hrpub]

theorem LowEquiv.setReg_same (pol : CryptoPolicy) {s1 s2 : MachState}
    (h : LowEquiv pol s1 s2) (v : VReg) (w : Word) :
    LowEquiv pol (s1.setReg v w) (s2.setReg v w) := by
  rcases h with ⟨hr, hm, hms⟩
  refine ⟨?_, hm, hms⟩
  intro r hrpub
  by_cases hrv : r = v
  · subst hrv; simp [MachState.setReg]
  · simp [MachState.setReg, hrv, hr r hrpub]

/-! ============================================================================
    Part 2: Architectural Condition Codes & DOIT Leakage-Trace Semantics
    ============================================================================ -/

/-- Architectural x86-64 integer condition codes used in `if_convert.zed` (`CC`). -/
inductive CondCode where
  | o  | no | b  | ae | e  | ne | be | a | s | ns | l | ge | le | g
  deriving DecidableEq, Repr

/-- Exact condition-code inversion (`bitXor(cc, 1)` in `if_convert.zed:344`). -/
def invertCC : CondCode → CondCode
  | .o  => .no | .no => .o
  | .b  => .ae | .ae => .b
  | .e  => .ne | .ne => .e
  | .be => .a  | .a  => .be
  | .s  => .ns | .ns => .s
  | .l  => .ge | .ge => .l
  | .le => .g  | .g  => .le

theorem invertCC_involutive (cc : CondCode) : invertCC (invertCC cc) = cc := by
  cases cc <;> rfl

/-- Architectural `RFLAGS` subset evaluated by `cmp`/`test` + `cmovcc`/`jcc`. -/
structure Flags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Exact x86-64 predicate semantics for `CondCode` on `Flags`. -/
def evalCC (cc : CondCode) (f : Flags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

theorem evalCC_invertCC (cc : CondCode) (f : Flags) :
    evalCC (invertCC cc) f = !evalCC cc f := by
  cases f with
  | mk zf cf sf of => cases cc <;> cases zf <;> cases cf <;> cases sf <;> cases of <;> rfl

/-- Signed/unsigned comparison flags from two 64-bit operands (`cmp lhs, rhs`). -/
def cmpFlags (lhs rhs : Word) : Flags :=
  let diff := lhs - rhs
  let zf := lhs == rhs
  let cf := decide (lhs.toNat < rhs.toNat)
  let sf := diff.msb
  let of := (lhs.msb != rhs.msb) && (diff.msb != lhs.msb)
  { zf := zf, cf := cf, sf := sf, of := of }

/-- Test-self flags (`test v, v` for `CC[#ne]` in `if_convert.zed:293,295`). -/
def testSelfFlags (v : Word) : Flags :=
  { zf := v == 0#64, cf := false, sf := v.msb, of := false }

theorem evalCC_ne_testSelf (v : Word) :
    evalCC .ne (testSelfFlags v) = (v != 0#64) := by
  simp [evalCC, testSelfFlags, bne]

theorem evalCC_e_testSelf (v : Word) :
    evalCC .e (testSelfFlags v) = (v == 0#64) := by
  simp [evalCC, testSelfFlags]

/-- Microarchitectural DOIT leakage observation events. -/
inductive LeakEvent where
  /-- Data-dependent conditional branch taken/not-taken direction. -/
  | branchDir (taken : Bool) : LeakEvent
  /-- Data-dependent or conditional memory load/store address. -/
  | memAccess (addr : Addr) : LeakEvent
  /-- Variable-time shift when shift amount is not DOIT-guarded. -/
  | varTimeShift (amt : Word) : LeakEvent
  /-- Variable-time integer division. -/
  | divLatency (divisor : Word) : LeakEvent
  /-- Constant-time DOIT instruction (opcode tag only; zero operand leakage). -/
  | constOp (tag : Nat) : LeakEvent
  deriving DecidableEq, Repr

/-- Execution leakage trace (ordered list of microarchitectural events). -/
abbrev Trace := List LeakEvent

/-- Predicate: trace contains NO data-dependent branch events (`branchDir`). -/
def traceBranchFree (tr : Trace) : Prop :=
  ∀ ev, ev ∈ tr → ∀ b, ev ≠ .branchDir b

theorem traceBranchFree_nil : traceBranchFree [] := by
  intro ev h; cases h

theorem traceBranchFree_append {t1 t2 : Trace}
    (h1 : traceBranchFree t1) (h2 : traceBranchFree t2) :
    traceBranchFree (t1 ++ t2) := by
  intro ev hev b
  rw [List.mem_append] at hev
  rcases hev with h | h
  · exact h1 ev h b
  · exact h2 ev h b

theorem traceBranchFree_singleton_constOp (tag : Nat) :
    traceBranchFree [.constOp tag] := by
  intro ev hev b
  simp only [List.mem_singleton] at hev
  subst hev
  intro h; cases h

theorem traceBranchFree_singleton_memAccess (a : Addr) :
    traceBranchFree [.memAccess a] := by
  intro ev hev b
  simp only [List.mem_singleton] at hev
  subst hev
  intro h; cases h

/-- Outcome of executing an IR fragment or lowered sequence. -/
inductive ExecOutcome where
  | ok   (st : MachState) (trace : Trace) (steps : Nat) : ExecOutcome
  | trap (trace : Trace) (steps : Nat) : ExecOutcome

/-- Extract the leakage trace of an `ExecOutcome`. -/
def ExecOutcome.traceOf : ExecOutcome → Trace
  | .ok _ tr _ => tr
  | .trap tr _ => tr

/-- Extract the step count of an `ExecOutcome`. -/
def ExecOutcome.stepsOf : ExecOutcome → Nat
  | .ok _ _ n => n
  | .trap _ n => n

/-- Extract whether an `ExecOutcome` trapped. -/
def ExecOutcome.isTrap : ExecOutcome → Bool
  | .ok _ _ _ => false
  | .trap _ _ => true

/-- Extract the final register value of `v` if execution succeeded. -/
def ExecOutcome.regVal (v : VReg) : ExecOutcome → Option Word
  | .ok st _ _ => some (st.regs v)
  | .trap _ _  => none

/-- Extract the final memory state if execution succeeded. -/
def ExecOutcome.memVal : ExecOutcome → Option Mem
  | .ok st _ _ => some st.mem
  | .trap _ _  => none

/-- DOIT Constant-Time Non-Interference: for any two public-equivalent initial
    states `s1 ≈_pub s2`, execution produces bit-identical leakage traces,
    identical step counts, and identical trap status. -/
def DoitConstantTime (pol : CryptoPolicy) (exec : MachState → ExecOutcome) : Prop :=
  ∀ s1 s2 : MachState, LowEquiv pol s1 s2 →
    (exec s1).traceOf = (exec s2).traceOf ∧
    (exec s1).stepsOf = (exec s2).stepsOf ∧
    (exec s1).isTrap = (exec s2).isTrap

/-! ============================================================================
    Part 3: Low-ZIR Instructions, Pure/DOIT Arm Validation & `if_convert`
    ============================================================================ -/

/-- Low-ZIR opcodes modeled after `zed/backend/x64_full/if_convert.zed`. -/
inductive IrOp where
  | constI64   : IrOp
  | add        : IrOp
  | sub        : IrOp
  | mul        : IrOp
  | bitAnd     : IrOp
  | bitOr      : IrOp
  | bitXor     : IrOp
  | shl        : IrOp
  | shr        : IrOp
  | cmp        : IrOp
  | select     : IrOp
  | load       : IrOp
  | store      : IrOp
  | sdiv       : IrOp
  | checkedAdd : IrOp
  deriving DecidableEq, Repr

/-- Pure, trap-free ALU/const/cmp/select opcode predicate, mirroring
    `x64_if_op_is_pure_trap_free` in `if_convert.zed:96-98`. -/
def isPureTrapFreeOp : IrOp → Bool
  | .constI64 => true
  | .add      => true
  | .sub      => true
  | .mul      => true
  | .bitAnd   => true
  | .bitOr    => true
  | .bitXor   => true
  | .shl      => true
  | .shr      => true
  | .cmp      => true
  | .select   => true
  | .load     => false
  | .store    => false
  | .sdiv     => false
  | .checkedAdd => false

/-- Shift opcode predicate (`is_shift_op` in `if_convert.zed:100`). -/
def isShiftOp : IrOp → Bool
  | .shl => true
  | .shr => true
  | _    => false

/-- Constant numeric tag per opcode for DOIT `constOp` trace emission. -/
def IrOp.tag : IrOp → Nat
  | .constI64   => 1
  | .add        => 2
  | .sub        => 3
  | .mul        => 4
  | .bitAnd     => 5
  | .bitOr      => 6
  | .bitXor     => 7
  | .shl        => 8
  | .shr        => 9
  | .cmp        => 10
  | .select     => 11
  | .load       => 12
  | .store      => 13
  | .sdiv       => 14
  | .checkedAdd => 15

/-- Single Low-ZIR instruction (`dst := op(a0, a1, a2, imm, cc)`). -/
structure IrInstr where
  dst : VReg
  op  : IrOp
  a0  : VReg
  a1  : VReg
  a2  : VReg := 0
  imm : Word := 0#64
  cc  : CondCode := .ne
  deriving DecidableEq, Repr

/-- Per-instruction purity and `@cryptosafe` DOIT check, mirroring the loop body
    of `x64_if_arm_is_pure_trap_free` (`if_convert.zed:113-126`):
    - opcode must be pure and trap-free;
    - under `@cryptosafe`, shift amounts (`a1`) MUST be `.pub` (`doit_ok`). -/
def instrPureDoitOk (pol : CryptoPolicy) (ins : IrInstr) : Bool :=
  isPureTrapFreeOp ins.op &&
  (!pol.cryptosafe || !isShiftOp ins.op || (pol.vregLabel ins.a1 == .pub))

/-- Pure/DOIT arm slice validator (`x64_if_arm_is_pure_trap_free`,
    `if_convert.zed:104-128`), enforcing `arm.length ≤ MAX_ARM_INSNS` (4)
    and `instrPureDoitOk` on every instruction. -/
def armPureDoitOk (pol : CryptoPolicy) (arm : List IrInstr) : Bool :=
  decide (arm.length ≤ MAX_ARM_INSNS) && arm.all (instrPureDoitOk pol)

/-- Sound single-instruction operational semantics with DOIT leakage trace. -/
def evalInstr (pol : CryptoPolicy) (ins : IrInstr) (st : MachState) : ExecOutcome :=
  let x := st.regs ins.a0
  let y := st.regs ins.a1
  let z := st.regs ins.a2
  match ins.op with
  | .constI64 => .ok (st.setReg ins.dst ins.imm) [.constOp ins.op.tag] 1
  | .add      => .ok (st.setReg ins.dst (x + y)) [.constOp ins.op.tag] 1
  | .sub      => .ok (st.setReg ins.dst (x - y)) [.constOp ins.op.tag] 1
  | .mul      => .ok (st.setReg ins.dst (x * y)) [.constOp ins.op.tag] 1
  | .bitAnd   => .ok (st.setReg ins.dst (x &&& y)) [.constOp ins.op.tag] 1
  | .bitOr    => .ok (st.setReg ins.dst (x ||| y)) [.constOp ins.op.tag] 1
  | .bitXor   => .ok (st.setReg ins.dst (x ^^^ y)) [.constOp ins.op.tag] 1
  | .shl      =>
    let amt := y &&& 63#64
    let ev := if pol.cryptosafe && pol.vregLabel ins.a1 != .pub
              then LeakEvent.varTimeShift amt
              else LeakEvent.constOp ins.op.tag
    .ok (st.setReg ins.dst (x <<< amt.toNat)) [ev] 1
  | .shr      =>
    let amt := y &&& 63#64
    let ev := if pol.cryptosafe && pol.vregLabel ins.a1 != .pub
              then LeakEvent.varTimeShift amt
              else LeakEvent.constOp ins.op.tag
    .ok (st.setReg ins.dst (x >>> amt.toNat)) [ev] 1
  | .cmp      =>
    let b := evalCC ins.cc (cmpFlags x y)
    let w : Word := if b then 1#64 else 0#64
    .ok (st.setReg ins.dst w) [.constOp ins.op.tag] 1
  | .select   =>
    let w := if x != 0#64 then y else z
    .ok (st.setReg ins.dst w) [.constOp ins.op.tag] 1
  | .load     =>
    match st.mem x with
    | some v => .ok (st.setReg ins.dst v) [.memAccess x] 4
    | none   => .trap [.memAccess x] 4
  | .store    =>
    match st.mem x with
    | some _ =>
      let st' := { st with mem := fun a => if a = x then some y else st.mem a }
      .ok st' [.memAccess x] 2
    | none   => .trap [.memAccess x] 2
  | .sdiv     =>
    if y == 0#64 then .trap [.divLatency y] 10
    else .ok (st.setReg ins.dst (x / y)) [.divLatency y] 10
  | .checkedAdd =>
    let sum := x + y
    let ovf := (x.msb == y.msb) && (sum.msb != x.msb)
    if ovf then .trap [.constOp ins.op.tag] 2
    else .ok (st.setReg ins.dst sum) [.constOp ins.op.tag] 2

/-- Sequential execution of a list of IR instructions. -/
def evalArm (pol : CryptoPolicy) : List IrInstr → MachState → ExecOutcome
  | [], st => .ok st [] 0
  | ins :: rest, st =>
    match evalInstr pol ins st with
    | .trap tr n => .trap tr n
    | .ok st1 tr1 n1 =>
      match evalArm pol rest st1 with
      | .trap tr2 n2 => .trap (tr1 ++ tr2) (n1 + n2)
      | .ok st2 tr2 n2 => .ok st2 (tr1 ++ tr2) (n1 + n2)

/-- Pure result value of a single pure instruction (totality helper). -/
def evalPureVal (ins : IrInstr) (st : MachState) : Word :=
  let x := st.regs ins.a0
  let y := st.regs ins.a1
  let z := st.regs ins.a2
  match ins.op with
  | .constI64 => ins.imm
  | .add      => x + y
  | .sub      => x - y
  | .mul      => x * y
  | .bitAnd   => x &&& y
  | .bitOr    => x ||| y
  | .bitXor   => x ^^^ y
  | .shl      => x <<< (y &&& 63#64).toNat
  | .shr      => x >>> (y &&& 63#64).toNat
  | .cmp      => if evalCC ins.cc (cmpFlags x y) then 1#64 else 0#64
  | .select   => if x != 0#64 then y else z
  | _         => 0#64

/-- Pure state-only execution of a pure instruction list. -/
def evalPureArmState : List IrInstr → MachState → MachState
  | [], st => st
  | ins :: rest, st => evalPureArmState rest (st.setReg ins.dst (evalPureVal ins st))

/-- Exact constant trace emitted by a DOIT-clean pure instruction list. -/
def pureArmTrace : List IrInstr → Trace
  | [] => []
  | ins :: rest => .constOp ins.op.tag :: pureArmTrace rest

theorem evalInstr_pure_doit_exact (pol : CryptoPolicy) (ins : IrInstr) (st : MachState)
    (hok : instrPureDoitOk pol ins = true) :
    evalInstr pol ins st = .ok (st.setReg ins.dst (evalPureVal ins st)) [.constOp ins.op.tag] 1 := by
  unfold instrPureDoitOk at hok
  cases hop : ins.op <;> simp [hop, isPureTrapFreeOp, isShiftOp] at hok
  all_goals
    simp [evalInstr, evalPureVal, hop]
  · -- shl
    rcases hok with hcs | hpub
    · simp [hcs]
    · simp [hpub]
  · -- shr
    rcases hok with hcs | hpub
    · simp [hcs]
    · simp [hpub]

theorem evalArm_pure_doit_exact (pol : CryptoPolicy) (arm : List IrInstr) (st : MachState)
    (hall : arm.all (instrPureDoitOk pol) = true) :
    evalArm pol arm st = .ok (evalPureArmState arm st) (pureArmTrace arm) arm.length := by
  induction arm generalizing st with
  | nil =>
    simp [evalArm, evalPureArmState, pureArmTrace]
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hins, hrest⟩
    rw [evalArm, evalInstr_pure_doit_exact pol ins st hins]
    dsimp only
    rw [ih (st.setReg ins.dst (evalPureVal ins st)) hrest]
    simp [evalPureArmState, pureArmTrace, Nat.add_comm]

theorem evalArm_pure_never_traps (pol : CryptoPolicy) (arm : List IrInstr) (st : MachState)
    (hok : armPureDoitOk pol arm = true) :
    (evalArm pol arm st).isTrap = false := by
  unfold armPureDoitOk at hok
  simp only [Bool.and_eq_true] at hok
  rw [evalArm_pure_doit_exact pol arm st hok.2]
  rfl

theorem pureArmTrace_branchFree (arm : List IrInstr) :
    traceBranchFree (pureArmTrace arm) := by
  induction arm with
  | nil => exact traceBranchFree_nil
  | cons ins rest ih =>
    intro ev hev b
    simp only [pureArmTrace, List.mem_cons] at hev
    rcases hev with rfl | hmem
    · intro h; cases h
    · exact ih ev hmem b

theorem evalPureArmState_preserves_mem (arm : List IrInstr) (st : MachState) :
    (evalPureArmState arm st).mem = st.mem := by
  induction arm generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [evalPureArmState]
    exact (ih _).trans rfl

theorem evalPureArmState_preserves_memSec (arm : List IrInstr) (st : MachState) :
    (evalPureArmState arm st).memSec = st.memSec := by
  induction arm generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [evalPureArmState]
    exact (ih _).trans rfl

/-- Predicate: no instruction in `arm` writes to vreg `v`. -/
def armNotWrites (arm : List IrInstr) (v : VReg) : Bool :=
  arm.all (fun ins => decide (ins.dst ≠ v))

theorem evalPureArmState_preserves_reg (arm : List IrInstr) (st : MachState) (v : VReg)
    (hnw : armNotWrites arm v = true) :
    (evalPureArmState arm st).regs v = st.regs v := by
  induction arm generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    unfold armNotWrites at hnw
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnw
    rcases hnw with ⟨hne, hrest⟩
    simp only [evalPureArmState]
    rw [ih (st.setReg ins.dst (evalPureVal ins st)) hrest]
    exact MachState.setReg_other st ins.dst v _ hne.symm

/-- Predicate: `ins` reads vreg `v` in any active operand slot (`a0`, `a1`, or `a2`). -/
def instrReads (ins : IrInstr) (v : VReg) : Bool :=
  match ins.op with
  | .constI64 => false
  | .select   => decide (ins.a0 = v) || decide (ins.a1 = v) || decide (ins.a2 = v)
  | .load     => decide (ins.a0 = v)
  | _         => decide (ins.a0 = v) || decide (ins.a1 = v)

/-- Predicate: no write in `armW` clobbers any register read by `armR`. -/
def armWritesDisjointFromReads (armW armR : List IrInstr) : Bool :=
  armW.all (fun w => armR.all (fun r => !instrReads r w.dst))

theorem evalPureVal_congr (ins : IrInstr) (s1 s2 : MachState)
    (hpure : isPureTrapFreeOp ins.op = true)
    (hreads : ∀ v, instrReads ins v = true → s1.regs v = s2.regs v) :
    evalPureVal ins s1 = evalPureVal ins s2 := by
  cases hop : ins.op <;> simp [hop, isPureTrapFreeOp] at hpure
  · unfold evalPureVal; simp [hop]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop])]
  · unfold evalPureVal; simp only [hop]
    rw [hreads ins.a0 (by simp [instrReads, hop]), hreads ins.a1 (by simp [instrReads, hop]),
        hreads ins.a2 (by simp [instrReads, hop])]

/-- If `s1` and `s2` agree on all vregs read by `arm` AND on `v`, then
    executing pure `arm` yields the same value for `v` in both states. -/
theorem evalPureArmState_congr_on (arm : List IrInstr) (s1 s2 : MachState) (v : VReg)
    (hpure : arm.all (fun ins => isPureTrapFreeOp ins.op) = true)
    (hreads : ∀ ins ∈ arm, ∀ r, instrReads ins r = true → s1.regs r = s2.regs r)
    (hv : s1.regs v = s2.regs v) :
    (evalPureArmState arm s1).regs v = (evalPureArmState arm s2).regs v := by
  induction arm generalizing s1 s2 with
  | nil => exact hv
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpure
    rcases hpure with ⟨hins, hrest⟩
    have hval : evalPureVal ins s1 = evalPureVal ins s2 :=
      evalPureVal_congr ins s1 s2 hins (fun r hr => hreads ins (List.mem_cons_self ..) r hr)
    simp only [evalPureArmState]
    apply ih (s1.setReg ins.dst (evalPureVal ins s1)) (s2.setReg ins.dst (evalPureVal ins s2)) hrest
    · intro ins' hins' r hr
      by_cases hrd : r = ins.dst
      · subst hrd; simp [MachState.setReg, hval]
      · simp [MachState.setReg, hrd]
        exact hreads ins' (List.mem_cons_of_mem ins hins') r hr
    · by_cases hvd : v = ins.dst
      · subst hvd; simp [MachState.setReg, hval]
      · simp [MachState.setReg, hvd, hv]

theorem instrPureDoitOk_implies_pure (pol : CryptoPolicy) (ins : IrInstr)
    (h : instrPureDoitOk pol ins = true) : isPureTrapFreeOp ins.op = true := by
  unfold instrPureDoitOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem armPureDoitOk_implies_all_pure (pol : CryptoPolicy) (arm : List IrInstr)
    (h : armPureDoitOk pol arm = true) :
    arm.all (fun ins => isPureTrapFreeOp ins.op) = true := by
  unfold armPureDoitOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro ins hins
  exact instrPureDoitOk_implies_pure pol ins (h.2 ins hins)

theorem armWritesDisjoint_preserves_reads (armW armR : List IrInstr) (st : MachState)
    (hdisj : armWritesDisjointFromReads armW armR = true) :
    ∀ ins ∈ armR, ∀ r, instrReads ins r = true →
      (evalPureArmState armW st).regs r = st.regs r := by
  intro ins hins r hr
  apply evalPureArmState_preserves_reg
  unfold armNotWrites
  unfold armWritesDisjointFromReads at hdisj
  simp only [List.all_eq_true] at hdisj ⊢
  intro w hw
  have h1 := hdisj w hw ins hins
  simp only [decide_eq_true_eq]
  intro heq
  subst heq
  simp [hr] at h1

/-- 1- or 2-target CFG diamond site, mirroring `X64IfConvSite` in
    `zed/backend/x64_full/if_convert.zed:34-55`. -/
structure DiamondSite where
  cond       : VReg
  cc         : CondCode := .ne
  thenArm    : List IrInstr
  elseArm    : List IrInstr
  twoTargets : Bool := false
  dstX       : VReg
  thenX      : VReg
  elseX      : VReg
  dstY       : VReg := 0
  thenY      : VReg := 0
  elseY      : VReg := 0
  deriving DecidableEq, Repr

/-- Register-allocation anti-clobber predicate mirroring `x64_if_conv_site_ra_safe`
    (`if_convert.zed:377-411`). -/
def raSafeDiamond (site : DiamondSite) : Bool :=
  armNotWrites site.thenArm site.cond &&
  armNotWrites site.thenArm site.elseX &&
  (!site.twoTargets || armNotWrites site.thenArm site.elseY) &&
  armWritesDisjointFromReads site.thenArm site.elseArm &&
  armNotWrites site.elseArm site.cond &&
  armNotWrites site.elseArm site.thenX &&
  (!site.twoTargets || armNotWrites site.elseArm site.thenY) &&
  (!site.twoTargets || decide (site.dstX ≠ site.dstY))

/-- Full convertibility predicate for a `DiamondSite` under `pol`. -/
def diamondConvertible (pol : CryptoPolicy) (site : DiamondSite) : Bool :=
  armPureDoitOk pol site.thenArm &&
  armPureDoitOk pol site.elseArm &&
  raSafeDiamond site

/-- Evaluate the diamond branch condition (`test cond, cond` with `site.cc`). -/
def evalDiamondCond (site : DiamondSite) (st : MachState) : Bool :=
  evalCC site.cc (testSelfFlags (st.regs site.cond))

/-- Commit phi target(s) (`dstX`, and `dstY` if `twoTargets`) from `st`. -/
def commitTargets (site : DiamondSite) (st : MachState) (vx vy : Word) : MachState :=
  let st1 := st.setReg site.dstX vx
  if site.twoTargets then st1.setReg site.dstY vy else st1

/-- Original branched CFG semantics for a `DiamondSite`:
    emits `branchDir taken`, executes ONLY the taken arm, and commits phi target(s). -/
def evalDiamondBranched (pol : CryptoPolicy) (site : DiamondSite) (st : MachState) : ExecOutcome :=
  let taken := evalDiamondCond site st
  if taken then
    match evalArm pol site.thenArm st with
    | .trap tr n => .trap (.branchDir true :: tr) (1 + n)
    | .ok stT tr n =>
      let stF := commitTargets site stT (stT.regs site.thenX) (stT.regs site.thenY)
      let cSteps := if site.twoTargets then 2 else 1
      .ok stF (.branchDir true :: tr) (1 + n + cSteps)
  else
    match evalArm pol site.elseArm st with
    | .trap tr n => .trap (.branchDir false :: tr) (1 + n)
    | .ok stE tr n =>
      let stF := commitTargets site stE (stE.regs site.elseX) (stE.regs site.elseY)
      let cSteps := if site.twoTargets then 2 else 1
      .ok stF (.branchDir false :: tr) (1 + n + cSteps)

/-- Lowered branchless `if_convert` semantics (`x64_lower_if_conv_site`,
    `if_convert.zed:461-485`): evaluates `thenArm`, then `elseArm`, then
    `cmp/test` + `cmovcc` into `dstX` (and `dstY`). Zero `branchDir` events! -/
def evalDiamondIfConverted (pol : CryptoPolicy) (site : DiamondSite) (st : MachState) : ExecOutcome :=
  match evalArm pol site.thenArm st with
  | .trap tr1 n1 => .trap tr1 n1
  | .ok st1 tr1 n1 =>
    match evalArm pol site.elseArm st1 with
    | .trap tr2 n2 => .trap (tr1 ++ tr2) (n1 + n2)
    | .ok st2 tr2 n2 =>
      let taken := evalDiamondCond site st2
      let vx := if taken then st2.regs site.thenX else st2.regs site.elseX
      let vy := if taken then st2.regs site.thenY else st2.regs site.elseY
      let stF := commitTargets site st2 vx vy
      let cmovTr : Trace := if site.twoTargets then [.constOp 10, .constOp 11, .constOp 11]
                            else [.constOp 10, .constOp 11]
      let cmovSteps := if site.twoTargets then 3 else 2
      .ok stF (tr1 ++ tr2 ++ cmovTr) (n1 + n2 + cmovSteps)

/-- Exact value equivalence of `if_convert` on `dstX`, `dstY`, and `mem`. -/
theorem ifConvert_diamond_value_equiv (pol : CryptoPolicy) (site : DiamondSite) (st : MachState)
    (hconv : diamondConvertible pol site = true) :
    (evalDiamondIfConverted pol site st).regVal site.dstX =
      (evalDiamondBranched pol site st).regVal site.dstX ∧
    (site.twoTargets = true →
      (evalDiamondIfConverted pol site st).regVal site.dstY =
        (evalDiamondBranched pol site st).regVal site.dstY) ∧
    (evalDiamondIfConverted pol site st).memVal =
      (evalDiamondBranched pol site st).memVal := by
  unfold diamondConvertible armPureDoitOk raSafeDiamond at hconv
  simp only [Bool.and_eq_true] at hconv
  rcases hconv with ⟨⟨⟨_, hthenAll⟩, ⟨_, helseAll⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨htc, htex⟩, htey⟩, hdisj⟩, hec⟩, hetx⟩, hety⟩, hdxy⟩⟩
  have htExact := evalArm_pure_doit_exact pol site.thenArm st hthenAll
  let st1 := evalPureArmState site.thenArm st
  have heExact1 := evalArm_pure_doit_exact pol site.elseArm st1 helseAll
  have heExact0 := evalArm_pure_doit_exact pol site.elseArm st helseAll
  let st2 := evalPureArmState site.elseArm st1
  let stE := evalPureArmState site.elseArm st
  -- Condition preserved across both arms
  have hcond1 : st1.regs site.cond = st.regs site.cond :=
    evalPureArmState_preserves_reg site.thenArm st site.cond htc
  have hcond2 : st2.regs site.cond = st.regs site.cond :=
    (evalPureArmState_preserves_reg site.elseArm st1 site.cond hec).trans hcond1
  have hcondEq : evalDiamondCond site st2 = evalDiamondCond site st := by
    simp [evalDiamondCond, hcond2]
  -- thenX / thenY preserved across elseArm
  have htx : st2.regs site.thenX = st1.regs site.thenX :=
    evalPureArmState_preserves_reg site.elseArm st1 site.thenX hetx
  -- elseX agrees between st2 = elseArm(thenArm(st)) and stE = elseArm(st)
  have helsePure : site.elseArm.all (fun ins => isPureTrapFreeOp ins.op) = true := by
    simp only [List.all_eq_true] at helseAll ⊢
    exact fun ins hins => instrPureDoitOk_implies_pure pol ins (helseAll ins hins)
  have hex : st2.regs site.elseX = stE.regs site.elseX := by
    apply evalPureArmState_congr_on site.elseArm st1 st site.elseX helsePure
    · exact armWritesDisjoint_preserves_reads site.thenArm site.elseArm st hdisj
    · exact evalPureArmState_preserves_reg site.thenArm st site.elseX htex
  -- Unfold both executions
  unfold evalDiamondIfConverted evalDiamondBranched
  rw [htExact]; dsimp only
  rw [heExact1]; dsimp only
  rw [hcondEq]
  cases htaken : evalDiamondCond site st with
  | true =>
    simp only [ExecOutcome.regVal, ExecOutcome.memVal, commitTargets]
    refine ⟨?_, ?_, ?_⟩
    · cases htwo : site.twoTargets
      · simp [MachState.setReg]; exact htx
      · simp only [htwo, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hdxy
        simp [MachState.setReg, hdxy]; exact htx
    · intro htwo
      simp only [htwo, Bool.not_true, Bool.false_or] at hety
      have hty : st2.regs site.thenY = st1.regs site.thenY :=
        evalPureArmState_preserves_reg site.elseArm st1 site.thenY hety
      simp [htwo, MachState.setReg]; exact hty
    · cases htwo : site.twoTargets <;>
      · simp [MachState.setReg, st1, evalPureArmState_preserves_mem]
  | false =>
    simp only [heExact0, ExecOutcome.regVal, ExecOutcome.memVal, commitTargets]
    refine ⟨?_, ?_, ?_⟩
    · cases htwo : site.twoTargets
      · simp [MachState.setReg]; exact hex
      · simp only [htwo, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hdxy
        simp [MachState.setReg, hdxy]; exact hex
    · intro htwo
      simp only [htwo, Bool.not_true, Bool.false_or] at htey
      have hey : st2.regs site.elseY = stE.regs site.elseY := by
        apply evalPureArmState_congr_on site.elseArm st1 st site.elseY helsePure
        · exact armWritesDisjoint_preserves_reads site.thenArm site.elseArm st hdisj
        · exact evalPureArmState_preserves_reg site.thenArm st site.elseY htey
      simp [htwo, MachState.setReg]; exact hey
    · cases htwo : site.twoTargets <;>
      · simp [MachState.setReg, st1, evalPureArmState_preserves_mem]

/-- Branchless `if_convert` satisfies DOIT Constant-Time Non-Interference and
    emits zero `branchDir` events, regardless of whether `cond` is `#secret`. -/
theorem ifConvert_diamond_doit_ct (pol : CryptoPolicy) (site : DiamondSite)
    (ht : armPureDoitOk pol site.thenArm = true)
    (he : armPureDoitOk pol site.elseArm = true) :
    DoitConstantTime pol (evalDiamondIfConverted pol site) ∧
    (∀ st, traceBranchFree (evalDiamondIfConverted pol site st).traceOf) := by
  unfold armPureDoitOk at ht he
  simp only [Bool.and_eq_true] at ht he
  constructor
  · intro s1 s2 _
    unfold evalDiamondIfConverted
    rw [evalArm_pure_doit_exact pol site.thenArm s1 ht.2]
    rw [evalArm_pure_doit_exact pol site.thenArm s2 ht.2]
    dsimp only
    rw [evalArm_pure_doit_exact pol site.elseArm _ he.2]
    rw [evalArm_pure_doit_exact pol site.elseArm _ he.2]
    simp [ExecOutcome.traceOf, ExecOutcome.stepsOf, ExecOutcome.isTrap]
  · intro st
    unfold evalDiamondIfConverted
    rw [evalArm_pure_doit_exact pol site.thenArm st ht.2]
    dsimp only
    rw [evalArm_pure_doit_exact pol site.elseArm _ he.2]
    simp only [ExecOutcome.traceOf]
    apply traceBranchFree_append
    · apply traceBranchFree_append
      · exact pureArmTrace_branchFree site.thenArm
      · exact pureArmTrace_branchFree site.elseArm
    · cases site.twoTargets
      · intro ev hev b
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> intro h <;> cases h
      · intro ev hev b
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl <;> intro h <;> cases h

/-! ============================================================================
    Part 4: FTLC De-If-Conversion Pass 1 — `branch_loaded_steps`
    ============================================================================ -/

/-- Rejection reasons for fail-closed FTLC de-if-conversion passes. -/
inductive RejectReason where
  | cryptoSafeBarrier       : RejectReason
  | secretCondition         : RejectReason
  | secretAddress           : RejectReason
  | secretOperand           : RejectReason
  | impurePostOps           : RejectReason
  | clobbersCondOrFallback  : RejectReason
  | notProfitable           : RejectReason
  deriving DecidableEq, Repr

/-- Decision returned by an FTLC de-if-conversion pass. -/
inductive DeIfConvDecision where
  | convertedBranched : DeIfConvDecision
  | rejected (reason : RejectReason) : DeIfConvDecision
  deriving DecidableEq, Repr

/-- Site modeling a load-fed select (`dst = if cond then postOps(load(addrReg)) else fallback`). -/
structure LoadedStepSite where
  cond        : VReg
  cc          : CondCode := .ne
  addrReg     : VReg
  loadDst     : VReg
  postOps     : List IrInstr
  loadedOut   : VReg
  fallback    : VReg
  dst         : VReg
  loadLatency : Nat := 4
  deriving DecidableEq, Repr

/-- Guarded FTLC `branch_loaded_steps` pass with strict fail-closed
    `@cryptosafe` and `#secret` barriers. -/
def ftlcBranchLoadedSteps (pol : CryptoPolicy) (site : LoadedStepSite) : DeIfConvDecision :=
  if pol.cryptosafe then .rejected .cryptoSafeBarrier
  else if pol.vregLabel site.cond != .pub then .rejected .secretCondition
  else if pol.vregLabel site.addrReg != .pub then .rejected .secretAddress
  else if !armPureDoitOk pol site.postOps then .rejected .impurePostOps
  else if !(decide (site.loadDst ≠ site.cond) &&
            decide (site.loadDst ≠ site.fallback) &&
            armNotWrites site.postOps site.cond &&
            armNotWrites site.postOps site.fallback) then
    .rejected .clobbersCondOrFallback
  else if !decide (LOAD_LATENCY_THRESHOLD ≤ site.loadLatency) then
    .rejected .notProfitable
  else
    .convertedBranched

/-- Branchless speculative-load semantics for a `LoadedStepSite`:
    loads `addrReg` unconditionally, runs `postOps`, then `cmov` selects
    `loadedOut` or `fallback` into `dst`. -/
def evalLoadedStepBranchless (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState) : ExecOutcome :=
  let addr := st.regs site.addrReg
  match st.mem addr with
  | none => .trap [.memAccess addr] 4
  | some v =>
    let st1 := st.setReg site.loadDst v
    match evalArm pol site.postOps st1 with
    | .trap tr n => .trap (.memAccess addr :: tr) (4 + n)
    | .ok st2 tr n =>
      let taken := evalCC site.cc (testSelfFlags (st2.regs site.cond))
      let res := if taken then st2.regs site.loadedOut else st2.regs site.fallback
      .ok (st2.setReg site.dst res) (.memAccess addr :: (tr ++ [.constOp 10, .constOp 11])) (4 + n + 2)

/-- De-if-converted branched semantics (`branch_loaded_steps` output):
    branches on `cond`; only loads `addrReg` and runs `postOps` when taken. -/
def evalLoadedStepBranched (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState) : ExecOutcome :=
  let taken := evalCC site.cc (testSelfFlags (st.regs site.cond))
  if taken then
    let addr := st.regs site.addrReg
    match st.mem addr with
    | none => .trap [.branchDir true, .memAccess addr] (1 + 4)
    | some v =>
      let st1 := st.setReg site.loadDst v
      match evalArm pol site.postOps st1 with
      | .trap tr n => .trap (.branchDir true :: .memAccess addr :: tr) (1 + 4 + n)
      | .ok st2 tr n =>
        .ok (st2.setReg site.dst (st2.regs site.loadedOut))
            (.branchDir true :: .memAccess addr :: tr) (1 + 4 + n + 1)
  else
    .ok (st.setReg site.dst (st.regs site.fallback)) [.branchDir false] 2

/-- Guarded execution of a `LoadedStepSite` dispatched by `ftlcBranchLoadedSteps`. -/
def evalLoadedStepGuarded (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState) : ExecOutcome :=
  match ftlcBranchLoadedSteps pol site with
  | .convertedBranched => evalLoadedStepBranched pol site st
  | .rejected _        => evalLoadedStepBranchless pol site st

theorem branchLoadedSteps_rejects_cryptosafe (pol : CryptoPolicy) (site : LoadedStepSite)
    (hcs : pol.cryptosafe = true) :
    ftlcBranchLoadedSteps pol site = .rejected .cryptoSafeBarrier := by
  simp [ftlcBranchLoadedSteps, hcs]

theorem branchLoadedSteps_rejects_secret_cond (pol : CryptoPolicy) (site : LoadedStepSite)
    (hsec : pol.vregLabel site.cond = .secret) :
    ftlcBranchLoadedSteps pol site ≠ .convertedBranched := by
  unfold ftlcBranchLoadedSteps
  cases pol.cryptosafe <;> simp [hsec]

theorem branchLoadedSteps_rejects_unknown_cond (pol : CryptoPolicy) (site : LoadedStepSite)
    (hunk : pol.taint site.cond = none) :
    ftlcBranchLoadedSteps pol site ≠ .convertedBranched :=
  branchLoadedSteps_rejects_secret_cond pol site (lookupTaint_none pol.taint site.cond hunk)

theorem branchLoadedSteps_rejects_secret_addr (pol : CryptoPolicy) (site : LoadedStepSite)
    (hsec : pol.vregLabel site.addrReg = .secret) :
    ftlcBranchLoadedSteps pol site ≠ .convertedBranched := by
  unfold ftlcBranchLoadedSteps
  cases pol.cryptosafe <;> cases hcond : pol.vregLabel site.cond <;> simp [hsec]

/-- Semantic equivalence of `branch_loaded_steps` on valid public memory:
    whenever `ftlcBranchLoadedSteps` accepts `site` and `addrReg` is mapped in
    memory, the branched and branchless executions compute the exact same `dst`
    value and memory state. -/
theorem branchLoadedSteps_public_value_equiv (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState) (v : Word)
    (hacc : ftlcBranchLoadedSteps pol site = .convertedBranched)
    (hmem : st.mem (st.regs site.addrReg) = some v) :
    (evalLoadedStepBranched pol site st).regVal site.dst =
      (evalLoadedStepBranchless pol site st).regVal site.dst ∧
    (evalLoadedStepBranched pol site st).memVal =
      (evalLoadedStepBranchless pol site st).memVal := by
  unfold ftlcBranchLoadedSteps at hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  rename_i _ _ _ hnotPure hnotClob _
  have hpure : armPureDoitOk pol site.postOps = true := by
    cases h : armPureDoitOk pol site.postOps <;> simp [h] at hnotPure ⊢
  have hclob : (decide (site.loadDst ≠ site.cond) &&
                decide (site.loadDst ≠ site.fallback) &&
                armNotWrites site.postOps site.cond &&
                armNotWrites site.postOps site.fallback) = true := by
    cases h : (decide (site.loadDst ≠ site.cond) &&
               decide (site.loadDst ≠ site.fallback) &&
               armNotWrites site.postOps site.cond &&
               armNotWrites site.postOps site.fallback)
    · rw [h] at hnotClob; simp at hnotClob
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hclob
  rcases hclob with ⟨⟨⟨hldc, hldf⟩, hpc⟩, hpf⟩
  unfold armPureDoitOk at hpure
  simp only [Bool.and_eq_true] at hpure
  let st1 := st.setReg site.loadDst v
  have hpost := evalArm_pure_doit_exact pol site.postOps st1 hpure.2
  let st2 := evalPureArmState site.postOps st1
  have hcond2 : st2.regs site.cond = st.regs site.cond := by
    rw [evalPureArmState_preserves_reg site.postOps st1 site.cond hpc]
    exact MachState.setReg_other st site.loadDst site.cond v hldc.symm
  have hfb2 : st2.regs site.fallback = st.regs site.fallback := by
    rw [evalPureArmState_preserves_reg site.postOps st1 site.fallback hpf]
    exact MachState.setReg_other st site.loadDst site.fallback v hldf.symm
  unfold evalLoadedStepBranched evalLoadedStepBranchless
  dsimp only
  rw [hmem]; dsimp only
  rw [show evalArm pol site.postOps (st.setReg site.loadDst v) =
           .ok (evalPureArmState site.postOps st1) (pureArmTrace site.postOps) site.postOps.length from hpost]
  dsimp only
  rw [hcond2, hfb2]
  cases htaken : evalCC site.cc (testSelfFlags (st.regs site.cond)) <;>
  · simp [ExecOutcome.regVal, ExecOutcome.memVal, MachState.setReg,
          st1, evalPureArmState_preserves_mem]

/-- Strict trap-safety improvement: when the condition is false (`taken = false`),
    `branch_loaded_steps` succeeds with `fallback` even if `addrReg` is unmapped
    (`st.mem addr = none`), whereas branchless speculative load traps! -/
theorem branchLoadedSteps_untaken_avoids_fault (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState)
    (huntaken : evalCC site.cc (testSelfFlags (st.regs site.cond)) = false)
    (hunmapped : st.mem (st.regs site.addrReg) = none) :
    evalLoadedStepBranched pol site st =
      .ok (st.setReg site.dst (st.regs site.fallback)) [.branchDir false] 2 ∧
    (evalLoadedStepBranchless pol site st).isTrap = true := by
  simp [evalLoadedStepBranched, evalLoadedStepBranchless, huntaken, hunmapped, ExecOutcome.isTrap]

/-- Untaken-path step-count reduction: when `taken = false` and memory is mapped,
    `branch_loaded_steps` executes strictly fewer steps (`2 < 4 + postOps.length + 2`). -/
theorem branchLoadedSteps_untaken_fewer_steps (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState) (v : Word)
    (hpure : armPureDoitOk pol site.postOps = true)
    (huntaken : evalCC site.cc (testSelfFlags (st.regs site.cond)) = false)
    (hmem : st.mem (st.regs site.addrReg) = some v) :
    (evalLoadedStepBranched pol site st).stepsOf <
      (evalLoadedStepBranchless pol site st).stepsOf := by
  unfold armPureDoitOk at hpure
  simp only [Bool.and_eq_true] at hpure
  unfold evalLoadedStepBranched evalLoadedStepBranchless
  simp [huntaken, hmem, evalArm_pure_doit_exact pol site.postOps _ hpure.2,
        ExecOutcome.stepsOf]
  omega

/-- Guarded `branch_loaded_steps` preserves DOIT Constant-Time Non-Interference
    and zero-branch traces under `@cryptosafe` (given public load address and
    DOIT-pure `postOps`, and public address mapping agreement). -/
theorem branchLoadedSteps_cryptosafe_doit_ct (pol : CryptoPolicy) (site : LoadedStepSite)
    (hcs : pol.cryptosafe = true)
    (haddrPub : pol.vregLabel site.addrReg = .pub)
    (hpure : armPureDoitOk pol site.postOps = true)
    (hmemPub : ∀ s : MachState, s.memSec (s.regs site.addrReg) = .pub) :
    DoitConstantTime pol (evalLoadedStepGuarded pol site) ∧
    (∀ st, traceBranchFree (evalLoadedStepGuarded pol site st).traceOf) := by
  unfold armPureDoitOk at hpure
  simp only [Bool.and_eq_true] at hpure
  have hrej := branchLoadedSteps_rejects_cryptosafe pol site hcs
  constructor
  · intro s1 s2 hlow
    unfold evalLoadedStepGuarded
    rw [hrej]; dsimp only
    unfold evalLoadedStepBranchless
    dsimp only
    have haddrEq : s1.regs site.addrReg = s2.regs site.addrReg := hlow.1 site.addrReg haddrPub
    have hmemEq : s1.mem (s1.regs site.addrReg) = s2.mem (s1.regs site.addrReg) :=
      hlow.2.1 (s1.regs site.addrReg) (hmemPub s1)
    rw [← haddrEq, hmemEq]
    cases s2.mem (s1.regs site.addrReg) with
    | none => simp [ExecOutcome.traceOf, ExecOutcome.stepsOf, ExecOutcome.isTrap]
    | some v =>
      dsimp only
      rw [evalArm_pure_doit_exact pol site.postOps _ hpure.2]
      rw [evalArm_pure_doit_exact pol site.postOps _ hpure.2]
      simp [ExecOutcome.traceOf, ExecOutcome.stepsOf, ExecOutcome.isTrap]
  · intro st
    unfold evalLoadedStepGuarded
    rw [hrej]; dsimp only
    unfold evalLoadedStepBranchless
    dsimp only
    cases st.mem (st.regs site.addrReg) with
    | none =>
      simp only [ExecOutcome.traceOf]
      exact traceBranchFree_singleton_memAccess (st.regs site.addrReg)
    | some v =>
      dsimp only
      rw [evalArm_pure_doit_exact pol site.postOps _ hpure.2]
      simp only [ExecOutcome.traceOf]
      intro ev hev b
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | hpost | rfl | rfl
      · intro h; cases h
      · exact pureArmTrace_branchFree site.postOps ev hpost b
      · intro h; cases h
      · intro h; cases h

/-! ============================================================================
    Part 5: FTLC De-If-Conversion Pass 2 — `branch_recurrent_selects`
    ============================================================================ -/

/-- Either no instruction in `arm` writes `v`, or some instruction in `arm` writes `v`. -/
theorem armNotWrites_or_any_writes (arm : List IrInstr) (v : VReg) :
    armNotWrites arm v = true ∨ arm.any (fun ins => decide (ins.dst = v)) = true := by
  induction arm with
  | nil => exact Or.inl rfl
  | cons ins rest ih =>
    by_cases h : ins.dst = v
    · right
      simp [List.any_cons, h]
    · rcases ih with hnw | haw
      · left
        unfold armNotWrites at hnw ⊢
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h, hnw⟩
      · right
        simp [List.any_cons, haw]

/-- If `s1` and `s2` agree on all vregs read by pure `arm`, and `arm` writes `v`
    at least once, then `(evalPureArmState arm s1).regs v = (evalPureArmState arm s2).regs v`
    even if `s1.regs v ≠ s2.regs v` initially. -/
theorem evalPureArmState_congr_written (arm : List IrInstr) (s1 s2 : MachState) (v : VReg)
    (hpure : arm.all (fun ins => isPureTrapFreeOp ins.op) = true)
    (hreads : ∀ ins ∈ arm, ∀ r, instrReads ins r = true → s1.regs r = s2.regs r)
    (hwritten : arm.any (fun ins => decide (ins.dst = v)) = true) :
    (evalPureArmState arm s1).regs v = (evalPureArmState arm s2).regs v := by
  induction arm generalizing s1 s2 with
  | nil => simp at hwritten
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpure
    rcases hpure with ⟨hins, hrest⟩
    have hval : evalPureVal ins s1 = evalPureVal ins s2 :=
      evalPureVal_congr ins s1 s2 hins (fun r hr => hreads ins (List.mem_cons_self ..) r hr)
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hwritten
    simp only [evalPureArmState]
    have hreads' : ∀ ins' ∈ rest, ∀ r, instrReads ins' r = true →
        (s1.setReg ins.dst (evalPureVal ins s1)).regs r =
        (s2.setReg ins.dst (evalPureVal ins s2)).regs r := by
      intro ins' hins' r hr
      by_cases hrd : r = ins.dst
      · subst hrd; simp [MachState.setReg, hval]
      · simp [MachState.setReg, hrd]
        exact hreads ins' (List.mem_cons_of_mem ins hins') r hr
    rcases hwritten with heq | hrestW
    · subst heq
      apply evalPureArmState_congr_on rest _ _ ins.dst hrest hreads'
      simp [MachState.setReg, hval]
    · exact ih _ _ hrest hreads' hrestW

/-- A loop-carried recurrent `select`/`cmov` site:
    each iteration evaluates `condOps` to produce `condReg`, evaluates `stepOps`
    to produce `candReg`, updates `accReg := if cond then candReg else accReg`,
    and increments induction variable `idxReg := idxReg + 1`. -/
structure RecurrentSelectLoop where
  condOps       : List IrInstr
  condReg       : VReg
  cc            : CondCode := .ne
  stepOps       : List IrInstr
  candReg       : VReg
  accReg        : VReg
  idxReg        : VReg
  isLoopCarried : Bool := true
  deriving DecidableEq, Repr

/-- Anti-clobber and register-isolation predicate for `RecurrentSelectLoop`.
    Ensures:
    - `accReg`, `idxReg`, and `condReg` are pairwise distinct;
    - `condOps` does not overwrite `accReg` or `idxReg`;
    - `stepOps` does not overwrite `condReg`, `accReg`, or `idxReg`;
    - `stepOps` writes are disjoint from `condOps` reads and `stepOps` reads. -/
def raSafeRecurrentLoop (lp : RecurrentSelectLoop) : Bool :=
  decide (lp.accReg ≠ lp.idxReg) &&
  decide (lp.condReg ≠ lp.accReg) &&
  decide (lp.condReg ≠ lp.idxReg) &&
  armNotWrites lp.condOps lp.accReg &&
  armNotWrites lp.condOps lp.idxReg &&
  armNotWrites lp.stepOps lp.condReg &&
  armNotWrites lp.stepOps lp.accReg &&
  armNotWrites lp.stepOps lp.idxReg &&
  armWritesDisjointFromReads lp.stepOps lp.condOps &&
  armWritesDisjointFromReads lp.stepOps lp.stepOps

/-- Guarded FTLC `branch_recurrent_selects` pass with strict fail-closed
    `@cryptosafe` and `#secret` barriers on BOTH `condReg` and `accReg`. -/
def ftlcBranchRecurrentSelects (pol : CryptoPolicy) (lp : RecurrentSelectLoop) : DeIfConvDecision :=
  if pol.cryptosafe then .rejected .cryptoSafeBarrier
  else if pol.vregLabel lp.condReg != .pub then .rejected .secretCondition
  else if pol.vregLabel lp.accReg != .pub then .rejected .secretOperand
  else if !(armPureDoitOk pol lp.condOps && armPureDoitOk pol lp.stepOps) then
    .rejected .impurePostOps
  else if !raSafeRecurrentLoop lp then
    .rejected .clobbersCondOrFallback
  else if !(lp.isLoopCarried && decide (1 ≤ lp.stepOps.length)) then
    .rejected .notProfitable
  else
    .convertedBranched

/-- Single iteration of the branchless recurrent-select loop (`cmov` on critical path). -/
def evalRecurrentStepBranchless (pol : CryptoPolicy) (lp : RecurrentSelectLoop)
    (st : MachState) : ExecOutcome :=
  match evalArm pol lp.condOps st with
  | .trap tr1 n1 => .trap tr1 n1
  | .ok st1 tr1 n1 =>
    match evalArm pol lp.stepOps st1 with
    | .trap tr2 n2 => .trap (tr1 ++ tr2) (n1 + n2)
    | .ok st2 tr2 n2 =>
      let taken := evalCC lp.cc (testSelfFlags (st2.regs lp.condReg))
      let nextAcc := if taken then st2.regs lp.candReg else st2.regs lp.accReg
      let st3 := (st2.setReg lp.accReg nextAcc).setReg lp.idxReg (st2.regs lp.idxReg + 1#64)
      .ok st3 (tr1 ++ tr2 ++ [.constOp 10, .constOp 11, .constOp 2]) (n1 + n2 + 3)

/-- Single iteration of the de-if-converted branched recurrent-select loop
    (`branch_recurrent_selects` output: skips `stepOps` when `taken = false`). -/
def evalRecurrentStepBranched (pol : CryptoPolicy) (lp : RecurrentSelectLoop)
    (st : MachState) : ExecOutcome :=
  match evalArm pol lp.condOps st with
  | .trap tr1 n1 => .trap tr1 n1
  | .ok st1 tr1 n1 =>
    let taken := evalCC lp.cc (testSelfFlags (st1.regs lp.condReg))
    if taken then
      match evalArm pol lp.stepOps st1 with
      | .trap tr2 n2 => .trap (tr1 ++ (.branchDir true :: tr2)) (n1 + 1 + n2)
      | .ok st2 tr2 n2 =>
        let st3 := (st2.setReg lp.accReg (st2.regs lp.candReg)).setReg lp.idxReg (st2.regs lp.idxReg + 1#64)
        .ok st3 (tr1 ++ (.branchDir true :: tr2) ++ [.constOp 2]) (n1 + 1 + n2 + 2)
    else
      let st3 := st1.setReg lp.idxReg (st1.regs lp.idxReg + 1#64)
      .ok st3 (tr1 ++ [.branchDir false, .constOp 2]) (n1 + 2)

/-- `n`-iteration execution of the branchless recurrent-select loop. -/
def evalRecurrentLoopBranchless (pol : CryptoPolicy) (lp : RecurrentSelectLoop) :
    Nat → MachState → ExecOutcome
  | 0, st => .ok st [] 0
  | n + 1, st =>
    match evalRecurrentStepBranchless pol lp st with
    | .trap tr1 k1 => .trap tr1 k1
    | .ok st1 tr1 k1 =>
      match evalRecurrentLoopBranchless pol lp n st1 with
      | .trap tr2 k2 => .trap (tr1 ++ tr2) (k1 + k2)
      | .ok st2 tr2 k2 => .ok st2 (tr1 ++ tr2) (k1 + k2)

/-- `n`-iteration execution of the branched recurrent-select loop. -/
def evalRecurrentLoopBranched (pol : CryptoPolicy) (lp : RecurrentSelectLoop) :
    Nat → MachState → ExecOutcome
  | 0, st => .ok st [] 0
  | n + 1, st =>
    match evalRecurrentStepBranched pol lp st with
    | .trap tr1 k1 => .trap tr1 k1
    | .ok st1 tr1 k1 =>
      match evalRecurrentLoopBranched pol lp n st1 with
      | .trap tr2 k2 => .trap (tr1 ++ tr2) (k1 + k2)
      | .ok st2 tr2 k2 => .ok st2 (tr1 ++ tr2) (k1 + k2)

/-- Guarded `n`-iteration execution dispatched by `ftlcBranchRecurrentSelects`. -/
def evalRecurrentLoopGuarded (pol : CryptoPolicy) (lp : RecurrentSelectLoop)
    (n : Nat) (st : MachState) : ExecOutcome :=
  match ftlcBranchRecurrentSelects pol lp with
  | .convertedBranched => evalRecurrentLoopBranched pol lp n st
  | .rejected _        => evalRecurrentLoopBranchless pol lp n st

theorem branchRecurrentSelects_rejects_cryptosafe (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (hcs : pol.cryptosafe = true) :
    ftlcBranchRecurrentSelects pol lp = .rejected .cryptoSafeBarrier := by
  simp [ftlcBranchRecurrentSelects, hcs]

theorem branchRecurrentSelects_rejects_secret_cond (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (hsec : pol.vregLabel lp.condReg = .secret) :
    ftlcBranchRecurrentSelects pol lp ≠ .convertedBranched := by
  unfold ftlcBranchRecurrentSelects
  cases pol.cryptosafe <;> simp [hsec]

theorem branchRecurrentSelects_rejects_unknown_cond (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (hunk : pol.taint lp.condReg = none) :
    ftlcBranchRecurrentSelects pol lp ≠ .convertedBranched :=
  branchRecurrentSelects_rejects_secret_cond pol lp (lookupTaint_none pol.taint lp.condReg hunk)

theorem branchRecurrentSelects_rejects_secret_acc (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (hsec : pol.vregLabel lp.accReg = .secret) :
    ftlcBranchRecurrentSelects pol lp ≠ .convertedBranched := by
  unfold ftlcBranchRecurrentSelects
  cases pol.cryptosafe <;> cases hcond : pol.vregLabel lp.condReg <;> simp [hsec]

/-- Observable agreement between two loop states: they agree on `accReg`,
    `idxReg`, `mem`, and every register NOT written by `lp.stepOps`. -/
def LoopObsEquiv (lp : RecurrentSelectLoop) (s1 s2 : MachState) : Prop :=
  s1.regs lp.accReg = s2.regs lp.accReg ∧
  s1.regs lp.idxReg = s2.regs lp.idxReg ∧
  s1.mem = s2.mem ∧
  (∀ r, armNotWrites lp.stepOps r = true → s1.regs r = s2.regs r)

theorem LoopObsEquiv.refl (lp : RecurrentSelectLoop) (s : MachState) :
    LoopObsEquiv lp s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Helper: if `armWritesDisjointFromReads armW armR = true`, then every register
    read by `armR` is not written by `armW`. -/
theorem disjoint_reads_implies_not_writes (armW armR : List IrInstr)
    (hdisj : armWritesDisjointFromReads armW armR = true)
    (ins : IrInstr) (hins : ins ∈ armR) (r : VReg) (hr : instrReads ins r = true) :
    armNotWrites armW r = true := by
  unfold armNotWrites
  unfold armWritesDisjointFromReads at hdisj
  simp only [List.all_eq_true] at hdisj ⊢
  intro w hw
  have h1 := hdisj w hw ins hins
  simp only [decide_eq_true_eq]
  intro heq
  subst heq
  simp [hr] at h1

/-- Single-iteration inductive step for `branch_recurrent_selects`:
    given `LoopObsEquiv lp s1 s2`, pure DOIT arms, and `raSafeRecurrentLoop`,
    one iteration of `evalRecurrentStepBranched` on `s1` and
    `evalRecurrentStepBranchless` on `s2` both succeed and produce
    `LoopObsEquiv`-related successor states. -/
theorem branchRecurrentSelects_step_obs_equiv (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (s1 s2 : MachState)
    (hcondOk : armPureDoitOk pol lp.condOps = true)
    (hstepOk : armPureDoitOk pol lp.stepOps = true)
    (hra : raSafeRecurrentLoop lp = true)
    (hobs : LoopObsEquiv lp s1 s2) :
    ∃ s1' s2' tr1 tr2 k1 k2,
      evalRecurrentStepBranched pol lp s1 = .ok s1' tr1 k1 ∧
      evalRecurrentStepBranchless pol lp s2 = .ok s2' tr2 k2 ∧
      LoopObsEquiv lp s1' s2' := by
  unfold armPureDoitOk at hcondOk hstepOk
  simp only [Bool.and_eq_true] at hcondOk hstepOk
  unfold raSafeRecurrentLoop at hra
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hra
  rcases hra with ⟨⟨⟨⟨⟨⟨⟨⟨⟨haccIdx, _⟩, _⟩, _⟩, _⟩, hsc⟩, hsa⟩, hsi⟩, hdisjCond⟩, hdisjStep⟩
  have hcondPure : lp.condOps.all (fun ins => isPureTrapFreeOp ins.op) = true := by
    simp only [List.all_eq_true] at hcondOk ⊢
    exact fun ins hins => instrPureDoitOk_implies_pure pol ins (hcondOk.2 ins hins)
  have hstepPure : lp.stepOps.all (fun ins => isPureTrapFreeOp ins.op) = true := by
    simp only [List.all_eq_true] at hstepOk ⊢
    exact fun ins hins => instrPureDoitOk_implies_pure pol ins (hstepOk.2 ins hins)
  let c1 := evalPureArmState lp.condOps s1
  let c2 := evalPureArmState lp.condOps s2
  have hc1Exact := evalArm_pure_doit_exact pol lp.condOps s1 hcondOk.2
  have hc2Exact := evalArm_pure_doit_exact pol lp.condOps s2 hcondOk.2
  have hcondReadsAgree : ∀ ins ∈ lp.condOps, ∀ r, instrReads ins r = true → s1.regs r = s2.regs r := by
    intro ins hins r hr
    exact hobs.2.2.2 r (disjoint_reads_implies_not_writes lp.stepOps lp.condOps hdisjCond ins hins r hr)
  have hcAgreeNW : ∀ r, armNotWrites lp.stepOps r = true → c1.regs r = c2.regs r := by
    intro r hr
    exact evalPureArmState_congr_on lp.condOps s1 s2 r hcondPure hcondReadsAgree (hobs.2.2.2 r hr)
  have hcondEq : c1.regs lp.condReg = c2.regs lp.condReg := hcAgreeNW lp.condReg hsc
  have haccEqC : c1.regs lp.accReg = c2.regs lp.accReg := hcAgreeNW lp.accReg hsa
  have hidxEqC : c1.regs lp.idxReg = c2.regs lp.idxReg := hcAgreeNW lp.idxReg hsi
  let t1 := evalPureArmState lp.stepOps c1
  let t2 := evalPureArmState lp.stepOps c2
  have ht1Exact := evalArm_pure_doit_exact pol lp.stepOps c1 hstepOk.2
  have ht2Exact := evalArm_pure_doit_exact pol lp.stepOps c2 hstepOk.2
  have hcondT2 : t2.regs lp.condReg = c2.regs lp.condReg :=
    evalPureArmState_preserves_reg lp.stepOps c2 lp.condReg hsc
  have haccT2 : t2.regs lp.accReg = c2.regs lp.accReg :=
    evalPureArmState_preserves_reg lp.stepOps c2 lp.accReg hsa
  have hidxT2 : t2.regs lp.idxReg = c2.regs lp.idxReg :=
    evalPureArmState_preserves_reg lp.stepOps c2 lp.idxReg hsi
  have hidxT1 : t1.regs lp.idxReg = c1.regs lp.idxReg :=
    evalPureArmState_preserves_reg lp.stepOps c1 lp.idxReg hsi
  have hstepReadsAgree : ∀ ins ∈ lp.stepOps, ∀ r, instrReads ins r = true → c1.regs r = c2.regs r := by
    intro ins hins r hr
    exact hcAgreeNW r (disjoint_reads_implies_not_writes lp.stepOps lp.stepOps hdisjStep ins hins r hr)
  cases htaken : evalCC lp.cc (testSelfFlags (c1.regs lp.condReg)) with
  | true =>
    have htaken2 : evalCC lp.cc (testSelfFlags (t2.regs lp.condReg)) = true := by
      rw [hcondT2, ← hcondEq, htaken]
    have hcandEq : t1.regs lp.candReg = t2.regs lp.candReg := by
      rcases armNotWrites_or_any_writes lp.stepOps lp.candReg with hnw | haw
      · exact evalPureArmState_congr_on lp.stepOps c1 c2 lp.candReg hstepPure hstepReadsAgree (hcAgreeNW lp.candReg hnw)
      · exact evalPureArmState_congr_written lp.stepOps c1 c2 lp.candReg hstepPure hstepReadsAgree haw
    have hstep1 : evalRecurrentStepBranched pol lp s1 =
        .ok ((t1.setReg lp.accReg (t1.regs lp.candReg)).setReg lp.idxReg (t1.regs lp.idxReg + 1#64))
            (pureArmTrace lp.condOps ++ (.branchDir true :: pureArmTrace lp.stepOps) ++ [.constOp 2])
            (lp.condOps.length + 1 + lp.stepOps.length + 2) := by
      unfold evalRecurrentStepBranched
      rw [hc1Exact]; dsimp only
      rw [htaken]; simp only [↓reduceIte]
      rw [show evalArm pol lp.stepOps (evalPureArmState lp.condOps s1) = .ok t1 (pureArmTrace lp.stepOps) lp.stepOps.length from ht1Exact]
    have hstep2 : evalRecurrentStepBranchless pol lp s2 =
        .ok ((t2.setReg lp.accReg (t2.regs lp.candReg)).setReg lp.idxReg (t2.regs lp.idxReg + 1#64))
            (pureArmTrace lp.condOps ++ pureArmTrace lp.stepOps ++ [.constOp 10, .constOp 11, .constOp 2])
            (lp.condOps.length + lp.stepOps.length + 3) := by
      unfold evalRecurrentStepBranchless
      rw [hc2Exact]; dsimp only
      rw [ht2Exact]; dsimp only
      rw [htaken2]; simp [t2]
    refine ⟨_, _, _, _, _, _, hstep1, hstep2, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [MachState.setReg, haccIdx, hcandEq]
      · simp [MachState.setReg, hidxT1, hidxT2, hidxEqC]
      · simp only [MachState.setReg, t1, t2, c1, c2, evalPureArmState_preserves_mem, hobs.2.2.1]
      · intro r hr
        by_cases hri : r = lp.idxReg
        · subst hri; simp [MachState.setReg, hidxT1, hidxT2, hidxEqC]
        · by_cases hra' : r = lp.accReg
          · subst hra'; simp [MachState.setReg, haccIdx, hcandEq]
          · simp only [MachState.setReg, hri, hra', ↓reduceIte]
            rw [evalPureArmState_preserves_reg lp.stepOps c1 r hr]
            rw [evalPureArmState_preserves_reg lp.stepOps c2 r hr]
            exact hcAgreeNW r hr
  | false =>
    have htaken2 : evalCC lp.cc (testSelfFlags (t2.regs lp.condReg)) = false := by
      rw [hcondT2, ← hcondEq, htaken]
    have hstep1 : evalRecurrentStepBranched pol lp s1 =
        .ok (c1.setReg lp.idxReg (c1.regs lp.idxReg + 1#64))
            (pureArmTrace lp.condOps ++ [.branchDir false, .constOp 2])
            (lp.condOps.length + 2) := by
      unfold evalRecurrentStepBranched
      rw [hc1Exact]; dsimp only
      rw [htaken]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    have hstep2 : evalRecurrentStepBranchless pol lp s2 =
        .ok ((t2.setReg lp.accReg (t2.regs lp.accReg)).setReg lp.idxReg (t2.regs lp.idxReg + 1#64))
            (pureArmTrace lp.condOps ++ pureArmTrace lp.stepOps ++ [.constOp 10, .constOp 11, .constOp 2])
            (lp.condOps.length + lp.stepOps.length + 3) := by
      unfold evalRecurrentStepBranchless
      rw [hc2Exact]; dsimp only
      rw [ht2Exact]; dsimp only
      rw [htaken2]; simp [t2]
    refine ⟨_, _, _, _, _, _, hstep1, hstep2, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [MachState.setReg, haccIdx, haccT2, haccEqC]
      · simp [MachState.setReg, hidxT2, hidxEqC]
      · simp only [MachState.setReg, t2, c1, c2, evalPureArmState_preserves_mem, hobs.2.2.1]
      · intro r hr
        by_cases hri : r = lp.idxReg
        · subst hri; simp [MachState.setReg, hidxT2, hidxEqC]
        · by_cases hra' : r = lp.accReg
          · subst hra'; simp [MachState.setReg, haccIdx, haccT2, haccEqC]
          · simp only [MachState.setReg, hri, hra', ↓reduceIte]
            rw [evalPureArmState_preserves_reg lp.stepOps c2 r hr]
            exact hcAgreeNW r hr

/-- Multi-iteration inductive soundness (`∀ n : Nat`) for `branch_recurrent_selects`:
    after ANY `n` iterations, the branched recurrent loop and branchless loop
    both succeed and produce `LoopObsEquiv`-related final states. -/
theorem branchRecurrentSelects_loop_obs_equiv (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (n : Nat) (s1 s2 : MachState)
    (hcondOk : armPureDoitOk pol lp.condOps = true)
    (hstepOk : armPureDoitOk pol lp.stepOps = true)
    (hra : raSafeRecurrentLoop lp = true)
    (hobs : LoopObsEquiv lp s1 s2) :
    ∃ s1' s2' tr1 tr2 k1 k2,
      evalRecurrentLoopBranched pol lp n s1 = .ok s1' tr1 k1 ∧
      evalRecurrentLoopBranchless pol lp n s2 = .ok s2' tr2 k2 ∧
      LoopObsEquiv lp s1' s2' := by
  induction n generalizing s1 s2 with
  | zero =>
    exact ⟨s1, s2, [], [], 0, 0, rfl, rfl, hobs⟩
  | succ m ih =>
    rcases branchRecurrentSelects_step_obs_equiv pol lp s1 s2 hcondOk hstepOk hra hobs with
      ⟨m1, m2, tr1, tr2, k1, k2, hst1, hst2, hmobs⟩
    rcases ih m1 m2 hmobs with ⟨f1, f2, tr1', tr2', k1', k2', hl1, hl2, hfobs⟩
    refine ⟨f1, f2, tr1 ++ tr1', tr2 ++ tr2', k1 + k1', k2 + k2', ?_, ?_, hfobs⟩
    · unfold evalRecurrentLoopBranched
      rw [hst1]; dsimp only; rw [hl1]
    · unfold evalRecurrentLoopBranchless
      rw [hst2]; dsimp only; rw [hl2]

/-- Public semantic equivalence of `branch_recurrent_selects` for arbitrary `n`
    iterations whenever `ftlcBranchRecurrentSelects pol lp = .convertedBranched`. -/
theorem branchRecurrentSelects_public_loop_equiv (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (n : Nat) (st : MachState)
    (hacc : ftlcBranchRecurrentSelects pol lp = .convertedBranched) :
    (evalRecurrentLoopBranched pol lp n st).regVal lp.accReg =
      (evalRecurrentLoopBranchless pol lp n st).regVal lp.accReg ∧
    (evalRecurrentLoopBranched pol lp n st).regVal lp.idxReg =
      (evalRecurrentLoopBranchless pol lp n st).regVal lp.idxReg ∧
    (evalRecurrentLoopBranched pol lp n st).memVal =
      (evalRecurrentLoopBranchless pol lp n st).memVal := by
  unfold ftlcBranchRecurrentSelects at hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  split at hacc; · cases hacc
  rename_i _ _ _ hnotPure hnotRa _
  have hpure : (armPureDoitOk pol lp.condOps && armPureDoitOk pol lp.stepOps) = true := by
    cases h : (armPureDoitOk pol lp.condOps && armPureDoitOk pol lp.stepOps)
    · rw [h] at hnotPure; simp at hnotPure
    · rfl
  simp only [Bool.and_eq_true] at hpure
  have hra : raSafeRecurrentLoop lp = true := by
    cases h : raSafeRecurrentLoop lp
    · rw [h] at hnotRa; simp at hnotRa
    · rfl
  rcases branchRecurrentSelects_loop_obs_equiv pol lp n st st hpure.1 hpure.2 hra
    (LoopObsEquiv.refl lp st) with ⟨s1', s2', tr1, tr2, k1, k2, h1, h2, hobs⟩
  rw [h1, h2]
  simp [ExecOutcome.regVal, ExecOutcome.memVal, hobs.1, hobs.2.1, hobs.2.2.1]

/-- Exact deterministic trace and step count of `n` branchless recurrent-select
    iterations when `condOps` and `stepOps` are DOIT-pure. -/
def recurrentBranchlessStepTrace (lp : RecurrentSelectLoop) : Trace :=
  pureArmTrace lp.condOps ++ pureArmTrace lp.stepOps ++ [.constOp 10, .constOp 11, .constOp 2]

def recurrentBranchlessLoopTrace (lp : RecurrentSelectLoop) : Nat → Trace
  | 0     => []
  | n + 1 => recurrentBranchlessStepTrace lp ++ recurrentBranchlessLoopTrace lp n

theorem recurrentBranchlessStepTrace_branchFree (lp : RecurrentSelectLoop) :
    traceBranchFree (recurrentBranchlessStepTrace lp) := by
  unfold recurrentBranchlessStepTrace
  apply traceBranchFree_append
  · apply traceBranchFree_append
    · exact pureArmTrace_branchFree lp.condOps
    · exact pureArmTrace_branchFree lp.stepOps
  · intro ev hev b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> intro h <;> cases h

theorem recurrentBranchlessLoopTrace_branchFree (lp : RecurrentSelectLoop) (n : Nat) :
    traceBranchFree (recurrentBranchlessLoopTrace lp n) := by
  induction n with
  | zero => exact traceBranchFree_nil
  | succ m ih =>
    exact traceBranchFree_append (recurrentBranchlessStepTrace_branchFree lp) ih

theorem evalRecurrentLoopBranchless_exact_trace (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (n : Nat) (st : MachState)
    (hcondOk : armPureDoitOk pol lp.condOps = true)
    (hstepOk : armPureDoitOk pol lp.stepOps = true) :
    ∃ st', evalRecurrentLoopBranchless pol lp n st =
      .ok st' (recurrentBranchlessLoopTrace lp n)
              (n * (lp.condOps.length + lp.stepOps.length + 3)) := by
  unfold armPureDoitOk at hcondOk hstepOk
  simp only [Bool.and_eq_true] at hcondOk hstepOk
  induction n generalizing st with
  | zero =>
    exact ⟨st, by simp [evalRecurrentLoopBranchless, recurrentBranchlessLoopTrace]⟩
  | succ m ih =>
    unfold evalRecurrentLoopBranchless
    unfold evalRecurrentStepBranchless
    rw [evalArm_pure_doit_exact pol lp.condOps st hcondOk.2]; dsimp only
    rw [evalArm_pure_doit_exact pol lp.stepOps _ hstepOk.2]; dsimp only
    rcases ih _ with ⟨stF, hF⟩
    rw [hF]
    refine ⟨stF, ?_⟩
    simp only [recurrentBranchlessLoopTrace, recurrentBranchlessStepTrace,
               Nat.succ_mul, Nat.add_comm]

/-- `@cryptosafe` DOIT Constant-Time Non-Interference and zero-branch guarantee
    for `evalRecurrentLoopGuarded` across ANY `n` iterations. -/
theorem branchRecurrentSelects_cryptosafe_doit_ct (pol : CryptoPolicy)
    (lp : RecurrentSelectLoop) (n : Nat)
    (hcs : pol.cryptosafe = true)
    (hcondOk : armPureDoitOk pol lp.condOps = true)
    (hstepOk : armPureDoitOk pol lp.stepOps = true) :
    DoitConstantTime pol (evalRecurrentLoopGuarded pol lp n) ∧
    (∀ st, traceBranchFree (evalRecurrentLoopGuarded pol lp n st).traceOf) := by
  have hrej := branchRecurrentSelects_rejects_cryptosafe pol lp hcs
  constructor
  · intro s1 s2 _
    unfold evalRecurrentLoopGuarded
    rw [hrej]; dsimp only
    rcases evalRecurrentLoopBranchless_exact_trace pol lp n s1 hcondOk hstepOk with ⟨st1, h1⟩
    rcases evalRecurrentLoopBranchless_exact_trace pol lp n s2 hcondOk hstepOk with ⟨st2, h2⟩
    rw [h1, h2]
    simp [ExecOutcome.traceOf, ExecOutcome.stepsOf, ExecOutcome.isTrap]
  · intro st
    unfold evalRecurrentLoopGuarded
    rw [hrej]; dsimp only
    rcases evalRecurrentLoopBranchless_exact_trace pol lp n st hcondOk hstepOk with ⟨stF, hF⟩
    rw [hF]
    simp only [ExecOutcome.traceOf]
    exact recurrentBranchlessLoopTrace_branchFree lp n

/-! ============================================================================
    Part 6: `RareChains` Guarding for `if_convert` with `@cryptosafe` Override
    ============================================================================ -/

/-- One conditional diamond stage in a candidate `RareChain`, paired with its
    profile/static taken-branch probability in permille (`0..1000`). -/
structure RareStage where
  site          : DiamondSite
  takenPermille : Nat
  deriving DecidableEq, Repr

/-- Returns `true` iff a branch probability in permille (`0..1000`) is heavily
    skewed (`≤ threshold` or `≥ 1000 - threshold`). -/
def isSkewedRare (takenPermille threshold : Nat) : Bool :=
  decide (takenPermille ≤ threshold) || decide (1000 - threshold ≤ takenPermille)

/-- Returns `true` iff `chain` qualifies as a `RareChain` (at least 2 stages
    and every stage has skewed/rare branch probability under `threshold`). -/
def isRareChain (chain : List RareStage) (threshold : Nat := DEFAULT_RARE_THRESHOLD_PERMILLE) : Bool :=
  decide (2 ≤ chain.length) && chain.all (fun stg => isSkewedRare stg.takenPermille threshold)

/-- Action selected by the `RareChains`-guarded `if_convert` driver for a stage. -/
inductive IfConvAction where
  /-- Mandatory or profitable branchless `if_convert` (`cmp/test + cmovcc`). -/
  | doIfConvert        : IfConvAction
  /-- Public rare chain: `RareChains` guard suppresses `if_convert` (keep branched). -/
  | keepBranchedRare   : IfConvAction
  /-- Fail-closed constant-time error: `@cryptosafe` / `#secret` diamond is not convertible. -/
  | failClosedCtError  : IfConvAction
  /-- Public non-convertible diamond (impure/trapping/clobbering RA): keep branched. -/
  | keepBranchedImpure : IfConvAction
  deriving DecidableEq, Repr

/-- `RareChains`-guarded `if_convert` decision function with STRICT fail-closed
    `@cryptosafe` / `#secret` override:
    - If `pol.requiresCt site.cond` (`pol.cryptosafe = true` OR `cond` is not
      proven `.pub`), `RareChains` is STRICTLY OVERRIDDEN: we either emit
      branchless `doIfConvert` (if `diamondConvertible`) or fail closed with
      `failClosedCtError`.
    - Only when `pol.requiresCt site.cond = false` (provably public,
      non-`@cryptosafe`) may `RareChains` suppress `if_convert` via
      `keepBranchedRare`. -/
def decideIfConvertWithRareChains (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) : IfConvAction :=
  if pol.requiresCt site.cond then
    if diamondConvertible pol site then .doIfConvert
    else .failClosedCtError
  else
    if !diamondConvertible pol site then .keepBranchedImpure
    else if rareActive then .keepBranchedRare
    else .doIfConvert

theorem rareChains_never_suppresses_cryptosafe (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) (hcs : pol.cryptosafe = true) :
    decideIfConvertWithRareChains pol rareActive site ≠ .keepBranchedRare ∧
    decideIfConvertWithRareChains pol rareActive site ≠ .keepBranchedImpure := by
  have hct := CryptoPolicy.requiresCt_true_of_cryptosafe pol site.cond hcs
  unfold decideIfConvertWithRareChains
  rw [hct]
  cases diamondConvertible pol site <;> simp

theorem rareChains_never_suppresses_secret_cond (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) (hsec : pol.vregLabel site.cond = .secret) :
    decideIfConvertWithRareChains pol rareActive site ≠ .keepBranchedRare ∧
    decideIfConvertWithRareChains pol rareActive site ≠ .keepBranchedImpure := by
  have hct := CryptoPolicy.requiresCt_true_of_secret pol site.cond hsec
  unfold decideIfConvertWithRareChains
  rw [hct]
  cases diamondConvertible pol site <;> simp

theorem rareChains_never_suppresses_unknown_cond (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) (hunk : pol.taint site.cond = none) :
    decideIfConvertWithRareChains pol rareActive site ≠ .keepBranchedRare :=
  (rareChains_never_suppresses_secret_cond pol rareActive site
    (lookupTaint_none pol.taint site.cond hunk)).1

theorem rareChains_cryptosafe_convertible_forces_ifconv (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) (hcs : pol.cryptosafe = true)
    (hconv : diamondConvertible pol site = true) :
    decideIfConvertWithRareChains pol rareActive site = .doIfConvert := by
  have hct := CryptoPolicy.requiresCt_true_of_cryptosafe pol site.cond hcs
  simp [decideIfConvertWithRareChains, hct, hconv]

theorem rareChains_cryptosafe_unconvertible_fails_closed (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) (hcs : pol.cryptosafe = true)
    (hnot : diamondConvertible pol site = false) :
    decideIfConvertWithRareChains pol rareActive site = .failClosedCtError := by
  have hct := CryptoPolicy.requiresCt_true_of_cryptosafe pol site.cond hcs
  simp [decideIfConvertWithRareChains, hct, hnot]

/-- Execute a single diamond stage under an `IfConvAction`. -/
def evalStageAction (pol : CryptoPolicy) (act : IfConvAction)
    (site : DiamondSite) (st : MachState) : ExecOutcome :=
  match act with
  | .doIfConvert        => evalDiamondIfConverted pol site st
  | .keepBranchedRare   => evalDiamondBranched pol site st
  | .keepBranchedImpure => evalDiamondBranched pol site st
  | .failClosedCtError  => .trap [] 0

/-- Execute a chain of stages using `RareChains`-guarded `if_convert`. -/
def evalChainGuarded (pol : CryptoPolicy) (rareActive : Bool) :
    List RareStage → MachState → ExecOutcome
  | [], st => .ok st [] 0
  | stg :: rest, st =>
    let act := decideIfConvertWithRareChains pol rareActive stg.site
    match evalStageAction pol act stg.site st with
    | .trap tr1 n1 => .trap tr1 n1
    | .ok st1 tr1 n1 =>
      match evalChainGuarded pol rareActive rest st1 with
      | .trap tr2 n2 => .trap (tr1 ++ tr2) (n1 + n2)
      | .ok st2 tr2 n2 => .ok st2 (tr1 ++ tr2) (n1 + n2)

/-- Reference execution: every stage in the chain runs as branchless `if_convert`. -/
def evalChainAllIfConverted (pol : CryptoPolicy) :
    List RareStage → MachState → ExecOutcome
  | [], st => .ok st [] 0
  | stg :: rest, st =>
    match evalDiamondIfConverted pol stg.site st with
    | .trap tr1 n1 => .trap tr1 n1
    | .ok st1 tr1 n1 =>
      match evalChainAllIfConverted pol rest st1 with
      | .trap tr2 n2 => .trap (tr1 ++ tr2) (n1 + n2)
      | .ok st2 tr2 n2 => .ok st2 (tr1 ++ tr2) (n1 + n2)

/-- Reference execution: every stage in the chain runs as original branched CFG. -/
def evalChainAllBranched (pol : CryptoPolicy) :
    List RareStage → MachState → ExecOutcome
  | [], st => .ok st [] 0
  | stg :: rest, st =>
    match evalDiamondBranched pol stg.site st with
    | .trap tr1 n1 => .trap tr1 n1
    | .ok st1 tr1 n1 =>
      match evalChainAllBranched pol rest st1 with
      | .trap tr2 n2 => .trap (tr1 ++ tr2) (n1 + n2)
      | .ok st2 tr2 n2 => .ok st2 (tr1 ++ tr2) (n1 + n2)

/-- A stage's arm scratch writes are private to that stage if `thenArm` and
    `elseArm` write ONLY `thenX`/`thenY`/`elseX`/`elseY` and do not clobber any
    register read by subsequent stages or externally observed. To keep chain
    composition completely general, we parameterize by a set of observable
    registers `obs : VReg → Bool` that no arm scratch instruction overwrites
    (only `commitTargets` updates `dstX`/`dstY`). -/
def stageScratchDisjoint (obs : VReg → Bool) (site : DiamondSite) : Bool :=
  site.thenArm.all (fun ins => !obs ins.dst) &&
  site.elseArm.all (fun ins => !obs ins.dst)

/-- All inputs read by `site` (condition, arms, phi sources) are in `obs`. -/
def stageReadsInObs (obs : VReg → Bool) (site : DiamondSite) : Bool :=
  obs site.cond &&
  (site.thenArm.all (fun ins =>
    (!instrReads ins ins.a0 || obs ins.a0) &&
    (!instrReads ins ins.a1 || obs ins.a1) &&
    (!instrReads ins ins.a2 || obs ins.a2))) &&
  (site.elseArm.all (fun ins =>
    (!instrReads ins ins.a0 || obs ins.a0) &&
    (!instrReads ins ins.a1 || obs ins.a1) &&
    (!instrReads ins ins.a2 || obs ins.a2))) &&
  (armNotWrites site.thenArm site.thenX == false || obs site.thenX) &&
  (armNotWrites site.elseArm site.elseX == false || obs site.elseX) &&
  (!site.twoTargets || (armNotWrites site.thenArm site.thenY == false || obs site.thenY)) &&
  (!site.twoTargets || (armNotWrites site.elseArm site.elseY == false || obs site.elseY))

/-- Agreement of two states on all `obs`-observable registers and memory. -/
def ObsAgree (obs : VReg → Bool) (s1 s2 : MachState) : Prop :=
  (∀ r, obs r = true → s1.regs r = s2.regs r) ∧ s1.mem = s2.mem

theorem ObsAgree.refl (obs : VReg → Bool) (s : MachState) : ObsAgree obs s s :=
  ⟨fun _ _ => rfl, rfl⟩

/-- Helper: if `arm.all (fun ins => !obs ins.dst) = true`, then executing pure
    `arm` preserves every register `r` with `obs r = true`. -/
theorem evalPureArmState_preserves_obs (obs : VReg → Bool) (arm : List IrInstr)
    (st : MachState) (hdisj : arm.all (fun ins => !obs ins.dst) = true)
    (r : VReg) (hr : obs r = true) :
    (evalPureArmState arm st).regs r = st.regs r := by
  apply evalPureArmState_preserves_reg
  unfold armNotWrites
  simp only [List.all_eq_true, decide_eq_true_eq] at hdisj ⊢
  intro ins hins heq
  subst heq
  have h1 := hdisj ins hins
  simp [hr] at h1

/-- Helper: if `arm` reads only `obs`-registers (or its own prior writes — here
    each instruction's active inputs are in `obs` or written earlier; in fact,
    when every read of `arm` is in `obs`, `ObsAgree obs s1 s2` implies `arm`
    reads agree on `s1` and `s2`). -/
theorem instrReads_cases (ins : IrInstr) (r : VReg) (hr : instrReads ins r = true) :
    r = ins.a0 ∨ r = ins.a1 ∨ r = ins.a2 := by
  unfold instrReads at hr
  cases hop : ins.op <;> simp [hop] at hr
  all_goals
    first
    | exact Or.inl hr.symm
    | (rcases hr with h | h; exact Or.inl h.symm; exact Or.inr (Or.inl h.symm))
    | (rcases hr with (h | h) | h; exact Or.inl h.symm; exact Or.inr (Or.inl h.symm); exact Or.inr (Or.inr h.symm))

theorem stageReadsInObs_arm_reads_agree (obs : VReg → Bool) (arm : List IrInstr)
    (s1 s2 : MachState)
    (hobs : ObsAgree obs s1 s2)
    (hall : arm.all (fun ins =>
      (!instrReads ins ins.a0 || obs ins.a0) &&
      (!instrReads ins ins.a1 || obs ins.a1) &&
      (!instrReads ins ins.a2 || obs ins.a2)) = true) :
    ∀ ins ∈ arm, ∀ r, instrReads ins r = true → s1.regs r = s2.regs r := by
  intro ins hins r hr
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hall
  rcases hall ins hins with ⟨⟨h0, h1⟩, h2⟩
  rcases instrReads_cases ins r hr with rfl | rfl | rfl
  · rcases h0 with hnr | ho
    · simp [hr] at hnr
    · exact hobs.1 _ ho
  · rcases h1 with hnr | ho
    · simp [hr] at hnr
    · exact hobs.1 _ ho
  · rcases h2 with hnr | ho
    · simp [hr] at hnr
    · exact hobs.1 _ ho

/-- Single-stage observable equivalence: for any convertible stage whose
    scratch writes are disjoint from `obs` and whose reads are in `obs`,
    `evalDiamondBranched` on `s1` and `evalDiamondIfConverted` on `s2` (with
    `ObsAgree obs s1 s2`) both succeed and produce `ObsAgree obs`-equivalent
    states! -/
theorem diamond_stage_obs_equiv (pol : CryptoPolicy) (obs : VReg → Bool)
    (site : DiamondSite) (s1 s2 : MachState)
    (hconv : diamondConvertible pol site = true)
    (hscratch : stageScratchDisjoint obs site = true)
    (hreads : stageReadsInObs obs site = true)
    (hobs : ObsAgree obs s1 s2) :
    ∃ f1 f2 tr1 tr2 k1 k2,
      evalDiamondBranched pol site s1 = .ok f1 tr1 k1 ∧
      evalDiamondIfConverted pol site s2 = .ok f2 tr2 k2 ∧
      ObsAgree obs f1 f2 := by
  unfold diamondConvertible armPureDoitOk raSafeDiamond at hconv
  simp only [Bool.and_eq_true] at hconv
  rcases hconv with ⟨⟨⟨_, hthenAll⟩, ⟨_, helseAll⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨htc, htex⟩, htey⟩, hdisj⟩, hec⟩, hetx⟩, hety⟩, hdxy⟩⟩
  unfold stageScratchDisjoint at hscratch
  simp only [Bool.and_eq_true] at hscratch
  rcases hscratch with ⟨htScratch, heScratch⟩
  unfold stageReadsInObs at hreads
  simp only [Bool.and_eq_true] at hreads
  rcases hreads with ⟨⟨⟨⟨⟨⟨hcondObs, htReads⟩, heReads⟩, htxObs⟩, hexObs⟩, htyObs⟩, heyObs⟩
  have htPure : site.thenArm.all (fun ins => isPureTrapFreeOp ins.op) = true := by
    simp only [List.all_eq_true] at hthenAll ⊢
    exact fun ins hins => instrPureDoitOk_implies_pure pol ins (hthenAll ins hins)
  have hePure : site.elseArm.all (fun ins => isPureTrapFreeOp ins.op) = true := by
    simp only [List.all_eq_true] at helseAll ⊢
    exact fun ins hins => instrPureDoitOk_implies_pure pol ins (helseAll ins hins)
  have ht1Exact := evalArm_pure_doit_exact pol site.thenArm s1 hthenAll
  have he1Exact := evalArm_pure_doit_exact pol site.elseArm s1 helseAll
  have ht2Exact := evalArm_pure_doit_exact pol site.thenArm s2 hthenAll
  let a1 := evalPureArmState site.thenArm s2
  have he2Exact := evalArm_pure_doit_exact pol site.elseArm a1 helseAll
  let a2 := evalPureArmState site.elseArm a1
  have hcondS : s1.regs site.cond = s2.regs site.cond := hobs.1 site.cond hcondObs
  have hcondA2 : a2.regs site.cond = s2.regs site.cond := by
    rw [evalPureArmState_preserves_reg site.elseArm a1 site.cond hec]
    exact evalPureArmState_preserves_reg site.thenArm s2 site.cond htc
  have hcondEq : evalDiamondCond site a2 = evalDiamondCond site s1 := by
    simp [evalDiamondCond, hcondA2, hcondS]
  have htReadsAgree : ∀ ins ∈ site.thenArm, ∀ r, instrReads ins r = true → s1.regs r = s2.regs r :=
    stageReadsInObs_arm_reads_agree obs site.thenArm s1 s2 hobs htReads
  have ha1Obs : ObsAgree obs s1 a1 := by
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [evalPureArmState_preserves_obs obs site.thenArm s2 htScratch r hr]
      exact hobs.1 r hr
    · simp only [a1, evalPureArmState_preserves_mem, hobs.2]
  have heReadsAgree : ∀ ins ∈ site.elseArm, ∀ r, instrReads ins r = true → s1.regs r = a1.regs r :=
    stageReadsInObs_arm_reads_agree obs site.elseArm s1 a1 ha1Obs heReads
  cases htaken : evalDiamondCond site s1 with
  | true =>
    have htaken2 : evalDiamondCond site a2 = true := hcondEq.trans htaken
    let stT := evalPureArmState site.thenArm s1
    have htxEq : stT.regs site.thenX = a2.regs site.thenX := by
      rw [evalPureArmState_preserves_reg site.elseArm a1 site.thenX hetx]
      rcases armNotWrites_or_any_writes site.thenArm site.thenX with hnw | haw
      · rw [hnw] at htxObs; simp at htxObs
        exact evalPureArmState_congr_on site.thenArm s1 s2 site.thenX htPure htReadsAgree (hobs.1 _ htxObs)
      · exact evalPureArmState_congr_written site.thenArm s1 s2 site.thenX htPure htReadsAgree haw
    have hbr : evalDiamondBranched pol site s1 =
        .ok (commitTargets site stT (stT.regs site.thenX) (stT.regs site.thenY))
            (.branchDir true :: pureArmTrace site.thenArm)
            (1 + site.thenArm.length + (if site.twoTargets then 2 else 1)) := by
      unfold evalDiamondBranched; rw [htaken]; simp [ht1Exact, stT]
    have hif : evalDiamondIfConverted pol site s2 =
        .ok (commitTargets site a2 (a2.regs site.thenX) (a2.regs site.thenY))
            (pureArmTrace site.thenArm ++ pureArmTrace site.elseArm ++
              (if site.twoTargets then [.constOp 10, .constOp 11, .constOp 11] else [.constOp 10, .constOp 11]))
            (site.thenArm.length + site.elseArm.length + (if site.twoTargets then 3 else 2)) := by
      unfold evalDiamondIfConverted; rw [ht2Exact]; dsimp only; rw [he2Exact]; dsimp only; rw [htaken2]; simp [a2]
    refine ⟨_, _, _, _, _, _, hbr, hif, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro r hr
        unfold commitTargets
        cases htwo : site.twoTargets
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hrx : r = site.dstX
          · subst hrx; simp [MachState.setReg, htxEq]
          · simp only [MachState.setReg, hrx, ↓reduceIte]
            rw [evalPureArmState_preserves_obs obs site.thenArm s1 htScratch r hr]
            rw [evalPureArmState_preserves_obs obs site.elseArm a1 heScratch r hr]
            exact ha1Obs.1 r hr
        · simp only [↓reduceIte]
          by_cases hry : r = site.dstY
          · subst hry
            simp only [htwo, Bool.not_true, Bool.false_or] at hety htyObs
            have htyEq : stT.regs site.thenY = a2.regs site.thenY := by
              rw [evalPureArmState_preserves_reg site.elseArm a1 site.thenY hety]
              rcases armNotWrites_or_any_writes site.thenArm site.thenY with hnw | haw
              · rw [hnw] at htyObs; simp at htyObs
                exact evalPureArmState_congr_on site.thenArm s1 s2 site.thenY htPure htReadsAgree (hobs.1 _ htyObs)
              · exact evalPureArmState_congr_written site.thenArm s1 s2 site.thenY htPure htReadsAgree haw
            simp [MachState.setReg, htyEq]
          · by_cases hrx : r = site.dstX
            · subst hrx; simp [MachState.setReg, hry, htxEq]
            · simp only [MachState.setReg, hry, hrx, ↓reduceIte]
              rw [evalPureArmState_preserves_obs obs site.thenArm s1 htScratch r hr]
              rw [evalPureArmState_preserves_obs obs site.elseArm a1 heScratch r hr]
              exact ha1Obs.1 r hr
      · unfold commitTargets
        cases site.twoTargets <;>
        · simp [MachState.setReg, stT, a2, a1, evalPureArmState_preserves_mem, hobs.2]
  | false =>
    have htaken2 : evalDiamondCond site a2 = false := hcondEq.trans htaken
    let stE := evalPureArmState site.elseArm s1
    have hexEq : stE.regs site.elseX = a2.regs site.elseX := by
      rcases armNotWrites_or_any_writes site.elseArm site.elseX with hnw | haw
      · rw [hnw] at hexObs; simp at hexObs
        exact evalPureArmState_congr_on site.elseArm s1 a1 site.elseX hePure heReadsAgree (ha1Obs.1 _ hexObs)
      · exact evalPureArmState_congr_written site.elseArm s1 a1 site.elseX hePure heReadsAgree haw
    have hbr : evalDiamondBranched pol site s1 =
        .ok (commitTargets site stE (stE.regs site.elseX) (stE.regs site.elseY))
            (.branchDir false :: pureArmTrace site.elseArm)
            (1 + site.elseArm.length + (if site.twoTargets then 2 else 1)) := by
      unfold evalDiamondBranched; rw [htaken]; simp [he1Exact, stE]
    have hif : evalDiamondIfConverted pol site s2 =
        .ok (commitTargets site a2 (a2.regs site.elseX) (a2.regs site.elseY))
            (pureArmTrace site.thenArm ++ pureArmTrace site.elseArm ++
              (if site.twoTargets then [.constOp 10, .constOp 11, .constOp 11] else [.constOp 10, .constOp 11]))
            (site.thenArm.length + site.elseArm.length + (if site.twoTargets then 3 else 2)) := by
      unfold evalDiamondIfConverted; rw [ht2Exact]; dsimp only; rw [he2Exact]; dsimp only; rw [htaken2]; simp [a2]
    refine ⟨_, _, _, _, _, _, hbr, hif, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro r hr
        unfold commitTargets
        cases htwo : site.twoTargets
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hrx : r = site.dstX
          · subst hrx; simp [MachState.setReg, hexEq]
          · simp only [MachState.setReg, hrx, ↓reduceIte]
            rw [evalPureArmState_preserves_obs obs site.elseArm s1 heScratch r hr]
            rw [evalPureArmState_preserves_obs obs site.elseArm a1 heScratch r hr]
            exact ha1Obs.1 r hr
        · simp only [↓reduceIte]
          by_cases hry : r = site.dstY
          · subst hry
            simp only [htwo, Bool.not_true, Bool.false_or] at heyObs
            have heyEq : stE.regs site.elseY = a2.regs site.elseY := by
              rcases armNotWrites_or_any_writes site.elseArm site.elseY with hnw | haw
              · rw [hnw] at heyObs; simp at heyObs
                exact evalPureArmState_congr_on site.elseArm s1 a1 site.elseY hePure heReadsAgree (ha1Obs.1 _ heyObs)
              · exact evalPureArmState_congr_written site.elseArm s1 a1 site.elseY hePure heReadsAgree haw
            simp [MachState.setReg, heyEq]
          · by_cases hrx : r = site.dstX
            · subst hrx; simp [MachState.setReg, hry, hexEq]
            · simp only [MachState.setReg, hry, hrx, ↓reduceIte]
              rw [evalPureArmState_preserves_obs obs site.elseArm s1 heScratch r hr]
              rw [evalPureArmState_preserves_obs obs site.elseArm a1 heScratch r hr]
              exact ha1Obs.1 r hr
      · unfold commitTargets
        cases site.twoTargets <;>
        · simp [MachState.setReg, stE, a2, a1, evalPureArmState_preserves_mem, hobs.2]

/-- Single-stage observable congruence for `evalDiamondIfConverted` vs itself. -/
theorem diamond_ifconv_obs_congr (pol : CryptoPolicy) (obs : VReg → Bool)
    (site : DiamondSite) (s1 s2 : MachState)
    (hconv : diamondConvertible pol site = true)
    (hscratch : stageScratchDisjoint obs site = true)
    (hreads : stageReadsInObs obs site = true)
    (hobs : ObsAgree obs s1 s2) :
    ∃ f1 f2 tr1 tr2 k1 k2,
      evalDiamondIfConverted pol site s1 = .ok f1 tr1 k1 ∧
      evalDiamondIfConverted pol site s2 = .ok f2 tr2 k2 ∧
      ObsAgree obs f1 f2 := by
  rcases diamond_stage_obs_equiv pol obs site s1 s1 hconv hscratch hreads (ObsAgree.refl obs s1) with
    ⟨b1, f1, _, tr1, _, k1, hb1, hf1, hbf1⟩
  rcases diamond_stage_obs_equiv pol obs site s1 s2 hconv hscratch hreads hobs with
    ⟨b1', f2, _, tr2, _, k2, hb1', hf2, hbf2⟩
  rw [hb1] at hb1'
  cases hb1'
  refine ⟨f1, f2, tr1, tr2, k1, k2, hf1, hf2, ?_⟩
  exact ⟨fun r hr => (hbf1.1 r hr).symm.trans (hbf2.1 r hr), hbf1.2.symm.trans hbf2.2⟩

/-- Admissibility of a `RareChain` for semantic equivalence: every stage is
    convertible, scratch-disjoint from `obs`, and reads only `obs`. -/
def chainWellFormed (pol : CryptoPolicy) (obs : VReg → Bool) (chain : List RareStage) : Bool :=
  chain.all (fun stg =>
    diamondConvertible pol stg.site &&
    stageScratchDisjoint obs stg.site &&
    stageReadsInObs obs stg.site)

/-- Chain-level semantic equivalence (`∀ chain : List RareStage`):
    executing `evalChainGuarded` (with `RareChains` suppression enabled or
    disabled) on any well-formed chain produces the EXACT same observable
    registers (`obs`) and memory state as `evalChainAllIfConverted`. -/
theorem rareChain_guarded_equiv_allIfConverted (pol : CryptoPolicy) (obs : VReg → Bool)
    (rareActive : Bool) (chain : List RareStage) (s1 s2 : MachState)
    (hwf : chainWellFormed pol obs chain = true)
    (hobs : ObsAgree obs s1 s2) :
    ∃ f1 f2 tr1 tr2 k1 k2,
      evalChainGuarded pol rareActive chain s1 = .ok f1 tr1 k1 ∧
      evalChainAllIfConverted pol chain s2 = .ok f2 tr2 k2 ∧
      ObsAgree obs f1 f2 := by
  induction chain generalizing s1 s2 with
  | nil =>
    exact ⟨s1, s2, [], [], 0, 0, rfl, rfl, hobs⟩
  | cons stg rest ih =>
    unfold chainWellFormed at hwf
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨⟨hconv, hscratch⟩, hreads⟩, hrest⟩
    have hstep : ∃ m1 m2 tr1 tr2 k1 k2,
        evalStageAction pol (decideIfConvertWithRareChains pol rareActive stg.site) stg.site s1 = .ok m1 tr1 k1 ∧
        evalDiamondIfConverted pol stg.site s2 = .ok m2 tr2 k2 ∧
        ObsAgree obs m1 m2 := by
      unfold decideIfConvertWithRareChains
      cases pol.requiresCt stg.site.cond
      · simp only [Bool.false_eq_true, ↓reduceIte, hconv, Bool.not_true]
        cases rareActive
        · simp only [Bool.false_eq_true, ↓reduceIte, evalStageAction]
          exact diamond_ifconv_obs_congr pol obs stg.site s1 s2 hconv hscratch hreads hobs
        · simp only [↓reduceIte, evalStageAction]
          exact diamond_stage_obs_equiv pol obs stg.site s1 s2 hconv hscratch hreads hobs
      · simp only [↓reduceIte, hconv, evalStageAction]
        exact diamond_ifconv_obs_congr pol obs stg.site s1 s2 hconv hscratch hreads hobs
    rcases hstep with ⟨m1, m2, tr1, tr2, k1, k2, hs1, hs2, hmobs⟩
    rcases ih m1 m2 hrest hmobs with ⟨f1, f2, tr1', tr2', k1', k2', hr1, hr2, hfobs⟩
    refine ⟨f1, f2, tr1 ++ tr1', tr2 ++ tr2', k1 + k1', k2 + k2', ?_, ?_, hfobs⟩
    · unfold evalChainGuarded; dsimp only; rw [hs1]; dsimp only; rw [hr1]
    · unfold evalChainAllIfConverted; rw [hs2]; dsimp only; rw [hr2]

/-- Deterministic trace and step count of an all-if-converted `@cryptosafe` chain. -/
def stageIfConvTrace (site : DiamondSite) : Trace :=
  pureArmTrace site.thenArm ++ pureArmTrace site.elseArm ++
    (if site.twoTargets then [.constOp 10, .constOp 11, .constOp 11]
     else [.constOp 10, .constOp 11])

def stageIfConvSteps (site : DiamondSite) : Nat :=
  site.thenArm.length + site.elseArm.length + (if site.twoTargets then 3 else 2)

def chainIfConvTrace : List RareStage → Trace
  | [] => []
  | stg :: rest => stageIfConvTrace stg.site ++ chainIfConvTrace rest

def chainIfConvSteps : List RareStage → Nat
  | [] => 0
  | stg :: rest => stageIfConvSteps stg.site + chainIfConvSteps rest

theorem stageIfConvTrace_branchFree (site : DiamondSite) :
    traceBranchFree (stageIfConvTrace site) := by
  unfold stageIfConvTrace
  apply traceBranchFree_append
  · apply traceBranchFree_append
    · exact pureArmTrace_branchFree site.thenArm
    · exact pureArmTrace_branchFree site.elseArm
  · cases site.twoTargets
    · intro ev hev b
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> intro h <;> cases h
    · intro ev hev b
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> intro h <;> cases h

theorem chainIfConvTrace_branchFree (chain : List RareStage) :
    traceBranchFree (chainIfConvTrace chain) := by
  induction chain with
  | nil => exact traceBranchFree_nil
  | cons stg rest ih =>
    exact traceBranchFree_append (stageIfConvTrace_branchFree stg.site) ih

theorem evalChainGuarded_cryptosafe_exact_trace (pol : CryptoPolicy) (rareActive : Bool)
    (chain : List RareStage) (st : MachState)
    (hcs : pol.cryptosafe = true)
    (hallConv : chain.all (fun stg => diamondConvertible pol stg.site) = true) :
    ∃ stF, evalChainGuarded pol rareActive chain st =
      .ok stF (chainIfConvTrace chain) (chainIfConvSteps chain) := by
  induction chain generalizing st with
  | nil =>
    exact ⟨st, by simp [evalChainGuarded, chainIfConvTrace, chainIfConvSteps]⟩
  | cons stg rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hallConv
    rcases hallConv with ⟨hconv, hrest⟩
    have hact := rareChains_cryptosafe_convertible_forces_ifconv pol rareActive stg.site hcs hconv
    unfold diamondConvertible armPureDoitOk at hconv
    simp only [Bool.and_eq_true] at hconv
    rcases hconv with ⟨⟨⟨_, hthenAll⟩, ⟨_, helseAll⟩⟩, _⟩
    unfold evalChainGuarded
    rw [hact]; dsimp only [evalStageAction]
    unfold evalDiamondIfConverted
    rw [evalArm_pure_doit_exact pol stg.site.thenArm st hthenAll]; dsimp only
    rw [evalArm_pure_doit_exact pol stg.site.elseArm _ helseAll]; dsimp only
    rcases ih _ hrest with ⟨stF, hF⟩
    rw [hF]
    exact ⟨stF, by simp [chainIfConvTrace, chainIfConvSteps, stageIfConvTrace, stageIfConvSteps]⟩

/-- Chain-level `@cryptosafe` DOIT Constant-Time Non-Interference & zero-branch
    theorem: even when `rareActive = true` (a skewed `RareChain`), `@cryptosafe`
    overrides `RareChains` suppression on every stage, guaranteeing identical
    leakage traces, identical step counts, and zero `branchDir` events across
    all `k` stages. -/
theorem rareChain_cryptosafe_doit_ct (pol : CryptoPolicy) (rareActive : Bool)
    (chain : List RareStage)
    (hcs : pol.cryptosafe = true)
    (hallConv : chain.all (fun stg => diamondConvertible pol stg.site) = true) :
    DoitConstantTime pol (evalChainGuarded pol rareActive chain) ∧
    (∀ st, traceBranchFree (evalChainGuarded pol rareActive chain st).traceOf) := by
  constructor
  · intro s1 s2 _
    rcases evalChainGuarded_cryptosafe_exact_trace pol rareActive chain s1 hcs hallConv with ⟨st1, h1⟩
    rcases evalChainGuarded_cryptosafe_exact_trace pol rareActive chain s2 hcs hallConv with ⟨st2, h2⟩
    rw [h1, h2]
    simp [ExecOutcome.traceOf, ExecOutcome.stepsOf, ExecOutcome.isTrap]
  · intro st
    rcases evalChainGuarded_cryptosafe_exact_trace pol rareActive chain st hcs hallConv with ⟨stF, hF⟩
    rw [hF]
    simp only [ExecOutcome.traceOf]
    exact chainIfConvTrace_branchFree chain

/-! ============================================================================
    Part 7: End-to-End FTLC + `RareChains` + `if_convert` Master Composition
    ============================================================================ -/

/-- Unified IR compilation unit processed by the FTLC de-if-conversion and
    `RareChains`-guarded `if_convert` backend pipeline. -/
inductive FtlcPipelineUnit where
  | loadedStep    (site : LoadedStepSite) : FtlcPipelineUnit
  | recurrentLoop (lp : RecurrentSelectLoop) (iters : Nat) : FtlcPipelineUnit
  | diamondChain  (chain : List RareStage) (threshold : Nat) : FtlcPipelineUnit
  deriving DecidableEq, Repr

/-- Unified guarded execution of an `FtlcPipelineUnit`. -/
def evalPipelineGuarded (pol : CryptoPolicy) (unit : FtlcPipelineUnit)
    (st : MachState) : ExecOutcome :=
  match unit with
  | .loadedStep site =>
    evalLoadedStepGuarded pol site st
  | .recurrentLoop lp iters =>
    evalRecurrentLoopGuarded pol lp iters st
  | .diamondChain chain threshold =>
    evalChainGuarded pol (isRareChain chain threshold) chain st

/-- Reference unoptimized branchless execution of an `FtlcPipelineUnit`. -/
def evalPipelineRef (pol : CryptoPolicy) (unit : FtlcPipelineUnit)
    (st : MachState) : ExecOutcome :=
  match unit with
  | .loadedStep site =>
    evalLoadedStepBranchless pol site st
  | .recurrentLoop lp iters =>
    evalRecurrentLoopBranchless pol lp iters st
  | .diamondChain chain _ =>
    evalChainAllIfConverted pol chain st

/-- `@cryptosafe` admissibility predicate for an `FtlcPipelineUnit`. -/
def unitAdmissibleCryptoSafe (pol : CryptoPolicy) : FtlcPipelineUnit → Prop
  | .loadedStep site =>
    pol.vregLabel site.addrReg = .pub ∧
    armPureDoitOk pol site.postOps = true ∧
    (∀ s : MachState, s.memSec (s.regs site.addrReg) = .pub)
  | .recurrentLoop lp _ =>
    armPureDoitOk pol lp.condOps = true ∧
    armPureDoitOk pol lp.stepOps = true
  | .diamondChain chain _ =>
    chain.all (fun stg => diamondConvertible pol stg.site) = true

/-- **Master Theorem 1 (`@cryptosafe` DOIT Constant-Time & Zero-Branch Soundness)**:
    For ANY admissible `FtlcPipelineUnit` under `pol.cryptosafe = true`:
    1. `evalPipelineGuarded pol unit` satisfies `DoitConstantTime` (bit-identical
       leakage traces, identical step counts, and identical trap status across
       all public-equivalent initial states `s1 ≈_pub s2`); and
    2. Every trace emitted by `evalPipelineGuarded pol unit` is strictly
       branch-free (`traceBranchFree`, containing ZERO `LeakEvent.branchDir`
       events), even on load-fed selects, loop-carried recurrent selects, and
       skewed `RareChains`. -/
theorem ftlc_pipeline_cryptosafe_doit_and_branchfree (pol : CryptoPolicy)
    (unit : FtlcPipelineUnit)
    (hcs : pol.cryptosafe = true)
    (hadm : unitAdmissibleCryptoSafe pol unit) :
    DoitConstantTime pol (evalPipelineGuarded pol unit) ∧
    (∀ st, traceBranchFree (evalPipelineGuarded pol unit st).traceOf) := by
  cases unit with
  | loadedStep site =>
    rcases hadm with ⟨haddrPub, hpure, hmemPub⟩
    exact branchLoadedSteps_cryptosafe_doit_ct pol site hcs haddrPub hpure hmemPub
  | recurrentLoop lp iters =>
    rcases hadm with ⟨hcondOk, hstepOk⟩
    exact branchRecurrentSelects_cryptosafe_doit_ct pol lp iters hcs hcondOk hstepOk
  | diamondChain chain threshold =>
    exact rareChain_cryptosafe_doit_ct pol (isRareChain chain threshold) chain hcs hadm

/-- **Master Theorem 2 (Public Semantic Equivalence Across All FTLC Passes)**:
    For any public unit:
    - `loadedStep`: when accepted by `ftlcBranchLoadedSteps` on valid memory,
      guarded and reference executions produce identical `dst` and `mem`.
    - `recurrentLoop`: when accepted by `ftlcBranchRecurrentSelects`, guarded
      and reference executions produce identical `accReg`, `idxReg`, and `mem`
      for ANY iteration count `iters`.
    - `diamondChain`: when well-formed for `obs`, guarded (`RareChains`-gated)
      and all-if-converted executions produce identical `obs` registers and `mem`. -/
theorem ftlc_pipeline_public_semantic_equiv (pol : CryptoPolicy) (obs : VReg → Bool)
    (st : MachState) :
    (∀ site v, ftlcBranchLoadedSteps pol site = .convertedBranched →
      st.mem (st.regs site.addrReg) = some v →
      (evalPipelineGuarded pol (.loadedStep site) st).regVal site.dst =
        (evalPipelineRef pol (.loadedStep site) st).regVal site.dst ∧
      (evalPipelineGuarded pol (.loadedStep site) st).memVal =
        (evalPipelineRef pol (.loadedStep site) st).memVal) ∧
    (∀ lp iters, ftlcBranchRecurrentSelects pol lp = .convertedBranched →
      (evalPipelineGuarded pol (.recurrentLoop lp iters) st).regVal lp.accReg =
        (evalPipelineRef pol (.recurrentLoop lp iters) st).regVal lp.accReg ∧
      (evalPipelineGuarded pol (.recurrentLoop lp iters) st).regVal lp.idxReg =
        (evalPipelineRef pol (.recurrentLoop lp iters) st).regVal lp.idxReg ∧
      (evalPipelineGuarded pol (.recurrentLoop lp iters) st).memVal =
        (evalPipelineRef pol (.recurrentLoop lp iters) st).memVal) ∧
    (∀ chain threshold, chainWellFormed pol obs chain = true →
      ∃ f1 f2 tr1 tr2 k1 k2,
        evalPipelineGuarded pol (.diamondChain chain threshold) st = .ok f1 tr1 k1 ∧
        evalPipelineRef pol (.diamondChain chain threshold) st = .ok f2 tr2 k2 ∧
        ObsAgree obs f1 f2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro site v hacc hmem
    unfold evalPipelineGuarded evalPipelineRef evalLoadedStepGuarded
    dsimp only
    rw [hacc]
    exact branchLoadedSteps_public_value_equiv pol site st v hacc hmem
  · intro lp iters hacc
    unfold evalPipelineGuarded evalPipelineRef evalRecurrentLoopGuarded
    dsimp only
    rw [hacc]
    exact branchRecurrentSelects_public_loop_equiv pol lp iters st hacc
  · intro chain threshold hwf
    unfold evalPipelineGuarded evalPipelineRef
    exact rareChain_guarded_equiv_allIfConverted pol obs (isRareChain chain threshold)
      chain st st hwf (ObsAgree.refl obs st)

/-! ============================================================================
    Part 8: Concrete Counterexample Refutation Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper state constructor for concrete counterexamples & witnesses. -/
def mkState (r0 r1 r2 r3 r4 : Word) (m : Mem) : MachState :=
  { regs := fun v =>
      match v with
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | _ => 0#64
    mem := m
    memSec := fun _ => .pub }

/-- Concrete `@cryptosafe` policy where vreg `0` is `#secret` (condition),
    vregs `1..4` are `.pub`, and all other vregs are unannotated (`none`). -/
def polCryptoSafeSec0 : CryptoPolicy :=
  { cryptosafe := true
    taint := fun v =>
      match v with
      | 0 => some .secret
      | 1 => some .pub
      | 2 => some .pub
      | 3 => some .pub
      | 4 => some .pub
      | _ => none }

/-- Concrete non-`@cryptosafe` policy where vreg `0` is `#secret` and `1..4` are `.pub`. -/
def polNonCsSec0 : CryptoPolicy :=
  { cryptosafe := false
    taint := polCryptoSafeSec0.taint }

/-- Concrete non-`@cryptosafe` policy where vregs `0..6` are all `.pub`. -/
def polAllPub : CryptoPolicy :=
  { cryptosafe := false
    taint := fun v => if v ≤ 6 then some .pub else none }

/-- Concrete loaded-step site: `r3 = if r0 != 0 then (load(r1) + 1) else r2`. -/
def sampleLoadedSite : LoadedStepSite :=
  { cond        := 0
    cc          := .ne
    addrReg     := 1
    loadDst     := 4
    postOps     := [{ dst := 4, op := .add, a0 := 4, a1 := 2 }]
    loadedOut   := 4
    fallback    := 2
    dst         := 3
    loadLatency := 8 }

/-- Two `LowEquiv` states differing ONLY in secret vreg `0` (`0#64` vs `1#64`). -/
def secState0 : MachState :=
  mkState 0#64 100#64 7#64 0#64 0#64 (fun a => if a = 100#64 then some 42#64 else none)

def secState1 : MachState :=
  mkState 1#64 100#64 7#64 0#64 0#64 (fun a => if a = 100#64 then some 42#64 else none)

theorem secStates_lowEquiv_cs : LowEquiv polCryptoSafeSec0 secState0 secState1 := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  intro v hv
  unfold CryptoPolicy.vregLabel polCryptoSafeSec0 lookupTaint at hv
  match v with
  | 0 => simp at hv
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => simp at hv

theorem secStates_lowEquiv_nonCs : LowEquiv polNonCsSec0 secState0 secState1 := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  intro v hv
  unfold CryptoPolicy.vregLabel polNonCsSec0 polCryptoSafeSec0 lookupTaint at hv
  match v with
  | 0 => simp at hv
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => simp at hv

/-- Buggy `branch_loaded_steps` that forgets the `@cryptosafe` & `#secret` checks. -/
def buggyLoadedStepsNoBarrier (pol : CryptoPolicy) (site : LoadedStepSite)
    (st : MachState) : ExecOutcome :=
  evalLoadedStepBranched pol site st

/-- **Refutation 1 (Missing `@cryptosafe` Barrier in `branch_loaded_steps`)**:
    Running `branch_loaded_steps` without the `@cryptosafe` barrier VIOLATES
    `DoitConstantTime` — secret condition `r0 = 0` vs `r0 = 1` produces
    distinct leakage traces (`[branchDir false]` vs `[branchDir true, memAccess 100, constOp 2]`)
    and distinct step counts (`2 ≠ 7`). -/
theorem refute_buggy_loaded_steps_no_cryptosafe_barrier :
    ¬ DoitConstantTime polCryptoSafeSec0
        (buggyLoadedStepsNoBarrier polCryptoSafeSec0 sampleLoadedSite) := by
  intro hct
  have h := hct secState0 secState1 secStates_lowEquiv_cs
  have hne : (buggyLoadedStepsNoBarrier polCryptoSafeSec0 sampleLoadedSite secState0).stepsOf ≠
             (buggyLoadedStepsNoBarrier polCryptoSafeSec0 sampleLoadedSite secState1).stepsOf := by
    decide
  exact hne h.2.1

/-- **Refutation 2 (Missing `#secret` Taint Check when `cryptosafe = false`)**:
    Even when `pol.cryptosafe = false`, omitting the `#secret` condition check
    in `branch_loaded_steps` breaks `DoitConstantTime` on `#secret` vreg `0`! -/
theorem refute_buggy_loaded_steps_no_secret_taint_check :
    ¬ DoitConstantTime polNonCsSec0
        (buggyLoadedStepsNoBarrier polNonCsSec0 sampleLoadedSite) := by
  intro hct
  have h := hct secState0 secState1 secStates_lowEquiv_nonCs
  have hne : (buggyLoadedStepsNoBarrier polNonCsSec0 sampleLoadedSite secState0).stepsOf ≠
             (buggyLoadedStepsNoBarrier polNonCsSec0 sampleLoadedSite secState1).stepsOf := by
    decide
  exact hne h.2.1

/-- Concrete recurrent-select loop: `if r0 != 0 then r2 := r2 + 1 else r2`. -/
def sampleRecurrentLoop : RecurrentSelectLoop :=
  { condOps       := []
    condReg       := 0
    cc            := .ne
    stepOps       := [{ dst := 4, op := .add, a0 := 2, a1 := 3 }]
    candReg       := 4
    accReg        := 2
    idxReg        := 1
    isLoopCarried := true }

/-- **Refutation 3 (Missing `@cryptosafe` Barrier in `branch_recurrent_selects`)**:
    Turning a `@cryptosafe` recurrent select into a branch breaks
    `DoitConstantTime` on a 2-iteration loop (`stepsOf` differs: `4 ≠ 8`). -/
theorem refute_buggy_recurrent_selects_no_cryptosafe_barrier :
    ¬ DoitConstantTime polCryptoSafeSec0
        (evalRecurrentLoopBranched polCryptoSafeSec0 sampleRecurrentLoop 2) := by
  intro hct
  have h := hct secState0 secState1 secStates_lowEquiv_cs
  have hne : (evalRecurrentLoopBranched polCryptoSafeSec0 sampleRecurrentLoop 2 secState0).stepsOf ≠
             (evalRecurrentLoopBranched polCryptoSafeSec0 sampleRecurrentLoop 2 secState1).stepsOf := by
    decide
  exact hne h.2.1

/-- Concrete convertible diamond conditioned on vreg `0` (`#secret` under `polCryptoSafeSec0`). -/
def sampleSecretDiamond : DiamondSite :=
  { cond       := 0
    cc         := .ne
    thenArm    := [{ dst := 4, op := .add, a0 := 1, a1 := 2 }]
    elseArm    := []
    twoTargets := false
    dstX       := 3
    thenX      := 4
    elseX      := 2 }

/-- Buggy `RareChains` decision that checks `rareActive` BEFORE `requiresCt`,
    erroneously suppressing `if_convert` on a `@cryptosafe` rare diamond. -/
def buggyDecideRareChainsFirst (pol : CryptoPolicy) (rareActive : Bool)
    (site : DiamondSite) : IfConvAction :=
  if rareActive then .keepBranchedRare
  else if diamondConvertible pol site then .doIfConvert
  else .failClosedCtError

/-- **Refutation 4 (Buggy `RareChains` Suppressing `@cryptosafe` `if_convert`)**:
    Checking `rareActive` before `@cryptosafe` suppresses `if_convert`, leaving a
    data-dependent branch on `#secret` vreg `0` and breaking `DoitConstantTime`. -/
theorem refute_buggy_rare_chains_suppressing_cryptosafe :
    ¬ DoitConstantTime polCryptoSafeSec0
        (evalStageAction polCryptoSafeSec0
          (buggyDecideRareChainsFirst polCryptoSafeSec0 true sampleSecretDiamond)
          sampleSecretDiamond) := by
  intro hct
  have h := hct secState0 secState1 secStates_lowEquiv_cs
  have hne : (evalStageAction polCryptoSafeSec0
                (buggyDecideRareChainsFirst polCryptoSafeSec0 true sampleSecretDiamond)
                sampleSecretDiamond secState0).stepsOf ≠
             (evalStageAction polCryptoSafeSec0
                (buggyDecideRareChainsFirst polCryptoSafeSec0 true sampleSecretDiamond)
                sampleSecretDiamond secState1).stepsOf := by
    decide
  exact hne h.2.1

/-- Buggy fail-open taint lookup: treats unannotated `none` as `.pub` instead of `.secret`. -/
def buggyLookupTaintFailOpen (tm : TaintMap) (v : VReg) : SecLabel :=
  match tm v with
  | some lbl => lbl
  | none     => .pub

/-- Buggy `branch_loaded_steps` using fail-open taint lookup. -/
def buggyLoadedStepsFailOpen (pol : CryptoPolicy) (site : LoadedStepSite) : DeIfConvDecision :=
  if pol.cryptosafe then .rejected .cryptoSafeBarrier
  else if buggyLookupTaintFailOpen pol.taint site.cond != .pub then .rejected .secretCondition
  else .convertedBranched

/-- Site conditioned on unannotated vreg `9` (`polNonCsSec0.taint 9 = none`). -/
def unannotatedCondSite : LoadedStepSite :=
  { sampleLoadedSite with cond := 9 }

/-- **Refutation 5 (Fail-Open Taint Default Leaks Unannotated Secret)**:
    With `polNonCsSec0.taint 9 = none`, fail-open `buggyLoadedStepsFailOpen`
    erroneously returns `.convertedBranched`, whereas fail-closed
    `ftlcBranchLoadedSteps` rejects it with `.rejected .secretCondition`! -/
theorem refute_buggy_fail_open_taint_lookup :
    buggyLoadedStepsFailOpen polNonCsSec0 unannotatedCondSite = .convertedBranched ∧
    ftlcBranchLoadedSteps polNonCsSec0 unannotatedCondSite = .rejected .secretCondition := by
  decide

/-- Site where `loadDst = fallback` (`2 = 2`), violating anti-clobber! -/
def clobberingLoadedSite : LoadedStepSite :=
  { sampleLoadedSite with loadDst := 2, postOps := [], loadedOut := 2 }

/-- **Refutation 6 (Missing Anti-Clobber in `branch_loaded_steps` Breaks Public Soundness)**:
    When `loadDst = fallback = 2` and `cond = 0` (untaken), branchless execution
    clobbers `fallback` (`7#64`) with loaded `42#64`, producing `42#64` instead
    of `7#64` (`evalLoadedStepBranched ≠ evalLoadedStepBranchless`), while
    `ftlcBranchLoadedSteps` rejects it with `.rejected .clobbersCondOrFallback`. -/
theorem refute_buggy_loaded_steps_clobber_fallback :
    (evalLoadedStepBranched polAllPub clobberingLoadedSite secState0).regVal 3 = some 7#64 ∧
    (evalLoadedStepBranchless polAllPub clobberingLoadedSite secState0).regVal 3 = some 42#64 ∧
    ftlcBranchLoadedSteps polAllPub clobberingLoadedSite = .rejected .clobbersCondOrFallback := by
  decide

/-- Recurrent loop where `stepOps` clobbers `condReg` (`0`) before selection! -/
def clobberingRecurrentLoop : RecurrentSelectLoop :=
  { condOps       := []
    condReg       := 0
    cc            := .ne
    stepOps       := [{ dst := 0, op := .constI64, a0 := 0, a1 := 0, imm := 0#64 },
                      { dst := 4, op := .constI64, a0 := 0, a1 := 0, imm := 99#64 }]
    candReg       := 4
    accReg        := 2
    idxReg        := 1
    isLoopCarried := true }

/-- **Refutation 7 (Missing Anti-Clobber in `branch_recurrent_selects` Breaks Public Soundness)**:
    When `stepOps` clobbers `condReg = 0` to `0#64` on `secState1` (where `r0 = 1#64`),
    the branched loop takes the branch (`acc = 99#64`) while the branchless loop
    evaluates `condReg` AFTER `stepOps` and sees `0#64` (`acc = 7#64`).
    `ftlcBranchRecurrentSelects` rejects it with `.rejected .clobbersCondOrFallback`. -/
theorem refute_buggy_recurrent_selects_clobber_cond :
    (evalRecurrentLoopBranched polAllPub clobberingRecurrentLoop 1 secState1).regVal 2 = some 99#64 ∧
    (evalRecurrentLoopBranchless polAllPub clobberingRecurrentLoop 1 secState1).regVal 2 = some 7#64 ∧
    ftlcBranchRecurrentSelects polAllPub clobberingRecurrentLoop = .rejected .clobbersCondOrFallback := by
  decide

/-- Diamond with a `#secret`-amount shift (`shl r1, r0` where `r0` is `#secret`)
    inside `thenArm`, violating `doit_ok` (`if_convert.zed:113-115`). -/
def secretShiftDiamond : DiamondSite :=
  { cond       := 1
    cc         := .ne
    thenArm    := [{ dst := 4, op := .shl, a0 := 2, a1 := 0 }]
    elseArm    := []
    twoTargets := false
    dstX       := 3
    thenX      := 4
    elseX      := 2 }

/-- **Refutation 8 (Missing `doit_ok` Secret-Shift Guard Breaks `@cryptosafe` DOIT)**:
    If `if_convert` omits the `doit_ok` shift guard (`if_convert.zed:113-115`),
    `evalDiamondIfConverted` emits `varTimeShift 0#64` on `secState0` vs
    `varTimeShift 1#64` on `secState1`, breaking `DoitConstantTime`. Our sound
    `decideIfConvertWithRareChains` rejects it fail-closed with `.failClosedCtError`. -/
theorem refute_buggy_cryptosafe_secret_shift_breaks_doit :
    ¬ DoitConstantTime polCryptoSafeSec0
        (evalDiamondIfConverted polCryptoSafeSec0 secretShiftDiamond) ∧
    decideIfConvertWithRareChains polCryptoSafeSec0 false secretShiftDiamond = .failClosedCtError := by
  constructor
  · intro hct
    have h := hct secState0 secState1 secStates_lowEquiv_cs
    have hne : (evalDiamondIfConverted polCryptoSafeSec0 secretShiftDiamond secState0).traceOf ≠
               (evalDiamondIfConverted polCryptoSafeSec0 secretShiftDiamond secState1).traceOf := by
      decide
    exact hne h.1
  · decide

/-- **Refutation 9 (Missing `invertCC` on 1-Arm Else-Only `if_convert`)**:
    For an else-only 1-arm branch `if (r0 != 0) {} else { r3 = r1 }`, converting
    the else arm into the `then` slot requires inverting `CC.ne` to `CC.e`
    (`bitXor(cc, 1)` in `if_convert.zed:344`). Omitting `invertCC` computes the
    wrong result (`7#64` instead of `100#64` when `r0 = 0`). -/
theorem refute_buggy_1arm_else_missing_invertCC :
    let origElseArm : DiamondSite :=
      { cond := 0, cc := .ne, thenArm := [], elseArm := [],
        twoTargets := false, dstX := 3, thenX := 2, elseX := 1 }
    let buggyNoInvert : DiamondSite :=
      { cond := 0, cc := .ne, thenArm := [], elseArm := [],
        twoTargets := false, dstX := 3, thenX := 1, elseX := 2 }
    let fixedInvert : DiamondSite :=
      { cond := 0, cc := invertCC .ne, thenArm := [], elseArm := [],
        twoTargets := false, dstX := 3, thenX := 1, elseX := 2 }
    (evalDiamondBranched polAllPub origElseArm secState0).regVal 3 = some 100#64 ∧
    (evalDiamondIfConverted polAllPub buggyNoInvert secState0).regVal 3 = some 7#64 ∧
    (evalDiamondIfConverted polAllPub fixedInvert secState0).regVal 3 = some 100#64 := by
  decide

/-- **Refutation 10 (Branchless Speculative Load Traps on Public Guarded Null Check)**:
    When `cond = 0` and `addrReg = 0` (unmapped null pointer), branchless
    speculative load traps (`isTrap = true`), whereas `branch_loaded_steps`
    succeeds cleanly with `fallback = 7#64`. -/
theorem refute_branchless_speculative_load_traps_on_null :
    let nullState := mkState 0#64 0#64 7#64 0#64 0#64 (fun _ => none)
    (evalLoadedStepBranchless polAllPub sampleLoadedSite nullState).isTrap = true ∧
    (evalLoadedStepBranched polAllPub sampleLoadedSite nullState).isTrap = false ∧
    (evalLoadedStepBranched polAllPub sampleLoadedSite nullState).regVal 3 = some 7#64 := by
  decide

/-! ============================================================================
    Part 9: Kernel-Checked Executable Positive Witnesses
    ============================================================================ -/

/-- Witness 1: Public `branch_loaded_steps` is accepted, matches branchless
    value on both `cond = 0` and `cond = 1`, and uses fewer steps on `cond = 0`. -/
theorem witness_public_loaded_steps_accepted_and_equiv :
    ftlcBranchLoadedSteps polAllPub sampleLoadedSite = .convertedBranched ∧
    (evalLoadedStepGuarded polAllPub sampleLoadedSite secState0).regVal 3 =
      (evalLoadedStepBranchless polAllPub sampleLoadedSite secState0).regVal 3 ∧
    (evalLoadedStepGuarded polAllPub sampleLoadedSite secState1).regVal 3 =
      (evalLoadedStepBranchless polAllPub sampleLoadedSite secState1).regVal 3 ∧
    (evalLoadedStepGuarded polAllPub sampleLoadedSite secState0).stepsOf <
      (evalLoadedStepBranchless polAllPub sampleLoadedSite secState0).stepsOf := by
  decide

/-- Witness 2: `@cryptosafe` `branch_loaded_steps` fails closed with
    `.cryptoSafeBarrier` and produces bit-identical traces & step counts on
    secret `cond = 0` vs `cond = 1`. -/
theorem witness_cryptosafe_loaded_steps_barrier_ct :
    ftlcBranchLoadedSteps polCryptoSafeSec0 sampleLoadedSite = .rejected .cryptoSafeBarrier ∧
    (evalLoadedStepGuarded polCryptoSafeSec0 sampleLoadedSite secState0).traceOf =
      (evalLoadedStepGuarded polCryptoSafeSec0 sampleLoadedSite secState1).traceOf ∧
    (evalLoadedStepGuarded polCryptoSafeSec0 sampleLoadedSite secState0).stepsOf =
      (evalLoadedStepGuarded polCryptoSafeSec0 sampleLoadedSite secState1).stepsOf := by
  decide

/-- Witness 3: Public 3-iteration `branch_recurrent_selects` is accepted and
    computes exact same `(accReg, idxReg)` as branchless loop. -/
theorem witness_public_recurrent_selects_3iters_equiv :
    let stInit := mkState 1#64 0#64 10#64 5#64 0#64 (fun _ => none)
    ftlcBranchRecurrentSelects polAllPub sampleRecurrentLoop = .convertedBranched ∧
    (evalRecurrentLoopGuarded polAllPub sampleRecurrentLoop 3 stInit).regVal 2 = some 25#64 ∧
    (evalRecurrentLoopBranchless polAllPub sampleRecurrentLoop 3 stInit).regVal 2 = some 25#64 ∧
    (evalRecurrentLoopGuarded polAllPub sampleRecurrentLoop 3 stInit).regVal 1 = some 3#64 := by
  decide

/-- Witness 4: `@cryptosafe` 3-iteration `branch_recurrent_selects` fails closed
    with `.cryptoSafeBarrier` and produces bit-identical traces & step counts
    on secret `cond = 0` vs `cond = 1`. -/
theorem witness_cryptosafe_recurrent_selects_barrier_ct :
    ftlcBranchRecurrentSelects polCryptoSafeSec0 sampleRecurrentLoop = .rejected .cryptoSafeBarrier ∧
    (evalRecurrentLoopGuarded polCryptoSafeSec0 sampleRecurrentLoop 3 secState0).traceOf =
      (evalRecurrentLoopGuarded polCryptoSafeSec0 sampleRecurrentLoop 3 secState1).traceOf ∧
    (evalRecurrentLoopGuarded polCryptoSafeSec0 sampleRecurrentLoop 3 secState0).stepsOf =
      (evalRecurrentLoopGuarded polCryptoSafeSec0 sampleRecurrentLoop 3 secState1).stepsOf := by
  decide

/-- Concrete 2-stage skewed `RareChain` (taken probabilities `10‰` and `980‰`). -/
def sampleRareChain : List RareStage :=
  [ { site := sampleSecretDiamond, takenPermille := 10 }
  , { site := { sampleSecretDiamond with dstX := 3, elseX := 3 }, takenPermille := 980 } ]

/-- Witness 5: Public `RareChains` activates (`isRareChain = true`), suppresses
    `if_convert` (`keepBranchedRare`), and produces exact same final `r3` as
    `evalChainAllIfConverted`. -/
theorem witness_public_rare_chain_suppressed_and_equiv :
    isRareChain sampleRareChain DEFAULT_RARE_THRESHOLD_PERMILLE = true ∧
    decideIfConvertWithRareChains polAllPub true sampleSecretDiamond = .keepBranchedRare ∧
    (evalChainGuarded polAllPub true sampleRareChain secState0).regVal 3 =
      (evalChainAllIfConverted polAllPub sampleRareChain secState0).regVal 3 ∧
    (evalChainGuarded polAllPub true sampleRareChain secState1).regVal 3 =
      (evalChainAllIfConverted polAllPub sampleRareChain secState1).regVal 3 := by
  decide

/-- Witness 6: `@cryptosafe` overrides `RareChains` suppression (`doIfConvert`)
    on `sampleRareChain` and produces bit-identical traces & step counts on
    secret `cond = 0` vs `cond = 1`. -/
theorem witness_cryptosafe_rare_chain_override_ct :
    decideIfConvertWithRareChains polCryptoSafeSec0 true sampleSecretDiamond = .doIfConvert ∧
    (evalChainGuarded polCryptoSafeSec0 true sampleRareChain secState0).traceOf =
      (evalChainGuarded polCryptoSafeSec0 true sampleRareChain secState1).traceOf ∧
    (evalChainGuarded polCryptoSafeSec0 true sampleRareChain secState0).stepsOf =
      (evalChainGuarded polCryptoSafeSec0 true sampleRareChain secState1).stepsOf := by
  decide

end ZedVerify.FtlcDeIfConvCryptoSafeSound
