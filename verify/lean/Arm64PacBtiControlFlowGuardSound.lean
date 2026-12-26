/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 PAC/BTI Control-Flow Integrity (`paciasp`/`autiasp`, `bti c`/`bti j`)
  & Strict 16-Byte `SP` Alignment Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/Arm64PacBtiControlFlowGuardSound.lean

  Pure Lean 4 core + `Init` (ZERO external imports), zero-trust
  (`--trust=0 -DwarningAsError=true`), kernel-checked formal proofs:
  0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `partial`,
  0 `unsafe`, 0 `opaque`, 0 `implemented_by`, 0 warnings.
-/

namespace ZedVerify.Arm64PacBtiControlFlowGuardSound

/-! ## Part 1: AArch64 Architectural HINT-Space Encodings (FEAT_PAuth & FEAT_BTI) -/

/-- Architectural ARMv8.3-A / ARMv8.5-A PAC & BTI HINT-space instructions. -/
inductive PacBtiHint where
  | paciasp
  | autiasp
  | btiNone
  | btiC
  | btiJ
  | btiJC
  deriving DecidableEq, Repr

/-- Exact 32-bit AArch64 HINT encoding: `0xD503201F | (CRm << 8) | (op2 << 5)`. -/
def encodePacBtiHint : PacBtiHint → UInt32
  | .paciasp => 0xD503233F -- HINT #25 (CRm = 3, op2 = 1)
  | .autiasp => 0xD50323BF -- HINT #29 (CRm = 3, op2 = 5)
  | .btiNone => 0xD503241F -- HINT #32 (CRm = 4, op2 = 0)
  | .btiC    => 0xD503245F -- HINT #34 (CRm = 4, op2 = 2)
  | .btiJ    => 0xD503249F -- HINT #36 (CRm = 4, op2 = 4)
  | .btiJC   => 0xD50324DF -- HINT #38 (CRm = 4, op2 = 6)

/-- Exact decoder for the 6 PAC/BTI HINT words. -/
def decodePacBtiHint (w : UInt32) : Option PacBtiHint :=
  if w == 0xD503233F then some .paciasp
  else if w == 0xD50323BF then some .autiasp
  else if w == 0xD503241F then some .btiNone
  else if w == 0xD503245F then some .btiC
  else if w == 0xD503249F then some .btiJ
  else if w == 0xD50324DF then some .btiJC
  else none

/-- ARMv8.0-A architectural HINT/NOP mask: `w &&& 0xFFFFF01F == 0xD503201F`.
    Any instruction matching this mask executes safely as a NOP on older CPUs
    that do not implement FEAT_PAuth or FEAT_BTI. -/
def isArmv8HintNopCompatible (w : UInt32) : Bool :=
  (w &&& 0xFFFFF01F) == 0xD503201F

theorem encode_decode_pac_bti_hint_roundtrip (h : PacBtiHint) :
    decodePacBtiHint (encodePacBtiHint h) = some h := by
  cases h <;> decide

theorem encode_pac_bti_hint_injective (h1 h2 : PacBtiHint)
    (heq : encodePacBtiHint h1 = encodePacBtiHint h2) : h1 = h2 := by
  have h1' := encode_decode_pac_bti_hint_roundtrip h1
  have h2' := encode_decode_pac_bti_hint_roundtrip h2
  rw [heq] at h1'
  rw [h1'] at h2'
  exact Option.some.inj h2'

theorem encode_pac_bti_hint_nop_compatible (h : PacBtiHint) :
    isArmv8HintNopCompatible (encodePacBtiHint h) = true := by
  cases h <;> decide

/-! ## Part 2: AArch64 Registers, Pointer Authentication Values, & BTI State -/

abbrev Gpr := Fin 31

def x0  : Gpr := ⟨0,  by omega⟩
def x16 : Gpr := ⟨16, by omega⟩
def x17 : Gpr := ⟨17, by omega⟩
def x29 : Gpr := ⟨29, by omega⟩
def x30 : Gpr := ⟨30, by omega⟩

/-- AAPCS64 callee-saved general-purpose registers `x19..x28`. -/
def isCalleeSavedGpr (r : Gpr) : Bool := 19 ≤ r.val && r.val ≤ 28

/-- Frame record registers `x29` (FP) and `x30` (LR). -/
def isFrameReg (r : Gpr) : Bool := r.val == 29 || r.val == 30

/-- Intra-procedure-call scratch registers `x16` (`ip0`) and `x17` (`ip1`).
    Per ARMv8.5-A FEAT_BTI, `BR x16` and `BR x17` set `PSTATE.BTYPE = 0b10`
    so PLT veneers can branch directly to `BTI c` function entries. -/
def isBtiCallCompatibleJumpReg (r : Gpr) : Bool := r.val == 16 || r.val == 17

/-- A 64-bit register/memory value modeling canonical address bits, optional
    Pointer Authentication Code (PAC) tag, and FEAT_PAuth error/poison status. -/
structure PtrVal where
  addr     : Nat
  pacTag   : Option Nat := none
  poisoned : Bool := false
  deriving DecidableEq, Repr

def PtrVal.canonical (a : Nat) : PtrVal :=
  { addr := a, pacTag := none, poisoned := false }

def PtrVal.isCanonical (v : PtrVal) : Prop :=
  v.pacTag = none ∧ v.poisoned = false

/-- Cryptographic PAC specification (parameterized, zero axioms). -/
structure PacSpec where
  key        : Nat
  computePac : Nat → Nat → Nat → Nat -- key -> addr -> sp_modifier -> tag
  fpac       : Bool                  -- true: FEAT_FPAC traps on AUTIASP; false: poisons LR for RET

/-- Collision resistance on distinct addresses for fixed key and SP modifier. -/
def PacSpec.AddrCollisionFree (spec : PacSpec) : Prop :=
  ∀ a1 a2 sp, a1 ≠ a2 → spec.computePac spec.key a1 sp ≠ spec.computePac spec.key a2 sp

/-- Modifier sensitivity on distinct SP values for fixed key and address. -/
def PacSpec.SpModifierSensitive (spec : PacSpec) : Prop :=
  ∀ a sp1 sp2, sp1 ≠ sp2 → spec.computePac spec.key a sp1 ≠ spec.computePac spec.key a sp2

/-- Joint collision resistance across `(addr, sp)` pairs. -/
def PacSpec.StrongBinding (spec : PacSpec) : Prop :=
  ∀ a1 sp1 a2 sp2, (a1 ≠ a2 ∨ sp1 ≠ sp2) →
    spec.computePac spec.key a1 sp1 ≠ spec.computePac spec.key a2 sp2

theorem PacSpec.strongBinding_implies_addrCollisionFree (spec : PacSpec)
    (h : spec.StrongBinding) : spec.AddrCollisionFree :=
  fun a1 a2 sp hne => h a1 sp a2 sp (Or.inl hne)

theorem PacSpec.strongBinding_implies_spModifierSensitive (spec : PacSpec)
    (h : spec.StrongBinding) : spec.SpModifierSensitive :=
  fun a sp1 sp2 hne => h a sp1 a sp2 (Or.inr hne)

/-- ARMv8.5-A 2-bit `PSTATE.BTYPE` architectural field. -/
inductive BType where
  | b00 -- No indirect branch check pending
  | b01 -- Indirect jump (`BR Xn`, `Xn ∉ {x16, x17}`): requires `BTI j` or `BTI jc`
  | b10 -- Indirect call (`BLR Xn`) or `BR x16`/`BR x17`: requires `BTI c` or `BTI jc` (or `PACIASP`)
  | b11 -- Reserved / strict dual landing pad: requires `BTI jc`
  deriving DecidableEq, Repr

/-- BTI landing pad target kinds. -/
inductive BtiKind where
  | c
  | j
  | jc
  deriving DecidableEq, Repr

/-- Hardware trap reasons modeled by the AArch64 execution engine. -/
inductive Trap where
  | btiFault       -- Branch Target Exception (EC = 0x0D)
  | pacAuthFault   -- FEAT_FPAC Pointer Authentication failure on AUTIASP
  | pacRetFault    -- Instruction Abort on RET with poisoned or signed (non-canonical) LR
  | spAlignFault   -- SP Alignment Fault (SCTLR_EL1.SA = 1, SP % 16 ≠ 0)
  | stackUnderflow -- Stack pointer subtraction underflow
  deriving DecidableEq, Repr

/-! ## Part 3: AArch64 Machine State & Instruction Set Semantics -/

structure MachineState where
  gpr   : Gpr → PtrVal
  sp    : Nat
  pc    : Nat
  btype : BType
  mem   : Nat → PtrVal

def writeGpr (s : MachineState) (r : Gpr) (v : PtrVal) : MachineState :=
  { s with gpr := fun r' => if r' = r then v else s.gpr r' }

def store64 (m : Nat → PtrVal) (addr : Nat) (val : PtrVal) : Nat → PtrVal :=
  fun a => if a = addr then val else m a

def storePair (m : Nat → PtrVal) (addr : Nat) (v1 v2 : PtrVal) : Nat → PtrVal :=
  store64 (store64 m addr v1) (addr + 8) v2

@[simp] theorem writeGpr_same (s : MachineState) (r : Gpr) (v : PtrVal) :
    (writeGpr s r v).gpr r = v := by simp [writeGpr]

theorem writeGpr_ne (s : MachineState) (r r' : Gpr) (v : PtrVal) (h : r' ≠ r) :
    (writeGpr s r v).gpr r' = s.gpr r' := by simp [writeGpr, h]

@[simp] theorem writeGpr_sp (s : MachineState) (r : Gpr) (v : PtrVal) :
    (writeGpr s r v).sp = s.sp := rfl

@[simp] theorem writeGpr_pc (s : MachineState) (r : Gpr) (v : PtrVal) :
    (writeGpr s r v).pc = s.pc := rfl

@[simp] theorem writeGpr_btype (s : MachineState) (r : Gpr) (v : PtrVal) :
    (writeGpr s r v).btype = s.btype := rfl

@[simp] theorem writeGpr_mem (s : MachineState) (r : Gpr) (v : PtrVal) :
    (writeGpr s r v).mem = s.mem := rfl

theorem store64_same (m : Nat → PtrVal) (a : Nat) (v : PtrVal) :
    store64 m a v a = v := by simp [store64]

theorem store64_ne (m : Nat → PtrVal) (a a' : Nat) (v : PtrVal) (h : a' ≠ a) :
    store64 m a v a' = m a' := by simp [store64, h]

theorem storePair_first (m : Nat → PtrVal) (a : Nat) (v1 v2 : PtrVal) :
    storePair m a v1 v2 a = v1 := by
  simp [storePair, store64]

theorem storePair_second (m : Nat → PtrVal) (a : Nat) (v1 v2 : PtrVal) :
    storePair m a v1 v2 (a + 8) = v2 := by
  simp [storePair, store64]

theorem storePair_outside (m : Nat → PtrVal) (a a' : Nat) (v1 v2 : PtrVal)
    (h1 : a' ≠ a) (h2 : a' ≠ a + 8) :
    storePair m a v1 v2 a' = m a' := by
  simp [storePair, store64, h1, h2]

/-- Core AArch64 control-flow, PAC/BTI, and stack-frame instruction set. -/
inductive Inst where
  | bti        (k : BtiKind)
  | paciasp
  | autiasp
  | subSp      (imm : Nat)
  | addSp      (imm : Nat)
  | stpSp      (r1 r2 : Gpr) (off : Nat)
  | ldpSp      (r1 r2 : Gpr) (off : Nat)
  | stpPre     (r1 r2 : Gpr) (imm : Nat)  -- STP r1, r2, [sp, #-imm]!
  | ldpPost    (r1 r2 : Gpr) (imm : Nat)  -- LDP r1, r2, [sp], #imm
  | movGpr     (dst src : Gpr)
  | movImm     (dst : Gpr) (imm : Nat)
  | bl         (target : Nat)
  | blr        (reg : Gpr)
  | br         (reg : Gpr)
  | ret
  | nop
  deriving DecidableEq, Repr

/-- Exact ARMv8.5-A FEAT_BTI landing-pad check against `PSTATE.BTYPE`.
    `paciaspAsBtiC` models `SCTLR_EL1.BT0 = 0` (architectural default where
    `PACIASP` is also a valid landing pad for `BTYPE = 0b10`). -/
def btiCheck (paciaspAsBtiC : Bool) (bt : BType) (inst : Inst) : Bool :=
  match bt with
  | .b00 => true
  | .b01 =>
      match inst with
      | .bti .j | .bti .jc => true
      | _ => false
  | .b10 =>
      match inst with
      | .bti .c | .bti .jc => true
      | .paciasp => paciaspAsBtiC
      | _ => false
  | .b11 =>
      match inst with
      | .bti .jc => true
      | _ => false

/-- Single-instruction small-step operational semantics returning either a
    hardware trap or the updated architectural `MachineState`. -/
def stepInst (spec : PacSpec) (paciaspAsBtiC : Bool) (inst : Inst)
    (s : MachineState) : Except Trap MachineState :=
  if !btiCheck paciaspAsBtiC s.btype inst then
    .error .btiFault
  else
    let sClr := { s with btype := .b00 }
    match inst with
    | .bti _ => .ok { sClr with pc := s.pc + 4 }
    | .nop   => .ok { sClr with pc := s.pc + 4 }
    | .paciasp =>
        let lr := sClr.gpr x30
        let signedLr : PtrVal :=
          if lr.pacTag.isNone && !lr.poisoned then
            { addr := lr.addr, pacTag := some (spec.computePac spec.key lr.addr sClr.sp), poisoned := false }
          else
            { lr with poisoned := true }
        .ok { writeGpr sClr x30 signedLr with pc := s.pc + 4 }
    | .autiasp =>
        let lr := sClr.gpr x30
        let expected := spec.computePac spec.key lr.addr sClr.sp
        if !lr.poisoned && lr.pacTag == some expected then
          .ok { writeGpr sClr x30 (PtrVal.canonical lr.addr) with pc := s.pc + 4 }
        else if spec.fpac then
          .error .pacAuthFault
        else
          .ok { writeGpr sClr x30 { lr with pacTag := none, poisoned := true } with pc := s.pc + 4 }
    | .subSp imm =>
        if sClr.sp < imm then .error .stackUnderflow
        else .ok { sClr with sp := sClr.sp - imm, pc := s.pc + 4 }
    | .addSp imm =>
        .ok { sClr with sp := sClr.sp + imm, pc := s.pc + 4 }
    | .stpSp r1 r2 off =>
        if sClr.sp % 16 != 0 then .error .spAlignFault
        else
          let m' := storePair sClr.mem (sClr.sp + off) (sClr.gpr r1) (sClr.gpr r2)
          .ok { sClr with mem := m', pc := s.pc + 4 }
    | .ldpSp r1 r2 off =>
        if sClr.sp % 16 != 0 then .error .spAlignFault
        else
          let v1 := sClr.mem (sClr.sp + off)
          let v2 := sClr.mem (sClr.sp + off + 8)
          .ok { writeGpr (writeGpr sClr r1 v1) r2 v2 with pc := s.pc + 4 }
    | .stpPre r1 r2 imm =>
        if sClr.sp < imm then .error .stackUnderflow
        else
          let sp' := sClr.sp - imm
          if sp' % 16 != 0 then .error .spAlignFault
          else
            let m' := storePair sClr.mem sp' (sClr.gpr r1) (sClr.gpr r2)
            .ok { sClr with sp := sp', mem := m', pc := s.pc + 4 }
    | .ldpPost r1 r2 imm =>
        if sClr.sp % 16 != 0 then .error .spAlignFault
        else
          let v1 := sClr.mem sClr.sp
          let v2 := sClr.mem (sClr.sp + 8)
          let sp' := sClr.sp + imm
          .ok { writeGpr (writeGpr sClr r1 v1) r2 v2 with sp := sp', pc := s.pc + 4 }
    | .movGpr dst src =>
        .ok { writeGpr sClr dst (sClr.gpr src) with pc := s.pc + 4 }
    | .movImm dst imm =>
        .ok { writeGpr sClr dst (PtrVal.canonical imm) with pc := s.pc + 4 }
    | .bl target =>
        if sClr.sp % 16 != 0 then .error .spAlignFault
        else
          let s1 := writeGpr sClr x30 (PtrVal.canonical (s.pc + 4))
          .ok { s1 with pc := target, btype := .b00 }
    | .blr reg =>
        if sClr.sp % 16 != 0 then .error .spAlignFault
        else
          let target := (sClr.gpr reg).addr
          let s1 := writeGpr sClr x30 (PtrVal.canonical (s.pc + 4))
          .ok { s1 with pc := target, btype := .b10 }
    | .br reg =>
        let target := (sClr.gpr reg).addr
        let nextBt := if isBtiCallCompatibleJumpReg reg then BType.b10 else BType.b01
        .ok { sClr with pc := target, btype := nextBt }
    | .ret =>
        if sClr.sp % 16 != 0 then .error .spAlignFault
        else
          let lr := sClr.gpr x30
          if lr.poisoned || lr.pacTag.isSome then
            .error .pacRetFault
          else
            .ok { sClr with pc := lr.addr, btype := .b00 }

/-- Execute a finite instruction sequence in small-step order, stopping on the first trap. -/
def execSeq (spec : PacSpec) (paciaspAsBtiC : Bool) :
    List Inst → MachineState → Except Trap MachineState
  | [], s => .ok s
  | i :: is, s =>
      match stepInst spec paciaspAsBtiC i s with
      | .error t => .error t
      | .ok s'   => execSeq spec paciaspAsBtiC is s'

theorem execSeq_nil (spec : PacSpec) (p : Bool) (s : MachineState) :
    execSeq spec p [] s = .ok s := rfl

theorem execSeq_cons_ok (spec : PacSpec) (p : Bool) (i : Inst) (is : List Inst)
    (s s' : MachineState) (h : stepInst spec p i s = .ok s') :
    execSeq spec p (i :: is) s = execSeq spec p is s' := by
  simp [execSeq, h]

theorem execSeq_append_ok (spec : PacSpec) (p : Bool) (xs ys : List Inst)
    (s s1 : MachineState) (hx : execSeq spec p xs s = .ok s1) :
    execSeq spec p (xs ++ ys) s = execSeq spec p ys s1 := by
  induction xs generalizing s with
  | nil =>
      simp [execSeq] at hx ⊢
      rw [hx]
  | cons i is ih =>
      simp only [List.cons_append, execSeq] at hx ⊢
      cases hs : stepInst spec p i s with
      | error t => rw [hs] at hx; cases hx
      | ok s' =>
          rw [hs] at hx
          exact ih s' hx

/-! ## Part 4: 16-Byte SP Alignment Arithmetic & Inductive Invariant -/

/-- Round any non-negative byte size up to the nearest multiple of 16. -/
def alignUp16 (n : Nat) : Nat := ((n + 15) / 16) * 16

theorem alignUp16_mod16 (n : Nat) : alignUp16 n % 16 = 0 := by
  unfold alignUp16
  omega

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16
  omega

theorem alignUp16_lt_add16 (n : Nat) : alignUp16 n < n + 16 := by
  unfold alignUp16
  omega

theorem alignUp16_idempotent (n : Nat) : alignUp16 (alignUp16 n) = alignUp16 n := by
  unfold alignUp16
  omega

/-- Predicate characterizing instructions that preserve 16-byte SP alignment
    whenever executed from a 16-byte aligned state. -/
def SpAlignedInst : Inst → Prop
  | .subSp imm       => imm % 16 = 0
  | .addSp imm       => imm % 16 = 0
  | .stpPre _ _ imm  => imm % 16 = 0
  | .ldpPost _ _ imm => imm % 16 = 0
  | _                => True

theorem stepInst_preserves_sp_align16 (spec : PacSpec) (p : Bool) (inst : Inst)
    (s s' : MachineState)
    (hinst : SpAlignedInst inst)
    (halign : s.sp % 16 = 0)
    (hstep : stepInst spec p inst s = .ok s') :
    s'.sp % 16 = 0 := by
  cases inst with
  | bti k =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact halign
  | nop =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact halign
  | paciasp =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact halign
  | autiasp =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep; exact halign
        · split at hstep
          · cases hstep
          · cases hstep; exact halign
  | subSp imm =>
      simp only [SpAlignedInst] at hinst
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; simp only []; omega
  | addSp imm =>
      simp only [SpAlignedInst] at hinst
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; simp only []; omega
  | stpSp r1 r2 off =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; exact halign
  | ldpSp r1 r2 off =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; exact halign
  | stpPre r1 r2 imm =>
      simp only [SpAlignedInst] at hinst
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; simp only []; omega
  | ldpPost r1 r2 imm =>
      simp only [SpAlignedInst] at hinst
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; simp only []; omega
  | movGpr dst src =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact halign
  | movImm dst imm =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact halign
  | bl target =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; exact halign
  | blr reg =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · cases hstep; exact halign
  | br reg =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact halign
  | ret =>
      simp only [stepInst] at hstep
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · cases hstep; exact halign

/-- Strong every-step inductive invariant: executing any sequence of `SpAlignedInst`
    from a 16-byte aligned state maintains `sp % 16 = 0` at every single prefix step
    and at exit. -/
def AllPrefixesSpAligned (spec : PacSpec) (p : Bool) :
    List Inst → MachineState → Prop
  | [], s => s.sp % 16 = 0
  | i :: is, s =>
      s.sp % 16 = 0 ∧
      match stepInst spec p i s with
      | .error _ => True
      | .ok s'   => AllPrefixesSpAligned spec p is s'

theorem execSeq_preserves_sp_align16_all_steps (spec : PacSpec) (p : Bool)
    (prog : List Inst) (s : MachineState)
    (hall : ∀ i ∈ prog, SpAlignedInst i)
    (halign : s.sp % 16 = 0) :
    AllPrefixesSpAligned spec p prog s := by
  induction prog generalizing s with
  | nil => exact halign
  | cons i is ih =>
      refine ⟨halign, ?_⟩
      cases hstep : stepInst spec p i s with
      | error _ => trivial
      | ok s' =>
          have hi : SpAlignedInst i := hall i (List.mem_cons_self ..)
          have halign' : s'.sp % 16 = 0 :=
            stepInst_preserves_sp_align16 spec p i s s' hi halign hstep
          exact ih s' (fun x hx => hall x (List.mem_cons_of_mem i hx)) halign'

theorem execSeq_preserves_sp_align16 (spec : PacSpec) (p : Bool)
    (prog : List Inst) (s s' : MachineState)
    (hall : ∀ i ∈ prog, SpAlignedInst i)
    (halign : s.sp % 16 = 0)
    (hexec : execSeq spec p prog s = .ok s') :
    s'.sp % 16 = 0 := by
  induction prog generalizing s with
  | nil =>
      cases hexec
      exact halign
  | cons i is ih =>
      simp only [execSeq] at hexec
      cases hstep : stepInst spec p i s with
      | error t => rw [hstep] at hexec; cases hexec
      | ok s1 =>
          rw [hstep] at hexec
          have halign1 := stepInst_preserves_sp_align16 spec p i s s1
            (hall i (List.mem_cons_self ..)) halign hstep
          exact ih s1 (fun x hx => hall x (List.mem_cons_of_mem i hx)) halign1 hexec

/-! ## Part 5: PAC/BTI Guarded Function Frame Layout & Code Generation -/

structure FrameLayout where
  localBytes       : Nat
  calleeSavedPairs : List (Gpr × Gpr)
  deriving DecidableEq, Repr

/-- Callee-save pair region size: 16 bytes per register pair. -/
def calleeSaveBytes (f : FrameLayout) : Nat :=
  16 * f.calleeSavedPairs.length

/-- Local spill region size rounded up to a 16-byte multiple. -/
def alignedLocalBytes (f : FrameLayout) : Nat :=
  alignUp16 f.localBytes

/-- Total stack frame size in bytes:
    - `[sp, sp + 16)`: saved `(x29, x30)` frame record (with PAC-signed `x30`)
    - `[sp + 16, sp + 16 + 16*k)`: saved callee-saved GPR pairs
    - `[sp + 16 + 16*k, sp + frameSize)`: 16-byte aligned local spill area -/
def frameSize (f : FrameLayout) : Nat :=
  16 + calleeSaveBytes f + alignedLocalBytes f

theorem frameSize_mod16 (f : FrameLayout) : frameSize f % 16 = 0 := by
  unfold frameSize calleeSaveBytes alignedLocalBytes
  have h := alignUp16_mod16 f.localBytes
  omega

theorem frameSize_ge16 (f : FrameLayout) : 16 ≤ frameSize f := by
  unfold frameSize calleeSaveBytes alignedLocalBytes
  omega

/-- Offset of the `idx`-th callee-saved pair from the post-prologue `sp`. -/
def pairOffset (idx : Nat) : Nat := 16 + 16 * idx

/-- Emit `STP` instructions for callee-saved pairs starting at index `idx`. -/
def emitSavePairs : Nat → List (Gpr × Gpr) → List Inst
  | _, [] => []
  | idx, (r1, r2) :: rest =>
      .stpSp r1 r2 (pairOffset idx) :: emitSavePairs (idx + 1) rest

/-- Emit `LDP` instructions for callee-saved pairs starting at index `idx`. -/
def emitRestorePairs : Nat → List (Gpr × Gpr) → List Inst
  | _, [] => []
  | idx, (r1, r2) :: rest =>
      .ldpSp r1 r2 (pairOffset idx) :: emitRestorePairs (idx + 1) rest

/-- PAC/BTI-guarded function prologue:
    1. `BTI c` (validates indirect calls `BLR` and PLT jumps `BR x16`/`BR x17`)
    2. `PACIASP` (signs `x30` using `SP` as modifier BEFORE any `SP` adjustment!)
    3. `STP x29, x30, [sp, #-frameSize]!` (allocates 16-byte aligned frame and saves FP + signed LR)
    4. `STP` each callee-saved pair at `[sp, #16 + 16*i]` -/
def emitGuardedPrologue (f : FrameLayout) : List Inst :=
  [.bti .c, .paciasp, .stpPre x29 x30 (frameSize f)] ++ emitSavePairs 0 f.calleeSavedPairs

/-- PAC/BTI-guarded function epilogue:
    1. `LDP` each callee-saved pair from `[sp, #16 + 16*i]`
    2. `LDP x29, x30, [sp], #frameSize` (restores FP, signed LR, and exact entry `SP`)
    3. `AUTIASP` (authenticates `x30` against restored entry `SP`!)
    4. `RET` (returns to verified canonical `x30`) -/
def emitGuardedEpilogue (f : FrameLayout) : List Inst :=
  emitRestorePairs 0 f.calleeSavedPairs ++ [.ldpPost x29 x30 (frameSize f), .autiasp, .ret]

/-- Compile a full guarded function with body `body`. -/
def compileGuardedFunction (f : FrameLayout) (body : List Inst) : List Inst :=
  emitGuardedPrologue f ++ body ++ emitGuardedEpilogue f

/-- Instrument an indirect jump target (e.g., switch jump-table case) with `BTI j`. -/
def instrumentJumpTableTarget (block : List Inst) : List Inst :=
  .bti .j :: block

/-- Instrument a dual-purpose target (reachable by both indirect call and jump) with `BTI jc`. -/
def instrumentDualTarget (block : List Inst) : List Inst :=
  .bti .jc :: block

/-! ## Part 6: Well-Formed Frame & Safe Body Predicates -/

def flattenPairs : List (Gpr × Gpr) → List Gpr
  | [] => []
  | (r1, r2) :: rest => r1 :: r2 :: flattenPairs rest

/-- Well-formedness of callee-saved register pairs:
    all listed registers are distinct AAPCS64 callee-saved registers (`x19..x28`),
    so none collide with `x29`/`x30` or with each other. -/
def ValidFrameLayout (f : FrameLayout) : Prop :=
  (∀ r ∈ flattenPairs f.calleeSavedPairs, isCalleeSavedGpr r = true) ∧
  (flattenPairs f.calleeSavedPairs).Nodup

theorem calleeSaved_ne_x29 (r : Gpr) (h : isCalleeSavedGpr r = true) : r ≠ x29 := by
  intro heq; subst heq; revert h; decide

theorem calleeSaved_ne_x30 (r : Gpr) (h : isCalleeSavedGpr r = true) : r ≠ x30 := by
  intro heq; subst heq; revert h; decide

/-- A body instruction is frame-safe for layout `f` if:
    - It keeps `sp` invariant and only writes to the local spill region
      `[sp + 16 + 16*k, sp + frameSize)`,
    - It does not execute `ret`, `br`, `blr`, `bl`, `paciasp`, `autiasp`,
    - Any register it modifies is either caller-saved (`x0..x17`), `x29`/`x30`
      (saved in the frame record), or in `flattenPairs f.calleeSavedPairs`. -/
def BodySafeInst (f : FrameLayout) : Inst → Prop
  | .nop => True
  | .bti _ => True
  | .movGpr dst _ =>
      isCalleeSavedGpr dst = false ∨ dst ∈ flattenPairs f.calleeSavedPairs
  | .movImm dst _ =>
      isCalleeSavedGpr dst = false ∨ dst ∈ flattenPairs f.calleeSavedPairs
  | .stpSp _ _ off =>
      16 + calleeSaveBytes f ≤ off ∧ off + 16 ≤ frameSize f
  | .ldpSp r1 r2 _ =>
      (isCalleeSavedGpr r1 = false ∨ r1 ∈ flattenPairs f.calleeSavedPairs) ∧
      (isCalleeSavedGpr r2 = false ∨ r2 ∈ flattenPairs f.calleeSavedPairs)
  | _ => False

def BodySafe (f : FrameLayout) (body : List Inst) : Prop :=
  ∀ i ∈ body, BodySafeInst f i

theorem bodySafeInst_implies_spAligned (f : FrameLayout) (i : Inst)
    (h : BodySafeInst f i) : SpAlignedInst i := by
  cases i <;> simp [BodySafeInst, SpAlignedInst] at h ⊢

theorem emitSavePairs_spAligned (idx : Nat) (ps : List (Gpr × Gpr)) :
    ∀ i ∈ emitSavePairs idx ps, SpAlignedInst i := by
  induction ps generalizing idx with
  | nil => intro i hi; cases hi
  | cons p rest ih =>
      intro i hi
      cases hi with
      | head => simp [SpAlignedInst]
      | tail _ hmem => exact ih (idx + 1) i hmem

theorem emitRestorePairs_spAligned (idx : Nat) (ps : List (Gpr × Gpr)) :
    ∀ i ∈ emitRestorePairs idx ps, SpAlignedInst i := by
  induction ps generalizing idx with
  | nil => intro i hi; cases hi
  | cons p rest ih =>
      intro i hi
      cases hi with
      | head => simp [SpAlignedInst]
      | tail _ hmem => exact ih (idx + 1) i hmem

theorem compileGuardedFunction_all_spAligned (f : FrameLayout) (body : List Inst)
    (hbody : BodySafe f body) :
    ∀ i ∈ compileGuardedFunction f body, SpAlignedInst i := by
  intro i hi
  unfold compileGuardedFunction emitGuardedPrologue emitGuardedEpilogue at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((hpro | hsave) | hbod) | (hrest | hepi)
  · rcases hpro with rfl | rfl | rfl
    · simp [SpAlignedInst]
    · simp [SpAlignedInst]
    · simp [SpAlignedInst, frameSize_mod16]
  · exact emitSavePairs_spAligned 0 f.calleeSavedPairs i hsave
  · exact bodySafeInst_implies_spAligned f i (hbody i hbod)
  · exact emitRestorePairs_spAligned 0 f.calleeSavedPairs i hrest
  · rcases hepi with rfl | rfl | rfl
    · simp [SpAlignedInst, frameSize_mod16]
    · simp [SpAlignedInst]
    · simp [SpAlignedInst]

/-! ## Part 7: Callee-Save Pair Save/Restore Frame Soundness Lemmas -/

/-- Executing `emitSavePairs` from a 16-byte aligned state with `btype = .b00`:
    1. Succeeds without trapping,
    2. Leaves `sp`, `gpr`, and `btype = .b00` unchanged,
    3. Stores each pair `(r1, r2)` at `s.sp + pairOffset (idx + k)` and `+ 8`,
    4. Leaves memory outside `[s.sp + pairOffset idx, s.sp + pairOffset (idx + ps.length))` untouched. -/
theorem exec_emitSavePairs (spec : PacSpec) (p : Bool)
    (idx : Nat) (ps : List (Gpr × Gpr)) (s : MachineState)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0) :
    ∃ s', execSeq spec p (emitSavePairs idx ps) s = .ok s' ∧
      s'.sp = s.sp ∧
      s'.btype = .b00 ∧
      s'.gpr = s.gpr ∧
      (∀ a, a < s.sp + pairOffset idx ∨ s.sp + pairOffset (idx + ps.length) ≤ a →
        s'.mem a = s.mem a) ∧
      (∀ k (hk : k < ps.length),
        let (r1, r2) := ps[k]
        s'.mem (s.sp + pairOffset (idx + k)) = s.gpr r1 ∧
        s'.mem (s.sp + pairOffset (idx + k) + 8) = s.gpr r2) := by
  induction ps generalizing idx s with
  | nil =>
      refine ⟨s, rfl, rfl, hbt, rfl, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | cons pr rest ih =>
      rcases pr with ⟨r1, r2⟩
      have hstep : stepInst spec p (.stpSp r1 r2 (pairOffset idx)) s =
          .ok { s with
                btype := .b00
                mem := storePair s.mem (s.sp + pairOffset idx) (s.gpr r1) (s.gpr r2)
                pc := s.pc + 4 } := by
        simp [stepInst, btiCheck, hbt, halign]
      let s1 : MachineState :=
        { s with
          btype := .b00
          mem := storePair s.mem (s.sp + pairOffset idx) (s.gpr r1) (s.gpr r2)
          pc := s.pc + 4 }
      obtain ⟨s', hex, hsp', hbt', hgpr', hmemOut, hmemIn⟩ := ih (idx + 1) s1 rfl halign
      refine ⟨s', ?_, hsp', hbt', hgpr', ?_, ?_⟩
      · simp only [emitSavePairs, execSeq, hstep]
        exact hex
      · intro a ha
        have ha1 : a < s1.sp + pairOffset (idx + 1) ∨ s1.sp + pairOffset (idx + 1 + rest.length) ≤ a := by
          simp only [s1, pairOffset, List.length_cons] at ha ⊢
          omega
        rw [hmemOut a ha1]
        have hne1 : a ≠ s.sp + pairOffset idx := by
          simp only [pairOffset, List.length_cons] at ha ⊢; omega
        have hne2 : a ≠ s.sp + pairOffset idx + 8 := by
          simp only [pairOffset, List.length_cons] at ha ⊢; omega
        exact storePair_outside s.mem (s.sp + pairOffset idx) a (s.gpr r1) (s.gpr r2) hne1 hne2
      · intro k hk
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            have hlt1 : s.sp + pairOffset idx < s1.sp + pairOffset (idx + 1) := by
              simp only [s1, pairOffset]; omega
            have hlt2 : s.sp + pairOffset idx + 8 < s1.sp + pairOffset (idx + 1) := by
              simp only [s1, pairOffset]; omega
            rw [hmemOut _ (Or.inl hlt1), hmemOut _ (Or.inl hlt2)]
            exact ⟨storePair_first .., storePair_second ..⟩
        | succ k' =>
            simp only [List.getElem_cons_succ]
            have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
            have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
            rw [hidx]
            exact hmemIn k' hk'

/-- Executing `emitRestorePairs` from a 16-byte aligned state with `btype = .b00`
    and `Nodup` register pairs restores every saved register to the value stored
    in its stack slot, leaving `sp`, `mem`, `btype = .b00`, and all other registers untouched. -/
theorem exec_emitRestorePairs (spec : PacSpec) (p : Bool)
    (idx : Nat) (ps : List (Gpr × Gpr)) (s : MachineState)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0)
    (hnodup : (flattenPairs ps).Nodup) :
    ∃ s', execSeq spec p (emitRestorePairs idx ps) s = .ok s' ∧
      s'.sp = s.sp ∧
      s'.btype = .b00 ∧
      s'.mem = s.mem ∧
      (∀ r, r ∉ flattenPairs ps → s'.gpr r = s.gpr r) ∧
      (∀ k (hk : k < ps.length),
        let (r1, r2) := ps[k]
        s'.gpr r1 = s.mem (s.sp + pairOffset (idx + k)) ∧
        s'.gpr r2 = s.mem (s.sp + pairOffset (idx + k) + 8)) := by
  induction ps generalizing idx s with
  | nil =>
      refine ⟨s, rfl, rfl, hbt, rfl, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | cons pr rest ih =>
      rcases pr with ⟨r1, r2⟩
      simp only [flattenPairs, List.nodup_cons, List.mem_cons, not_or] at hnodup
      rcases hnodup with ⟨⟨hr1_ne_r2, hr1_not_rest⟩, hr2_not_rest, hnodup_rest⟩
      let v1 := s.mem (s.sp + pairOffset idx)
      let v2 := s.mem (s.sp + pairOffset idx + 8)
      let s1 : MachineState :=
        { writeGpr (writeGpr { s with btype := .b00 } r1 v1) r2 v2 with pc := s.pc + 4 }
      have hstep : stepInst spec p (.ldpSp r1 r2 (pairOffset idx)) s = .ok s1 := by
        simp [stepInst, btiCheck, hbt, halign, s1, v1, v2]
      obtain ⟨s', hex, hsp', hbt', hmem', hother, hrest⟩ :=
        ih (idx + 1) s1 rfl halign hnodup_rest
      refine ⟨s', ?_, hsp', hbt', hmem', ?_, ?_⟩
      · simp only [emitRestorePairs, execSeq, hstep]
        exact hex
      · intro r hr
        simp only [flattenPairs, List.mem_cons, not_or] at hr
        rcases hr with ⟨hr1, hr2, hrRest⟩
        rw [hother r hrRest]
        simp [s1, writeGpr, hr1, hr2]
      · intro k hk
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            have hr1_eq : s'.gpr r1 = s1.gpr r1 := hother r1 hr1_not_rest
            have hr2_eq : s'.gpr r2 = s1.gpr r2 := hother r2 hr2_not_rest
            have h1 : s1.gpr r1 = v1 := by
              simp [s1, writeGpr, hr1_ne_r2]
            have h2 : s1.gpr r2 = v2 := by
              simp [s1, writeGpr]
            exact ⟨by rw [hr1_eq, h1], by rw [hr2_eq, h2]⟩
        | succ k' =>
            simp only [List.getElem_cons_succ]
            have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
            have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
            rw [hidx]
            exact hrest k' hk'

/-! ## Part 8: Safe Body Execution Preservation -/

theorem stepInst_bodySafe (spec : PacSpec) (p : Bool) (f : FrameLayout)
    (i : Inst) (s : MachineState)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0)
    (hsafe : BodySafeInst f i) :
    ∃ s', stepInst spec p i s = .ok s' ∧
      s'.sp = s.sp ∧
      s'.btype = .b00 ∧
      (∀ r, isCalleeSavedGpr r = true → r ∉ flattenPairs f.calleeSavedPairs →
        s'.gpr r = s.gpr r) ∧
      (∀ a, a < s.sp + 16 + calleeSaveBytes f ∨ s.sp + frameSize f ≤ a →
        s'.mem a = s.mem a) := by
  cases i with
  | nop =>
      refine ⟨{ s with btype := .b00, pc := s.pc + 4 }, ?_, rfl, rfl,
        fun _ _ _ => rfl, fun _ _ => rfl⟩
      simp [stepInst, btiCheck, hbt]
  | bti k =>
      refine ⟨{ s with btype := .b00, pc := s.pc + 4 }, ?_, rfl, rfl,
        fun _ _ _ => rfl, fun _ _ => rfl⟩
      simp [stepInst, btiCheck, hbt]
  | movGpr dst src =>
      simp only [BodySafeInst] at hsafe
      refine ⟨{ writeGpr { s with btype := .b00 } dst (s.gpr src) with pc := s.pc + 4 },
        ?_, rfl, rfl, ?_, fun _ _ => rfl⟩
      · simp [stepInst, btiCheck, hbt]
      · intro r hcs hnot
        have hne : r ≠ dst := by
          intro heq; subst heq
          rcases hsafe with hf | hm
          · rw [hcs] at hf; cases hf
          · exact hnot hm
        simp [writeGpr, hne]
  | movImm dst imm =>
      simp only [BodySafeInst] at hsafe
      refine ⟨{ writeGpr { s with btype := .b00 } dst (PtrVal.canonical imm) with pc := s.pc + 4 },
        ?_, rfl, rfl, ?_, fun _ _ => rfl⟩
      · simp [stepInst, btiCheck, hbt]
      · intro r hcs hnot
        have hne : r ≠ dst := by
          intro heq; subst heq
          rcases hsafe with hf | hm
          · rw [hcs] at hf; cases hf
          · exact hnot hm
        simp [writeGpr, hne]
  | stpSp r1 r2 off =>
      simp only [BodySafeInst] at hsafe
      rcases hsafe with ⟨hlo, hhi⟩
      refine ⟨{ s with btype := .b00, mem := storePair s.mem (s.sp + off) (s.gpr r1) (s.gpr r2),
                       pc := s.pc + 4 },
        ?_, rfl, rfl, fun _ _ _ => rfl, ?_⟩
      · simp [stepInst, btiCheck, hbt, halign]
      · intro a ha
        have hne1 : a ≠ s.sp + off := by omega
        have hne2 : a ≠ s.sp + off + 8 := by omega
        exact storePair_outside s.mem (s.sp + off) a (s.gpr r1) (s.gpr r2) hne1 hne2
  | ldpSp r1 r2 off =>
      simp only [BodySafeInst] at hsafe
      rcases hsafe with ⟨hs1, hs2⟩
      let v1 := s.mem (s.sp + off)
      let v2 := s.mem (s.sp + off + 8)
      refine ⟨{ writeGpr (writeGpr { s with btype := .b00 } r1 v1) r2 v2 with pc := s.pc + 4 },
        ?_, rfl, rfl, ?_, fun _ _ => rfl⟩
      · simp [stepInst, btiCheck, hbt, halign, v1, v2]
      · intro r hcs hnot
        have hne1 : r ≠ r1 := by
          intro heq; subst heq
          rcases hs1 with hf | hm
          · rw [hcs] at hf; cases hf
          · exact hnot hm
        have hne2 : r ≠ r2 := by
          intro heq; subst heq
          rcases hs2 with hf | hm
          · rw [hcs] at hf; cases hf
          · exact hnot hm
        simp [writeGpr, hne1, hne2]
  | paciasp => simp [BodySafeInst] at hsafe
  | autiasp => simp [BodySafeInst] at hsafe
  | subSp _ => simp [BodySafeInst] at hsafe
  | addSp _ => simp [BodySafeInst] at hsafe
  | stpPre _ _ _ => simp [BodySafeInst] at hsafe
  | ldpPost _ _ _ => simp [BodySafeInst] at hsafe
  | bl _ => simp [BodySafeInst] at hsafe
  | blr _ => simp [BodySafeInst] at hsafe
  | br _ => simp [BodySafeInst] at hsafe
  | ret => simp [BodySafeInst] at hsafe

theorem exec_bodySafe (spec : PacSpec) (p : Bool) (f : FrameLayout)
    (body : List Inst) (s : MachineState)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0)
    (hbody : BodySafe f body) :
    ∃ s', execSeq spec p body s = .ok s' ∧
      s'.sp = s.sp ∧
      s'.btype = .b00 ∧
      (∀ r, isCalleeSavedGpr r = true → r ∉ flattenPairs f.calleeSavedPairs →
        s'.gpr r = s.gpr r) ∧
      (∀ a, a < s.sp + 16 + calleeSaveBytes f ∨ s.sp + frameSize f ≤ a →
        s'.mem a = s.mem a) := by
  induction body generalizing s with
  | nil =>
      refine ⟨s, rfl, rfl, hbt, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons i is ih =>
      obtain ⟨s1, hstep, hsp1, hbt1, hgpr1, hmem1⟩ :=
        stepInst_bodySafe spec p f i s hbt halign (hbody i (List.mem_cons_self ..))
      have halign1 : s1.sp % 16 = 0 := by rw [hsp1]; exact halign
      obtain ⟨s', hex, hsp', hbt', hgpr', hmem'⟩ :=
        ih s1 hbt1 halign1 (fun x hx => hbody x (List.mem_cons_of_mem i hx))
      refine ⟨s', ?_, by rw [hsp', hsp1], hbt', ?_, ?_⟩
      · simp only [execSeq, hstep]
        exact hex
      · intro r hcs hnot
        rw [hgpr' r hcs hnot, hgpr1 r hcs hnot]
      · intro a ha
        have ha1 : a < s1.sp + 16 + calleeSaveBytes f ∨ s1.sp + frameSize f ≤ a := by
          rw [hsp1]; exact ha
        rw [hmem' a ha1, hmem1 a ha]

/-! ## Part 9: End-to-End Guarded Function Soundness (PAC + BTI + 16-Byte SP Alignment) -/

/-- Entry BTI state permitted at a `BTI c`-guarded function entry:
    - `.b00` (direct call `BL` or fallthrough), OR
    - `.b10` (indirect call `BLR Xn` or PLT veneer `BR x16`/`BR x17`). -/
def ValidFunctionEntryBType (bt : BType) : Prop :=
  bt = .b00 ∨ bt = .b10

/-- Helper: every register in `flattenPairs ps` appears as either `.1` or `.2` at some index `k`. -/
theorem mem_flattenPairs_exists_index (r : Gpr) (ps : List (Gpr × Gpr))
    (h : r ∈ flattenPairs ps) :
    ∃ k : Fin ps.length, ps[k.val].1 = r ∨ ps[k.val].2 = r := by
  induction ps with
  | nil => cases h
  | cons pr rest ih =>
      rcases pr with ⟨a, b⟩
      simp only [flattenPairs, List.mem_cons] at h
      rcases h with rfl | rfl | hr
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Or.inl rfl⟩
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Or.inr rfl⟩
      · obtain ⟨⟨k, hk⟩, hside⟩ := ih hr
        exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, hside⟩

/-- Full PAC/BTI-guarded function execution soundness theorem:
    Starting from any valid function entry (`BTYPE ∈ {b00, b10}`), 16-byte aligned
    `SP ≥ frameSize f`, and canonical return address `x30`:
    1. Execution succeeds with ZERO traps (no BTI fault, no PAC fault, no SP align fault),
    2. `SP` is restored to `s0.sp` and remains 16-byte aligned at every single step,
    3. `PC` returns to the exact original `(s0.gpr x30).addr` and `x30` is canonical,
    4. `PSTATE.BTYPE` is cleared to `.b00`,
    5. `x29` (FP) and all callee-saved registers `x19..x28` are preserved,
    6. All caller stack memory at `a ≥ s0.sp` is completely preserved. -/
theorem guarded_function_end_to_end_sound
    (spec : PacSpec) (p : Bool) (f : FrameLayout) (body : List Inst) (s0 : MachineState)
    (hvf : ValidFrameLayout f)
    (hbody : BodySafe f body)
    (hbt0 : ValidFunctionEntryBType s0.btype)
    (halign0 : s0.sp % 16 = 0)
    (hsp0 : frameSize f ≤ s0.sp)
    (hlr0 : (s0.gpr x30).isCanonical) :
    ∃ sEnd, execSeq spec p (compileGuardedFunction f body) s0 = .ok sEnd ∧
      sEnd.sp = s0.sp ∧
      sEnd.sp % 16 = 0 ∧
      sEnd.pc = (s0.gpr x30).addr ∧
      sEnd.gpr x30 = s0.gpr x30 ∧
      sEnd.gpr x29 = s0.gpr x29 ∧
      sEnd.btype = .b00 ∧
      (∀ r, isCalleeSavedGpr r = true → sEnd.gpr r = s0.gpr r) ∧
      (∀ a, s0.sp ≤ a → sEnd.mem a = s0.mem a) := by
  rcases hlr0 with ⟨hlr_tag, hlr_pois⟩
  -- Step 1: BTI c
  have hbti_ok : btiCheck p s0.btype (.bti .c) = true := by
    rcases hbt0 with h | h <;> simp [btiCheck, h]
  let s1 : MachineState := { s0 with btype := .b00, pc := s0.pc + 4 }
  have hstep1 : stepInst spec p (.bti .c) s0 = .ok s1 := by
    simp [stepInst, hbti_ok, s1]
  -- Step 2: PACIASP (signs x30 with entry SP = s0.sp)
  let signedLr : PtrVal :=
    { addr := (s0.gpr x30).addr
      pacTag := some (spec.computePac spec.key (s0.gpr x30).addr s0.sp)
      poisoned := false }
  let s2 : MachineState := { writeGpr s1 x30 signedLr with pc := s1.pc + 4 }
  have hstep2 : stepInst spec p .paciasp s1 = .ok s2 := by
    simp [stepInst, btiCheck, s1, s2, signedLr, hlr_tag, hlr_pois]
  -- Step 3: STP x29, x30, [sp, #-frameSize f]!
  have hsp_not_lt : ¬ (s0.sp < frameSize f) := by omega
  have hsp_sub_align : (s0.sp - frameSize f) % 16 = 0 := by
    have hfm := frameSize_mod16 f; omega
  have hfp_eq : s2.gpr x29 = s0.gpr x29 := by
    have hne : x29 ≠ x30 := by decide
    simp [s2, s1, writeGpr, hne]
  have hlr_eq : s2.gpr x30 = signedLr := by
    simp [s2]
  let spFrame := s0.sp - frameSize f
  let s3 : MachineState :=
    { s2 with
      sp := spFrame
      mem := storePair s0.mem spFrame (s0.gpr x29) signedLr
      pc := s2.pc + 4 }
  have hstep3 : stepInst spec p (.stpPre x29 x30 (frameSize f)) s2 = .ok s3 := by
    have hne29 : x29 ≠ x30 := by decide
    simp [stepInst, btiCheck, s2, s1, spFrame, hsp_not_lt, hsp_sub_align, s3, writeGpr_ne _ _ _ _ hne29]
  -- Step 4: Save callee-saved register pairs
  obtain ⟨s4, hex4, hsp4, hbt4, hgpr4, hmem4Out, hmem4In⟩ :=
    exec_emitSavePairs spec p 0 f.calleeSavedPairs s3 rfl hsp_sub_align
  -- Step 5: Execute safe body
  have halign4 : s4.sp % 16 = 0 := by rw [hsp4]; exact hsp_sub_align
  obtain ⟨s5, hex5, hsp5, hbt5, hgpr5, hmem5⟩ :=
    exec_bodySafe spec p f body s4 hbt4 halign4 hbody
  -- Step 6: Restore callee-saved register pairs
  have halign5 : s5.sp % 16 = 0 := by rw [hsp5]; exact halign4
  obtain ⟨s6, hex6, hsp6, hbt6, hmem6, hgpr6Out, hgpr6In⟩ :=
    exec_emitRestorePairs spec p 0 f.calleeSavedPairs s5 hbt5 halign5 hvf.2
  -- Step 7: LDP x29, x30, [sp], #frameSize f
  have hsp6_eq : s6.sp = spFrame := by rw [hsp6, hsp5, hsp4]
  have halign6 : spFrame % 16 = 0 := hsp_sub_align
  -- Prove frame record [spFrame] = s0.gpr x29 and [spFrame + 8] = signedLr survived!
  have hmem6_fp : s6.mem spFrame = s0.gpr x29 := by
    rw [hmem6]
    have hlt5 : spFrame < s4.sp + 16 + calleeSaveBytes f := by
      rw [hsp4]; unfold calleeSaveBytes; omega
    rw [hmem5 spFrame (Or.inl hlt5)]
    have hlt4 : spFrame < s3.sp + pairOffset 0 := by
      simp only [s3, pairOffset]; omega
    rw [hmem4Out spFrame (Or.inl hlt4)]
    exact storePair_first s0.mem spFrame (s0.gpr x29) signedLr
  have hmem6_lr : s6.mem (spFrame + 8) = signedLr := by
    rw [hmem6]
    have hlt5 : spFrame + 8 < s4.sp + 16 + calleeSaveBytes f := by
      rw [hsp4]; unfold calleeSaveBytes; omega
    rw [hmem5 (spFrame + 8) (Or.inl hlt5)]
    have hlt4 : spFrame + 8 < s3.sp + pairOffset 0 := by
      simp only [s3, pairOffset]; omega
    rw [hmem4Out (spFrame + 8) (Or.inl hlt4)]
    exact storePair_second s0.mem spFrame (s0.gpr x29) signedLr
  have hsp_restore : spFrame + frameSize f = s0.sp := by
    dsimp [spFrame]; omega
  let s7 : MachineState :=
    { writeGpr (writeGpr { s6 with btype := .b00 } x29 (s0.gpr x29)) x30 signedLr with
      sp := s0.sp
      pc := s6.pc + 4 }
  have hstep7 : stepInst spec p (.ldpPost x29 x30 (frameSize f)) s6 = .ok s7 := by
    simp [stepInst, btiCheck, hbt6, hsp6_eq, halign6, hmem6_fp, hmem6_lr, hsp_restore, s7]
  -- Step 8: AUTIASP (authenticates signedLr against restored s0.sp!)
  have hcanon_eq : PtrVal.canonical (s0.gpr x30).addr = s0.gpr x30 := by
    cases h : s0.gpr x30 with
    | mk a t po =>
        simp only [h] at hlr_tag hlr_pois
        subst hlr_tag; subst hlr_pois
        rfl
  let s8 : MachineState := { writeGpr s7 x30 (s0.gpr x30) with pc := s7.pc + 4 }
  have hstep8 : stepInst spec p .autiasp s7 = .ok s8 := by
    simp [stepInst, btiCheck, s7, s8, signedLr, hcanon_eq]
  -- Step 9: RET
  have hs8_lr : s8.gpr x30 = s0.gpr x30 := by simp [s8]
  let sEnd : MachineState := { s8 with pc := (s0.gpr x30).addr, btype := .b00 }
  have hstep9 : stepInst spec p .ret s8 = .ok sEnd := by
    simp [stepInst, btiCheck, s8, s7, halign0, hlr_tag, hlr_pois, sEnd]
  -- Chain all steps together
  have hexFull : execSeq spec p (compileGuardedFunction f body) s0 = .ok sEnd := by
    unfold compileGuardedFunction emitGuardedPrologue emitGuardedEpilogue
    rw [execSeq_append_ok spec p _ _ s0 s5]
    · rw [execSeq_append_ok spec p _ _ s5 s6 hex6]
      simp only [execSeq, hstep7, hstep8, hstep9]
    · rw [execSeq_append_ok spec p _ _ s0 s4]
      · exact hex5
      · rw [execSeq_append_ok spec p _ _ s0 s3]
        · exact hex4
        · simp only [execSeq, hstep1, hstep2, hstep3]
  refine ⟨sEnd, hexFull, rfl, halign0, rfl, hs8_lr, ?_, rfl, ?_, ?_⟩
  · -- x29 preserved
    have hne : x29 ≠ x30 := by decide
    simp [sEnd, s8, s7, writeGpr, hne]
  · -- All callee-saved registers x19..x28 preserved
    intro r hcs
    have hne29 : r ≠ x29 := calleeSaved_ne_x29 r hcs
    have hne30 : r ≠ x30 := calleeSaved_ne_x30 r hcs
    have hEnd_eq_s6 : sEnd.gpr r = s6.gpr r := by
      simp [sEnd, s8, s7, writeGpr, hne29, hne30]
    rw [hEnd_eq_s6]
    by_cases hmem : r ∈ flattenPairs f.calleeSavedPairs
    · -- r is in calleeSavedPairs: restored from its saved slot!
      obtain ⟨⟨k, hk⟩, hside⟩ := mem_flattenPairs_exists_index r f.calleeSavedPairs hmem
      have hrest := hgpr6In k hk
      have hsave := hmem4In k hk
      have hslot_lt1 : s4.sp + pairOffset (0 + k) < s4.sp + 16 + calleeSaveBytes f := by
        unfold pairOffset calleeSaveBytes; omega
      have hslot_lt2 : s4.sp + pairOffset (0 + k) + 8 < s4.sp + 16 + calleeSaveBytes f := by
        unfold pairOffset calleeSaveBytes; omega
      have hs5_eq1 : s5.mem (s5.sp + pairOffset (0 + k)) = s4.mem (s4.sp + pairOffset (0 + k)) := by
        rw [hsp5]; exact hmem5 _ (Or.inl hslot_lt1)
      have hs5_eq2 : s5.mem (s5.sp + pairOffset (0 + k) + 8) = s4.mem (s4.sp + pairOffset (0 + k) + 8) := by
        rw [hsp5]; exact hmem5 _ (Or.inl hslot_lt2)
      have hs3_gpr : s3.gpr r = s0.gpr r := by
        simp [s3, s2, s1, writeGpr, hne30]
      rcases hp : f.calleeSavedPairs[k] with ⟨r1, r2⟩
      simp only [hp] at hrest hsave hside
      rcases hside with h1 | h2
      · rw [← h1, hrest.1, hs5_eq1, hsp4, hsave.1, h1, hs3_gpr]
      · rw [← h2, hrest.2, hs5_eq2, hsp4, hsave.2, h2, hs3_gpr]
    · -- r is not in calleeSavedPairs: untouched by body and restore!
      rw [hgpr6Out r hmem, hgpr5 r hcs hmem, hgpr4]
      simp [s3, s2, s1, writeGpr, hne30]
  · -- Caller stack memory (a ≥ s0.sp) untouched!
    intro a ha
    have hEnd_mem : sEnd.mem a = s6.mem a := rfl
    rw [hEnd_mem, hmem6]
    have hge5 : s4.sp + frameSize f ≤ a := by
      rw [hsp4]; dsimp [s3, spFrame]; omega
    rw [hmem5 a (Or.inr hge5)]
    have hge4 : s3.sp + pairOffset (0 + f.calleeSavedPairs.length) ≤ a := by
      have hfs : frameSize f = 16 + 16 * f.calleeSavedPairs.length + alignUp16 f.localBytes := rfl
      simp only [s3, pairOffset, spFrame]
      omega
    rw [hmem4Out a (Or.inr hge4)]
    have hne1 : a ≠ spFrame := by
      dsimp [spFrame]; have h16 := frameSize_ge16 f; omega
    have hne2 : a ≠ spFrame + 8 := by
      dsimp [spFrame]; have h16 := frameSize_ge16 f; omega
    exact storePair_outside s0.mem spFrame a (s0.gpr x29) signedLr hne1 hne2

/-! ## Part 10: Indirect Call (`BLR`) & Indirect Jump (`BR`) BTI Soundness -/

/-- Valid indirect call (`BLR reg`) into a `BTI c`-guarded function executes cleanly
    and returns to `s0.pc + 4` with `SP = s0.sp`, `BTYPE = .b00`, and `x29` + callee-saved
    registers intact. -/
theorem indirect_blr_to_guarded_function_sound
    (spec : PacSpec) (p : Bool) (f : FrameLayout) (body : List Inst)
    (reg : Gpr) (s0 : MachineState)
    (hvf : ValidFrameLayout f)
    (hbody : BodySafe f body)
    (hbt0 : s0.btype = .b00)
    (halign0 : s0.sp % 16 = 0)
    (hsp0 : frameSize f ≤ s0.sp) :
    ∃ sEnd, execSeq spec p (.blr reg :: compileGuardedFunction f body) s0 = .ok sEnd ∧
      sEnd.sp = s0.sp ∧
      sEnd.sp % 16 = 0 ∧
      sEnd.pc = s0.pc + 4 ∧
      sEnd.btype = .b00 ∧
      sEnd.gpr x29 = s0.gpr x29 ∧
      (∀ r, isCalleeSavedGpr r = true → sEnd.gpr r = s0.gpr r) ∧
      (∀ a, s0.sp ≤ a → sEnd.mem a = s0.mem a) := by
  let sCall : MachineState :=
    { writeGpr { s0 with btype := .b00 } x30 (PtrVal.canonical (s0.pc + 4)) with
      pc := (s0.gpr reg).addr
      btype := .b10 }
  have hblr : stepInst spec p (.blr reg) s0 = .ok sCall := by
    simp [stepInst, btiCheck, hbt0, halign0, sCall]
  have hlrCall : (sCall.gpr x30).isCanonical := by
    simp [sCall, PtrVal.canonical, PtrVal.isCanonical]
  obtain ⟨sEnd, hex, hspE, halignE, hpcE, _, h29E, hbtE, hcsE, hmemE⟩ :=
    guarded_function_end_to_end_sound spec p f body sCall hvf hbody (Or.inr rfl) halign0 hsp0 hlrCall
  refine ⟨sEnd, ?_, hspE, halignE, ?_, hbtE, ?_, ?_, hmemE⟩
  · simp only [execSeq, hblr]
    exact hex
  · rw [hpcE]; simp [sCall, PtrVal.canonical]
  · rw [h29E]
    have hne : x29 ≠ x30 := by decide
    simp [sCall, writeGpr, hne]
  · intro r hcs
    rw [hcsE r hcs]
    have hne : r ≠ x30 := calleeSaved_ne_x30 r hcs
    simp [sCall, writeGpr, hne]

/-- Valid indirect jump (`BR reg`, for ANY register `reg ∉ {x16, x17}`) into a
    `BTI j`-instrumented jump-table target block clears `PSTATE.BTYPE` to `.b00`
    without faulting. -/
theorem indirect_br_to_bti_j_target_sound
    (spec : PacSpec) (p : Bool) (reg : Gpr) (block : List Inst) (s0 : MachineState)
    (hbt0 : s0.btype = .b00)
    (hnotPlt : isBtiCallCompatibleJumpReg reg = false) :
    ∃ s1, execSeq spec p [.br reg, .bti .j] s0 = .ok s1 ∧
      s1.btype = .b00 ∧
      s1.sp = s0.sp ∧
      s1.pc = (s0.gpr reg).addr + 4 ∧
      execSeq spec p (.br reg :: instrumentJumpTableTarget block) s0 =
        execSeq spec p block s1 := by
  let sBr : MachineState := { s0 with pc := (s0.gpr reg).addr, btype := .b01 }
  have hbr : stepInst spec p (.br reg) s0 = .ok sBr := by
    simp [stepInst, btiCheck, hbt0, hnotPlt, sBr]
  let s1 : MachineState := { sBr with btype := .b00, pc := (s0.gpr reg).addr + 4 }
  have hbti : stepInst spec p (.bti .j) sBr = .ok s1 := by
    simp [stepInst, btiCheck, sBr, s1]
  refine ⟨s1, ?_, rfl, rfl, rfl, ?_⟩
  · simp [execSeq, hbr, hbti]
  · simp [instrumentJumpTableTarget, execSeq, hbr, hbti]

/-- Valid PLT / trampoline jump (`BR x16` or `BR x17`) sets `PSTATE.BTYPE = .b10`,
    which is accepted by a `BTI c`-guarded function entry! -/
theorem indirect_br_x16_x17_to_bti_c_sound
    (spec : PacSpec) (p : Bool) (reg : Gpr) (s0 : MachineState)
    (hbt0 : s0.btype = .b00)
    (hplt : isBtiCallCompatibleJumpReg reg = true) :
    ∃ s1, execSeq spec p [.br reg, .bti .c] s0 = .ok s1 ∧
      s1.btype = .b00 ∧
      s1.sp = s0.sp ∧
      s1.pc = (s0.gpr reg).addr + 4 := by
  let sBr : MachineState := { s0 with pc := (s0.gpr reg).addr, btype := .b10 }
  have hbr : stepInst spec p (.br reg) s0 = .ok sBr := by
    simp [stepInst, btiCheck, hbt0, hplt, sBr]
  let s1 : MachineState := { sBr with btype := .b00, pc := (s0.gpr reg).addr + 4 }
  have hbti : stepInst spec p (.bti .c) sBr = .ok s1 := by
    simp [stepInst, btiCheck, sBr, s1]
  exact ⟨s1, by simp [execSeq, hbr, hbti], rfl, rfl, rfl⟩

/-- `BTI jc` accepts ALL indirect branch types (`b00`, `b01`, `b10`, `b11`). -/
theorem bti_jc_accepts_all_btypes (spec : PacSpec) (p : Bool) (s0 : MachineState) :
    ∃ s1, stepInst spec p (.bti .jc) s0 = .ok s1 ∧ s1.btype = .b00 ∧ s1.sp = s0.sp := by
  have hok : btiCheck p s0.btype (.bti .jc) = true := by
    cases s0.btype <;> rfl
  exact ⟨{ s0 with btype := .b00, pc := s0.pc + 4 }, by simp [stepInst, hok], rfl, rfl⟩

/-! ## Part 11: Cryptographic PAC ROP Defense & Tamper Rejection Theorems -/

/-- Any `AUTIASP; RET` sequence with an unsigned or forged `LR` (whose tag does not
    match `computePac key lr.addr sp`) MUST trap:
    - With `.pacAuthFault` if FEAT_FPAC is enabled (`spec.fpac = true`),
    - With `.pacRetFault` on `RET` if FEAT_FPAC is disabled (`spec.fpac = false`). -/
theorem autiasp_ret_traps_on_invalid_pac
    (spec : PacSpec) (p : Bool) (s : MachineState)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0)
    (hinvalid : (s.gpr x30).poisoned = true ∨
                (s.gpr x30).pacTag ≠ some (spec.computePac spec.key (s.gpr x30).addr s.sp)) :
    execSeq spec p [.autiasp, .ret] s =
      .error (if spec.fpac then .pacAuthFault else .pacRetFault) := by
  have hcond : (!(s.gpr x30).poisoned &&
      ((s.gpr x30).pacTag == some (spec.computePac spec.key (s.gpr x30).addr s.sp))) = false := by
    rcases hinvalid with hpois | htag
    · simp [hpois]
    · cases hpo : (s.gpr x30).poisoned
      · simp [htag]
      · simp
  cases hfp : spec.fpac with
  | true =>
      simp [execSeq, stepInst, btiCheck, hbt, hcond, hfp]
  | false =>
      let s1 : MachineState :=
        { writeGpr { s with btype := .b00 } x30
            { s.gpr x30 with pacTag := none, poisoned := true } with pc := s.pc + 4 }
      have hstep1 : stepInst spec p .autiasp s = .ok s1 := by
        simp [stepInst, btiCheck, hbt, hcond, hfp, s1]
      rw [execSeq_cons_ok spec p .autiasp [.ret] s s1 hstep1]
      simp [execSeq, stepInst, btiCheck, halign, s1]

/-- ROP Stack-Smash Tamper Rejection:
    Suppose `LR` was signed at `SP = sp0` for legitimate return address `origAddr`.
    If an attacker overwrites `LR` with a different gadget address `gadgetAddr ≠ origAddr`
    while either (a) leaving `pacTag = none` (unsigned pointer), or (b) reusing the stolen
    PAC tag `some (computePac key origAddr sp0)` under `AddrCollisionFree`, then
    `AUTIASP; RET` is guaranteed to trap! -/
theorem pac_rop_tamper_rejected
    (spec : PacSpec) (p : Bool) (s : MachineState) (origAddr gadgetAddr : Nat)
    (hcf : spec.AddrCollisionFree)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0)
    (hne : gadgetAddr ≠ origAddr)
    (haddr : (s.gpr x30).addr = gadgetAddr)
    (htag : (s.gpr x30).pacTag = none ∨
            (s.gpr x30).pacTag = some (spec.computePac spec.key origAddr s.sp)) :
    execSeq spec p [.autiasp, .ret] s =
      .error (if spec.fpac then .pacAuthFault else .pacRetFault) := by
  apply autiasp_ret_traps_on_invalid_pac spec p s hbt halign
  right
  rw [haddr]
  rcases htag with hnone | hstolen
  · rw [hnone]; simp
  · rw [hstolen]
    intro heq
    have htagEq := Option.some.inj heq
    exact hcf origAddr gadgetAddr s.sp hne.symm htagEq

/-- Stack-Pivot SP-Modifier Binding Rejection:
    Suppose `LR` carries the genuine PAC tag computed at entry `spEntry`,
    but an attacker pivots `SP` so that `s.sp ≠ spEntry` at `AUTIASP`.
    Under `SpModifierSensitive`, `AUTIASP; RET` is guaranteed to trap! -/
theorem pac_stack_pivot_rejected
    (spec : PacSpec) (p : Bool) (s : MachineState) (spEntry : Nat)
    (hsens : spec.SpModifierSensitive)
    (hbt : s.btype = .b00)
    (halign : s.sp % 16 = 0)
    (hne : s.sp ≠ spEntry)
    (htag : (s.gpr x30).pacTag = some (spec.computePac spec.key (s.gpr x30).addr spEntry)) :
    execSeq spec p [.autiasp, .ret] s =
      .error (if spec.fpac then .pacAuthFault else .pacRetFault) := by
  apply autiasp_ret_traps_on_invalid_pac spec p s hbt halign
  right
  rw [htag]
  intro heq
  have htagEq := Option.some.inj heq
  exact hsens (s.gpr x30).addr spEntry s.sp hne.symm htagEq

/-! ## Part 12: Multi-Function Composition -/

/-- Sequential composition of two guarded function executions preserves SP,
    16-byte SP alignment, `x29`, all callee-saved registers, `BTYPE = .b00`,
    and caller stack memory. -/
theorem guarded_function_sequential_composition
    (spec : PacSpec) (p : Bool)
    (f1 f2 : FrameLayout) (b1 b2 : List Inst) (s0 : MachineState)
    (hvf1 : ValidFrameLayout f1) (hvf2 : ValidFrameLayout f2)
    (hb1 : BodySafe f1 b1) (hb2 : BodySafe f2 b2)
    (hbt0 : ValidFunctionEntryBType s0.btype)
    (halign0 : s0.sp % 16 = 0)
    (hsp1 : frameSize f1 ≤ s0.sp) (hsp2 : frameSize f2 ≤ s0.sp)
    (hlr0 : (s0.gpr x30).isCanonical) :
    ∃ sEnd, execSeq spec p (compileGuardedFunction f1 b1 ++ compileGuardedFunction f2 b2) s0 = .ok sEnd ∧
      sEnd.sp = s0.sp ∧
      sEnd.sp % 16 = 0 ∧
      sEnd.pc = (s0.gpr x30).addr ∧
      sEnd.gpr x30 = s0.gpr x30 ∧
      sEnd.gpr x29 = s0.gpr x29 ∧
      sEnd.btype = .b00 ∧
      (∀ r, isCalleeSavedGpr r = true → sEnd.gpr r = s0.gpr r) ∧
      (∀ a, s0.sp ≤ a → sEnd.mem a = s0.mem a) := by
  obtain ⟨sMid, hex1, hspM, halignM, _, hlrM, h29M, hbtM, hcsM, hmemM⟩ :=
    guarded_function_end_to_end_sound spec p f1 b1 s0 hvf1 hb1 hbt0 halign0 hsp1 hlr0
  have hsp2' : frameSize f2 ≤ sMid.sp := by rw [hspM]; exact hsp2
  have hlrM' : (sMid.gpr x30).isCanonical := by rw [hlrM]; exact hlr0
  obtain ⟨sEnd, hex2, hspE, halignE, hpcE, hlrE, h29E, hbtE, hcsE, hmemE⟩ :=
    guarded_function_end_to_end_sound spec p f2 b2 sMid hvf2 hb2 (Or.inl hbtM) halignM hsp2' hlrM'
  refine ⟨sEnd, ?_, by rw [hspE, hspM], halignE, by rw [hpcE, hlrM],
          by rw [hlrE, hlrM], by rw [h29E, h29M], hbtE,
          fun r hr => by rw [hcsE r hr, hcsM r hr],
          fun a ha => by rw [hmemE a (by rw [hspM]; exact ha), hmemM a ha]⟩
  rw [execSeq_append_ok spec p _ _ s0 sMid hex1]
  exact hex2

/-! ## Part 13: Negative-Control Counterexample Theorems (6 Concrete Fault Proofs) -/

/-- Negative Control 1: An unaligned `SUB sp, sp, #8` breaks 16-byte SP alignment
    and causes the immediately following `STP` to trap with `.spAlignFault`. -/
theorem neg_ctrl_unaligned_subSp8_traps_spAlignFault
    (spec : PacSpec) (p : Bool) (s0 : MachineState)
    (hbt : s0.btype = .b00) (halign : s0.sp % 16 = 0) (hsp : 8 ≤ s0.sp) :
    ¬ SpAlignedInst (.subSp 8) ∧
    execSeq spec p [.subSp 8, .stpSp x29 x30 0] s0 = .error .spAlignFault := by
  refine ⟨by simp [SpAlignedInst], ?_⟩
  have hnotlt : ¬ (s0.sp < 8) := by omega
  have hmisalign : ((s0.sp - 8) % 16 != 0) = true := by
    have : (s0.sp - 8) % 16 = 8 := by omega
    simp [this]
  simp [execSeq, stepInst, btiCheck, hbt, hnotlt, hmisalign]

/-- Negative Control 2: Indirect call `BLR` targeting a `BTI j`-only jump-table
    block traps immediately with `.btiFault` (Call-vs-Jump CFI isolation). -/
theorem neg_ctrl_blr_to_bti_j_traps_btiFault
    (spec : PacSpec) (p : Bool) (reg : Gpr) (s0 : MachineState)
    (hbt : s0.btype = .b00) (halign : s0.sp % 16 = 0) :
    execSeq spec p [.blr reg, .bti .j] s0 = .error .btiFault := by
  simp [execSeq, stepInst, btiCheck, hbt, halign]

/-- Negative Control 3: Indirect jump `BR x0` (`x0 ∉ {x16, x17}`) targeting a
    `BTI c`-only function entry traps immediately with `.btiFault`. -/
theorem neg_ctrl_br_x0_to_bti_c_traps_btiFault
    (spec : PacSpec) (p : Bool) (s0 : MachineState)
    (hbt : s0.btype = .b00) :
    execSeq spec p [.br x0, .bti .c] s0 = .error .btiFault := by
  have hnotPlt : isBtiCallCompatibleJumpReg x0 = false := by decide
  simp [execSeq, stepInst, btiCheck, hbt, hnotPlt]

/-- Negative Control 4: Indirect call `BLR` or indirect jump `BR x0` targeting an
    unguarded mid-function gadget (e.g. `RET` or `MOV`) traps with `.btiFault`. -/
theorem neg_ctrl_indirect_branch_to_unguarded_gadget_traps
    (spec : PacSpec) (p : Bool) (reg : Gpr) (s0 : MachineState)
    (hbt : s0.btype = .b00) (halign : s0.sp % 16 = 0) :
    execSeq spec p [.blr reg, .ret] s0 = .error .btiFault ∧
    execSeq spec p [.br x0, .movImm x0 42] s0 = .error .btiFault := by
  have hnotPlt : isBtiCallCompatibleJumpReg x0 = false := by decide
  exact ⟨by simp [execSeq, stepInst, btiCheck, hbt, halign],
         by simp [execSeq, stepInst, btiCheck, hbt, hnotPlt]⟩

/-- Negative Control 5: Omitting `AUTIASP` after `PACIASP` leaves `LR` signed
    (non-canonical PAC tag present), causing `RET` to trap with `.pacRetFault`. -/
theorem neg_ctrl_missing_autiasp_before_ret_traps_pacRetFault
    (spec : PacSpec) (p : Bool) (s0 : MachineState)
    (hbt : s0.btype = .b00) (halign : s0.sp % 16 = 0)
    (hlr : (s0.gpr x30).isCanonical) :
    execSeq spec p [.paciasp, .ret] s0 = .error .pacRetFault := by
  rcases hlr with ⟨htag, hpois⟩
  simp [execSeq, stepInst, btiCheck, hbt, halign, htag, hpois]

/-- Negative Control 6: Concrete forged-LR ROP attack on a stack-smashed `x30`
    fails `AUTIASP; RET` under both FEAT_FPAC (`fpac = true`) and base PAuth (`fpac = false`). -/
theorem neg_ctrl_concrete_rop_forged_lr_traps
    (p : Bool) (s0 : MachineState)
    (hbt : s0.btype = .b00) (halign : s0.sp % 16 = 0) :
    let specFpac : PacSpec := { key := 0xA5A5, computePac := fun k a sp => k + a * 31 + sp * 17, fpac := true }
    let specBase : PacSpec := { key := 0xA5A5, computePac := fun k a sp => k + a * 31 + sp * 17, fpac := false }
    let sTampered := writeGpr s0 x30 { addr := 0x401000, pacTag := none, poisoned := false }
    execSeq specFpac p [.autiasp, .ret] sTampered = .error .pacAuthFault ∧
    execSeq specBase p [.autiasp, .ret] sTampered = .error .pacRetFault := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact autiasp_ret_traps_on_invalid_pac _ p _ hbt halign (Or.inr (by simp))
  · exact autiasp_ret_traps_on_invalid_pac _ p _ hbt halign (Or.inr (by simp))

/-! ## Part 14: Master Theorem Packaging All ARM64 PAC/BTI & SP Alignment Guarantees -/

/-- Master Soundness Theorem for ZedC AArch64 PAC/BTI Control-Flow Integrity
    and Strict 16-Byte `SP` Alignment. -/
theorem arm64_pac_bti_control_flow_guard_master_sound :
    -- 1. Architectural HINT encoding round-trip, injectivity, and ARMv8.0 NOP compatibility
    (∀ h : PacBtiHint,
      decodePacBtiHint (encodePacBtiHint h) = some h ∧
      isArmv8HintNopCompatible (encodePacBtiHint h) = true) ∧
    -- 2. Strict 16-byte SP alignment invariant at every single step of any guarded function
    (∀ (spec : PacSpec) (p : Bool) (f : FrameLayout) (body : List Inst) (s0 : MachineState),
      BodySafe f body → s0.sp % 16 = 0 →
      AllPrefixesSpAligned spec p (compileGuardedFunction f body) s0) ∧
    -- 3. End-to-end PACIASP/AUTIASP + BTI c + 16-byte SP + callee-save + caller-stack soundness
    (∀ (spec : PacSpec) (p : Bool) (f : FrameLayout) (body : List Inst) (s0 : MachineState),
      ValidFrameLayout f → BodySafe f body → ValidFunctionEntryBType s0.btype →
      s0.sp % 16 = 0 → frameSize f ≤ s0.sp → (s0.gpr x30).isCanonical →
      ∃ sEnd, execSeq spec p (compileGuardedFunction f body) s0 = .ok sEnd ∧
        sEnd.sp = s0.sp ∧ sEnd.sp % 16 = 0 ∧
        sEnd.pc = (s0.gpr x30).addr ∧ sEnd.gpr x30 = s0.gpr x30 ∧
        sEnd.gpr x29 = s0.gpr x29 ∧ sEnd.btype = .b00 ∧
        (∀ r, isCalleeSavedGpr r = true → sEnd.gpr r = s0.gpr r) ∧
        (∀ a, s0.sp ≤ a → sEnd.mem a = s0.mem a)) ∧
    -- 4. Indirect BLR into guarded function succeeds and returns cleanly
    (∀ (spec : PacSpec) (p : Bool) (f : FrameLayout) (body : List Inst) (reg : Gpr) (s0 : MachineState),
      ValidFrameLayout f → BodySafe f body → s0.btype = .b00 →
      s0.sp % 16 = 0 → frameSize f ≤ s0.sp →
      ∃ sEnd, execSeq spec p (.blr reg :: compileGuardedFunction f body) s0 = .ok sEnd ∧
        sEnd.sp = s0.sp ∧ sEnd.pc = s0.pc + 4 ∧ sEnd.btype = .b00) ∧
    -- 5. Indirect BR (non-x16/x17) into BTI j jump-table target succeeds cleanly
    (∀ (spec : PacSpec) (p : Bool) (reg : Gpr) (block : List Inst) (s0 : MachineState),
      s0.btype = .b00 → isBtiCallCompatibleJumpReg reg = false →
      ∃ s1, execSeq spec p [.br reg, .bti .j] s0 = .ok s1 ∧
        s1.btype = .b00 ∧ s1.sp = s0.sp ∧ s1.pc = (s0.gpr reg).addr + 4 ∧
        execSeq spec p (.br reg :: instrumentJumpTableTarget block) s0 =
          execSeq spec p block s1) ∧
    -- 6. ROP tamper rejection & stack-pivot SP-modifier rejection
    (∀ (spec : PacSpec) (p : Bool) (s : MachineState) (origAddr gadgetAddr : Nat),
      spec.StrongBinding → s.btype = .b00 → s.sp % 16 = 0 →
      gadgetAddr ≠ origAddr → (s.gpr x30).addr = gadgetAddr →
      ((s.gpr x30).pacTag = none ∨
       (s.gpr x30).pacTag = some (spec.computePac spec.key origAddr s.sp)) →
      execSeq spec p [.autiasp, .ret] s =
        .error (if spec.fpac then .pacAuthFault else .pacRetFault)) ∧
    (∀ (spec : PacSpec) (p : Bool) (s : MachineState) (spEntry : Nat),
      spec.StrongBinding → s.btype = .b00 → s.sp % 16 = 0 →
      s.sp ≠ spEntry →
      (s.gpr x30).pacTag = some (spec.computePac spec.key (s.gpr x30).addr spEntry) →
      execSeq spec p [.autiasp, .ret] s =
        .error (if spec.fpac then .pacAuthFault else .pacRetFault)) ∧
    -- 7. Negative controls: unaligned SP, BTI call/jump confusion, unguarded gadget, missing AUTIASP
    (∀ (spec : PacSpec) (p : Bool) (reg : Gpr) (s0 : MachineState),
      s0.btype = .b00 → s0.sp % 16 = 0 → 8 ≤ s0.sp → (s0.gpr x30).isCanonical →
      execSeq spec p [.subSp 8, .stpSp x29 x30 0] s0 = .error .spAlignFault ∧
      execSeq spec p [.blr reg, .bti .j] s0 = .error .btiFault ∧
      execSeq spec p [.br x0, .bti .c] s0 = .error .btiFault ∧
      execSeq spec p [.blr reg, .ret] s0 = .error .btiFault ∧
      execSeq spec p [.paciasp, .ret] s0 = .error .pacRetFault) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨encode_decode_pac_bti_hint_roundtrip h, encode_pac_bti_hint_nop_compatible h⟩
  · intro spec p f body s0 hbody halign
    exact execSeq_preserves_sp_align16_all_steps spec p (compileGuardedFunction f body) s0
      (compileGuardedFunction_all_spAligned f body hbody) halign
  · intro spec p f body s0 hvf hbody hbt0 halign0 hsp0 hlr0
    exact guarded_function_end_to_end_sound spec p f body s0 hvf hbody hbt0 halign0 hsp0 hlr0
  · intro spec p f body reg s0 hvf hbody hbt0 halign0 hsp0
    obtain ⟨sEnd, hex, hspE, _, hpcE, hbtE, _, _, _⟩ :=
      indirect_blr_to_guarded_function_sound spec p f body reg s0 hvf hbody hbt0 halign0 hsp0
    exact ⟨sEnd, hex, hspE, hpcE, hbtE⟩
  · intro spec p reg block s0 hbt0 hnotPlt
    exact indirect_br_to_bti_j_target_sound spec p reg block s0 hbt0 hnotPlt
  · intro spec p s origAddr gadgetAddr hsb hbt halign hne haddr htag
    exact pac_rop_tamper_rejected spec p s origAddr gadgetAddr
      (PacSpec.strongBinding_implies_addrCollisionFree spec hsb) hbt halign hne haddr htag
  · intro spec p s spEntry hsb hbt halign hne htag
    exact pac_stack_pivot_rejected spec p s spEntry
      (PacSpec.strongBinding_implies_spModifierSensitive spec hsb) hbt halign hne htag
  · intro spec p reg s0 hbt halign hsp hlr
    exact ⟨(neg_ctrl_unaligned_subSp8_traps_spAlignFault spec p s0 hbt halign hsp).2,
           neg_ctrl_blr_to_bti_j_traps_btiFault spec p reg s0 hbt halign,
           neg_ctrl_br_x0_to_bti_c_traps_btiFault spec p s0 hbt,
           (neg_ctrl_indirect_branch_to_unguarded_gadget_traps spec p reg s0 hbt halign).1,
           neg_ctrl_missing_autiasp_before_ret_traps_pacRetFault spec p s0 hbt halign hlr⟩

end ZedVerify.Arm64PacBtiControlFlowGuardSound

#print axioms ZedVerify.Arm64PacBtiControlFlowGuardSound.arm64_pac_bti_control_flow_guard_master_sound
