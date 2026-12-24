/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Direct Physical-Register Lowering & Alias-Safe Operand Scheduling
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DirectRegAllocAliasSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) modeling the physical x86-64 GPR/XMM register file `RegFile`
  and lowering of 3-address Low-ZIR operations (`add`, `sub`, `mul`, `div`,
  `fadd`, `fsub`, `fmul`, `fdiv`, `select`) into 2-address x86-64 machine
  instructions (`zed/backend/x64_full/x64_fast_lower.zed`,
  `zed/backend/x64_full/x64_fp_lower.zed`, `zed/backend/x64_full/lower_ops.zed`):

    Part 1 — Physical GPR/XMM Register File (`RegFile`) & 5-Case Aliasing Taxonomy
      - `classifyAlias_spec`
      - `agreeOutsideScratch_refl`, `agreeOutsideScratch_symm`, `agreeOutsideScratch_trans`

    Part 2 — Abstract Arithmetic Semantics (`ArithOps`) & 3-Address Low-ZIR Reference Model
      - `u64_add_comm`, `u64_mul_comm`, `u64_neg_sub`
      - `evalLowZir`, `evalBlock`

    Part 3 — 2-Address x86-64 Machine Instruction Semantics (`X64Inst`, `execProg`)
      - `execProg_append`

    Part 4 — Direct Lowering Soundness Across All 5 Register-Aliasing Cases
      - GPR `add`, `mul`, `sub` (scratch-free `sub dst, s0; neg dst` & 1-scratch fix):
          * `lowerAdd_sound`, `lowerAdd_lea_disjoint_sound`
          * `lowerMul_sound`
          * `lowerSubScratchFree_sound`, `lowerSubOneScratch_sound`
          * `lowerGprBin_sound_all_5_cases`
      - Fixed-register `div` (`RAX`/`RDX` + 1-scratch `R10` divisor save):
          * `lowerDiv_sound`
      - Scalar `f64` XMM `fadd`, `fmul`, `fsub`, `fdiv` (0-scratch commutative, 1-scratch non-comm):
          * `lowerFadd_sound`, `lowerFmul_sound`, `lowerFsub_sound`, `lowerFdiv_sound`
          * `lowerXmmBin_sound_all_5_cases`
      - 3-operand `select` (`test` + `cmove`/`cmovne`, scratch-free & 1-scratch):
          * `lowerSelectScratchFree_sound`, `lowerSelectOneScratch_sound`

    Part 5 — Unified Low-ZIR Lowering & Multi-Instruction Block Composition
      - `lowerLowZir_sound` (all 9 ops × all 5 aliasing cases × both `sub` strategies)
      - `lowerBlock_sound` (inductive block-level register-file preservation)

    Part 6 — Explicit Fail-Closed Negative-Control Counterexamples
      - `naiveLowerSub_dst_eq_s1_always_zero`
      - `neg_naive_sub_dst_eq_s1_fails`
      - `neg_comm_swap_sub_fails`
      - `neg_naive_fsub_dst_eq_s1_fails`
      - `neg_naive_fdiv_dst_eq_s1_fails`
      - `neg_naive_select_dst_eq_s0_fails`
      - `neg_naive_select_dst_eq_cond_fails`
      - `neg_naive_div_s1_eq_rax_fails`
      - `neg_scratch_alias_s1_breaks_one_scratch`

    Part 7 — Executable Kernel-Checked `decide` Witnesses & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DirectRegAllocAliasSound.lean
-/

namespace ZedVerify.DirectRegAllocAliasSound

/-! ============================================================================
    Part 1: Physical GPR/XMM Register File (`RegFile`) & 5-Case Aliasing Taxonomy
    ============================================================================ -/

/-- Architectural x86-64 64-bit GPR indices matching `REG` in `zed/backend/x64_full/inst.zed`. -/
abbrev Gpr := Fin 16

/-- Architectural x86-64 128-bit XMM register indices (`xmm0`..`xmm15`). -/
abbrev Xmm := Fin 16

/-- 64-bit general-purpose register word (two's complement modular arithmetic). -/
abbrev Word64 := UInt64

/-- Exact 64-bit IEEE-754 binary64 bit pattern held in the low lane of an XMM register. -/
abbrev F64Bits := UInt64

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

def XMM0  : Xmm := ⟨0, by decide⟩
def XMM1  : Xmm := ⟨1, by decide⟩
def XMM2  : Xmm := ⟨2, by decide⟩
def XMM3  : Xmm := ⟨3, by decide⟩
def XMM14 : Xmm := ⟨14, by decide⟩
def XMM15 : Xmm := ⟨15, by decide⟩

/-- Physical x86-64 register file: 16 GPRs, 16 XMMs, and RFLAGS Zero Flag (`zf`). -/
structure RegFile where
  gpr : Gpr → Word64
  xmm : Xmm → F64Bits
  zf  : Bool

namespace RegFile

def setGpr (rf : RegFile) (r : Gpr) (v : Word64) : RegFile :=
  { rf with gpr := fun r' => if r' = r then v else rf.gpr r' }

def setXmm (rf : RegFile) (x : Xmm) (v : F64Bits) : RegFile :=
  { rf with xmm := fun x' => if x' = x then v else rf.xmm x' }

def setZf (rf : RegFile) (z : Bool) : RegFile :=
  { rf with zf := z }

@[simp] theorem setGpr_same (rf : RegFile) (r : Gpr) (v : Word64) :
    (rf.setGpr r v).gpr r = v := by
  simp [setGpr]

@[simp] theorem setGpr_ne (rf : RegFile) {r r' : Gpr} (h : r' ≠ r) (v : Word64) :
    (rf.setGpr r v).gpr r' = rf.gpr r' := by
  simp [setGpr, h]

@[simp] theorem setGpr_xmm (rf : RegFile) (r : Gpr) (v : Word64) (x : Xmm) :
    (rf.setGpr r v).xmm x = rf.xmm x := rfl

@[simp] theorem setGpr_zf (rf : RegFile) (r : Gpr) (v : Word64) :
    (rf.setGpr r v).zf = rf.zf := rfl

@[simp] theorem setXmm_same (rf : RegFile) (x : Xmm) (v : F64Bits) :
    (rf.setXmm x v).xmm x = v := by
  simp [setXmm]

@[simp] theorem setXmm_ne (rf : RegFile) {x x' : Xmm} (h : x' ≠ x) (v : F64Bits) :
    (rf.setXmm x v).xmm x' = rf.xmm x' := by
  simp [setXmm, h]

@[simp] theorem setXmm_gpr (rf : RegFile) (x : Xmm) (v : F64Bits) (r : Gpr) :
    (rf.setXmm x v).gpr r = rf.gpr r := rfl

@[simp] theorem setXmm_zf (rf : RegFile) (x : Xmm) (v : F64Bits) :
    (rf.setXmm x v).zf = rf.zf := rfl

@[simp] theorem setZf_gpr (rf : RegFile) (z : Bool) (r : Gpr) :
    (rf.setZf z).gpr r = rf.gpr r := rfl

@[simp] theorem setZf_xmm (rf : RegFile) (z : Bool) (x : Xmm) :
    (rf.setZf z).xmm x = rf.xmm x := rfl

@[simp] theorem setZf_same (rf : RegFile) (z : Bool) :
    (rf.setZf z).zf = z := rfl

end RegFile

/-- Two register files agree on all GPRs outside `gprClob` and all XMMs outside `xmmClob`. -/
def AgreeOutside (rf1 rf2 : RegFile) (gprClob : Gpr → Prop) (xmmClob : Xmm → Prop) : Prop :=
  (∀ r, ¬ gprClob r → rf1.gpr r = rf2.gpr r) ∧
  (∀ x, ¬ xmmClob x → rf1.xmm x = rf2.xmm x)

theorem agreeOutside_refl (rf : RegFile) (g : Gpr → Prop) (x : Xmm → Prop) :
    AgreeOutside rf rf g x :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem agreeOutside_symm {rf1 rf2 : RegFile} {g : Gpr → Prop} {x : Xmm → Prop}
    (h : AgreeOutside rf1 rf2 g x) : AgreeOutside rf2 rf1 g x :=
  ⟨fun r hr => (h.1 r hr).symm, fun r hr => (h.2 r hr).symm⟩

theorem agreeOutside_trans {rf1 rf2 rf3 : RegFile} {g : Gpr → Prop} {x : Xmm → Prop}
    (h12 : AgreeOutside rf1 rf2 g x) (h23 : AgreeOutside rf2 rf3 g x) :
    AgreeOutside rf1 rf3 g x :=
  ⟨fun r hr => (h12.1 r hr).trans (h23.1 r hr),
   fun r hr => (h12.2 r hr).trans (h23.2 r hr)⟩

/-- Exact 5-case register-aliasing taxonomy for 3-address binary op `dst := op(s0, s1)`. -/
inductive AliasCase where
  | dstEqS0Only    -- `dst = s0 ∧ dst ≠ s1`
  | dstEqS1Comm    -- `dst = s1 ∧ dst ≠ s0` and `op` is commutative
  | dstEqS1NonComm -- `dst = s1 ∧ dst ≠ s0` and `op` is non-commutative
  | dstEqBoth      -- `dst = s0 ∧ dst = s1`
  | dstDisjoint    -- `dst ≠ s0 ∧ dst ≠ s1`
  deriving DecidableEq, Repr

/-- Total classifier partitioning `(isComm, dst, s0, s1)` into the 5 aliasing cases. -/
def classifyAlias {α : Type} [DecidableEq α] (isComm : Bool) (dst s0 s1 : α) : AliasCase :=
  if dst = s0 then
    if dst = s1 then .dstEqBoth else .dstEqS0Only
  else if dst = s1 then
    if isComm then .dstEqS1Comm else .dstEqS1NonComm
  else
    .dstDisjoint

/-- Exact logical characterization of all 5 cases of `classifyAlias`. -/
theorem classifyAlias_spec {α : Type} [DecidableEq α] (isComm : Bool) (dst s0 s1 : α) :
    match classifyAlias isComm dst s0 s1 with
    | .dstEqS0Only    => dst = s0 ∧ dst ≠ s1
    | .dstEqS1Comm    => dst = s1 ∧ dst ≠ s0 ∧ isComm = true
    | .dstEqS1NonComm => dst = s1 ∧ dst ≠ s0 ∧ isComm = false
    | .dstEqBoth      => dst = s0 ∧ dst = s1
    | .dstDisjoint    => dst ≠ s0 ∧ dst ≠ s1 := by
  unfold classifyAlias
  by_cases h0 : dst = s0
  · rw [ite_eq_left h0]
    by_cases h1 : dst = s1
    · rw [ite_eq_left h1]; exact ⟨h0, h1⟩
    · rw [ite_eq_right h1]; exact ⟨h0, h1⟩
  · rw [ite_eq_right h0]
    by_cases h1 : dst = s1
    · rw [ite_eq_left h1]
      cases isComm
      · exact ⟨h1, h0, rfl⟩
      · exact ⟨h1, h0, rfl⟩
    · rw [ite_eq_right h1]; exact ⟨h0, h1⟩

/-! ============================================================================
    Part 2: Abstract Arithmetic Semantics (`ArithOps`) & 3-Address Low-ZIR Model
    ============================================================================ -/

/-- Abstract semantics for guarded integer division and IEEE-754 scalar `f64` binary ops.
    Commutativity of `fadd` and `fmul` is parameterized explicitly; `fsub`, `fdiv`, and
    `div64` carry zero commutativity assumptions. -/
structure ArithOps where
  div64     : Word64 → Word64 → Word64
  rem64     : Word64 → Word64 → Word64
  fadd      : F64Bits → F64Bits → F64Bits
  fsub      : F64Bits → F64Bits → F64Bits
  fmul      : F64Bits → F64Bits → F64Bits
  fdiv      : F64Bits → F64Bits → F64Bits
  fadd_comm : ∀ a b, fadd a b = fadd b a
  fmul_comm : ∀ a b, fmul a b = fmul b a

/-- Commutativity of 64-bit two's-complement addition (`UInt64`). -/
theorem u64_add_comm (a b : Word64) : a + b = b + a := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  change UInt64.ofBitVec (av + bv) = UInt64.ofBitVec (bv + av)
  rw [BitVec.add_comm]

/-- Commutativity of 64-bit two's-complement multiplication (`UInt64`). -/
theorem u64_mul_comm (a b : Word64) : a * b = b * a := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  change UInt64.ofBitVec (av * bv) = UInt64.ofBitVec (bv * av)
  rw [BitVec.mul_comm]

/-- Exact two's-complement anti-symmetry of subtraction (`-(b - a) = a - b`).
    This algebraic identity justifies the scratch-free `sub dst, s0; neg dst`
    lowering when `dst = s1` for 64-bit integer subtraction. -/
theorem u64_neg_sub (a b : Word64) : -(b - a) = a - b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  change UInt64.ofBitVec (-(bv - av)) = UInt64.ofBitVec (av - bv)
  congr 1
  bv_omega

/-- 3-address Low-ZIR binary operations and 3-operand `select`. -/
inductive LowZirInst where
  | add    (dst s0 s1 : Gpr)
  | sub    (dst s0 s1 : Gpr)
  | mul    (dst s0 s1 : Gpr)
  | div    (dst s0 s1 : Gpr)
  | fadd   (dst s0 s1 : Xmm)
  | fsub   (dst s0 s1 : Xmm)
  | fmul   (dst s0 s1 : Xmm)
  | fdiv   (dst s0 s1 : Xmm)
  | select (dst cond s0 s1 : Gpr)
  deriving DecidableEq, Repr

/-- Reference 3-address Low-ZIR semantics: reads all source operands atomically from
    the input `RegFile`, then writes only the single destination register. -/
def evalLowZir (ops : ArithOps) (rf : RegFile) : LowZirInst → RegFile
  | .add dst s0 s1       => rf.setGpr dst (rf.gpr s0 + rf.gpr s1)
  | .sub dst s0 s1       => rf.setGpr dst (rf.gpr s0 - rf.gpr s1)
  | .mul dst s0 s1       => rf.setGpr dst (rf.gpr s0 * rf.gpr s1)
  | .div dst s0 s1       => rf.setGpr dst (ops.div64 (rf.gpr s0) (rf.gpr s1))
  | .fadd dst s0 s1      => rf.setXmm dst (ops.fadd (rf.xmm s0) (rf.xmm s1))
  | .fsub dst s0 s1      => rf.setXmm dst (ops.fsub (rf.xmm s0) (rf.xmm s1))
  | .fmul dst s0 s1      => rf.setXmm dst (ops.fmul (rf.xmm s0) (rf.xmm s1))
  | .fdiv dst s0 s1      => rf.setXmm dst (ops.fdiv (rf.xmm s0) (rf.xmm s1))
  | .select dst c s0 s1  =>
      rf.setGpr dst (if rf.gpr c != 0 then rf.gpr s0 else rf.gpr s1)

/-- Sequential execution of a basic block of 3-address Low-ZIR instructions. -/
def evalBlock (ops : ArithOps) (rf : RegFile) (blk : List LowZirInst) : RegFile :=
  blk.foldl (evalLowZir ops) rf

/-! ============================================================================
    Part 3: 2-Address x86-64 Machine Instruction Semantics
    ============================================================================ -/

/-- 2-address x86-64 machine instructions emitted by direct-register lowering. -/
inductive X64Inst where
  | movGpr  (dst src : Gpr)
  | addGpr  (dst src : Gpr)
  | subGpr  (dst src : Gpr)
  | imulGpr (dst src : Gpr)
  | negGpr  (dst : Gpr)
  | leaAdd  (dst base idx : Gpr)
  | cqoIdiv (divisor : Gpr)
  | testGpr (r : Gpr)
  | cmovne  (dst src : Gpr)
  | cmove   (dst src : Gpr)
  | movsd   (dst src : Xmm)
  | addsd   (dst src : Xmm)
  | subsd   (dst src : Xmm)
  | mulsd   (dst src : Xmm)
  | divsd   (dst src : Xmm)
  deriving DecidableEq, Repr

/-- Exact single-instruction x86-64 operational semantics.
    Note: `movGpr`, `leaAdd`, `cmovne`, `cmove`, and SSE2 `movsd`/`addsd`/`subsd`/`mulsd`/`divsd`
    strictly preserve `zf` (RFLAGS), matching the x86-64 ISA specification. -/
def execX64 (ops : ArithOps) (rf : RegFile) : X64Inst → RegFile
  | .movGpr dst src      => rf.setGpr dst (rf.gpr src)
  | .addGpr dst src      => rf.setGpr dst (rf.gpr dst + rf.gpr src)
  | .subGpr dst src      => rf.setGpr dst (rf.gpr dst - rf.gpr src)
  | .imulGpr dst src     => rf.setGpr dst (rf.gpr dst * rf.gpr src)
  | .negGpr dst          => rf.setGpr dst (-(rf.gpr dst))
  | .leaAdd dst base idx => rf.setGpr dst (rf.gpr base + rf.gpr idx)
  | .cqoIdiv divisor     =>
      let q := ops.div64 (rf.gpr REG_RAX) (rf.gpr divisor)
      let r := ops.rem64 (rf.gpr REG_RAX) (rf.gpr divisor)
      (rf.setGpr REG_RAX q).setGpr REG_RDX r
  | .testGpr r           => rf.setZf (rf.gpr r == 0)
  | .cmovne dst src      => if !rf.zf then rf.setGpr dst (rf.gpr src) else rf
  | .cmove dst src       => if rf.zf then rf.setGpr dst (rf.gpr src) else rf
  | .movsd dst src       => rf.setXmm dst (rf.xmm src)
  | .addsd dst src       => rf.setXmm dst (ops.fadd (rf.xmm dst) (rf.xmm src))
  | .subsd dst src       => rf.setXmm dst (ops.fsub (rf.xmm dst) (rf.xmm src))
  | .mulsd dst src       => rf.setXmm dst (ops.fmul (rf.xmm dst) (rf.xmm src))
  | .divsd dst src       => rf.setXmm dst (ops.fdiv (rf.xmm dst) (rf.xmm src))

/-- Sequential execution of a 2-address x86-64 instruction stream. -/
def execProg (ops : ArithOps) (rf : RegFile) (prog : List X64Inst) : RegFile :=
  prog.foldl (execX64 ops) rf

theorem execProg_nil (ops : ArithOps) (rf : RegFile) :
    execProg ops rf [] = rf := rfl

theorem execProg_cons (ops : ArithOps) (rf : RegFile) (i : X64Inst) (rest : List X64Inst) :
    execProg ops rf (i :: rest) = execProg ops (execX64 ops rf i) rest := rfl

theorem execProg_append (ops : ArithOps) (rf : RegFile) (p1 p2 : List X64Inst) :
    execProg ops rf (p1 ++ p2) = execProg ops (execProg ops rf p1) p2 := by
  simp [execProg, List.foldl_append]

/-! ============================================================================
    Part 4: Direct Lowering Soundness Across All 5 Register-Aliasing Cases
    ============================================================================ -/

/-! ### 4.1 GPR Binary Ops (`add`, `mul`, `sub`) — Scratch-Free & 1-Scratch Lowerings -/

/-- Direct scratch-free lowering of `add dst, s0, s1` across all 5 aliasing cases. -/
def lowerAdd (dst s0 s1 : Gpr) : List X64Inst :=
  match classifyAlias true dst s0 s1 with
  | .dstEqS0Only    => [.addGpr dst s1]
  | .dstEqBoth      => [.addGpr dst s1]
  | .dstEqS1Comm    => [.addGpr dst s0]
  | .dstEqS1NonComm => [.addGpr dst s0]
  | .dstDisjoint    => [.movGpr dst s0, .addGpr dst s1]

/-- Exact soundness & zero-scratch frame preservation for `lowerAdd`. -/
theorem lowerAdd_sound (ops : ArithOps) (rf : RegFile) (dst s0 s1 : Gpr) :
    AgreeOutside (execProg ops rf (lowerAdd dst s0 s1))
      (evalLowZir ops rf (.add dst s0 s1))
      (fun _ => False) (fun _ => False) := by
  have hcls := classifyAlias_spec true dst s0 s1
  unfold lowerAdd
  cases hcase : classifyAlias true dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqBoth =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1Comm =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _, _⟩
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, u64_add_comm]
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1NonComm =>
    rw [hcase] at hcls
    exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls
    rcases hcls with ⟨h0, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]

/-- Single-instruction `lea dst, [s0 + s1]` lowering for disjoint `add` (matching `x64_fast_lower.zed`). -/
theorem lowerAdd_lea_disjoint_sound (ops : ArithOps) (rf : RegFile) (dst s0 s1 : Gpr) :
    execProg ops rf [.leaAdd dst s0 s1] = evalLowZir ops rf (.add dst s0 s1) := by
  rfl

/-- Direct scratch-free lowering of `mul dst, s0, s1` across all 5 aliasing cases. -/
def lowerMul (dst s0 s1 : Gpr) : List X64Inst :=
  match classifyAlias true dst s0 s1 with
  | .dstEqS0Only    => [.imulGpr dst s1]
  | .dstEqBoth      => [.imulGpr dst s1]
  | .dstEqS1Comm    => [.imulGpr dst s0]
  | .dstEqS1NonComm => [.imulGpr dst s0]
  | .dstDisjoint    => [.movGpr dst s0, .imulGpr dst s1]

/-- Exact soundness & zero-scratch frame preservation for `lowerMul`. -/
theorem lowerMul_sound (ops : ArithOps) (rf : RegFile) (dst s0 s1 : Gpr) :
    AgreeOutside (execProg ops rf (lowerMul dst s0 s1))
      (evalLowZir ops rf (.mul dst s0 s1))
      (fun _ => False) (fun _ => False) := by
  have hcls := classifyAlias_spec true dst s0 s1
  unfold lowerMul
  cases hcase : classifyAlias true dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqBoth =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1Comm =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _, _⟩
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, u64_mul_comm]
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1NonComm =>
    rw [hcase] at hcls
    exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls
    rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]

/-- Scratch-free lowering of non-commutative `sub dst, s0, s1` across all 5 aliasing cases,
    using `sub dst, s0; neg dst` when `dst = s1 ∧ dst ≠ s0`. -/
def lowerSubScratchFree (dst s0 s1 : Gpr) : List X64Inst :=
  match classifyAlias false dst s0 s1 with
  | .dstEqS0Only    => [.subGpr dst s1]
  | .dstEqBoth      => [.subGpr dst s1]
  | .dstEqS1NonComm => [.subGpr dst s0, .negGpr dst]
  | .dstEqS1Comm    => [.subGpr dst s0, .negGpr dst]
  | .dstDisjoint    => [.movGpr dst s0, .subGpr dst s1]

/-- Exact soundness & zero-scratch frame preservation for `lowerSubScratchFree`. -/
theorem lowerSubScratchFree_sound (ops : ArithOps) (rf : RegFile) (dst s0 s1 : Gpr) :
    AgreeOutside (execProg ops rf (lowerSubScratchFree dst s0 s1))
      (evalLowZir ops rf (.sub dst s0 s1))
      (fun _ => False) (fun _ => False) := by
  have hcls := classifyAlias_spec false dst s0 s1
  unfold lowerSubScratchFree
  cases hcase : classifyAlias false dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqBoth =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1NonComm =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _, _⟩
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir]
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1Comm =>
    rw [hcase] at hcls
    exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls
    rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]

/-- 1-scratch lowering of non-commutative `sub dst, s0, s1` across all 5 aliasing cases,
    using `[movGpr scr s0, subGpr scr s1, movGpr dst scr]` when `dst = s1 ∧ dst ≠ s0`
    (matching the scratch-register fallback in `zed/backend/x64_full/x64_fast_lower.zed`). -/
def lowerSubOneScratch (scr dst s0 s1 : Gpr) : List X64Inst :=
  match classifyAlias false dst s0 s1 with
  | .dstEqS0Only    => [.subGpr dst s1]
  | .dstEqBoth      => [.subGpr dst s1]
  | .dstEqS1NonComm => [.movGpr scr s0, .subGpr scr s1, .movGpr dst scr]
  | .dstEqS1Comm    => [.movGpr scr s0, .subGpr scr s1, .movGpr dst scr]
  | .dstDisjoint    => [.movGpr dst s0, .subGpr dst s1]

/-- Exact soundness & frame preservation (outside `scr`) for `lowerSubOneScratch`. -/
theorem lowerSubOneScratch_sound (ops : ArithOps) (rf : RegFile) (scr dst s0 s1 : Gpr)
    (hscr_s1 : scr ≠ s1) :
    AgreeOutside (execProg ops rf (lowerSubOneScratch scr dst s0 s1))
      (evalLowZir ops rf (.sub dst s0 s1))
      (fun r => r = scr) (fun _ => False) := by
  have hcls := classifyAlias_spec false dst s0 s1
  unfold lowerSubOneScratch
  cases hcase : classifyAlias false dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqBoth =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; by_cases hr : r = dst <;> simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1NonComm =>
    rw [hcase] at hcls
    rcases hcls with ⟨rfl, _, _⟩
    have hs1_scr : dst ≠ scr := Ne.symm hscr_s1
    constructor
    · intro r hr_not_scr
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, hs1_scr]
      · simp [execProg, execX64, evalLowZir, hr, hr_not_scr]
    · intro x _; simp [execProg, execX64, evalLowZir]
  | dstEqS1Comm =>
    rw [hcase] at hcls
    exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls
    rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _
      by_cases hr : r = dst
      · subst hr; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hr]
    · intro x _; simp [execProg, execX64, evalLowZir]

/-- Destination-value corollary: `lowerSubOneScratch` always writes the exact difference
    into `dst`, provided `scr ≠ dst` and `scr ≠ s1`. -/
theorem lowerSubOneScratch_dst_exact (ops : ArithOps) (rf : RegFile) (scr dst s0 s1 : Gpr)
    (hscr_dst : scr ≠ dst) (hscr_s1 : scr ≠ s1) :
    (execProg ops rf (lowerSubOneScratch scr dst s0 s1)).gpr dst = rf.gpr s0 - rf.gpr s1 := by
  have h := (lowerSubOneScratch_sound ops rf scr dst s0 s1 hscr_s1).1 dst (Ne.symm hscr_dst)
  simpa [evalLowZir] using h

/-! ### 4.2 Fixed-Register `div` Lowering (`RAX`/`RDX` + 1-Scratch Divisor Save) -/

/-- Alias-safe lowering of 3-address `div dst, s0, s1` into fixed-register `cqo; idiv`.
    Saves divisor `s1` into `scr` BEFORE writing `RAX := s0`, so `s1` may freely alias
    `RAX`, `RDX`, `s0`, or `dst` across all 5 aliasing cases. -/
def lowerDiv (scr dst s0 s1 : Gpr) : List X64Inst :=
  let core : List X64Inst := [.movGpr scr s1, .movGpr REG_RAX s0, .cqoIdiv scr]
  if dst = REG_RAX then core else core ++ [.movGpr dst REG_RAX]

/-- Exact soundness & frame preservation (outside `{RAX, RDX, scr}`) for `lowerDiv`.
    Holds universally across ALL 5 register-aliasing cases of `(dst, s0, s1)`,
    including when `s0`, `s1`, or `dst` alias `RAX` or `RDX`! -/
theorem lowerDiv_sound (ops : ArithOps) (rf : RegFile) (scr dst s0 s1 : Gpr)
    (hscr_rax : scr ≠ REG_RAX) (hscr_s0 : scr ≠ s0) :
    (execProg ops rf (lowerDiv scr dst s0 s1)).gpr dst =
      ops.div64 (rf.gpr s0) (rf.gpr s1) ∧
    AgreeOutside (execProg ops rf (lowerDiv scr dst s0 s1))
      (evalLowZir ops rf (.div dst s0 s1))
      (fun r => r = REG_RAX ∨ r = REG_RDX ∨ r = scr) (fun _ => False) := by
  have hrax_rdx : REG_RAX ≠ REG_RDX := by decide
  have hs0_scr : s0 ≠ scr := Ne.symm hscr_s0
  have hcore_rax :
      (execProg ops rf [.movGpr scr s1, .movGpr REG_RAX s0, .cqoIdiv scr]).gpr REG_RAX =
        ops.div64 (rf.gpr s0) (rf.gpr s1) := by
    simp [execProg, execX64, hrax_rdx, hscr_rax, hs0_scr]
  have hcore_other :
      ∀ r, r ≠ REG_RAX → r ≠ REG_RDX → r ≠ scr →
        (execProg ops rf [.movGpr scr s1, .movGpr REG_RAX s0, .cqoIdiv scr]).gpr r = rf.gpr r := by
    intro r h1 h2 h3
    simp [execProg, execX64, h1, h2, h3]
  unfold lowerDiv
  by_cases hdst : dst = REG_RAX
  · subst hdst
    refine ⟨by simpa using hcore_rax, ?_, ?_⟩
    · intro r hr
      have h1 : r ≠ REG_RAX := fun h => hr (Or.inl h)
      have h2 : r ≠ REG_RDX := fun h => hr (Or.inr (Or.inl h))
      have h3 : r ≠ scr := fun h => hr (Or.inr (Or.inr h))
      simpa [evalLowZir, h1] using hcore_other r h1 h2 h3
    · intro x _; simp [execProg, execX64, evalLowZir]
  · simp only [hdst, ↓reduceIte, execProg_append, execProg_cons, execProg_nil]
    refine ⟨?_, ?_, ?_⟩
    · simp only [execX64, RegFile.setGpr_same]; exact hcore_rax
    · intro r hr
      have h1 : r ≠ REG_RAX := fun h => hr (Or.inl h)
      have h2 : r ≠ REG_RDX := fun h => hr (Or.inr (Or.inl h))
      have h3 : r ≠ scr := fun h => hr (Or.inr (Or.inr h))
      by_cases hrd : r = dst
      · subst hrd; simp only [execX64, evalLowZir, RegFile.setGpr_same]; exact hcore_rax
      · simp only [execX64, evalLowZir, RegFile.setGpr_ne _ hrd]; exact hcore_other r h1 h2 h3
    · intro x _; simp [execX64, evalLowZir]

/-! ### 4.3 Scalar `f64` XMM Binary Ops (`fadd`, `fmul`, `fsub`, `fdiv`) -/

/-- Direct scratch-free lowering of commutative `fadd dst, s0, s1` across all 5 aliasing cases. -/
def lowerFadd (dst s0 s1 : Xmm) : List X64Inst :=
  match classifyAlias true dst s0 s1 with
  | .dstEqS0Only    => [.addsd dst s1]
  | .dstEqBoth      => [.addsd dst s1]
  | .dstEqS1Comm    => [.addsd dst s0]
  | .dstEqS1NonComm => [.addsd dst s0]
  | .dstDisjoint    => [.movsd dst s0, .addsd dst s1]

/-- Exact soundness & zero-scratch frame preservation for `lowerFadd`. -/
theorem lowerFadd_sound (ops : ArithOps) (rf : RegFile) (dst s0 s1 : Xmm) :
    AgreeOutside (execProg ops rf (lowerFadd dst s0 s1))
      (evalLowZir ops rf (.fadd dst s0 s1))
      (fun _ => False) (fun _ => False) := by
  have hcls := classifyAlias_spec true dst s0 s1
  unfold lowerFadd
  cases hcase : classifyAlias true dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqBoth =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqS1Comm =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _, _⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, ops.fadd_comm]
      · simp [execProg, execX64, evalLowZir, hx]
  | dstEqS1NonComm =>
    rw [hcase] at hcls; exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls; rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hx]

/-- Direct scratch-free lowering of commutative `fmul dst, s0, s1` across all 5 aliasing cases. -/
def lowerFmul (dst s0 s1 : Xmm) : List X64Inst :=
  match classifyAlias true dst s0 s1 with
  | .dstEqS0Only    => [.mulsd dst s1]
  | .dstEqBoth      => [.mulsd dst s1]
  | .dstEqS1Comm    => [.mulsd dst s0]
  | .dstEqS1NonComm => [.mulsd dst s0]
  | .dstDisjoint    => [.movsd dst s0, .mulsd dst s1]

/-- Exact soundness & zero-scratch frame preservation for `lowerFmul`. -/
theorem lowerFmul_sound (ops : ArithOps) (rf : RegFile) (dst s0 s1 : Xmm) :
    AgreeOutside (execProg ops rf (lowerFmul dst s0 s1))
      (evalLowZir ops rf (.fmul dst s0 s1))
      (fun _ => False) (fun _ => False) := by
  have hcls := classifyAlias_spec true dst s0 s1
  unfold lowerFmul
  cases hcase : classifyAlias true dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqBoth =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqS1Comm =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _, _⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, ops.fmul_comm]
      · simp [execProg, execX64, evalLowZir, hx]
  | dstEqS1NonComm =>
    rw [hcase] at hcls; exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls; rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hx]

/-- 1-scratch lowering of non-commutative `fsub dst, s0, s1` across all 5 aliasing cases
    (matching `fast_lower_f64_direct` in `zed/backend/x64_full/x64_fp_lower.zed`). -/
def lowerFsub (scr dst s0 s1 : Xmm) : List X64Inst :=
  match classifyAlias false dst s0 s1 with
  | .dstEqS0Only    => [.subsd dst s1]
  | .dstEqBoth      => [.subsd dst s1]
  | .dstEqS1NonComm => [.movsd scr s0, .subsd scr s1, .movsd dst scr]
  | .dstEqS1Comm    => [.movsd scr s0, .subsd scr s1, .movsd dst scr]
  | .dstDisjoint    => [.movsd dst s0, .subsd dst s1]

/-- Exact soundness & frame preservation (outside `scr`) for `lowerFsub`. -/
theorem lowerFsub_sound (ops : ArithOps) (rf : RegFile) (scr dst s0 s1 : Xmm)
    (hscr_s1 : scr ≠ s1) :
    AgreeOutside (execProg ops rf (lowerFsub scr dst s0 s1))
      (evalLowZir ops rf (.fsub dst s0 s1))
      (fun _ => False) (fun x => x = scr) := by
  have hcls := classifyAlias_spec false dst s0 s1
  unfold lowerFsub
  cases hcase : classifyAlias false dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqBoth =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqS1NonComm =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _, _⟩
    have hs1_scr : dst ≠ scr := Ne.symm hscr_s1
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x hx_not_scr
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, hs1_scr]
      · simp [execProg, execX64, evalLowZir, hx, hx_not_scr]
  | dstEqS1Comm =>
    rw [hcase] at hcls; exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls; rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hx]

/-- 1-scratch lowering of non-commutative `fdiv dst, s0, s1` across all 5 aliasing cases. -/
def lowerFdiv (scr dst s0 s1 : Xmm) : List X64Inst :=
  match classifyAlias false dst s0 s1 with
  | .dstEqS0Only    => [.divsd dst s1]
  | .dstEqBoth      => [.divsd dst s1]
  | .dstEqS1NonComm => [.movsd scr s0, .divsd scr s1, .movsd dst scr]
  | .dstEqS1Comm    => [.movsd scr s0, .divsd scr s1, .movsd dst scr]
  | .dstDisjoint    => [.movsd dst s0, .divsd dst s1]

/-- Exact soundness & frame preservation (outside `scr`) for `lowerFdiv`. -/
theorem lowerFdiv_sound (ops : ArithOps) (rf : RegFile) (scr dst s0 s1 : Xmm)
    (hscr_s1 : scr ≠ s1) :
    AgreeOutside (execProg ops rf (lowerFdiv scr dst s0 s1))
      (evalLowZir ops rf (.fdiv dst s0 s1))
      (fun _ => False) (fun x => x = scr) := by
  have hcls := classifyAlias_spec false dst s0 s1
  unfold lowerFdiv
  cases hcase : classifyAlias false dst s0 s1 with
  | dstEqS0Only =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqBoth =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, rfl⟩
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _; by_cases hx : x = dst <;> simp [execProg, execX64, evalLowZir, hx]
  | dstEqS1NonComm =>
    rw [hcase] at hcls; rcases hcls with ⟨rfl, _, _⟩
    have hs1_scr : dst ≠ scr := Ne.symm hscr_s1
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x hx_not_scr
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, hs1_scr]
      · simp [execProg, execX64, evalLowZir, hx, hx_not_scr]
  | dstEqS1Comm =>
    rw [hcase] at hcls; exact False.elim (Bool.noConfusion hcls.2.2)
  | dstDisjoint =>
    rw [hcase] at hcls; rcases hcls with ⟨_, h1⟩
    have h1' : s1 ≠ dst := Ne.symm h1
    constructor
    · intro r _; simp [execProg, execX64, evalLowZir]
    · intro x _
      by_cases hx : x = dst
      · subst hx; simp [execProg, execX64, evalLowZir, h1']
      · simp [execProg, execX64, evalLowZir, hx]

/-! ### 4.4 3-Operand `select (dst, cond, s0, s1)` — Scratch-Free & 1-Scratch Lowerings -/

/-- Universally alias-safe, ZERO-scratch lowering of `select dst, cond, s0, s1`
    (`if cond ≠ 0 then s0 else s1`). Because `test cond, cond` runs FIRST and `mov`
    preserves `zf` (RFLAGS), this handles ALL 15 aliasing partitions of `(dst, cond, s0, s1)`,
    including `dst = cond`, `dst = s0`, `dst = s1`, and `dst = s0 = s1`. -/
def lowerSelectScratchFree (dst cond s0 s1 : Gpr) : List X64Inst :=
  if s0 = s1 then
    if dst = s0 then [] else [.movGpr dst s0]
  else if dst = s0 then
    [.testGpr cond, .cmove dst s1]
  else if dst = s1 then
    [.testGpr cond, .cmovne dst s0]
  else
    [.testGpr cond, .movGpr dst s1, .cmovne dst s0]

/-- Exact soundness & zero-scratch frame preservation for `lowerSelectScratchFree`
    with ZERO aliasing preconditions! -/
theorem lowerSelectScratchFree_sound (ops : ArithOps) (rf : RegFile) (dst cond s0 s1 : Gpr) :
    AgreeOutside (execProg ops rf (lowerSelectScratchFree dst cond s0 s1))
      (evalLowZir ops rf (.select dst cond s0 s1))
      (fun _ => False) (fun _ => False) := by
  unfold lowerSelectScratchFree
  by_cases h01 : s0 = s1
  · subst h01
    by_cases hd0 : dst = s0
    · subst hd0
      constructor
      · intro r _
        by_cases hr : r = dst
        · subst hr; cases hcz : (rf.gpr cond == 0) <;> simp [execProg, evalLowZir, bne, hcz]
        · simp [execProg, evalLowZir, hr]
      · intro x _; simp [execProg, evalLowZir]
    · constructor
      · intro r _
        by_cases hr : r = dst
        · subst hr; cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, bne, hcz, hd0]
        · simp [execProg, execX64, evalLowZir, hr, hd0]
      · intro x _; simp [execProg, execX64, evalLowZir, hd0]
  · simp only [h01, ↓reduceIte]
    by_cases hd0 : dst = s0
    · subst hd0
      constructor
      · intro r _
        by_cases hr : r = dst
        · subst hr
          cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, bne, hcz]
        · cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hr, hcz]
      · intro x _
        cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hcz]
    · simp only [hd0, ↓reduceIte]
      by_cases hd1 : dst = s1
      · subst hd1
        constructor
        · intro r _
          by_cases hr : r = dst
          · subst hr
            cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, bne, hcz]
          · cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hr, hcz]
        · intro x _
          cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hcz]
      · simp only [hd1, ↓reduceIte]
        have hs0_dst : s0 ≠ dst := Ne.symm hd0
        constructor
        · intro r _
          by_cases hr : r = dst
          · subst hr
            cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, bne, hcz, hs0_dst]
          · cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hr, hcz]
        · intro x _
          cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hcz]

/-- 1-scratch lowering of `select dst, cond, s0, s1` (evaluates into `scr`, then copies to `dst`). -/
def lowerSelectOneScratch (scr dst cond s0 s1 : Gpr) : List X64Inst :=
  [.testGpr cond, .movGpr scr s1, .cmovne scr s0, .movGpr dst scr]

/-- Exact soundness & frame preservation (outside `scr`) for `lowerSelectOneScratch`. -/
theorem lowerSelectOneScratch_sound (ops : ArithOps) (rf : RegFile) (scr dst cond s0 s1 : Gpr)
    (hscr_s0 : scr ≠ s0) :
    AgreeOutside (execProg ops rf (lowerSelectOneScratch scr dst cond s0 s1))
      (evalLowZir ops rf (.select dst cond s0 s1))
      (fun r => r = scr) (fun _ => False) := by
  have hs0_scr : s0 ≠ scr := Ne.symm hscr_s0
  unfold lowerSelectOneScratch
  constructor
  · intro r hr_not_scr
    by_cases hr : r = dst
    · subst hr
      cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, bne, hcz, hs0_scr]
    · cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hr, hr_not_scr, hcz]
  · intro x _
    cases hcz : (rf.gpr cond == 0) <;> simp [execProg, execX64, evalLowZir, hcz]

/-! ============================================================================
    Part 5: Unified Low-ZIR Lowering & Multi-Instruction Block Composition
    ============================================================================ -/

/-- Strategy selector for non-commutative integer `sub` when `dst = s1 ∧ dst ≠ s0`. -/
inductive SubStrategy where
  | scratchFreeNeg -- `sub dst, s0; neg dst` (0 scratch registers)
  | oneScratch     -- `mov scr, s0; sub scr, s1; mov dst, scr` (1 scratch register)
  deriving DecidableEq, Repr

/-- Unified alias-safe lowering of all 9 Low-ZIR operations into 2-address x86-64. -/
def lowerLowZir (strat : SubStrategy) (gprScr : Gpr) (xmmScr : Xmm) : LowZirInst → List X64Inst
  | .add dst s0 s1      => lowerAdd dst s0 s1
  | .sub dst s0 s1      =>
      match strat with
      | .scratchFreeNeg => lowerSubScratchFree dst s0 s1
      | .oneScratch     => lowerSubOneScratch gprScr dst s0 s1
  | .mul dst s0 s1      => lowerMul dst s0 s1
  | .div dst s0 s1      => lowerDiv gprScr dst s0 s1
  | .fadd dst s0 s1     => lowerFadd dst s0 s1
  | .fsub dst s0 s1     => lowerFsub xmmScr dst s0 s1
  | .fmul dst s0 s1     => lowerFmul dst s0 s1
  | .fdiv dst s0 s1     => lowerFdiv xmmScr dst s0 s1
  | .select dst c s0 s1 => lowerSelectScratchFree dst c s0 s1

/-- Reserved scratch GPR predicate for unified lowering (`RAX`, `RDX`, and `gprScr`). -/
def isGprScratch (gprScr : Gpr) (r : Gpr) : Prop :=
  r = REG_RAX ∨ r = REG_RDX ∨ r = gprScr

/-- Reserved scratch XMM predicate for unified lowering (`xmmScr`). -/
def isXmmScratch (xmmScr : Xmm) (x : Xmm) : Prop :=
  x = xmmScr

/-- Register-allocator reservation invariant: allocated operands and destinations of
    an instruction do not collide with the reserved scratch registers. -/
def ScratchDisjoint (gprScr : Gpr) (xmmScr : Xmm) : LowZirInst → Prop
  | .add dst s0 s1      => ¬ isGprScratch gprScr dst ∧ ¬ isGprScratch gprScr s0 ∧ ¬ isGprScratch gprScr s1
  | .sub dst s0 s1      => ¬ isGprScratch gprScr dst ∧ ¬ isGprScratch gprScr s0 ∧ ¬ isGprScratch gprScr s1
  | .mul dst s0 s1      => ¬ isGprScratch gprScr dst ∧ ¬ isGprScratch gprScr s0 ∧ ¬ isGprScratch gprScr s1
  | .div dst s0 s1      => ¬ isGprScratch gprScr dst ∧ ¬ isGprScratch gprScr s0 ∧ ¬ isGprScratch gprScr s1
  | .fadd dst s0 s1     => ¬ isXmmScratch xmmScr dst ∧ ¬ isXmmScratch xmmScr s0 ∧ ¬ isXmmScratch xmmScr s1
  | .fsub dst s0 s1     => ¬ isXmmScratch xmmScr dst ∧ ¬ isXmmScratch xmmScr s0 ∧ ¬ isXmmScratch xmmScr s1
  | .fmul dst s0 s1     => ¬ isXmmScratch xmmScr dst ∧ ¬ isXmmScratch xmmScr s0 ∧ ¬ isXmmScratch xmmScr s1
  | .fdiv dst s0 s1     => ¬ isXmmScratch xmmScr dst ∧ ¬ isXmmScratch xmmScr s0 ∧ ¬ isXmmScratch xmmScr s1
  | .select dst c s0 s1 =>
      ¬ isGprScratch gprScr dst ∧ ¬ isGprScratch gprScr c ∧
      ¬ isGprScratch gprScr s0  ∧ ¬ isGprScratch gprScr s1

/-- Helper: monotonic weakening of `AgreeOutside` when clobber sets grow. -/
theorem agreeOutside_weaken {rf1 rf2 : RegFile}
    {g1 g2 : Gpr → Prop} {x1 x2 : Xmm → Prop}
    (h : AgreeOutside rf1 rf2 g1 x1)
    (hg : ∀ r, g1 r → g2 r) (hx : ∀ x, x1 x → x2 x) :
    AgreeOutside rf1 rf2 g2 x2 :=
  ⟨fun r hr => h.1 r (fun h1 => hr (hg r h1)),
   fun x hx' => h.2 x (fun h1 => hx' (hx x h1))⟩

/-- Master single-instruction soundness theorem:
    For ALL 9 Low-ZIR operations (`add, sub, mul, div, fadd, fsub, fmul, fdiv, select`),
    BOTH `sub` lowering strategies, and ALL 5 register-aliasing cases, direct lowering
    preserves exact architectural register-file semantics on all non-scratch registers. -/
theorem lowerLowZir_sound (ops : ArithOps) (strat : SubStrategy)
    (gprScr : Gpr) (xmmScr : Xmm)
    (hscr_rax : gprScr ≠ REG_RAX)
    (rf : RegFile) (inst : LowZirInst)
    (hdisj : ScratchDisjoint gprScr xmmScr inst) :
    AgreeOutside (execProg ops rf (lowerLowZir strat gprScr xmmScr inst))
      (evalLowZir ops rf inst)
      (isGprScratch gprScr) (isXmmScratch xmmScr) := by
  cases inst with
  | add dst s0 s1 =>
    exact agreeOutside_weaken (lowerAdd_sound ops rf dst s0 s1)
      (fun _ h => False.elim h) (fun _ h => False.elim h)
  | sub dst s0 s1 =>
    cases strat with
    | scratchFreeNeg =>
      exact agreeOutside_weaken (lowerSubScratchFree_sound ops rf dst s0 s1)
        (fun _ h => False.elim h) (fun _ h => False.elim h)
    | oneScratch =>
      have hscr_s1 : gprScr ≠ s1 := fun heq => hdisj.2.2 (Or.inr (Or.inr heq.symm))
      exact agreeOutside_weaken (lowerSubOneScratch_sound ops rf gprScr dst s0 s1 hscr_s1)
        (fun _ h => Or.inr (Or.inr h)) (fun _ h => False.elim h)
  | mul dst s0 s1 =>
    exact agreeOutside_weaken (lowerMul_sound ops rf dst s0 s1)
      (fun _ h => False.elim h) (fun _ h => False.elim h)
  | div dst s0 s1 =>
    have hscr_s0 : gprScr ≠ s0 := fun heq => hdisj.2.1 (Or.inr (Or.inr heq.symm))
    exact agreeOutside_weaken
      (lowerDiv_sound ops rf gprScr dst s0 s1 hscr_rax hscr_s0).2
      (fun _ h => h) (fun _ h => False.elim h)
  | fadd dst s0 s1 =>
    exact agreeOutside_weaken (lowerFadd_sound ops rf dst s0 s1)
      (fun _ h => False.elim h) (fun _ h => False.elim h)
  | fsub dst s0 s1 =>
    have hscr_s1 : xmmScr ≠ s1 := fun heq => hdisj.2.2 heq.symm
    exact agreeOutside_weaken (lowerFsub_sound ops rf xmmScr dst s0 s1 hscr_s1)
      (fun _ h => False.elim h) (fun _ h => h)
  | fmul dst s0 s1 =>
    exact agreeOutside_weaken (lowerFmul_sound ops rf dst s0 s1)
      (fun _ h => False.elim h) (fun _ h => False.elim h)
  | fdiv dst s0 s1 =>
    have hscr_s1 : xmmScr ≠ s1 := fun heq => hdisj.2.2 heq.symm
    exact agreeOutside_weaken (lowerFdiv_sound ops rf xmmScr dst s0 s1 hscr_s1)
      (fun _ h => False.elim h) (fun _ h => h)
  | select dst c s0 s1 =>
    exact agreeOutside_weaken (lowerSelectScratchFree_sound ops rf dst c s0 s1)
      (fun _ h => False.elim h) (fun _ h => False.elim h)

/-- Congruence of `evalLowZir` under agreement on all non-scratch registers. -/
theorem evalLowZir_congr (ops : ArithOps) (gprScr : Gpr) (xmmScr : Xmm)
    {rf1 rf2 : RegFile} (hagree : AgreeOutside rf1 rf2 (isGprScratch gprScr) (isXmmScratch xmmScr))
    (inst : LowZirInst) (hdisj : ScratchDisjoint gprScr xmmScr inst) :
    AgreeOutside (evalLowZir ops rf1 inst) (evalLowZir ops rf2 inst)
      (isGprScratch gprScr) (isXmmScratch xmmScr) := by
  cases inst with
  | add dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; by_cases hrd : r = dst
      · subst hrd; simp [evalLowZir, hagree.1 s0 hs0, hagree.1 s1 hs1]
      · simp [evalLowZir, hrd, hagree.1 r hr]
    · intro x hx; simp [evalLowZir, hagree.2 x hx]
  | sub dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; by_cases hrd : r = dst
      · subst hrd; simp [evalLowZir, hagree.1 s0 hs0, hagree.1 s1 hs1]
      · simp [evalLowZir, hrd, hagree.1 r hr]
    · intro x hx; simp [evalLowZir, hagree.2 x hx]
  | mul dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; by_cases hrd : r = dst
      · subst hrd; simp [evalLowZir, hagree.1 s0 hs0, hagree.1 s1 hs1]
      · simp [evalLowZir, hrd, hagree.1 r hr]
    · intro x hx; simp [evalLowZir, hagree.2 x hx]
  | div dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; by_cases hrd : r = dst
      · subst hrd; simp [evalLowZir, hagree.1 s0 hs0, hagree.1 s1 hs1]
      · simp [evalLowZir, hrd, hagree.1 r hr]
    · intro x hx; simp [evalLowZir, hagree.2 x hx]
  | fadd dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; simp [evalLowZir, hagree.1 r hr]
    · intro x hx; by_cases hxd : x = dst
      · subst hxd; simp [evalLowZir, hagree.2 s0 hs0, hagree.2 s1 hs1]
      · simp [evalLowZir, hxd, hagree.2 x hx]
  | fsub dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; simp [evalLowZir, hagree.1 r hr]
    · intro x hx; by_cases hxd : x = dst
      · subst hxd; simp [evalLowZir, hagree.2 s0 hs0, hagree.2 s1 hs1]
      · simp [evalLowZir, hxd, hagree.2 x hx]
  | fmul dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; simp [evalLowZir, hagree.1 r hr]
    · intro x hx; by_cases hxd : x = dst
      · subst hxd; simp [evalLowZir, hagree.2 s0 hs0, hagree.2 s1 hs1]
      · simp [evalLowZir, hxd, hagree.2 x hx]
  | fdiv dst s0 s1 =>
    rcases hdisj with ⟨_, hs0, hs1⟩
    constructor
    · intro r hr; simp [evalLowZir, hagree.1 r hr]
    · intro x hx; by_cases hxd : x = dst
      · subst hxd; simp [evalLowZir, hagree.2 s0 hs0, hagree.2 s1 hs1]
      · simp [evalLowZir, hxd, hagree.2 x hx]
  | select dst c s0 s1 =>
    rcases hdisj with ⟨_, hc, hs0, hs1⟩
    constructor
    · intro r hr; by_cases hrd : r = dst
      · subst hrd; simp [evalLowZir, hagree.1 c hc, hagree.1 s0 hs0, hagree.1 s1 hs1]
      · simp [evalLowZir, hrd, hagree.1 r hr]
    · intro x hx; simp [evalLowZir, hagree.2 x hx]

/-- Lowering an entire basic block of 3-address Low-ZIR instructions. -/
def lowerBlock (strat : SubStrategy) (gprScr : Gpr) (xmmScr : Xmm)
    (blk : List LowZirInst) : List X64Inst :=
  (blk.map (lowerLowZir strat gprScr xmmScr)).flatten

/-- End-to-end basic-block soundness theorem by structural induction:
    Lowering an arbitrary sequence of scratch-disjoint Low-ZIR instructions preserves
    exact architectural register-file state across all non-scratch GPR and XMM registers. -/
theorem lowerBlock_sound (ops : ArithOps) (strat : SubStrategy)
    (gprScr : Gpr) (xmmScr : Xmm)
    (hscr_rax : gprScr ≠ REG_RAX)
    (blk : List LowZirInst)
    (hblk : ∀ inst ∈ blk, ScratchDisjoint gprScr xmmScr inst)
    {rf_lo rf_hi : RegFile}
    (hinit : AgreeOutside rf_lo rf_hi (isGprScratch gprScr) (isXmmScratch xmmScr)) :
    AgreeOutside (execProg ops rf_lo (lowerBlock strat gprScr xmmScr blk))
      (evalBlock ops rf_hi blk)
      (isGprScratch gprScr) (isXmmScratch xmmScr) := by
  induction blk generalizing rf_lo rf_hi with
  | nil =>
    simpa [lowerBlock, evalBlock, execProg] using hinit
  | cons inst rest ih =>
    have hinst : ScratchDisjoint gprScr xmmScr inst := hblk inst (List.Mem.head rest)
    have hrest : ∀ i ∈ rest, ScratchDisjoint gprScr xmmScr i :=
      fun i hi => hblk i (List.Mem.tail inst hi)
    have hstep1 := lowerLowZir_sound ops strat gprScr xmmScr hscr_rax rf_lo inst hinst
    have hstep2 := evalLowZir_congr ops gprScr xmmScr hinit inst hinst
    have hmid := agreeOutside_trans hstep1 hstep2
    have hflat : lowerBlock strat gprScr xmmScr (inst :: rest) =
        lowerLowZir strat gprScr xmmScr inst ++ lowerBlock strat gprScr xmmScr rest := rfl
    rw [hflat, execProg_append]
    exact ih hrest hmid

/-! ============================================================================
    Part 6: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Concrete `ArithOps` witness instance used for counterexamples and `decide` tests. -/
def concreteOps : ArithOps where
  div64     := fun a b => if b == 0 then 0 else a / b
  rem64     := fun a b => if b == 0 then 0 else a % b
  fadd      := fun a b => a + b
  fsub      := fun a b => a - b
  fmul      := fun a b => a * b
  fdiv      := fun a b => if b == 0 then 0 else a / b
  fadd_comm := u64_add_comm
  fmul_comm := u64_mul_comm

/-- Naive 2-address lowering of `sub dst, s0, s1`: `mov dst, s0; sub dst, s1`. -/
def naiveLowerSub (dst s0 s1 : Gpr) : List X64Inst :=
  [.movGpr dst s0, .subGpr dst s1]

/-- Universal failure theorem: whenever `dst = s1`, naive `mov dst, s0; sub dst, s1`
    clobbers `s1` with `s0` before the subtraction and ALWAYS produces `0`! -/
theorem naiveLowerSub_dst_eq_s1_always_zero (ops : ArithOps) (rf : RegFile) (dst s0 : Gpr) :
    (execProg ops rf (naiveLowerSub dst s0 dst)).gpr dst = 0 := by
  simp [naiveLowerSub, execProg, execX64]

/-- Explicit counterexample #1: naive `mov dst, s0; sub dst, s1` fails when `dst = s1`
    (`RCX = 10, RBX = 3`, expected `10 - 3 = 7`, naive computes `0`). -/
theorem neg_naive_sub_dst_eq_s1_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf (naiveLowerSub REG_RBX REG_RCX REG_RBX)).gpr REG_RBX ≠
      (evalLowZir concreteOps rf (.sub REG_RBX REG_RCX REG_RBX)).gpr REG_RBX := by
  let rf : RegFile := {
    gpr := fun r => if r = REG_RCX then 10 else if r = REG_RBX then 3 else 0,
    xmm := fun _ => 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Explicit counterexample #2: wrongly treating `sub` as commutative (`sub dst, s0`
    when `dst = s1`) yields `3 - 10 = 2^64 - 7 ≠ 7`. -/
theorem neg_comm_swap_sub_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf [.subGpr REG_RBX REG_RCX]).gpr REG_RBX ≠
      (evalLowZir concreteOps rf (.sub REG_RBX REG_RCX REG_RBX)).gpr REG_RBX := by
  let rf : RegFile := {
    gpr := fun r => if r = REG_RCX then 10 else if r = REG_RBX then 3 else 0,
    xmm := fun _ => 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Explicit counterexample #3: naive `movsd dst, s0; subsd dst, s1` fails when `dst = s1`. -/
theorem neg_naive_fsub_dst_eq_s1_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf [.movsd XMM1 XMM0, .subsd XMM1 XMM1]).xmm XMM1 ≠
      (evalLowZir concreteOps rf (.fsub XMM1 XMM0 XMM1)).xmm XMM1 := by
  let rf : RegFile := {
    gpr := fun _ => 0,
    xmm := fun x => if x = XMM0 then 10 else if x = XMM1 then 3 else 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Explicit counterexample #4: naive `movsd dst, s0; divsd dst, s1` fails when `dst = s1`
    (`XMM0 = 20, XMM1 = 4`, expected `5`, naive computes `20 / 20 = 1`). -/
theorem neg_naive_fdiv_dst_eq_s1_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf [.movsd XMM1 XMM0, .divsd XMM1 XMM1]).xmm XMM1 ≠
      (evalLowZir concreteOps rf (.fdiv XMM1 XMM0 XMM1)).xmm XMM1 := by
  let rf : RegFile := {
    gpr := fun _ => 0,
    xmm := fun x => if x = XMM0 then 20 else if x = XMM1 then 4 else 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Naive `select` lowering: `mov dst, s1; test cond, cond; cmovne dst, s0`. -/
def naiveLowerSelect (dst cond s0 s1 : Gpr) : List X64Inst :=
  [.movGpr dst s1, .testGpr cond, .cmovne dst s0]

/-- Explicit counterexample #5: naive `select` fails when `dst = s0` (clobbers true-arm `s0`
    before `cmovne`). -/
theorem neg_naive_select_dst_eq_s0_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf (naiveLowerSelect REG_RBX REG_RCX REG_RBX REG_RSI)).gpr REG_RBX ≠
      (evalLowZir concreteOps rf (.select REG_RBX REG_RCX REG_RBX REG_RSI)).gpr REG_RBX := by
  let rf : RegFile := {
    gpr := fun r =>
      if r = REG_RCX then 1
      else if r = REG_RBX then 42
      else if r = REG_RSI then 99
      else 0,
    xmm := fun _ => 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Explicit counterexample #6: naive `select` fails when `dst = cond` (clobbers `cond`
    with `s1 = 0` before `test cond, cond`). -/
theorem neg_naive_select_dst_eq_cond_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf (naiveLowerSelect REG_RCX REG_RCX REG_RBX REG_RSI)).gpr REG_RCX ≠
      (evalLowZir concreteOps rf (.select REG_RCX REG_RCX REG_RBX REG_RSI)).gpr REG_RCX := by
  let rf : RegFile := {
    gpr := fun r =>
      if r = REG_RCX then 1
      else if r = REG_RBX then 42
      else if r = REG_RSI then 0
      else 0,
    xmm := fun _ => 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Explicit counterexample #7: naive `div` without saving divisor into scratch fails
    when `s1 = REG_RAX` (loading dividend `s0` into `RAX` clobbers divisor `s1`). -/
theorem neg_naive_div_s1_eq_rax_fails :
    ∃ rf : RegFile,
      (execProg concreteOps rf [.movGpr REG_RAX REG_RBX, .cqoIdiv REG_RAX, .movGpr REG_RCX REG_RAX]).gpr REG_RCX ≠
      (evalLowZir concreteOps rf (.div REG_RCX REG_RBX REG_RAX)).gpr REG_RCX := by
  let rf : RegFile := {
    gpr := fun r => if r = REG_RBX then 20 else if r = REG_RAX then 4 else 0,
    xmm := fun _ => 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-- Explicit counterexample #8: violating `scr ≠ s1` breaks `lowerSubOneScratch`
    (`mov scr, s0` clobbers `s1` before `sub scr, s1`). -/
theorem neg_scratch_alias_s1_breaks_one_scratch :
    ∃ rf : RegFile,
      (execProg concreteOps rf (lowerSubOneScratch REG_RBX REG_RBX REG_RCX REG_RBX)).gpr REG_RBX ≠
      (evalLowZir concreteOps rf (.sub REG_RBX REG_RCX REG_RBX)).gpr REG_RBX := by
  let rf : RegFile := {
    gpr := fun r => if r = REG_RCX then 10 else if r = REG_RBX then 3 else 0,
    xmm := fun _ => 0,
    zf  := false
  }
  refine ⟨rf, ?_⟩
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked `decide` Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

private def sampleRf : RegFile where
  gpr := fun r =>
    if r = REG_RBX then 10
    else if r = REG_RCX then 3
    else if r = REG_RSI then 7
    else if r = REG_RDI then 1
    else if r = REG_R8  then 0
    else 42
  xmm := fun x =>
    if x = XMM0 then 20
    else if x = XMM1 then 4
    else if x = XMM2 then 9
    else 100
  zf := false

theorem witness_all_5_alias_cases_sub_scratchfree :
    -- 1. dst = s0 only
    (execProg concreteOps sampleRf (lowerSubScratchFree REG_RBX REG_RBX REG_RCX)).gpr REG_RBX = 7 ∧
    -- 2. dst = s1 non-comm (RBX := RCX - RBX = 3 - 10)
    (execProg concreteOps sampleRf (lowerSubScratchFree REG_RBX REG_RCX REG_RBX)).gpr REG_RBX = (3 - 10 : Word64) ∧
    -- 3. dst = s0 = s1
    (execProg concreteOps sampleRf (lowerSubScratchFree REG_RBX REG_RBX REG_RBX)).gpr REG_RBX = 0 ∧
    -- 4. dst disjoint
    (execProg concreteOps sampleRf (lowerSubScratchFree REG_RSI REG_RBX REG_RCX)).gpr REG_RSI = 7 := by
  decide

theorem witness_all_5_alias_cases_add_and_onescratch_sub :
    -- dst = s1 commutative add
    (execProg concreteOps sampleRf (lowerAdd REG_RCX REG_RBX REG_RCX)).gpr REG_RCX = 13 ∧
    -- dst = s1 non-comm 1-scratch sub (using R10)
    (execProg concreteOps sampleRf (lowerSubOneScratch REG_R10 REG_RCX REG_RBX REG_RCX)).gpr REG_RCX = 7 ∧
    -- div with dst = s1 = RAX, s0 = RBX (10 / 42 = 0) and div with RBX / RCX (10 / 3 = 3)
    (execProg concreteOps sampleRf (lowerDiv REG_R10 REG_RCX REG_RBX REG_RCX)).gpr REG_RCX = 3 ∧
    -- fsub with dst = s1 (XMM1 := XMM0 - XMM1 = 20 - 4 = 16) using XMM15
    (execProg concreteOps sampleRf (lowerFsub XMM15 XMM1 XMM0 XMM1)).xmm XMM1 = 16 ∧
    -- fdiv with dst = s1 (XMM1 := XMM0 / XMM1 = 20 / 4 = 5) using XMM15
    (execProg concreteOps sampleRf (lowerFdiv XMM15 XMM1 XMM0 XMM1)).xmm XMM1 = 5 ∧
    -- select with dst = cond = RDI (cond=1 => s0=RBX=10)
    (execProg concreteOps sampleRf (lowerSelectScratchFree REG_RDI REG_RDI REG_RBX REG_RCX)).gpr REG_RDI = 10 ∧
    -- select with dst = s0 = RBX, cond = R8 (=0 => s1=RCX=3)
    (execProg concreteOps sampleRf (lowerSelectScratchFree REG_RBX REG_R8 REG_RBX REG_RCX)).gpr REG_RBX = 3 := by
  decide

/-- info: 'ZedVerify.DirectRegAllocAliasSound.classifyAlias_spec' does not depend on any axioms -/
#guard_msgs in #print axioms classifyAlias_spec

/-- info: 'ZedVerify.DirectRegAllocAliasSound.u64_neg_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms u64_neg_sub

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerAdd_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerMul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerMul_sound

/--
info: 'ZedVerify.DirectRegAllocAliasSound.lowerSubScratchFree_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lowerSubScratchFree_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerSubOneScratch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerSubOneScratch_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerDiv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerDiv_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerFadd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerFadd_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerFmul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerFmul_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerFsub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerFsub_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerFdiv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerFdiv_sound

/--
info: 'ZedVerify.DirectRegAllocAliasSound.lowerSelectScratchFree_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lowerSelectScratchFree_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerLowZir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerLowZir_sound

/-- info: 'ZedVerify.DirectRegAllocAliasSound.lowerBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerBlock_sound

/--
info: 'ZedVerify.DirectRegAllocAliasSound.naiveLowerSub_dst_eq_s1_always_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms naiveLowerSub_dst_eq_s1_always_zero

/--
info: 'ZedVerify.DirectRegAllocAliasSound.neg_naive_sub_dst_eq_s1_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_naive_sub_dst_eq_s1_fails

end ZedVerify.DirectRegAllocAliasSound
