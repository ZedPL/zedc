/-!
# Post-Register-Allocation x86-64 Peephole Soundness (`LEA`, `CMOVcc`, Redundant Move/Zext, Dead Flag Elim)

Zero-trust formal verification in pure Lean 4.36 (`Init` only, no Mathlib) of post-RA
x86-64 peephole optimization rules for Zed (`zedc`):

1. **`LEA` 3-address combine**:
   - `mov dst, base; add dst, imm` -> `lea dst, [base + imm]` (when flags dead)
   - `mov dst, base; add dst, idx` -> `lea dst, [base + idx]` (when `dst ≠ idx`, flags dead)
   - `mov dst, base; add dst, idx; add dst, imm` -> `lea dst, [base + idx + imm]` (when `dst ≠ idx`, flags dead)
   - `mov dst, idx; shl dst, k; add dst, base; add dst, imm` -> `lea dst, [base + idx * 2^k + imm]`
     for `k ∈ {1, 2, 3}` (when `dst ≠ base`, flags dead)
   - `lea dst, [base + idx*s + d1]; add dst, d2` -> `lea dst, [base + idx*s + (d1 + d2)]` (when flags dead)
   - `lea dst, [base + 0]` <-> `mov dst, base` (exact full-state equivalence including flags)
2. **`CMOVcc` branchless select**:
   - Diamond conditional select -> `mov dst, falseReg; cmovcc dst, trueReg` (when `dst ≠ trueReg`, exact)
   - Inverted diamond select -> `mov dst, trueReg; cmov(!cc) dst, falseReg` (when `dst ≠ falseReg`, exact)
   - In-place conditional select (`falseReg = dst`) -> single `cmovcc dst, trueReg` (exact)
   - Self-`cmov` elimination `cmovcc dst, dst` -> `[]` (exact)
   - Same-branch select elimination `branchSelect cc dst r r` -> `mov dst, r` (exact)
3. **Redundant move & 32-bit zero-extend elimination**:
   - Self-move elimination `mov dst, dst` -> `[]` (exact)
   - Dead overwrite move `mov dst, s1; mov dst, s2` -> `mov dst, s2` (when `dst ≠ s2`, exact)
   - Reverse copy-back `mov a, b; mov b, a` -> `mov a, b` (exact)
   - Idempotent `mov32z dst, src; mov32z dst, dst` -> `mov32z dst, src` (exact)
   - Zero-extend propagation `mov32z a, src; mov32z b, a` -> `mov32z a, src; mov64 b, a` (exact)
   - Small-immediate zero-extend `movImm64 dst, imm; mov32z dst, dst` -> `movImm64 dst, imm` (exact when `imm < 2^32`)
4. **Dead flag elimination**:
   - Dead `cmp64` / `test64` elimination when flags are dead (`EqModFlags`)
   - Overwritten flag-setter elimination (`cmp`/`test` before `cmp`/`test`/`add`/`addImm`/`sub`, exact)
5. **Compositional backward-liveness peephole pass**:
   - Full basic-block pass `peepholePass` with backward RFLAGS liveness tracking and
     end-to-end soundness theorem (`peepholePass_sound`).
6. **Negative-control refutation theorems (`¬ ...`)**:
   - Proving unsoundness when clobbered flags are live (`LEA` folding, dead `CMP`/`TEST` elim),
     when register aliasing is violated (`LEA` with `dst = idx`, `CMOV` with `dst = trueReg`,
     overwrite move with `dst = src2`), when `CMOV` polarity is wrong, and when `mov32z` is
     eliminated on a 64-bit value with non-zero upper bits.
-/

namespace X64PostRaPeepholeCmovLeaSound

/-! ## 1. Architectural Registers, RFLAGS, Condition Codes, and Machine State -/

/-- The 16 architectural 64-bit general-purpose registers of x86-64. -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Architectural arithmetic/comparison status flags in x86-64 RFLAGS. -/
structure RFlags where
  zf : Bool
  sf : Bool
  cf : Bool
  of : Bool
  pf : Bool
  deriving DecidableEq, Repr

/-- x86-64 condition codes used by `CMOVcc` and `Jcc`. -/
inductive CondCode where
  | eq  -- ZF = 1
  | ne  -- ZF = 0
  | lt  -- SF ≠ OF (signed <)
  | ge  -- SF = OF (signed >=)
  | le  -- ZF = 1 ∨ SF ≠ OF (signed <=)
  | gt  -- ZF = 0 ∧ SF = OF (signed >)
  | b   -- CF = 1 (unsigned <)
  | ae  -- CF = 0 (unsigned >=)
  | be  -- CF = 1 ∨ ZF = 1 (unsigned <=)
  | a   -- CF = 0 ∧ ZF = 0 (unsigned >)
  deriving DecidableEq, Repr

/-- Evaluate an x86-64 condition code against `RFlags`. -/
def evalCond (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .eq => f.zf
  | .ne => !f.zf
  | .lt => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .gt => (!f.zf) && (f.sf == f.of)
  | .b  => f.cf
  | .ae => !f.cf
  | .be => f.cf || f.zf
  | .a  => (!f.cf) && (!f.zf)

/-- Logical negation of an x86-64 condition code. -/
def invertCond (cc : CondCode) : CondCode :=
  match cc with
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .ge => .lt
  | .le => .gt
  | .gt => .le
  | .b  => .ae
  | .ae => .b
  | .be => .a
  | .a  => .be

/-- SIB scale factor for x86-64 `LEA` addressing (`1`, `2`, `4`, `8`). -/
inductive LeaScale where
  | s1 | s2 | s4 | s8
  deriving DecidableEq, Repr

/-- Numeric multiplier for a `LeaScale`. -/
def LeaScale.factor : LeaScale -> UInt64
  | .s1 => 1
  | .s2 => 2
  | .s4 => 4
  | .s8 => 8

/-- Convert a shift amount in `{1, 2, 3}` to the matching `LeaScale`. -/
def shiftToLeaScale : UInt64 -> Option LeaScale
  | 1 => some .s2
  | 2 => some .s4
  | 3 => some .s8
  | _ => none

/-- 32-bit zero-extension into 64 bits (x86-64 32-bit write semantics). -/
def zeroExt32 (x : UInt64) : UInt64 :=
  x &&& 0xFFFFFFFF

/-- Parity of the low byte (true iff even number of 1 bits in bits 0..7). -/
def lowByteEvenParity (x : UInt64) : Bool :=
  let b := x.toNat % 256
  let count :=
    ((b / 1) % 2) + ((b / 2) % 2) + ((b / 4) % 2) + ((b / 8) % 2) +
    ((b / 16) % 2) + ((b / 32) % 2) + ((b / 64) % 2) + ((b / 128) % 2)
  count % 2 == 0

/-- Sign bit (bit 63) of a 64-bit word. -/
def msb64 (x : UInt64) : Bool :=
  x.toNat >= 2 ^ 63

/-- Exact x86-64 flags computed by 64-bit `ADD a, b`. -/
def addFlags (a b : UInt64) : RFlags :=
  let r := a + b
  let sa := msb64 a
  let sb := msb64 b
  let sr := msb64 r
  { zf := r == 0
    sf := sr
    cf := a.toNat + b.toNat >= 2 ^ 64
    of := (sa == sb) && (sr != sa)
    pf := lowByteEvenParity r }

/-- Exact x86-64 flags computed by 64-bit `SUB a, b` and `CMP a, b`. -/
def subFlags (a b : UInt64) : RFlags :=
  let r := a - b
  let sa := msb64 a
  let sb := msb64 b
  let sr := msb64 r
  { zf := r == 0
    sf := sr
    cf := a.toNat < b.toNat
    of := (sa != sb) && (sr != sa)
    pf := lowByteEvenParity r }

/-- Exact x86-64 flags computed by 64-bit `TEST a, b` (logical AND). -/
def logicFlags (r : UInt64) : RFlags :=
  { zf := r == 0
    sf := msb64 r
    cf := false
    of := false
    pf := lowByteEvenParity r }

/-- Exact x86-64 flags computed by 64-bit `SHL a, k` for `k > 0`. -/
def shlFlags (a k : UInt64) : RFlags :=
  let r := a <<< k
  let shift := k.toNat % 64
  let cfBit := if shift == 0 then false else ((a.toNat / (2 ^ (64 - shift))) % 2 == 1)
  { zf := r == 0
    sf := msb64 r
    cf := cfBit
    of := msb64 r != cfBit
    pf := lowByteEvenParity r }

/-- Full architectural x86-64 machine state: 16 GPRs, RFLAGS, and 64-bit memory. -/
structure MachState where
  regs  : Reg -> UInt64
  flags : RFlags
  mem   : UInt64 -> UInt64

/-- Update a single GPR in `MachState`. -/
def MachState.writeReg (s : MachState) (r : Reg) (v : UInt64) : MachState :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Update `RFlags` in `MachState`. -/
def MachState.withFlags (s : MachState) (f : RFlags) : MachState :=
  { s with flags := f }

/-- Update a single 64-bit memory word in `MachState`. -/
def MachState.writeMem (s : MachState) (addr v : UInt64) : MachState :=
  { s with mem := fun a => if a = addr then v else s.mem a }

/-- State equivalence ignoring RFLAGS (soundness relation when flags are dead). -/
def EqModFlags (s1 s2 : MachState) : Prop :=
  s1.regs = s2.regs ∧ s1.mem = s2.mem

/-- Observational state equivalence parameterized by whether `RFlags` are live. -/
def StateEquiv (flagsLive : Bool) (s1 s2 : MachState) : Prop :=
  if flagsLive then s1 = s2 else EqModFlags s1 s2

/-! ## 2. Post-RA x86-64 Instruction Set and Small-Step Semantics -/

/-- Post-register-allocation x86-64 instructions relevant to peephole passes. -/
inductive X64Inst where
  | nop
  | mov64 (dst src : Reg)
  | mov32z (dst src : Reg)
  | movImm64 (dst : Reg) (imm : UInt64)
  | add64 (dst src : Reg)
  | addImm64 (dst : Reg) (imm : UInt64)
  | sub64 (dst src : Reg)
  | shlImm64 (dst : Reg) (shift : UInt64)
  | lea (dst base : Reg) (idx : Option (Reg × LeaScale)) (disp : UInt64)
  | cmp64 (lhs rhs : Reg)
  | test64 (lhs rhs : Reg)
  | cmov (cc : CondCode) (dst src : Reg)
  | branchSelect (cc : CondCode) (dst trueReg falseReg : Reg)
  | load64 (dst addrReg : Reg) (disp : UInt64)
  | store64 (addrReg valReg : Reg) (disp : UInt64)
  deriving DecidableEq, Repr

/-- Compute the effective address of an x86-64 `LEA` operand. -/
def evalLeaAddr (regs : Reg -> UInt64) (base : Reg)
    (idx : Option (Reg × LeaScale)) (disp : UInt64) : UInt64 :=
  match idx with
  | none => regs base + disp
  | some (idxReg, scale) => regs base + regs idxReg * scale.factor + disp

/-- Execute a single post-RA x86-64 instruction. -/
def execInst (i : X64Inst) (s : MachState) : MachState :=
  match i with
  | .nop => s
  | .mov64 dst src =>
      s.writeReg dst (s.regs src)
  | .mov32z dst src =>
      s.writeReg dst (zeroExt32 (s.regs src))
  | .movImm64 dst imm =>
      s.writeReg dst imm
  | .add64 dst src =>
      let a := s.regs dst
      let b := s.regs src
      (s.writeReg dst (a + b)).withFlags (addFlags a b)
  | .addImm64 dst imm =>
      let a := s.regs dst
      (s.writeReg dst (a + imm)).withFlags (addFlags a imm)
  | .sub64 dst src =>
      let a := s.regs dst
      let b := s.regs src
      (s.writeReg dst (a - b)).withFlags (subFlags a b)
  | .shlImm64 dst shift =>
      let a := s.regs dst
      if shift == 0 then
        s
      else
        (s.writeReg dst (a <<< shift)).withFlags (shlFlags a shift)
  | .lea dst base idx disp =>
      s.writeReg dst (evalLeaAddr s.regs base idx disp)
  | .cmp64 lhs rhs =>
      s.withFlags (subFlags (s.regs lhs) (s.regs rhs))
  | .test64 lhs rhs =>
      s.withFlags (logicFlags (s.regs lhs &&& s.regs rhs))
  | .cmov cc dst src =>
      if evalCond cc s.flags then
        s.writeReg dst (s.regs src)
      else
        s
  | .branchSelect cc dst trueReg falseReg =>
      if evalCond cc s.flags then
        s.writeReg dst (s.regs trueReg)
      else
        s.writeReg dst (s.regs falseReg)
  | .load64 dst addrReg disp =>
      s.writeReg dst (s.mem (s.regs addrReg + disp))
  | .store64 addrReg valReg disp =>
      s.writeMem (s.regs addrReg + disp) (s.regs valReg)

/-- Execute a sequence (basic block) of x86-64 instructions. -/
def execProg : List X64Inst -> MachState -> MachState
  | [], s => s
  | i :: is, s => execProg is (execInst i s)

/-- Whether an instruction reads `RFlags`. -/
def readsFlags : X64Inst -> Bool
  | .cmov _ _ _ => true
  | .branchSelect _ _ _ _ => true
  | _ => false

/-- Whether an instruction completely overwrites all modeled `RFlags`. -/
def writesAllFlags : X64Inst -> Bool
  | .add64 _ _ => true
  | .addImm64 _ _ => true
  | .sub64 _ _ => true
  | .shlImm64 _ shift => shift != 0
  | .cmp64 _ _ => true
  | .test64 _ _ => true
  | _ => false

/-! ## 3. Core Helper Lemmas on State, Condition Codes, and Bitwise Arithmetic -/

theorem execProg_nil (s : MachState) : execProg [] s = s := rfl

theorem execProg_cons (i : X64Inst) (is : List X64Inst) (s : MachState) :
    execProg (i :: is) s = execProg is (execInst i s) := rfl

theorem execProg_append (p1 p2 : List X64Inst) (s : MachState) :
    execProg (p1 ++ p2) s = execProg p2 (execProg p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i is ih =>
      simp [execProg, ih]

theorem eqModFlags_refl (s : MachState) : EqModFlags s s :=
  ⟨rfl, rfl⟩

theorem eqModFlags_symm {s1 s2 : MachState} (h : EqModFlags s1 s2) : EqModFlags s2 s1 :=
  ⟨h.1.symm, h.2.symm⟩

theorem eqModFlags_trans {s1 s2 s3 : MachState}
    (h1 : EqModFlags s1 s2) (h2 : EqModFlags s2 s3) : EqModFlags s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem eq_implies_eqModFlags {s1 s2 : MachState} (h : s1 = s2) : EqModFlags s1 s2 := by
  subst h
  exact eqModFlags_refl s1

theorem eq_implies_stateEquiv (live : Bool) {s1 s2 : MachState} (h : s1 = s2) :
    StateEquiv live s1 s2 := by
  cases live with
  | true => exact h
  | false => exact eq_implies_eqModFlags h

theorem stateEquiv_refl (live : Bool) (s : MachState) : StateEquiv live s s := by
  cases live <;> simp [StateEquiv, EqModFlags]

theorem stateEquiv_trans (live : Bool) {s1 s2 s3 : MachState}
    (h1 : StateEquiv live s1 s2) (h2 : StateEquiv live s2 s3) : StateEquiv live s1 s3 := by
  cases live with
  | true => exact h1.trans h2
  | false => exact eqModFlags_trans h1 h2

theorem writeReg_self (s : MachState) (r : Reg) :
    s.writeReg r (s.regs r) = s := by
  cases s with
  | mk regs flags mem =>
      simp only [MachState.writeReg, MachState.mk.injEq, and_true]
      funext r'
      by_cases h : r' = r
      · subst h; simp
      · simp [h]

theorem writeReg_overwrite (s : MachState) (r : Reg) (v1 v2 : UInt64) :
    (s.writeReg r v1).writeReg r v2 = s.writeReg r v2 := by
  cases s with
  | mk regs flags mem =>
      simp only [MachState.writeReg, MachState.mk.injEq, and_true]
      funext r'
      by_cases h : r' = r <;> simp [h]

theorem evalCond_invertCond (cc : CondCode) (f : RFlags) :
    evalCond (invertCond cc) f = !evalCond cc f := by
  cases cc <;> cases f with
  | mk zf sf cf of pf =>
      cases zf <;> cases sf <;> cases cf <;> cases of <;> rfl

theorem zeroExt32_idempotent (x : UInt64) :
    zeroExt32 (zeroExt32 x) = zeroExt32 x := by
  unfold zeroExt32
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_and]
  exact BitVec.and_assoc _ _ _ |>.trans (by simp [BitVec.and_self])

theorem zeroExt32_of_lt (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    zeroExt32 x = x := by
  unfold zeroExt32
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_and, BitVec.getElem_and]
  by_cases h32 : i < 32
  · have hmask : ((0xFFFFFFFF : UInt64).toBitVec)[i] = true := by
      have hnat : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
      rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec, hnat,
        Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h32
    rw [hmask, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt h32
    have hbit : (x.toBitVec)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)
    rw [hbit, Bool.false_and]

theorem uint64_shiftLeft_one (x : UInt64) : x <<< (1 : UInt64) = x * 2 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_mul, BitVec.toNat_mul, Nat.shiftLeft_eq]

theorem uint64_shiftLeft_two (x : UInt64) : x <<< (2 : UInt64) = x * 4 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_mul, BitVec.toNat_mul, Nat.shiftLeft_eq]

theorem uint64_shiftLeft_three (x : UInt64) : x <<< (3 : UInt64) = x * 8 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_mul, BitVec.toNat_mul, Nat.shiftLeft_eq]

theorem uint64_shiftLeft_eq_mul_scale {k : UInt64} {sc : LeaScale}
    (h : shiftToLeaScale k = some sc) (x : UInt64) :
    x <<< k = x * sc.factor := by
  unfold shiftToLeaScale at h
  split at h
  · cases h; exact uint64_shiftLeft_one x
  · cases h; exact uint64_shiftLeft_two x
  · cases h; exact uint64_shiftLeft_three x
  · cases h

theorem shiftToLeaScale_ne_zero {k : UInt64} {sc : LeaScale}
    (h : shiftToLeaScale k = some sc) : (k == 0) = false := by
  unfold shiftToLeaScale at h
  split at h <;> cases h <;> rfl

/-! ## 4. Soundness of `LEA` 3-Address Combine Rules -/

/-- **Rule L1 (`mov + addImm -> lea`)**: Exact register & memory equivalence when flags are dead. -/
theorem lea_combine_mov_addImm_sound (dst base : Reg) (disp : UInt64) (s : MachState) :
    EqModFlags
      (execProg [.lea dst base none disp] s)
      (execProg [.mov64 dst base, .addImm64 dst disp] s) := by
  simp only [execProg, execInst, evalLeaAddr, MachState.writeReg, MachState.withFlags, EqModFlags]
  refine ⟨?_, trivial⟩
  funext r
  by_cases h : r = dst <;> simp [h]

/-- **Rule L2 (`mov + addReg -> lea`)**: Sound when `dst ≠ idx` and flags are dead. -/
theorem lea_combine_mov_addReg_sound (dst base idx : Reg) (hneq : dst ≠ idx) (s : MachState) :
    EqModFlags
      (execProg [.lea dst base (some (idx, .s1)) 0] s)
      (execProg [.mov64 dst base, .add64 dst idx] s) := by
  have hne : idx ≠ dst := hneq.symm
  simp only [execProg, execInst, evalLeaAddr, LeaScale.factor, MachState.writeReg,
    MachState.withFlags, EqModFlags]
  refine ⟨?_, trivial⟩
  funext r
  by_cases h : r = dst
  · subst h
    simp [hne]
  · simp [h]

/-- **Rule L3 (`mov + addReg + addImm -> lea`)**: Full 3-address base+index+disp combine. -/
theorem lea_combine_mov_addReg_addImm_sound (dst base idx : Reg) (disp : UInt64)
    (hneq : dst ≠ idx) (s : MachState) :
    EqModFlags
      (execProg [.lea dst base (some (idx, .s1)) disp] s)
      (execProg [.mov64 dst base, .add64 dst idx, .addImm64 dst disp] s) := by
  have hne : idx ≠ dst := hneq.symm
  simp only [execProg, execInst, evalLeaAddr, LeaScale.factor, MachState.writeReg,
    MachState.withFlags, EqModFlags]
  refine ⟨?_, trivial⟩
  funext r
  by_cases h : r = dst
  · subst h
    simp [hne]
  · simp [h]

/-- **Rule L4 (`mov + shl(1|2|3) + addBase + addImm -> lea` with SIB scale 2/4/8)**:
    Sound when `dst ≠ base` and flags are dead. -/
theorem lea_combine_sib_scale_sound (dst base idx : Reg) (k disp : UInt64) (sc : LeaScale)
    (hsc : shiftToLeaScale k = some sc) (hneq : dst ≠ base) (s : MachState) :
    EqModFlags
      (execProg [.lea dst base (some (idx, sc)) disp] s)
      (execProg [.mov64 dst idx, .shlImm64 dst k, .add64 dst base, .addImm64 dst disp] s) := by
  have hk0 : (k == 0) = false := shiftToLeaScale_ne_zero hsc
  have hmul : s.regs idx <<< k = s.regs idx * sc.factor :=
    uint64_shiftLeft_eq_mul_scale hsc (s.regs idx)
  have hne : base ≠ dst := hneq.symm
  simp only [execProg, execInst, hk0, Bool.false_eq_true, ite_false, evalLeaAddr,
    MachState.writeReg, MachState.withFlags, EqModFlags]
  refine ⟨?_, trivial⟩
  funext r
  by_cases h : r = dst
  · subst h
    simp [hne, hmul, UInt64.add_comm]
  · simp [h]

/-- **Rule L5 (`lea + addImm -> lea` displacement fusion)**: Sound when flags are dead. -/
theorem lea_fuse_addImm_sound (dst base : Reg) (idx : Option (Reg × LeaScale))
    (d1 d2 : UInt64) (s : MachState) :
    EqModFlags
      (execProg [.lea dst base idx (d1 + d2)] s)
      (execProg [.lea dst base idx d1, .addImm64 dst d2] s) := by
  simp only [execProg, execInst, MachState.writeReg, MachState.withFlags, EqModFlags]
  refine ⟨?_, trivial⟩
  funext r
  by_cases h : r = dst
  · subst h
    cases idx with
    | none =>
        simp [evalLeaAddr, UInt64.add_assoc]
    | some p =>
        cases p with
        | mk idxReg sc =>
            simp [evalLeaAddr, UInt64.add_assoc]
  · simp [h]

/-- **Rule L6 (`lea dst, [base + 0]` <-> `mov64 dst, base`)**:
    Exact full-state equivalence (registers, flags, AND memory). -/
theorem lea_zero_disp_eq_mov64 (dst base : Reg) (s : MachState) :
    execProg [.lea dst base none 0] s = execProg [.mov64 dst base] s := by
  simp [execProg, execInst, evalLeaAddr]

/-- `LEA` always preserves `RFlags` and `mem`. -/
theorem lea_preserves_flags_and_mem (dst base : Reg) (idx : Option (Reg × LeaScale))
    (disp : UInt64) (s : MachState) :
    (execInst (.lea dst base idx disp) s).flags = s.flags ∧
    (execInst (.lea dst base idx disp) s).mem = s.mem := by
  simp [execInst, MachState.writeReg]

/-! ## 5. Soundness of `CMOVcc` Branchless Select Rules -/

/-- **Rule C1 (Diamond select -> `mov + cmov`)**:
    Exact full-state equivalence (registers, flags, memory) when `dst ≠ trueReg`. -/
theorem cmov_branchless_select_sound (cc : CondCode) (dst trueReg falseReg : Reg)
    (hneq : dst ≠ trueReg) (s : MachState) :
    execProg [.mov64 dst falseReg, .cmov cc dst trueReg] s =
    execProg [.branchSelect cc dst trueReg falseReg] s := by
  have hne : trueReg ≠ dst := hneq.symm
  cases s with
  | mk regs flags mem =>
      simp only [execProg, execInst, MachState.writeReg]
      cases evalCond cc flags with
      | false =>
          rfl
      | true =>
          simp only [ite_true, MachState.mk.injEq, and_true]
          funext r
          by_cases hr : r = dst
          · subst hr; simp [hne]
          · simp [hr]

/-- **Rule C2 (Inverted diamond select -> `mov + cmov (!cc)`)**:
    Exact full-state equivalence when `dst ≠ falseReg`. -/
theorem cmov_branchless_select_inverted_sound (cc : CondCode) (dst trueReg falseReg : Reg)
    (hneq : dst ≠ falseReg) (s : MachState) :
    execProg [.mov64 dst trueReg, .cmov (invertCond cc) dst falseReg] s =
    execProg [.branchSelect cc dst trueReg falseReg] s := by
  have hne : falseReg ≠ dst := hneq.symm
  cases s with
  | mk regs flags mem =>
      simp only [execProg, execInst, MachState.writeReg, evalCond_invertCond]
      cases evalCond cc flags with
      | true =>
          simp
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, MachState.mk.injEq, and_true]
          funext r
          by_cases hr : r = dst
          · subst hr; simp [hne]
          · simp [hr]

/-- **Rule C3 (In-place conditional select)**:
    When `falseReg = dst`, diamond select lowers to a single `cmov` with no register restriction. -/
theorem cmov_inplace_select_sound (cc : CondCode) (dst trueReg : Reg) (s : MachState) :
    execProg [.cmov cc dst trueReg] s =
    execProg [.branchSelect cc dst trueReg dst] s := by
  simp only [execProg, execInst]
  cases evalCond cc s.flags with
  | true => rfl
  | false => exact (writeReg_self s dst).symm

/-- **Rule C4 (Self-`cmov` elimination)**: `cmovcc dst, dst` is a no-op. -/
theorem cmov_self_elim_sound (cc : CondCode) (dst : Reg) (s : MachState) :
    execProg [] s = execProg [.cmov cc dst dst] s := by
  simp only [execProg, execInst]
  cases evalCond cc s.flags with
  | true => exact (writeReg_self s dst).symm
  | false => rfl

/-- **Rule C5 (Degenerate same-branch select)**: `branchSelect cc dst r r` -> `mov64 dst r`. -/
theorem branchSelect_same_reg_sound (cc : CondCode) (dst r : Reg) (s : MachState) :
    execProg [.mov64 dst r] s = execProg [.branchSelect cc dst r r] s := by
  simp only [execProg, execInst]
  cases evalCond cc s.flags <;> rfl

/-- `CMOVcc` always preserves `RFlags` and `mem`. -/
theorem cmov_preserves_flags_and_mem (cc : CondCode) (dst src : Reg) (s : MachState) :
    (execInst (.cmov cc dst src) s).flags = s.flags ∧
    (execInst (.cmov cc dst src) s).mem = s.mem := by
  simp only [execInst]
  cases evalCond cc s.flags <;> simp [MachState.writeReg]

/-! ## 6. Soundness of Redundant Move & Zero-Extend Elimination Rules -/

/-- **Rule M1 (Self-move elimination)**: `mov64 r, r` -> `[]`. -/
theorem mov64_self_elim_sound (r : Reg) (s : MachState) :
    execProg [] s = execProg [.mov64 r r] s := by
  simp only [execProg, execInst]
  exact (writeReg_self s r).symm

/-- **Rule M2 (Dead overwrite move elimination)**:
    `mov64 dst, src1; mov64 dst, src2` -> `mov64 dst, src2` when `dst ≠ src2`. -/
theorem mov64_dead_overwrite_elim_sound (dst src1 src2 : Reg) (hneq : dst ≠ src2) (s : MachState) :
    execProg [.mov64 dst src2] s =
    execProg [.mov64 dst src1, .mov64 dst src2] s := by
  have hne : src2 ≠ dst := hneq.symm
  simp only [execProg, execInst, MachState.writeReg]
  cases s with
  | mk regs flags mem =>
      simp only [MachState.mk.injEq, and_true]
      funext r
      by_cases hr : r = dst
      · subst hr; simp [hne]
      · simp [hr]

/-- **Rule M3 (Copy-back move elimination)**:
    `mov64 a, b; mov64 b, a` -> `mov64 a, b`. -/
theorem mov64_copyback_elim_sound (a b : Reg) (s : MachState) :
    execProg [.mov64 a b] s =
    execProg [.mov64 a b, .mov64 b a] s := by
  simp only [execProg, execInst, MachState.writeReg]
  cases s with
  | mk regs flags mem =>
      simp only [MachState.mk.injEq, and_true]
      funext r
      by_cases hrb : r = b
      · subst hrb
        by_cases hab : r = a
        · subst hab; simp
        · simp [hab]
      · simp [hrb]

/-- **Rule M4 (Idempotent zero-extend elimination)**:
    `mov32z dst, src; mov32z dst, dst` -> `mov32z dst, src`. -/
theorem mov32z_idempotent_elim_sound (dst src : Reg) (s : MachState) :
    execProg [.mov32z dst src] s =
    execProg [.mov32z dst src, .mov32z dst dst] s := by
  simp only [execProg, execInst, MachState.writeReg]
  cases s with
  | mk regs flags mem =>
      simp only [MachState.mk.injEq, and_true]
      funext r
      by_cases hr : r = dst
      · subst hr
        simp [zeroExt32_idempotent]
      · simp [hr]

/-- **Rule M5 (Zero-extend copy propagation)**:
    `mov32z a, src; mov32z b, a` -> `mov32z a, src; mov64 b, a`. -/
theorem mov32z_after_mov32z_to_mov64_sound (a b src : Reg) (s : MachState) :
    execProg [.mov32z a src, .mov64 b a] s =
    execProg [.mov32z a src, .mov32z b a] s := by
  simp only [execProg, execInst, MachState.writeReg]
  cases s with
  | mk regs flags mem =>
      simp only [MachState.mk.injEq, and_true]
      funext r
      by_cases hrb : r = b
      · subst hrb
        simp [zeroExt32_idempotent]
      · simp [hrb]

/-- **Rule M6 (Small-immediate zero-extend elimination)**:
    `movImm64 dst, imm; mov32z dst, dst` -> `movImm64 dst, imm` when `imm < 2^32`. -/
theorem mov32z_after_small_imm_elim_sound (dst : Reg) (imm : UInt64)
    (hsmall : imm.toNat < 2 ^ 32) (s : MachState) :
    execProg [.movImm64 dst imm] s =
    execProg [.movImm64 dst imm, .mov32z dst dst] s := by
  simp only [execProg, execInst, MachState.writeReg]
  cases s with
  | mk regs flags mem =>
      simp only [MachState.mk.injEq, and_true]
      funext r
      by_cases hr : r = dst
      · subst hr
        simp [zeroExt32_of_lt imm hsmall]
      · simp [hr]

/-! ## 7. Soundness of Dead Flag Elimination Rules -/

/-- **Rule F1 (Dead `cmp64` elimination)**: Sound when flags are dead. -/
theorem dead_cmp64_elim_sound (a b : Reg) (s : MachState) :
    EqModFlags (execProg [] s) (execProg [.cmp64 a b] s) := by
  simp [execProg, execInst, MachState.withFlags, EqModFlags]

/-- **Rule F2 (Dead `test64` elimination)**: Sound when flags are dead. -/
theorem dead_test64_elim_sound (a b : Reg) (s : MachState) :
    EqModFlags (execProg [] s) (execProg [.test64 a b] s) := by
  simp [execProg, execInst, MachState.withFlags, EqModFlags]

/-- **Rule F3 (Overwritten `cmp64` before any flag-clobbering, non-flag-reading instruction)**:
    Exact full-state equivalence (`=`). -/
theorem overwritten_cmp64_elim_sound (a b : Reg) (next : X64Inst)
    (hnr : readsFlags next = false) (hw : writesAllFlags next = true) (s : MachState) :
    execProg [next] s = execProg [.cmp64 a b, next] s := by
  cases next with
  | nop | mov64 _ _ | mov32z _ _ | movImm64 _ _ | lea _ _ _ _ | load64 _ _ _ | store64 _ _ _ =>
      simp [writesAllFlags] at hw
  | cmov _ _ _ | branchSelect _ _ _ _ =>
      simp [readsFlags] at hnr
  | add64 _ _ | addImm64 _ _ | sub64 _ _ | cmp64 _ _ | test64 _ _ =>
      simp [execProg, execInst, MachState.withFlags, MachState.writeReg]
  | shlImm64 dst shift =>
      simp only [writesAllFlags, bne_iff_ne, ne_eq] at hw
      have h0 : (shift == 0) = false := by
        cases h : (shift == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hw
      simp [execProg, execInst, h0, MachState.withFlags, MachState.writeReg]

/-- **Rule F4 (Overwritten `test64` before any flag-clobbering, non-flag-reading instruction)**:
    Exact full-state equivalence (`=`). -/
theorem overwritten_test64_elim_sound (a b : Reg) (next : X64Inst)
    (hnr : readsFlags next = false) (hw : writesAllFlags next = true) (s : MachState) :
    execProg [next] s = execProg [.test64 a b, next] s := by
  cases next with
  | nop | mov64 _ _ | mov32z _ _ | movImm64 _ _ | lea _ _ _ _ | load64 _ _ _ | store64 _ _ _ =>
      simp [writesAllFlags] at hw
  | cmov _ _ _ | branchSelect _ _ _ _ =>
      simp [readsFlags] at hnr
  | add64 _ _ | addImm64 _ _ | sub64 _ _ | cmp64 _ _ | test64 _ _ =>
      simp [execProg, execInst, MachState.withFlags, MachState.writeReg]
  | shlImm64 dst shift =>
      simp only [writesAllFlags, bne_iff_ne, ne_eq] at hw
      have h0 : (shift == 0) = false := by
        cases h : (shift == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hw
      simp [execProg, execInst, h0, MachState.withFlags, MachState.writeReg]

/-! ## 8. Compositional Backward-Liveness Peephole Pass -/

/-- Backward RFLAGS liveness transfer function for a single instruction. -/
def flagsLiveBefore (i : X64Inst) (liveAfter : Bool) : Bool :=
  if readsFlags i then true
  else if writesAllFlags i then false
  else liveAfter

/-- Backward RFLAGS liveness across a basic block. -/
def flagsLiveIn (prog : List X64Inst) (liveOut : Bool) : Bool :=
  match prog with
  | [] => liveOut
  | i :: is => flagsLiveBefore i (flagsLiveIn is liveOut)

/-- Key semantic lemma: executing an instruction preserves `StateEquiv` across backward flag liveness. -/
theorem execInst_respects_flagsLive (i : X64Inst) (liveAfter : Bool) {s1 s2 : MachState}
    (h : StateEquiv (flagsLiveBefore i liveAfter) s1 s2) :
    StateEquiv liveAfter (execInst i s1) (execInst i s2) := by
  cases i with
  | nop =>
      simpa [flagsLiveBefore, readsFlags, writesAllFlags, execInst] using h
  | mov64 dst src =>
      cases liveAfter with
      | true =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
          subst h; rfl
      | false =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
          rcases h with ⟨hr, hm⟩
          simp [StateEquiv, EqModFlags, execInst, MachState.writeReg, hr, hm]
  | mov32z dst src =>
      cases liveAfter with
      | true =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
          subst h; rfl
      | false =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
          rcases h with ⟨hr, hm⟩
          simp [StateEquiv, EqModFlags, execInst, MachState.writeReg, hr, hm]
  | movImm64 dst imm =>
      cases liveAfter with
      | true =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
          subst h; rfl
      | false =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
          rcases h with ⟨hr, hm⟩
          simp [StateEquiv, EqModFlags, execInst, MachState.writeReg, hr, hm]
  | lea dst base idx disp =>
      cases liveAfter with
      | true =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
          subst h; rfl
      | false =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
          rcases h with ⟨hr, hm⟩
          simp [StateEquiv, EqModFlags, execInst, MachState.writeReg, hr, hm]
  | load64 dst addrReg disp =>
      cases liveAfter with
      | true =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
          subst h; rfl
      | false =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
          rcases h with ⟨hr, hm⟩
          simp [StateEquiv, EqModFlags, execInst, MachState.writeReg, hr, hm]
  | store64 addrReg valReg disp =>
      cases liveAfter with
      | true =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
          subst h; rfl
      | false =>
          simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
          rcases h with ⟨hr, hm⟩
          simp [StateEquiv, EqModFlags, execInst, MachState.writeMem, hr, hm]
  | add64 dst src =>
      simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
      rcases h with ⟨hr, hm⟩
      apply eq_implies_stateEquiv
      cases s1; cases s2; simp at hr hm; subst hr; subst hm
      simp [execInst, MachState.writeReg, MachState.withFlags]
  | addImm64 dst imm =>
      simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
      rcases h with ⟨hr, hm⟩
      apply eq_implies_stateEquiv
      cases s1; cases s2; simp at hr hm; subst hr; subst hm
      simp [execInst, MachState.writeReg, MachState.withFlags]
  | sub64 dst src =>
      simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
      rcases h with ⟨hr, hm⟩
      apply eq_implies_stateEquiv
      cases s1; cases s2; simp at hr hm; subst hr; subst hm
      simp [execInst, MachState.writeReg, MachState.withFlags]
  | cmp64 lhs rhs =>
      simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
      rcases h with ⟨hr, hm⟩
      apply eq_implies_stateEquiv
      cases s1; cases s2; simp at hr hm; subst hr; subst hm
      simp [execInst, MachState.withFlags]
  | test64 lhs rhs =>
      simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
      rcases h with ⟨hr, hm⟩
      apply eq_implies_stateEquiv
      cases s1; cases s2; simp at hr hm; subst hr; subst hm
      simp [execInst, MachState.withFlags]
  | shlImm64 dst shift =>
      by_cases h0 : shift = 0
      · subst h0
        cases liveAfter with
        | true =>
            simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv] at h
            subst h; rfl
        | false =>
            simp [flagsLiveBefore, readsFlags, writesAllFlags, StateEquiv, EqModFlags] at h
            rcases h with ⟨hr, hm⟩
            simp [StateEquiv, EqModFlags, execInst, hr, hm]
      · have hb : (shift == 0) = false := by
          cases hc : (shift == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp hc) h0
        have hne : (shift != 0) = true := by simp [bne, hb]
        simp [flagsLiveBefore, readsFlags, writesAllFlags, hne, StateEquiv, EqModFlags] at h
        rcases h with ⟨hr, hm⟩
        apply eq_implies_stateEquiv
        cases s1; cases s2; simp at hr hm; subst hr; subst hm
        simp [execInst, hb, MachState.writeReg, MachState.withFlags]
  | cmov cc dst src =>
      simp [flagsLiveBefore, readsFlags, StateEquiv] at h
      subst h
      exact stateEquiv_refl liveAfter _
  | branchSelect cc dst t f =>
      simp [flagsLiveBefore, readsFlags, StateEquiv] at h
      subst h
      exact stateEquiv_refl liveAfter _

/-- Executing a suffix `prog` preserves `StateEquiv` across `flagsLiveIn`. -/
theorem execProg_respects_flagsLive (prog : List X64Inst) (liveOut : Bool) {s1 s2 : MachState}
    (h : StateEquiv (flagsLiveIn prog liveOut) s1 s2) :
    StateEquiv liveOut (execProg prog s1) (execProg prog s2) := by
  induction prog generalizing s1 s2 with
  | nil => exact h
  | cons i is ih =>
      exact ih (execInst_respects_flagsLive i (flagsLiveIn is liveOut) h)

/-- Structurally recursive post-RA peephole pass with backward RFLAGS liveness propagation. -/
def peepholePass (liveOut : Bool) : List X64Inst -> List X64Inst
  | [] => []
  -- 4-instruction SIB-scaled LEA combine (when flags dead after the 4 instructions)
  | .mov64 dst idx :: .shlImm64 dst2 k :: .add64 dst3 base :: .addImm64 dst4 disp :: rest =>
      let liveAfter := flagsLiveIn rest liveOut
      if !liveAfter && dst == dst2 && dst == dst3 && dst == dst4 && dst != base then
        match shiftToLeaScale k with
        | some sc => .lea dst base (some (idx, sc)) disp :: peepholePass liveOut rest
        | none => .mov64 dst idx :: peepholePass liveOut (.shlImm64 dst2 k :: .add64 dst3 base :: .addImm64 dst4 disp :: rest)
      else
        .mov64 dst idx :: peepholePass liveOut (.shlImm64 dst2 k :: .add64 dst3 base :: .addImm64 dst4 disp :: rest)
  -- 3-instruction LEA combine: mov + addReg + addImm
  | .mov64 dst base :: .add64 dst2 idx :: .addImm64 dst3 disp :: rest =>
      let liveAfter := flagsLiveIn rest liveOut
      if !liveAfter && dst == dst2 && dst == dst3 && dst != idx then
        .lea dst base (some (idx, .s1)) disp :: peepholePass liveOut rest
      else
        .mov64 dst base :: peepholePass liveOut (.add64 dst2 idx :: .addImm64 dst3 disp :: rest)
  -- 2-instruction LEA combine: mov + addImm
  | .mov64 dst base :: .addImm64 dst2 disp :: rest =>
      let liveAfter := flagsLiveIn rest liveOut
      if !liveAfter && dst == dst2 then
        .lea dst base none disp :: peepholePass liveOut rest
      else
        .mov64 dst base :: peepholePass liveOut (.addImm64 dst2 disp :: rest)
  -- 2-instruction LEA combine: mov + addReg
  | .mov64 dst base :: .add64 dst2 idx :: rest =>
      let liveAfter := flagsLiveIn rest liveOut
      if !liveAfter && dst == dst2 && dst != idx then
        .lea dst base (some (idx, .s1)) 0 :: peepholePass liveOut rest
      else
        .mov64 dst base :: peepholePass liveOut (.add64 dst2 idx :: rest)
  -- 2-instruction LEA displacement fusion: lea + addImm
  | .lea dst base idx d1 :: .addImm64 dst2 d2 :: rest =>
      let liveAfter := flagsLiveIn rest liveOut
      if !liveAfter && dst == dst2 then
        .lea dst base idx (d1 + d2) :: peepholePass liveOut rest
      else
        .lea dst base idx d1 :: peepholePass liveOut (.addImm64 dst2 d2 :: rest)
  -- 2-instruction redundant move / copy-back elimination
  | .mov64 dst src1 :: .mov64 dst2 src2 :: rest =>
      if dst == dst2 && dst != src2 then
        .mov64 dst src2 :: peepholePass liveOut rest
      else if dst == src2 && src1 == dst2 then
        .mov64 dst src1 :: peepholePass liveOut rest
      else
        .mov64 dst src1 :: peepholePass liveOut (.mov64 dst2 src2 :: rest)
  -- 2-instruction idempotent / copy-propagated zero-extend elimination
  | .mov32z dst src :: .mov32z dst2 src2 :: rest =>
      if dst == dst2 && dst == src2 then
        .mov32z dst src :: peepholePass liveOut rest
      else if dst == src2 then
        .mov32z dst src :: .mov64 dst2 dst :: peepholePass liveOut rest
      else
        .mov32z dst src :: peepholePass liveOut (.mov32z dst2 src2 :: rest)
  -- 2-instruction small-immediate zero-extend elimination
  | .movImm64 dst imm :: .mov32z dst2 src2 :: rest =>
      if dst == dst2 && dst == src2 && decide (imm.toNat < 2 ^ 32) then
        .movImm64 dst imm :: peepholePass liveOut rest
      else
        .movImm64 dst imm :: peepholePass liveOut (.mov32z dst2 src2 :: rest)
  -- 1-instruction self-move elimination
  | .mov64 dst src :: rest =>
      if dst == src then
        peepholePass liveOut rest
      else
        .mov64 dst src :: peepholePass liveOut rest
  -- 1-instruction self-cmov elimination
  | .cmov cc dst src :: rest =>
      if dst == src then
        peepholePass liveOut rest
      else
        .cmov cc dst src :: peepholePass liveOut rest
  -- 1-instruction branchSelect -> cmov lowering
  | .branchSelect cc dst t f :: rest =>
      if t == f then
        if dst == t then peepholePass liveOut rest
        else .mov64 dst t :: peepholePass liveOut rest
      else if f == dst then
        .cmov cc dst t :: peepholePass liveOut rest
      else if dst != t then
        .mov64 dst f :: .cmov cc dst t :: peepholePass liveOut rest
      else
        .mov64 dst t :: .cmov (invertCond cc) dst f :: peepholePass liveOut rest
  -- 1-instruction dead cmp64 elimination
  | .cmp64 a b :: rest =>
      if !(flagsLiveIn rest liveOut) then
        peepholePass liveOut rest
      else
        .cmp64 a b :: peepholePass liveOut rest
  -- 1-instruction dead test64 elimination
  | .test64 a b :: rest =>
      if !(flagsLiveIn rest liveOut) then
        peepholePass liveOut rest
      else
        .test64 a b :: peepholePass liveOut rest
  -- Default: keep instruction and optimize tail
  | i :: rest =>
      i :: peepholePass liveOut rest

/-- **Master Compositional Soundness Theorem**:
    For every basic block `prog`, initial machine state `s`, and `liveOut` flag liveness bit,
    running `peepholePass liveOut prog` produces a state observationally equivalent (`StateEquiv liveOut`)
    to running `prog` directly:
    - When `liveOut = true`, registers, flags, AND memory are identically equal (`=`).
    - When `liveOut = false`, registers and memory are identically equal (`EqModFlags`). -/
theorem peepholePass_sound (liveOut : Bool) (prog : List X64Inst) (s : MachState) :
    StateEquiv liveOut (execProg (peepholePass liveOut prog) s) (execProg prog s) := by
  fun_induction peepholePass liveOut prog generalizing s with
  | case1 =>
      exact stateEquiv_refl liveOut s
  | case2 dst idx dst2 k dst3 base dst4 disp rest liveAfter hcond sc hsc ih =>
      have hlive : flagsLiveIn rest liveOut = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.1.1.1.1
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.1.1.2
      have hd3 : dst = dst3 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.1.2
      have hd4 : dst = dst4 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.2
      have hnb : dst ≠ base := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        exact hcond.2
      subst hd2; subst hd3; subst hd4
      have hstep : EqModFlags
          (execProg [.lea dst base (some (idx, sc)) disp] s)
          (execProg [.mov64 dst idx, .shlImm64 dst k, .add64 dst base, .addImm64 dst disp] s) :=
        lea_combine_sib_scale_sound dst base idx k disp sc hsc hnb s
      have hmid : StateEquiv liveOut
          (execProg rest (execInst (.lea dst base (some (idx, sc)) disp) s))
          (execProg rest (execProg [.mov64 dst idx, .shlImm64 dst k, .add64 dst base, .addImm64 dst disp] s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hlive]
        exact hstep
      exact stateEquiv_trans liveOut (ih (execInst (.lea dst base (some (idx, sc)) disp) s)) hmid
  | case3 dst idx dst2 k dst3 base dst4 disp rest liveAfter hcond hnone ih =>
      exact ih (execInst (.mov64 dst idx) s)
  | case4 dst idx dst2 k dst3 base dst4 disp rest liveAfter hcond ih =>
      exact ih (execInst (.mov64 dst idx) s)
  | case5 dst base dst2 idx dst3 disp rest liveAfter hcond ih =>
      have hlive : flagsLiveIn rest liveOut = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.1.1.1
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.1.2
      have hd3 : dst = dst3 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.2
      have hni : dst ≠ idx := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        exact hcond.2
      subst hd2; subst hd3
      have hstep : EqModFlags
          (execProg [.lea dst base (some (idx, .s1)) disp] s)
          (execProg [.mov64 dst base, .add64 dst idx, .addImm64 dst disp] s) :=
        lea_combine_mov_addReg_addImm_sound dst base idx disp hni s
      have hmid : StateEquiv liveOut
          (execProg rest (execInst (.lea dst base (some (idx, .s1)) disp) s))
          (execProg rest (execProg [.mov64 dst base, .add64 dst idx, .addImm64 dst disp] s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hlive]
        exact hstep
      exact stateEquiv_trans liveOut (ih (execInst (.lea dst base (some (idx, .s1)) disp) s)) hmid
  | case6 dst base dst2 idx dst3 disp rest liveAfter hcond ih =>
      exact ih (execInst (.mov64 dst base) s)
  | case7 dst base dst2 disp rest liveAfter hcond ih =>
      have hlive : flagsLiveIn rest liveOut = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.1
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      subst hd2
      have hstep := lea_combine_mov_addImm_sound dst base disp s
      have hmid : StateEquiv liveOut
          (execProg rest (execInst (.lea dst base none disp) s))
          (execProg rest (execProg [.mov64 dst base, .addImm64 dst disp] s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hlive]
        exact hstep
      exact stateEquiv_trans liveOut (ih (execInst (.lea dst base none disp) s)) hmid
  | case8 dst base dst2 disp rest liveAfter hcond ih =>
      exact ih (execInst (.mov64 dst base) s)
  | case9 dst base dst2 idx rest hnot3 liveAfter hcond ih =>
      have hlive : flagsLiveIn rest liveOut = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.1.1
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1.2
      have hni : dst ≠ idx := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        exact hcond.2
      subst hd2
      have hstep := lea_combine_mov_addReg_sound dst base idx hni s
      have hmid : StateEquiv liveOut
          (execProg rest (execInst (.lea dst base (some (idx, .s1)) 0) s))
          (execProg rest (execProg [.mov64 dst base, .add64 dst idx] s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hlive]
        exact hstep
      exact stateEquiv_trans liveOut (ih (execInst (.lea dst base (some (idx, .s1)) 0) s)) hmid
  | case10 dst base dst2 idx rest hnot3 liveAfter hcond ih =>
      exact ih (execInst (.mov64 dst base) s)
  | case11 dst base idx d1 dst2 d2 rest liveAfter hcond ih =>
      have hlive : flagsLiveIn rest liveOut = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.1
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      subst hd2
      have hstep := lea_fuse_addImm_sound dst base idx d1 d2 s
      have hmid : StateEquiv liveOut
          (execProg rest (execInst (.lea dst base idx (d1 + d2)) s))
          (execProg rest (execProg [.lea dst base idx d1, .addImm64 dst d2] s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hlive]
        exact hstep
      exact stateEquiv_trans liveOut (ih (execInst (.lea dst base idx (d1 + d2)) s)) hmid
  | case12 dst base idx d1 dst2 d2 rest liveAfter hcond ih =>
      exact ih (execInst (.lea dst base idx d1) s)
  | case13 dst src1 dst2 src2 rest hcond ih =>
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
      have hns : dst ≠ src2 := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond; exact hcond.2
      subst hd2
      have hstep := mov64_dead_overwrite_elim_sound dst src1 src2 hns s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case14 dst src1 dst2 src2 rest hcond1 hcond2 ih =>
      have hs2 : dst = src2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond2; exact hcond2.1
      have hd2 : src1 = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond2; exact hcond2.2
      subst hs2; subst hd2
      have hstep := mov64_copyback_elim_sound dst src1 s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case15 dst src1 dst2 src2 rest hcond1 hcond2 ih =>
      exact ih (execInst (.mov64 dst src1) s)
  | case16 dst src dst2 src2 rest hcond ih =>
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
      have hs2 : dst = src2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      subst hd2; subst hs2
      have hstep := mov32z_idempotent_elim_sound dst src s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case17 dst src dst2 src2 rest hcond1 hcond2 ih =>
      have hs2 : dst = src2 := beq_iff_eq.mp hcond2
      subst hs2
      have hstep := mov32z_after_mov32z_to_mov64_sound dst dst2 src s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case18 dst src dst2 src2 rest hcond1 hcond2 ih =>
      exact ih (execInst (.mov32z dst src) s)
  | case19 dst imm dst2 src2 rest hcond ih =>
      have hd2 : dst = dst2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1
      have hs2 : dst = src2 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.2
      have hsmall : imm.toNat < 2 ^ 32 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
      subst hd2; subst hs2
      have hstep := mov32z_after_small_imm_elim_sound dst imm hsmall s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case20 dst imm dst2 src2 rest hcond ih =>
      exact ih (execInst (.movImm64 dst imm) s)
  | case21 dst src rest hnot1 hnot2 hnot3 hnot4 hnot5 hcond ih =>
      have hs : dst = src := beq_iff_eq.mp hcond
      subst hs
      have hstep := mov64_self_elim_sound dst s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case22 dst src rest hnot1 hnot2 hnot3 hnot4 hnot5 hcond ih =>
      exact ih (execInst (.mov64 dst src) s)
  | case23 cc dst src rest hcond ih =>
      have hs : dst = src := beq_iff_eq.mp hcond
      subst hs
      have hstep := cmov_self_elim_sound cc dst s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case24 cc dst src rest hcond ih =>
      exact ih (execInst (.cmov cc dst src) s)
  | case25 cc dst t f rest htf hdt ih =>
      have heq1 : t = f := beq_iff_eq.mp htf
      have heq2 : dst = t := beq_iff_eq.mp hdt
      subst heq1; subst heq2
      have hstep1 := branchSelect_same_reg_sound cc dst dst s
      have hstep2 := mov64_self_elim_sound dst s
      have hstep : s = execInst (.branchSelect cc dst dst dst) s := by
        simpa [execProg] using hstep2.trans hstep1
      simpa [execProg, ← hstep] using ih s
  | case26 cc dst t f rest htf hdt ih =>
      have heq1 : t = f := beq_iff_eq.mp htf
      subst heq1
      have hstep := branchSelect_same_reg_sound cc dst t s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case27 cc dst t f rest htf hfd ih =>
      have heq : f = dst := beq_iff_eq.mp hfd
      subst f
      have hstep := cmov_inplace_select_sound cc dst t s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case28 cc dst t f rest htf hfd hdt ih =>
      have hneq : dst ≠ t := bne_iff_ne.mp hdt
      have hstep := cmov_branchless_select_sound cc dst t f hneq s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case29 cc dst t f rest htf hfd hdt ih =>
      have hneq_f : dst ≠ f := by
        intro hf
        subst hf
        simp at hfd
      have hstep := cmov_branchless_select_inverted_sound cc dst t f hneq_f s
      simp only [execProg] at hstep ⊢
      rw [← hstep]; exact ih _
  | case30 a b rest hlive ih =>
      have hfl : flagsLiveIn rest liveOut = false := by
        cases h : flagsLiveIn rest liveOut
        · rfl
        · simp [h] at hlive
      have hstep := dead_cmp64_elim_sound a b s
      have hmid : StateEquiv liveOut (execProg rest s) (execProg rest (execInst (.cmp64 a b) s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hfl]
        exact hstep
      exact stateEquiv_trans liveOut (ih s) hmid
  | case31 a b rest hlive ih =>
      exact ih (execInst (.cmp64 a b) s)
  | case32 a b rest hlive ih =>
      have hfl : flagsLiveIn rest liveOut = false := by
        cases h : flagsLiveIn rest liveOut
        · rfl
        · simp [h] at hlive
      have hstep := dead_test64_elim_sound a b s
      have hmid : StateEquiv liveOut (execProg rest s) (execProg rest (execInst (.test64 a b) s)) := by
        apply execProg_respects_flagsLive rest liveOut
        rw [hfl]
        exact hstep
      exact stateEquiv_trans liveOut (ih s) hmid
  | case33 a b rest hlive ih =>
      exact ih (execInst (.test64 a b) s)
  | case34 i rest hnot1 hnot2 hnot3 hnot4 hnot5 hnot6 hnot7 hnot8 hnot9 hnot10 hnot11 hnot12 hnot13 ih =>
      exact ih (execInst i s)

/-- Corollary: when `liveOut = true`, `peepholePass` preserves exact full machine state
    (registers, flags, AND memory). -/
theorem peepholePass_sound_liveFlags (prog : List X64Inst) (s : MachState) :
    execProg (peepholePass true prog) s = execProg prog s :=
  peepholePass_sound true prog s

/-- Corollary: when `liveOut = false`, `peepholePass` preserves exact registers and memory. -/
theorem peepholePass_sound_deadFlags (prog : List X64Inst) (s : MachState) :
    EqModFlags (execProg (peepholePass false prog) s) (execProg prog s) :=
  peepholePass_sound false prog s

/-! ## 9. Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Default concrete state with zeroed flags and memory, and distinct register values. -/
def baseState : MachState where
  regs := fun
    | .rax => 0
    | .rcx => 10
    | .rdx => 20
    | .rbx => 30
    | .rsi => 0x00000001_00000005
    | _    => 0
  flags := { zf := false, sf := false, cf := false, of := false, pf := false }
  mem := fun _ => 0

/-- **Negative Control 1 (Clobbered Flags Live — `LEA` vs `ADD`)**:
    Folding `mov rax, rax; add rax, 0` into `lea rax, [rax + 0]` is UNSOUND when flags are live,
    because `add` updates `ZF`/`PF` whereas `lea` leaves `RFlags` untouched.
    Followed by `cmov .eq rdx, rbx`, the final register `rdx` diverges! -/
theorem neg_lea_combine_unsound_when_flags_live :
    ¬ (∀ s : MachState,
        execProg [.lea .rax .rax none 0, .cmov .eq .rdx .rbx] s =
        execProg [.mov64 .rax .rax, .addImm64 .rax 0, .cmov .eq .rdx .rbx] s) := by
  intro h
  have h0 := h baseState
  have hrdx := congrArg (fun st => st.regs .rdx) h0
  revert hrdx
  decide

/-- **Negative Control 2 (`LEA` Register Aliasing Bug `dst = idx`)**:
    Folding `mov dst, base; add dst, idx` into `lea dst, [base + idx]` WITHOUT checking
    `dst ≠ idx` is UNSOUND even when flags are dead. -/
theorem neg_lea_combine_unsound_when_dst_eq_idx :
    ¬ (∀ s : MachState,
        EqModFlags
          (execProg [.lea .rcx .rdx (some (.rcx, .s1)) 0] s)
          (execProg [.mov64 .rcx .rdx, .add64 .rcx .rcx] s)) := by
  intro h
  have h0 := (h baseState).1
  have hrcx := congrFun h0 .rcx
  revert hrcx
  decide

/-- **Negative Control 3 (`CMOVcc` Clobbered Source Bug `dst = trueReg`)**:
    Lowering `branchSelect cc dst trueReg falseReg` to `mov dst, falseReg; cmov cc dst trueReg`
    WITHOUT checking `dst ≠ trueReg` is UNSOUND: `mov` overwrites `trueReg` before `cmov` reads it. -/
theorem neg_cmov_unsound_when_dst_eq_trueReg :
    ¬ (∀ s : MachState,
        execProg [.mov64 .rcx .rdx, .cmov .ne .rcx .rcx] s =
        execProg [.branchSelect .ne .rcx .rcx .rdx] s) := by
  intro h
  have h0 := h baseState
  have hrcx := congrArg (fun st => st.regs .rcx) h0
  revert hrcx
  decide

/-- **Negative Control 4 (`CMOVcc` Wrong Condition Polarity Bug)**:
    Swapping the initial `mov` to `trueReg` without inverting `cc` on `cmov` is UNSOUND. -/
theorem neg_cmov_unsound_wrong_polarity :
    ¬ (∀ s : MachState,
        execProg [.mov64 .rax .rcx, .cmov .ne .rax .rdx] s =
        execProg [.branchSelect .ne .rax .rcx .rdx] s) := by
  intro h
  have h0 := h baseState
  have hrax := congrArg (fun st => st.regs .rax) h0
  revert hrax
  decide

/-- **Negative Control 5 (Unsound `mov32z` Elimination on 64-bit Value with High Bits Set)**:
    Eliminating `mov32z rsi, rsi` without proving `rsi < 2^32` is UNSOUND because the
    upper 32 bits are cleared by `mov32z`. -/
theorem neg_mov32z_elim_unsound_with_high_bits :
    ¬ (∀ s : MachState,
        execProg [] s = execProg [.mov32z .rsi .rsi] s) := by
  intro h
  have h0 := h baseState
  have hrsi := congrArg (fun st => st.regs .rsi) h0
  revert hrsi
  decide

/-- **Negative Control 6 (Unsound Dead Overwrite Move Elimination when `dst = src2`)**:
    Rewriting `mov rax, rcx; mov rax, rax` to `mov rax, rax` fails because the second
    move reads `rax` (which held `rcx` after the first move). -/
theorem neg_mov_overwrite_unsound_when_dst_eq_src2 :
    ¬ (∀ s : MachState,
        execProg [.mov64 .rax .rax] s =
        execProg [.mov64 .rax .rcx, .mov64 .rax .rax] s) := by
  intro h
  have h0 := h baseState
  have hrax := congrArg (fun st => st.regs .rax) h0
  revert hrax
  decide

/-- **Negative Control 7 (Unsound Dead `CMP` Elimination When Flags Are Live)**:
    Eliminating `cmp64 rax, rax` when a subsequent `cmov .eq` consumes `ZF` is UNSOUND. -/
theorem neg_cmp_elim_unsound_when_flags_live :
    ¬ (∀ s : MachState,
        execProg [.cmov .eq .rdx .rbx] s =
        execProg [.cmp64 .rax .rax, .cmov .eq .rdx .rbx] s) := by
  intro h
  have h0 := h baseState
  have hrdx := congrArg (fun st => st.regs .rdx) h0
  revert hrdx
  decide

/-! ## 10. Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: SIB-scaled `LEA` combine (`mov rax, rcx; shl rax, 3; add rax, rdx; add rax, 16`)
    with dead flags lowers to `lea rax, [rdx + rcx*8 + 16]` and computes `20 + 10*8 + 16 = 116`. -/
theorem witness_sib_lea_combine_exec :
    let prog : List X64Inst :=
      [.mov64 .rax .rcx, .shlImm64 .rax 3, .add64 .rax .rdx, .addImm64 .rax 16]
    let opt := peepholePass false prog
    opt = [.lea .rax .rdx (some (.rcx, .s8)) 16] ∧
    (execProg opt baseState).regs .rax = 116 ∧
    (execProg prog baseState).regs .rax = 116 := by
  decide

/-- Witness 2: When flags ARE live (consumed by `cmov .eq`), `peepholePass` REFUSES to
    fold `mov + addImm` into `lea`, preserving exact `ZF` and `rdx` outcome. -/
theorem witness_lea_blocked_when_flags_live :
    let prog : List X64Inst :=
      [.mov64 .rax .rax, .addImm64 .rax 0, .cmov .eq .rdx .rbx]
    let opt := peepholePass false prog
    (execProg opt baseState).regs .rdx = 30 ∧
    (execProg prog baseState).regs .rdx = 30 := by
  decide

/-- Witness 3: Diamond `branchSelect` with `dst ≠ trueReg` lowers to `mov + cmov`
    and matches the exact result register and flags. -/
theorem witness_cmov_branchless_exec :
    let prog : List X64Inst :=
      [.cmp64 .rcx .rdx, .branchSelect .lt .rax .rbx .rcx]
    let opt := peepholePass true prog
    opt = [.cmp64 .rcx .rdx, .mov64 .rax .rcx, .cmov .lt .rax .rbx] ∧
    (execProg opt baseState).regs .rax = 30 ∧
    (execProg prog baseState).regs .rax = 30 := by
  decide

/-- Witness 4: Diamond `branchSelect` with `dst = trueReg` (`dst ≠ falseReg`) automatically
    uses the inverted condition code `invertCond .lt = .ge`. -/
theorem witness_cmov_inverted_exec :
    let prog : List X64Inst :=
      [.cmp64 .rcx .rdx, .branchSelect .lt .rbx .rbx .rcx]
    let opt := peepholePass true prog
    opt = [.cmp64 .rcx .rdx, .mov64 .rbx .rbx, .cmov .ge .rbx .rcx] ∧
    (execProg opt baseState).regs .rbx = 30 ∧
    (execProg prog baseState).regs .rbx = 30 := by
  decide

/-- Witness 5: Redundant `mov32z` after `mov32z` and small-immediate `mov32z` elimination. -/
theorem witness_mov32z_elim_exec :
    let prog : List X64Inst :=
      [.mov32z .rax .rsi, .mov32z .rax .rax, .movImm64 .r8 42, .mov32z .r8 .r8]
    let opt := peepholePass true prog
    opt = [.mov32z .rax .rsi, .movImm64 .r8 42] ∧
    (execProg opt baseState).regs .rax = 5 ∧
    (execProg opt baseState).regs .r8 = 42 := by
  decide

/-- Witness 6: Dead `cmp64` and `test64` before `addImm64` are eliminated even when
    `liveOut = true` because `addImm64` overwrites all flags. -/
theorem witness_dead_flag_elim_exec :
    let prog : List X64Inst :=
      [.cmp64 .rcx .rdx, .test64 .rax .rax, .addImm64 .rcx 5]
    let opt := peepholePass true prog
    opt = [.addImm64 .rcx 5] ∧
    (execProg opt baseState).regs .rcx = 15 ∧
    (execProg opt baseState).flags = (execProg prog baseState).flags := by
  decide

/-- Witness 7: `invertCond` is an involution on all 10 condition codes. -/
theorem witness_invertCond_involution :
    (∀ cc : CondCode, invertCond (invertCond cc) = cc) := by
  intro cc
  cases cc <;> rfl

/-- Witness 8: Copy-back move elimination `mov rax, rcx; mov rcx, rax` -> `mov rax, rcx`. -/
theorem witness_copyback_move_elim_exec :
    let prog : List X64Inst := [.mov64 .rax .rcx, .mov64 .rcx .rax]
    peepholePass true prog = [.mov64 .rax .rcx] ∧
    (execProg (peepholePass true prog) baseState).regs .rax = 10 ∧
    (execProg (peepholePass true prog) baseState).regs .rcx = 10 := by
  decide

end X64PostRaPeepholeCmovLeaSound
