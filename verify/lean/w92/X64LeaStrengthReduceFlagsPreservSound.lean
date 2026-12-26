/-
  Zero-Trust Lean 4 Formal Soundness Proofs:
  x86-64 3-Address LEA Strength Reduction & Live-RFLAGS Preservation
  (64-Bit Modular Ring Identities, Flag-Neutrality of LEA Across Live RFLAGS,
   Backward RFLAGS/GPR Liveness Soundness, All 3-Address Folding Rules,
   Whole-Block Contextual Congruence, Executable Witnesses, and Counterexamples)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w92/X64LeaStrengthReduceFlagsPreservSound.lean
  Mirrors:
    - `zed/backend/x64_full/x64_lea_strength_reduce.zed`
      (`x64_scale_factor_to_shift`, `x64_imul_const_to_lea_scale`,
       `x64_fold_imul_const_to_lea`, `x64_fold_stride_lea`,
       `x64_fold_add_imm_to_lea`, `flags_safe`, `step_imul`,
       `try_add_shl_add`, `try_shl_add`, `try_lea_disp`, `step_copy_lea`,
       `x64_lea_strength_reduce_stream`)
    - `zed/backend/x64_full/x64_sib_peep_flags.zed`

  Standalone (zero imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/X64LeaStrengthReduceFlagsPreservSound.lean
-/

namespace ZedVerify.W92.X64LeaStrengthReduceFlagsPreservSound

/-! ============================================================================
    Part 1: Architectural x86-64 Machine Model, 5-Flag RFLAGS & Condition Codes
    ============================================================================ -/

/-- Architectural 64-bit x86-64 general-purpose register word (`Z / 2^64 Z`). -/
abbrev Word64 := BitVec 64

/-- Architectural 16 x86-64 GPRs (`RAX=0 .. R15=15`). -/
abbrev Gpr := Fin 16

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

/-- Frame/stack pointer exclusion predicate, mirroring `is_fp` in `x64_lea_strength_reduce.zed`. -/
def isFp (r : Gpr) : Bool := r == REG_RSP || r == REG_RBP

/-- Signed 32-bit immediate/displacement range check, mirroring `fits_i32`. -/
def fitsI32 (d : Int) : Bool := decide (-2147483648 ≤ d ∧ d ≤ 2147483647)

/-- Architectural 5-bit status flags subset of x86-64 `RFLAGS` read by `Jcc`/`CMOVcc`/`SETcc`. -/
structure RFlags where
  cf : Bool
  pf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- All 16 x86-64 condition codes (`Jcc`, `CMOVcc`, `SETcc`). -/
inductive CondCode where
  | o   -- OF = 1
  | no  -- OF = 0
  | b   -- CF = 1 (below / carry)
  | ae  -- CF = 0 (above or equal / not carry)
  | e   -- ZF = 1 (equal / zero)
  | ne  -- ZF = 0 (not equal / not zero)
  | be  -- CF = 1 ∨ ZF = 1 (below or equal)
  | a   -- CF = 0 ∧ ZF = 0 (above)
  | s   -- SF = 1 (sign / negative)
  | ns  -- SF = 0 (not sign / non-negative)
  | p   -- PF = 1 (parity even)
  | np  -- PF = 0 (parity odd)
  | l   -- SF ≠ OF (signed less)
  | ge  -- SF = OF (signed greater or equal)
  | le  -- ZF = 1 ∨ SF ≠ OF (signed less or equal)
  | g   -- ZF = 0 ∧ SF = OF (signed greater)
  deriving DecidableEq, Repr

/-- Exact Intel SDM Vol. 2 Table B-10 condition-code evaluation over `RFlags`. -/
def evalCC (cc : CondCode) (f : RFlags) : Bool :=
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
  | .p  => f.pf
  | .np => !f.pf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

/-- Intel SDM Vol. 1 §3.4.3.1 low-byte even parity (`PF = 1` iff low 8 bits have even popcount). -/
def parity8 (w : Word64) : Bool :=
  let b0 := w.getLsbD 0
  let b1 := w.getLsbD 1
  let b2 := w.getLsbD 2
  let b3 := w.getLsbD 3
  let b4 := w.getLsbD 4
  let b5 := w.getLsbD 5
  let b6 := w.getLsbD 6
  let b7 := w.getLsbD 7
  !(xor (xor (xor b0 b1) (xor b2 b3)) (xor (xor b4 b5) (xor b6 b7)))

/-- Exact 64-bit `ADD` flag update (`CF`, `PF`, `ZF`, `SF`, `OF`). -/
def addFlags64 (a b : Word64) : RFlags :=
  let res := a + b
  let cf := decide (a.toNat + b.toNat ≥ 2 ^ 64)
  let sa := a.msb
  let sb := b.msb
  let sr := res.msb
  let of := (sa == sb) && (sr != sa)
  { cf := cf, pf := parity8 res, zf := res == 0#64, sf := sr, of := of }

/-- Exact 64-bit `SUB` / `CMP` flag update (`CF`, `PF`, `ZF`, `SF`, `OF`). -/
def subFlags64 (a b : Word64) : RFlags :=
  let res := a - b
  let cf := decide (a.toNat < b.toNat)
  let sa := a.msb
  let sb := b.msb
  let sr := res.msb
  let of := (sa != sb) && (sr != sa)
  { cf := cf, pf := parity8 res, zf := res == 0#64, sf := sr, of := of }

/-- Exact 64-bit `SHL` flag update for shift count `sh : Fin 4` (`0..=3`).
    When `sh = 0`, x86-64 leaves `RFLAGS` completely unchanged.
    When `sh ∈ {1, 2, 3}`, `CF` receives the last bit shifted out (`bit (64 - sh)`),
    `SF`/`ZF`/`PF` reflect the shifted result, and `OF` reflects `msb(res) ^^ CF` for `sh = 1`. -/
def shlFlags64 (a : Word64) (sh : Fin 4) (old : RFlags) : RFlags :=
  if sh.val == 0 then old
  else
    let res := a <<< sh.val
    let cf := a.getLsbD (64 - sh.val)
    let of := if sh.val == 1 then (res.msb != cf) else old.of
    { cf := cf, pf := parity8 res, zf := res == 0#64, sf := res.msb, of := of }

/-- Exact 64-bit two-operand signed `IMUL r64, r64` flag update.
    Per Intel SDM Vol. 2: `CF` and `OF` are set iff the exact signed 128-bit product
    does not fit in signed 64-bit (`a.toInt * b.toInt ≠ (a * b).toInt`). -/
def imulFlags64 (a b : Word64) : RFlags :=
  let res := a * b
  let ov := decide (a.toInt * b.toInt ≠ res.toInt)
  { cf := ov, pf := parity8 res, zf := res == 0#64, sf := res.msb, of := ov }

/-- Architectural x86-64 machine state: 16 GPRs + 5-bit `RFLAGS`. -/
structure MachState where
  regs  : Gpr → Word64
  flags : RFlags

/-- Update a single GPR while leaving all other GPRs and `RFLAGS` untouched. -/
def MachState.writeReg (s : MachState) (r : Gpr) (v : Word64) : MachState :=
  { regs  := fun q => if q == r then v else s.regs q
    flags := s.flags }

/-- Update a single GPR and `RFLAGS` simultaneously (e.g., `ADD`, `SUB`, `SHL`, `IMUL`). -/
def MachState.writeRegFlags (s : MachState) (r : Gpr) (v : Word64) (f : RFlags) : MachState :=
  { regs  := fun q => if q == r then v else s.regs q
    flags := f }

/-- Update `RFLAGS` only while leaving all GPRs untouched (e.g., `CMP`). -/
def MachState.writeFlags (s : MachState) (f : RFlags) : MachState :=
  { regs  := s.regs
    flags := f }

theorem read_writeReg_eq (s : MachState) (r : Gpr) (v : Word64) :
    (s.writeReg r v).regs r = v := by
  simp [MachState.writeReg]

theorem read_writeReg_ne (s : MachState) (r q : Gpr) (v : Word64) (h : q ≠ r) :
    (s.writeReg r v).regs q = s.regs q := by
  simp [MachState.writeReg, h]

theorem read_writeRegFlags_eq (s : MachState) (r : Gpr) (v : Word64) (f : RFlags) :
    (s.writeRegFlags r v f).regs r = v := by
  simp [MachState.writeRegFlags]

theorem read_writeRegFlags_ne (s : MachState) (r q : Gpr) (v : Word64) (f : RFlags) (h : q ≠ r) :
    (s.writeRegFlags r v f).regs q = s.regs q := by
  simp [MachState.writeRegFlags, h]

theorem writeReg_flags_eq (s : MachState) (r : Gpr) (v : Word64) :
    (s.writeReg r v).flags = s.flags := rfl

/-! ============================================================================
    Part 2: 64-Bit Modular Ring Arithmetic Identities for 3-Address LEA
    ============================================================================ -/

/-- Exact 3-address x86-64 SIB LEA effective address calculation:
    `[base + idx * 2^sc + disp]` in `Z / 2^64 Z`. -/
def leaEffectiveAddr (base idx : Word64) (sc : Fin 4) (disp : Word64) : Word64 :=
  base + (idx <<< sc.val) + disp

/-- Valid x86-64 SIB scale factor (`{1, 2, 4, 8}`) to 2-bit shift (`Fin 4`),
    mirroring `x64_scale_factor_to_shift` in `x64_lea_strength_reduce.zed`. -/
def scaleFactorToShift (scaleFactor : Int) : Option (Fin 4) :=
  if scaleFactor == 1 then some ⟨0, by decide⟩
  else if scaleFactor == 2 then some ⟨1, by decide⟩
  else if scaleFactor == 4 then some ⟨2, by decide⟩
  else if scaleFactor == 8 then some ⟨3, by decide⟩
  else none

/-- Inverse map from 2-bit SIB shift (`Fin 4`) to scale factor (`{1, 2, 4, 8}`). -/
def shiftToScaleFactor (sc : Fin 4) : Int :=
  match sc.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 8

/-- Single-LEA multiply constant (`{3, 5, 9}`) to SIB scale shift (`{1, 2, 3}`),
    mirroring `x64_imul_const_to_lea_scale` in `x64_lea_strength_reduce.zed`. -/
def imulConstToLeaScale (factor : Int) : Option (Fin 4) :=
  if factor == 3 then some ⟨1, by decide⟩
  else if factor == 5 then some ⟨2, by decide⟩
  else if factor == 9 then some ⟨3, by decide⟩
  else none

/-- Theorem 2.1: Exact round-trip bijection between valid SIB scales `{1, 2, 4, 8}` and `Fin 4`. -/
theorem scaleFactorToShift_shiftToScaleFactor (sc : Fin 4) :
    scaleFactorToShift (shiftToScaleFactor sc) = some sc := by
  rcases sc with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Theorem 2.2: Any accepted `scaleFactor` equals `2 ^ sc.val` exactly. -/
theorem scaleFactorToShift_sound (sf : Int) (sc : Fin 4)
    (h : scaleFactorToShift sf = some sc) :
    sf = (2 ^ sc.val : Nat) := by
  unfold scaleFactorToShift at h
  split at h
  · injection h with hsc; subst hsc; simp_all
  · split at h
    · injection h with hsc; subst hsc; simp_all
    · split at h
      · injection h with hsc; subst hsc; simp_all
      · split at h
        · injection h with hsc; subst hsc; simp_all
        · cases h

/-- Theorem 2.3: Any accepted `imul` constant `factor` equals `1 + 2 ^ sc.val` exactly. -/
theorem imulConstToLeaScale_sound (factor : Int) (sc : Fin 4)
    (h : imulConstToLeaScale factor = some sc) :
    factor = 1 + (2 ^ sc.val : Nat) := by
  unfold imulConstToLeaScale at h
  split at h
  · injection h with hsc; subst hsc; simp_all
  · split at h
    · injection h with hsc; subst hsc; simp_all
    · split at h
      · injection h with hsc; subst hsc; simp_all
      · cases h

/-- Helper Lemma: Left shift by `k` on `Word64` equals multiplication by `2^k` modulo `2^64`. -/
theorem word64_shiftLeft_eq_mul_pow2 (x : Word64) (k : Nat) :
    x <<< k = x * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_eq_of_lt x.isLt]

/-- Helper Lemma: Left shift distributes over 64-bit modular addition for all `k`. -/
theorem word64_add_shiftLeft_distrib (a b : Word64) (k : Nat) :
    (a + b) <<< k = (a <<< k) + (b <<< k) := by
  rw [word64_shiftLeft_eq_mul_pow2, word64_shiftLeft_eq_mul_pow2, word64_shiftLeft_eq_mul_pow2]
  exact BitVec.add_mul

/-- Helper Lemma: Left shift distributes over 64-bit modular subtraction for all `k`. -/
theorem word64_sub_shiftLeft_distrib (a b : Word64) (k : Nat) :
    (a - b) <<< k = (a <<< k) + ((-b) <<< k) := by
  have hsub : a - b = a + (-b) := BitVec.sub_eq_add_neg a b
  rw [hsub]
  exact word64_add_shiftLeft_distrib a (-b) k

/-- Theorem 2.4 (`IMUL x, 3 -> LEA [x + x*2]`): Exact 64-bit identity across all wraparounds. -/
theorem lea_imul3_exact (x : Word64) :
    leaEffectiveAddr x x ⟨1, by decide⟩ 0#64 = x * 3#64 := by
  simp only [leaEffectiveAddr, BitVec.add_zero]
  rw [word64_shiftLeft_eq_mul_pow2]
  have h1 : x = x * 1#64 := (BitVec.mul_one x).symm
  conv => lhs; arg 1; rw [h1]
  rw [← BitVec.mul_add]
  rfl

/-- Theorem 2.5 (`IMUL x, 5 -> LEA [x + x*4]`): Exact 64-bit identity across all wraparounds. -/
theorem lea_imul5_exact (x : Word64) :
    leaEffectiveAddr x x ⟨2, by decide⟩ 0#64 = x * 5#64 := by
  simp only [leaEffectiveAddr, BitVec.add_zero]
  rw [word64_shiftLeft_eq_mul_pow2]
  have h1 : x = x * 1#64 := (BitVec.mul_one x).symm
  conv => lhs; arg 1; rw [h1]
  rw [← BitVec.mul_add]
  rfl

/-- Theorem 2.6 (`IMUL x, 9 -> LEA [x + x*8]`): Exact 64-bit identity across all wraparounds. -/
theorem lea_imul9_exact (x : Word64) :
    leaEffectiveAddr x x ⟨3, by decide⟩ 0#64 = x * 9#64 := by
  simp only [leaEffectiveAddr, BitVec.add_zero]
  rw [word64_shiftLeft_eq_mul_pow2]
  have h1 : x = x * 1#64 := (BitVec.mul_one x).symm
  conv => lhs; arg 1; rw [h1]
  rw [← BitVec.mul_add]
  rfl

/-- Unified Theorem 2.7: For any `factor` accepted by `imulConstToLeaScale`,
    `lea [x + x*2^sc + 0] = x * ofInt(factor)` bit-for-bit on all 64-bit inputs! -/
theorem lea_imul_const_exact (x : Word64) (factor : Int) (sc : Fin 4)
    (h : imulConstToLeaScale factor = some sc) :
    leaEffectiveAddr x x sc 0#64 = x * BitVec.ofInt 64 factor := by
  unfold imulConstToLeaScale at h
  split at h
  · rename_i h3
    have hf : factor = 3 := by simpa using h3
    injection h with hsc; subst hsc; subst hf
    exact lea_imul3_exact x
  · split at h
    · rename_i h5
      have hf : factor = 5 := by simpa using h5
      injection h with hsc; subst hsc; subst hf
      exact lea_imul5_exact x
    · split at h
      · rename_i h9
        have hf : factor = 9 := by simpa using h9
        injection h with hsc; subst hsc; subst hf
        exact lea_imul9_exact x
      · cases h

/-- Theorem 2.8 (`ADD r, d0; SHL r, sc; ADD base, r -> LEA [base + r*2^sc + (d0<<sc)]`):
    Exact 64-bit modular identity for `try_add_shl_add`. -/
theorem lea_add_shl_add_exact (base r d0 : Word64) (sc : Fin 4) :
    base + ((r + d0) <<< sc.val) = leaEffectiveAddr base r sc (d0 <<< sc.val) := by
  simp only [leaEffectiveAddr]
  rw [word64_add_shiftLeft_distrib, BitVec.add_assoc]

/-- Theorem 2.9 (`SUB r, d0; SHL r, sc; ADD base, r -> LEA [base + r*2^sc + ((-d0)<<sc)]`):
    Exact 64-bit modular identity for `try_add_shl_add` with `sub_ri`. -/
theorem lea_sub_shl_add_exact (base r d0 : Word64) (sc : Fin 4) :
    base + ((r - d0) <<< sc.val) = leaEffectiveAddr base r sc ((-d0) <<< sc.val) := by
  simp only [leaEffectiveAddr]
  rw [word64_sub_shiftLeft_distrib, BitVec.add_assoc]

/-- Theorem 2.10 (`SHL r, sc; ADD base, r; ADD dst, d2 -> LEA [base + r*2^sc + d2]`):
    Exact 64-bit modular identity for `try_shl_add`. -/
theorem lea_shl_add_imm_exact (base r d2 : Word64) (sc : Fin 4) :
    (base + (r <<< sc.val)) + d2 = leaEffectiveAddr base r sc d2 := rfl

/-- Theorem 2.11 (`LEA [base + idx*2^sc + d0]; ADD dst, d1 -> LEA [base + idx*2^sc + (d0+d1)]`):
    Exact 64-bit modular identity for `try_lea_disp`. -/
theorem lea_disp_fold_exact (base idx d0 d1 : Word64) (sc : Fin 4) :
    leaEffectiveAddr base idx sc d0 + d1 = leaEffectiveAddr base idx sc (d0 + d1) := by
  simp only [leaEffectiveAddr, BitVec.add_assoc]

/-- Theorem 2.12 (`MOV dst, src; ADD dst, src2 -> LEA dst, [src + src2*1 + 0]`):
    Exact 64-bit identity for 3-address non-destructive register addition. -/
theorem lea_add_rr_3addr_exact (src src2 : Word64) :
    src + src2 = leaEffectiveAddr src src2 ⟨0, by decide⟩ 0#64 := by
  simp only [leaEffectiveAddr, BitVec.shiftLeft_zero, BitVec.add_zero]

/-! ============================================================================
    Part 3: x86-64 Instruction Semantics, Flag-Neutrality of LEA & Jcc Outcomes
    ============================================================================ -/

/-- Core x86-64 instruction subset exercised by `x64_lea_strength_reduce.zed`
    plus flag producers (`cmpRR`, `cmpImm`) and flag consumers (`cmovCC`, `setCC`). -/
inductive Inst where
  | movRR  (dst src : Gpr)
  | movImm (dst : Gpr) (imm : Word64)
  | addRR  (dst src : Gpr)
  | addImm (dst : Gpr) (imm : Word64)
  | subImm (dst : Gpr) (imm : Word64)
  | shlImm (dst : Gpr) (sc : Fin 4)
  | imulRR (dst src : Gpr)
  | leaMem (dst base : Gpr) (disp : Word64)
  | leaSib (dst base idx : Gpr) (sc : Fin 4) (disp : Word64)
  | cmpRR  (lhs rhs : Gpr)
  | cmpImm (lhs : Gpr) (imm : Word64)
  | cmovCC (cc : CondCode) (dst src : Gpr)
  | setCC  (cc : CondCode) (dst : Gpr)
  deriving DecidableEq, Repr

/-- Exact single-instruction operational semantics on `MachState`. -/
def execInst (i : Inst) (s : MachState) : MachState :=
  match i with
  | .movRR dst src =>
      s.writeReg dst (s.regs src)
  | .movImm dst imm =>
      s.writeReg dst imm
  | .addRR dst src =>
      let a := s.regs dst
      let b := s.regs src
      s.writeRegFlags dst (a + b) (addFlags64 a b)
  | .addImm dst imm =>
      let a := s.regs dst
      s.writeRegFlags dst (a + imm) (addFlags64 a imm)
  | .subImm dst imm =>
      let a := s.regs dst
      s.writeRegFlags dst (a - imm) (subFlags64 a imm)
  | .shlImm dst sc =>
      let a := s.regs dst
      s.writeRegFlags dst (a <<< sc.val) (shlFlags64 a sc s.flags)
  | .imulRR dst src =>
      let a := s.regs dst
      let b := s.regs src
      s.writeRegFlags dst (a * b) (imulFlags64 a b)
  | .leaMem dst base disp =>
      s.writeReg dst (s.regs base + disp)
  | .leaSib dst base idx sc disp =>
      s.writeReg dst (leaEffectiveAddr (s.regs base) (s.regs idx) sc disp)
  | .cmpRR lhs rhs =>
      s.writeFlags (subFlags64 (s.regs lhs) (s.regs rhs))
  | .cmpImm lhs imm =>
      s.writeFlags (subFlags64 (s.regs lhs) imm)
  | .cmovCC cc dst src =>
      if evalCC cc s.flags then s.writeReg dst (s.regs src) else s
  | .setCC cc dst =>
      s.writeReg dst (if evalCC cc s.flags then 1#64 else 0#64)

/-- Sequential execution of an instruction list. -/
def execSeq (is : List Inst) (s : MachState) : MachState :=
  is.foldl (fun st inst => execInst inst st) s

/-- Outcome of a conditional branch `Jcc` at machine state `s`. -/
def branchTaken (cc : CondCode) (s : MachState) : Bool :=
  evalCC cc s.flags

theorem execSeq_nil (s : MachState) : execSeq [] s = s := rfl

theorem execSeq_cons (i : Inst) (is : List Inst) (s : MachState) :
    execSeq (i :: is) s = execSeq is (execInst i s) := rfl

theorem execSeq_append (is1 is2 : List Inst) (s : MachState) :
    execSeq (is1 ++ is2) s = execSeq is2 (execSeq is1 s) := by
  induction is1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, execSeq_cons]
      exact ih (execInst i s)

/-- Predicate identifying instructions that NEVER modify `RFLAGS`. -/
def isFlagNeutral (i : Inst) : Bool :=
  match i with
  | .movRR _ _          => true
  | .movImm _ _         => true
  | .leaMem _ _ _       => true
  | .leaSib _ _ _ _ _   => true
  | .cmovCC _ _ _       => true
  | .setCC _ _          => true
  | _                   => false

/-- Theorem 3.1: 3-address `LEA` (`leaSib`) NEVER modifies `RFLAGS`. -/
theorem execInst_leaSib_preserves_flags (dst base idx : Gpr) (sc : Fin 4) (disp : Word64)
    (s : MachState) :
    (execInst (.leaSib dst base idx sc disp) s).flags = s.flags := rfl

/-- Theorem 3.2: 2-address `LEA` (`leaMem`) NEVER modifies `RFLAGS`. -/
theorem execInst_leaMem_preserves_flags (dst base : Gpr) (disp : Word64) (s : MachState) :
    (execInst (.leaMem dst base disp) s).flags = s.flags := rfl

/-- Theorem 3.3: Every flag-neutral instruction preserves `RFLAGS` identically. -/
theorem execInst_flagNeutral_preserves_flags (i : Inst) (s : MachState)
    (h : isFlagNeutral i = true) :
    (execInst i s).flags = s.flags := by
  cases i <;> simp [isFlagNeutral, execInst, MachState.writeReg] at h ⊢
  rename_i cc dst src
  cases evalCC cc s.flags <;> rfl

/-- Theorem 3.4: Any sequence of flag-neutral instructions (such as 3-address `LEA` chains)
    preserves `RFLAGS` identically. -/
theorem execSeq_flagNeutral_preserves_flags (is : List Inst) (s : MachState)
    (h : ∀ i ∈ is, isFlagNeutral i = true) :
    (execSeq is s).flags = s.flags := by
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp only [execSeq_cons]
      have hi : isFlagNeutral i = true := h i (List.Mem.head rest)
      have hrest : ∀ j ∈ rest, isFlagNeutral j = true := fun j hj => h j (List.Mem.tail i hj)
      rw [ih (execInst i s) hrest]
      exact execInst_flagNeutral_preserves_flags i s hi

/-- Theorem 3.5 (Live-RFLAGS `Jcc` Preservation Across 3-Address `LEA`):
    For ANY prior flag-producing instruction `flagProd` (such as `CMP`, `ADD`, `SUB`, `IMUL`),
    inserting any sequence `leas` of 3-address `LEA` (or flag-neutral) instructions before `Jcc cc`
    preserves the exact branch outcome for all 16 condition codes `cc`! -/
theorem flagProd_leaChain_jcc_preserves_branch
    (flagProd : Inst) (leas : List Inst) (cc : CondCode) (s : MachState)
    (hNeutral : ∀ i ∈ leas, isFlagNeutral i = true) :
    branchTaken cc (execSeq (flagProd :: leas) s) = branchTaken cc (execInst flagProd s) := by
  simp only [branchTaken, execSeq_cons]
  rw [execSeq_flagNeutral_preserves_flags leas (execInst flagProd s) hNeutral]

/-- Theorem 3.6: 3-address `LEA` preserves every GPR other than `dst`. -/
theorem execInst_leaSib_preserves_other_regs
    (dst base idx r : Gpr) (sc : Fin 4) (disp : Word64) (s : MachState) (h : r ≠ dst) :
    (execInst (.leaSib dst base idx sc disp) s).regs r = s.regs r := by
  simp [execInst, MachState.writeReg, h]

/-! ============================================================================
    Part 4: Backward GPR & RFLAGS Liveness Analysis and Observable Equivalence
    ============================================================================ -/

/-- Live-out observation mask: which GPRs and whether `RFLAGS` are observed after a point. -/
structure LiveSet where
  liveRegs  : Gpr → Bool
  liveFlags : Bool

/-- Pointwise liveness ordering (`L1 ⊆ L2`). -/
def LiveLe (L1 L2 : LiveSet) : Prop :=
  (∀ r, L1.liveRegs r = true → L2.liveRegs r = true) ∧
  (L1.liveFlags = true → L2.liveFlags = true)

/-- Observable machine-state equivalence restricted to live GPRs and live `RFLAGS`. -/
def ObsEq (L : LiveSet) (s1 s2 : MachState) : Prop :=
  (∀ r, L.liveRegs r = true → s1.regs r = s2.regs r) ∧
  (L.liveFlags = true → s1.flags = s2.flags)

theorem ObsEq.refl (L : LiveSet) (s : MachState) : ObsEq L s s :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem ObsEq.symm {L : LiveSet} {s1 s2 : MachState} (h : ObsEq L s1 s2) : ObsEq L s2 s1 :=
  ⟨fun r hr => (h.1 r hr).symm, fun hf => (h.2 hf).symm⟩

theorem ObsEq.trans {L : LiveSet} {s1 s2 s3 : MachState}
    (h12 : ObsEq L s1 s2) (h23 : ObsEq L s2 s3) : ObsEq L s1 s3 :=
  ⟨fun r hr => (h12.1 r hr).trans (h23.1 r hr), fun hf => (h12.2 hf).trans (h23.2 hf)⟩

theorem ObsEq.weaken {L1 L2 : LiveSet} {s1 s2 : MachState}
    (hle : LiveLe L1 L2) (h : ObsEq L2 s1 s2) : ObsEq L1 s1 s2 :=
  ⟨fun r hr => h.1 r (hle.1 r hr), fun hf => h.2 (hle.2 hf)⟩

/-- Does instruction `i` read GPR `r`? -/
def instReadsReg (i : Inst) (r : Gpr) : Bool :=
  match i with
  | .movRR _ src          => r == src
  | .movImm _ _           => false
  | .addRR dst src        => r == dst || r == src
  | .addImm dst _         => r == dst
  | .subImm dst _         => r == dst
  | .shlImm dst _         => r == dst
  | .imulRR dst src       => r == dst || r == src
  | .leaMem _ base _      => r == base
  | .leaSib _ base idx _ _ => r == base || r == idx
  | .cmpRR lhs rhs        => r == lhs || r == rhs
  | .cmpImm lhs _         => r == lhs
  | .cmovCC _ dst src     => r == dst || r == src
  | .setCC _ _            => false

/-- Does instruction `i` unconditionally overwrite GPR `r`? -/
def instMustWriteReg (i : Inst) (r : Gpr) : Bool :=
  match i with
  | .movRR dst _         => r == dst
  | .movImm dst _        => r == dst
  | .addRR dst _         => r == dst
  | .addImm dst _        => r == dst
  | .subImm dst _        => r == dst
  | .shlImm dst _        => r == dst
  | .imulRR dst _        => r == dst
  | .leaMem dst _ _      => r == dst
  | .leaSib dst _ _ _ _  => r == dst
  | .cmpRR _ _           => false
  | .cmpImm _ _          => false
  | .cmovCC _ _ _        => false  -- conditional write!
  | .setCC _ dst         => r == dst

/-- Does instruction `i` read `RFLAGS`? -/
def instReadsFlags (i : Inst) : Bool :=
  match i with
  | .shlImm _ sc   => sc.val != 1  -- `shl r, 0` preserves all flags; `shl r, 2/3` preserves `OF`
  | .cmovCC _ _ _  => true
  | .setCC _ _     => true
  | _              => false

/-- Does instruction `i` unconditionally overwrite ALL 5 `RFLAGS` bits? -/
def instKillsAllFlags (i : Inst) : Bool :=
  match i with
  | .addRR _ _    => true
  | .addImm _ _   => true
  | .subImm _ _   => true
  | .imulRR _ _   => true
  | .cmpRR _ _    => true
  | .cmpImm _ _   => true
  | _             => false

/-- Exact backward liveness transfer function for a single instruction. -/
def liveBeforeInst (i : Inst) (after : LiveSet) : LiveSet :=
  { liveRegs  := fun r => instReadsReg i r || (after.liveRegs r && !instMustWriteReg i r)
    liveFlags := instReadsFlags i || (after.liveFlags && !instKillsAllFlags i) }

/-- Exact backward liveness transfer function for a sequence of instructions. -/
def liveBeforeSeq (is : List Inst) (after : LiveSet) : LiveSet :=
  is.foldr liveBeforeInst after

theorem liveBeforeSeq_nil (after : LiveSet) : liveBeforeSeq [] after = after := rfl

theorem liveBeforeSeq_cons (i : Inst) (is : List Inst) (after : LiveSet) :
    liveBeforeSeq (i :: is) after = liveBeforeInst i (liveBeforeSeq is after) := rfl

theorem liveBeforeSeq_append (is1 is2 : List Inst) (after : LiveSet) :
    liveBeforeSeq (is1 ++ is2) after = liveBeforeSeq is1 (liveBeforeSeq is2 after) := by
  induction is1 with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, liveBeforeSeq_cons, ih]

/-- Theorem 4.1 (Fundamental Single-Instruction Liveness Soundness):
    If two states agree on `liveBeforeInst i after`, then executing `i` produces
    states that agree on `after`. -/
theorem execInst_respects_obsEq (i : Inst) (after : LiveSet) (s1 s2 : MachState)
    (h : ObsEq (liveBeforeInst i after) s1 s2) :
    ObsEq after (execInst i s1) (execInst i s2) := by
  rcases h with ⟨hreg, hflg⟩
  cases i with
  | movRR dst src =>
      have hsrc : s1.regs src = s2.regs src := hreg src (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeReg, hsrc]
        · simp only [execInst, MachState.writeReg, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro hf
        exact hflg (by simp [liveBeforeInst, instReadsFlags, instKillsAllFlags, hf])
  | movImm dst imm =>
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeReg]
        · simp only [execInst, MachState.writeReg, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro hf
        exact hflg (by simp [liveBeforeInst, instReadsFlags, instKillsAllFlags, hf])
  | addRR dst src =>
      have hdst : s1.regs dst = s2.regs dst := hreg dst (by simp [liveBeforeInst, instReadsReg])
      have hsrc : s1.regs src = s2.regs src := hreg src (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeRegFlags, hdst, hsrc]
        · simp only [execInst, MachState.writeRegFlags, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro _
        simp [execInst, MachState.writeRegFlags, hdst, hsrc]
  | addImm dst imm =>
      have hdst : s1.regs dst = s2.regs dst := hreg dst (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeRegFlags, hdst]
        · simp only [execInst, MachState.writeRegFlags, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
      · intro _
        simp [execInst, MachState.writeRegFlags, hdst]
  | subImm dst imm =>
      have hdst : s1.regs dst = s2.regs dst := hreg dst (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeRegFlags, hdst]
        · simp only [execInst, MachState.writeRegFlags, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
      · intro _
        simp [execInst, MachState.writeRegFlags, hdst]
  | shlImm dst sc =>
      have hdst : s1.regs dst = s2.regs dst := hreg dst (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeRegFlags, hdst]
        · simp only [execInst, MachState.writeRegFlags, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
      · intro hf
        have hfeq : s1.flags = s2.flags :=
          hflg (by simp [liveBeforeInst, instReadsFlags, instKillsAllFlags, hf])
        simp [execInst, MachState.writeRegFlags, hdst, hfeq]
  | imulRR dst src =>
      have hdst : s1.regs dst = s2.regs dst := hreg dst (by simp [liveBeforeInst, instReadsReg])
      have hsrc : s1.regs src = s2.regs src := hreg src (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeRegFlags, hdst, hsrc]
        · simp only [execInst, MachState.writeRegFlags, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro _
        simp [execInst, MachState.writeRegFlags, hdst, hsrc]
  | leaMem dst base disp =>
      have hbase : s1.regs base = s2.regs base := hreg base (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeReg, hbase]
        · simp only [execInst, MachState.writeReg, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro hf
        exact hflg (by simp [liveBeforeInst, instReadsFlags, instKillsAllFlags, hf])
  | leaSib dst base idx sc disp =>
      have hbase : s1.regs base = s2.regs base := hreg base (by simp [liveBeforeInst, instReadsReg])
      have hidx : s1.regs idx = s2.regs idx := hreg idx (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeReg, hbase, hidx]
        · simp only [execInst, MachState.writeReg, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro hf
        exact hflg (by simp [liveBeforeInst, instReadsFlags, instKillsAllFlags, hf])
  | cmpRR lhs rhs =>
      have hlhs : s1.regs lhs = s2.regs lhs := hreg lhs (by simp [liveBeforeInst, instReadsReg])
      have hrhs : s1.regs rhs = s2.regs rhs := hreg rhs (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
      · intro _
        simp [execInst, MachState.writeFlags, hlhs, hrhs]
  | cmpImm lhs imm =>
      have hlhs : s1.regs lhs = s2.regs lhs := hreg lhs (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
      · intro _
        simp [execInst, MachState.writeFlags, hlhs]
  | cmovCC cc dst src =>
      have hfeq : s1.flags = s2.flags := hflg (by simp [liveBeforeInst, instReadsFlags])
      have hdst : s1.regs dst = s2.regs dst := hreg dst (by simp [liveBeforeInst, instReadsReg])
      have hsrc : s1.regs src = s2.regs src := hreg src (by simp [liveBeforeInst, instReadsReg])
      constructor
      · intro r hr
        simp only [execInst, hfeq]
        cases evalCC cc s2.flags
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
        · simp only [↓reduceIte, MachState.writeReg]
          by_cases hrd : r = dst
          · subst hrd; simp [hsrc]
          · simp only [beq_iff_eq, hrd, ↓reduceIte]
            exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr])
      · intro _
        simp only [execInst, hfeq]
        cases evalCC cc s2.flags <;> simp [MachState.writeReg, hfeq]
  | setCC cc dst =>
      have hfeq : s1.flags = s2.flags := hflg (by simp [liveBeforeInst, instReadsFlags])
      constructor
      · intro r hr
        by_cases hrd : r = dst
        · subst hrd; simp [execInst, MachState.writeReg, hfeq]
        · simp only [execInst, MachState.writeReg, beq_iff_eq, hrd, ↓reduceIte]
          exact hreg r (by simp [liveBeforeInst, instReadsReg, instMustWriteReg, hr, hrd])
      · intro _
        simp [execInst, MachState.writeReg, hfeq]

/-- Theorem 4.2 (Sequence Liveness Soundness):
    Lifts `execInst_respects_obsEq` inductively to arbitrary instruction sequences. -/
theorem execSeq_respects_obsEq (is : List Inst) (after : LiveSet) (s1 s2 : MachState)
    (h : ObsEq (liveBeforeSeq is after) s1 s2) :
    ObsEq after (execSeq is s1) (execSeq is s2) := by
  induction is generalizing s1 s2 with
  | nil => exact h
  | cons i rest ih =>
      simp only [execSeq_cons]
      simp only [liveBeforeSeq_cons] at h
      exact ih (execInst i s1) (execInst i s2)
        (execInst_respects_obsEq i (liveBeforeSeq rest after) s1 s2 h)

/-- Theorem 4.3 (Whole-Block Contextual Congruence):
    If `oldSeq` and `newSeq` are observably equivalent at `liveBeforeSeq post after`,
    then replacing `oldSeq` with `newSeq` inside `pre ++ oldSeq ++ post` preserves
    observable equivalence at `after` for ALL initial states `s` (including any
    trailing `Jcc`/`CMOVcc`/`SETcc` in `post`)! -/
theorem rewrite_in_context_sound
    (pre oldSeq newSeq post : List Inst) (after : LiveSet) (s : MachState)
    (hEq : ∀ st, ObsEq (liveBeforeSeq post after) (execSeq oldSeq st) (execSeq newSeq st)) :
    ObsEq after (execSeq (pre ++ oldSeq ++ post) s) (execSeq (pre ++ newSeq ++ post) s) := by
  rw [List.append_assoc, List.append_assoc, execSeq_append, execSeq_append,
      execSeq_append, execSeq_append]
  exact execSeq_respects_obsEq post after _ _ (hEq (execSeq pre s))

/-- Flag-safety gate mirroring `flags_safe` in `x64_lea_strength_reduce.zed`:
    `RFLAGS` must be dead after the rewritten instruction, and no immediately following
    overflow branch (`JO`/`JNO`) or other `Jcc` may consume its flags. -/
def flagsSafe (after : LiveSet) (nextJcc : Option CondCode) : Bool :=
  !after.liveFlags && nextJcc.isNone

theorem flagsSafe_implies_flags_dead (after : LiveSet) (nextJcc : Option CondCode)
    (h : flagsSafe after nextJcc = true) :
    after.liveFlags = false := by
  unfold flagsSafe at h
  cases hlf : after.liveFlags <;> simp [hlf] at h ⊢

/-! ============================================================================
    Part 5: Soundness Theorems for All 3-Address LEA Strength-Reduction Rules
    ============================================================================ -/

/-- Rule 1a (`step_imul` with dead constant register):
    `[movImm kreg k, imulRR dst src]` -> `[leaSib dst xreg xreg sc 0]`
    when `k ∈ {3, 5, 9}`, `dst ≠ src`, `kreg ∈ {dst, src}`, `kreg` is dead (or overwritten
    by `dst = kreg`), and `RFLAGS` is dead (`after.liveFlags = false`). -/
theorem imul_const_to_lea_dead_k_sound
    (dst src kreg : Gpr) (factor : Int) (sc : Fin 4) (after : LiveSet) (s : MachState)
    (hScale : imulConstToLeaScale factor = some sc)
    (hNe : dst ≠ src)
    (hKreg : src = kreg ∨ dst = kreg)
    (hKdead : dst = kreg ∨ after.liveRegs kreg = false)
    (hFlagsDead : after.liveFlags = false) :
    let xreg := if src == kreg then dst else src
    ObsEq after
      (execSeq [.movImm kreg (BitVec.ofInt 64 factor), .imulRR dst src] s)
      (execSeq [.leaSib dst xreg xreg sc 0#64] s) := by
  intro xreg
  constructor
  · intro r hr
    by_cases hrd : r = dst
    · rw [hrd]
      rcases hKreg with hsk | hdk
      · subst hsk
        have hx : xreg = dst := by simp [xreg]
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hx]
        simp only [beq_iff_eq, hNe, ↓reduceIte]
        exact (lea_imul_const_exact (s.regs dst) factor sc hScale).symm
      · subst hdk
        have hne_sym : src ≠ dst := hNe.symm
        have hx : xreg = src := by simp [xreg, hne_sym]
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hx]
        simp only [beq_iff_eq, hne_sym, ↓reduceIte]
        rw [BitVec.mul_comm]
        exact (lea_imul_const_exact (s.regs src) factor sc hScale).symm
    · have hrk : r ≠ kreg := by
        intro hEq
        subst hEq
        rcases hKdead with hdk | hdead
        · exact hrd hdk.symm
        · rw [hdead] at hr; cases hr
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_iff_eq, hrd, hrk, ↓reduceIte]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 1b (`step_imul` with live constant register `kreg ≠ dst`):
    `[movImm kreg k, imulRR dst src]` -> `[movImm kreg k, leaSib dst xreg xreg sc 0]`
    preserves `ObsEq after` even when `kreg` remains live after the multiply! -/
theorem imul_const_to_lea_keep_k_sound
    (dst src kreg : Gpr) (factor : Int) (sc : Fin 4) (after : LiveSet) (s : MachState)
    (hScale : imulConstToLeaScale factor = some sc)
    (hNe : dst ≠ src)
    (hSrcK : src = kreg)
    (hFlagsDead : after.liveFlags = false) :
    ObsEq after
      (execSeq [.movImm kreg (BitVec.ofInt 64 factor), .imulRR dst src] s)
      (execSeq [.movImm kreg (BitVec.ofInt 64 factor), .leaSib dst dst dst sc 0#64] s) := by
  subst hSrcK
  constructor
  · intro r _
    by_cases hrd : r = dst
    · rw [hrd]
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_self_eq_true, ↓reduceIte]
      simp only [beq_iff_eq, hNe, ↓reduceIte]
      exact (lea_imul_const_exact (s.regs dst) factor sc hScale).symm
    · simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_iff_eq, hrd, ↓reduceIte]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 2a (`try_add_shl_add`):
    `[addImm r d0, shlImm r sc, addRR dst src]` -> `[leaSib dst base r sc (d0 <<< sc.val)]`
    when `dst ≠ src`, `r ∈ {dst, src}`, `r` is dead (or overwritten by `dst = r`), and
    `RFLAGS` is dead (`after.liveFlags = false`). -/
theorem add_shl_add_to_lea_sound
    (dst src r : Gpr) (d0 : Word64) (sc : Fin 4) (after : LiveSet) (s : MachState)
    (hNe : dst ≠ src)
    (hR : dst = r ∨ src = r)
    (hRdead : dst = r ∨ after.liveRegs r = false)
    (hFlagsDead : after.liveFlags = false) :
    let base := if dst == r then src else dst
    ObsEq after
      (execSeq [.addImm r d0, .shlImm r sc, .addRR dst src] s)
      (execSeq [.leaSib dst base r sc (d0 <<< sc.val)] s) := by
  intro base
  constructor
  · intro q hq
    by_cases hqd : q = dst
    · rw [hqd]
      rcases hR with hdr | hsr
      · subst hdr
        have hbase : base = src := by simp [base]
        have hne_sym : src ≠ dst := hNe.symm
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hbase]
        simp only [beq_iff_eq, hne_sym, ↓reduceIte]
        rw [BitVec.add_comm]
        exact lea_add_shl_add_exact (s.regs src) (s.regs dst) d0 sc
      · subst hsr
        have hbase : base = dst := by simp [base, hNe]
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hbase]
        simp only [beq_iff_eq, hNe, ↓reduceIte]
        exact lea_add_shl_add_exact (s.regs dst) (s.regs src) d0 sc
    · have hqr : q ≠ r := by
        intro hEq
        subst hEq
        rcases hRdead with hdr | hdead
        · exact hqd hdr.symm
        · rw [hdead] at hq; cases hq
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_iff_eq, hqd, hqr, ↓reduceIte]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 2b (`try_shl_add` 2-instruction form):
    `[shlImm r sc, addRR dst src]` -> `[leaSib dst base r sc 0]`. -/
theorem shl_add_to_lea_sound
    (dst src r : Gpr) (sc : Fin 4) (after : LiveSet) (s : MachState)
    (hNe : dst ≠ src)
    (hR : dst = r ∨ src = r)
    (hRdead : dst = r ∨ after.liveRegs r = false)
    (hFlagsDead : after.liveFlags = false) :
    let base := if dst == r then src else dst
    ObsEq after
      (execSeq [.shlImm r sc, .addRR dst src] s)
      (execSeq [.leaSib dst base r sc 0#64] s) := by
  intro base
  constructor
  · intro q hq
    by_cases hqd : q = dst
    · rw [hqd]
      rcases hR with hdr | hsr
      · subst hdr
        have hbase : base = src := by simp [base]
        have hne_sym : src ≠ dst := hNe.symm
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hbase, leaEffectiveAddr, BitVec.add_zero]
        simp only [beq_iff_eq, hne_sym, ↓reduceIte]
        exact BitVec.add_comm _ _
      · subst hsr
        have hbase : base = dst := by simp [base, hNe]
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hbase, leaEffectiveAddr, BitVec.add_zero]
        simp only [beq_iff_eq, hNe, ↓reduceIte]
    · have hqr : q ≠ r := by
        intro hEq
        subst hEq
        rcases hRdead with hdr | hdead
        · exact hqd hdr.symm
        · rw [hdead] at hq; cases hq
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_iff_eq, hqd, hqr, ↓reduceIte]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 2c (`try_shl_add` 3-instruction form with trailing `addImm`):
    `[shlImm r sc, addRR dst src, addImm dst d2]` -> `[leaSib dst base r sc d2]`. -/
theorem shl_add_imm_to_lea_sound
    (dst src r : Gpr) (sc : Fin 4) (d2 : Word64) (after : LiveSet) (s : MachState)
    (hNe : dst ≠ src)
    (hR : dst = r ∨ src = r)
    (hRdead : dst = r ∨ after.liveRegs r = false)
    (hFlagsDead : after.liveFlags = false) :
    let base := if dst == r then src else dst
    ObsEq after
      (execSeq [.shlImm r sc, .addRR dst src, .addImm dst d2] s)
      (execSeq [.leaSib dst base r sc d2] s) := by
  intro base
  constructor
  · intro q hq
    by_cases hqd : q = dst
    · rw [hqd]
      rcases hR with hdr | hsr
      · subst hdr
        have hbase : base = src := by simp [base]
        have hne_sym : src ≠ dst := hNe.symm
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hbase, leaEffectiveAddr]
        simp only [beq_iff_eq, hne_sym, ↓reduceIte]
        rw [BitVec.add_comm (s.regs dst <<< sc.val) (s.regs src)]
      · subst hsr
        have hbase : base = dst := by simp [base, hNe]
        simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
          beq_self_eq_true, ↓reduceIte, hbase, leaEffectiveAddr]
        simp only [beq_iff_eq, hNe, ↓reduceIte]
    · have hqr : q ≠ r := by
        intro hEq
        subst hEq
        rcases hRdead with hdr | hdead
        · exact hqd hdr.symm
        · rw [hdead] at hq; cases hq
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_iff_eq, hqd, hqr, ↓reduceIte]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 2d (`try_lea_disp`):
    `[leaSib dst base idx sc d0, addImm dst d1]` -> `[leaSib dst base idx sc (d0 + d1)]`. -/
theorem lea_disp_add_fold_sound
    (dst base idx : Gpr) (sc : Fin 4) (d0 d1 : Word64) (after : LiveSet) (s : MachState)
    (hFlagsDead : after.liveFlags = false) :
    ObsEq after
      (execSeq [.leaSib dst base idx sc d0, .addImm dst d1] s)
      (execSeq [.leaSib dst base idx sc (d0 + d1)] s) := by
  constructor
  · intro q _
    by_cases hqd : q = dst
    · rw [hqd]
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_self_eq_true, ↓reduceIte]
      exact lea_disp_fold_exact (s.regs base) (s.regs idx) d0 d1 sc
    · simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_iff_eq, hqd, ↓reduceIte]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 3a (`step_copy_lea` with `addImm`):
    `[movRR dst src, addImm dst imm]` -> `[leaMem dst src imm]`. -/
theorem mov_add_imm_to_lea_sound
    (dst src : Gpr) (imm : Word64) (after : LiveSet) (s : MachState)
    (hFlagsDead : after.liveFlags = false) :
    ObsEq after
      (execSeq [.movRR dst src, .addImm dst imm] s)
      (execSeq [.leaMem dst src imm] s) := by
  constructor
  · intro q _
    by_cases hqd : q = dst
    · rw [hqd]
      simp [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags]
    · simp [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags, hqd]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 3b (`step_copy_lea` with `subImm`):
    `[movRR dst src, subImm dst imm]` -> `[leaMem dst src (-imm)]`. -/
theorem mov_sub_imm_to_lea_sound
    (dst src : Gpr) (imm : Word64) (after : LiveSet) (s : MachState)
    (hFlagsDead : after.liveFlags = false) :
    ObsEq after
      (execSeq [.movRR dst src, .subImm dst imm] s)
      (execSeq [.leaMem dst src (-imm)] s) := by
  constructor
  · intro q _
    by_cases hqd : q = dst
    · rw [hqd]
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_self_eq_true, ↓reduceIte]
      exact BitVec.sub_eq_add_neg (s.regs src) imm
    · simp [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags, hqd]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 3c (`step_copy_lea` with 3-address `addRR`):
    `[movRR dst src, addRR dst src2]` -> `[leaSib dst src src2 0 0]` when `src2 ≠ dst`. -/
theorem mov_add_rr_to_lea_sound
    (dst src src2 : Gpr) (after : LiveSet) (s : MachState)
    (hNe : src2 ≠ dst)
    (hFlagsDead : after.liveFlags = false) :
    ObsEq after
      (execSeq [.movRR dst src, .addRR dst src2] s)
      (execSeq [.leaSib dst src src2 ⟨0, by decide⟩ 0#64] s) := by
  constructor
  · intro q _
    by_cases hqd : q = dst
    · rw [hqd]
      simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags,
        beq_self_eq_true, ↓reduceIte]
      simp only [beq_iff_eq, hNe, ↓reduceIte]
      exact lea_add_rr_3addr_exact (s.regs src) (s.regs src2)
    · simp [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, MachState.writeRegFlags, hqd]
  · intro hf
    rw [hFlagsDead] at hf; cases hf

/-- Rule 3d (`step_copy_lea` with `leaSib` — UNCONDITIONAL LIVE-RFLAGS PRESERVATION!):
    `[movRR dst src, leaSib dst b idx sc disp]` -> `[leaSib dst nb nx sc disp]`
    preserves ALL GPRs AND ALL `RFLAGS` bits (even when `RFLAGS` is LIVE!), because
    neither `mov` nor `lea` touches `RFLAGS`! -/
theorem mov_lea_sib_fold_exact_live_flags
    (dst src b idx : Gpr) (sc : Fin 4) (disp : Word64) (s : MachState) :
    let nb := if b == dst then src else b
    let nx := if idx == dst then src else idx
    execSeq [.movRR dst src, .leaSib dst b idx sc disp] s =
      execSeq [.leaSib dst nb nx sc disp] s := by
  intro nb nx
  simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg]
  have hnb : (if b == dst then s.regs src else s.regs b) = s.regs nb := by
    by_cases hb : b = dst
    · subst hb; simp [nb]
    · simp [nb, hb]
  have hnx : (if idx == dst then s.regs src else s.regs idx) = s.regs nx := by
    by_cases hx : idx = dst
    · subst hx; simp [nx]
    · simp [nx, hx]
  rw [hnb, hnx]
  congr 1
  funext q
  by_cases hq : q = dst <;> simp [hq]

/-- Rule 3e (`step_copy_lea` with `leaMem` — UNCONDITIONAL LIVE-RFLAGS PRESERVATION!):
    `[movRR dst src, leaMem dst dst disp]` -> `[leaMem dst src disp]`
    preserves ALL GPRs AND ALL `RFLAGS` bits even when `RFLAGS` is LIVE! -/
theorem mov_lea_mem_fold_exact_live_flags
    (dst src : Gpr) (disp : Word64) (s : MachState) :
    execSeq [.movRR dst src, .leaMem dst dst disp] s =
      execSeq [.leaMem dst src disp] s := by
  simp only [execSeq_cons, execSeq_nil, execInst, MachState.writeReg, beq_self_eq_true, ↓reduceIte]
  congr 1
  funext q
  by_cases hq : q = dst <;> simp [hq]

/-! ============================================================================
    Part 6: Executable Checked Rewriter, Master Soundness & Concrete Witnesses
    ============================================================================ -/

/-- Checked single-window peephole rewriter mirroring `x64_lea_strength_reduce.zed`.
    Enforces `!cryptosafe`, `!isFp`, `flagsSafe`, `imulConstToLeaScale`, and liveness guards. -/
def tryRewriteWindow (cryptosafe : Bool) (after : LiveSet) (nextJcc : Option CondCode)
    (win : List Inst) : Option (List Inst) :=
  if cryptosafe then none
  else
    match win with
    | [.movImm kreg k, .imulRR dst src] =>
        if !flagsSafe after nextJcc || dst == src || isFp dst || isFp src || isFp kreg then none
        else if !(src == kreg || dst == kreg) then none
        else
          match imulConstToLeaScale k.toInt with
          | none => none
          | some sc =>
              if dst == kreg || !after.liveRegs kreg then
                let xreg := if src == kreg then dst else src
                some [.leaSib dst xreg xreg sc 0#64]
              else if src == kreg then
                some [.movImm kreg k, .leaSib dst dst dst sc 0#64]
              else none
    | [.addImm r d0, .shlImm r' sc, .addRR dst src] =>
        if !flagsSafe after nextJcc || r != r' || dst == src || isFp dst || isFp src || isFp r then none
        else if !(dst == r || src == r) then none
        else if !(dst == r || !after.liveRegs r) then none
        else
          let base := if dst == r then src else dst
          some [.leaSib dst base r sc (d0 <<< sc.val)]
    | [.shlImm r sc, .addRR dst src, .addImm dst' d2] =>
        if !flagsSafe after nextJcc || dst != dst' || dst == src || isFp dst || isFp src || isFp r then none
        else if !(dst == r || src == r) then none
        else if !(dst == r || !after.liveRegs r) then none
        else
          let base := if dst == r then src else dst
          some [.leaSib dst base r sc d2]
    | [.leaSib dst base idx sc d0, .addImm dst' d1] =>
        if !flagsSafe after nextJcc || dst != dst' || isFp dst then none
        else some [.leaSib dst base idx sc (d0 + d1)]
    | [.movRR dst src, .addImm dst' imm] =>
        if !flagsSafe after nextJcc || dst != dst' || isFp dst || isFp src then none
        else some [.leaMem dst src imm]
    | [.movRR dst src, .subImm dst' imm] =>
        if !flagsSafe after nextJcc || dst != dst' || isFp dst || isFp src then none
        else some [.leaMem dst src (-imm)]
    | [.movRR dst src, .addRR dst' src2] =>
        if !flagsSafe after nextJcc || dst != dst' || src2 == dst || isFp dst || isFp src || isFp src2 then none
        else some [.leaSib dst src src2 ⟨0, by decide⟩ 0#64]
    | [.movRR dst src, .leaSib dst' b idx sc disp] =>
        if dst != dst' || isFp dst || isFp src then none
        else
          let nb := if b == dst then src else b
          let nx := if idx == dst then src else idx
          some [.leaSib dst nb nx sc disp]
    | [.movRR dst src, .leaMem dst' base disp] =>
        if dst != dst' || base != dst || isFp dst || isFp src then none
        else some [.leaMem dst src disp]
    | _ => none

/-- Helper: `BitVec.ofInt 64 k.toInt = k` for all `k : Word64`. -/
theorem bitvec64_ofInt_toInt (k : Word64) : BitVec.ofInt 64 k.toInt = k :=
  BitVec.ofInt_toInt

/-- Theorem 6.1 (Master Checked Rewriter Soundness):
    For ANY `cryptosafe` flag, ANY live-out set `after`, ANY trailing `Jcc`, ANY instruction
    window `win`, and ANY initial machine state `s`, if `tryRewriteWindow` returns `some win'`,
    then `execSeq win s` and `execSeq win' s` are observably equivalent at `after`! -/
theorem tryRewriteWindow_sound
    (cryptosafe : Bool) (after : LiveSet) (nextJcc : Option CondCode)
    (win win' : List Inst) (s : MachState)
    (h : tryRewriteWindow cryptosafe after nextJcc win = some win') :
    ObsEq after (execSeq win s) (execSeq win' s) := by
  unfold tryRewriteWindow at h
  split at h
  · cases h
  · split at h
    · -- movImm + imulRR
      rename_i kreg k dst src
      split at h
      · cases h
      · rename_i hGuard1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc
          · simp [hfs] at hGuard1
          · rfl
        have hFdead : after.liveFlags = false := flagsSafe_implies_flags_dead after nextJcc hFs
        have hNe : dst ≠ src := by
          intro heq; subst heq; simp at hGuard1
        split at h
        · cases h
        · rename_i hGuard2
          have hKreg : src = kreg ∨ dst = kreg := by
            by_cases h1 : src = kreg
            · exact Or.inl h1
            · by_cases h2 : dst = kreg
              · exact Or.inr h2
              · simp [h1, h2] at hGuard2
          split at h
          · cases h
          · rename_i sc hSc
            split at h
            · rename_i hKdeadB
              injection h with hW; subst hW
              have hKdead : dst = kreg ∨ after.liveRegs kreg = false := by
                by_cases h1 : dst = kreg
                · exact Or.inl h1
                · simp [h1] at hKdeadB; exact Or.inr hKdeadB
              have h1 := imul_const_to_lea_dead_k_sound dst src kreg k.toInt sc after s
                hSc hNe hKreg hKdead hFdead
              rwa [bitvec64_ofInt_toInt] at h1
            · split at h
              · rename_i hSrcK
                injection h with hW; subst hW
                have hsk : src = kreg := by simpa using hSrcK
                have h1 := imul_const_to_lea_keep_k_sound dst src kreg k.toInt sc after s
                  hSc hNe hsk hFdead
                rwa [bitvec64_ofInt_toInt] at h1
              · cases h
    · -- addImm + shlImm + addRR
      rename_i r d0 r' sc dst src
      split at h
      · cases h
      · rename_i hG1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc <;> simp_all
        have hFdead := flagsSafe_implies_flags_dead after nextJcc hFs
        have hrr : r = r' := by
          by_cases he : r = r'
          · exact he
          · simp [he] at hG1
        subst hrr
        have hNe : dst ≠ src := by
          intro heq; subst heq; simp at hG1
        split at h
        · cases h
        · rename_i hG2
          have hR : dst = r ∨ src = r := by
            by_cases h1 : dst = r
            · exact Or.inl h1
            · by_cases h2 : src = r
              · exact Or.inr h2
              · simp [h1, h2] at hG2
          split at h
          · cases h
          · rename_i hG3
            have hRdead : dst = r ∨ after.liveRegs r = false := by
              by_cases h1 : dst = r
              · exact Or.inl h1
              · simp [h1] at hG3; exact Or.inr hG3
            injection h with hW; subst hW
            exact add_shl_add_to_lea_sound dst src r d0 sc after s hNe hR hRdead hFdead
    · -- shlImm + addRR + addImm
      rename_i r sc dst src dst' d2
      split at h
      · cases h
      · rename_i hG1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc <;> simp_all
        have hFdead := flagsSafe_implies_flags_dead after nextJcc hFs
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        subst hdd
        have hNe : dst ≠ src := by
          intro heq; subst heq; simp at hG1
        split at h
        · cases h
        · rename_i hG2
          have hR : dst = r ∨ src = r := by
            by_cases h1 : dst = r
            · exact Or.inl h1
            · by_cases h2 : src = r
              · exact Or.inr h2
              · simp [h1, h2] at hG2
          split at h
          · cases h
          · rename_i hG3
            have hRdead : dst = r ∨ after.liveRegs r = false := by
              by_cases h1 : dst = r
              · exact Or.inl h1
              · simp [h1] at hG3; exact Or.inr hG3
            injection h with hW; subst hW
            exact shl_add_imm_to_lea_sound dst src r sc d2 after s hNe hR hRdead hFdead
    · -- leaSib + addImm
      rename_i dst base idx sc d0 dst' d1
      split at h
      · cases h
      · rename_i hG1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc <;> simp_all
        have hFdead := flagsSafe_implies_flags_dead after nextJcc hFs
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        subst hdd
        injection h with hW; subst hW
        exact lea_disp_add_fold_sound dst base idx sc d0 d1 after s hFdead
    · -- movRR + addImm
      rename_i dst src dst' imm
      split at h
      · cases h
      · rename_i hG1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc <;> simp_all
        have hFdead := flagsSafe_implies_flags_dead after nextJcc hFs
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        subst hdd
        injection h with hW; subst hW
        exact mov_add_imm_to_lea_sound dst src imm after s hFdead
    · -- movRR + subImm
      rename_i dst src dst' imm
      split at h
      · cases h
      · rename_i hG1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc <;> simp_all
        have hFdead := flagsSafe_implies_flags_dead after nextJcc hFs
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        subst hdd
        injection h with hW; subst hW
        exact mov_sub_imm_to_lea_sound dst src imm after s hFdead
    · -- movRR + addRR
      rename_i dst src dst' src2
      split at h
      · cases h
      · rename_i hG1
        have hFs : flagsSafe after nextJcc = true := by
          cases hfs : flagsSafe after nextJcc <;> simp_all
        have hFdead := flagsSafe_implies_flags_dead after nextJcc hFs
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        subst hdd
        have hNe : src2 ≠ dst := by
          intro heq; subst heq; simp at hG1
        injection h with hW; subst hW
        exact mov_add_rr_to_lea_sound dst src src2 after s hNe hFdead
    · -- movRR + leaSib (unconditional live-RFLAGS preservation!)
      rename_i dst src dst' b idx sc disp
      split at h
      · cases h
      · rename_i hG1
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        subst hdd
        injection h with hW; subst hW
        rw [mov_lea_sib_fold_exact_live_flags]
        exact ObsEq.refl after _
    · -- movRR + leaMem (unconditional live-RFLAGS preservation!)
      rename_i dst src dst' base disp
      split at h
      · cases h
      · rename_i hG1
        have hdd : dst = dst' := by
          by_cases he : dst = dst'
          · exact he
          · simp [he] at hG1
        have hbd : base = dst := by
          by_cases he : base = dst
          · exact he
          · simp [he] at hG1
        subst hdd; subst hbd
        injection h with hW; subst hW
        rw [mov_lea_mem_fold_exact_live_flags]
        exact ObsEq.refl after _
    · cases h

/-- Theorem 6.2 (`@cryptosafe` Verbatim Preservation):
    When `cryptosafe = true`, `tryRewriteWindow` NEVER rewrites any window. -/
theorem cryptosafe_never_rewrites (after : LiveSet) (nextJcc : Option CondCode) (win : List Inst) :
    tryRewriteWindow true after nextJcc win = none := rfl

/-! ### Concrete Executable Witnesses (`decide` / `rfl`) -/

/-- Default concrete test state for executable witnesses. -/
def sampleState : MachState :=
  { regs := fun r =>
      if r == REG_RAX then 0x5555555555555556#64
      else if r == REG_RCX then 0x1000#64
      else if r == REG_RDX then 7#64
      else if r == REG_R8  then 5#64
      else if r == REG_R9  then 5#64
      else if r == REG_R10 then 0x6000000000000000#64
      else 0#64
    flags := { cf := false, pf := false, zf := false, sf := false, of := false } }

/-- Witness 1: 64-bit wraparound `IMUL x, 3 -> LEA [x + x*2]` produces bit-exact `0x0000000000000002#64`
    and leaves `RFLAGS` untouched. -/
theorem witness_imul3_64bit_wraparound :
    let x := 0x5555555555555556#64
    leaEffectiveAddr x x ⟨1, by decide⟩ 0#64 = x * 3#64 ∧
    leaEffectiveAddr x x ⟨1, by decide⟩ 0#64 = 2#64 := by
  decide

/-- Witness 2: 3-address `IMUL x, 5` and `IMUL x, 9` concrete bit-exact checks. -/
theorem witness_imul5_and_imul9_concrete :
    let x := 0x123456789ABCDEF1#64
    leaEffectiveAddr x x ⟨2, by decide⟩ 0#64 = x * 5#64 ∧
    leaEffectiveAddr x x ⟨3, by decide⟩ 0#64 = x * 9#64 := by
  decide

/-- Witness 3: 3-instruction array stride chain `[add rdx, 3; shl rdx, 3; add rcx, rdx]`
    folds to single 3-address `lea rcx, [rcx + rdx*8 + 24]` with bit-exact result `0x1050#64`. -/
theorem witness_add_shl_add_stride_concrete :
    let orig := execSeq [.addImm REG_RDX 3#64, .shlImm REG_RDX ⟨3, by decide⟩, .addRR REG_RCX REG_RDX] sampleState
    let opt  := execSeq [.leaSib REG_RCX REG_RCX REG_RDX ⟨3, by decide⟩ 24#64] sampleState
    orig.regs REG_RCX = 0x1050#64 ∧ opt.regs REG_RCX = 0x1050#64 := by
  decide

/-- Witness 4: Live `RFLAGS` from `CMP r8, r9` (`5 == 5` -> `ZF=true`) are preserved identically
    across an intervening 3-address `LEA rcx, [rcx + rdx*4 + 16]` for `JE`, `JNE`, `JL`, `JGE`, `JO`. -/
theorem witness_cmp_lea_jcc_preserves_live_flags :
    let afterCmp := execInst (.cmpRR REG_R8 REG_R9) sampleState
    let afterLea := execInst (.leaSib REG_RCX REG_RCX REG_RDX ⟨2, by decide⟩ 16#64) afterCmp
    afterLea.flags = afterCmp.flags ∧
    branchTaken .e  afterLea = true ∧
    branchTaken .ne afterLea = false ∧
    branchTaken .l  afterLea = false ∧
    branchTaken .ge afterLea = true ∧
    branchTaken .o  afterLea = false := by
  decide

/-- Witness 5: `tryRewriteWindow` folds `mov + leaSib` even when `liveFlags = true` and `nextJcc = some .e`,
    preserving live `RFLAGS` verbatim! -/
theorem witness_mov_lea_sib_allowed_under_live_flags :
    let liveAll : LiveSet := { liveRegs := fun _ => true, liveFlags := true }
    tryRewriteWindow false liveAll (some .e)
      [.movRR REG_RAX REG_RCX, .leaSib REG_RAX REG_RAX REG_RDX ⟨2, by decide⟩ 8#64] =
    some [.leaSib REG_RAX REG_RCX REG_RDX ⟨2, by decide⟩ 8#64] := by
  rfl

/-! ============================================================================
    Part 7: Negative Counterexample Theorems (Necessity of Every Soundness Guard)
    ============================================================================ -/

/-- Counterexample 1 (Dropping `flags_safe` on `IMUL -> LEA` breaks `JO` overflow detection!):
    With `rax = 0x4000000000000000` (`2^62`), `k = 3`, and initial `OF = false`:
    - Original `imul rax, rcx` sets `OF = true` (`3 * 2^62` overflows signed `i64`), so `JO` IS TAKEN.
    - Unguarded `lea rax, [rax + rax*2]` leaves `OF = false`, so `JO` IS NOT TAKEN!
    - Our checked rewriter `tryRewriteWindow` rejects this fold (`none`) whenever `liveFlags = true`
      or `nextJcc = some .o`! -/
theorem neg_imul_to_lea_clobbers_live_jo_overflow :
    let s0 : MachState :=
      { regs := fun r => if r == REG_RAX then 0x4000000000000000#64 else 0#64
        flags := { cf := false, pf := false, zf := false, sf := false, of := false } }
    let orig := execSeq [.movImm REG_RCX 3#64, .imulRR REG_RAX REG_RCX] s0
    let buggy := execSeq [.leaSib REG_RAX REG_RAX REG_RAX ⟨1, by decide⟩ 0#64] s0
    let liveO : LiveSet := { liveRegs := fun r => r == REG_RAX, liveFlags := true }
    orig.regs REG_RAX = buggy.regs REG_RAX ∧
    branchTaken .o orig = true ∧
    branchTaken .o buggy = false ∧
    branchTaken .o orig ≠ branchTaken .o buggy ∧
    tryRewriteWindow false liveO (some .o) [.movImm REG_RCX 3#64, .imulRR REG_RAX REG_RCX] = none := by
  decide

/-- Counterexample 2 (Dropping `flags_safe` on `ADD+Jcc -> LEA+Jcc` breaks `JE`/`JZ`!):
    With `src = 0xFFFFFFFFFFFFFFFF` (`-1`), `imm = 1`, and initial `ZF = false`:
    - Original `mov rax, rcx; add rax, 1` wraps to `0` and sets `ZF = true` -> `JE` IS TAKEN.
    - Unguarded `lea rax, [rcx + 1]` computes `0` but leaves `ZF = false` -> `JE` IS NOT TAKEN!
    - Our checked rewriter rejects this fold (`none`) whenever `liveFlags = true`! -/
theorem neg_add_imm_to_lea_clobbers_live_jz :
    let s0 : MachState :=
      { regs := fun r => if r == REG_RCX then 0xFFFFFFFFFFFFFFFF#64 else 0#64
        flags := { cf := false, pf := false, zf := false, sf := false, of := false } }
    let orig := execSeq [.movRR REG_RAX REG_RCX, .addImm REG_RAX 1#64] s0
    let buggy := execSeq [.leaMem REG_RAX REG_RCX 1#64] s0
    let liveZ : LiveSet := { liveRegs := fun r => r == REG_RAX, liveFlags := true }
    orig.regs REG_RAX = 0#64 ∧
    buggy.regs REG_RAX = 0#64 ∧
    branchTaken .e orig = true ∧
    branchTaken .e buggy = false ∧
    tryRewriteWindow false liveZ (some .e) [.movRR REG_RAX REG_RCX, .addImm REG_RAX 1#64] = none := by
  decide

/-- Counterexample 3 (Why `ADD` clobbers live `RFLAGS` between `CMP` and `Jcc`, while `LEA` preserves them!):
    After `cmp r8, r9` (`5 == 5`, so `ZF = true`), computing `rax := rdx + 1` (`rdx = 7 -> 8`):
    - Using `mov rax, rdx; add rax, 1` CLOBBERS `ZF` from `true` to `false` -> `JE` FAILS!
    - Using 3-address `lea rax, [rdx + 1]` PRESERVES `ZF = true` -> `JE` SUCCEEDS! -/
theorem neg_add_clobbers_cmp_jcc_while_lea_preserves :
    let sCmp := execInst (.cmpRR REG_R8 REG_R9) sampleState
    let sAdd := execSeq [.movRR REG_RAX REG_RDX, .addImm REG_RAX 1#64] sCmp
    let sLea := execInst (.leaMem REG_RAX REG_RDX 1#64) sCmp
    sAdd.regs REG_RAX = sLea.regs REG_RAX ∧
    branchTaken .e sCmp = true ∧
    branchTaken .e sLea = true ∧
    branchTaken .e sAdd = false ∧
    branchTaken .e sAdd ≠ branchTaken .e sCmp := by
  decide

/-- Counterexample 4 (Why `IMUL` clobbers live `RFLAGS` between `CMP` and `JL`, while 3-address `LEA` preserves them!):
    After `cmp rdx, rcx` (`7 < 0x1000`, so `SF = true, OF = false`, `JL = true`),
    computing `rax := r10 * 5` (`r10 = 0x6000000000000000`, `5 * r10 = 0xE000000000000000` mod 2^64,
    so `SF = true` AND `OF = true`):
    - Using `imul` CLOBBERS `OF` to `true` (making `SF == OF`) and flips `JL` from `true` to `false`!
    - Using 3-address `lea rax, [r10 + r10*4]` PRESERVES `JL = true`! -/
theorem neg_imul_clobbers_cmp_jl_while_lea_preserves :
    let sCmp  := execInst (.cmpRR REG_RDX REG_RCX) sampleState
    let sImul := execSeq [.movImm REG_RAX 5#64, .imulRR REG_RAX REG_R10] sCmp
    let sLea  := execInst (.leaSib REG_RAX REG_R10 REG_R10 ⟨2, by decide⟩ 0#64) sCmp
    sImul.regs REG_RAX = sLea.regs REG_RAX ∧
    branchTaken .l sCmp = true ∧
    branchTaken .l sLea = true ∧
    branchTaken .l sImul = false ∧
    branchTaken .l sImul ≠ branchTaken .l sCmp := by
  decide

/-- Counterexample 5 (Fail-closed rejection of invalid SIB scales `{3, 6, 7}` and unsupported `IMUL` constants `{6, 7, 10}`):
    Mirrors `x64_scale_factor_to_shift` and `x64_imul_const_to_lea_scale` returning `-1`. -/
theorem neg_invalid_sib_scales_and_imul_consts_rejected :
    scaleFactorToShift 0 = none ∧
    scaleFactorToShift 3 = none ∧
    scaleFactorToShift 6 = none ∧
    scaleFactorToShift 7 = none ∧
    imulConstToLeaScale 6 = none ∧
    imulConstToLeaScale 7 = none ∧
    imulConstToLeaScale 10 = none := by
  decide

/-- Counterexample 6 (Dropping the `r_dead` liveness guard on `add+shl+add -> lea` corrupts live `r`!):
    In `[add rdx, 3; shl rdx, 3; add rcx, rdx]` -> `[lea rcx, [rcx + rdx*8 + 24]]`,
    the original mutates `rdx` from `7` to `80` (`(7 + 3) << 3`), while the folded `lea`
    leaves `rdx = 7`! Thus if `rdx` is live after the sequence, the rewrite is unsound,
    and `tryRewriteWindow` rejects it fail-closed (`none`). -/
theorem neg_live_temp_reg_breaks_add_shl_add_fold :
    let orig := execSeq [.addImm REG_RDX 3#64, .shlImm REG_RDX ⟨3, by decide⟩, .addRR REG_RCX REG_RDX] sampleState
    let opt  := execSeq [.leaSib REG_RCX REG_RCX REG_RDX ⟨3, by decide⟩ 24#64] sampleState
    let liveRdx : LiveSet := { liveRegs := fun r => r == REG_RCX || r == REG_RDX, liveFlags := false }
    orig.regs REG_RCX = opt.regs REG_RCX ∧
    orig.regs REG_RDX = 80#64 ∧
    opt.regs REG_RDX = 7#64 ∧
    orig.regs REG_RDX ≠ opt.regs REG_RDX ∧
    tryRewriteWindow false liveRdx none
      [.addImm REG_RDX 3#64, .shlImm REG_RDX ⟨3, by decide⟩, .addRR REG_RCX REG_RDX] = none := by
  decide

/-- Counterexample 7 (`@cryptosafe` gate blocks otherwise eligible `mov+add -> lea` rewrite):
    Ensures constant-time `@cryptosafe` instruction streams are preserved verbatim. -/
theorem neg_cryptosafe_blocks_eligible_rewrite :
    let deadAll : LiveSet := { liveRegs := fun r => r == REG_RAX, liveFlags := false }
    tryRewriteWindow false deadAll none [.movRR REG_RAX REG_RCX, .addImm REG_RAX 16#64] =
      some [.leaMem REG_RAX REG_RCX 16#64] ∧
    tryRewriteWindow true deadAll none [.movRR REG_RAX REG_RCX, .addImm REG_RAX 16#64] = none := by
  decide

end ZedVerify.W92.X64LeaStrengthReduceFlagsPreservSound
