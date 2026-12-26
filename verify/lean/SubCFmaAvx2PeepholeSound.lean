/-
  Wave 94 — Formal Verification (`w94_lean_07_subc_fma_avx2_peep`):
  Multi-Architecture Peephole Rewrite & SubC/FMA/AVX2 Post-RA Soundness
  (`verify/lean/SubCFmaAvx2PeepholeSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero external imports;
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `partial`, zero `native_decide`).

  Formalizes semantic preservation on 64-bit bitvectors (`BitVec 64`) and integers (`Int`)
  across x86-64, ARM64, and RV64 backends (mirroring `zed/backend/x64_full/x64_subc_post_ra_opt.zed`,
  `zed/backend/x64_full/x64_peephole_spill_bypass.zed`, `zed/backend/x64_full/x64_lea_strength_reduce.zed`,
  `zed/backend/x64_full/x64_cmov_branchless_opt.zed`, `zed/backend/arm64_full/arm64_opt_branch_csel.zed`,
  and `zed/backend/riscv64_full/rv64_zba_zbb_loop_peep.zed`):

  1. **LEA / Scaled-Add Folding (`BitVec 64` & `Int`)**:
     - x86-64 `LEA [base + idx * s + disp]` (`s ∈ {1, 2, 4, 8}`, `idx ≠ RSP (4)`, `fits_i32 disp`),
       single-step multipliers `{2, 3, 5, 9}`, 2-step LEA chains `{6, 10, 15, 18, 25, 27, 45, 81}`,
       and 3-operand `add3` with `RSP` base/index commutation, preserving `RFLAGS`.
     - Signed `Int` exactness under non-overflowing bounds (`-2^63 ≤ v < 2^63`).
     - ARM64 shifted-register `ADD Xd, Xn, Xm, LSL #k` (`k ∈ {0, 1, 2, 3}`), preserving `NZCV`.
     - RV64 Zba `SH1ADD` / `SH2ADD` / `SH3ADD` with `x0` hardwired-zero preservation.
     - Counterexample proving `LEA` cannot replace `ADD` when `RFLAGS` is live.

  2. **Branchless Conditional Selection (`CMOVcc` / `CSEL` / `Zicond`)**:
     - x86-64 1-target and 2-target diamond `CMOVcc` (including inverted condition code) on
       pure, trap-free arms preserving registers, memory, `RFLAGS`, and trap status.
     - ARM64 `CSEL`, `CSINC`, `CSET`, and `CSINV` equivalence to branching selection.
     - RV64 Zicond `(czero.eqz t cond) | (czero.nez f cond) = if cond ≠ 0 then t else f`
       for all 64-bit bitvectors.
     - Counterexample proving eager `CMOV` over a trapping arm (`sdiv` by 0 / faulting load)
       is unsound.

  3. **Redundant Move Elimination & Private Stack Spill-Reload Forwarding**:
     - Self-move (`mov r, r`), dead overwrite (`mov r, a; mov r, b`), transitive copy forwarding
       (`mov r1, r0; mov r2, r1`), and inverse roundtrip move (`mov r1, r0; mov r0, r1`).
     - Private frame-slot (`[fp + disp]`, `disp < 0`, 8-byte aligned, non-escaping frame)
       immediate and windowed spill-reload forwarding proved by structural induction over
       arbitrary intervening instruction sequences satisfying `WindowSafe`.
     - Counterexamples proving soundness breaks on intervening `src` clobber or aliasing store.

  4. **SubC Post-RA Gate, `@cryptosafe` Bypass, and AVX2/FMA Peephole Gating**:
     - Byte/instruction-exact `@cryptosafe` bypass and fail-closed verification rollback.
     - 4-lane AVX2 64-bit integer peepholes (`vpxor` self-zeroing, `vpaddq` identity/associativity,
       `vpsubq` self-zeroing).
     - Strict IEEE-754 non-contracting FP guard (`allowApproxFp = false` forbids `mul+add -> fma`)
       with a concrete rounding counterexample showing double-rounding ≠ single-rounding FMA.
-/

namespace SubCFmaAvx2PeepholeSound

-- ============================================================================
-- Section 1: Shared 64-Bit Machine State, Registers, Flags & Core Lemmas
-- ============================================================================

/-- Target architecture covered by the peephole formalization. -/
inductive Arch where
  | x64
  | arm64
  | rv64
  deriving DecidableEq, Repr

/-- Unified 32-register index (x86-64 uses 0..15, ARM64 0..31, RV64 x0..x31). -/
abbrev Reg := Fin 32

/-- Architectural special register indices. -/
def regX64Rsp : Reg := ⟨4, by decide⟩
def regX64Rbp : Reg := ⟨5, by decide⟩
def regArm64Xzr : Reg := ⟨31, by decide⟩
def regRv64Zero : Reg := ⟨0, by decide⟩

/-- Architectural condition flags (x86-64 RFLAGS / ARM64 NZCV subset). -/
structure Flags where
  zf : Bool
  sf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Default zeroed flags. -/
def Flags.zero : Flags := ⟨false, false, false, false⟩

/-- 64-bit architectural machine state. -/
structure MachState where
  regs : Reg → BitVec 64
  mem : BitVec 64 → BitVec 64
  flags : Flags
  trapped : Bool

/-- Read a register (RV64 `x0` is hardwired to zero). -/
def MachState.readReg (arch : Arch) (s : MachState) (r : Reg) : BitVec 64 :=
  match arch with
  | .rv64 => if r == regRv64Zero then 0#64 else s.regs r
  | _ => s.regs r

/-- Write a register directly. -/
def MachState.setReg (s : MachState) (r : Reg) (v : BitVec 64) : MachState :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Architecture-aware register write (ignores writes to RV64 `x0`). -/
def MachState.writeReg (arch : Arch) (s : MachState) (r : Reg) (v : BitVec 64) : MachState :=
  match arch with
  | .rv64 => if r == regRv64Zero then s else s.setReg r v
  | _ => s.setReg r v

/-- Write a 64-bit word to memory. -/
def MachState.setMem (s : MachState) (addr : BitVec 64) (v : BitVec 64) : MachState :=
  { s with mem := fun a => if a = addr then v else s.mem a }

/-- Update architectural flags. -/
def MachState.setFlags (s : MachState) (f : Flags) : MachState :=
  { s with flags := f }

/-- Mark machine state as trapped. -/
def MachState.trap (s : MachState) : MachState :=
  { s with trapped := true }

/-- Observable equivalence relative to a live-register predicate `live`. -/
def StateEqLive (live : Reg → Bool) (s1 s2 : MachState) : Prop :=
  (∀ r, live r = true → s1.regs r = s2.regs r) ∧
  s1.mem = s2.mem ∧
  s1.flags = s2.flags ∧
  s1.trapped = s2.trapped

theorem stateEqLive_refl (live : Reg → Bool) (s : MachState) :
    StateEqLive live s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem stateEqLive_symm {live : Reg → Bool} {s1 s2 : MachState}
    (h : StateEqLive live s1 s2) : StateEqLive live s2 s1 :=
  ⟨fun r hr => (h.1 r hr).symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem stateEqLive_trans {live : Reg → Bool} {s1 s2 s3 : MachState}
    (h1 : StateEqLive live s1 s2) (h2 : StateEqLive live s2 s3) :
    StateEqLive live s1 s3 :=
  ⟨fun r hr => (h1.1 r hr).trans (h2.1 r hr),
   h1.2.1.trans h2.2.1,
   h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.trans h2.2.2.2⟩

theorem setReg_read_same (s : MachState) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).regs r = v := by
  simp [MachState.setReg]

theorem setReg_read_other (s : MachState) {r r' : Reg} (h : r' ≠ r) (v : BitVec 64) :
    (s.setReg r v).regs r' = s.regs r' := by
  simp [MachState.setReg, h]

theorem setReg_self_id (s : MachState) (r : Reg) :
    s.setReg r (s.regs r) = s := by
  cases s with
  | mk regs mem flags trapped =>
    simp only [MachState.setReg, MachState.mk.injEq, and_true]
    funext r'
    by_cases h : r' = r
    · subst h; simp
    · simp [h]

theorem setReg_overwrite (s : MachState) (r : Reg) (v1 v2 : BitVec 64) :
    (s.setReg r v1).setReg r v2 = s.setReg r v2 := by
  cases s with
  | mk regs mem flags trapped =>
    simp only [MachState.setReg, MachState.mk.injEq, and_true]
    funext r'
    by_cases h : r' = r <;> simp [h]

theorem setReg_comm (s : MachState) {r1 r2 : Reg} (h : r1 ≠ r2) (v1 v2 : BitVec 64) :
    (s.setReg r1 v1).setReg r2 v2 = (s.setReg r2 v2).setReg r1 v1 := by
  cases s with
  | mk regs mem flags trapped =>
    simp only [MachState.setReg, MachState.mk.injEq, and_true]
    funext r'
    by_cases h1 : r' = r1
    · subst h1
      simp [h]
    · by_cases h2 : r' = r2
      · subst h2
        simp [h1]
      · simp [h1, h2]

theorem setMem_read_same (s : MachState) (a v : BitVec 64) :
    (s.setMem a v).mem a = v := by
  simp [MachState.setMem]

theorem setMem_read_other (s : MachState) {a a' : BitVec 64} (h : a' ≠ a) (v : BitVec 64) :
    (s.setMem a v).mem a' = s.mem a' := by
  simp [MachState.setMem, h]

theorem setMem_preserves_regs (s : MachState) (a v : BitVec 64) :
    (s.setMem a v).regs = s.regs := rfl

theorem setReg_preserves_mem (s : MachState) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).mem = s.mem := rfl

theorem setReg_preserves_flags (s : MachState) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).flags = s.flags := rfl

theorem setReg_preserves_trapped (s : MachState) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).trapped = s.trapped := rfl

theorem writeReg_rv64_zero_id (s : MachState) (v : BitVec 64) :
    s.writeReg .rv64 regRv64Zero v = s := by
  simp [MachState.writeReg]

theorem readReg_rv64_zero_always_zero (s : MachState) :
    s.readReg .rv64 regRv64Zero = 0#64 := by
  simp [MachState.readReg]

-- ============================================================================
-- Section 2: Multi-Arch LEA & Scaled-Add Folding (x86-64, ARM64, RV64 Zba)
-- ============================================================================

/-- Valid SIB / shifted-add scale factors `{1, 2, 4, 8}`. -/
inductive Scale where
  | s1
  | s2
  | s4
  | s8
  deriving DecidableEq, Repr

def Scale.shiftAmt : Scale → Nat
  | .s1 => 0
  | .s2 => 1
  | .s4 => 2
  | .s8 => 3

def Scale.mulFactor : Scale → BitVec 64
  | .s1 => 1#64
  | .s2 => 2#64
  | .s4 => 4#64
  | .s8 => 8#64

def Scale.intFactor : Scale → Int
  | .s1 => 1
  | .s2 => 2
  | .s4 => 4
  | .s8 => 8

/-- Exact 64-bit equivalence between left shift by `sc.shiftAmt` and multiplication by `sc.mulFactor`. -/
theorem bv64_shiftLeft_eq_mul_scale (x : BitVec 64) (sc : Scale) :
    x <<< sc.shiftAmt = x * sc.mulFactor := by
  cases sc <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Scale.shiftAmt, Scale.mulFactor, BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-- Signed 32-bit displacement range check (`fits_i32` in `zed/backend/x64_full/superopt.zed`). -/
def fitsI32 (disp : Int) : Bool :=
  decide (-2147483648 ≤ disp ∧ disp ≤ 2147483647)

/-- x86-64 SIB encoding legality predicate: `index ≠ RSP (4)` and `fitsI32 disp`. -/
def x64LeaSibLegal (idx : Reg) (disp : Int) : Bool :=
  (idx != regX64Rsp) && fitsI32 disp

/-- Effective address calculation `base + (idx <<< sc.shiftAmt) + disp` in 64-bit modular arithmetic. -/
def leaAddr (base idx : BitVec 64) (sc : Scale) (disp : BitVec 64) : BitVec 64 :=
  base + (idx <<< sc.shiftAmt) + disp

/-- Reference multi-step computation `base + idx * factor + disp`. -/
def mulAddRef (base idx : BitVec 64) (sc : Scale) (disp : BitVec 64) : BitVec 64 :=
  base + idx * sc.mulFactor + disp

/-- Core x86-64 LEA bitvector soundness theorem: `lea [base + idx*s + disp]` matches `base + idx*s + disp`. -/
theorem x64_lea_eq_mulAddRef (base idx : BitVec 64) (sc : Scale) (disp : BitVec 64) :
    leaAddr base idx sc disp = mulAddRef base idx sc disp := by
  unfold leaAddr mulAddRef
  rw [bv64_shiftLeft_eq_mul_scale]

/-- x86-64 machine-state semantics of `lea dst, [base + idx*s + disp]` (does NOT modify `RFLAGS`). -/
def execX64Lea (s : MachState) (dst base idx : Reg) (sc : Scale) (disp : BitVec 64) : MachState :=
  s.setReg dst (leaAddr (s.regs base) (s.regs idx) sc disp)

/-- Reference 3-instruction x86-64 sequence `shl tmp, idx, sh; add tmp, base; add dst, tmp, disp`
    when flags are dead (only `dst` and dead `tmp` modified). -/
def execX64ShiftAddSeq (s : MachState) (dst tmp base idx : Reg) (sc : Scale) (disp : BitVec 64)
    (fAfter : Flags) : MachState :=
  let v1 := s.regs idx <<< sc.shiftAmt
  let s1 := s.setReg tmp v1
  let v2 := s1.regs base + s1.regs tmp
  let s2 := s1.setReg tmp v2
  let v3 := s2.regs tmp + disp
  (s2.setReg dst v3).setFlags fAfter

/-- Soundness of folding `shl + add + add` into a single `LEA` when `tmp` is dead, `tmp ≠ base`,
    and downstream `RFLAGS` is not observed (or comparing register/memory/trap state). -/
theorem x64_lea_fold_sound (s : MachState) (dst tmp base idx : Reg) (sc : Scale) (disp : BitVec 64)
    (fAfter : Flags) (hTmpNeBase : tmp ≠ base) (live : Reg → Bool)
    (hTmpDead : tmp ≠ dst → live tmp = false) :
    let sLea := execX64Lea s dst base idx sc disp
    let sSeq := execX64ShiftAddSeq s dst tmp base idx sc disp fAfter
    (∀ r, live r = true → sLea.regs r = sSeq.regs r) ∧
    sLea.mem = sSeq.mem ∧
    sLea.trapped = sSeq.trapped := by
  refine ⟨?_, rfl, rfl⟩
  intro r hr
  have hBaseNeTmp : base ≠ tmp := hTmpNeBase.symm
  by_cases hRd : r = dst
  · subst hRd
    simp only [execX64Lea, execX64ShiftAddSeq, leaAddr, MachState.setReg, MachState.setFlags,
      ite_true, hBaseNeTmp, ite_false]
  · have hNeTmp : r ≠ tmp := by
      intro hEq
      subst hEq
      have hDead := hTmpDead hRd
      rw [hDead] at hr
      cases hr
    simp only [execX64Lea, execX64ShiftAddSeq, MachState.setReg, MachState.setFlags,
      hRd, hNeTmp, ite_false]

/-- `LEA` strictly preserves `RFLAGS`. -/
theorem x64_lea_preserves_flags (s : MachState) (dst base idx : Reg) (sc : Scale) (disp : BitVec 64) :
    (execX64Lea s dst base idx sc disp).flags = s.flags := rfl

/-- Helper: `leaAddr x x sc 0#64 = x * (1 + sc.mulFactor)` in modular 64-bit arithmetic. -/
private theorem leaAddr_self_zero (x : BitVec 64) (sc : Scale) :
    leaAddr x x sc 0#64 = x * (1#64 + sc.mulFactor) := by
  rw [x64_lea_eq_mulAddRef]
  unfold mulAddRef
  rw [BitVec.add_zero, BitVec.mul_add, BitVec.mul_one]

/-- Single-instruction LEA constant-multiplier strength reduction: `k ∈ {2, 3, 5, 9}`. -/
theorem x64_lea_mul2 (x : BitVec 64) : leaAddr x x .s1 0#64 = x * 2#64 := by
  simpa [Scale.mulFactor] using leaAddr_self_zero x .s1

theorem x64_lea_mul3 (x : BitVec 64) : leaAddr x x .s2 0#64 = x * 3#64 := by
  simpa [Scale.mulFactor] using leaAddr_self_zero x .s2

theorem x64_lea_mul5 (x : BitVec 64) : leaAddr x x .s4 0#64 = x * 5#64 := by
  simpa [Scale.mulFactor] using leaAddr_self_zero x .s4

theorem x64_lea_mul9 (x : BitVec 64) : leaAddr x x .s8 0#64 = x * 9#64 := by
  simpa [Scale.mulFactor] using leaAddr_self_zero x .s8

/-- Two-instruction LEA chain constant-multiplier strength reduction:
    `k ∈ {6, 10, 15, 18, 25, 27, 45, 81}` (mirroring `LEA2_LEA_PLAN` in `superopt.zed`). -/
theorem x64_lea2_mul6 (x : BitVec 64) :
    let t := leaAddr x x .s2 0#64; leaAddr t t .s1 0#64 = x * 6#64 := by
  dsimp only; rw [x64_lea_mul3, x64_lea_mul2, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul10 (x : BitVec 64) :
    let t := leaAddr x x .s4 0#64; leaAddr t t .s1 0#64 = x * 10#64 := by
  dsimp only; rw [x64_lea_mul5, x64_lea_mul2, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul15 (x : BitVec 64) :
    let t := leaAddr x x .s2 0#64; leaAddr t t .s4 0#64 = x * 15#64 := by
  dsimp only; rw [x64_lea_mul3, x64_lea_mul5, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul18 (x : BitVec 64) :
    let t := leaAddr x x .s8 0#64; leaAddr t t .s1 0#64 = x * 18#64 := by
  dsimp only; rw [x64_lea_mul9, x64_lea_mul2, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul25 (x : BitVec 64) :
    let t := leaAddr x x .s4 0#64; leaAddr t t .s4 0#64 = x * 25#64 := by
  dsimp only; rw [x64_lea_mul5, x64_lea_mul5, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul27 (x : BitVec 64) :
    let t := leaAddr x x .s2 0#64; leaAddr t t .s8 0#64 = x * 27#64 := by
  dsimp only; rw [x64_lea_mul3, x64_lea_mul9, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul45 (x : BitVec 64) :
    let t := leaAddr x x .s4 0#64; leaAddr t t .s8 0#64 = x * 45#64 := by
  dsimp only; rw [x64_lea_mul5, x64_lea_mul9, BitVec.mul_assoc]; rfl

theorem x64_lea2_mul81 (x : BitVec 64) :
    let t := leaAddr x x .s8 0#64; leaAddr t t .s8 0#64 = x * 81#64 := by
  dsimp only; rw [x64_lea_mul9, x64_lea_mul9, BitVec.mul_assoc]; rfl

/-- 3-operand `add3` commutation: when `idx = RSP`, swapping `base` and `idx` preserves exact value
    for scale 1 (`lea [idx + base*1 + disp] = base + idx + disp`). -/
theorem x64_lea_add3_commute_rsp (a b disp : BitVec 64) :
    leaAddr a b .s1 disp = leaAddr b a .s1 disp := by
  rw [x64_lea_eq_mulAddRef, x64_lea_eq_mulAddRef]
  simp only [mulAddRef, Scale.mulFactor, BitVec.mul_one]
  rw [BitVec.add_comm a b]

/-- Signed 64-bit integer range predicate: `[-2^63, 2^63 - 1]`. -/
def inI64Range (z : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ z ∧ z < (2 ^ 63 : Int)

/-- Integer exactness of `LEA` when the signed arithmetic result does not overflow `i64`:
    `BitVec.ofInt 64 (base + idx * sc.intFactor + disp)` equals `leaAddr` of the `BitVec.ofInt 64` operands. -/
theorem leaAddr_ofInt_exact (base idx disp : Int) (sc : Scale) :
    leaAddr (BitVec.ofInt 64 base) (BitVec.ofInt 64 idx) sc (BitVec.ofInt 64 disp) =
    BitVec.ofInt 64 (base + idx * sc.intFactor + disp) := by
  rw [x64_lea_eq_mulAddRef]
  unfold mulAddRef
  cases sc with
  | s1 =>
    simp only [Scale.mulFactor, Scale.intFactor]
    change BitVec.ofInt 64 base + BitVec.ofInt 64 idx * BitVec.ofInt 64 1 + BitVec.ofInt 64 disp = _
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  | s2 =>
    simp only [Scale.mulFactor, Scale.intFactor]
    change BitVec.ofInt 64 base + BitVec.ofInt 64 idx * BitVec.ofInt 64 2 + BitVec.ofInt 64 disp = _
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  | s4 =>
    simp only [Scale.mulFactor, Scale.intFactor]
    change BitVec.ofInt 64 base + BitVec.ofInt 64 idx * BitVec.ofInt 64 4 + BitVec.ofInt 64 disp = _
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  | s8 =>
    simp only [Scale.mulFactor, Scale.intFactor]
    change BitVec.ofInt 64 base + BitVec.ofInt 64 idx * BitVec.ofInt 64 8 + BitVec.ofInt 64 disp = _
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add]

/-- When the exact integer sum `base + idx * sc.intFactor + disp` fits in signed 64-bit range,
    `.toInt` of the `LEA` result recovers the exact mathematical integer without wraparound. -/
theorem leaAddr_toInt_no_overflow (base idx disp : Int) (sc : Scale)
    (hRange : inI64Range (base + idx * sc.intFactor + disp)) :
    (leaAddr (BitVec.ofInt 64 base) (BitVec.ofInt 64 idx) sc (BitVec.ofInt 64 disp)).toInt =
    base + idx * sc.intFactor + disp := by
  rw [leaAddr_ofInt_exact]
  rw [BitVec.toInt_ofInt]
  unfold inI64Range at hRange
  have hMod : (base + idx * sc.intFactor + disp).bmod (2 ^ 64) = base + idx * sc.intFactor + disp := by
    rw [Int.bmod_eq_of_le] <;> omega
  exact hMod

/-- ARM64 shifted-register `ADD Xd, Xn, Xm, LSL #k` (`k ∈ {0, 1, 2, 3}`):
    preserves `NZCV` flags and equals `LSL Xtmp, Xm, #k; ADD Xd, Xn, Xtmp`. -/
def execArm64AddLsl (s : MachState) (xd xn xm : Reg) (sc : Scale) : MachState :=
  s.setReg xd (s.regs xn + (s.regs xm <<< sc.shiftAmt))

theorem arm64_add_lsl_eq_mul_add (s : MachState) (xd xn xm : Reg) (sc : Scale) :
    (execArm64AddLsl s xd xn xm sc).regs xd = s.regs xn + s.regs xm * sc.mulFactor := by
  simp only [execArm64AddLsl, setReg_read_same]
  rw [bv64_shiftLeft_eq_mul_scale]

theorem arm64_add_lsl_preserves_flags (s : MachState) (xd xn xm : Reg) (sc : Scale) :
    (execArm64AddLsl s xd xn xm sc).flags = s.flags := rfl

/-- RV64 Zba `SH1ADD` / `SH2ADD` / `SH3ADD` (`rd := rs2 + (rs1 <<< k)` with `x0` invariant). -/
inductive Rv64ZbaOp where
  | sh1add
  | sh2add
  | sh3add
  deriving DecidableEq, Repr

def Rv64ZbaOp.scale : Rv64ZbaOp → Scale
  | .sh1add => .s2
  | .sh2add => .s4
  | .sh3add => .s8

def execRv64Zba (s : MachState) (op : Rv64ZbaOp) (rd rs1 rs2 : Reg) : MachState :=
  let v := s.readReg .rv64 rs2 + (s.readReg .rv64 rs1 <<< op.scale.shiftAmt)
  s.writeReg .rv64 rd v

def execRv64SlliAdd (s : MachState) (op : Rv64ZbaOp) (rd tmp rs1 rs2 : Reg) : MachState :=
  let s1 := s.writeReg .rv64 tmp (s.readReg .rv64 rs1 <<< op.scale.shiftAmt)
  let v := s1.readReg .rv64 rs2 + s1.readReg .rv64 tmp
  s1.writeReg .rv64 rd v

/-- RV64 Zba `sh{1,2,3}add` folding soundness when `tmp ≠ rs2`, `tmp ≠ x0`, and `tmp` is dead. -/
theorem rv64_zba_fold_sound (s : MachState) (op : Rv64ZbaOp) (rd tmp rs1 rs2 : Reg)
    (hTmpNeRs2 : tmp ≠ rs2) (hTmpNeZero : tmp ≠ regRv64Zero)
    (live : Reg → Bool) (hTmpDead : tmp ≠ rd → live tmp = false) :
    StateEqLive live (execRv64Zba s op rd rs1 rs2) (execRv64SlliAdd s op rd tmp rs1 rs2) := by
  have hTmpBeqZero : (tmp == regRv64Zero) = false := beq_false_of_ne hTmpNeZero
  have hRs2NeTmp : rs2 ≠ tmp := hTmpNeRs2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hRdZero : rd = regRv64Zero
    · subst hRdZero
      have hNeTmp : r ≠ tmp := by
        intro hEq; subst hEq
        have hDead := hTmpDead hTmpNeZero
        rw [hDead] at hr; cases hr
      simp [execRv64Zba, execRv64SlliAdd, MachState.writeReg, hTmpBeqZero,
        MachState.setReg, hNeTmp]
    · have hRdBeqZero : (rd == regRv64Zero) = false := beq_false_of_ne hRdZero
      by_cases hRd : r = rd
      · subst hRd
        simp only [execRv64Zba, execRv64SlliAdd, MachState.writeReg, hRdBeqZero, hTmpBeqZero,
          MachState.readReg, MachState.setReg]
        by_cases hRs2Zero : (rs2 == regRv64Zero) = true
        · simp [hRs2Zero]
        · simp [hRs2Zero, hRs2NeTmp]
      · have hNeTmp : r ≠ tmp := by
          intro hEq; subst hEq
          have hDead := hTmpDead hRd
          rw [hDead] at hr; cases hr
        simp [execRv64Zba, execRv64SlliAdd, MachState.writeReg, hRdBeqZero, hTmpBeqZero,
          MachState.setReg, hRd, hNeTmp]
  · by_cases hRdZero : (rd == regRv64Zero) = true <;>
      simp [execRv64Zba, execRv64SlliAdd, MachState.writeReg, hRdZero, hTmpBeqZero, MachState.setReg]
  · by_cases hRdZero : (rd == regRv64Zero) = true <;>
      simp [execRv64Zba, execRv64SlliAdd, MachState.writeReg, hRdZero, hTmpBeqZero, MachState.setReg]
  · by_cases hRdZero : (rd == regRv64Zero) = true <;>
      simp [execRv64Zba, execRv64SlliAdd, MachState.writeReg, hRdZero, hTmpBeqZero, MachState.setReg]

/-- Negative theorem: `LEA` cannot replace `ADD` when downstream `RFLAGS` is live.
    On `0xFFFFFFFFFFFFFFFF + 1`, `ADD` sets `ZF = true, CF = true`, whereas `LEA` preserves `Flags.zero`. -/
def addFlags (a b : BitVec 64) : Flags :=
  let sum := a + b
  { zf := sum == 0#64
    sf := sum.msb
    cf := a.toNat + b.toNat ≥ 2 ^ 64
    of := (a.msb == b.msb) && (sum.msb != a.msb) }

theorem x64_lea_vs_add_rflags_counterexample :
    let a : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
    let b : BitVec 64 := 1#64
    let s0 : MachState := ⟨fun r => if r = ⟨0, by decide⟩ then a else if r = ⟨1, by decide⟩ then b else 0#64,
                           fun _ => 0#64, Flags.zero, false⟩
    let sLea := execX64Lea s0 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ .s1 0#64
    let sAdd := (s0.setReg ⟨0, by decide⟩ (a + b)).setFlags (addFlags a b)
    sLea.regs ⟨0, by decide⟩ = sAdd.regs ⟨0, by decide⟩ ∧ sLea.flags ≠ sAdd.flags := by
  decide

/-- Negative theorem: x86-64 SIB encoding fails closed on `index = RSP (4)` or out-of-range `i32` disp. -/
theorem x64_lea_sib_rejects_rsp_and_huge_disp :
    x64LeaSibLegal regX64Rsp 0 = false ∧
    x64LeaSibLegal ⟨1, by decide⟩ 2147483648 = false ∧
    x64LeaSibLegal ⟨1, by decide⟩ (-2147483649) = false ∧
    x64LeaSibLegal ⟨1, by decide⟩ 2147483647 = true := by
  decide

-- ============================================================================
-- Section 3: Multi-Arch Branchless Selection (CMOVcc / CSEL / RV64 Zicond)
-- ============================================================================

/-- Condition codes shared by x86-64 `CMOVcc` and ARM64 `CSEL`/`CSINC`/`CSINV`. -/
inductive CondCode where
  | eq
  | ne
  | slt
  | sge
  | sle
  | sgt
  | ult
  | uge
  deriving DecidableEq, Repr

def CondCode.invert : CondCode → CondCode
  | .eq => .ne
  | .ne => .eq
  | .slt => .sge
  | .sge => .slt
  | .sle => .sgt
  | .sgt => .sle
  | .ult => .uge
  | .uge => .ult

def evalCond (cc : CondCode) (f : Flags) : Bool :=
  match cc with
  | .eq => f.zf
  | .ne => !f.zf
  | .slt => f.sf != f.of
  | .sge => f.sf == f.of
  | .sle => f.zf || (f.sf != f.of)
  | .sgt => !f.zf && (f.sf == f.of)
  | .ult => f.cf
  | .uge => !f.cf

theorem evalCond_invert (cc : CondCode) (f : Flags) :
    evalCond cc.invert f = !(evalCond cc f) := by
  cases f with
  | mk zf sf cf of =>
    cases cc <;> cases zf <;> cases sf <;> cases cf <;> cases of <;> rfl

/-- Pure vs potentially trapping/side-effecting diamond arm expressions. -/
inductive ArmExpr where
  | reg (r : Reg)
  | const (v : BitVec 64)
  | add (a b : Reg)
  | sub (a b : Reg)
  | xor (a b : Reg)
  | sdiv (a b : Reg)   -- may trap on divisor == 0
  | load (addr : Reg)  -- may fault on unmapped address (modeled by addr == 0)
  deriving DecidableEq, Repr

/-- Purity & trap-freedom gate (mirrors `x64_if_op_is_pure_trap_free` in `if_convert.zed`). -/
def ArmExpr.isPureTrapFree : ArmExpr → Bool
  | .reg _ | .const _ | .add _ _ | .sub _ _ | .xor _ _ => true
  | .sdiv _ _ | .load _ => false

/-- Evaluate an arm expression, returning `(value, trapped)`. -/
def evalArmExpr (s : MachState) : ArmExpr → BitVec 64 × Bool
  | .reg r => (s.regs r, false)
  | .const v => (v, false)
  | .add a b => (s.regs a + s.regs b, false)
  | .sub a b => (s.regs a - s.regs b, false)
  | .xor a b => (s.regs a ^^^ s.regs b, false)
  | .sdiv a b =>
      if s.regs b == 0#64 then (0#64, true)
      else (BitVec.sdiv (s.regs a) (s.regs b), false)
  | .load addr =>
      if s.regs addr == 0#64 then (0#64, true)
      else (s.mem (s.regs addr), false)

theorem evalArmExpr_pure_never_traps (s : MachState) (e : ArmExpr)
    (hPure : e.isPureTrapFree = true) :
    (evalArmExpr s e).2 = false := by
  cases e <;> simp [ArmExpr.isPureTrapFree, evalArmExpr] at hPure ⊢

/-- Branching diamond semantics: evaluates ONLY the taken arm. -/
def execBranchDiamond (s : MachState) (cc : CondCode) (dst : Reg) (tArm fArm : ArmExpr) : MachState :=
  if evalCond cc s.flags then
    let (v, tr) := evalArmExpr s tArm
    if tr then s.trap else s.setReg dst v
  else
    let (v, tr) := evalArmExpr s fArm
    if tr then s.trap else s.setReg dst v

/-- Branchless x86-64 `CMOVcc` diamond semantics: evaluates BOTH arms eagerly, then selects via `cmovcc`. -/
def execCmovDiamond (s : MachState) (cc : CondCode) (dst : Reg) (tArm fArm : ArmExpr) : MachState :=
  let (vt, trt) := evalArmExpr s tArm
  let (vf, trf) := evalArmExpr s fArm
  if trt || trf then s.trap
  else
    let s1 := s.setReg dst vf
    if evalCond cc s1.flags then s1.setReg dst vt else s1

/-- Soundness of x86-64 `CMOVcc` branchless selection for pure, trap-free arms:
    EXACT full machine-state equality (all registers, memory, `RFLAGS`, and trap status). -/
theorem x64_cmov_diamond_sound (s : MachState) (cc : CondCode) (dst : Reg) (tArm fArm : ArmExpr)
    (hT : tArm.isPureTrapFree = true) (hF : fArm.isPureTrapFree = true) :
    execCmovDiamond s cc dst tArm fArm = execBranchDiamond s cc dst tArm fArm := by
  have hTrT : (evalArmExpr s tArm).2 = false := evalArmExpr_pure_never_traps s tArm hT
  have hTrF : (evalArmExpr s fArm).2 = false := evalArmExpr_pure_never_traps s fArm hF
  unfold execCmovDiamond execBranchDiamond
  rcases hET : evalArmExpr s tArm with ⟨vt, trt⟩
  rcases hEF : evalArmExpr s fArm with ⟨vf, trf⟩
  rw [hET] at hTrT
  rw [hEF] at hTrF
  simp only at hTrT hTrF
  subst hTrT
  subst hTrF
  simp only [Bool.or_false, Bool.false_eq_true, ite_false, setReg_preserves_flags]
  by_cases hC : evalCond cc s.flags = true
  · simp [hC, setReg_overwrite]
  · simp [hC]

/-- Inverted `CMOV(!cc)` equivalence: `mov dst, vt; cmov(!cc) dst, vf` ≡ `mov dst, vf; cmov(cc) dst, vt`. -/
theorem x64_cmov_invert_equiv (s : MachState) (cc : CondCode) (dst : Reg) (vt vf : BitVec 64) :
    (let s1 := s.setReg dst vt
     if evalCond cc.invert s1.flags then s1.setReg dst vf else s1) =
    (let s1 := s.setReg dst vf
     if evalCond cc s1.flags then s1.setReg dst vt else s1) := by
  simp only [setReg_preserves_flags, evalCond_invert]
  by_cases hC : evalCond cc s.flags = true
  · simp [hC, setReg_overwrite]
  · simp [hC, setReg_overwrite]

/-- 2-target x86-64 `CMOVcc` diamond soundness when `dst1 ≠ dst2`. -/
def execBranchDiamond2 (s : MachState) (cc : CondCode) (dst1 dst2 : Reg)
    (t1 f1 t2 f2 : BitVec 64) : MachState :=
  if evalCond cc s.flags then
    (s.setReg dst1 t1).setReg dst2 t2
  else
    (s.setReg dst1 f1).setReg dst2 f2

def execCmovDiamond2 (s : MachState) (cc : CondCode) (dst1 dst2 : Reg)
    (t1 f1 t2 f2 : BitVec 64) : MachState :=
  let s1 := (s.setReg dst1 f1).setReg dst2 f2
  let s2 := if evalCond cc s1.flags then s1.setReg dst1 t1 else s1
  if evalCond cc s2.flags then s2.setReg dst2 t2 else s2

theorem x64_cmov_diamond2_sound (s : MachState) (cc : CondCode) (dst1 dst2 : Reg)
    (hNe : dst1 ≠ dst2) (t1 f1 t2 f2 : BitVec 64) :
    execCmovDiamond2 s cc dst1 dst2 t1 f1 t2 f2 =
    execBranchDiamond2 s cc dst1 dst2 t1 f1 t2 f2 := by
  unfold execCmovDiamond2 execBranchDiamond2
  by_cases hC : evalCond cc s.flags = true
  · simp only [setReg_preserves_flags, hC, ite_true]
    rw [setReg_comm _ hNe.symm f2 t1, setReg_overwrite, setReg_overwrite]
  · have hCf : evalCond cc s.flags = false := Bool.eq_false_iff.mpr hC
    simp only [setReg_preserves_flags, hCf, Bool.false_eq_true, ite_false]

/-- ARM64 `CSEL`, `CSINC`, `CSET`, `CSINV` semantics and soundness. -/
def execArm64Csel (s : MachState) (xd xn xm : Reg) (cc : CondCode) : MachState :=
  s.setReg xd (if evalCond cc s.flags then s.regs xn else s.regs xm)

def execArm64Csinc (s : MachState) (xd xn xm : Reg) (cc : CondCode) : MachState :=
  s.setReg xd (if evalCond cc s.flags then s.regs xn else s.regs xm + 1#64)

def execArm64Csinv (s : MachState) (xd xn xm : Reg) (cc : CondCode) : MachState :=
  s.setReg xd (if evalCond cc s.flags then s.regs xn else ~~~(s.regs xm))

/-- ARM64 `CSET xd, cc` is `CSINC xd, xzr, xzr, !cc` (assuming `s.regs xzr = 0`). -/
theorem arm64_cset_via_csinc (s : MachState) (xd : Reg) (cc : CondCode)
    (hXzr : s.regs regArm64Xzr = 0#64) :
    execArm64Csinc s xd regArm64Xzr regArm64Xzr cc.invert =
    s.setReg xd (if evalCond cc s.flags then 1#64 else 0#64) := by
  unfold execArm64Csinc
  rw [hXzr, evalCond_invert]
  by_cases hC : evalCond cc s.flags = true <;> simp [hC]

/-- ARM64 `CSEL` equals branching selection over register operands. -/
theorem arm64_csel_eq_branch (s : MachState) (xd xn xm : Reg) (cc : CondCode) :
    execArm64Csel s xd xn xm cc = execBranchDiamond s cc xd (.reg xn) (.reg xm) := by
  unfold execArm64Csel execBranchDiamond evalArmExpr
  by_cases hC : evalCond cc s.flags = true <;> simp [hC]

/-- RV64 Zicond conditional-zero instructions: `czero.eqz` and `czero.nez`. -/
def rv64CzeroEqz (v cond : BitVec 64) : BitVec 64 :=
  if cond == 0#64 then 0#64 else v

def rv64CzeroNez (v cond : BitVec 64) : BitVec 64 :=
  if cond != 0#64 then 0#64 else v

/-- RV64 Zicond branchless selection soundness:
    `(czero.eqz tVal cond) ||| (czero.nez fVal cond) = if cond != 0 then tVal else fVal`
    for ALL 64-bit bitvectors `tVal`, `fVal`, `cond`. -/
theorem rv64_zicond_select_sound (tVal fVal cond : BitVec 64) :
    (rv64CzeroEqz tVal cond) ||| (rv64CzeroNez fVal cond) =
    if cond != 0#64 then tVal else fVal := by
  unfold rv64CzeroEqz rv64CzeroNez
  by_cases h : cond == 0#64
  · have hNe : (cond != 0#64) = false := by simp [bne, h]
    simp [h, hNe]
  · have hEq : (cond == 0#64) = false := by
      cases hB : (cond == 0#64)
      · rfl
      · exact absurd hB h
    have hNe : (cond != 0#64) = true := by simp [bne, hEq]
    simp [hEq, hNe]

/-- Negative counterexample: eager `CMOVcc` on a trapping arm (`sdiv` by 0) violates semantics
    when the trapping branch is NOT taken (`trapped = false` originally, `trapped = true` after CMOV). -/
theorem x64_cmov_trapping_arm_counterexample :
    let s0 : MachState := ⟨fun r => if r = ⟨0, by decide⟩ then 42#64 else 0#64,
                           fun _ => 0#64, ⟨true, false, false, false⟩, false⟩
    let sBranch := execBranchDiamond s0 .eq ⟨2, by decide⟩ (.reg ⟨0, by decide⟩) (.sdiv ⟨0, by decide⟩ ⟨1, by decide⟩)
    let sCmov := execCmovDiamond s0 .eq ⟨2, by decide⟩ (.reg ⟨0, by decide⟩) (.sdiv ⟨0, by decide⟩ ⟨1, by decide⟩)
    sBranch.trapped = false ∧ sCmov.trapped = true ∧ sBranch.trapped ≠ sCmov.trapped := by
  decide

-- ============================================================================
-- Section 4: Redundant Move Elimination & Private Stack Spill-Reload Forwarding
-- ============================================================================

/-- Machine instruction subset for move/spill/reload basic-block peepholes. -/
inductive MemInst where
  | nop
  | mov (dst src : Reg)
  | spill (base : Reg) (disp : Int) (src : Reg)      -- mem[base + disp] := src
  | reload (dst : Reg) (base : Reg) (disp : Int)     -- dst := mem[base + disp]
  | addImm (dst : Reg) (imm : BitVec 64)             -- dst := dst + imm
  | storeUnknown (addrReg src : Reg)                 -- arbitrary potentially aliasing store
  | callExt                                          -- opaque external call
  deriving DecidableEq, Repr

/-- Single-step operational semantics of `MemInst`. -/
def stepMemInst (s : MachState) : MemInst → MachState
  | .nop => s
  | .mov dst src => s.setReg dst (s.regs src)
  | .spill base disp src =>
      let addr := s.regs base + BitVec.ofInt 64 disp
      s.setMem addr (s.regs src)
  | .reload dst base disp =>
      let addr := s.regs base + BitVec.ofInt 64 disp
      s.setReg dst (s.mem addr)
  | .addImm dst imm => s.setReg dst (s.regs dst + imm)
  | .storeUnknown addrReg src => s.setMem (s.regs addrReg) (s.regs src)
  | .callExt => s.trap

/-- Sequential execution of a basic block (`List MemInst`). -/
def execBlock : MachState → List MemInst → MachState
  | s, [] => s
  | s, i :: is => execBlock (stepMemInst s i) is

theorem execBlock_append (s : MachState) (xs ys : List MemInst) :
    execBlock s (xs ++ ys) = execBlock (execBlock s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (stepMemInst s i)

/-- Peephole 4.1: Self-move elimination (`mov r, r` ≡ `nop`). -/
theorem peep_self_move_elim (s : MachState) (r : Reg) :
    stepMemInst s (.mov r r) = stepMemInst s .nop := by
  simp [stepMemInst, setReg_self_id]

/-- Peephole 4.2: Dead overwrite elimination (`mov r, a; mov r, b` ≡ `mov r, b` when `b ≠ r`). -/
theorem peep_dead_overwrite_elim (s : MachState) (r a b : Reg) (hNe : b ≠ r) :
    execBlock s [.mov r a, .mov r b] = execBlock s [.mov r b] := by
  simp [execBlock, stepMemInst, setReg_read_other _ hNe, setReg_overwrite]

/-- Peephole 4.3: Transitive copy forwarding (`mov r1, r0; mov r2, r1` ≡ `mov r1, r0; mov r2, r0`). -/
theorem peep_transitive_move_forward (s : MachState) (r0 r1 r2 : Reg) :
    execBlock s [.mov r1 r0, .mov r2 r1] = execBlock s [.mov r1 r0, .mov r2 r0] := by
  by_cases hEq : r1 = r0
  · subst hEq
    simp [execBlock, stepMemInst, setReg_self_id]
  · have hNe : r0 ≠ r1 := fun h => hEq h.symm
    simp [execBlock, stepMemInst, setReg_read_same, setReg_read_other _ hNe]

/-- Peephole 4.4: Inverse roundtrip move elimination (`mov r1, r0; mov r0, r1` ≡ `mov r1, r0`). -/
theorem peep_inverse_move_elim (s : MachState) (r0 r1 : Reg) :
    execBlock s [.mov r1 r0, .mov r0 r1] = execBlock s [.mov r1 r0] := by
  simp only [execBlock, stepMemInst, setReg_read_same]
  by_cases hEq : r0 = r1
  · subst hEq
    simp [setReg_self_id]
  · rw [setReg_comm _ (Ne.symm hEq), setReg_self_id]

/-- Private frame-slot predicate (mirrors `is_fslot` in `x64_peephole_spill_bypass.zed`):
    base is `rbp`, negative displacement, 8-byte aligned. -/
def isPrivateFrameSlot (base : Reg) (disp : Int) : Bool :=
  (base == regX64Rbp) && decide (disp < 0) && decide (disp % 8 == 0)

/-- Immediate spill-reload forwarding:
    `spill [fp+disp], src; reload dst, [fp+disp]` ≡ `spill [fp+disp], src; mov dst, src`. -/
theorem peep_immediate_spill_reload_forward (s : MachState) (fp src dst : Reg) (disp : Int) :
    execBlock s [.spill fp disp src, .reload dst fp disp] =
    execBlock s [.spill fp disp src, .mov dst src] := by
  simp [execBlock, stepMemInst, setMem_preserves_regs, setMem_read_same]

/-- Immediate spill-reload-same-reg elimination:
    `spill [fp+disp], src; reload src, [fp+disp]` ≡ `spill [fp+disp], src`. -/
theorem peep_immediate_spill_reload_same_elim (s : MachState) (fp src : Reg) (disp : Int) :
    execBlock s [.spill fp disp src, .reload src fp disp] =
    execBlock s [.spill fp disp src] := by
  rw [peep_immediate_spill_reload_forward]
  simp [execBlock, stepMemInst, setReg_self_id]

/-- Window safety predicate for intervening instructions between `spill [fp+disp], src`
    and `reload dst, [fp+disp]` (non-escaping single-frame function).
    Rejects any write to `src`, any write to `fp`, any spill to the same `disp` (or non-`fp` base),
    any `storeUnknown`, and any `callExt`. -/
def instWindowSafe (fp src : Reg) (disp : Int) : MemInst → Bool
  | .nop => true
  | .mov d _ => (d != src) && (d != fp)
  | .reload d _ _ => (d != src) && (d != fp)
  | .addImm d _ => (d != src) && (d != fp)
  | .spill b d' _ => (b == fp) && (d' != disp)
  | .storeUnknown _ _ => false
  | .callExt => false

def windowSafe (fp src : Reg) (disp : Int) : List MemInst → Bool
  | [] => true
  | i :: is => instWindowSafe fp src disp i && windowSafe fp src disp is

/-- Key invariant preserved by a single `instWindowSafe` instruction:
    assuming `s.mem (s.regs fp + disp) = s.regs src` and distinct `disp` implies distinct 64-bit offsets,
    both `regs fp`, `regs src`, and `mem (regs fp + disp)` are preserved! -/
theorem instWindowSafe_preserves_slot_and_src (s : MachState) (fp src : Reg) (disp : Int)
    (i : MemInst) (hSafe : instWindowSafe fp src disp i = true)
    (hInv : s.mem (s.regs fp + BitVec.ofInt 64 disp) = s.regs src)
    (hDistinctDisp : ∀ d', d' ≠ disp → BitVec.ofInt 64 d' ≠ BitVec.ofInt 64 disp) :
    let s' := stepMemInst s i
    s'.regs fp = s.regs fp ∧
    s'.regs src = s.regs src ∧
    s'.mem (s'.regs fp + BitVec.ofInt 64 disp) = s'.regs src := by
  cases i with
  | nop =>
    exact ⟨rfl, rfl, hInv⟩
  | mov d r =>
    simp only [instWindowSafe, Bool.and_eq_true, bne_iff_ne] at hSafe
    have hSrcNe : src ≠ d := hSafe.1.symm
    have hFpNe : fp ≠ d := hSafe.2.symm
    refine ⟨?_, ?_, ?_⟩
    · exact setReg_read_other s hFpNe (s.regs r)
    · exact setReg_read_other s hSrcNe (s.regs r)
    · simp only [stepMemInst, setReg_read_other _ hFpNe, setReg_read_other _ hSrcNe,
        setReg_preserves_mem]
      exact hInv
  | reload d b d' =>
    simp only [instWindowSafe, Bool.and_eq_true, bne_iff_ne] at hSafe
    have hSrcNe : src ≠ d := hSafe.1.symm
    have hFpNe : fp ≠ d := hSafe.2.symm
    refine ⟨?_, ?_, ?_⟩
    · exact setReg_read_other s hFpNe _
    · exact setReg_read_other s hSrcNe _
    · simp only [stepMemInst, setReg_read_other _ hFpNe, setReg_read_other _ hSrcNe,
        setReg_preserves_mem]
      exact hInv
  | addImm d imm =>
    simp only [instWindowSafe, Bool.and_eq_true, bne_iff_ne] at hSafe
    have hSrcNe : src ≠ d := hSafe.1.symm
    have hFpNe : fp ≠ d := hSafe.2.symm
    refine ⟨?_, ?_, ?_⟩
    · exact setReg_read_other s hFpNe _
    · exact setReg_read_other s hSrcNe _
    · simp only [stepMemInst, setReg_read_other _ hFpNe, setReg_read_other _ hSrcNe,
        setReg_preserves_mem]
      exact hInv
  | spill b d' v =>
    simp only [instWindowSafe, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hSafe
    rcases hSafe with ⟨hBEq, hDNe⟩
    rw [hBEq]
    have hBvNe : BitVec.ofInt 64 d' ≠ BitVec.ofInt 64 disp := hDistinctDisp d' hDNe
    have hAddrNe : s.regs fp + BitVec.ofInt 64 disp ≠ s.regs fp + BitVec.ofInt 64 d' := by
      intro hEq
      have hSub : BitVec.ofInt 64 disp = BitVec.ofInt 64 d' := by
        have := congrArg (fun x => x - s.regs fp) hEq
        simpa using this
      exact hBvNe hSub.symm
    refine ⟨rfl, rfl, ?_⟩
    simp only [stepMemInst, setMem_preserves_regs, setMem_read_other _ hAddrNe]
    exact hInv
  | storeUnknown _ _ =>
    simp [instWindowSafe] at hSafe
  | callExt =>
    simp [instWindowSafe] at hSafe

/-- Inductive preservation over an arbitrary safe window `mid : List MemInst`. -/
theorem windowSafe_preserves_slot_and_src (s : MachState) (fp src : Reg) (disp : Int)
    (mid : List MemInst) (hSafe : windowSafe fp src disp mid = true)
    (hInv : s.mem (s.regs fp + BitVec.ofInt 64 disp) = s.regs src)
    (hDistinctDisp : ∀ d', d' ≠ disp → BitVec.ofInt 64 d' ≠ BitVec.ofInt 64 disp) :
    let s' := execBlock s mid
    s'.mem (s'.regs fp + BitVec.ofInt 64 disp) = s'.regs src := by
  induction mid generalizing s with
  | nil => exact hInv
  | cons i is ih =>
    simp only [windowSafe, Bool.and_eq_true] at hSafe
    have hStep := instWindowSafe_preserves_slot_and_src s fp src disp i hSafe.1 hInv hDistinctDisp
    exact ih (stepMemInst s i) hSafe.2 hStep.2.2

/-- Main windowed spill-reload forwarding soundness theorem:
    `spill [fp+disp], src :: mid ++ [reload dst, [fp+disp]]`
    ≡ `spill [fp+disp], src :: mid ++ [mov dst, src]` (EXACT full machine-state equality!). -/
theorem peep_windowed_spill_reload_forward_sound (s : MachState) (fp src dst : Reg) (disp : Int)
    (mid : List MemInst) (hSafe : windowSafe fp src disp mid = true)
    (hDistinctDisp : ∀ d', d' ≠ disp → BitVec.ofInt 64 d' ≠ BitVec.ofInt 64 disp) :
    execBlock s (.spill fp disp src :: (mid ++ [.reload dst fp disp])) =
    execBlock s (.spill fp disp src :: (mid ++ [.mov dst src])) := by
  change execBlock (stepMemInst s (.spill fp disp src)) (mid ++ [.reload dst fp disp]) =
         execBlock (stepMemInst s (.spill fp disp src)) (mid ++ [.mov dst src])
  rw [execBlock_append, execBlock_append]
  have hInv0 : (stepMemInst s (.spill fp disp src)).mem
      ((stepMemInst s (.spill fp disp src)).regs fp + BitVec.ofInt 64 disp) =
      (stepMemInst s (.spill fp disp src)).regs src := by
    simp [stepMemInst, setMem_preserves_regs, setMem_read_same]
  have hInvMid := windowSafe_preserves_slot_and_src
    (stepMemInst s (.spill fp disp src)) fp src disp mid hSafe hInv0 hDistinctDisp
  dsimp only [stepMemInst] at hInvMid
  dsimp only [execBlock, stepMemInst]
  rw [hInvMid]

/-- Negative counterexample 1: intervening write to `src` breaks spill-reload forwarding. -/
theorem spill_reload_clobber_src_counterexample :
    let fp : Reg := regX64Rbp
    let src : Reg := ⟨0, by decide⟩
    let dst : Reg := ⟨1, by decide⟩
    let s0 : MachState := ⟨fun r => if r = fp then 0x1000#64 else if r = src then 7#64 else 0#64,
                           fun _ => 0#64, Flags.zero, false⟩
    let mid : List MemInst := [.addImm src 1#64]
    let sOrig := execBlock s0 (.spill fp (-8) src :: (mid ++ [.reload dst fp (-8)]))
    let sBad  := execBlock s0 (.spill fp (-8) src :: (mid ++ [.mov dst src]))
    windowSafe fp src (-8) mid = false ∧ sOrig.regs dst ≠ sBad.regs dst := by
  decide

/-- Negative counterexample 2: intervening aliasing `storeUnknown` breaks spill-reload forwarding. -/
theorem spill_reload_aliasing_store_counterexample :
    let fp : Reg := regX64Rbp
    let src : Reg := ⟨0, by decide⟩
    let dst : Reg := ⟨1, by decide⟩
    let ptr : Reg := ⟨2, by decide⟩
    let v2  : Reg := ⟨3, by decide⟩
    let s0 : MachState := ⟨fun r =>
                             if r = fp then 0x1000#64
                             else if r = src then 7#64
                             else if r = ptr then 0xFF8#64
                             else if r = v2 then 99#64
                             else 0#64,
                           fun _ => 0#64, Flags.zero, false⟩
    let mid : List MemInst := [.storeUnknown ptr v2]
    let sOrig := execBlock s0 (.spill fp (-8) src :: (mid ++ [.reload dst fp (-8)]))
    let sBad  := execBlock s0 (.spill fp (-8) src :: (mid ++ [.mov dst src]))
    windowSafe fp src (-8) mid = false ∧ sOrig.regs dst ≠ sBad.regs dst := by
  decide

-- ============================================================================
-- Section 5: SubC Post-RA Gate, `@cryptosafe` Bypass & AVX2/FMA Peepholes
-- ============================================================================

/-- SubC post-RA pipeline gate configuration (mirrors `SubcPostRaConfig`). -/
structure SubcGateConfig where
  cryptosafe : Bool
  allowApproxFp : Bool
  avx2Enabled : Bool
  fmaEnabled : Bool
  deriving DecidableEq, Repr

/-- Unified post-RA rewrite wrapper with `@cryptosafe` bypass and fail-closed verification rollback. -/
def runSubcPostRaGate {α : Type} (cfg : SubcGateConfig) (rewrite : α → α)
    (verify : α → Bool) (orig : α) : α :=
  if cfg.cryptosafe then orig
  else
    let candidate := rewrite orig
    if verify candidate then candidate else orig

/-- Theorem: `@cryptosafe` forces an exact byte/instruction-for-instruction bypass. -/
theorem subc_cryptosafe_exact_bypass {α : Type} (cfg : SubcGateConfig)
    (hCrypto : cfg.cryptosafe = true) (rewrite : α → α) (verify : α → Bool) (orig : α) :
    runSubcPostRaGate cfg rewrite verify orig = orig := by
  simp [runSubcPostRaGate, hCrypto]

/-- Theorem: fail-closed rollback when `verify candidate = false`. -/
theorem subc_verify_fail_closed_rollback {α : Type} (cfg : SubcGateConfig)
    (rewrite : α → α) (verify : α → Bool) (orig : α)
    (hFail : verify (rewrite orig) = false) :
    runSubcPostRaGate cfg rewrite verify orig = orig := by
  unfold runSubcPostRaGate
  by_cases hC : cfg.cryptosafe = true
  · simp [hC]
  · simp [hC, hFail]

/-- 256-bit AVX2 4×64-bit integer lane vector (`YMM` register). -/
structure Vec4I64 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  deriving DecidableEq, Repr

def Vec4I64.zero : Vec4I64 := ⟨0#64, 0#64, 0#64, 0#64⟩

def vpxor (a b : Vec4I64) : Vec4I64 :=
  ⟨a.l0 ^^^ b.l0, a.l1 ^^^ b.l1, a.l2 ^^^ b.l2, a.l3 ^^^ b.l3⟩

def vpaddq (a b : Vec4I64) : Vec4I64 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3⟩

def vpsubq (a b : Vec4I64) : Vec4I64 :=
  ⟨a.l0 - b.l0, a.l1 - b.l1, a.l2 - b.l2, a.l3 - b.l3⟩

/-- AVX2 `vpxor ymm, ymm, ymm` zeroing idiom soundness. -/
theorem avx2_vpxor_self_zero (v : Vec4I64) :
    vpxor v v = Vec4I64.zero := by
  cases v with
  | mk l0 l1 l2 l3 =>
    simp [vpxor, Vec4I64.zero]

/-- AVX2 `vpaddq` right-identity with zeroed register. -/
theorem avx2_vpaddq_zero_right (v : Vec4I64) :
    vpaddq v Vec4I64.zero = v := by
  cases v with
  | mk l0 l1 l2 l3 =>
    simp [vpaddq, Vec4I64.zero]

/-- AVX2 `vpaddq` exact 64-bit modular associativity (sound for 4-way unroll reassociation). -/
theorem avx2_vpaddq_assoc (a b c : Vec4I64) :
    vpaddq (vpaddq a b) c = vpaddq a (vpaddq b c) := by
  cases a; cases b; cases c
  simp only [vpaddq, Vec4I64.mk.injEq]
  exact ⟨BitVec.add_assoc _ _ _, BitVec.add_assoc _ _ _,
         BitVec.add_assoc _ _ _, BitVec.add_assoc _ _ _⟩

/-- AVX2 `vpsubq v, v = zero` self-subtraction idiom. -/
theorem avx2_vpsubq_self_zero (v : Vec4I64) :
    vpsubq v v = Vec4I64.zero := by
  cases v with
  | mk l0 l1 l2 l3 =>
    simp [vpsubq, Vec4I64.zero]

/-- FMA contraction gate predicate: requires `!cryptosafe ∧ allowApproxFp ∧ fmaEnabled`. -/
def canContractFma (cfg : SubcGateConfig) : Bool :=
  !cfg.cryptosafe && cfg.allowApproxFp && cfg.fmaEnabled

/-- Under strict IEEE-754 (`allowApproxFp = false`), FMA contraction is strictly forbidden. -/
theorem fma_strict_fp_forbids_contraction (cfg : SubcGateConfig)
    (hStrict : cfg.allowApproxFp = false) :
    canContractFma cfg = false := by
  simp [canContractFma, hStrict]

/-- Under `@cryptosafe`, FMA contraction is strictly forbidden. -/
theorem fma_cryptosafe_forbids_contraction (cfg : SubcGateConfig)
    (hCrypto : cfg.cryptosafe = true) :
    canContractFma cfg = false := by
  simp [canContractFma, hCrypto]

/-- Discrete decimal fixed-scale rounding model (`roundGrid10`) demonstrating why
    double-rounding `round(round(a * b) + c)` differs from fused single-rounding `round(a * b + c)`.
    (Here `roundGrid10 x = (x / 10) * 10` models truncation to a coarse mantissa grid.) -/
def roundGrid10 (x : Int) : Int := (x / 10) * 10

theorem fma_single_vs_double_rounding_counterexample :
    let a : Int := 3
    let b : Int := 3
    let c : Int := 5
    roundGrid10 (roundGrid10 (a * b) + c) = 0 ∧
    roundGrid10 (a * b + c) = 10 ∧
    roundGrid10 (roundGrid10 (a * b) + c) ≠ roundGrid10 (a * b + c) := by
  decide

-- ============================================================================
-- Section 6: Executable `decide` Witnesses
-- ============================================================================

theorem witness_x64_lea_edge_wraparound :
    leaAddr 0xFFFFFFFFFFFFFFFF#64 0x8000000000000001#64 .s8 0x10#64 =
    mulAddRef 0xFFFFFFFFFFFFFFFF#64 0x8000000000000001#64 .s8 0x10#64 := by
  decide

theorem witness_x64_lea2_mul81_wraparound :
    let x : BitVec 64 := 0x123456789ABCDEF1#64
    let t := leaAddr x x .s8 0#64
    leaAddr t t .s8 0#64 = x * 81#64 := by
  decide

theorem witness_rv64_zicond_edge_cases :
    (rv64CzeroEqz 0xDEADBEEFCAFEBABE#64 0#64 ||| rv64CzeroNez 0x1122334455667788#64 0#64) =
      0x1122334455667788#64 ∧
    (rv64CzeroEqz 0xDEADBEEFCAFEBABE#64 1#64 ||| rv64CzeroNez 0x1122334455667788#64 1#64) =
      0xDEADBEEFCAFEBABE#64 ∧
    (rv64CzeroEqz 0xDEADBEEFCAFEBABE#64 0x8000000000000000#64 |||
     rv64CzeroNez 0x1122334455667788#64 0x8000000000000000#64) =
      0xDEADBEEFCAFEBABE#64 := by
  decide

theorem witness_arm64_cset_both_branches :
    let fEq : Flags := ⟨true, false, false, false⟩
    let fNe : Flags := ⟨false, false, false, false⟩
    (if evalCond CondCode.eq.invert fEq then 0#64 else 0#64 + 1#64) = 1#64 ∧
    (if evalCond CondCode.eq.invert fNe then 0#64 else 0#64 + 1#64) = 0#64 := by
  decide

theorem witness_private_frame_slot_check :
    isPrivateFrameSlot regX64Rbp (-8) = true ∧
    isPrivateFrameSlot regX64Rbp (-64) = true ∧
    isPrivateFrameSlot regX64Rbp (-4) = false ∧
    isPrivateFrameSlot regX64Rbp 8 = false ∧
    isPrivateFrameSlot regX64Rsp (-8) = false := by
  decide

theorem witness_avx2_vpxor_vpaddq :
    let v : Vec4I64 := ⟨1#64, 0xFFFFFFFFFFFFFFFF#64, 42#64, 0x8000000000000000#64⟩
    vpxor v v = Vec4I64.zero ∧ vpaddq v (vpxor v v) = v := by
  decide

end SubCFmaAvx2PeepholeSound
