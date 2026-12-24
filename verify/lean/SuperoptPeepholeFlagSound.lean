/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Machine Peephole & Flag-Liveness Soundness (`superopt_peephole_core`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SuperoptPeepholeFlagSound.lean
  Mirrors:
    zed/backend/x64_full/superopt_peephole_core.zed
    zed/backend/x64_full/superopt.zed
    zed/backend/x64_full/x64_peephole.zed
    zed/backend/x64_full/liveness.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `Lean.ofReduceBool`, zero `unsafe`, zero `implemented_by`,
  zero `extern`, zero `partial`) covering:

    Section 0 — Architectural x86-64 Machine Model & 5-Flag RFLAGS Operational Semantics
      - Exact 16-GPR register file (`Fin 16`), 64-bit/32-bit/8-bit `BitVec` words,
        and byte-addressed linear memory
      - Complete 5-flag `RFlags` (`ZF`, `SF`, `PF`, `CF`, `OF`) including exact Intel SDM
        Vol. 1 §3.4.3.1 low-byte even parity (`parity8`)
      - Exact flag-update semantics (`subFlags64`, `addFlags64`, `logicFlags64`,
        `logicFlags32`, `shlFlags64`, `negFlags64`, `imulFlags64`)
      - All 16 architectural x86-64 condition codes (`evalCC`)
      - Per-flag `FlagMask` and `LiveState` observational equivalence (`StateEq`)

    Part 1 — Zero-Idiom Soundness: `mov r, 0` -> `xor r32, r32` (Iff All Flags Dead)
      - `xor32_self_zero_ext` (32-bit self-XOR clears all 64 bits via zero-extension)
      - `xor32_self_flags` (`ZF=1, SF=0, PF=1, CF=0, OF=0`)
      - `mov_zero_to_xor32_regs_mem_eq`
      - `mov_zero_to_xor32_sound_when_flags_dead`
      - `mov_zero_to_xor32_sound_iff_flags_dead` (exact biconditional over all 5 flags)
      - Negative Controls:
          * `neg_mov_zero_xor32_unsound_when_zf_live`
          * `neg_mov_zero_xor32_unsound_when_sf_live`
          * `neg_mov_zero_xor32_unsound_when_pf_live`
          * `neg_mov_zero_xor32_unsound_when_cf_live`
          * `neg_mov_zero_xor32_unsound_when_of_live`

    Part 2 — Zero-Compare Soundness: `cmp r, 0` -> `test r, r` (Exact 5-Flag Equivalence)
      - `cmp_zero_zf_eq_test_self`, `cmp_zero_sf_eq_test_self`, `cmp_zero_pf_eq_test_self`
      - `cmp_zero_cf_zero`, `cmp_zero_of_zero`
      - `subFlags64_zero_eq_logicFlags64_self` (exact equality across all 5 flags)
      - `cmp_zero_to_test_self_exact_state_eq` (exact `CpuState` equality, unconditional)
      - `cmp_zero_to_test_self_sound_any_live` (sound for any `LiveState`, even all flags live)
      - `cmp_zero_to_test_self_all_cc_eq` (all 16 `CC` predicates agree identically)
      - Negative Controls:
          * `neg_cmp_nonzero_one_to_test_unsound` (`cmp r, 1` vs `test r, r`)
          * `neg_cmp_neg_one_to_test_unsound` (`cmp r, -1` vs `test r, r`)

    Part 3 — `LEA` 3-Operand Add & Scale-2/3/5/9 Constant-Multiply Folding
      - 3-operand `lea dst, [a + b*1 + disp]` (`x64_lower_add3`), including `RSP` base
        commutation (`lea_add3_comm_rsp`) and base+disp add/sub lowering
      - Single-instruction `LEA` scale-2/3/5/9 (`LEA1_SCALE`: `x*2, x*3, x*5, x*9`)
      - Two-instruction `LEA; LEA` (`LEA2_LEA_PLAN`: `{6, 10, 15, 18, 25, 27, 45, 81}`)
      - Two-instruction `LEA; SHL` (`LEA2_SHL_PLAN`: `{12, 20, 24, 36, 40, 72}`)
      - Negative single-`LEA` + `NEG` (`NEG_LEA_ABS`: `{-3, -5, -9}`)
      - Negative Controls:
          * `neg_lea_add3_unsound_when_flags_live`
          * `neg_lea_add3_alias_dst_eq_b_unsound`
          * `neg_lea_sub_i32_min_unsound` (`disp = -2^31` fails `fits_i32 (-disp)`)
          * `neg_lea_scale_mul_unsound_when_flags_live`

    Part 4 — Dead-Flag Preservation Invariants & Backward Flag-Liveness Analysis
      - `lea_preserves_flags`, `leaBaseDisp_preserves_flags`, `movRI_preserves_flags`,
        `movRR_preserves_flags`
      - Backward flag-liveness transfer (`instReadsFlags`, `instWritesFlags`,
        `liveFlagsBefore`, `liveFlagsSeq`)
      - `execInst_flag_liveness_sound` and `execSeq_flag_liveness_sound`
      - `peephole_dead_flags_in_context_sound` (contextual congruence under `pfx ++ src ++ sfx`)
      - `lea_between_cmp_and_cmov_preserves_cc` (flag-preserving `LEA` scheduling across `cmp`/`cmov`)
      - Negative Control:
          * `neg_dead_flag_rewrite_before_cmov_unsound`

    Part 5 — Unified `SuperoptRule` Dispatch Table & Kernel-Checked Witnesses (`decide`)
      - `SuperoptRule`, `ruleSrc`, `ruleDst`, `ruleGuard`, `superoptRule_sound`
      - Concrete `decide`-checked boundary witnesses across all rewrites and all 16 condition codes

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SuperoptPeepholeFlagSound.lean
-/

namespace ZedVerify.SuperoptPeepholeFlagSound

/-! ============================================================================
    Section 0: Architectural x86-64 Machine Model & 5-Flag RFLAGS Semantics
    ============================================================================ -/

/-- Architectural x86-64 64-bit general-purpose register index (`0..15`). -/
abbrev Reg := Fin 16

/-- 64-bit machine word (`r64`). -/
abbrev Word := BitVec 64

/-- 32-bit machine word (`r32`). -/
abbrev Word32 := BitVec 32

/-- Signed 32-bit displacement / immediate (`imm32` / `disp32`). -/
abbrev Disp32 := BitVec 32

/-- 8-bit byte (`r8` / linear memory byte). -/
abbrev Byte := BitVec 8

/-- Register file mapping architectural GPRs to 64-bit words. -/
abbrev RegFile := Reg → Word

/-- Byte-addressed 64-bit linear memory. -/
abbrev Mem := Word → Byte

/-- Concrete architectural x86-64 GPRs matching `REG` in `zed/backend/x64_full/inst.zed`. -/
def rax : Reg := ⟨0, by decide⟩
def rcx : Reg := ⟨1, by decide⟩
def rdx : Reg := ⟨2, by decide⟩
def rbx : Reg := ⟨3, by decide⟩
def rsp : Reg := ⟨4, by decide⟩
def rbp : Reg := ⟨5, by decide⟩
def rsi : Reg := ⟨6, by decide⟩
def rdi : Reg := ⟨7, by decide⟩
def r8  : Reg := ⟨8, by decide⟩
def r9  : Reg := ⟨9, by decide⟩
def r10 : Reg := ⟨10, by decide⟩
def r11 : Reg := ⟨11, by decide⟩

/-- Functional register-file write. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  fun r' => if r' = r then v else rf r'

@[simp] theorem writeReg_same (rf : RegFile) (r : Reg) (v : Word) :
    writeReg rf r v r = v := by
  simp [writeReg]

@[simp] theorem writeReg_ne (rf : RegFile) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    writeReg rf r v r' = rf r' := by
  simp [writeReg, h]

theorem writeReg_overwrite (rf : RegFile) (r : Reg) (v1 v2 : Word) :
    writeReg (writeReg rf r v1) r v2 = writeReg rf r v2 := by
  funext r'
  by_cases h : r' = r <;> simp [writeReg, h]

/-- Write low 8 bits of a 64-bit register, preserving the upper 56 bits (`set<cc> r8`). -/
def writeLow8 (old : Word) (b : Byte) : Word :=
  (old &&& 0xFFFFFFFFFFFFFF00#64) ||| b.zeroExtend 64

/-- Architectural x86-64 `RFLAGS` arithmetic/logic status flags (`ZF, SF, PF, CF, OF`). -/
structure RFlags where
  zf : Bool
  sf : Bool
  pf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Intel SDM Vol. 1 §3.4.3.1 Parity Flag (`PF`): `true` iff the low 8 bits contain an
    even number of 1-bits (`!(b0 ^^ b1 ^^ b2 ^^ b3 ^^ b4 ^^ b5 ^^ b6 ^^ b7)`). -/
def parity8 (b : Byte) : Bool :=
  !(b.getLsbD 0 ^^ b.getLsbD 1 ^^ b.getLsbD 2 ^^ b.getLsbD 3 ^^
    b.getLsbD 4 ^^ b.getLsbD 5 ^^ b.getLsbD 6 ^^ b.getLsbD 7)

/-- Parity Flag for a 64-bit result (depends only on the least-significant byte). -/
def parity64 (w : Word) : Bool :=
  parity8 (w.truncate 8)

/-- Parity Flag for a 32-bit result (depends only on the least-significant byte). -/
def parity32 (w : Word32) : Bool :=
  parity8 (w.truncate 8)

theorem parity8_zero : parity8 0#8 = true := by decide

theorem parity64_zero : parity64 0#64 = true := by decide

theorem parity32_zero : parity32 0#32 = true := by decide

/-- Exact x86-64 64-bit subtraction/compare flags (`sub a, b` / `cmp a, b`). -/
def subFlags64 (a b : Word) : RFlags :=
  let res := a - b
  { zf := res == 0#64
    sf := res.msb
    pf := parity64 res
    cf := decide (a.toNat < b.toNat)
    of := (a.msb != b.msb) && (res.msb != a.msb) }

/-- Exact x86-64 64-bit addition flags (`add a, b`). -/
def addFlags64 (a b : Word) : RFlags :=
  let res := a + b
  { zf := res == 0#64
    sf := res.msb
    pf := parity64 res
    cf := decide (2 ^ 64 ≤ a.toNat + b.toNat)
    of := (a.msb == b.msb) && (res.msb != a.msb) }

/-- Exact x86-64 64-bit bitwise-logic flags (`test`, `and`, `or`, `xor`):
    sets `ZF/SF/PF` from the result and unconditionally clears `CF = OF = false`. -/
def logicFlags64 (res : Word) : RFlags :=
  { zf := res == 0#64
    sf := res.msb
    pf := parity64 res
    cf := false
    of := false }

/-- Exact x86-64 32-bit bitwise-logic flags (`xor r32, r32`, `test r32, r32`):
    sets `ZF/SF/PF` from the 32-bit result and unconditionally clears `CF = OF = false`. -/
def logicFlags32 (res : Word32) : RFlags :=
  { zf := res == 0#32
    sf := res.msb
    pf := parity32 res
    cf := false
    of := false }

/-- Exact x86-64 64-bit negation flags (`neg a` = `0 - a`). -/
def negFlags64 (a : Word) : RFlags :=
  subFlags64 0#64 a

/-- Exact x86-64 64-bit `shl r64, imm8` flag update (preserves flags iff `cnt % 64 = 0`). -/
def shlFlags64 (a : Word) (cnt : Nat) (old : RFlags) : RFlags :=
  let k := cnt % 64
  if k = 0 then old
  else
    let res := a <<< k
    let cf := a.getLsbD (64 - k)
    { zf := res == 0#64
      sf := res.msb
      pf := parity64 res
      cf := cf
      of := res.msb ^^ cf }

/-- Exact x86-64 64-bit signed `imul r64, r64, imm` flag update:
    `CF = OF = true` iff the 128-bit signed product does not fit in signed 64-bit;
    `ZF/SF/PF` are architecturally undefined (modeled deterministically as derived). -/
def imulFlags64 (a b : Word) : RFlags :=
  let prod : Int := a.toInt * b.toInt
  let res := a * b
  let overflow := decide (prod ≠ res.toInt)
  { zf := res == 0#64
    sf := res.msb
    pf := parity64 res
    cf := overflow
    of := overflow }

/-- All 16 architectural x86-64 condition codes (`CC`). -/
inductive CondCode where
  | o | no | b | ae | e | ne | be | a
  | s | ns | p | np | l | ge | le | g
  deriving DecidableEq, Repr

/-- Exact x86-64 condition-code evaluation over the 5 architectural status flags. -/
def evalCC (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !(f.cf || f.zf)
  | .s  => f.sf
  | .ns => !f.sf
  | .p  => f.pf
  | .np => !f.pf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

/-- SIB scale encoding (`0..=3` corresponding to scale factors `1, 2, 4, 8`). -/
inductive SibScale where
  | s1 | s2 | s4 | s8
  deriving DecidableEq, Repr

/-- Numeric multiplier of a SIB scale (`1, 2, 4, 8`). -/
def SibScale.factor : SibScale → Word
  | .s1 => 1#64
  | .s2 => 2#64
  | .s4 => 4#64
  | .s8 => 8#64

/-- Shift amount of a SIB scale (`0, 1, 2, 3`). -/
def SibScale.shift : SibScale → Nat
  | .s1 => 0
  | .s2 => 1
  | .s4 => 2
  | .s8 => 3

/-- Exact 64-bit `LEA` effective address calculation `[base + index * scale + disp32]`. -/
def leaAddr (base index : Word) (scale : SibScale) (disp : Disp32) : Word :=
  base + index * scale.factor + disp.signExtend 64

/-- Complete x86-64 architectural CPU state. -/
structure CpuState where
  regs  : RegFile
  flags : RFlags
  mem   : Mem

/-- Core x86-64 machine instruction subset covering `superopt_peephole_core` & `superopt.zed`. -/
inductive X64Inst where
  | movRI       (dst : Reg) (imm : Word)
  | movRR       (dst src : Reg)
  | xor32RR     (dst src : Reg)
  | cmpRI       (r : Reg) (imm : Word)
  | testRR      (r1 r2 : Reg)
  | addRR       (dst src : Reg)
  | addRI       (dst : Reg) (imm : Disp32)
  | subRI       (dst : Reg) (imm : Disp32)
  | shlRI       (dst : Reg) (cnt : Nat)
  | negR        (dst : Reg)
  | imulRI      (dst src : Reg) (imm : Word)
  | lea         (dst base index : Reg) (scale : SibScale) (disp : Disp32)
  | leaBaseDisp (dst base : Reg) (disp : Disp32)
  | cmovcc      (cc : CondCode) (dst src : Reg)
  | setcc       (cc : CondCode) (dst : Reg)
  | nop
  deriving DecidableEq, Repr

/-- Single-instruction architectural operational semantics (`execInst`). -/
def execInst (inst : X64Inst) (s : CpuState) : CpuState :=
  match inst with
  | .movRI dst imm =>
      { s with regs := writeReg s.regs dst imm }
  | .movRR dst src =>
      { s with regs := writeReg s.regs dst (s.regs src) }
  | .xor32RR dst src =>
      let res32 : Word32 := (s.regs dst).truncate 32 ^^^ (s.regs src).truncate 32
      { s with
        regs := writeReg s.regs dst (res32.zeroExtend 64)
        flags := logicFlags32 res32 }
  | .cmpRI r imm =>
      { s with flags := subFlags64 (s.regs r) imm }
  | .testRR r1 r2 =>
      { s with flags := logicFlags64 (s.regs r1 &&& s.regs r2) }
  | .addRR dst src =>
      let a := s.regs dst
      let b := s.regs src
      { s with
        regs := writeReg s.regs dst (a + b)
        flags := addFlags64 a b }
  | .addRI dst imm =>
      let a := s.regs dst
      let b := imm.signExtend 64
      { s with
        regs := writeReg s.regs dst (a + b)
        flags := addFlags64 a b }
  | .subRI dst imm =>
      let a := s.regs dst
      let b := imm.signExtend 64
      { s with
        regs := writeReg s.regs dst (a - b)
        flags := subFlags64 a b }
  | .shlRI dst cnt =>
      let a := s.regs dst
      let k := cnt % 64
      { s with
        regs := writeReg s.regs dst (a <<< k)
        flags := shlFlags64 a cnt s.flags }
  | .negR dst =>
      let a := s.regs dst
      { s with
        regs := writeReg s.regs dst (0#64 - a)
        flags := negFlags64 a }
  | .imulRI dst src imm =>
      let a := s.regs src
      { s with
        regs := writeReg s.regs dst (a * imm)
        flags := imulFlags64 a imm }
  | .lea dst base index scale disp =>
      { s with regs := writeReg s.regs dst (leaAddr (s.regs base) (s.regs index) scale disp) }
  | .leaBaseDisp dst base disp =>
      { s with regs := writeReg s.regs dst (s.regs base + disp.signExtend 64) }
  | .cmovcc cc dst src =>
      if evalCC cc s.flags then
        { s with regs := writeReg s.regs dst (s.regs src) }
      else s
  | .setcc cc dst =>
      let b : Byte := if evalCC cc s.flags then 1#8 else 0#8
      { s with regs := writeReg s.regs dst (writeLow8 (s.regs dst) b) }
  | .nop => s

/-- Sequential execution of a list of x86-64 machine instructions. -/
def execSeq : List X64Inst → CpuState → CpuState
  | [], s => s
  | i :: is, s => execSeq is (execInst i s)

@[simp] theorem execSeq_nil (s : CpuState) : execSeq [] s = s := rfl

@[simp] theorem execSeq_cons (i : X64Inst) (is : List X64Inst) (s : CpuState) :
    execSeq (i :: is) s = execSeq is (execInst i s) := rfl

theorem execSeq_append (p1 p2 : List X64Inst) (s : CpuState) :
    execSeq (p1 ++ p2) s = execSeq p2 (execSeq p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i is ih =>
      simp only [List.cons_append, execSeq_cons]
      exact ih (execInst i s)

/-! ### Per-Flag Liveness Masks and Observational Equivalence -/

/-- Fine-grained liveness mask for individual architectural status flags. -/
structure FlagMask where
  liveZF : Bool
  liveSF : Bool
  livePF : Bool
  liveCF : Bool
  liveOF : Bool
  deriving DecidableEq, Repr

/-- No status flags are live (all 5 flags are dead). -/
def FlagMask.none : FlagMask :=
  { liveZF := false, liveSF := false, livePF := false, liveCF := false, liveOF := false }

/-- All 5 architectural status flags are live. -/
def FlagMask.all : FlagMask :=
  { liveZF := true, liveSF := true, livePF := true, liveCF := true, liveOF := true }

/-- Pointwise union of two flag-liveness masks. -/
def FlagMask.union (m1 m2 : FlagMask) : FlagMask :=
  { liveZF := m1.liveZF || m2.liveZF
    liveSF := m1.liveSF || m2.liveSF
    livePF := m1.livePF || m2.livePF
    liveCF := m1.liveCF || m2.liveCF
    liveOF := m1.liveOF || m2.liveOF }

/-- Pointwise set difference `m1 \ m2` (flags live in `m1` and not killed by `m2`). -/
def FlagMask.diff (m1 m2 : FlagMask) : FlagMask :=
  { liveZF := m1.liveZF && !m2.liveZF
    liveSF := m1.liveSF && !m2.liveSF
    livePF := m1.livePF && !m2.livePF
    liveCF := m1.liveCF && !m2.liveCF
    liveOF := m1.liveOF && !m2.liveOF }

/-- Subset order on flag-liveness masks (`m1 ⊆ m2`). -/
def FlagMask.subset (m1 m2 : FlagMask) : Prop :=
  (m1.liveZF = true → m2.liveZF = true) ∧
  (m1.liveSF = true → m2.liveSF = true) ∧
  (m1.livePF = true → m2.livePF = true) ∧
  (m1.liveCF = true → m2.liveCF = true) ∧
  (m1.liveOF = true → m2.liveOF = true)

/-- Two `RFlags` values agree on every flag marked live in `fm`. -/
def FlagsEq (fm : FlagMask) (f1 f2 : RFlags) : Prop :=
  (fm.liveZF = true → f1.zf = f2.zf) ∧
  (fm.liveSF = true → f1.sf = f2.sf) ∧
  (fm.livePF = true → f1.pf = f2.pf) ∧
  (fm.liveCF = true → f1.cf = f2.cf) ∧
  (fm.liveOF = true → f1.of = f2.of)

theorem FlagsEq.refl (fm : FlagMask) (f : RFlags) : FlagsEq fm f f :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem FlagsEq.symm {fm : FlagMask} {f1 f2 : RFlags} (h : FlagsEq fm f1 f2) :
    FlagsEq fm f2 f1 :=
  ⟨fun hz => (h.1 hz).symm, fun hs => (h.2.1 hs).symm, fun hp => (h.2.2.1 hp).symm,
   fun hc => (h.2.2.2.1 hc).symm, fun ho => (h.2.2.2.2 ho).symm⟩

theorem FlagsEq.trans {fm : FlagMask} {f1 f2 f3 : RFlags}
    (h12 : FlagsEq fm f1 f2) (h23 : FlagsEq fm f2 f3) : FlagsEq fm f1 f3 :=
  ⟨fun hz => (h12.1 hz).trans (h23.1 hz),
   fun hs => (h12.2.1 hs).trans (h23.2.1 hs),
   fun hp => (h12.2.2.1 hp).trans (h23.2.2.1 hp),
   fun hc => (h12.2.2.2.1 hc).trans (h23.2.2.2.1 hc),
   fun ho => (h12.2.2.2.2 ho).trans (h23.2.2.2.2 ho)⟩

theorem FlagsEq.of_none (f1 f2 : RFlags) : FlagsEq FlagMask.none f1 f2 := by
  simp [FlagsEq, FlagMask.none]

theorem FlagsEq.mono {m1 m2 : FlagMask} {f1 f2 : RFlags}
    (hsub : FlagMask.subset m1 m2) (heq : FlagsEq m2 f1 f2) : FlagsEq m1 f1 f2 :=
  ⟨fun hz => heq.1 (hsub.1 hz),
   fun hs => heq.2.1 (hsub.2.1 hs),
   fun hp => heq.2.2.1 (hsub.2.2.1 hp),
   fun hc => heq.2.2.2.1 (hsub.2.2.2.1 hc),
   fun ho => heq.2.2.2.2 (hsub.2.2.2.2 ho)⟩

theorem FlagsEq.of_eq {fm : FlagMask} {f1 f2 : RFlags} (h : f1 = f2) : FlagsEq fm f1 f2 := by
  subst h; exact FlagsEq.refl fm f1

/-- Full state liveness mask (registers, per-flag mask, and memory). -/
structure LiveState where
  liveRegs  : Reg → Bool
  liveFlags : FlagMask
  liveMem   : Word → Bool

/-- Live state where all registers and memory are live, and flags have mask `fm`. -/
def LiveState.allRegsWithFlags (fm : FlagMask) : LiveState :=
  { liveRegs := fun _ => true, liveFlags := fm, liveMem := fun _ => true }

/-- Observational equivalence of two x86-64 CPU states modulo dead state. -/
def StateEq (live : LiveState) (s1 s2 : CpuState) : Prop :=
  (∀ r, live.liveRegs r = true → s1.regs r = s2.regs r) ∧
  FlagsEq live.liveFlags s1.flags s2.flags ∧
  (∀ a, live.liveMem a = true → s1.mem a = s2.mem a)

theorem StateEq.refl (live : LiveState) (s : CpuState) : StateEq live s s :=
  ⟨fun _ _ => rfl, FlagsEq.refl live.liveFlags s.flags, fun _ _ => rfl⟩

theorem StateEq.symm {live : LiveState} {s1 s2 : CpuState} (h : StateEq live s1 s2) :
    StateEq live s2 s1 :=
  ⟨fun r hr => (h.1 r hr).symm, h.2.1.symm, fun a ha => (h.2.2 a ha).symm⟩

theorem StateEq.trans {live : LiveState} {s1 s2 s3 : CpuState}
    (h12 : StateEq live s1 s2) (h23 : StateEq live s2 s3) : StateEq live s1 s3 :=
  ⟨fun r hr => (h12.1 r hr).trans (h23.1 r hr),
   h12.2.1.trans h23.2.1,
   fun a ha => (h12.2.2 a ha).trans (h23.2.2 a ha)⟩

theorem StateEq.of_eq {live : LiveState} {s1 s2 : CpuState} (h : s1 = s2) :
    StateEq live s1 s2 := by
  subst h; exact StateEq.refl live s1

/-- Helper to construct a concrete CPU state for negative-control counterexamples. -/
def mkState (rf : RegFile) (fl : RFlags) : CpuState :=
  { regs := rf, flags := fl, mem := fun _ => 0#8 }

def zeroRegs : RegFile := fun _ => 0#64

def clearFlags : RFlags :=
  { zf := false, sf := false, pf := false, cf := false, of := false }

def allSetFlags : RFlags :=
  { zf := true, sf := true, pf := true, cf := true, of := true }

/-! ============================================================================
    Part 1: Zero-Idiom Soundness — `mov r, 0` -> `xor r32, r32` (Iff Flags Dead)
    ============================================================================ -/

/-- Self-XOR in 32-bit mode produces `0#32`, and architectural 32-bit-to-64-bit
    zero-extension clears all 64 bits (including upper bits `32..63`). -/
theorem xor32_self_zero_ext (w : Word) :
    ((w.truncate 32) ^^^ (w.truncate 32)).zeroExtend 64 = 0#64 := by
  rw [BitVec.xor_self]
  decide

/-- Self-XOR in 32-bit mode deterministically sets `ZF=1, SF=0, PF=1, CF=0, OF=0`. -/
theorem xor32_self_flags (w : Word) :
    logicFlags32 ((w.truncate 32) ^^^ (w.truncate 32)) =
      { zf := true, sf := false, pf := true, cf := false, of := false } := by
  rw [BitVec.xor_self]
  decide

/-- `mov r, 0` and `xor r32, r32` produce identical register files and memory on all states. -/
theorem mov_zero_to_xor32_regs_mem_eq (r : Reg) (s : CpuState) :
    (execInst (.movRI r 0#64) s).regs = (execInst (.xor32RR r r) s).regs ∧
    (execInst (.movRI r 0#64) s).mem = (execInst (.xor32RR r r) s).mem := by
  simp [execInst]

/-- Positive Soundness Theorem: `mov r, 0 -> xor r32, r32` is sound whenever all 5 flags are dead. -/
theorem mov_zero_to_xor32_sound_when_flags_dead (live : LiveState) (r : Reg) (s : CpuState)
    (hdead : live.liveFlags = FlagMask.none) :
    StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s) := by
  have ⟨hregs, hmem⟩ := mov_zero_to_xor32_regs_mem_eq r s
  refine ⟨fun r' _ => congrFun hregs r', ?_, fun a _ => congrFun hmem a⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-- Exact Biconditional Characterization: `mov r, 0 -> xor r32, r32` is universally sound
    across all CPU states if and only if every status flag in `live.liveFlags` is dead. -/
theorem mov_zero_to_xor32_sound_iff_flags_dead (live : LiveState) (r : Reg) :
    (∀ s : CpuState, StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s)) ↔
      live.liveFlags = FlagMask.none := by
  constructor
  · intro hall
    -- Evaluate at `clearFlags` (contradicts `liveZF = true` and `livePF = true`)
    have h0 := (hall (mkState zeroRegs clearFlags)).2.1
    -- Evaluate at `allSetFlags` (contradicts `liveSF = true`, `liveCF = true`, `liveOF = true`)
    have h1 := (hall (mkState zeroRegs allSetFlags)).2.1
    simp only [execInst, mkState, xor32_self_flags, FlagsEq, clearFlags, allSetFlags] at h0 h1
    cases hfm : live.liveFlags with
    | mk zf sf pf cf of =>
        simp only [hfm] at h0 h1
        have hzf : zf = false := by cases zf with | false => rfl | true => exact absurd (h0.1 rfl) (by decide)
        have hsf : sf = false := by cases sf with | false => rfl | true => exact absurd (h1.2.1 rfl) (by decide)
        have hpf : pf = false := by cases pf with | false => rfl | true => exact absurd (h0.2.2.1 rfl) (by decide)
        have hcf : cf = false := by cases cf with | false => rfl | true => exact absurd (h1.2.2.2.1 rfl) (by decide)
        have hof : of = false := by cases of with | false => rfl | true => exact absurd (h1.2.2.2.2 rfl) (by decide)
        subst hzf; subst hsf; subst hpf; subst hcf; subst hof
        rfl
  · intro hdead s
    exact mov_zero_to_xor32_sound_when_flags_dead live r s hdead

/-! ### Part 1 Negative Controls (Side-Condition Necessity for Each of the 5 Flags) -/

/-- Negative Control 1a: `mov r, 0 -> xor r32, r32` is UNSOUND when `ZF` is live. -/
theorem neg_mov_zero_xor32_unsound_when_zf_live (r : Reg) :
    let live := LiveState.allRegsWithFlags { FlagMask.none with liveZF := true }
    ¬ (∀ s : CpuState, StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s)) := by
  intro live hall
  have h := (mov_zero_to_xor32_sound_iff_flags_dead live r).mp hall
  cases h

/-- Negative Control 1b: `mov r, 0 -> xor r32, r32` is UNSOUND when `SF` is live. -/
theorem neg_mov_zero_xor32_unsound_when_sf_live (r : Reg) :
    let live := LiveState.allRegsWithFlags { FlagMask.none with liveSF := true }
    ¬ (∀ s : CpuState, StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s)) := by
  intro live hall
  have h := (mov_zero_to_xor32_sound_iff_flags_dead live r).mp hall
  cases h

/-- Negative Control 1c: `mov r, 0 -> xor r32, r32` is UNSOUND when `PF` is live. -/
theorem neg_mov_zero_xor32_unsound_when_pf_live (r : Reg) :
    let live := LiveState.allRegsWithFlags { FlagMask.none with livePF := true }
    ¬ (∀ s : CpuState, StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s)) := by
  intro live hall
  have h := (mov_zero_to_xor32_sound_iff_flags_dead live r).mp hall
  cases h

/-- Negative Control 1d: `mov r, 0 -> xor r32, r32` is UNSOUND when `CF` is live. -/
theorem neg_mov_zero_xor32_unsound_when_cf_live (r : Reg) :
    let live := LiveState.allRegsWithFlags { FlagMask.none with liveCF := true }
    ¬ (∀ s : CpuState, StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s)) := by
  intro live hall
  have h := (mov_zero_to_xor32_sound_iff_flags_dead live r).mp hall
  cases h

/-- Negative Control 1e: `mov r, 0 -> xor r32, r32` is UNSOUND when `OF` is live. -/
theorem neg_mov_zero_xor32_unsound_when_of_live (r : Reg) :
    let live := LiveState.allRegsWithFlags { FlagMask.none with liveOF := true }
    ¬ (∀ s : CpuState, StateEq live (execInst (.movRI r 0#64) s) (execInst (.xor32RR r r) s)) := by
  intro live hall
  have h := (mov_zero_to_xor32_sound_iff_flags_dead live r).mp hall
  cases h

/-! ============================================================================
    Part 2: Zero-Compare Soundness — `cmp r, 0` -> `test r, r` (Exact 5-Flag Equiv)
    ============================================================================ -/

/-- Exact `ZF` equivalence: `(cmp x, 0).zf = (test x, x).zf`. -/
theorem cmp_zero_zf_eq_test_self (x : Word) :
    (subFlags64 x 0#64).zf = (logicFlags64 (x &&& x)).zf := by
  simp [subFlags64, logicFlags64]

/-- Exact `SF` equivalence: `(cmp x, 0).sf = (test x, x).sf`. -/
theorem cmp_zero_sf_eq_test_self (x : Word) :
    (subFlags64 x 0#64).sf = (logicFlags64 (x &&& x)).sf := by
  simp [subFlags64, logicFlags64]

/-- Exact `PF` equivalence: `(cmp x, 0).pf = (test x, x).pf`. -/
theorem cmp_zero_pf_eq_test_self (x : Word) :
    (subFlags64 x 0#64).pf = (logicFlags64 (x &&& x)).pf := by
  simp [subFlags64, logicFlags64]

/-- Exact `CF = 0` invariant for `cmp x, 0` (no unsigned borrow when subtracting `0`). -/
theorem cmp_zero_cf_zero (x : Word) :
    (subFlags64 x 0#64).cf = false ∧ (logicFlags64 (x &&& x)).cf = false := by
  simp [subFlags64, logicFlags64]

/-- Exact `OF = 0` invariant for `cmp x, 0` (subtracting `0` never causes signed overflow). -/
theorem cmp_zero_of_zero (x : Word) :
    (subFlags64 x 0#64).of = false ∧ (logicFlags64 (x &&& x)).of = false := by
  simp [subFlags64, logicFlags64]

/-- Master 5-Flag Equivalence: `subFlags64 x 0#64 = logicFlags64 (x &&& x)` for all 2^64 inputs. -/
theorem subFlags64_zero_eq_logicFlags64_self (x : Word) :
    subFlags64 x 0#64 = logicFlags64 (x &&& x) := by
  have hzf := cmp_zero_zf_eq_test_self x
  have hsf := cmp_zero_sf_eq_test_self x
  have hpf := cmp_zero_pf_eq_test_self x
  have hcf := cmp_zero_cf_zero x
  have hof := cmp_zero_of_zero x
  cases h1 : subFlags64 x 0#64
  cases h2 : logicFlags64 (x &&& x)
  simp only [h1, h2] at hzf hsf hpf hcf hof
  congr
  · exact hcf.1.trans hcf.2.symm
  · exact hof.1.trans hof.2.symm

/-- Exact Full Architectural State Equality: `cmp r, 0` and `test r, r` are completely
    indistinguishable on every CPU state (no dead-flag side condition required!). -/
theorem cmp_zero_to_test_self_exact_state_eq (r : Reg) (s : CpuState) :
    execInst (.cmpRI r 0#64) s = execInst (.testRR r r) s := by
  simp only [execInst, subFlags64_zero_eq_logicFlags64_self]

/-- Positive Soundness Theorem: `cmp r, 0 -> test r, r` is sound for EVERY `LiveState`
    (even when all 5 flags are live). -/
theorem cmp_zero_to_test_self_sound_any_live (live : LiveState) (r : Reg) (s : CpuState) :
    StateEq live (execInst (.cmpRI r 0#64) s) (execInst (.testRR r r) s) :=
  StateEq.of_eq (cmp_zero_to_test_self_exact_state_eq r s)

/-- All 16 architectural condition codes (`e, ne, l, ge, le, g, b, ae, be, a, s, ns, p, np, o, no`)
    evaluate identically after `cmp r, 0` and `test r, r`. -/
theorem cmp_zero_to_test_self_all_cc_eq (cc : CondCode) (r : Reg) (s : CpuState) :
    evalCC cc (execInst (.cmpRI r 0#64) s).flags =
      evalCC cc (execInst (.testRR r r) s).flags := by
  rw [cmp_zero_to_test_self_exact_state_eq]

/-! ### Part 2 Negative Controls (Non-Zero Immediate Breaks `cmp -> test` Equivalence) -/

/-- Negative Control 2a: `cmp r, 1` is NOT equivalent to `test r, r` (`r = 1` sets `ZF=1`
    under `cmp` vs `ZF=0` under `test`). -/
theorem neg_cmp_nonzero_one_to_test_unsound (r : Reg) :
    ¬ (∀ s : CpuState,
        StateEq (LiveState.allRegsWithFlags FlagMask.all)
          (execInst (.cmpRI r 1#64) s) (execInst (.testRR r r) s)) := by
  intro hall
  let s0 := mkState (writeReg zeroRegs r 1#64) clearFlags
  have hzf := (hall s0).2.1.1 rfl
  simp only [s0, execInst, mkState, writeReg_same, subFlags64, logicFlags64] at hzf
  exact absurd hzf (by decide)

/-- Negative Control 2b: `cmp r, -1` is NOT equivalent to `test r, r` (`r = 0` sets `CF=1`
    under `cmp` vs `CF=0` under `test`). -/
theorem neg_cmp_neg_one_to_test_unsound (r : Reg) :
    ¬ (∀ s : CpuState,
        StateEq (LiveState.allRegsWithFlags FlagMask.all)
          (execInst (.cmpRI r 0xFFFFFFFFFFFFFFFF#64) s) (execInst (.testRR r r) s)) := by
  intro hall
  let s0 := mkState zeroRegs clearFlags
  have hcf := (hall s0).2.1.2.2.2.1 rfl
  simp only [s0, execInst, mkState, zeroRegs, subFlags64, logicFlags64] at hcf
  exact absurd hcf (by decide)

/-! ============================================================================
    Part 3: `LEA` 3-Operand Add & Scale-2/3/5/9 Constant-Multiply Folding
            (Mirrors `superopt_peephole_core.zed` & `superopt.zed`)
    ============================================================================ -/

/-! ### 3.1 Modular 64-Bit BitVector Algebraic Identities -/

/-- Helper: 64-bit modular `x + x * k = x * (k + 1)`. -/
private theorem bv64_add_mul_factor (x c : Word) : x + x * c = x * (1#64 + c) := by
  rw [BitVec.mul_add, BitVec.mul_one]

/-- Scale-2 `LEA`: `lea dst, [x + x*1 + 0]` computes `x * 2` modulo `2^64`. -/
theorem lea_scale2_eq_mul2 (x : Word) : leaAddr x x .s1 0#32 = x * 2#64 := by
  simp only [leaAddr, SibScale.factor]
  have h0 : (0#32).signExtend 64 = 0#64 := by decide
  rw [h0, BitVec.add_zero, bv64_add_mul_factor]
  have h2 : (1#64 + 1#64 : Word) = 2#64 := by decide
  rw [h2]

/-- Scale-3 `LEA`: `lea dst, [x + x*2 + 0]` computes `x * 3` modulo `2^64`. -/
theorem lea_scale3_eq_mul3 (x : Word) : leaAddr x x .s2 0#32 = x * 3#64 := by
  simp only [leaAddr, SibScale.factor]
  have h0 : (0#32).signExtend 64 = 0#64 := by decide
  rw [h0, BitVec.add_zero, bv64_add_mul_factor]
  have h3 : (1#64 + 2#64 : Word) = 3#64 := by decide
  rw [h3]

/-- Scale-5 `LEA`: `lea dst, [x + x*4 + 0]` computes `x * 5` modulo `2^64`. -/
theorem lea_scale5_eq_mul5 (x : Word) : leaAddr x x .s4 0#32 = x * 5#64 := by
  simp only [leaAddr, SibScale.factor]
  have h0 : (0#32).signExtend 64 = 0#64 := by decide
  rw [h0, BitVec.add_zero, bv64_add_mul_factor]
  have h5 : (1#64 + 4#64 : Word) = 5#64 := by decide
  rw [h5]

/-- Scale-9 `LEA`: `lea dst, [x + x*8 + 0]` computes `x * 9` modulo `2^64`. -/
theorem lea_scale9_eq_mul9 (x : Word) : leaAddr x x .s8 0#32 = x * 9#64 := by
  simp only [leaAddr, SibScale.factor]
  have h0 : (0#32).signExtend 64 = 0#64 := by decide
  rw [h0, BitVec.add_zero, bv64_add_mul_factor]
  have h9 : (1#64 + 8#64 : Word) = 9#64 := by decide
  rw [h9]

/-- Helper for 2-instruction `LEA; SHL` shifts: `x <<< 2 = x * 4#64` and `x <<< 3 = x * 8#64`. -/
theorem bv64_shl2_eq_mul4 (x : Word) : x <<< 2 = x * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

theorem bv64_shl3_eq_mul8 (x : Word) : x <<< 3 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-- Helper for `NEG_LEA_ABS`: `0#64 - (x * c) = x * (0#64 - c)`. -/
theorem bv64_neg_mul (x c : Word) : 0#64 - (x * c) = x * (0#64 - c) := by
  rw [BitVec.mul_sub, BitVec.mul_zero]

/-! ### 3.2 3-Operand `LEA` Add & Base+Disp Lowering (`x64_lower_add3`, `try_alu_imm_superopt`) -/

/-- Exact 64-bit value of `lea dst, [a + b*1 + disp]`. -/
theorem lea_add3_value_eq (a b : Word) (disp : Disp32) :
    leaAddr a b .s1 disp = a + b + disp.signExtend 64 := by
  simp [leaAddr, SibScale.factor, BitVec.mul_one]

/-- `RSP`-commutation invariance in `x64_lower_add3`: when `b = rsp`, commuting `(a, b)`
    to `lea dst, [b + a*1 + disp]` computes the exact same 64-bit value. -/
theorem lea_add3_comm_rsp (a b : Word) (disp : Disp32) :
    leaAddr b a .s1 disp = leaAddr a b .s1 disp := by
  simp only [lea_add3_value_eq, BitVec.add_comm a b]

/-- Soundness of 3-operand `LEA` add folding:
    `[mov dst, a; add dst, b; add dst, disp]` -> `[lea dst, [a + b*1 + disp]]`
    whenever `dst ≠ b` and all flags are dead. -/
theorem lea_add3_sound_when_flags_dead (live : LiveState)
    (dst a b : Reg) (disp : Disp32) (s : CpuState)
    (hne : dst ≠ b) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execSeq [.movRR dst a, .addRR dst b, .addRI dst disp] s)
      (execInst (.lea dst a b .s1 disp) s) := by
  have hba : b ≠ dst := hne.symm
  simp only [execSeq_cons, execSeq_nil, execInst, writeReg_same, writeReg_ne _ _ _ _ hba,
             writeReg_overwrite, lea_add3_value_eq]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-- Soundness of 3-operand `LEA` add folding with `RSP` commutation (`b = rsp, dst ≠ b`). -/
theorem lea_add3_comm_sound_when_flags_dead (live : LiveState)
    (dst a b : Reg) (disp : Disp32) (s : CpuState)
    (hne : dst ≠ b) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execSeq [.movRR dst a, .addRR dst b, .addRI dst disp] s)
      (execInst (.lea dst b a .s1 disp) s) := by
  have h := lea_add3_sound_when_flags_dead live dst a b disp s hne hdead
  have hcomm : execInst (.lea dst a b .s1 disp) s = execInst (.lea dst b a .s1 disp) s := by
    simp only [execInst, lea_add3_comm_rsp]
  rw [← hcomm]
  exact h

/-- Soundness of `mov dst, x; add dst, disp` -> `lea dst, [x + disp]` (`superopt_peephole_core`
    lines 451–452) when flags are dead. -/
theorem lea_base_disp_add_sound_when_flags_dead (live : LiveState)
    (dst x : Reg) (disp : Disp32) (s : CpuState)
    (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execSeq [.movRR dst x, .addRI dst disp] s)
      (execInst (.leaBaseDisp dst x disp) s) := by
  simp only [execSeq_cons, execSeq_nil, execInst, writeReg_same, writeReg_overwrite]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-- Exact sign-extension of negated `i32` displacement when `disp ≠ i32::MIN` (`0x80000000#32`).
    Matches the `fits_i32(0 - d)` guard in `superopt_peephole_core.zed` line 464. -/
theorem signExtend_neg_disp32 (disp : Disp32) (hnotmin : disp ≠ 0x80000000#32) :
    (0#32 - disp).signExtend 64 = 0#64 - disp.signExtend 64 := by
  apply BitVec.eq_of_toInt_eq
  have hse1 : ((0#32 - disp).signExtend 64).toInt = (0#32 - disp).toInt :=
    BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)
  have hse2 : (disp.signExtend 64).toInt = disp.toInt :=
    BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)
  rw [hse1]
  have hne_int : disp.toInt ≠ -(2 ^ 31 : Int) := by
    intro hmin
    apply hnotmin
    apply BitVec.eq_of_toInt_eq
    rw [hmin]
    decide
  have hlo : -(2 ^ 31 : Int) ≤ disp.toInt := disp.le_toInt
  have hhi : disp.toInt < (2 ^ 31 : Int) := disp.toInt_lt
  have hsub32 : (0#32 - disp).toInt = -disp.toInt := by
    rw [BitVec.toInt_sub]
    have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
    rw [h0, Int.zero_sub, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hsub64 : (0#64 - disp.signExtend 64).toInt = -disp.toInt := by
    rw [BitVec.toInt_sub, hse2]
    have h0 : (0#64 : BitVec 64).toInt = 0 := by decide
    rw [h0, Int.zero_sub, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  rw [hsub32, hsub64]

/-- Soundness of `mov dst, x; sub dst, disp` -> `lea dst, [x + (-disp)]` (`superopt_peephole_core`
    lines 464–465) when `disp ≠ i32::MIN` (`fits_i32 (0 - d)`) and all flags are dead. -/
theorem lea_base_disp_sub_sound_when_flags_dead (live : LiveState)
    (dst x : Reg) (disp : Disp32) (s : CpuState)
    (hnotmin : disp ≠ 0x80000000#32) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execSeq [.movRR dst x, .subRI dst disp] s)
      (execInst (.leaBaseDisp dst x (0#32 - disp)) s) := by
  simp only [execSeq_cons, execSeq_nil, execInst, writeReg_same, writeReg_overwrite,
             signExtend_neg_disp32 disp hnotmin]
  have hsub : s.regs x - disp.signExtend 64 = s.regs x + (0#64 - disp.signExtend 64) := by
    rw [BitVec.sub_eq_add_neg, BitVec.zero_sub]
  rw [hsub]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-! ### 3.3 Single-Instruction `LEA` Scale-2/3/5/9 Constant-Multiply Folding -/

/-- Exact lookup table matching `LEA1_SCALE` in `zed/backend/x64_full/superopt.zed` line 15. -/
def lea1ScaleOf (c : Word) : Option SibScale :=
  if c = 2#64 then some .s1
  else if c = 3#64 then some .s2
  else if c = 5#64 then some .s4
  else if c = 9#64 then some .s8
  else none

/-- Soundness of single-instruction `LEA` scale-2/3/5/9 folding against `imul dst, x, c`. -/
theorem lea1_mul_const_sound_when_flags_dead (live : LiveState)
    (dst x : Reg) (c : Word) (sc : SibScale) (s : CpuState)
    (hplan : lea1ScaleOf c = some sc) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execInst (.imulRI dst x c) s)
      (execInst (.lea dst x x sc 0#32) s) := by
  have hval : leaAddr (s.regs x) (s.regs x) sc 0#32 = s.regs x * c := by
    unfold lea1ScaleOf at hplan
    split at hplan
    · rename_i hc; cases hplan; rw [hc]; exact lea_scale2_eq_mul2 _
    · split at hplan
      · rename_i hc; cases hplan; rw [hc]; exact lea_scale3_eq_mul3 _
      · split at hplan
        · rename_i hc; cases hplan; rw [hc]; exact lea_scale5_eq_mul5 _
        · split at hplan
          · rename_i hc; cases hplan; rw [hc]; exact lea_scale9_eq_mul9 _
          · cases hplan
  simp only [execInst, hval]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-- Dedicated single-instruction soundness theorems for scale-3, scale-5, and scale-9. -/
theorem lea_scale3_sound_when_flags_dead (live : LiveState) (dst x : Reg) (s : CpuState)
    (hdead : live.liveFlags = FlagMask.none) :
    StateEq live (execInst (.imulRI dst x 3#64) s) (execInst (.lea dst x x .s2 0#32) s) :=
  lea1_mul_const_sound_when_flags_dead live dst x 3#64 .s2 s (by decide) hdead

theorem lea_scale5_sound_when_flags_dead (live : LiveState) (dst x : Reg) (s : CpuState)
    (hdead : live.liveFlags = FlagMask.none) :
    StateEq live (execInst (.imulRI dst x 5#64) s) (execInst (.lea dst x x .s4 0#32) s) :=
  lea1_mul_const_sound_when_flags_dead live dst x 5#64 .s4 s (by decide) hdead

theorem lea_scale9_sound_when_flags_dead (live : LiveState) (dst x : Reg) (s : CpuState)
    (hdead : live.liveFlags = FlagMask.none) :
    StateEq live (execInst (.imulRI dst x 9#64) s) (execInst (.lea dst x x .s8 0#32) s) :=
  lea1_mul_const_sound_when_flags_dead live dst x 9#64 .s8 s (by decide) hdead

/-! ### 3.4 Two-Instruction `LEA; LEA`, `LEA; SHL`, and `NEG_LEA_ABS` Folding -/

/-- Two-step `LEA; LEA` plan matching `LEA2_LEA_PLAN` in `superopt.zed` lines 18–27. -/
def lea2LeaPlan (c : Word) : Option (SibScale × SibScale) :=
  if c = 6#64 then some (.s2, .s1)       -- 3 * 2 = 6
  else if c = 10#64 then some (.s4, .s1) -- 5 * 2 = 10
  else if c = 15#64 then some (.s2, .s4) -- 3 * 5 = 15
  else if c = 18#64 then some (.s8, .s1) -- 9 * 2 = 18
  else if c = 25#64 then some (.s4, .s4) -- 5 * 5 = 25
  else if c = 27#64 then some (.s2, .s8) -- 3 * 9 = 27
  else if c = 45#64 then some (.s4, .s8) -- 5 * 9 = 45
  else if c = 81#64 then some (.s8, .s8) -- 9 * 9 = 81
  else none

/-- Exact modular 64-bit value of a 2-step `LEA; LEA` sequence for all 8 plan constants. -/
theorem lea2_lea_value_eq (x c : Word) (sc1 sc2 : SibScale)
    (hplan : lea2LeaPlan c = some (sc1, sc2)) :
    leaAddr (leaAddr x x sc1 0#32) (leaAddr x x sc1 0#32) sc2 0#32 = x * c := by
  unfold lea2LeaPlan at hplan
  split at hplan
  · rename_i hc; cases hplan; rw [hc, lea_scale3_eq_mul3, lea_scale2_eq_mul2, BitVec.mul_assoc]; rfl
  · split at hplan
    · rename_i hc; cases hplan; rw [hc, lea_scale5_eq_mul5, lea_scale2_eq_mul2, BitVec.mul_assoc]; rfl
    · split at hplan
      · rename_i hc; cases hplan; rw [hc, lea_scale3_eq_mul3, lea_scale5_eq_mul5, BitVec.mul_assoc]; rfl
      · split at hplan
        · rename_i hc; cases hplan; rw [hc, lea_scale9_eq_mul9, lea_scale2_eq_mul2, BitVec.mul_assoc]; rfl
        · split at hplan
          · rename_i hc; cases hplan; rw [hc, lea_scale5_eq_mul5, lea_scale5_eq_mul5, BitVec.mul_assoc]; rfl
          · split at hplan
            · rename_i hc; cases hplan; rw [hc, lea_scale3_eq_mul3, lea_scale9_eq_mul9, BitVec.mul_assoc]; rfl
            · split at hplan
              · rename_i hc; cases hplan; rw [hc, lea_scale5_eq_mul5, lea_scale9_eq_mul9, BitVec.mul_assoc]; rfl
              · split at hplan
                · rename_i hc; cases hplan; rw [hc, lea_scale9_eq_mul9, lea_scale9_eq_mul9, BitVec.mul_assoc]; rfl
                · cases hplan

/-- Soundness of all 8 two-instruction `LEA; LEA` constant-multiply sequences. -/
theorem lea2_lea_sound_when_flags_dead (live : LiveState)
    (dst x : Reg) (c : Word) (sc1 sc2 : SibScale) (s : CpuState)
    (hplan : lea2LeaPlan c = some (sc1, sc2)) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execInst (.imulRI dst x c) s)
      (execSeq [.lea dst x x sc1 0#32, .lea dst dst dst sc2 0#32] s) := by
  simp only [execSeq_cons, execSeq_nil, execInst, writeReg_same, writeReg_overwrite,
             lea2_lea_value_eq _ _ _ _ hplan]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-- Two-step `LEA; SHL` plan matching `LEA2_SHL_PLAN` in `superopt.zed` lines 30–37. -/
def lea2ShlPlan (c : Word) : Option (SibScale × Nat) :=
  if c = 12#64 then some (.s2, 2)       -- 3 * 4 = 12
  else if c = 20#64 then some (.s4, 2)  -- 5 * 4 = 20
  else if c = 24#64 then some (.s2, 3)  -- 3 * 8 = 24
  else if c = 36#64 then some (.s8, 2)  -- 9 * 4 = 36
  else if c = 40#64 then some (.s4, 3)  -- 5 * 8 = 40
  else if c = 72#64 then some (.s8, 3)  -- 9 * 8 = 72
  else none

/-- Exact modular 64-bit value of a 2-step `LEA; SHL` sequence for all 6 plan constants. -/
theorem lea2_shl_value_eq (x c : Word) (sc1 : SibScale) (sh : Nat)
    (hplan : lea2ShlPlan c = some (sc1, sh)) :
    (leaAddr x x sc1 0#32) <<< (sh % 64) = x * c := by
  unfold lea2ShlPlan at hplan
  split at hplan
  · rename_i hc; cases hplan; rw [hc, lea_scale3_eq_mul3]; exact (bv64_shl2_eq_mul4 _).trans (by rw [BitVec.mul_assoc]; rfl)
  · split at hplan
    · rename_i hc; cases hplan; rw [hc, lea_scale5_eq_mul5]; exact (bv64_shl2_eq_mul4 _).trans (by rw [BitVec.mul_assoc]; rfl)
    · split at hplan
      · rename_i hc; cases hplan; rw [hc, lea_scale3_eq_mul3]; exact (bv64_shl3_eq_mul8 _).trans (by rw [BitVec.mul_assoc]; rfl)
      · split at hplan
        · rename_i hc; cases hplan; rw [hc, lea_scale9_eq_mul9]; exact (bv64_shl2_eq_mul4 _).trans (by rw [BitVec.mul_assoc]; rfl)
        · split at hplan
          · rename_i hc; cases hplan; rw [hc, lea_scale5_eq_mul5]; exact (bv64_shl3_eq_mul8 _).trans (by rw [BitVec.mul_assoc]; rfl)
          · split at hplan
            · rename_i hc; cases hplan; rw [hc, lea_scale9_eq_mul9]; exact (bv64_shl3_eq_mul8 _).trans (by rw [BitVec.mul_assoc]; rfl)
            · cases hplan

/-- Soundness of all 6 two-instruction `LEA; SHL` constant-multiply sequences. -/
theorem lea2_shl_sound_when_flags_dead (live : LiveState)
    (dst x : Reg) (c : Word) (sc1 : SibScale) (sh : Nat) (s : CpuState)
    (hplan : lea2ShlPlan c = some (sc1, sh)) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execInst (.imulRI dst x c) s)
      (execSeq [.lea dst x x sc1 0#32, .shlRI dst sh] s) := by
  simp only [execSeq_cons, execSeq_nil, execInst, writeReg_same, writeReg_overwrite,
             lea2_shl_value_eq _ _ _ _ hplan]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-- Negative single-`LEA` + `NEG` plan matching `NEG_LEA_ABS` in `superopt_peephole_core.zed`
    line 24 (`-3, -5, -9`). -/
def negLeaScaleOf (c : Word) : Option SibScale :=
  if c = 0#64 - 3#64 then some .s2
  else if c = 0#64 - 5#64 then some .s4
  else if c = 0#64 - 9#64 then some .s8
  else none

/-- Soundness of `LEA; NEG` for multipliers `-3, -5, -9` when all flags are dead. -/
theorem neg_lea_mul_const_sound_when_flags_dead (live : LiveState)
    (dst x : Reg) (c : Word) (sc : SibScale) (s : CpuState)
    (hplan : negLeaScaleOf c = some sc) (hdead : live.liveFlags = FlagMask.none) :
    StateEq live
      (execInst (.imulRI dst x c) s)
      (execSeq [.lea dst x x sc 0#32, .negR dst] s) := by
  have hval : 0#64 - leaAddr (s.regs x) (s.regs x) sc 0#32 = s.regs x * c := by
    unfold negLeaScaleOf at hplan
    split at hplan
    · rename_i hc; cases hplan; rw [hc, lea_scale3_eq_mul3, bv64_neg_mul]
    · split at hplan
      · rename_i hc; cases hplan; rw [hc, lea_scale5_eq_mul5, bv64_neg_mul]
      · split at hplan
        · rename_i hc; cases hplan; rw [hc, lea_scale9_eq_mul9, bv64_neg_mul]
        · cases hplan
  simp only [execSeq_cons, execSeq_nil, execInst, writeReg_same, writeReg_overwrite, hval]
  refine ⟨fun r _ => rfl, ?_, fun addr _ => rfl⟩
  rw [hdead]
  exact FlagsEq.of_none _ _

/-! ### Part 3 Negative Controls (Flag Liveness, Aliasing, and `i32::MIN` Negation Overflow) -/

/-- Negative Control 3a: Folding `mov; add; add` into `lea` is UNSOUND when `ZF` is live
    (`add` sets `ZF = true` on `0 + 0 + 0 = 0`, whereas `lea` preserves `ZF = false`). -/
theorem neg_lea_add3_unsound_when_flags_live :
    let live := LiveState.allRegsWithFlags { FlagMask.none with liveZF := true }
    ¬ (∀ s : CpuState,
        StateEq live
          (execSeq [.movRR rax r10, .addRR rax r11, .addRI rax 0#32] s)
          (execInst (.lea rax r10 r11 .s1 0#32) s)) := by
  intro live hall
  let s0 := mkState zeroRegs clearFlags
  have hzf := (hall s0).2.1.1 rfl
  simp only [s0, execSeq_cons, execSeq_nil, execInst, mkState, zeroRegs, writeReg_same,
             addFlags64, clearFlags] at hzf
  exact absurd hzf (by decide)

/-- Negative Control 3b: `mov dst, a; add dst, b` -> `lea dst, [a + b]` is UNSOUND when
    `dst = b` (`mov b, a; add b, b` computes `2 * a`, not `a + b`). -/
theorem neg_lea_add3_alias_dst_eq_b_unsound :
    let live := LiveState.allRegsWithFlags FlagMask.none
    ¬ (∀ s : CpuState,
        StateEq live
          (execSeq [.movRR r11 r10, .addRR r11 r11, .addRI r11 0#32] s)
          (execInst (.lea r11 r10 r11 .s1 0#32) s)) := by
  intro live hall
  let rf : RegFile := writeReg (writeReg zeroRegs r10 5#64) r11 100#64
  let s0 := mkState rf clearFlags
  have hr := (hall s0).1 r11 rfl
  simp only [s0, rf, execSeq_cons, execSeq_nil, execInst, mkState, writeReg, leaAddr,
             SibScale.factor] at hr
  exact absurd hr (by decide)

/-- Negative Control 3c: `sub dst, disp` -> `lea dst, [x + (-disp)]` is UNSOUND when
    `disp = 0x80000000#32` (`i32::MIN = -2^31`), proving why `fits_i32 (0 - d)` in
    `superopt_peephole_core.zed` line 464 is mandatory. -/
theorem neg_lea_sub_i32_min_unsound :
    let live := LiveState.allRegsWithFlags FlagMask.none
    ¬ (∀ s : CpuState,
        StateEq live
          (execSeq [.movRR rax r10, .subRI rax 0x80000000#32] s)
          (execInst (.leaBaseDisp rax r10 (0#32 - 0x80000000#32)) s)) := by
  intro live hall
  let s0 := mkState zeroRegs clearFlags
  have hr := (hall s0).1 rax rfl
  simp only [s0, execSeq_cons, execSeq_nil, execInst, mkState, zeroRegs, writeReg_same] at hr
  exact absurd hr (by decide)

/-- Negative Control 3d: `imul dst, x, 3` -> `lea dst, [x + x*2]` is UNSOUND when `CF` is live
    (`imul` sets `CF = true` on signed 64-bit overflow `0x4000000000000000 * 3`, while `lea`
    preserves `CF = false`). -/
theorem neg_lea_scale_mul_unsound_when_flags_live :
    let live := LiveState.allRegsWithFlags { FlagMask.none with liveCF := true }
    ¬ (∀ s : CpuState,
        StateEq live
          (execInst (.imulRI rax r10 3#64) s)
          (execInst (.lea rax r10 r10 .s2 0#32) s)) := by
  intro live hall
  let s0 := mkState (writeReg zeroRegs r10 0x4000000000000000#64) clearFlags
  have hcf := (hall s0).2.1.2.2.2.1 rfl
  simp only [s0, execInst, mkState, writeReg_same, imulFlags64, clearFlags] at hcf
  exact absurd hcf (by decide)

/-! ============================================================================
    Part 4: Dead-Flag Preservation Invariants & Backward Flag-Liveness Analysis
    ============================================================================ -/

/-- Flag-preservation invariants: `LEA`, `LEA base+disp`, `MOV imm`, `MOV reg`, `CMOVcc`,
    `SETcc`, and `NOP` never modify any bit of `RFLAGS`. -/
@[simp] theorem lea_preserves_flags (dst base idx : Reg) (sc : SibScale) (disp : Disp32)
    (s : CpuState) :
    (execInst (.lea dst base idx sc disp) s).flags = s.flags := rfl

@[simp] theorem leaBaseDisp_preserves_flags (dst base : Reg) (disp : Disp32) (s : CpuState) :
    (execInst (.leaBaseDisp dst base disp) s).flags = s.flags := rfl

@[simp] theorem movRI_preserves_flags (dst : Reg) (imm : Word) (s : CpuState) :
    (execInst (.movRI dst imm) s).flags = s.flags := rfl

@[simp] theorem movRR_preserves_flags (dst src : Reg) (s : CpuState) :
    (execInst (.movRR dst src) s).flags = s.flags := rfl

@[simp] theorem cmovcc_preserves_flags (cc : CondCode) (dst src : Reg) (s : CpuState) :
    (execInst (.cmovcc cc dst src) s).flags = s.flags := by
  simp only [execInst]; split <;> rfl

@[simp] theorem setcc_preserves_flags (cc : CondCode) (dst : Reg) (s : CpuState) :
    (execInst (.setcc cc dst) s).flags = s.flags := rfl

/-- Flags read by a condition code `cc`. -/
def ccReadsFlags : CondCode → FlagMask
  | .o  | .no => { FlagMask.none with liveOF := true }
  | .b  | .ae => { FlagMask.none with liveCF := true }
  | .e  | .ne => { FlagMask.none with liveZF := true }
  | .be | .a  => { FlagMask.none with liveCF := true, liveZF := true }
  | .s  | .ns => { FlagMask.none with liveSF := true }
  | .p  | .np => { FlagMask.none with livePF := true }
  | .l  | .ge => { FlagMask.none with liveSF := true, liveOF := true }
  | .le | .g  => { FlagMask.none with liveZF := true, liveSF := true, liveOF := true }

/-- Agreement on `ccReadsFlags cc` implies identical `evalCC cc` results. -/
theorem evalCC_congr {cc : CondCode} {f1 f2 : RFlags}
    (h : FlagsEq (ccReadsFlags cc) f1 f2) :
    evalCC cc f1 = evalCC cc f2 := by
  cases cc <;> simp only [ccReadsFlags, FlagsEq, FlagMask.none, evalCC] at h ⊢
  all_goals
    try (rw [h.1 trivial])
    try (rw [h.2.1 trivial])
    try (rw [h.2.2.1 trivial])
    try (rw [h.2.2.2.1 trivial])
    try (rw [h.2.2.2.2 trivial])

/-- Status flags read by one instruction. -/
def instReadsFlags : X64Inst → FlagMask
  | .cmovcc cc _ _ => ccReadsFlags cc
  | .setcc cc _    => ccReadsFlags cc
  | _              => FlagMask.none

/-- Status flags unconditionally overwritten (killed) by one instruction.
    Note: `shlRI` with `cnt % 64 = 0` preserves flags, so we check `cnt % 64 ≠ 0`. -/
def instWritesFlags : X64Inst → FlagMask
  | .movRI _ _         => FlagMask.none
  | .movRR _ _         => FlagMask.none
  | .lea _ _ _ _ _     => FlagMask.none
  | .leaBaseDisp _ _ _ => FlagMask.none
  | .cmovcc _ _ _      => FlagMask.none
  | .setcc _ _         => FlagMask.none
  | .nop               => FlagMask.none
  | .shlRI _ cnt       => if cnt % 64 = 0 then FlagMask.none else FlagMask.all
  | .xor32RR _ _       => FlagMask.all
  | .cmpRI _ _         => FlagMask.all
  | .testRR _ _        => FlagMask.all
  | .addRR _ _         => FlagMask.all
  | .addRI _ _         => FlagMask.all
  | .subRI _ _         => FlagMask.all
  | .negR _            => FlagMask.all
  | .imulRI _ _ _      => FlagMask.all

/-- Backward dataflow transfer function for status-flag liveness across one instruction:
    `liveBefore(inst, liveAfter) = reads(inst) ∪ (liveAfter \ writes(inst))`. -/
def liveFlagsBefore (inst : X64Inst) (liveAfter : FlagMask) : FlagMask :=
  FlagMask.union (instReadsFlags inst) (FlagMask.diff liveAfter (instWritesFlags inst))

/-- Backward dataflow flag-liveness analysis over an instruction sequence. -/
def liveFlagsSeq : List X64Inst → FlagMask → FlagMask
  | [], liveAfter => liveAfter
  | i :: is, liveAfter => liveFlagsBefore i (liveFlagsSeq is liveAfter)

/-- Helper: `FlagsEq (union m1 m2) f1 f2` implies `FlagsEq m1 f1 f2` and `FlagsEq m2 f1 f2`. -/
theorem flagsEq_union_left {m1 m2 : FlagMask} {f1 f2 : RFlags}
    (h : FlagsEq (FlagMask.union m1 m2) f1 f2) : FlagsEq m1 f1 f2 :=
  ⟨fun hz => h.1 (by simp [FlagMask.union, hz]),
   fun hs => h.2.1 (by simp [FlagMask.union, hs]),
   fun hp => h.2.2.1 (by simp [FlagMask.union, hp]),
   fun hc => h.2.2.2.1 (by simp [FlagMask.union, hc]),
   fun ho => h.2.2.2.2 (by simp [FlagMask.union, ho])⟩

theorem flagsEq_union_right {m1 m2 : FlagMask} {f1 f2 : RFlags}
    (h : FlagsEq (FlagMask.union m1 m2) f1 f2) : FlagsEq m2 f1 f2 :=
  ⟨fun hz => h.1 (by simp [FlagMask.union, hz]),
   fun hs => h.2.1 (by simp [FlagMask.union, hs]),
   fun hp => h.2.2.1 (by simp [FlagMask.union, hp]),
   fun hc => h.2.2.2.1 (by simp [FlagMask.union, hc]),
   fun ho => h.2.2.2.2 (by simp [FlagMask.union, ho])⟩

theorem flagMask_diff_none (m : FlagMask) : FlagMask.diff m FlagMask.none = m := by
  cases m; simp [FlagMask.diff, FlagMask.none]

/-- Fundamental Single-Instruction Flag-Liveness Soundness Theorem:
    If two states `s1, s2` have identical registers and memory and agree on
    `liveFlagsBefore inst liveAfter`, then after executing `inst`, `execInst inst s1`
    and `execInst inst s2` still have identical registers and memory and agree on `liveAfter`. -/
theorem execInst_flag_liveness_sound (inst : X64Inst) (liveAfter : FlagMask)
    (s1 s2 : CpuState)
    (hregs : s1.regs = s2.regs) (hmem : s1.mem = s2.mem)
    (hfl : FlagsEq (liveFlagsBefore inst liveAfter) s1.flags s2.flags) :
    (execInst inst s1).regs = (execInst inst s2).regs ∧
    (execInst inst s1).mem = (execInst inst s2).mem ∧
    FlagsEq liveAfter (execInst inst s1).flags (execInst inst s2).flags := by
  cases inst with
  | movRI dst imm =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      exact ⟨by simp [execInst, hregs], hmem, flagsEq_union_right hfl⟩
  | movRR dst src =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      exact ⟨by simp [execInst, hregs], hmem, flagsEq_union_right hfl⟩
  | lea dst base idx sc disp =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      exact ⟨by simp [execInst, hregs], hmem, flagsEq_union_right hfl⟩
  | leaBaseDisp dst base disp =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      exact ⟨by simp [execInst, hregs], hmem, flagsEq_union_right hfl⟩
  | nop =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      exact ⟨hregs, hmem, flagsEq_union_right hfl⟩
  | cmovcc cc dst src =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      have hcc : evalCC cc s1.flags = evalCC cc s2.flags :=
        evalCC_congr (flagsEq_union_left hfl)
      have hpres : FlagsEq liveAfter s1.flags s2.flags := flagsEq_union_right hfl
      simp only [execInst, hcc]
      split
      · exact ⟨by simp [hregs], hmem, hpres⟩
      · exact ⟨hregs, hmem, hpres⟩
  | setcc cc dst =>
      simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, flagMask_diff_none] at hfl
      have hcc : evalCC cc s1.flags = evalCC cc s2.flags :=
        evalCC_congr (flagsEq_union_left hfl)
      exact ⟨by simp [execInst, hcc, hregs], hmem, flagsEq_union_right hfl⟩
  | shlRI dst cnt =>
      by_cases hk : cnt % 64 = 0
      · simp only [liveFlagsBefore, instReadsFlags, instWritesFlags, hk, ↓reduceIte,
                   flagMask_diff_none] at hfl
        exact ⟨by simp [execInst, hregs], hmem, by
          simp only [execInst, shlFlags64, hk, ↓reduceIte]
          exact flagsEq_union_right hfl⟩
      · exact ⟨by simp [execInst, hregs], hmem, by
          simp only [execInst, shlFlags64, hk, ↓reduceIte, hregs]
          exact FlagsEq.refl liveAfter _⟩
  | xor32RR dst src =>
      exact ⟨by simp [execInst, hregs], hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | cmpRI r imm =>
      exact ⟨hregs, hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | testRR r1 r2 =>
      exact ⟨hregs, hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | addRR dst src =>
      exact ⟨by simp [execInst, hregs], hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | addRI dst imm =>
      exact ⟨by simp [execInst, hregs], hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | subRI dst imm =>
      exact ⟨by simp [execInst, hregs], hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | negR dst =>
      exact ⟨by simp [execInst, hregs], hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩
  | imulRI dst src imm =>
      exact ⟨by simp [execInst, hregs], hmem, by
        simp only [execInst, hregs]; exact FlagsEq.refl liveAfter _⟩

/-- Fundamental Multi-Instruction Flag-Liveness Soundness Theorem (by induction on `prog`). -/
theorem execSeq_flag_liveness_sound (prog : List X64Inst) (liveAfter : FlagMask)
    (s1 s2 : CpuState)
    (hregs : s1.regs = s2.regs) (hmem : s1.mem = s2.mem)
    (hfl : FlagsEq (liveFlagsSeq prog liveAfter) s1.flags s2.flags) :
    (execSeq prog s1).regs = (execSeq prog s2).regs ∧
    (execSeq prog s1).mem = (execSeq prog s2).mem ∧
    FlagsEq liveAfter (execSeq prog s1).flags (execSeq prog s2).flags := by
  induction prog generalizing s1 s2 with
  | nil =>
      exact ⟨hregs, hmem, hfl⟩
  | cons i is ih =>
      simp only [liveFlagsSeq] at hfl
      have ⟨hregs', hmem', hfl'⟩ :=
        execInst_flag_liveness_sound i (liveFlagsSeq is liveAfter) s1 s2 hregs hmem hfl
      exact ih (execInst i s1) (execInst i s2) hregs' hmem' hfl'

/-- Contextual Congruence for Dead-Flag Peephole Rewrites:
    Rewriting `src` to `dst` inside an arbitrary surrounding basic block
    `pfx ++ src ++ sfx` -> `pfx ++ dst ++ sfx` preserves full `StateEq liveOut`
    whenever `src` and `dst` agree on registers/memory and the backward flag-liveness
    analysis proves `liveFlagsSeq sfx liveOut.liveFlags = FlagMask.none`. -/
theorem peephole_dead_flags_in_context_sound
    (pfx src dst sfx : List X64Inst) (liveOut : LiveState) (s : CpuState)
    (hcore : ∀ st : CpuState,
      (execSeq src st).regs = (execSeq dst st).regs ∧
      (execSeq src st).mem = (execSeq dst st).mem)
    (hdead : liveFlagsSeq sfx liveOut.liveFlags = FlagMask.none) :
    StateEq liveOut
      (execSeq (pfx ++ src ++ sfx) s)
      (execSeq (pfx ++ dst ++ sfx) s) := by
  simp only [List.append_assoc, execSeq_append]
  let smid := execSeq pfx s
  have ⟨hregs, hmem⟩ := hcore smid
  have hfl : FlagsEq (liveFlagsSeq sfx liveOut.liveFlags)
      (execSeq src smid).flags (execSeq dst smid).flags := by
    rw [hdead]
    exact FlagsEq.of_none _ _
  have ⟨hregsOut, hmemOut, hflOut⟩ :=
    execSeq_flag_liveness_sound sfx liveOut.liveFlags
      (execSeq src smid) (execSeq dst smid) hregs hmem hfl
  exact ⟨fun r _ => congrFun hregsOut r, hflOut, fun a _ => congrFun hmemOut a⟩

/-- Corollary: A flag-killing instruction (`cmp`, `test`, `add`, `sub`, `xor32`, `neg`, `imul`)
    at the start of `sfx` guarantees `liveFlagsSeq sfx liveAfter = FlagMask.none`. -/
theorem liveFlagsSeq_killed_by_head (i : X64Inst) (is : List X64Inst) (liveAfter : FlagMask)
    (hreads : instReadsFlags i = FlagMask.none)
    (hwrites : instWritesFlags i = FlagMask.all) :
    liveFlagsSeq (i :: is) liveAfter = FlagMask.none := by
  simp only [liveFlagsSeq, liveFlagsBefore, hreads, hwrites]
  cases liveFlagsSeq is liveAfter
  simp [FlagMask.union, FlagMask.diff, FlagMask.none, FlagMask.all]

/-- Flag-Preserving `LEA` Scheduling Invariant:
    Inserting `lea dst, [base + idx*scale + disp]` between `cmp`/`test` and `cmovcc`
    preserves the exact condition-code evaluation (since `lea` does not touch `RFLAGS`). -/
theorem lea_between_cmp_and_cmov_preserves_cc
    (cc : CondCode) (rLea base idx : Reg) (sc : SibScale) (disp : Disp32)
    (rCmp : Reg) (imm : Word) (s : CpuState) :
    evalCC cc (execSeq [.cmpRI rCmp imm, .lea rLea base idx sc disp] s).flags =
      evalCC cc (execInst (.cmpRI rCmp imm) s).flags := by
  simp [execSeq_cons, execSeq_nil, lea_preserves_flags]

/-- Negative Control 4: If `sfx` reads `ZF` (`cmovcc .e`) before a subsequent `cmp` kills
    flags, then `liveFlagsSeq sfx FlagMask.none` has `liveZF = true` (NOT dead!), and
    replacing `mov rcx, 0` with `xor32 rcx, rcx` before `sfx` produces the wrong register value. -/
theorem neg_dead_flag_rewrite_before_cmov_unsound :
    let sfx : List X64Inst := [.cmovcc .e rax rdx, .cmpRI r8 0#64]
    liveFlagsSeq sfx FlagMask.none ≠ FlagMask.none ∧
    ¬ (∀ s : CpuState,
        StateEq (LiveState.allRegsWithFlags FlagMask.none)
          (execSeq ([.movRI rcx 0#64] ++ sfx) s)
          (execSeq ([.xor32RR rcx rcx] ++ sfx) s)) := by
  constructor
  · decide
  · intro hall
    let rf : RegFile := writeReg (writeReg zeroRegs rax 10#64) rdx 99#64
    let s0 := mkState rf clearFlags
    have hr := (hall s0).1 rax rfl
    simp only [List.cons_append, List.nil_append, execSeq_cons, execSeq_nil, execInst,
               s0, rf, mkState, writeReg, xor32_self_zero_ext, xor32_self_flags,
               evalCC, clearFlags] at hr
    exact absurd hr (by decide)

/-! ============================================================================
    Part 5: Unified `SuperoptRule` Dispatch Table & Kernel-Checked Witnesses
    ============================================================================ -/

/-- Catalog of all formally verified x86-64 `superopt_peephole_core` rewrites. -/
inductive SuperoptRule where
  | movZeroXor32 (r : Reg)
  | cmpZeroTest  (r : Reg)
  | leaAdd3      (dst a b : Reg) (disp : Disp32)
  | leaAdd3Comm  (dst a b : Reg) (disp : Disp32)
  | leaBaseAdd   (dst x : Reg) (disp : Disp32)
  | leaBaseSub   (dst x : Reg) (disp : Disp32)
  | lea1Mul      (dst x : Reg) (c : Word) (sc : SibScale)
  | lea2LeaMul   (dst x : Reg) (c : Word) (sc1 sc2 : SibScale)
  | lea2ShlMul   (dst x : Reg) (c : Word) (sc1 : SibScale) (sh : Nat)
  | negLeaMul    (dst x : Reg) (c : Word) (sc : SibScale)
  deriving DecidableEq, Repr

/-- Unoptimized source instruction sequence for each rule. -/
def ruleSrc : SuperoptRule → List X64Inst
  | .movZeroXor32 r          => [.movRI r 0#64]
  | .cmpZeroTest r           => [.cmpRI r 0#64]
  | .leaAdd3 dst a b disp    => [.movRR dst a, .addRR dst b, .addRI dst disp]
  | .leaAdd3Comm dst a b d   => [.movRR dst a, .addRR dst b, .addRI dst d]
  | .leaBaseAdd dst x disp   => [.movRR dst x, .addRI dst disp]
  | .leaBaseSub dst x disp   => [.movRR dst x, .subRI dst disp]
  | .lea1Mul dst x c _       => [.imulRI dst x c]
  | .lea2LeaMul dst x c _ _  => [.imulRI dst x c]
  | .lea2ShlMul dst x c _ _  => [.imulRI dst x c]
  | .negLeaMul dst x c _     => [.imulRI dst x c]

/-- Superoptimized target instruction sequence for each rule. -/
def ruleDst : SuperoptRule → List X64Inst
  | .movZeroXor32 r            => [.xor32RR r r]
  | .cmpZeroTest r             => [.testRR r r]
  | .leaAdd3 dst a b disp      => [.lea dst a b .s1 disp]
  | .leaAdd3Comm dst a b disp  => [.lea dst b a .s1 disp]
  | .leaBaseAdd dst x disp     => [.leaBaseDisp dst x disp]
  | .leaBaseSub dst x disp     => [.leaBaseDisp dst x (0#32 - disp)]
  | .lea1Mul dst x _ sc        => [.lea dst x x sc 0#32]
  | .lea2LeaMul dst x _ sc1 sc2 => [.lea dst x x sc1 0#32, .lea dst dst dst sc2 0#32]
  | .lea2ShlMul dst x _ sc1 sh => [.lea dst x x sc1 0#32, .shlRI dst sh]
  | .negLeaMul dst x _ sc      => [.lea dst x x sc 0#32, .negR dst]

/-- Exact side-condition guard for each superoptimization rule. -/
def ruleGuard (live : LiveState) : SuperoptRule → Prop
  | .movZeroXor32 _            => live.liveFlags = FlagMask.none
  | .cmpZeroTest _             => True
  | .leaAdd3 dst _ b _         => dst ≠ b ∧ live.liveFlags = FlagMask.none
  | .leaAdd3Comm dst _ b _     => dst ≠ b ∧ live.liveFlags = FlagMask.none
  | .leaBaseAdd _ _ _          => live.liveFlags = FlagMask.none
  | .leaBaseSub _ _ disp       => disp ≠ 0x80000000#32 ∧ live.liveFlags = FlagMask.none
  | .lea1Mul _ _ c sc          => lea1ScaleOf c = some sc ∧ live.liveFlags = FlagMask.none
  | .lea2LeaMul _ _ c sc1 sc2  => lea2LeaPlan c = some (sc1, sc2) ∧ live.liveFlags = FlagMask.none
  | .lea2ShlMul _ _ c sc1 sh   => lea2ShlPlan c = some (sc1, sh) ∧ live.liveFlags = FlagMask.none
  | .negLeaMul _ _ c sc        => negLeaScaleOf c = some sc ∧ live.liveFlags = FlagMask.none

/-- End-to-End Master Soundness Theorem: every guarded `superopt_peephole_core` rewrite
    preserves exact observational equivalence (`StateEq live`). -/
theorem superoptRule_sound (live : LiveState) (s : CpuState) (rule : SuperoptRule)
    (hguard : ruleGuard live rule) :
    StateEq live (execSeq (ruleSrc rule) s) (execSeq (ruleDst rule) s) := by
  cases rule with
  | movZeroXor32 r =>
      simpa [ruleSrc, ruleDst] using
        mov_zero_to_xor32_sound_when_flags_dead live r s hguard
  | cmpZeroTest r =>
      simpa [ruleSrc, ruleDst] using
        cmp_zero_to_test_self_sound_any_live live r s
  | leaAdd3 dst a b disp =>
      simpa [ruleSrc, ruleDst] using
        lea_add3_sound_when_flags_dead live dst a b disp s hguard.1 hguard.2
  | leaAdd3Comm dst a b disp =>
      simpa [ruleSrc, ruleDst] using
        lea_add3_comm_sound_when_flags_dead live dst a b disp s hguard.1 hguard.2
  | leaBaseAdd dst x disp =>
      simpa [ruleSrc, ruleDst] using
        lea_base_disp_add_sound_when_flags_dead live dst x disp s hguard
  | leaBaseSub dst x disp =>
      simpa [ruleSrc, ruleDst] using
        lea_base_disp_sub_sound_when_flags_dead live dst x disp s hguard.1 hguard.2
  | lea1Mul dst x c sc =>
      simpa [ruleSrc, ruleDst] using
        lea1_mul_const_sound_when_flags_dead live dst x c sc s hguard.1 hguard.2
  | lea2LeaMul dst x c sc1 sc2 =>
      simpa [ruleSrc, ruleDst] using
        lea2_lea_sound_when_flags_dead live dst x c sc1 sc2 s hguard.1 hguard.2
  | lea2ShlMul dst x c sc1 sh =>
      simpa [ruleSrc, ruleDst] using
        lea2_shl_sound_when_flags_dead live dst x c sc1 sh s hguard.1 hguard.2
  | negLeaMul dst x c sc =>
      simpa [ruleSrc, ruleDst] using
        neg_lea_mul_const_sound_when_flags_dead live dst x c sc s hguard.1 hguard.2

/-! ### Executable Kernel-Checked Witnesses (`decide`) -/

/-- All 16 architectural condition codes for exhaustive witness checking. -/
def allCondCodes : List CondCode :=
  [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

/-- Boundary 64-bit test values including `0`, `1`, `-1`, `i64::MIN`, `i64::MAX`,
    odd/even parity low bytes, and high-bit patterns. -/
def boundaryWords : List Word :=
  [0#64, 1#64, 3#64, 0xFF#64, 0x7FFFFFFFFFFFFFFF#64,
   0x8000000000000000#64, 0xFFFFFFFFFFFFFFFF#64, 0xCAFEBABE12345678#64]

/-- Witness 1: `cmp r, 0` and `test r, r` agree on all 5 flags and all 16 condition codes
    across all boundary 64-bit words. -/
theorem witness_cmp_zero_test_all_cc :
    boundaryWords.all (fun w =>
      subFlags64 w 0#64 == logicFlags64 (w &&& w) &&
      allCondCodes.all (fun cc =>
        evalCC cc (subFlags64 w 0#64) == evalCC cc (logicFlags64 (w &&& w)))) = true := by
  decide

/-- Witness 2: `xor r32, r32` clears upper 32 bits and sets `ZF=1, SF=0, PF=1, CF=0, OF=0`. -/
theorem witness_xor32_clears_upper32_and_sets_pf :
    let s0 := mkState (writeReg zeroRegs rax 0xDEADBEEF12345678#64) clearFlags
    (execInst (.xor32RR rax rax) s0).regs rax = 0#64 ∧
    (execInst (.xor32RR rax rax) s0).flags =
      { zf := true, sf := false, pf := true, cf := false, of := false } := by
  decide

/-- Witness 3: All 4 single-instruction `LEA` scales (`2, 3, 5, 9`) match `x * c`
    across all boundary 64-bit words (including wraparound). -/
theorem witness_lea1_scales_wraparound :
    boundaryWords.all (fun w =>
      leaAddr w w .s1 0#32 == w * 2#64 &&
      leaAddr w w .s2 0#32 == w * 3#64 &&
      leaAddr w w .s4 0#32 == w * 5#64 &&
      leaAddr w w .s8 0#32 == w * 9#64) = true := by
  decide

/-- Witness 4: Backward flag-liveness correctly classifies `cmp`-headed suffix as dead flags
    and `cmovcc`-headed suffix as live flags. -/
theorem witness_backward_flag_liveness :
    liveFlagsSeq [.cmpRI rax 0#64, .cmovcc .e rdx rcx] FlagMask.all = FlagMask.none ∧
    liveFlagsSeq [.lea r10 rax rbx .s2 8#32, .cmpRI rax 0#64] FlagMask.all = FlagMask.none ∧
    liveFlagsSeq [.lea r10 rax rbx .s2 8#32, .cmovcc .l rdx rcx] FlagMask.none =
      { FlagMask.none with liveSF := true, liveOF := true } := by
  decide

end ZedVerify.SuperoptPeepholeFlagSound
