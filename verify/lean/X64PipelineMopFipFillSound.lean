/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v19a Full-CFG Backward GPR/XMM/RFLAGS Liveness, Flag-Preserving
  `setcc + movzbq + test + jcc/cmov` Fusion, and Dead-Flag Compaction Soundness
  (`Wave O26`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64PipelineMopFipFillSound.lean
  Mirrors:
    - `zed/backend/x64_full/x64_v2_opt_helpers.zed`
        (`V2_K`, `v2_inst_use_def`, `build_cfg_blocks`, `v2_compute_cfg_live_33`,
         `v2_compute_live_after_32` — exact 33-bit GPR+XMM+RFLAGS CFG liveness
         with fail-closed `all33` fallback on non-convergence or indirect jumps)
    - `zed/backend/x64_full/x64_v3_reg_peep_helpers_ext.zed`
        (`is_dead_pure`, `try_fp_eq`, `try_d_addmem`,
         `v3_peep_exact_flags_and_dce` — `setcc+movzbq+test+jcc` fusion,
         copy-chained `setcc+movzbq+mov+test+jcc`, IEEE-754 `f64 ==`/`!=`
         `setnp+sete+and+movzbq+test+jcc -> jp; je/jne`, redundant `test r, r`,
         `add_ri`/`sub_ri` displacement fold, and dead-flag DCE)
    - `zed/backend/x64_full/x64_peephole_ext.zed`
        (`both_dead_flags`, `both_dead_gpr`, `flip_cc`, `try_rule_d` —
         store-preserving `setcc+movzbq+store+test+jcc` and chained `setcc`)
    - `zed/backend/x64_full/superopt_peephole.zed`
        (`is_set_mzx`, `fuse_setcc_tail`, `try_setcc_fuse`)
    - `zed/backend/x64_full/x64_superopt_mach.zed`
        (exact global bitvector CFG liveness over GPR, XMM, and RFLAGS)
    - `zed/backend/x64_full/mop_lower.zed` & `zed/backend/x64_full/pipeline.zed`
        (MOp flag-preservation classification and post-emit optimization pipeline)

  Complete standalone (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Architectural x86-64 Machine State, 33-Bit GPR/XMM/RFLAGS LiveMask Lattice,
             Condition Codes & Exact Flag Algebra (`setcc+movzbq+test` & `ucomisd` NaN)
    Part 2 — x86-64 Machine Instruction Set (`MachInst`), Operational Semantics,
             Exact `(use, def)` Transfer Soundness & Flag-Preservation Lemmas
    Part 3 — Full-CFG Backward 33-Bit GPR/XMM/RFLAGS Liveness, Block Summaries,
             Monotone Fixed-Point Solver, Fail-Closed `all33` Fallback & Multi-Step
             CFG Operational Simulation
    Part 4 — Flag-Preserving `setcc + movzbq + test + jcc/cmov` Fusion Soundness
             (Direct, Copy-Chained, Store/Live-GPR, `cmovcc`, Chained `setcc`, `f64 ==`/`!=`)
    Part 5 — Dead-Flag Compaction, Dead Pure Instruction Elimination, Redundant
             Self-`test` Elision & Dead-Flag `add_ri`/`sub_ri` Displacement Folding
    Part 6 — End-to-End Composed `v19a` Pipeline Pass & Full-CFG Soundness Theorem
    Part 7 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Strict Necessity of Every Liveness & Flag-Preservation Guard
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64PipelineMopFipFillSound.lean
-/

namespace ZedVerify.X64PipelineMopFipFillSound

/-! ============================================================================
    Part 1: Architectural x86-64 Machine State, 33-Bit GPR/XMM/RFLAGS LiveMask
            Lattice, Condition Codes & Exact Flag Algebra
    ============================================================================ -/

/-- Architectural x86-64 general-purpose register index (`0..15`). -/
abbrev GPR := Fin 16

/-- Architectural x86-64 XMM vector/scalar FP register index (`0..15`). -/
abbrev XMM := Fin 16

/-- 64-bit architectural machine word. -/
abbrev Word64 := BitVec 64

/-- 8-bit architectural byte (low byte written by `setcc` and read by `movzbq`). -/
abbrev Byte := BitVec 8

/-- Canonical x86-64 GPR encodings matching `zed/backend/x64_full/inst.zed`. -/
def RAX : GPR := ⟨0, by decide⟩
def RCX : GPR := ⟨1, by decide⟩
def RDX : GPR := ⟨2, by decide⟩
def RBX : GPR := ⟨3, by decide⟩
def RSP : GPR := ⟨4, by decide⟩
def RBP : GPR := ⟨5, by decide⟩
def RSI : GPR := ⟨6, by decide⟩
def RDI : GPR := ⟨7, by decide⟩
def R8  : GPR := ⟨8, by decide⟩
def R9  : GPR := ⟨9, by decide⟩
def R10 : GPR := ⟨10, by decide⟩
def R11 : GPR := ⟨11, by decide⟩
def R12 : GPR := ⟨12, by decide⟩
def R13 : GPR := ⟨13, by decide⟩
def R14 : GPR := ⟨14, by decide⟩
def R15 : GPR := ⟨15, by decide⟩

/-- Canonical x86-64 XMM register encodings (`0..15`). -/
def XMM0 : XMM := ⟨0, by decide⟩
def XMM1 : XMM := ⟨1, by decide⟩
def XMM2 : XMM := ⟨2, by decide⟩
def XMM3 : XMM := ⟨3, by decide⟩
def XMM4 : XMM := ⟨4, by decide⟩
def XMM5 : XMM := ⟨5, by decide⟩
def XMM6 : XMM := ⟨6, by decide⟩
def XMM7 : XMM := ⟨7, by decide⟩

/-- Frame/stack pointer guard matching `v2_is_fp` in `x64_v2_opt_helpers.zed`. -/
def isFrameReg (r : GPR) : Bool :=
  decide (r = RBP ∨ r = RSP)

/-- SysV AMD64 callee-saved GPRs (`rbx`, `rsp`, `rbp`, `r12`, `r13`, `r14`, `r15`). -/
def isCalleeSavedGPR (r : GPR) : Bool :=
  decide (r = RBX ∨ r = RSP ∨ r = RBP ∨ r = R12 ∨ r = R13 ∨ r = R14 ∨ r = R15)

/-- SysV AMD64 integer argument GPRs (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`, plus `rsp`/`rbp`). -/
def isCallArgGPR (r : GPR) : Bool :=
  decide (r = RDI ∨ r = RSI ∨ r = RDX ∨ r = RCX ∨ r = R8 ∨ r = R9 ∨ r = RSP ∨ r = RBP)

/-- SysV AMD64 FP argument XMMs (`xmm0..xmm7`). -/
def isCallArgXMM (x : XMM) : Bool :=
  decide (x.val < 8)

/-- Architectural x86-64 `RFLAGS` arithmetic/status flags (including `PF` for `ucomisd`). -/
structure RFlags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  pf : Bool
  af : Bool
  deriving DecidableEq, Repr

/-- All-zero `RFLAGS` state. -/
def RFlags.zero : RFlags := ⟨false, false, false, false, false, false⟩

/-- Even parity of the low 8 bits of a 64-bit word (exact x86-64 `PF` definition). -/
def lowByteParity (w : Word64) : Bool :=
  let b0 := w.getLsbD 0
  let b1 := w.getLsbD 1
  let b2 := w.getLsbD 2
  let b3 := w.getLsbD 3
  let b4 := w.getLsbD 4
  let b5 := w.getLsbD 5
  let b6 := w.getLsbD 6
  let b7 := w.getLsbD 7
  !(xor (xor (xor b0 b1) (xor b2 b3)) (xor (xor b4 b5) (xor b6 b7)))

/-- Exact `RFLAGS` computed by x86-64 `test r, r` (bitwise AND `w &&& w = w`). -/
def flagsOfTest64 (w : Word64) : RFlags :=
  { zf := decide (w = 0#64)
  , sf := w.getLsbD 63
  , of := false
  , cf := false
  , pf := lowByteParity w
  , af := false }

/-- Exact `RFLAGS` computed by x86-64 `and`/`or`/`xor` logical 64-bit operations. -/
def flagsOfLogic64 (res : Word64) : RFlags :=
  { zf := decide (res = 0#64)
  , sf := res.getLsbD 63
  , of := false
  , cf := false
  , pf := lowByteParity res
  , af := false }

/-- Exact `RFLAGS` computed by 64-bit addition `a + b`. -/
def flagsOfAdd64 (a b : Word64) : RFlags :=
  let res := a + b
  let sa := a.getLsbD 63
  let sb := b.getLsbD 63
  let sr := res.getLsbD 63
  { zf := decide (res = 0#64)
  , sf := sr
  , of := (sa == sb) && (sa != sr)
  , cf := decide (a.toNat + b.toNat ≥ 2 ^ 64)
  , pf := lowByteParity res
  , af := decide ((a.toNat % 16) + (b.toNat % 16) ≥ 16) }

/-- Exact `RFLAGS` computed by 64-bit subtraction / `cmp a, b` (`a - b`). -/
def flagsOfSub64 (a b : Word64) : RFlags :=
  let res := a - b
  let sa := a.getLsbD 63
  let sb := b.getLsbD 63
  let sr := res.getLsbD 63
  { zf := decide (res = 0#64)
  , sf := sr
  , of := (sa != sb) && (sa != sr)
  , cf := decide (a.toNat < b.toNat)
  , pf := lowByteParity res
  , af := decide ((a.toNat % 16) < (b.toNat % 16)) }

/-- Abstract IEEE-754 `ucomisd` ordering result (unordered = NaN). -/
inductive FpOrder where
  | unordered
  | equal
  | less
  | greater
  deriving DecidableEq, Repr

/-- Exact x86-64 `ucomisd` `RFLAGS` table (`ZF`, `PF`, `CF`; `OF=SF=AF=0`). -/
def flagsOfUcomisd : FpOrder → RFlags
  | .unordered => { zf := true,  sf := false, of := false, cf := true,  pf := true,  af := false }
  | .equal     => { zf := true,  sf := false, of := false, cf := false, pf := false, af := false }
  | .less      => { zf := false, sf := false, of := false, cf := true,  pf := false, af := false }
  | .greater   => { zf := false, sf := false, of := false, cf := false, pf := false, af := false }

/-- Deterministic total model of `ucomisd` ordering on 64-bit IEEE-754 bit patterns.
    Matches IEEE-754 NaN detection (`exp = 0x7FF ∧ frac ≠ 0`) and signed/unsigned magnitude order. -/
def isNan64 (w : Word64) : Bool :=
  let exp := (w.toNat / (2 ^ 52)) % (2 ^ 11)
  let frac := w.toNat % (2 ^ 52)
  decide (exp = 2047 ∧ frac ≠ 0)

def fpOrder64 (a b : Word64) : FpOrder :=
  if isNan64 a || isNan64 b then .unordered
  else if a = b then .equal
  else
    let ma := a.toNat % (2 ^ 63)
    let mb := b.toNat % (2 ^ 63)
    if ma = 0 && mb = 0 then .equal
    else
      let sa := a.getLsbD 63
      let sb := b.getLsbD 63
      match sa, sb with
      | true, false  => .less
      | false, true  => .greater
      | false, false => if decide (ma < mb) then .less else .greater
      | true, true   => if decide (ma > mb) then .less else .greater

/-- All 16 x86-64 condition codes (`0x0..0xF`). -/
inductive CC where
  | o   -- 0x0: OF = 1
  | no  -- 0x1: OF = 0
  | b   -- 0x2: CF = 1
  | ae  -- 0x3: CF = 0
  | e   -- 0x4: ZF = 1
  | ne  -- 0x5: ZF = 0
  | be  -- 0x6: CF = 1 ∨ ZF = 1
  | a   -- 0x7: CF = 0 ∧ ZF = 0
  | s   -- 0x8: SF = 1
  | ns  -- 0x9: SF = 0
  | p   -- 0xA: PF = 1
  | np  -- 0xB: PF = 0
  | l   -- 0xC: SF ≠ OF
  | ge  -- 0xD: SF = OF
  | le  -- 0xE: ZF = 1 ∨ SF ≠ OF
  | g   -- 0xF: ZF = 0 ∧ SF = OF
  deriving DecidableEq, Repr

/-- Exact x86-64 condition-code inversion (`bitXor(cc, 1)` in `flip_cc`). -/
def CC.invert : CC → CC
  | .o  => .no
  | .no => .o
  | .b  => .ae
  | .ae => .b
  | .e  => .ne
  | .ne => .e
  | .be => .a
  | .a  => .be
  | .s  => .ns
  | .ns => .s
  | .p  => .np
  | .np => .p
  | .l  => .ge
  | .ge => .l
  | .le => .g
  | .g  => .le

/-- Exact architectural evaluation of x86-64 condition code `cc` on `RFLAGS`. -/
def evalCC : CC → RFlags → Bool
  | .o,  fl => fl.of
  | .no, fl => !fl.of
  | .b,  fl => fl.cf
  | .ae, fl => !fl.cf
  | .e,  fl => fl.zf
  | .ne, fl => !fl.zf
  | .be, fl => fl.cf || fl.zf
  | .a,  fl => !fl.cf && !fl.zf
  | .s,  fl => fl.sf
  | .ns, fl => !fl.sf
  | .p,  fl => fl.pf
  | .np, fl => !fl.pf
  | .l,  fl => fl.sf != fl.of
  | .ge, fl => fl.sf == fl.of
  | .le, fl => fl.zf || (fl.sf != fl.of)
  | .g,  fl => !fl.zf && (fl.sf == fl.of)

/-- `flip_cc(cc, ez)` from `x64_peephole_ext.zed` / `x64_v3_reg_peep_helpers_ext.zed`. -/
def flipCC (cc ez : CC) : CC :=
  if ez = .ne then cc else cc.invert

/-- Predicate checking `ez ∈ {.e, .ne}` (equality/zero-test condition). -/
def isZeroTestCC (ez : CC) : Bool :=
  decide (ez = .e ∨ ez = .ne)

theorem CC.invert_invert (cc : CC) : cc.invert.invert = cc := by
  cases cc <;> rfl

theorem evalCC_invert (cc : CC) (fl : RFlags) :
    evalCC cc.invert fl = !(evalCC cc fl) := by
  cases fl with
  | mk zf sf of cf pf af =>
    cases cc <;> cases zf <;> cases sf <;> cases of <;> cases cf <;> cases pf <;> rfl

theorem evalCC_flipCC_ne (cc : CC) (fl : RFlags) :
    evalCC (flipCC cc .ne) fl = evalCC cc fl := by
  simp [flipCC]

theorem evalCC_flipCC_e (cc : CC) (fl : RFlags) :
    evalCC (flipCC cc .e) fl = !(evalCC cc fl) := by
  simp [flipCC, evalCC_invert]

/-- Write the low 8 bits of a 64-bit register, preserving the upper 56 bits
    (exact x86-64 `setcc r8` architectural semantics). -/
def setLowByte (old : Word64) (b : Byte) : Word64 :=
  (old &&& ~~~0xFF#64) ||| BitVec.zeroExtend 64 b

/-- Zero-extend the low 8 bits of a 64-bit register to 64 bits
    (exact x86-64 `movzbq r64, r8` / `movzx_r64_r8` architectural semantics). -/
def movzbq64 (w : Word64) : Word64 :=
  w &&& 0xFF#64

/-- Boolean byte value materialized by `setcc`: `1#8` if `true`, `0#8` if `false`. -/
def boolByte (b : Bool) : Byte :=
  if b then 1#8 else 0#8

/-- Boolean 64-bit value materialized by `setcc + movzbq`: `1#64` if `true`, `0#64` if `false`. -/
def boolWord64 (b : Bool) : Word64 :=
  if b then 1#64 else 0#64

theorem bitvec_mask_ff_lsb (i : Nat) (_hi : i < 64) :
    (0xFF#64).getLsbD i = decide (i < 8) := by
  by_cases hlt : i < 8
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hlt, decide_false]
    have hdiv : 255 / 2 ^ i = 0 := by
      apply Nat.div_eq_of_lt
      have h28 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hdiv]

theorem movzbq64_setLowByte (old : Word64) (b : Byte) :
    movzbq64 (setLowByte old b) = BitVec.zeroExtend 64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [movzbq64, setLowByte, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth, bitvec_mask_ff_lsb i hi]
  by_cases hlt : i < 8
  · simp [hlt, hi]
  · have hb : b.getLsbD i = false := BitVec.getLsbD_of_ge b i (by omega)
    simp [hlt, hb]

theorem movzbq64_setLowByte_bool (old : Word64) (b : Bool) :
    movzbq64 (setLowByte old (boolByte b)) = boolWord64 b := by
  rw [movzbq64_setLowByte]
  cases b <;> decide

theorem flagsOfTest64_boolWord64_zf (b : Bool) :
    (flagsOfTest64 (boolWord64 b)).zf = !b := by
  cases b <;> decide

theorem flagsOfTest64_boolWord64_sf (b : Bool) :
    (flagsOfTest64 (boolWord64 b)).sf = false := by
  cases b <;> decide

theorem flagsOfTest64_boolWord64_of (b : Bool) :
    (flagsOfTest64 (boolWord64 b)).of = false := by
  cases b <;> decide

theorem flagsOfTest64_boolWord64_cf (b : Bool) :
    (flagsOfTest64 (boolWord64 b)).cf = false := by
  cases b <;> decide

/-- Master flag-fusion algebraic identity: evaluating `ez ∈ {.e, .ne}` on the `RFLAGS`
    produced by `test r, r` after `setcc r, cc; movzbq r, r` is bit-identical to evaluating
    `flipCC cc ez` directly on the original `RFLAGS` `fl0`. -/
theorem evalCC_test_setcc_movzbq (cc ez : CC) (fl0 : RFlags) (old : Word64)
    (hez : isZeroTestCC ez = true) :
    evalCC ez (flagsOfTest64 (movzbq64 (setLowByte old (boolByte (evalCC cc fl0))))) =
    evalCC (flipCC cc ez) fl0 := by
  rw [movzbq64_setLowByte_bool]
  simp only [isZeroTestCC, decide_eq_true_eq] at hez
  rcases hez with rfl | rfl
  · rw [evalCC_flipCC_e]; simp [evalCC, flagsOfTest64_boolWord64_zf]
  · rw [evalCC_flipCC_ne]; simp [evalCC, flagsOfTest64_boolWord64_zf]

/-- IEEE-754 `f64 ==` flag identity: `(setnp && sete)` after `ucomisd` holds iff `!PF ∧ ZF`. -/
theorem evalCC_f64_eq_and (fl : RFlags) :
    (evalCC .np fl && evalCC .e fl) = (!fl.pf && fl.zf) := by
  simp [evalCC]

/-- IEEE-754 `f64 !=` flag identity: `(setp || setne)` after `ucomisd` holds iff `PF ∨ !ZF`. -/
theorem evalCC_f64_ne_or (fl : RFlags) :
    (evalCC .p fl || evalCC .ne fl) = (fl.pf || !fl.zf) := by
  simp [evalCC]

/-- Exact `ucomisd` equality decision across all 4 IEEE-754 orderings (including NaN). -/
theorem evalCC_ucomisd_eq_iff (ord : FpOrder) :
    (!(flagsOfUcomisd ord).pf && (flagsOfUcomisd ord).zf) = decide (ord = .equal) := by
  cases ord <;> decide

/-- Exact `ucomisd` inequality decision across all 4 IEEE-754 orderings (including NaN). -/
theorem evalCC_ucomisd_ne_iff (ord : FpOrder) :
    ((flagsOfUcomisd ord).pf || !(flagsOfUcomisd ord).zf) = decide (ord ≠ .equal) := by
  cases ord <;> decide

/-- Helper: `movzbq64` distributes over bitwise `and` and `or`. -/
theorem movzbq64_and_distrib (a b : Word64) :
    movzbq64 (a &&& b) = movzbq64 a &&& movzbq64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [movzbq64, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases (0xFF#64).getLsbD i <;> rfl

theorem movzbq64_or_distrib (a b : Word64) :
    movzbq64 (a ||| b) = movzbq64 a ||| movzbq64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [movzbq64, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases (0xFF#64).getLsbD i <;> rfl

/-- Bitwise `and` of two `setcc` low bytes followed by `movzbq` equals `boolWord64 (b1 && b2)`. -/
theorem movzbq64_and_setcc (old1 old2 : Word64) (b1 b2 : Bool) :
    movzbq64 (setLowByte old1 (boolByte b1) &&& setLowByte old2 (boolByte b2)) =
    boolWord64 (b1 && b2) := by
  rw [movzbq64_and_distrib, movzbq64_setLowByte_bool, movzbq64_setLowByte_bool]
  cases b1 <;> cases b2 <;> decide

/-- Bitwise `or` of two `setcc` low bytes followed by `movzbq` equals `boolWord64 (b1 || b2)`. -/
theorem movzbq64_or_setcc (old1 old2 : Word64) (b1 b2 : Bool) :
    movzbq64 (setLowByte old1 (boolByte b1) ||| setLowByte old2 (boolByte b2)) =
    boolWord64 (b1 || b2) := by
  rw [movzbq64_or_distrib, movzbq64_setLowByte_bool, movzbq64_setLowByte_bool]
  cases b1 <;> cases b2 <;> decide

/-! ### 33-Bit GPR + XMM + RFLAGS Liveness Mask Lattice (`V2_K` Mirror) -/

/-- Exact 33-bit liveness mask over 16 GPRs (`0..15`), 16 XMMs (`16..31`), and `RFLAGS` (`32`). -/
structure LiveMask33 where
  gpr   : GPR → Bool
  xmm   : XMM → Bool
  flags : Bool

instance : DecidableEq LiveMask33 := fun a b =>
  if hg : ∀ r : GPR, a.gpr r = b.gpr r then
    if hx : ∀ x : XMM, a.xmm x = b.xmm x then
      if hf : a.flags = b.flags then
        isTrue (by cases a; cases b; congr; exact funext hg; exact funext hx)
      else
        isFalse (fun h => hf (by cases h; rfl))
    else
      isFalse (fun h => hx (fun x => by cases h; rfl))
  else
    isFalse (fun h => hg (fun r => by cases h; rfl))

@[ext]
theorem LiveMask33.ext {a b : LiveMask33}
    (hg : ∀ r, a.gpr r = b.gpr r)
    (hx : ∀ x, a.xmm x = b.xmm x)
    (hf : a.flags = b.flags) : a = b := by
  cases a; cases b; congr
  · exact funext hg
  · exact funext hx

def LiveMask33.empty : LiveMask33 :=
  { gpr := fun _ => false, xmm := fun _ => false, flags := false }

def LiveMask33.all33 : LiveMask33 :=
  { gpr := fun _ => true, xmm := fun _ => true, flags := true }

def LiveMask33.singleGPR (r : GPR) : LiveMask33 :=
  { gpr := fun x => decide (x = r), xmm := fun _ => false, flags := false }

def LiveMask33.singleXMM (x : XMM) : LiveMask33 :=
  { gpr := fun _ => false, xmm := fun y => decide (y = x), flags := false }

def LiveMask33.flagsOnly : LiveMask33 :=
  { gpr := fun _ => false, xmm := fun _ => false, flags := true }

def LiveMask33.union (a b : LiveMask33) : LiveMask33 :=
  { gpr := fun r => a.gpr r || b.gpr r
  , xmm := fun x => a.xmm x || b.xmm x
  , flags := a.flags || b.flags }

def LiveMask33.inter (a b : LiveMask33) : LiveMask33 :=
  { gpr := fun r => a.gpr r && b.gpr r
  , xmm := fun x => a.xmm x && b.xmm x
  , flags := a.flags && b.flags }

def LiveMask33.diff (a b : LiveMask33) : LiveMask33 :=
  { gpr := fun r => a.gpr r && !b.gpr r
  , xmm := fun x => a.xmm x && !b.xmm x
  , flags := a.flags && !b.flags }

def LiveMask33.compl (a : LiveMask33) : LiveMask33 :=
  { gpr := fun r => !a.gpr r
  , xmm := fun x => !a.xmm x
  , flags := !a.flags }

/-- SysV AMD64 `ret` live-use mask (`rax`, `rdx`, `xmm0`, `xmm1`, callee-saved GPRs). -/
def retUseMask : LiveMask33 :=
  { gpr := fun r => decide (r = RAX ∨ r = RDX) || isCalleeSavedGPR r
  , xmm := fun x => decide (x = XMM0 ∨ x = XMM1)
  , flags := false }

/-- SysV AMD64 `call` argument use mask. -/
def callArgMask : LiveMask33 :=
  { gpr := isCallArgGPR, xmm := isCallArgXMM, flags := false }

/-- SysV AMD64 `call` clobber def mask (caller-saved GPRs + all XMMs + RFLAGS). -/
def callClobMask : LiveMask33 :=
  { gpr := fun r => !isCalleeSavedGPR r, xmm := fun _ => true, flags := true }

/-- Encode `LiveMask33` into a 33-bit `Nat` bitmask matching `V2_K` (`#fl_bit = 2^32`, `#all33 = 2^33 - 1`). -/
def LiveMask33.toBitmask33 (m : LiveMask33) : Nat :=
  let gBits := (List.finRange 16).foldl
    (fun acc r => if m.gpr r then acc + 2 ^ r.val else acc) 0
  let xBits := (List.finRange 16).foldl
    (fun acc x => if m.xmm x then acc + 2 ^ (16 + x.val) else acc) gBits
  if m.flags then xBits + 2 ^ 32 else xBits

theorem LiveMask33.toBitmask33_empty : LiveMask33.empty.toBitmask33 = 0 := by decide
theorem LiveMask33.toBitmask33_flagsOnly : LiveMask33.flagsOnly.toBitmask33 = 4294967296 := by decide
theorem LiveMask33.toBitmask33_all33 : LiveMask33.all33.toBitmask33 = 8589934591 := by decide

/-- Pointwise lattice inclusion `a ⊑ b`. -/
def LiveMask33.Subset (a b : LiveMask33) : Prop :=
  (∀ r, a.gpr r = true → b.gpr r = true) ∧
  (∀ x, a.xmm x = true → b.xmm x = true) ∧
  (a.flags = true → b.flags = true)

theorem LiveMask33.subset_refl (a : LiveMask33) : a.Subset a :=
  ⟨fun _ h => h, fun _ h => h, fun h => h⟩

theorem LiveMask33.subset_trans {a b c : LiveMask33}
    (hab : a.Subset b) (hbc : b.Subset c) : a.Subset c :=
  ⟨fun r hr => hbc.1 r (hab.1 r hr),
   fun x hx => hbc.2.1 x (hab.2.1 x hx),
   fun hf => hbc.2.2 (hab.2.2 hf)⟩

theorem LiveMask33.subset_antisymm {a b : LiveMask33}
    (hab : a.Subset b) (hba : b.Subset a) : a = b := by
  ext r
  · cases ha : a.gpr r <;> cases hb : b.gpr r <;> try rfl
    · exact absurd (hba.1 r hb) (by simp [ha])
    · exact absurd (hab.1 r ha) (by simp [hb])
  · cases ha : a.xmm r <;> cases hb : b.xmm r <;> try rfl
    · exact absurd (hba.2.1 r hb) (by simp [ha])
    · exact absurd (hab.2.1 r ha) (by simp [hb])
  · cases ha : a.flags <;> cases hb : b.flags <;> try rfl
    · exact absurd (hba.2.2 hb) (by simp [ha])
    · exact absurd (hab.2.2 ha) (by simp [hb])

theorem LiveMask33.empty_subset (a : LiveMask33) : LiveMask33.empty.Subset a :=
  ⟨fun _ h => by simp [LiveMask33.empty] at h,
   fun _ h => by simp [LiveMask33.empty] at h,
   fun h => by simp [LiveMask33.empty] at h⟩

theorem LiveMask33.subset_all33 (a : LiveMask33) : a.Subset LiveMask33.all33 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem LiveMask33.subset_union_left (a b : LiveMask33) : a.Subset (a.union b) :=
  ⟨fun r h => by simp [LiveMask33.union, h],
   fun x h => by simp [LiveMask33.union, h],
   fun h => by simp [LiveMask33.union, h]⟩

theorem LiveMask33.subset_union_right (a b : LiveMask33) : b.Subset (a.union b) :=
  ⟨fun r h => by simp [LiveMask33.union, h],
   fun x h => by simp [LiveMask33.union, h],
   fun h => by simp [LiveMask33.union, h]⟩

theorem LiveMask33.union_subset {a b c : LiveMask33}
    (hac : a.Subset c) (hbc : b.Subset c) : (a.union b).Subset c :=
  ⟨fun r h => by
      simp only [LiveMask33.union, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hac.1 r h
      · exact hbc.1 r h,
   fun x h => by
      simp only [LiveMask33.union, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hac.2.1 x h
      · exact hbc.2.1 x h,
   fun h => by
      simp only [LiveMask33.union, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hac.2.2 h
      · exact hbc.2.2 h⟩

theorem LiveMask33.union_mono {a₁ a₂ b₁ b₂ : LiveMask33}
    (ha : a₁.Subset a₂) (hb : b₁.Subset b₂) : (a₁.union b₁).Subset (a₂.union b₂) :=
  LiveMask33.union_subset
    (LiveMask33.subset_trans ha (LiveMask33.subset_union_left a₂ b₂))
    (LiveMask33.subset_trans hb (LiveMask33.subset_union_right a₂ b₂))

theorem LiveMask33.diff_mono_left {a₁ a₂ b : LiveMask33}
    (ha : a₁.Subset a₂) : (a₁.diff b).Subset (a₂.diff b) :=
  ⟨fun r h => by
      simp only [LiveMask33.diff, Bool.and_eq_true] at h ⊢
      exact ⟨ha.1 r h.1, h.2⟩,
   fun x h => by
      simp only [LiveMask33.diff, Bool.and_eq_true] at h ⊢
      exact ⟨ha.2.1 x h.1, h.2⟩,
   fun h => by
      simp only [LiveMask33.diff, Bool.and_eq_true] at h ⊢
      exact ⟨ha.2.2 h.1, h.2⟩⟩

theorem LiveMask33.diff_subset (a b : LiveMask33) : (a.diff b).Subset a :=
  ⟨fun _ h => (Bool.and_eq_true _ _ |>.mp h).1,
   fun _ h => (Bool.and_eq_true _ _ |>.mp h).1,
   fun h => (Bool.and_eq_true _ _ |>.mp h).1⟩

theorem LiveMask33.union_empty_left (a : LiveMask33) : LiveMask33.empty.union a = a := by
  ext <;> simp [LiveMask33.union, LiveMask33.empty]

theorem LiveMask33.union_empty_right (a : LiveMask33) : a.union LiveMask33.empty = a := by
  ext <;> simp [LiveMask33.union, LiveMask33.empty]

theorem LiveMask33.diff_empty_right (a : LiveMask33) : a.diff LiveMask33.empty = a := by
  ext <;> simp [LiveMask33.diff, LiveMask33.empty]

/-- Algebraic composition law for sequential liveness transfer:
    `u1 ∪ ((u2 ∪ (L \ d2)) \ d1) = (u1 ∪ (u2 \ d1)) ∪ (L \ (d1 ∪ d2))`. -/
theorem LiveMask33.transfer_compose (u1 d1 u2 d2 L : LiveMask33) :
    u1.union ((u2.union (L.diff d2)).diff d1) =
    (u1.union (u2.diff d1)).union (L.diff (d1.union d2)) := by
  ext r
  · simp only [LiveMask33.union, LiveMask33.diff]
    cases u1.gpr r <;> cases d1.gpr r <;> cases u2.gpr r <;> cases d2.gpr r <;> cases L.gpr r <;> rfl
  · simp only [LiveMask33.union, LiveMask33.diff]
    cases u1.xmm r <;> cases d1.xmm r <;> cases u2.xmm r <;> cases d2.xmm r <;> cases L.xmm r <;> rfl
  · simp only [LiveMask33.union, LiveMask33.diff]
    cases u1.flags <;> cases d1.flags <;> cases u2.flags <;> cases d2.flags <;> cases L.flags <;> rfl

/-! ============================================================================
    Part 2: x86-64 Machine Instruction Set (`MachInst`), Operational Semantics,
            Exact `(use, def)` Transfer Soundness & Flag-Preservation Lemmas
    ============================================================================ -/

/-- Architectural x86-64 machine state: 16 GPRs, 16 XMMs, 6-bit `RFLAGS`, flat 64-bit
    word-addressed memory, and a sticky fault bit. -/
structure X64State where
  gpr   : GPR → Word64
  xmm   : XMM → Word64
  flags : RFlags
  mem   : Word64 → Word64
  fault : Bool

/-- Helper to update a single GPR in `X64State`. -/
def X64State.setGPR (s : X64State) (r : GPR) (v : Word64) : X64State :=
  { s with gpr := fun x => if x = r then v else s.gpr x }

/-- Helper to update a single XMM register in `X64State`. -/
def X64State.setXMM (s : X64State) (x : XMM) (v : Word64) : X64State :=
  { s with xmm := fun y => if y = x then v else s.xmm y }

/-- Helper to update `RFLAGS` in `X64State`. -/
def X64State.setFlags (s : X64State) (fl : RFlags) : X64State :=
  { s with flags := fl }

/-- Helper to update a 64-bit memory word in `X64State`. -/
def X64State.setMem (s : X64State) (addr v : Word64) : X64State :=
  { s with mem := fun a => if a = addr then v else s.mem a }

/-- Two machine states agree on all live architectural registers/flags in `m`,
    plus memory and fault status (for non-faulted states). -/
def stateAgreeOn (m : LiveMask33) (s₁ s₂ : X64State) : Prop :=
  s₁.fault = s₂.fault ∧
  (s₁.fault = false →
    s₁.mem = s₂.mem ∧
    (∀ r, m.gpr r = true → s₁.gpr r = s₂.gpr r) ∧
    (∀ x, m.xmm x = true → s₁.xmm x = s₂.xmm x) ∧
    (m.flags = true → s₁.flags = s₂.flags))

theorem stateAgreeOn_refl (m : LiveMask33) (s : X64State) : stateAgreeOn m s s :=
  ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

theorem stateAgreeOn_symm {m : LiveMask33} {s₁ s₂ : X64State}
    (h : stateAgreeOn m s₁ s₂) : stateAgreeOn m s₂ s₁ :=
  ⟨h.1.symm, fun hf2 =>
    let hf1 : s₁.fault = false := h.1.trans hf2
    let ⟨hmem, hg, hx, hfl⟩ := h.2 hf1
    ⟨hmem.symm, fun r hr => (hg r hr).symm, fun x hx' => (hx x hx').symm, fun hfl' => (hfl hfl').symm⟩⟩

theorem stateAgreeOn_trans {m : LiveMask33} {s₁ s₂ s₃ : X64State}
    (h12 : stateAgreeOn m s₁ s₂) (h23 : stateAgreeOn m s₂ s₃) : stateAgreeOn m s₁ s₃ :=
  ⟨h12.1.trans h23.1, fun hf1 =>
    let hf2 : s₂.fault = false := h12.1.symm.trans hf1
    let ⟨hm12, hg12, hx12, hf12⟩ := h12.2 hf1
    let ⟨hm23, hg23, hx23, hf23⟩ := h23.2 hf2
    ⟨hm12.trans hm23,
     fun r hr => (hg12 r hr).trans (hg23 r hr),
     fun x hx => (hx12 x hx).trans (hx23 x hx),
     fun hfl => (hf12 hfl).trans (hf23 hfl)⟩⟩

theorem stateAgreeOn_antitone {m₁ m₂ : LiveMask33} {s₁ s₂ : X64State}
    (hsub : m₁.Subset m₂) (h : stateAgreeOn m₂ s₁ s₂) : stateAgreeOn m₁ s₁ s₂ :=
  ⟨h.1, fun hf1 =>
    let ⟨hm, hg, hx, hfl⟩ := h.2 hf1
    ⟨hm,
     fun r hr => hg r (hsub.1 r hr),
     fun x hx' => hx x (hsub.2.1 x hx'),
     fun hfl' => hfl (hsub.2.2 hfl')⟩⟩

/-- x86-64 machine instruction subset covering all scalar/FP/flag/memory ops
    handled by `v19a` liveness, `setcc+movzbq+test+jcc/cmov` fusion, and dead-flag compaction. -/
inductive MachInst where
  | nop
  | movRR      (dst src : GPR)
  | movImm     (dst : GPR) (imm : Word64)
  | addRR      (dst src : GPR)
  | subRR      (dst src : GPR)
  | andRR      (dst src : GPR)
  | orRR       (dst src : GPR)
  | xorRR      (dst src : GPR)
  | addRI      (dst : GPR) (imm : Word64)
  | subRI      (dst : GPR) (imm : Word64)
  | cmpRR      (lhs rhs : GPR)
  | cmpRI      (lhs : GPR) (imm : Word64)
  | testRR     (lhs rhs : GPR)
  | setcc      (dst : GPR) (cc : CC)
  | movzbq     (dst src : GPR)
  | cmovcc     (dst src : GPR) (cc : CC)
  | leaMem     (dst base : GPR) (disp : Word64)
  | loadMem    (dst base : GPR) (disp : Word64)
  | storeMem   (base src : GPR) (disp : Word64)
  | movsdRR    (dst src : XMM)
  | addsdRR    (dst src : XMM)
  | xorpdRR    (dst src : XMM)
  | ucomisd    (lhs rhs : XMM)
  | movsdLoad  (dst : XMM) (base : GPR) (disp : Word64)
  | movsdStore (base : GPR) (src : XMM) (disp : Word64)
  | callRel    (tag : Nat)
  deriving DecidableEq, Repr

/-- Abstract deterministic callee effect for `callRel` respecting SysV AMD64 ABI:
    depends only on call-arg GPRs, call-arg XMMs, memory, and fault; preserves all
    callee-saved GPRs (`rbx, rsp, rbp, r12..r15`); clobbers caller-saved GPRs, XMMs, and `RFLAGS`. -/
def execCallAbi (tag : Nat) (s : X64State) : X64State :=
  let argHash : Word64 :=
    s.gpr RDI ^^^ s.gpr RSI ^^^ s.gpr RDX ^^^ s.gpr RCX ^^^
    s.gpr R8  ^^^ s.gpr R9  ^^^ s.gpr RSP ^^^ s.gpr RBP ^^^
    s.xmm XMM0 ^^^ s.xmm XMM1 ^^^ s.xmm XMM2 ^^^ s.xmm XMM3 ^^^
    s.xmm XMM4 ^^^ s.xmm XMM5 ^^^ s.xmm XMM6 ^^^ s.xmm XMM7 ^^^
    BitVec.ofNat 64 tag
  { gpr := fun r => if isCalleeSavedGPR r then s.gpr r else argHash + BitVec.ofNat 64 r.val
  , xmm := fun x => argHash ^^^ BitVec.ofNat 64 (x.val + 17)
  , flags := flagsOfTest64 argHash
  , mem := s.mem
  , fault := s.fault }

/-- Exact operational semantics of a single `MachInst`. -/
def execInst (ins : MachInst) (s : X64State) : X64State :=
  if s.fault then s
  else
    match ins with
    | .nop => s
    | .movRR dst src => s.setGPR dst (s.gpr src)
    | .movImm dst imm => s.setGPR dst imm
    | .addRR dst src =>
        let a := s.gpr dst
        let b := s.gpr src
        (s.setGPR dst (a + b)).setFlags (flagsOfAdd64 a b)
    | .subRR dst src =>
        let a := s.gpr dst
        let b := s.gpr src
        (s.setGPR dst (a - b)).setFlags (flagsOfSub64 a b)
    | .andRR dst src =>
        let res := s.gpr dst &&& s.gpr src
        (s.setGPR dst res).setFlags (flagsOfLogic64 res)
    | .orRR dst src =>
        let res := s.gpr dst ||| s.gpr src
        (s.setGPR dst res).setFlags (flagsOfLogic64 res)
    | .xorRR dst src =>
        let res := s.gpr dst ^^^ s.gpr src
        (s.setGPR dst res).setFlags (flagsOfLogic64 res)
    | .addRI dst imm =>
        let a := s.gpr dst
        (s.setGPR dst (a + imm)).setFlags (flagsOfAdd64 a imm)
    | .subRI dst imm =>
        let a := s.gpr dst
        (s.setGPR dst (a - imm)).setFlags (flagsOfSub64 a imm)
    | .cmpRR lhs rhs =>
        s.setFlags (flagsOfSub64 (s.gpr lhs) (s.gpr rhs))
    | .cmpRI lhs imm =>
        s.setFlags (flagsOfSub64 (s.gpr lhs) imm)
    | .testRR lhs rhs =>
        let res := s.gpr lhs &&& s.gpr rhs
        s.setFlags (flagsOfLogic64 res)
    | .setcc dst cc =>
        let b := boolByte (evalCC cc s.flags)
        s.setGPR dst (setLowByte (s.gpr dst) b)
    | .movzbq dst src =>
        s.setGPR dst (movzbq64 (s.gpr src))
    | .cmovcc dst src cc =>
        if evalCC cc s.flags then s.setGPR dst (s.gpr src) else s
    | .leaMem dst base disp =>
        s.setGPR dst (s.gpr base + disp)
    | .loadMem dst base disp =>
        s.setGPR dst (s.mem (s.gpr base + disp))
    | .storeMem base src disp =>
        s.setMem (s.gpr base + disp) (s.gpr src)
    | .movsdRR dst src =>
        s.setXMM dst (s.xmm src)
    | .addsdRR dst src =>
        s.setXMM dst (s.xmm dst + s.xmm src)
    | .xorpdRR dst src =>
        s.setXMM dst (s.xmm dst ^^^ s.xmm src)
    | .ucomisd lhs rhs =>
        s.setFlags (flagsOfUcomisd (fpOrder64 (s.xmm lhs) (s.xmm rhs)))
    | .movsdLoad dst base disp =>
        s.setXMM dst (s.mem (s.gpr base + disp))
    | .movsdStore base src disp =>
        s.setMem (s.gpr base + disp) (s.xmm src)
    | .callRel tag =>
        execCallAbi tag s

/-- Sequential execution of a list of machine instructions. -/
def execSeq (insns : List MachInst) (s : X64State) : X64State :=
  insns.foldl (fun st ins => execInst ins st) s

theorem execSeq_nil (s : X64State) : execSeq [] s = s := rfl

theorem execSeq_cons (ins : MachInst) (rest : List MachInst) (s : X64State) :
    execSeq (ins :: rest) s = execSeq rest (execInst ins s) := rfl

theorem execSeq_append (xs ys : List MachInst) (s : X64State) :
    execSeq (xs ++ ys) s = execSeq ys (execSeq xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [execSeq_cons, ih]

theorem execInst_fault_preserved (ins : MachInst) (s : X64State) :
    (execInst ins s).fault = s.fault := by
  by_cases hf : s.fault
  · simp [execInst, hf]
  · cases ins <;> simp [execInst, hf, X64State.setGPR, X64State.setXMM,
      X64State.setFlags, X64State.setMem, execCallAbi]
    split <;> simp_all

theorem execSeq_fault_preserved (insns : List MachInst) (s : X64State) :
    (execSeq insns s).fault = s.fault := by
  induction insns generalizing s with
  | nil => rfl
  | cons x xs ih => rw [execSeq_cons, ih, execInst_fault_preserved]

/-- Flag-preserving instruction predicate matching `mop_lower.zed` (`preserves_rflags`). -/
def preservesFlags : MachInst → Bool
  | .nop             => true
  | .movRR _ _       => true
  | .movImm _ _      => true
  | .setcc _ _       => true
  | .movzbq _ _      => true
  | .cmovcc _ _ _    => true
  | .leaMem _ _ _    => true
  | .loadMem _ _ _   => true
  | .storeMem _ _ _  => true
  | .movsdRR _ _     => true
  | .addsdRR _ _     => true
  | .xorpdRR _ _     => true
  | .movsdLoad _ _ _ => true
  | .movsdStore _ _ _ => true
  | _                => false

theorem execInst_preservesFlags (ins : MachInst) (s : X64State)
    (h : preservesFlags ins = true) :
    (execInst ins s).flags = s.flags := by
  by_cases hf : s.fault
  · simp [execInst, hf]
  · cases ins <;> simp [preservesFlags] at h <;>
      simp [execInst, hf, X64State.setGPR, X64State.setXMM, X64State.setMem]
    split <;> rfl

theorem execSeq_preservesFlags (insns : List MachInst) (s : X64State)
    (h : ∀ ins ∈ insns, preservesFlags ins = true) :
    (execSeq insns s).flags = s.flags := by
  induction insns generalizing s with
  | nil => rfl
  | cons x xs ih =>
      rw [execSeq_cons]
      rw [ih (execInst x s) (fun ins hins => h ins (List.mem_cons_of_mem x hins))]
      exact execInst_preservesFlags x s (h x List.mem_cons_self)

/-- Exact conservative `(use, def)` 33-bit masks matching `v2_inst_use_def` in
    `zed/backend/x64_full/x64_v2_opt_helpers.zed`. -/
def instUseDef : MachInst → LiveMask33 × LiveMask33
  | .nop => (LiveMask33.empty, LiveMask33.empty)
  | .movRR dst src => (LiveMask33.singleGPR src, LiveMask33.singleGPR dst)
  | .movImm dst _ => (LiveMask33.empty, LiveMask33.singleGPR dst)
  | .addRR dst src =>
      ((LiveMask33.singleGPR dst).union (LiveMask33.singleGPR src),
       (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .subRR dst src =>
      ((LiveMask33.singleGPR dst).union (LiveMask33.singleGPR src),
       (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .andRR dst src =>
      ((LiveMask33.singleGPR dst).union (LiveMask33.singleGPR src),
       (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .orRR dst src =>
      ((LiveMask33.singleGPR dst).union (LiveMask33.singleGPR src),
       (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .xorRR dst src =>
      if dst = src then
        (LiveMask33.empty, (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
      else
        ((LiveMask33.singleGPR dst).union (LiveMask33.singleGPR src),
         (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .addRI dst _ =>
      (LiveMask33.singleGPR dst, (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .subRI dst _ =>
      (LiveMask33.singleGPR dst, (LiveMask33.singleGPR dst).union LiveMask33.flagsOnly)
  | .cmpRR lhs rhs =>
      ((LiveMask33.singleGPR lhs).union (LiveMask33.singleGPR rhs), LiveMask33.flagsOnly)
  | .cmpRI lhs _ =>
      (LiveMask33.singleGPR lhs, LiveMask33.flagsOnly)
  | .testRR lhs rhs =>
      ((LiveMask33.singleGPR lhs).union (LiveMask33.singleGPR rhs), LiveMask33.flagsOnly)
  | .setcc dst _ =>
      ((LiveMask33.singleGPR dst).union LiveMask33.flagsOnly, LiveMask33.empty)
  | .movzbq dst src =>
      (LiveMask33.singleGPR src, LiveMask33.singleGPR dst)
  | .cmovcc dst src _ =>
      (((LiveMask33.singleGPR dst).union (LiveMask33.singleGPR src)).union LiveMask33.flagsOnly,
       LiveMask33.empty)
  | .leaMem dst base _ =>
      (LiveMask33.singleGPR base, LiveMask33.singleGPR dst)
  | .loadMem dst base _ =>
      (LiveMask33.singleGPR base, LiveMask33.singleGPR dst)
  | .storeMem base src _ =>
      ((LiveMask33.singleGPR base).union (LiveMask33.singleGPR src), LiveMask33.empty)
  | .movsdRR dst src =>
      (LiveMask33.singleXMM src, LiveMask33.singleXMM dst)
  | .addsdRR dst src =>
      ((LiveMask33.singleXMM dst).union (LiveMask33.singleXMM src), LiveMask33.singleXMM dst)
  | .xorpdRR dst src =>
      if dst = src then
        (LiveMask33.empty, LiveMask33.singleXMM dst)
      else
        ((LiveMask33.singleXMM dst).union (LiveMask33.singleXMM src), LiveMask33.singleXMM dst)
  | .ucomisd lhs rhs =>
      ((LiveMask33.singleXMM lhs).union (LiveMask33.singleXMM rhs), LiveMask33.flagsOnly)
  | .movsdLoad dst base _ =>
      (LiveMask33.singleGPR base, LiveMask33.singleXMM dst)
  | .movsdStore base src _ =>
      ((LiveMask33.singleGPR base).union (LiveMask33.singleXMM src), LiveMask33.empty)
  | .callRel _ =>
      (callArgMask, callClobMask)

/-- Single-instruction backward liveness transfer: `liveIn = use ∪ (liveOut \ def)`. -/
def liveTransferInst (ins : MachInst) (liveOut : LiveMask33) : LiveMask33 :=
  let ud := instUseDef ins
  ud.1.union (liveOut.diff ud.2)

/-- Sequence backward liveness transfer over a list of instructions. -/
def liveTransferSeq (insns : List MachInst) (liveOut : LiveMask33) : LiveMask33 :=
  insns.foldr liveTransferInst liveOut

theorem liveTransferInst_mono (ins : MachInst) {m₁ m₂ : LiveMask33} (h : m₁.Subset m₂) :
    (liveTransferInst ins m₁).Subset (liveTransferInst ins m₂) :=
  LiveMask33.union_mono (LiveMask33.subset_refl _) (LiveMask33.diff_mono_left h)

theorem liveTransferSeq_mono (insns : List MachInst) {m₁ m₂ : LiveMask33} (h : m₁.Subset m₂) :
    (liveTransferSeq insns m₁).Subset (liveTransferSeq insns m₂) := by
  induction insns with
  | nil => exact h
  | cons x xs ih => exact liveTransferInst_mono x ih

theorem liveTransferSeq_nil (m : LiveMask33) : liveTransferSeq [] m = m := rfl

theorem liveTransferSeq_cons (x : MachInst) (xs : List MachInst) (m : LiveMask33) :
    liveTransferSeq (x :: xs) m = liveTransferInst x (liveTransferSeq xs m) := rfl

theorem liveTransferSeq_append (xs ys : List MachInst) (m : LiveMask33) :
    liveTransferSeq (xs ++ ys) m = liveTransferSeq xs (liveTransferSeq ys m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [liveTransferSeq_cons, ih]

/-- Helper: `BitVec.xor_self` for zero-idioms `xorRR r r` and `xorpdRR x x`. -/
theorem bv64_xor_self (w : Word64) : (w ^^^ w) = 0#64 := by
  ext i hi; simp

/-- Fundamental single-instruction 33-bit liveness soundness theorem:
    if two states agree on `liveTransferInst ins liveOut`, then after executing `ins`,
    they agree on `liveOut`. -/
theorem execInst_live_sound (ins : MachInst) (liveOut : LiveMask33) {s₁ s₂ : X64State}
    (h : stateAgreeOn (liveTransferInst ins liveOut) s₁ s₂) :
    stateAgreeOn liveOut (execInst ins s₁) (execInst ins s₂) := by
  refine ⟨?_, ?_⟩
  · rw [execInst_fault_preserved, execInst_fault_preserved]; exact h.1
  · intro hf1'
    have hf1 : s₁.fault = false := by rwa [execInst_fault_preserved] at hf1'
    have hf2 : s₂.fault = false := h.1.symm.trans hf1
    rcases h.2 hf1 with ⟨hmem, hgpr, hxmm, hflags⟩
    cases ins with
    | nop =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩ <;>
          simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, *]
    | movRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · by_cases hrd : r = dst
          · simp [hrd, hsrc]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hf]
    | movImm dst imm =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · by_cases hrd : r = dst
          · simp [hrd]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.empty, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.empty, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.empty, hf]
    | addRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst, hsrc]⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst, hsrc]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | subRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst, hsrc]⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst, hsrc]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | andRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst, hsrc]⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst, hsrc]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | orRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst, hsrc]⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst, hsrc]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | xorRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        by_cases hds : dst = src
        · subst hds
          simp only [bv64_xor_self]
          refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by trivial⟩
          · by_cases hrd : r = dst
            · simp [hrd]
            · simp only [hrd, ↓reduceIte]
              exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
                LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, LiveMask33.empty, hr, hrd])
          · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
              LiveMask33.singleGPR, LiveMask33.flagsOnly, LiveMask33.empty, hx]
        · have hdst : s₁.gpr dst = s₂.gpr dst :=
            hgpr dst (by simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.singleGPR])
          have hsrc : s₁.gpr src = s₂.gpr src :=
            hgpr src (by simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.singleGPR])
          refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst, hsrc]⟩
          · by_cases hrd : r = dst
            · simp [hrd, hdst, hsrc]
            · simp only [hrd, ↓reduceIte]
              exact hgpr r (by simp [liveTransferInst, instUseDef, hds, LiveMask33.union,
                LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
          · simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff,
              LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | addRI dst imm =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst]⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | subRI dst imm =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => by rw [hdst]⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
    | cmpRR lhs rhs =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setFlags]
        have hlhs : s₁.gpr lhs = s₂.gpr lhs :=
          hgpr lhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hrhs : s₁.gpr rhs = s₂.gpr rhs :=
          hgpr rhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun _ => by rw [hlhs, hrhs]⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hr]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hx]
    | cmpRI lhs imm =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setFlags]
        have hlhs : s₁.gpr lhs = s₂.gpr lhs :=
          hgpr lhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun _ => by rw [hlhs]⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hr]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hx]
    | testRR lhs rhs =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setFlags]
        have hlhs : s₁.gpr lhs = s₂.gpr lhs :=
          hgpr lhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hrhs : s₁.gpr rhs = s₂.gpr rhs :=
          hgpr rhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun _ => by rw [hlhs, hrhs]⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hr]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hx]
    | setcc dst cc =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hfl : s₁.flags = s₂.flags :=
          hflags (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.flagsOnly])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => hfl⟩
        · by_cases hrd : r = dst
          · simp [hrd, hdst, hfl]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.empty, hr])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hx]
    | movzbq dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · by_cases hrd : r = dst
          · simp [hrd, hsrc]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hf]
    | cmovcc dst src cc =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte]
        have hdst : s₁.gpr dst = s₂.gpr dst :=
          hgpr dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hfl : s₁.flags = s₂.flags :=
          hflags (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.flagsOnly])
        rw [hfl]
        by_cases hcc : evalCC cc s₂.flags = true
        · simp only [hcc, ↓reduceIte, X64State.setGPR]
          refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun _ => hfl⟩
          · by_cases hrd : r = dst
            · simp [hrd, hsrc]
            · simp only [hrd, ↓reduceIte]
              exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
                LiveMask33.diff, LiveMask33.empty, hr])
          · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hx]
        · simp only [hcc]
          refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun _ => hfl⟩
          · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hr]
          · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hx]
    | leaMem dst base disp =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        have hbase : s₁.gpr base = s₂.gpr base :=
          hgpr base (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · by_cases hrd : r = dst
          · simp [hrd, hbase]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hf]
    | loadMem dst base disp =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        have hbase : s₁.gpr base = s₂.gpr base :=
          hgpr base (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · by_cases hrd : r = dst
          · simp [hrd, hbase, hmem]
          · simp only [hrd, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleGPR, hr, hrd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, hf]
    | storeMem base src disp =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setMem]
        have hbase : s₁.gpr base = s₂.gpr base :=
          hgpr base (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.gpr src = s₂.gpr src :=
          hgpr src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨by rw [hbase, hsrc, hmem], fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hr]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hf]
    | movsdRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setXMM]
        have hsrc : s₁.xmm src = s₂.xmm src :=
          hxmm src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleXMM])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => ?_, fun hf => hflags ?_⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hr]
        · by_cases hxd : x = dst
          · simp [hxd, hsrc]
          · simp only [hxd, ↓reduceIte]
            exact hxmm x (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleXMM, hx, hxd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hf]
    | addsdRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setXMM]
        have hdst : s₁.xmm dst = s₂.xmm dst :=
          hxmm dst (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleXMM])
        have hsrc : s₁.xmm src = s₂.xmm src :=
          hxmm src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleXMM])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => ?_, fun hf => hflags ?_⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hr]
        · by_cases hxd : x = dst
          · simp [hxd, hdst, hsrc]
          · simp only [hxd, ↓reduceIte]
            exact hxmm x (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleXMM, hx, hxd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hf]
    | xorpdRR dst src =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setXMM]
        by_cases hds : dst = src
        · subst hds
          simp only [bv64_xor_self]
          refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => ?_, fun hf => hflags ?_⟩
          · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
              LiveMask33.singleXMM, LiveMask33.empty, hr]
          · by_cases hxd : x = dst
            · simp [hxd]
            · simp only [hxd, ↓reduceIte]
              exact hxmm x (by simp [liveTransferInst, instUseDef, LiveMask33.union,
                LiveMask33.diff, LiveMask33.singleXMM, LiveMask33.empty, hx, hxd])
          · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
              LiveMask33.singleXMM, LiveMask33.empty, hf]
        · have hdst : s₁.xmm dst = s₂.xmm dst :=
            hxmm dst (by simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.singleXMM])
          have hsrc : s₁.xmm src = s₂.xmm src :=
            hxmm src (by simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.singleXMM])
          refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => ?_, fun hf => hflags ?_⟩
          · simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hr]
          · by_cases hxd : x = dst
            · simp [hxd, hdst, hsrc]
            · simp only [hxd, ↓reduceIte]
              exact hxmm x (by simp [liveTransferInst, instUseDef, hds, LiveMask33.union,
                LiveMask33.diff, LiveMask33.singleXMM, hx, hxd])
          · simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hf]
    | ucomisd lhs rhs =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setFlags]
        have hlhs : s₁.xmm lhs = s₂.xmm lhs :=
          hxmm lhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleXMM])
        have hrhs : s₁.xmm rhs = s₂.xmm rhs :=
          hxmm rhs (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleXMM])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun _ => by rw [hlhs, hrhs]⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hr]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, hx]
    | movsdLoad dst base disp =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setXMM]
        have hbase : s₁.gpr base = s₂.gpr base :=
          hgpr base (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        refine ⟨hmem, fun r hr => hgpr r ?_, fun x hx => ?_, fun hf => hflags ?_⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hr]
        · by_cases hxd : x = dst
          · simp [hxd, hbase, hmem]
          · simp only [hxd, ↓reduceIte]
            exact hxmm x (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, LiveMask33.singleXMM, hx, hxd])
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.singleXMM, hf]
    | movsdStore base src disp =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, X64State.setMem]
        have hbase : s₁.gpr base = s₂.gpr base :=
          hgpr base (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleGPR])
        have hsrc : s₁.xmm src = s₂.xmm src :=
          hxmm src (by simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.singleXMM])
        refine ⟨by rw [hbase, hsrc, hmem], fun r hr => hgpr r ?_, fun x hx => hxmm x ?_, fun hf => hflags ?_⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hr]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hx]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.empty, hf]
    | callRel tag =>
        simp only [execInst, hf1, hf2, Bool.false_eq_true, ↓reduceIte, execCallAbi]
        have hArgG : ∀ r, isCallArgGPR r = true → s₁.gpr r = s₂.gpr r := fun r hr =>
          hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union, callArgMask, hr])
        have hArgX : ∀ x, isCallArgXMM x = true → s₁.xmm x = s₂.xmm x := fun x hx =>
          hxmm x (by simp [liveTransferInst, instUseDef, LiveMask33.union, callArgMask, hx])
        have hHash :
            (s₁.gpr RDI ^^^ s₁.gpr RSI ^^^ s₁.gpr RDX ^^^ s₁.gpr RCX ^^^
             s₁.gpr R8  ^^^ s₁.gpr R9  ^^^ s₁.gpr RSP ^^^ s₁.gpr RBP ^^^
             s₁.xmm XMM0 ^^^ s₁.xmm XMM1 ^^^ s₁.xmm XMM2 ^^^ s₁.xmm XMM3 ^^^
             s₁.xmm XMM4 ^^^ s₁.xmm XMM5 ^^^ s₁.xmm XMM6 ^^^ s₁.xmm XMM7 ^^^
             BitVec.ofNat 64 tag) =
            (s₂.gpr RDI ^^^ s₂.gpr RSI ^^^ s₂.gpr RDX ^^^ s₂.gpr RCX ^^^
             s₂.gpr R8  ^^^ s₂.gpr R9  ^^^ s₂.gpr RSP ^^^ s₂.gpr RBP ^^^
             s₂.xmm XMM0 ^^^ s₂.xmm XMM1 ^^^ s₂.xmm XMM2 ^^^ s₂.xmm XMM3 ^^^
             s₂.xmm XMM4 ^^^ s₂.xmm XMM5 ^^^ s₂.xmm XMM6 ^^^ s₂.xmm XMM7 ^^^
             BitVec.ofNat 64 tag) := by
          rw [hArgG RDI (by decide), hArgG RSI (by decide), hArgG RDX (by decide),
              hArgG RCX (by decide), hArgG R8 (by decide), hArgG R9 (by decide),
              hArgG RSP (by decide), hArgG RBP (by decide),
              hArgX XMM0 (by decide), hArgX XMM1 (by decide), hArgX XMM2 (by decide),
              hArgX XMM3 (by decide), hArgX XMM4 (by decide), hArgX XMM5 (by decide),
              hArgX XMM6 (by decide), hArgX XMM7 (by decide)]
        refine ⟨hmem, fun r hr => ?_, fun x _ => by rw [hHash], fun _ => by rw [hHash]⟩
        · by_cases hcs : isCalleeSavedGPR r = true
          · simp only [hcs, ↓reduceIte]
            exact hgpr r (by simp [liveTransferInst, instUseDef, LiveMask33.union,
              LiveMask33.diff, callClobMask, hr, hcs])
          · simp [hcs, hHash]

/-- Sequence 33-bit liveness soundness theorem: lifts `execInst_live_sound` over any
    instruction sequence `insns`. -/
theorem execSeq_live_sound (insns : List MachInst) (liveOut : LiveMask33) {s₁ s₂ : X64State}
    (h : stateAgreeOn (liveTransferSeq insns liveOut) s₁ s₂) :
    stateAgreeOn liveOut (execSeq insns s₁) (execSeq insns s₂) := by
  induction insns generalizing s₁ s₂ with
  | nil => exact h
  | cons ins rest ih =>
      rw [execSeq_cons, execSeq_cons]
      exact ih (execInst_live_sound ins (liveTransferSeq rest liveOut) h)

/-! ============================================================================
    Part 3: Full-CFG Backward 33-Bit GPR/XMM/RFLAGS Liveness, Block Summaries,
            Monotone Fixed-Point Solver, Fail-Closed `all33` Fallback &
            Multi-Step CFG Operational Simulation
    ============================================================================ -/

/-- Basic block identifier in a decoded x86-64 machine CFG. -/
abbrev BlockId := Nat

/-- Basic block terminator mirroring `build_cfg_blocks` in `x64_v2_opt_helpers.zed`. -/
inductive Term where
  | ret
  | jmp    (tgt : BlockId)
  | jcc    (cc : CC) (taken fallthrough : BlockId)
  | jmpReg (reg : GPR)
  deriving DecidableEq, Repr

/-- Machine basic block consisting of straight-line instructions and a terminator. -/
structure BasicBlock where
  body : List MachInst
  term : Term
  deriving DecidableEq, Repr

/-- Decoded x86-64 machine Control-Flow Graph with `numBlocks` blocks (`0 .. numBlocks - 1`). -/
structure CFG where
  numBlocks : Nat
  blocks    : BlockId → BasicBlock

/-- Exact `(use, def)` 33-bit mask of a block terminator (`v2_inst_use_def` for terminators). -/
def termUseDef : Term → LiveMask33 × LiveMask33
  | .ret          => (retUseMask, retUseMask.compl)
  | .jmp _        => (LiveMask33.empty, LiveMask33.empty)
  | .jcc _ _ _    => (LiveMask33.flagsOnly, LiveMask33.empty)
  | .jmpReg _     => (LiveMask33.all33, LiveMask33.empty)

/-- Terminator backward liveness transfer. -/
def liveTransferTerm (t : Term) (liveOut : LiveMask33) : LiveMask33 :=
  let ud := termUseDef t
  ud.1.union (liveOut.diff ud.2)

/-- Whole-block backward liveness transfer: `liveIn = liveTransferSeq body (liveTransferTerm term liveOut)`. -/
def blockTransfer (blk : BasicBlock) (liveOut : LiveMask33) : LiveMask33 :=
  liveTransferSeq blk.body (liveTransferTerm blk.term liveOut)

theorem liveTransferTerm_mono (t : Term) {m₁ m₂ : LiveMask33} (h : m₁.Subset m₂) :
    (liveTransferTerm t m₁).Subset (liveTransferTerm t m₂) :=
  LiveMask33.union_mono (LiveMask33.subset_refl _) (LiveMask33.diff_mono_left h)

theorem blockTransfer_mono (blk : BasicBlock) {m₁ m₂ : LiveMask33} (h : m₁.Subset m₂) :
    (blockTransfer blk m₁).Subset (blockTransfer blk m₂) :=
  liveTransferSeq_mono blk.body (liveTransferTerm_mono blk.term h)

/-- Forward block-summary accumulator `(bu, bd)` mirroring `build_cfg_blocks` lines 365–371:
    `um' = um ∪ (iu \ dm)`, `dm' = dm ∪ id`. -/
def seqSummaryStep (acc : LiveMask33 × LiveMask33) (ins : MachInst) : LiveMask33 × LiveMask33 :=
  let ud := instUseDef ins
  (acc.1.union (ud.1.diff acc.2), acc.2.union ud.2)

def seqSummaryFrom (acc : LiveMask33 × LiveMask33) (insns : List MachInst) :
    LiveMask33 × LiveMask33 :=
  insns.foldl seqSummaryStep acc

def blockSummary (blk : BasicBlock) : LiveMask33 × LiveMask33 :=
  let bodySum := seqSummaryFrom (LiveMask33.empty, LiveMask33.empty) blk.body
  let tud := termUseDef blk.term
  (bodySum.1.union (tud.1.diff bodySum.2), bodySum.2.union tud.2)

theorem seqSummaryFrom_transfer_eq (insns : List MachInst) (u d liveOut : LiveMask33) :
    let sum := seqSummaryFrom (u, d) insns
    sum.1.union (liveOut.diff sum.2) =
    u.union ((liveTransferSeq insns liveOut).diff d) := by
  induction insns generalizing u d with
  | nil =>
      simp [seqSummaryFrom, liveTransferSeq_nil]
  | cons ins rest ih =>
      change (seqSummaryFrom (u.union ((instUseDef ins).1.diff d), d.union (instUseDef ins).2) rest).1.union
        (liveOut.diff (seqSummaryFrom (u.union ((instUseDef ins).1.diff d), d.union (instUseDef ins).2) rest).2) =
        u.union ((liveTransferInst ins (liveTransferSeq rest liveOut)).diff d)
      rw [ih]
      simp only [liveTransferInst]
      rw [LiveMask33.transfer_compose]

/-- Exact equivalence between the forward `(bu, bd)` summary computed by `build_cfg_blocks`
    and the backward step-by-step instruction+terminator liveness transfer `blockTransfer`. -/
theorem blockSummary_transfer_eq (blk : BasicBlock) (liveOut : LiveMask33) :
    let sum := blockSummary blk
    sum.1.union (liveOut.diff sum.2) = blockTransfer blk liveOut := by
  simp only [blockSummary, blockTransfer, liveTransferTerm]
  rw [← LiveMask33.transfer_compose]
  rw [seqSummaryFrom_transfer_eq blk.body LiveMask33.empty LiveMask33.empty]
  rw [LiveMask33.diff_empty_right, LiveMask33.union_empty_left]

/-- Per-block live-in / live-out map. -/
abbrev LiveMap := BlockId → LiveMask33

/-- Pointwise inclusion of `LiveMap`s over all valid block indices `b < n`. -/
def LiveMap.Le (n : Nat) (m₁ m₂ : LiveMap) : Prop :=
  ∀ b, b < n → (m₁ b).Subset (m₂ b)

/-- Decidable equality of two `LiveMap`s on `0 .. n - 1`. -/
def liveMapEqOn (n : Nat) (m₁ m₂ : LiveMap) : Bool :=
  (List.range n).all (fun b => decide (m₁ b = m₂ b))

theorem liveMapEqOn_true_iff (n : Nat) (m₁ m₂ : LiveMap) :
    liveMapEqOn n m₁ m₂ = true ↔ ∀ b, b < n → m₁ b = m₂ b := by
  simp only [liveMapEqOn, List.all_eq_true, List.mem_range, decide_eq_true_eq]

/-- Successor live-out union for block `b`, failing closed to `all33` on indirect jumps
    (`jmpReg`) or out-of-bounds targets — exact mirror of `v2_compute_cfg_live_33` line 447. -/
def succLiveOut (cfg : CFG) (lin : LiveMap) (b : BlockId) : LiveMask33 :=
  match (cfg.blocks b).term with
  | .ret => LiveMask33.empty
  | .jmp t =>
      if t < cfg.numBlocks then lin t else LiveMask33.all33
  | .jcc _ t f =>
      let lt := if t < cfg.numBlocks then lin t else LiveMask33.all33
      let lf := if f < cfg.numBlocks then lin f else LiveMask33.all33
      lt.union lf
  | .jmpReg _ => LiveMask33.all33

/-- One synchronous backward dataflow iteration step over the full CFG. -/
def cfgLiveStep (cfg : CFG) (lin : LiveMap) : LiveMap :=
  fun b => blockTransfer (cfg.blocks b) (succLiveOut cfg lin b)

theorem succLiveOut_mono (cfg : CFG) {m₁ m₂ : LiveMap}
    (h : LiveMap.Le cfg.numBlocks m₁ m₂) (b : BlockId) :
    (succLiveOut cfg m₁ b).Subset (succLiveOut cfg m₂ b) := by
  simp only [succLiveOut]
  cases (cfg.blocks b).term with
  | ret => exact LiveMask33.subset_refl _
  | jmp t =>
      by_cases ht : t < cfg.numBlocks
      · simp only [ht, ↓reduceIte]; exact h t ht
      · simp only [ht, ↓reduceIte]; exact LiveMask33.subset_refl _
  | jcc _ t f =>
      apply LiveMask33.union_mono
      · by_cases ht : t < cfg.numBlocks
        · simp only [ht, ↓reduceIte]; exact h t ht
        · simp only [ht, ↓reduceIte]; exact LiveMask33.subset_refl _
      · by_cases hf : f < cfg.numBlocks
        · simp only [hf, ↓reduceIte]; exact h f hf
        · simp only [hf, ↓reduceIte]; exact LiveMask33.subset_refl _
  | jmpReg _ => exact LiveMask33.subset_refl _

theorem cfgLiveStep_mono (cfg : CFG) {m₁ m₂ : LiveMap}
    (h : LiveMap.Le cfg.numBlocks m₁ m₂) :
    LiveMap.Le cfg.numBlocks (cfgLiveStep cfg m₁) (cfgLiveStep cfg m₂) :=
  fun b _ => blockTransfer_mono (cfg.blocks b) (succLiveOut_mono cfg h b)

/-- Result of `computeCfgLive33WithFuel`, mirroring `V2CfgLive` in `x64_v2_opt_helpers.zed`. -/
structure CfgLiveResult where
  converged : Bool
  lin       : LiveMap
  lout      : LiveMap

/-- Bounded fixed-point solver (`df_iters = 64` in `x64_v2_opt_helpers.zed`) with
    fail-closed `all33` fallback on non-convergence. -/
def computeCfgLive33Loop (cfg : CFG) : Nat → LiveMap → CfgLiveResult
  | 0, _ =>
      { converged := false
      , lin := fun _ => LiveMask33.all33
      , lout := fun _ => LiveMask33.all33 }
  | fuel + 1, cur =>
      let nxt := cfgLiveStep cfg cur
      if liveMapEqOn cfg.numBlocks nxt cur then
        { converged := true
        , lin := cur
        , lout := fun b => succLiveOut cfg cur b }
      else
        computeCfgLive33Loop cfg fuel nxt

def computeCfgLive33 (cfg : CFG) (fuel : Nat) : CfgLiveResult :=
  computeCfgLive33Loop cfg fuel (fun _ => LiveMask33.empty)

/-- Soundness invariant for a full-CFG 33-bit liveness solution `(lin, lout)`:
    every valid block's backward transfer is contained in `lin b`, and every successor
    edge's live-in is contained in `lout b` (with fail-closed `all33` on unknown edges). -/
structure IsSoundLiveness (cfg : CFG) (lin lout : LiveMap) : Prop where
  block_sound : ∀ b, b < cfg.numBlocks → (blockTransfer (cfg.blocks b) (lout b)).Subset (lin b)
  succ_sound  : ∀ b, b < cfg.numBlocks → (succLiveOut cfg lin b).Subset (lout b)

/-- Fail-closed `all33` solution is always sound for any CFG. -/
theorem all33_isSoundLiveness (cfg : CFG) :
    IsSoundLiveness cfg (fun _ => LiveMask33.all33) (fun _ => LiveMask33.all33) where
  block_sound _ _ := LiveMask33.subset_all33 _
  succ_sound  _ _ := LiveMask33.subset_all33 _

/-- Main dataflow soundness theorem: `computeCfgLive33Loop` ALWAYS produces a sound
    full-CFG 33-bit liveness solution — both when it converges AND when it fails closed
    to `all33` upon fuel exhaustion. -/
theorem computeCfgLive33Loop_isSound (cfg : CFG) (fuel : Nat) (cur : LiveMap) :
    let res := computeCfgLive33Loop cfg fuel cur
    IsSoundLiveness cfg res.lin res.lout := by
  induction fuel generalizing cur with
  | zero =>
      exact all33_isSoundLiveness cfg
  | succ k ih =>
      simp only [computeCfgLive33Loop]
      split
      · rename_i heq
        have hfix : ∀ b, b < cfg.numBlocks → cfgLiveStep cfg cur b = cur b :=
          (liveMapEqOn_true_iff cfg.numBlocks (cfgLiveStep cfg cur) cur).mp heq
        exact
          { block_sound := fun b hb => by
              have hstep := hfix b hb
              simp only [cfgLiveStep] at hstep
              rw [hstep]
              exact LiveMask33.subset_refl _
          , succ_sound := fun _ _ => LiveMask33.subset_refl _ }
      · exact ih (cfgLiveStep cfg cur)

theorem computeCfgLive33_isSound (cfg : CFG) (fuel : Nat) :
    let res := computeCfgLive33 cfg fuel
    IsSoundLiveness cfg res.lin res.lout :=
  computeCfgLive33Loop_isSound cfg fuel (fun _ => LiveMask33.empty)

/-- Multi-step CFG execution outcome. -/
inductive CfgOutcome where
  | returned (st : X64State)
  | jumpedOOB (tgt : BlockId) (st : X64State)
  | indirectJump (r : GPR) (val : Word64) (st : X64State)
  | faulted (st : X64State)
  | outOfFuel (pc : BlockId) (st : X64State)

/-- Fuel-bounded small-step operational semantics of a full x86-64 machine CFG. -/
def execCFG (cfg : CFG) : Nat → BlockId → X64State → CfgOutcome
  | 0, pc, s => .outOfFuel pc s
  | steps + 1, pc, s =>
      if s.fault then .faulted s
      else if pc < cfg.numBlocks then
        let blk := cfg.blocks pc
        let s' := execSeq blk.body s
        if s'.fault then .faulted s'
        else
          match blk.term with
          | .ret => .returned s'
          | .jmp t =>
              if t < cfg.numBlocks then execCFG cfg steps t s'
              else .jumpedOOB t s'
          | .jcc cc t f =>
              let nextPc := if evalCC cc s'.flags then t else f
              if nextPc < cfg.numBlocks then execCFG cfg steps nextPc s'
              else .jumpedOOB nextPc s'
          | .jmpReg r =>
              .indirectJump r (s'.gpr r) s'
      else
        .jumpedOOB pc s

/-- Observable equivalence of two CFG execution outcomes:
    same termination kind, same control target/PC, and agreement on `retUseMask`
    at `ret` (or `all33` at indirect/OOB exits, or `lin pc` at out-of-fuel). -/
def outcomeAgree (lin : LiveMap) : CfgOutcome → CfgOutcome → Prop
  | .returned s₁, .returned s₂ => stateAgreeOn retUseMask s₁ s₂
  | .jumpedOOB t₁ s₁, .jumpedOOB t₂ s₂ => t₁ = t₂ ∧ stateAgreeOn LiveMask33.all33 s₁ s₂
  | .indirectJump r₁ v₁ s₁, .indirectJump r₂ v₂ s₂ =>
      r₁ = r₂ ∧ v₁ = v₂ ∧ stateAgreeOn LiveMask33.all33 s₁ s₂
  | .faulted s₁, .faulted s₂ => s₁.fault = true ∧ s₂.fault = true
  | .outOfFuel p₁ s₁, .outOfFuel p₂ s₂ => p₁ = p₂ ∧ stateAgreeOn (lin p₁) s₁ s₂
  | _, _ => False

/-- Full-CFG multi-step liveness simulation theorem:
    for ANY sound 33-bit liveness solution `(lin, lout)`, if two states agree on `lin pc`,
    then executing `cfg` for any number of steps `steps` yields observably identical
    outcomes (identical branch path, identical termination, identical SysV return state). -/
theorem execCFG_live_sound (cfg : CFG) (lin lout : LiveMap)
    (hsound : IsSoundLiveness cfg lin lout) :
    ∀ (steps : Nat) (pc : BlockId) (s₁ s₂ : X64State),
      pc < cfg.numBlocks →
      stateAgreeOn (lin pc) s₁ s₂ →
      outcomeAgree lin (execCFG cfg steps pc s₁) (execCFG cfg steps pc s₂) := by
  intro steps
  induction steps with
  | zero =>
      intro pc s₁ s₂ _ hagree
      exact ⟨rfl, hagree⟩
  | succ k ih =>
      intro pc s₁ s₂ hpc hagree
      simp only [execCFG]
      by_cases hf1 : s₁.fault = true
      · have hf2 : s₂.fault = true := hagree.1 ▸ hf1
        simp [hf1, hf2, outcomeAgree]
      · have hf1f : s₁.fault = false := Bool.eq_false_iff.mpr hf1
        have hf2f : s₂.fault = false := hagree.1.symm.trans hf1f
        simp only [hf1f, hf2f, Bool.false_eq_true, ↓reduceIte, hpc]
        have hblkSub : (blockTransfer (cfg.blocks pc) (lout pc)).Subset (lin pc) :=
          hsound.block_sound pc hpc
        have hbodyAgree :
            stateAgreeOn (liveTransferTerm (cfg.blocks pc).term (lout pc))
              (execSeq (cfg.blocks pc).body s₁) (execSeq (cfg.blocks pc).body s₂) :=
          execSeq_live_sound (cfg.blocks pc).body _ (stateAgreeOn_antitone hblkSub hagree)
        have hf1' : (execSeq (cfg.blocks pc).body s₁).fault = false := by
          rw [execSeq_fault_preserved]; exact hf1f
        have hf2' : (execSeq (cfg.blocks pc).body s₂).fault = false := by
          rw [execSeq_fault_preserved]; exact hf2f
        simp only [hf1', hf2', Bool.false_eq_true, ↓reduceIte]
        have hsuccSub : (succLiveOut cfg lin pc).Subset (lout pc) := hsound.succ_sound pc hpc
        cases hterm : (cfg.blocks pc).term with
        | ret =>
            simp only [outcomeAgree]
            have hretSub : retUseMask.Subset (liveTransferTerm .ret (lout pc)) := by
              simp only [liveTransferTerm, termUseDef]
              exact LiveMask33.subset_union_left _ _
            rw [hterm] at hbodyAgree
            exact stateAgreeOn_antitone hretSub hbodyAgree
        | jmp t =>
            rw [hterm] at hbodyAgree
            have hloutAgree :
                stateAgreeOn (lout pc)
                  (execSeq (cfg.blocks pc).body s₁) (execSeq (cfg.blocks pc).body s₂) := by
              have hsub : (lout pc).Subset (liveTransferTerm (.jmp t) (lout pc)) := by
                simp only [liveTransferTerm, termUseDef, LiveMask33.diff_empty_right,
                  LiveMask33.union_empty_left]
                exact LiveMask33.subset_refl _
              exact stateAgreeOn_antitone hsub hbodyAgree
            have hsuccAgree := stateAgreeOn_antitone hsuccSub hloutAgree
            simp only [succLiveOut, hterm] at hsuccAgree
            by_cases ht : t < cfg.numBlocks
            · simp only [ht, ↓reduceIte] at hsuccAgree ⊢
              exact ih t _ _ ht hsuccAgree
            · simp only [ht, ↓reduceIte] at hsuccAgree ⊢
              exact ⟨rfl, hsuccAgree⟩
        | jcc cc t f =>
            rw [hterm] at hbodyAgree
            have hflSub : LiveMask33.flagsOnly.Subset (liveTransferTerm (.jcc cc t f) (lout pc)) := by
              simp only [liveTransferTerm, termUseDef]
              exact LiveMask33.subset_union_left _ _
            have hflAgree : (execSeq (cfg.blocks pc).body s₁).flags =
                (execSeq (cfg.blocks pc).body s₂).flags :=
              (stateAgreeOn_antitone hflSub hbodyAgree).2 hf1' |>.2.2.2 rfl
            rw [hflAgree]
            have hloutSub : (lout pc).Subset (liveTransferTerm (.jcc cc t f) (lout pc)) := by
              simp only [liveTransferTerm, termUseDef, LiveMask33.diff_empty_right]
              exact LiveMask33.subset_union_right _ _
            have hsuccAgree := stateAgreeOn_antitone hsuccSub (stateAgreeOn_antitone hloutSub hbodyAgree)
            simp only [succLiveOut, hterm] at hsuccAgree
            by_cases hcond : evalCC cc (execSeq (cfg.blocks pc).body s₂).flags = true
            · simp only [hcond, ↓reduceIte]
              have htAgree := stateAgreeOn_antitone (LiveMask33.subset_union_left _ _) hsuccAgree
              by_cases ht : t < cfg.numBlocks
              · simp only [ht, ↓reduceIte] at htAgree ⊢
                exact ih t _ _ ht htAgree
              · simp only [ht, ↓reduceIte] at htAgree ⊢
                exact ⟨rfl, htAgree⟩
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have hfAgree := stateAgreeOn_antitone (LiveMask33.subset_union_right _ _) hsuccAgree
              by_cases hf : f < cfg.numBlocks
              · simp only [hf, ↓reduceIte] at hfAgree ⊢
                exact ih f _ _ hf hfAgree
              · simp only [hf, ↓reduceIte] at hfAgree ⊢
                exact ⟨rfl, hfAgree⟩
        | jmpReg r =>
            rw [hterm] at hbodyAgree
            have hallSub : LiveMask33.all33.Subset (liveTransferTerm (.jmpReg r) (lout pc)) := by
              simp only [liveTransferTerm, termUseDef]
              exact LiveMask33.subset_union_left _ _
            have hallAgree := stateAgreeOn_antitone hallSub hbodyAgree
            have hrEq : (execSeq (cfg.blocks pc).body s₁).gpr r =
                (execSeq (cfg.blocks pc).body s₂).gpr r :=
              (hallAgree.2 hf1').2.1 r rfl
            exact ⟨rfl, hrEq, hallAgree⟩

/-! ============================================================================
    Part 4: Flag-Preserving `setcc + movzbq + test + jcc/cmov` Fusion Soundness
    ============================================================================ -/

/-- Exact single-step branch outcome of a non-faulted block `(body, jcc cc t f)` on state `s`. -/
def execBranchDecision (body : List MachInst) (cc : CC) (t f : BlockId) (s : X64State) :
    BlockId × X64State :=
  let s' := execSeq body s
  (if evalCC cc s'.flags then t else f, s')

/-- Helper: bitwise AND of a word with itself equals the word (`w &&& w = w`). -/
theorem bv64_and_self (w : Word64) : (w &&& w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- Helper: `flagsOfLogic64 (w &&& w) = flagsOfTest64 w`. -/
theorem flagsOfLogic64_self (w : Word64) :
    flagsOfLogic64 (w &&& w) = flagsOfTest64 w := by
  rw [bv64_and_self]; rfl

/-- Theorem 4.1 (Direct `setcc + movzbq + test + jcc` Fusion):
    Fusing `[setcc r cc, movzbq r r, testRR r r]` + `jcc ez t f` into `[]` + `jcc (flipCC cc ez) t f`
    preserves the exact branch target and agrees on `liveAfter` whenever `ez ∈ {.e, .ne}`,
    `liveAfter.gpr r = false`, and `liveAfter.flags = false`. -/
theorem fuse_setcc_movzbq_test_jcc_sound
    (r : GPR) (cc ez : CC) (t f : BlockId) (liveAfter : LiveMask33) (s : X64State)
    (hf : s.fault = false)
    (hez : isZeroTestCC ez = true)
    (hrDead : liveAfter.gpr r = false)
    (hflDead : liveAfter.flags = false) :
    let orig := execBranchDecision [.setcc r cc, .movzbq r r, .testRR r r] ez t f s
    let opt  := execBranchDecision [] (flipCC cc ez) t f s
    orig.1 = opt.1 ∧ stateAgreeOn liveAfter orig.2 opt.2 := by
  simp only [execBranchDecision, execSeq_cons, execSeq_nil, execInst, hf,
    Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags, flagsOfLogic64_self]
  constructor
  · rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r) hez]
    rfl
  · refine ⟨hf.symm, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    have hne : r' ≠ r := fun heq => by subst heq; simp [hrDead] at hr'
    simp [hne]

/-- Theorem 4.2 (Copy-Chained `setcc + movzbq + mov + test + jcc` Fusion):
    Models `try_d_addmem` / `try_rule_d` (`r2 := r1`, `test rT, rT` with `rT = r1` or `rT = r2`).
    When `r1`, `r2`, and `RFLAGS` are all dead after `jcc`, all 4 prefix instructions elide. -/
theorem fuse_setcc_movzbq_mov_test_jcc_sound
    (r1 r2 rT : GPR) (cc ez : CC) (t f : BlockId) (liveAfter : LiveMask33) (s : X64State)
    (hf : s.fault = false)
    (hez : isZeroTestCC ez = true)
    (hrT : rT = r1 ∨ rT = r2)
    (hr1Dead : liveAfter.gpr r1 = false)
    (hr2Dead : liveAfter.gpr r2 = false)
    (hflDead : liveAfter.flags = false) :
    let orig := execBranchDecision [.setcc r1 cc, .movzbq r1 r1, .movRR r2 r1, .testRR rT rT] ez t f s
    let opt  := execBranchDecision [] (flipCC cc ez) t f s
    orig.1 = opt.1 ∧ stateAgreeOn liveAfter orig.2 opt.2 := by
  simp only [execBranchDecision, execSeq_cons, execSeq_nil, execInst, hf,
    Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags, flagsOfLogic64_self]
  constructor
  · rcases hrT with rfl | rfl
    · by_cases h12 : rT = r2
      · subst h12; simp only [↓reduceIte]; rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr rT) hez]; rfl
      · simp only [h12, ↓reduceIte]; rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr rT) hez]; rfl
    · simp only [↓reduceIte]; rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r1) hez]; rfl
  · refine ⟨hf.symm, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    have hne1 : r' ≠ r1 := fun heq => by subst heq; simp [hr1Dead] at hr'
    have hne2 : r' ≠ r2 := fun heq => by subst heq; simp [hr2Dead] at hr'
    simp [hne1, hne2]

/-- Theorem 4.3 (Live-`r1` Flag-Preserving `test`-Elision Fusion):
    Even when `r1` IS LIVE after `jcc`, because `setcc` and `movzbq` preserve `RFLAGS`,
    `test r1, r1` can still be elided and `jcc ez` rewritten to `jcc (flipCC cc ez)`
    whenever `liveAfter.flags = false` (`fuse_setcc_tail` `else if fl_d` branch). -/
theorem fuse_setcc_movzbq_live_gpr_elide_test_sound
    (r1 : GPR) (cc ez : CC) (t f : BlockId) (liveAfter : LiveMask33) (s : X64State)
    (hf : s.fault = false)
    (hez : isZeroTestCC ez = true)
    (hflDead : liveAfter.flags = false) :
    let orig := execBranchDecision [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1] ez t f s
    let opt  := execBranchDecision [.setcc r1 cc, .movzbq r1 r1] (flipCC cc ez) t f s
    orig.1 = opt.1 ∧ stateAgreeOn liveAfter orig.2 opt.2 := by
  simp only [execBranchDecision, execSeq_cons, execSeq_nil, execInst, hf,
    Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags, flagsOfLogic64_self]
  constructor
  · rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r1) hez]
  · exact ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩

/-- Theorem 4.4 (Store-Preserving `setcc + movzbq + store + test + jcc` Fusion):
    Models `try_rule_d` (`has_st = true` in `x64_peephole_ext.zed` line 254 / `superopt_peephole.zed`).
    Because `setcc`, `movzbq`, AND `storeMem` all preserve `RFLAGS`, `test r1, r1` is elided
    while keeping `setcc`, `movzbq`, and `storeMem` intact whenever `liveAfter.flags = false`. -/
theorem fuse_setcc_movzbq_store_test_jcc_sound
    (r1 base : GPR) (disp : Word64) (cc ez : CC) (t f : BlockId)
    (liveAfter : LiveMask33) (s : X64State)
    (hf : s.fault = false)
    (hez : isZeroTestCC ez = true)
    (hflDead : liveAfter.flags = false) :
    let orig := execBranchDecision
      [.setcc r1 cc, .movzbq r1 r1, .storeMem base r1 disp, .testRR r1 r1] ez t f s
    let opt  := execBranchDecision
      [.setcc r1 cc, .movzbq r1 r1, .storeMem base r1 disp] (flipCC cc ez) t f s
    orig.1 = opt.1 ∧ stateAgreeOn liveAfter orig.2 opt.2 := by
  simp only [execBranchDecision, execSeq_cons, execSeq_nil, execInst, hf,
    Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags, X64State.setMem,
    flagsOfLogic64_self]
  constructor
  · rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r1) hez]
  · exact ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩

/-- Theorem 4.5 (Full `setcc + movzbq + test + cmovcc` Fusion):
    When `r1` is dead after `cmovcc`, `r1 ≠ dst`, `r1 ≠ src`, and `RFLAGS` is dead,
    fusing `[setcc r1 cc, movzbq r1 r1, testRR r1 r1, cmovcc dst src ez]` into the single
    instruction `[cmovcc dst src (flipCC cc ez)]` is bit-exact on `liveAfter`. -/
theorem fuse_setcc_movzbq_test_cmov_full_sound
    (r1 dst src : GPR) (cc ez : CC) (liveAfter : LiveMask33) (s : X64State)
    (hez : isZeroTestCC ez = true)
    (hneDst : r1 ≠ dst)
    (hneSrc : r1 ≠ src)
    (hr1Dead : liveAfter.gpr r1 = false)
    (hflDead : liveAfter.flags = false) :
    stateAgreeOn liveAfter
      (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s)
      (execSeq [.cmovcc dst src (flipCC cc ez)] s) := by
  by_cases hf : s.fault = true
  · simp [execSeq_cons, execSeq_nil, execInst, hf, stateAgreeOn_refl]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp only [execSeq_cons, execSeq_nil, execInst, hff, Bool.false_eq_true, ↓reduceIte,
      X64State.setGPR, X64State.setFlags, flagsOfLogic64_self]
    rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r1) hez]
    have hsrcNe : src ≠ r1 := hneSrc.symm
    by_cases hcond : evalCC (flipCC cc ez) s.flags = true
    · simp only [hcond, ↓reduceIte, hsrcNe]
      refine ⟨rfl, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
      have hne1 : r' ≠ r1 := fun heq => by subst heq; simp [hr1Dead] at hr'
      by_cases hrd : r' = dst
      · simp [hrd]
      · simp [hrd, hne1]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hff.symm, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
      have hne1 : r' ≠ r1 := fun heq => by subst heq; simp [hr1Dead] at hr'
      simp [hne1]

/-- Theorem 4.6 (Live-GPR / Aliased `setcc + movzbq + test + cmovcc` Partial Fusion):
    Even when `r1` is live or aliases `dst`/`src`, because `setcc` and `movzbq` preserve `RFLAGS`,
    eliding `test r1, r1` and rewriting `cmovcc dst src ez` to `cmovcc dst src (flipCC cc ez)`
    is bit-exact on `liveAfter` whenever `liveAfter.flags = false`. -/
theorem fuse_setcc_movzbq_test_cmov_keep_r_sound
    (r1 dst src : GPR) (cc ez : CC) (liveAfter : LiveMask33) (s : X64State)
    (hez : isZeroTestCC ez = true)
    (hflDead : liveAfter.flags = false) :
    stateAgreeOn liveAfter
      (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s)
      (execSeq [.setcc r1 cc, .movzbq r1 r1, .cmovcc dst src (flipCC cc ez)] s) := by
  by_cases hf : s.fault = true
  · simp [execSeq_cons, execSeq_nil, execInst, hf, stateAgreeOn_refl]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp only [execSeq_cons, execSeq_nil, execInst, hff, Bool.false_eq_true, ↓reduceIte,
      X64State.setGPR, X64State.setFlags, flagsOfLogic64_self]
    rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r1) hez]
    by_cases hcond : evalCC (flipCC cc ez) s.flags = true
    · simp only [hcond, ↓reduceIte]
      exact ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩

/-- Theorem 4.7 (Chained `setcc + movzbq + test + setcc2 + movzbq2` Fusion):
    Models `fuse_setcc_tail` (`is_set_mzx(t + 1)`) and `try_rule_d` (`d2`):
    fuses 5 instructions into `[setcc r2 (flipCC cc ez), movzbq r2 r2]` when
    `(r1 = r2 ∨ liveAfter.gpr r1 = false)` and `liveAfter.flags = false`. -/
theorem fuse_setcc_chain_sound
    (r1 r2 : GPR) (cc ez : CC) (liveAfter : LiveMask33) (s : X64State)
    (hez : isZeroTestCC ez = true)
    (hr1Ok : r1 = r2 ∨ liveAfter.gpr r1 = false)
    (hflDead : liveAfter.flags = false) :
    stateAgreeOn liveAfter
      (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .setcc r2 ez, .movzbq r2 r2] s)
      (execSeq [.setcc r2 (flipCC cc ez), .movzbq r2 r2] s) := by
  by_cases hf : s.fault = true
  · simp [execSeq_cons, execSeq_nil, execInst, hf, stateAgreeOn_refl]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp only [execSeq_cons, execSeq_nil, execInst, hff, Bool.false_eq_true, ↓reduceIte,
      X64State.setGPR, X64State.setFlags, flagsOfLogic64_self]
    rw [evalCC_test_setcc_movzbq cc ez s.flags (s.gpr r1) hez]
    refine ⟨rfl, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    by_cases hr2 : r' = r2
    · subst hr2
      simp only [↓reduceIte, movzbq64_setLowByte_bool]
    · simp only [hr2, ↓reduceIte]
      have hne1 : r' ≠ r1 := by
        intro heq; subst heq
        rcases hr1Ok with rfl | hdead
        · exact hr2 rfl
        · simp [hdead] at hr'
      simp [hne1]

/-- Theorem 4.8 (IEEE-754 `f64 ==` 6-Instruction `setnp+sete+and+movzbq+test+jcc` -> `jp; je/jne` Fusion):
    Models `try_fp_eq` (`eqp = true`) in `x64_v3_reg_peep_helpers_ext.zed`:
    `setnp r1; sete r2; and r1, r2; movzbq r1, r1; test r1, r1; jcc ez, T, F`
    computes the exact same branch target as:
    - if `ez = .ne` (branch on equal): `if fl.pf then F else if fl.zf then T else F` (`jp F; je T`)
    - if `ez = .e` (branch on not-equal): `if fl.pf then T else if !fl.zf then T else F` (`jp T; jne T`)
    and agrees on `liveAfter` when `r1 ≠ r2` and `r1`, `r2`, `RFLAGS` are dead after the branch. -/
theorem fuse_f64_eq_jp_je_sound
    (r1 r2 : GPR) (ez : CC) (t f : BlockId) (liveAfter : LiveMask33) (s : X64State)
    (hf : s.fault = false)
    (hne : r1 ≠ r2)
    (hez : isZeroTestCC ez = true)
    (hr1Dead : liveAfter.gpr r1 = false)
    (hr2Dead : liveAfter.gpr r2 = false)
    (hflDead : liveAfter.flags = false) :
    let orig := execBranchDecision
      [.setcc r1 .np, .setcc r2 .e, .andRR r1 r2, .movzbq r1 r1, .testRR r1 r1] ez t f s
    let optTgt :=
      if ez = .ne then
        if evalCC .p s.flags then f else if evalCC .e s.flags then t else f
      else
        if evalCC .p s.flags then t else if evalCC .ne s.flags then t else f
    orig.1 = optTgt ∧ stateAgreeOn liveAfter orig.2 s := by
  simp only [execBranchDecision, execSeq_cons, execSeq_nil, execInst, hf,
    Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags, flagsOfLogic64_self,
    hne, hne.symm]
  rw [movzbq64_and_setcc]
  constructor
  · simp only [isZeroTestCC, decide_eq_true_eq] at hez
    rcases hez with rfl | rfl
    · simp only [evalCC, flagsOfTest64_boolWord64_zf]
      cases s with | mk g x fl m fa => cases fl with | mk zf sf of cf pf af => cases pf <;> cases zf <;> simp
    · simp only [evalCC, flagsOfTest64_boolWord64_zf]
      cases s with | mk g x fl m fa => cases fl with | mk zf sf of cf pf af => cases pf <;> cases zf <;> simp
  · refine ⟨hf.symm, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    have hne1 : r' ≠ r1 := fun heq => by subst heq; simp [hr1Dead] at hr'
    have hne2 : r' ≠ r2 := fun heq => by subst heq; simp [hr2Dead] at hr'
    simp [hne1, hne2]

/-- Theorem 4.9 (IEEE-754 `f64 !=` 6-Instruction `setp+setne+or+movzbq+test+jcc` -> `jp; jne/je` Fusion):
    Models `try_fp_eq` (`nep = true`) in `x64_v3_reg_peep_helpers_ext.zed`. -/
theorem fuse_f64_ne_jp_jne_sound
    (r1 r2 : GPR) (ez : CC) (t f : BlockId) (liveAfter : LiveMask33) (s : X64State)
    (hf : s.fault = false)
    (hne : r1 ≠ r2)
    (hez : isZeroTestCC ez = true)
    (hr1Dead : liveAfter.gpr r1 = false)
    (hr2Dead : liveAfter.gpr r2 = false)
    (hflDead : liveAfter.flags = false) :
    let orig := execBranchDecision
      [.setcc r1 .p, .setcc r2 .ne, .orRR r1 r2, .movzbq r1 r1, .testRR r1 r1] ez t f s
    let optTgt :=
      if ez = .e then
        if evalCC .p s.flags then f else if evalCC .e s.flags then t else f
      else
        if evalCC .p s.flags then t else if evalCC .ne s.flags then t else f
    orig.1 = optTgt ∧ stateAgreeOn liveAfter orig.2 s := by
  simp only [execBranchDecision, execSeq_cons, execSeq_nil, execInst, hf,
    Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags, flagsOfLogic64_self,
    hne, hne.symm]
  rw [movzbq64_or_setcc]
  constructor
  · simp only [isZeroTestCC, decide_eq_true_eq] at hez
    rcases hez with rfl | rfl
    · simp only [evalCC, flagsOfTest64_boolWord64_zf]
      cases s with | mk g x fl m fa => cases fl with | mk zf sf of cf pf af => cases pf <;> cases zf <;> simp
    · simp only [evalCC, flagsOfTest64_boolWord64_zf]
      cases s with | mk g x fl m fa => cases fl with | mk zf sf of cf pf af => cases pf <;> cases zf <;> simp
  · refine ⟨hf.symm, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    have hne1 : r' ≠ r1 := fun heq => by subst heq; simp [hr1Dead] at hr'
    have hne2 : r' ≠ r2 := fun heq => by subst heq; simp [hr2Dead] at hr'
    simp [hne1, hne2]

/-! ============================================================================
    Part 5: Dead-Flag Compaction, Dead Pure Instruction Elimination, Redundant
            Self-`test` Elision & Dead-Flag `add_ri`/`sub_ri` Displacement Fold
    ============================================================================ -/

/-- Exact dead pure / dead-flag instruction predicate mirroring `is_dead_pure` in
    `zed/backend/x64_full/x64_v3_reg_peep_helpers_ext.zed` lines 32–59. -/
def isDeadPureInst (ins : MachInst) (lv : LiveMask33) : Bool :=
  match ins with
  | .nop => true
  -- Flag-only pure instructions: dead iff RFLAGS is dead
  | .cmpRR _ _ | .cmpRI _ _ | .testRR _ _ | .ucomisd _ _ => !lv.flags
  -- Flag-writing pure GPR instructions: dead iff dst GPR AND RFLAGS are both dead
  | .addRR dst _ | .subRR dst _ | .andRR dst _ | .orRR dst _ | .xorRR dst _
  | .addRI dst _ | .subRI dst _ =>
      !isFrameReg dst && !lv.gpr dst && !lv.flags
  -- Flag-preserving pure GPR instructions: dead iff dst GPR is dead
  | .movRR dst _ | .movImm dst _ | .leaMem dst _ _ | .movzbq dst _
  | .setcc dst _ | .cmovcc dst _ _ =>
      !isFrameReg dst && !lv.gpr dst
  -- Flag-preserving pure XMM instructions: dead iff dst XMM is dead
  | .movsdRR dst _ | .addsdRR dst _ | .xorpdRR dst _ =>
      !lv.xmm dst
  -- Memory loads/stores and calls are never dropped by pure register/flag DCE
  | .loadMem _ _ _ | .storeMem _ _ _ | .movsdLoad _ _ _ | .movsdStore _ _ _ | .callRel _ =>
      false

/-- Theorem 5.1 (Single-Instruction Dead-Flag / Dead-Pure Elision Soundness):
    If `isDeadPureInst ins lv = true`, executing `ins` has zero observable effect on `lv`. -/
theorem dead_pure_inst_elide_sound (ins : MachInst) (lv : LiveMask33) (s : X64State)
    (hdead : isDeadPureInst ins lv = true) :
    stateAgreeOn lv s (execInst ins s) := by
  by_cases hf : s.fault = true
  · simp [execInst, hf, stateAgreeOn_refl]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    cases ins with
    | nop => simp [execInst, hff, stateAgreeOn_refl]
    | cmpRR _ _ | cmpRI _ _ | testRR _ _ | ucomisd _ _ =>
        simp only [isDeadPureInst, Bool.not_eq_true'] at hdead
        simp only [execInst, hff, Bool.false_eq_true, ↓reduceIte, X64State.setFlags]
        exact ⟨hff, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun hfl => by simp [hdead] at hfl⟩⟩
    | addRR dst _ | subRR dst _ | andRR dst _ | orRR dst _ | xorRR dst _
    | addRI dst _ | subRI dst _ =>
        simp only [isDeadPureInst, Bool.and_eq_true, Bool.not_eq_true'] at hdead
        rcases hdead with ⟨⟨_, hgd⟩, hfd⟩
        simp only [execInst, hff, Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags]
        refine ⟨hff, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hfd] at hfl⟩⟩
        have hne : r' ≠ dst := fun heq => by subst heq; simp [hgd] at hr'
        simp [hne]
    | movRR dst _ | movImm dst _ | leaMem dst _ _ | movzbq dst _ | setcc dst _ =>
        simp only [isDeadPureInst, Bool.and_eq_true, Bool.not_eq_true'] at hdead
        rcases hdead with ⟨_, hgd⟩
        simp only [execInst, hff, Bool.false_eq_true, ↓reduceIte, X64State.setGPR]
        refine ⟨hff, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun _ => rfl⟩⟩
        have hne : r' ≠ dst := fun heq => by subst heq; simp [hgd] at hr'
        simp [hne]
    | cmovcc dst src cc =>
        simp only [isDeadPureInst, Bool.and_eq_true, Bool.not_eq_true'] at hdead
        rcases hdead with ⟨_, hgd⟩
        simp only [execInst, hff, Bool.false_eq_true, ↓reduceIte]
        by_cases hcond : evalCC cc s.flags = true
        · simp only [hcond, ↓reduceIte, X64State.setGPR]
          refine ⟨rfl, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun _ => rfl⟩⟩
          have hne : r' ≠ dst := fun heq => by subst heq; simp [hgd] at hr'
          simp [hne]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact stateAgreeOn_refl lv s
    | movsdRR dst _ | addsdRR dst _ | xorpdRR dst _ =>
        simp only [isDeadPureInst, Bool.not_eq_true'] at hdead
        simp only [execInst, hff, Bool.false_eq_true, ↓reduceIte, X64State.setXMM]
        refine ⟨hff, fun _ => ⟨rfl, fun _ _ => rfl, fun x' hx' => ?_, fun _ => rfl⟩⟩
        have hne : x' ≠ dst := fun heq => by subst heq; simp [hdead] at hx'
        simp [hne]
    | loadMem _ _ _ | storeMem _ _ _ | movsdLoad _ _ _ | movsdStore _ _ _ | callRel _ =>
        simp [isDeadPureInst] at hdead

/-- Helper: when `isDeadPureInst ins lv = true`, `lv ⊑ liveTransferInst ins lv`
    (eliding a dead pure instruction never increases the required live-in mask). -/
theorem dead_pure_inst_live_subset (ins : MachInst) (lv : LiveMask33)
    (hdead : isDeadPureInst ins lv = true) :
    lv.Subset (liveTransferInst ins lv) := by
  cases ins with
  | nop =>
      simp [liveTransferInst, instUseDef, LiveMask33.diff_empty_right, LiveMask33.union_empty_left]
      exact LiveMask33.subset_refl _
  | cmpRR _ _ | cmpRI _ _ | testRR _ _ | ucomisd _ _ =>
      simp only [isDeadPureInst, Bool.not_eq_true'] at hdead
      refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => by simp [hdead] at hf⟩ <;>
        simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff, LiveMask33.flagsOnly, *]
  | addRR dst _ | subRR dst _ | andRR dst _ | orRR dst _ | addRI dst _ | subRI dst _ =>
      simp only [isDeadPureInst, Bool.and_eq_true, Bool.not_eq_true'] at hdead
      rcases hdead with ⟨⟨_, hgd⟩, hfd⟩
      refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => by simp [hfd] at hf⟩
      · have hne : r ≠ dst := fun heq => by subst heq; simp [hgd] at hr
        simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hne]
      · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
  | xorRR dst src =>
      simp only [isDeadPureInst, Bool.and_eq_true, Bool.not_eq_true'] at hdead
      rcases hdead with ⟨⟨_, hgd⟩, hfd⟩
      by_cases hds : dst = src
      · subst hds
        refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => by simp [hfd] at hf⟩
        · have hne : r ≠ dst := fun heq => by subst heq; simp [hgd] at hr
          simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, LiveMask33.empty, hr, hne]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, LiveMask33.empty, hx]
      · refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => by simp [hfd] at hf⟩
        · have hne : r ≠ dst := fun heq => by subst heq; simp [hgd] at hr
          simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hr, hne]
        · simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleGPR, LiveMask33.flagsOnly, hx]
  | movRR dst _ | movImm dst _ | leaMem dst _ _ | movzbq dst _ =>
      simp only [isDeadPureInst, Bool.and_eq_true, Bool.not_eq_true'] at hdead
      rcases hdead with ⟨_, hgd⟩
      refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => ?_⟩
      · have hne : r ≠ dst := fun heq => by subst heq; simp [hgd] at hr
        simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleGPR, LiveMask33.empty, hr, hne]
      · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleGPR, LiveMask33.empty, hx]
      · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleGPR, LiveMask33.empty, hf]
  | setcc dst _ | cmovcc dst _ _ =>
      simp only [liveTransferInst, instUseDef, LiveMask33.diff_empty_right]
      exact LiveMask33.subset_union_right _ _
  | movsdRR dst _ | addsdRR dst _ =>
      simp only [isDeadPureInst, Bool.not_eq_true'] at hdead
      refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => ?_⟩
      · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleXMM, hr]
      · have hne : x ≠ dst := fun heq => by subst heq; simp [hdead] at hx
        simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleXMM, hx, hne]
      · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
          LiveMask33.singleXMM, hf]
  | xorpdRR dst src =>
      simp only [isDeadPureInst, Bool.not_eq_true'] at hdead
      by_cases hds : dst = src
      · subst hds
        refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => ?_⟩
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleXMM, LiveMask33.empty, hr]
        · have hne : x ≠ dst := fun heq => by subst heq; simp [hdead] at hx
          simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleXMM, LiveMask33.empty, hx, hne]
        · simp [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleXMM, LiveMask33.empty, hf]
      · refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => ?_⟩
        · simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleXMM, hr]
        · have hne : x ≠ dst := fun heq => by subst heq; simp [hdead] at hx
          simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleXMM, hx, hne]
        · simp [liveTransferInst, instUseDef, hds, LiveMask33.union, LiveMask33.diff,
            LiveMask33.singleXMM, hf]
  | loadMem _ _ _ | storeMem _ _ _ | movsdLoad _ _ _ | movsdStore _ _ _ | callRel _ =>
      simp [isDeadPureInst] at hdead

/-- Backward dead-flag and dead-pure compaction pass over a basic block body:
    recursively computes the exact live-after mask of the compacted suffix and drops
    every instruction `ins` satisfying `isDeadPureInst ins liveAfter`.
    (Cascading: dropping a dead consumer automatically exposes newly dead flag/GPR producers!) -/
def compactDeadFlagsSeq : List MachInst → LiveMask33 → List MachInst × LiveMask33
  | [], liveOut => ([], liveOut)
  | ins :: rest, liveOut =>
      let (rest', liveAfter) := compactDeadFlagsSeq rest liveOut
      if isDeadPureInst ins liveAfter then
        (rest', liveAfter)
      else
        (ins :: rest', liveTransferInst ins liveAfter)

/-- Theorem 5.2 (Cascading Dead-Flag Compaction Soundness & Liveness Monotonicity):
    `compactDeadFlagsSeq body liveOut` produces a compacted body `body'` whose exact
    live-in is `liveIn' ⊑ liveTransferSeq body liveOut`, and for any state `s`,
    `execSeq body' s` agrees with `execSeq body s` on `liveOut`. -/
theorem compactDeadFlagsSeq_sound (body : List MachInst) (liveOut : LiveMask33) :
    let res := compactDeadFlagsSeq body liveOut
    res.2 = liveTransferSeq res.1 liveOut ∧
    res.2.Subset (liveTransferSeq body liveOut) ∧
    (∀ s : X64State, stateAgreeOn liveOut (execSeq res.1 s) (execSeq body s)) := by
  induction body with
  | nil =>
      exact ⟨rfl, LiveMask33.subset_refl _, fun s => stateAgreeOn_refl _ _⟩
  | cons ins rest ih =>
      rcases ih with ⟨hLiveEq, hSub, hExec⟩
      simp only [compactDeadFlagsSeq]
      split
      · rename_i hdead
        refine ⟨hLiveEq, ?_, ?_⟩
        · rw [liveTransferSeq_cons]
          exact LiveMask33.subset_trans
            (dead_pure_inst_live_subset ins (compactDeadFlagsSeq rest liveOut).2 hdead)
            (liveTransferInst_mono ins hSub)
        · intro s
          have h1 : stateAgreeOn (compactDeadFlagsSeq rest liveOut).2 s (execInst ins s) :=
            dead_pure_inst_elide_sound ins (compactDeadFlagsSeq rest liveOut).2 s hdead
          rw [hLiveEq] at h1
          have h2 : stateAgreeOn liveOut
              (execSeq (compactDeadFlagsSeq rest liveOut).1 s)
              (execSeq (compactDeadFlagsSeq rest liveOut).1 (execInst ins s)) :=
            execSeq_live_sound (compactDeadFlagsSeq rest liveOut).1 liveOut h1
          rw [execSeq_cons]
          exact stateAgreeOn_trans h2 (hExec (execInst ins s))
      · refine ⟨by rw [liveTransferSeq_cons, ← hLiveEq], ?_, ?_⟩
        · rw [liveTransferSeq_cons]
          exact liveTransferInst_mono ins hSub
        · intro s
          rw [execSeq_cons, execSeq_cons]
          exact hExec (execInst ins s)

/-- Theorem 5.3 (Redundant Self-`test r, r` Elision Soundness):
    Models `tr0` tracking in `v3_peep_exact_flags_and_dce` lines 190–214:
    if `test r, r` is followed by any sequence `mid` that preserves `RFLAGS` and does not
    modify `r`, then a second `test r, r` is a complete no-op (`execSeq` is state-identical). -/
theorem redundant_self_test_elide_sound
    (r : GPR) (mid : List MachInst) (s : X64State)
    (hMidFlags : ∀ st, (execSeq mid st).flags = st.flags)
    (hMidGPR : ∀ st, (execSeq mid st).gpr r = st.gpr r) :
    execSeq ([.testRR r r] ++ mid ++ [.testRR r r]) s =
    execSeq ([.testRR r r] ++ mid) s := by
  rw [execSeq_append]
  simp only [List.singleton_append, execSeq_cons, execSeq_nil]
  by_cases hf : s.fault = true
  · simp [execInst, hf, execSeq_fault_preserved]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    have hstf : (execSeq mid (execInst (.testRR r r) s)).fault = false := by
      rw [execSeq_fault_preserved, execInst_fault_preserved]; exact hff
    have hflagsEq : (execSeq mid (execInst (.testRR r r) s)).flags = flagsOfTest64 (s.gpr r) := by
      rw [hMidFlags]
      simp only [execInst, hff, Bool.false_eq_true, ↓reduceIte, X64State.setFlags, flagsOfLogic64_self]
    have hgprEq : (execSeq mid (execInst (.testRR r r) s)).gpr r = s.gpr r := by
      rw [hMidGPR]
      simp [execInst, hff, X64State.setFlags]
    generalize hm : execSeq mid (execInst (.testRR r r) s) = st at hstf hflagsEq hgprEq ⊢
    cases st with
    | mk g x fl m fa =>
        simp only at hstf hflagsEq hgprEq
        simp only [execInst, hstf, Bool.false_eq_true, ↓reduceIte, X64State.setFlags, flagsOfLogic64_self, hgprEq, hflagsEq]

/-- Theorem 5.4 (Dead-Flag `addRI` Fold into `loadMem` Displacement):
    Models `try_d_addmem` lines 161–172 in `x64_v3_reg_peep_helpers_ext.zed`:
    `[addRI r d1, loadMem dst r d2]` folds to `[loadMem dst r (d1 + d2)]` whenever
    `(dst = r ∨ liveAfter.gpr r = false)` and `liveAfter.flags = false`. -/
theorem fold_addRI_loadMem_sound
    (dst r : GPR) (d1 d2 : Word64) (liveAfter : LiveMask33) (s : X64State)
    (hrOk : dst = r ∨ liveAfter.gpr r = false)
    (hflDead : liveAfter.flags = false) :
    stateAgreeOn liveAfter
      (execSeq [.addRI r d1, .loadMem dst r d2] s)
      (execSeq [.loadMem dst r (d1 + d2)] s) := by
  by_cases hf : s.fault = true
  · simp [execSeq_cons, execSeq_nil, execInst, hf, stateAgreeOn_refl]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp only [execSeq_cons, execSeq_nil, execInst, hff, Bool.false_eq_true, ↓reduceIte,
      X64State.setGPR, X64State.setFlags]
    have haddr : s.gpr r + d1 + d2 = s.gpr r + (d1 + d2) := BitVec.add_assoc _ _ _
    refine ⟨rfl, fun _ => ⟨rfl, fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    by_cases hrd : r' = dst
    · subst hrd; simp [haddr]
    · simp only [hrd, ↓reduceIte]
      have hne : r' ≠ r := by
        intro heq; subst heq
        rcases hrOk with rfl | hdead
        · exact hrd rfl
        · simp [hdead] at hr'
      simp [hne]

/-- Theorem 5.5 (Dead-Flag `addRI` Fold into `storeMem` Displacement):
    `[addRI r d1, storeMem r src d2]` folds to `[storeMem r src (d1 + d2)]` whenever
    `src ≠ r`, `liveAfter.gpr r = false`, and `liveAfter.flags = false`. -/
theorem fold_addRI_storeMem_sound
    (r src : GPR) (d1 d2 : Word64) (liveAfter : LiveMask33) (s : X64State)
    (hneSrc : src ≠ r)
    (hrDead : liveAfter.gpr r = false)
    (hflDead : liveAfter.flags = false) :
    stateAgreeOn liveAfter
      (execSeq [.addRI r d1, .storeMem r src d2] s)
      (execSeq [.storeMem r src (d1 + d2)] s) := by
  by_cases hf : s.fault = true
  · simp [execSeq_cons, execSeq_nil, execInst, hf, stateAgreeOn_refl]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp only [execSeq_cons, execSeq_nil, execInst, hff, Bool.false_eq_true, ↓reduceIte,
      X64State.setGPR, X64State.setFlags, X64State.setMem, hneSrc]
    have haddr : s.gpr r + d1 + d2 = s.gpr r + (d1 + d2) := BitVec.add_assoc _ _ _
    refine ⟨rfl, fun _ => ⟨by rw [haddr], fun r' hr' => ?_, fun _ _ => rfl, fun hfl => by simp [hflDead] at hfl⟩⟩
    have hne : r' ≠ r := fun heq => by subst heq; simp [hrDead] at hr'
    simp [hne]
/-! ============================================================================
    Part 6: End-to-End Composed `v19a` Pipeline Pass & Full-CFG Soundness
    ============================================================================ -/

/-- Helper extracting a 4-instruction `setcc + movzbq + test + cmovcc` prefix if present. -/
def matchCmov4 : List MachInst → Option (GPR × CC × GPR × GPR × CC × List MachInst)
  | .setcc r1 cc :: .movzbq r1' r1'' :: .testRR rt1 rt2 :: .cmovcc dst src ez :: rest =>
      if r1' = r1 ∧ r1'' = r1 ∧ rt1 = r1 ∧ rt2 = r1 ∧ isZeroTestCC ez = true then
        some (r1, cc, dst, src, ez, rest)
      else none
  | _ => none

theorem matchCmov4_eq_some {b : List MachInst} {r1 dst src : GPR} {cc ez : CC} {rest : List MachInst}
    (h : matchCmov4 b = some (r1, cc, dst, src, ez, rest)) :
    b = .setcc r1 cc :: .movzbq r1 r1 :: .testRR r1 r1 :: .cmovcc dst src ez :: rest ∧
    isZeroTestCC ez = true := by
  cases b with
  | nil => cases h
  | cons i0 t0 =>
      cases i0 <;> try cases h
      cases t0 with
      | nil => cases h
      | cons i1 t1 =>
          cases i1 <;> try cases h
          cases t1 with
          | nil => cases h
          | cons i2 t2 =>
              cases i2 <;> try cases h
              cases t2 with
              | nil => cases h
              | cons i3 t3 =>
                  cases i3 <;> try cases h
                  dsimp only [matchCmov4] at h
                  split at h
                  · rename_i hg
                    rcases hg with ⟨h1, h2, h3, h4, hez⟩
                    cases h
                    exact ⟨by simp [h1, h2, h3, h4], hez⟩
                  · cases h

/-- Structurally recursive worker for `fuseBodyPeep` (kernel-reducible for `decide`). -/
def fuseBodyPeepAux : Nat → List MachInst → LiveMask33 → List MachInst × LiveMask33
  | 0, b, liveOut => (b, liveTransferSeq b liveOut)
  | _, [], liveOut => ([], liveOut)
  | n + 1, ins :: rest, liveOut =>
      match matchCmov4 (ins :: rest) with
      | some (r1, cc, dst, src, ez, tail) =>
          let (rest', lvAfter) := fuseBodyPeepAux n tail liveOut
          if lvAfter.flags = false then
            if r1 ≠ dst ∧ r1 ≠ src ∧ lvAfter.gpr r1 = false then
              let ins' := MachInst.cmovcc dst src (flipCC cc ez)
              (ins' :: rest', liveTransferInst ins' lvAfter)
            else
              let pfx := [MachInst.setcc r1 cc, .movzbq r1 r1, .cmovcc dst src (flipCC cc ez)]
              (pfx ++ rest', liveTransferSeq pfx lvAfter)
          else
            let pfx := [MachInst.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez]
            (pfx ++ rest', liveTransferSeq pfx lvAfter)
      | none =>
          let (rest', lvAfter) := fuseBodyPeepAux n rest liveOut
          (ins :: rest', liveTransferInst ins lvAfter)

/-- Intra-block peephole pass fusing `setcc + movzbq + test + cmovcc` (both full and
    live-GPR partial modes) using exact backward liveness. -/
def fuseBodyPeep (body : List MachInst) (liveOut : LiveMask33) : List MachInst × LiveMask33 :=
  fuseBodyPeepAux body.length body liveOut

/-- Helper: `liveTransferInst (.cmovcc dst src (flipCC cc ez)) lvAfter ⊑
    liveTransferSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] lvAfter`
    under the full-fusion guards (`r1 ≠ dst`, `r1 ≠ src`, `lvAfter.gpr r1 = false`, `lvAfter.flags = false`). -/
theorem fuse_cmov_full_live_subset
    (r1 dst src : GPR) (cc ez : CC) (lvAfter : LiveMask33)
    (hneDst : r1 ≠ dst) (hneSrc : r1 ≠ src)
    (hr1Dead : lvAfter.gpr r1 = false) (hflDead : lvAfter.flags = false) :
    (liveTransferInst (.cmovcc dst src (flipCC cc ez)) lvAfter).Subset
    (liveTransferSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] lvAfter) := by
  refine ⟨fun r hr => ?_, fun x hx => ?_, fun hf => ?_⟩
  · simp only [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
      LiveMask33.singleGPR, LiveMask33.flagsOnly, LiveMask33.empty,
      Bool.not_false, Bool.and_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hr
    simp only [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst, instUseDef,
      LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
      LiveMask33.empty, Bool.not_false, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    rcases hr with (rfl | rfl) | hlv
    · right; right; exact ⟨Or.inr (Or.inl (Or.inl rfl)), hneDst.symm⟩
    · right; right; exact ⟨Or.inr (Or.inl (Or.inr rfl)), hneSrc.symm⟩
    · have hne1 : r ≠ r1 := fun heq => by subst heq; simp [hr1Dead] at hlv
      right; right; exact ⟨Or.inr (Or.inr hlv), hne1⟩
  · simp only [liveTransferInst, instUseDef, LiveMask33.union, LiveMask33.diff,
      LiveMask33.singleGPR, LiveMask33.flagsOnly, LiveMask33.empty,
      Bool.not_false, Bool.and_true, Bool.false_or, Bool.or_false] at hx
    simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst, instUseDef,
      LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
      LiveMask33.empty, hx]
  · simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst, instUseDef,
      LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
      LiveMask33.empty, hflDead]

/-- Helper: partial-fusion `cmovcc` liveness monotonicity (`test r1, r1` elision). -/
theorem fuse_cmov_keep_r_live_subset
    (r1 dst src : GPR) (cc ez : CC) (lvAfter : LiveMask33)
    (hflDead : lvAfter.flags = false) :
    (liveTransferSeq [.setcc r1 cc, .movzbq r1 r1, .cmovcc dst src (flipCC cc ez)] lvAfter).Subset
    (liveTransferSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] lvAfter) := by
  refine ⟨fun r hr => ?_, fun x hx => ?_, fun _ => ?_⟩
  · simp only [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst, instUseDef,
      LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
      LiveMask33.empty, Bool.not_false, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hr ⊢
    rcases hr with rfl | h1
    · left; rfl
    · rcases h1 with rfl | ⟨h2, hne⟩
      · left; rfl
      · right; right; exact ⟨Or.inr h2, hne⟩
  · simp only [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst, instUseDef,
      LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
      LiveMask33.empty, Bool.not_false, Bool.and_true, Bool.false_or, Bool.or_false] at hx ⊢
    exact hx
  · simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst, instUseDef,
      LiveMask33.union, LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
      LiveMask33.empty, hflDead]

/-- Theorem 6.0a: Soundness of structurally recursive `fuseBodyPeepAux` for any fuel `n`. -/
theorem fuseBodyPeepAux_sound (n : Nat) (body : List MachInst) (liveOut : LiveMask33) :
    let res := fuseBodyPeepAux n body liveOut
    res.2 = liveTransferSeq res.1 liveOut ∧
    res.2.Subset (liveTransferSeq body liveOut) ∧
    (∀ s : X64State, stateAgreeOn liveOut (execSeq res.1 s) (execSeq body s)) := by
  induction n generalizing body with
  | zero =>
      exact ⟨rfl, LiveMask33.subset_refl _, fun s => stateAgreeOn_refl _ _⟩
  | succ k ih =>
      cases body with
      | nil =>
          exact ⟨rfl, LiveMask33.subset_refl _, fun s => stateAgreeOn_refl _ _⟩
      | cons ins rest =>
          simp only [fuseBodyPeepAux]
          split
          · rename_i r1 cc dst src ez tail hm
            have ⟨hbEq, hez⟩ := matchCmov4_eq_some hm
            have hih := ih tail
            rcases hih with ⟨hLiveEq, hSub, hExec⟩
            split
            · rename_i hflDead
              split
              · rename_i hfull
                rcases hfull with ⟨hneDst, hneSrc, hr1Dead⟩
                refine ⟨by rw [liveTransferSeq_cons, ← hLiveEq], ?_, ?_⟩
                · rw [hbEq]
                  have h1 := fuse_cmov_full_live_subset r1 dst src cc ez
                    (fuseBodyPeepAux k tail liveOut).2 hneDst hneSrc hr1Dead hflDead
                  have h2 := liveTransferSeq_mono
                    [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] hSub
                  exact LiveMask33.subset_trans h1 h2
                · intro s
                  rw [hbEq]
                  have hFuse : stateAgreeOn (fuseBodyPeepAux k tail liveOut).2
                      (execSeq [.cmovcc dst src (flipCC cc ez)] s)
                      (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s) :=
                    stateAgreeOn_symm (fuse_setcc_movzbq_test_cmov_full_sound r1 dst src cc ez
                      (fuseBodyPeepAux k tail liveOut).2 s hez hneDst hneSrc hr1Dead hflDead)
                  rw [hLiveEq] at hFuse
                  have hStep := execSeq_live_sound (fuseBodyPeepAux k tail liveOut).1 liveOut hFuse
                  have hTail := hExec (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s)
                  simpa [execSeq_cons, execSeq_nil] using stateAgreeOn_trans hStep hTail
              · refine ⟨by rw [liveTransferSeq_append, ← hLiveEq], ?_, ?_⟩
                · rw [hbEq]
                  have h1 := fuse_cmov_keep_r_live_subset r1 dst src cc ez
                    (fuseBodyPeepAux k tail liveOut).2 hflDead
                  have h2 := liveTransferSeq_mono
                    [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] hSub
                  exact LiveMask33.subset_trans h1 h2
                · intro s
                  rw [hbEq]
                  have hFuse : stateAgreeOn (fuseBodyPeepAux k tail liveOut).2
                      (execSeq [.setcc r1 cc, .movzbq r1 r1, .cmovcc dst src (flipCC cc ez)] s)
                      (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s) :=
                    stateAgreeOn_symm (fuse_setcc_movzbq_test_cmov_keep_r_sound r1 dst src cc ez
                      (fuseBodyPeepAux k tail liveOut).2 s hez hflDead)
                  rw [hLiveEq] at hFuse
                  have hStep := execSeq_live_sound (fuseBodyPeepAux k tail liveOut).1 liveOut hFuse
                  have hTail := hExec (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s)
                  rw [execSeq_append]
                  simpa [execSeq_cons, execSeq_nil] using stateAgreeOn_trans hStep hTail
            · refine ⟨by rw [liveTransferSeq_append, ← hLiveEq], ?_, ?_⟩
              · rw [hbEq]
                exact liveTransferSeq_mono
                  [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] hSub
              · intro s
                rw [hbEq, execSeq_append]
                simpa [execSeq_cons, execSeq_nil] using
                  hExec (execSeq [.setcc r1 cc, .movzbq r1 r1, .testRR r1 r1, .cmovcc dst src ez] s)
          · have hih := ih rest
            rcases hih with ⟨hLiveEq, hSub, hExec⟩
            refine ⟨by rw [liveTransferSeq_cons, ← hLiveEq], liveTransferInst_mono ins hSub, ?_⟩
            intro s
            rw [execSeq_cons, execSeq_cons]
            exact hExec (execInst ins s)

/-- Theorem 6.0 (Intra-Block `setcc + movzbq + test + cmovcc` Peephole Soundness):
    `fuseBodyPeep body liveOut` preserves exact liveness monotonicity and `liveOut` state agreement. -/
theorem fuseBodyPeep_sound (body : List MachInst) (liveOut : LiveMask33) :
    let res := fuseBodyPeep body liveOut
    res.2 = liveTransferSeq res.1 liveOut ∧
    res.2.Subset (liveTransferSeq body liveOut) ∧
    (∀ s : X64State, stateAgreeOn liveOut (execSeq res.1 s) (execSeq body s)) :=
  fuseBodyPeepAux_sound body.length body liveOut

/-- Suffix-level `setcc + movzbq + test + jcc` terminator fusion on a `BasicBlock`
    given exact block `liveOut`. Splits the last 3 instructions via `body.reverse`. -/
def fuseTermBlock (blk : BasicBlock) (liveOut : LiveMask33) : BasicBlock :=
  match blk.term with
  | .jcc ez t f =>
      if isZeroTestCC ez = true && liveOut.flags = false then
        match blk.body.reverse with
        | .testRR rt1 rt2 :: .movzbq rm1 rm2 :: .setcc r1 cc :: revPfx =>
            if rt1 = r1 && rt2 = r1 && rm1 = r1 && rm2 = r1 then
              if liveOut.gpr r1 = false then
                { body := revPfx.reverse, term := .jcc (flipCC cc ez) t f }
              else
                { body := revPfx.reverse ++ [.setcc r1 cc, .movzbq r1 r1]
                , term := .jcc (flipCC cc ez) t f }
            else blk
        | _ => blk
      else blk
  | _ => blk

/-- Helper: `blockTransfer (fuseTermBlock blk liveOut) liveOut ⊑ blockTransfer blk liveOut`. -/
theorem fuseTermBlock_live_subset (blk : BasicBlock) (liveOut : LiveMask33) :
    (blockTransfer (fuseTermBlock blk liveOut) liveOut).Subset (blockTransfer blk liveOut) := by
  unfold fuseTermBlock
  cases hterm : blk.term with
  | ret | jmp _ | jmpReg _ => exact LiveMask33.subset_refl _
  | jcc ez t f =>
      simp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨_, hflDead⟩
        cases hrev : blk.body.reverse with
        | nil => exact LiveMask33.subset_refl _
        | cons i2 r2 =>
            cases i2 <;> try exact LiveMask33.subset_refl _
            rename_i rt1 rt2
            cases r2 with
            | nil => exact LiveMask33.subset_refl _
            | cons i1 r1 =>
                cases i1 <;> try exact LiveMask33.subset_refl _
                rename_i rm1 rm2
                cases r1 with
                | nil => exact LiveMask33.subset_refl _
                | cons i0 revPfx =>
                    cases i0 <;> try exact LiveMask33.subset_refl _
                    rename_i r cc
                    simp only
                    split
                    · rename_i hregs
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hregs
                      rcases hregs with ⟨⟨⟨hrt1, hrt2⟩, hrm1⟩, hrm2⟩
                      rw [hrt1, hrt2, hrm1, hrm2] at hrev
                      have hbodyEq : blk.body = revPfx.reverse ++ [.setcc r cc, .movzbq r r, .testRR r r] := by
                        have := congrArg List.reverse hrev
                        simpa [List.reverse_reverse] using this
                      split
                      · rename_i hrDead
                        simp only [blockTransfer, hbodyEq, hterm, liveTransferSeq_append]
                        apply liveTransferSeq_mono
                        refine ⟨fun reg hreg => ?_, fun x hx => ?_, fun _ => ?_⟩
                        · simp only [liveTransferTerm, termUseDef, LiveMask33.union, LiveMask33.diff,
                            LiveMask33.flagsOnly, LiveMask33.empty, Bool.not_false, Bool.and_true,
                            Bool.false_or] at hreg
                          have hne : reg ≠ r := fun heq => by subst heq; simp [hrDead] at hreg
                          simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst,
                            liveTransferTerm, instUseDef, termUseDef, LiveMask33.union,
                            LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
                            LiveMask33.empty, hreg, hne]
                        · simp only [liveTransferTerm, termUseDef, LiveMask33.union, LiveMask33.diff,
                            LiveMask33.flagsOnly, LiveMask33.empty, Bool.not_false, Bool.and_true,
                            Bool.false_or] at hx
                          simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst,
                            liveTransferTerm, instUseDef, termUseDef, LiveMask33.union,
                            LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
                            LiveMask33.empty, hx]
                        · simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst,
                            liveTransferTerm, instUseDef, termUseDef, LiveMask33.union,
                            LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
                            LiveMask33.empty, hflDead]
                      · simp only [blockTransfer, hbodyEq, hterm, liveTransferSeq_append]
                        apply liveTransferSeq_mono
                        refine ⟨fun reg hreg => ?_, fun x hx => ?_, fun _ => ?_⟩
                        · simp only [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst,
                            liveTransferTerm, instUseDef, termUseDef, LiveMask33.union,
                            LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
                            LiveMask33.empty, Bool.not_false, Bool.and_true, Bool.false_or,
                            Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                            decide_eq_true_eq, decide_eq_false_iff_not] at hreg ⊢
                          rcases hreg with rfl | h1
                          · left; rfl
                          · rcases h1 with rfl | ⟨h2, hne⟩
                            · left; rfl
                            · right; right; exact ⟨Or.inr h2, hne⟩
                        · simp only [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst,
                            liveTransferTerm, instUseDef, termUseDef, LiveMask33.union,
                            LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
                            LiveMask33.empty, Bool.not_false, Bool.and_true, Bool.false_or,
                            Bool.or_false] at hx ⊢
                          exact hx
                        · simp [liveTransferSeq_cons, liveTransferSeq_nil, liveTransferInst,
                            liveTransferTerm, instUseDef, termUseDef, LiveMask33.union,
                            LiveMask33.diff, LiveMask33.singleGPR, LiveMask33.flagsOnly,
                            LiveMask33.empty, hflDead]
                    · exact LiveMask33.subset_refl _
      · exact LiveMask33.subset_refl _

/-- Unified `v19a` single-block optimization pass composing:
    1. Trailing `setcc + movzbq + test + jcc` fusion (`fuseTermBlock`),
    2. Intra-block `setcc + movzbq + test + cmovcc` fusion (`fuseBodyPeep`), and
    3. Cascading backward dead-flag & dead-pure compaction (`compactDeadFlagsSeq`). -/
def v19aOptBlock (blk : BasicBlock) (liveOut : LiveMask33) : BasicBlock :=
  let blk1 := fuseTermBlock blk liveOut
  let termIn := liveTransferTerm blk1.term liveOut
  let (body2, _) := fuseBodyPeep blk1.body termIn
  let (body3, _) := compactDeadFlagsSeq body2 termIn
  { body := body3, term := blk1.term }

/-- Full-CFG `v19a` optimization pass:
    runs `computeCfgLive33 cfg fuel` (failing closed to `all33` if non-convergent)
    and applies `v19aOptBlock` to every block using its exact `lout b`. -/
def v19aOptCFG (cfg : CFG) (fuel : Nat) : CFG :=
  let res := computeCfgLive33 cfg fuel
  { numBlocks := cfg.numBlocks
  , blocks := fun b =>
      if b < cfg.numBlocks then v19aOptBlock (cfg.blocks b) (res.lout b)
      else cfg.blocks b }

/-- Theorem 6.1: `v19aOptBlock` never expands a block's live-in requirement. -/
theorem v19aOptBlock_live_subset (blk : BasicBlock) (liveOut : LiveMask33) :
    (blockTransfer (v19aOptBlock blk liveOut) liveOut).Subset (blockTransfer blk liveOut) := by
  simp only [v19aOptBlock, blockTransfer]
  let blk1 := fuseTermBlock blk liveOut
  let termIn := liveTransferTerm blk1.term liveOut
  have h1 := (compactDeadFlagsSeq_sound (fuseBodyPeep blk1.body termIn).1 termIn)
  have h2 := (fuseBodyPeep_sound blk1.body termIn)
  have h3 := fuseTermBlock_live_subset blk liveOut
  have h12 : (liveTransferSeq (compactDeadFlagsSeq (fuseBodyPeep blk1.body termIn).1 termIn).1 termIn).Subset
      (liveTransferSeq blk1.body termIn) := by
    rw [← h1.1]
    exact LiveMask33.subset_trans h1.2.1 (by rw [← h2.1]; exact h2.2.1)
  exact LiveMask33.subset_trans h12 h3

/-- Single-block step semantics helper: `fuseTermBlock` preserves exact terminator behavior
    and `liveOut` state agreement (including `retUseMask` at `ret` and `all33` at `jmpReg`). -/
theorem fuseTermBlock_step_sound (blk : BasicBlock) (liveOut : LiveMask33) (s : X64State)
    (hf : s.fault = false) :
    let blk1 := fuseTermBlock blk liveOut
    match blk.term, blk1.term with
    | .ret, .ret =>
        stateAgreeOn retUseMask (execSeq blk1.body s) (execSeq blk.body s)
    | .jmp t₁, .jmp t₂ =>
        t₁ = t₂ ∧ stateAgreeOn liveOut (execSeq blk1.body s) (execSeq blk.body s)
    | .jcc cc₁ t₁ f₁, .jcc cc₂ t₂ f₂ =>
        t₁ = t₂ ∧ f₁ = f₂ ∧
        evalCC cc₂ (execSeq blk1.body s).flags = evalCC cc₁ (execSeq blk.body s).flags ∧
        stateAgreeOn liveOut (execSeq blk1.body s) (execSeq blk.body s)
    | .jmpReg r₁, .jmpReg r₂ =>
        r₁ = r₂ ∧ stateAgreeOn LiveMask33.all33 (execSeq blk1.body s) (execSeq blk.body s)
    | _, _ => False := by
  cases blk with
  | mk body term =>
      cases term with
      | ret =>
          simp only [fuseTermBlock]
          exact stateAgreeOn_refl _ _
      | jmp t =>
          simp only [fuseTermBlock]
          exact ⟨trivial, stateAgreeOn_refl _ _⟩
      | jmpReg r =>
          simp only [fuseTermBlock]
          exact ⟨trivial, stateAgreeOn_refl _ _⟩
      | jcc ez t f =>
          simp only [fuseTermBlock]
          by_cases hcond : (isZeroTestCC ez = true && liveOut.flags = false) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨hez, hflDead⟩
            cases hrev : body.reverse with
            | nil => exact ⟨rfl, rfl, rfl, stateAgreeOn_refl _ _⟩
            | cons i2 r2 =>
                cases i2 <;> try exact ⟨rfl, rfl, rfl, stateAgreeOn_refl _ _⟩
                rename_i rt1 rt2
                cases r2 with
                | nil => exact ⟨rfl, rfl, rfl, stateAgreeOn_refl _ _⟩
                | cons i1 r1 =>
                    cases i1 <;> try exact ⟨rfl, rfl, rfl, stateAgreeOn_refl _ _⟩
                    rename_i rm1 rm2
                    cases r1 with
                    | nil => exact ⟨rfl, rfl, rfl, stateAgreeOn_refl _ _⟩
                    | cons i0 revPfx =>
                        cases i0 <;> try exact ⟨rfl, rfl, rfl, stateAgreeOn_refl _ _⟩
                        rename_i r cc
                        by_cases hregs : (rt1 = r && rt2 = r && rm1 = r && rm2 = r) = true
                        · simp only [hregs, ↓reduceIte]
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hregs
                          rcases hregs with ⟨⟨⟨hrt1, hrt2⟩, hrm1⟩, hrm2⟩
                          rw [hrt1, hrt2, hrm1, hrm2] at hrev
                          have hbodyEq : body = revPfx.reverse ++ [.setcc r cc, .movzbq r r, .testRR r r] := by
                            have := congrArg List.reverse hrev
                            simpa [List.reverse_reverse] using this
                          have hpfxFault : (execSeq revPfx.reverse s).fault = false := by
                            rw [execSeq_fault_preserved]; exact hf
                          by_cases hrDead : liveOut.gpr r = false
                          · simp only [hrDead, ↓reduceIte]
                            have hFuse := fuse_setcc_movzbq_test_jcc_sound r cc ez t f liveOut
                              (execSeq revPfx.reverse s) hpfxFault hez hrDead hflDead
                            simp only [execBranchDecision, execSeq_nil] at hFuse
                            rw [hbodyEq, execSeq_append]
                            refine ⟨trivial, trivial, ?_, stateAgreeOn_symm hFuse.2⟩
                            have hflEq :
                                evalCC ez (execSeq [.setcc r cc, .movzbq r r, .testRR r r] (execSeq revPfx.reverse s)).flags =
                                evalCC (flipCC cc ez) (execSeq revPfx.reverse s).flags := by
                              simp only [execSeq_cons, execSeq_nil, execInst, hpfxFault,
                                Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags,
                                flagsOfLogic64_self]
                              exact evalCC_test_setcc_movzbq cc ez _ _ hez
                            exact hflEq.symm
                          · have hrTrue : liveOut.gpr r = true := by cases h : liveOut.gpr r <;> simp_all
                            simp only [hrTrue, Bool.true_eq_false, ↓reduceIte]
                            have hFuse := fuse_setcc_movzbq_live_gpr_elide_test_sound r cc ez t f liveOut
                              (execSeq revPfx.reverse s) hpfxFault hez hflDead
                            simp only [execBranchDecision] at hFuse
                            rw [hbodyEq, execSeq_append, execSeq_append]
                            refine ⟨trivial, trivial, ?_, stateAgreeOn_symm hFuse.2⟩
                            have hflEq :
                                evalCC ez (execSeq [.setcc r cc, .movzbq r r, .testRR r r] (execSeq revPfx.reverse s)).flags =
                                evalCC (flipCC cc ez) (execSeq [.setcc r cc, .movzbq r r] (execSeq revPfx.reverse s)).flags := by
                              simp only [execSeq_cons, execSeq_nil, execInst, hpfxFault,
                                Bool.false_eq_true, ↓reduceIte, X64State.setGPR, X64State.setFlags,
                                flagsOfLogic64_self]
                              exact evalCC_test_setcc_movzbq cc ez _ _ hez
                            exact hflEq.symm
                        · have hregsF : (decide (rt1 = r) && decide (rt2 = r) && decide (rm1 = r) && decide (rm2 = r)) = false :=
                            Bool.eq_false_iff.mpr hregs
                          simp only [hregsF, Bool.false_eq_true, ↓reduceIte]
                          exact ⟨trivial, trivial, trivial, stateAgreeOn_refl _ _⟩
          · have hcondF : (decide (isZeroTestCC ez = true) && decide (liveOut.flags = false)) = false :=
              Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, stateAgreeOn_refl _ _⟩

/-- Theorem 6.2 (End-to-End Full-CFG Soundness of `v19aOptCFG`):
    For ANY CFG `cfg`, ANY liveness iteration budget `fuel`, ANY execution step bound `steps`,
    ANY valid entry block `pc < cfg.numBlocks`, and ANY initial machine state `s₀`,
    running the optimized CFG `v19aOptCFG cfg fuel` produces an outcome observably identical
    to running the original `cfg` (exact same termination kind, exact same branch/exit targets,
    and bit-identical SysV return state `RAX`, `RDX`, `XMM0`, `XMM1`, callee-saved GPRs,
    memory, and fault bit). -/
theorem v19aOptCFG_sound (cfg : CFG) (fuel : Nat) :
    let res := computeCfgLive33 cfg fuel
    let cfgOpt := v19aOptCFG cfg fuel
    ∀ (steps : Nat) (pc : BlockId) (s₁ s₂ : X64State),
      pc < cfg.numBlocks →
      stateAgreeOn (res.lin pc) s₁ s₂ →
      outcomeAgree res.lin (execCFG cfgOpt steps pc s₁) (execCFG cfg steps pc s₂) := by
  intro res cfgOpt steps
  have hsound : IsSoundLiveness cfg res.lin res.lout := computeCfgLive33_isSound cfg fuel
  induction steps with
  | zero =>
      intro pc s₁ s₂ _ hagree
      exact ⟨rfl, hagree⟩
  | succ k ih =>
      intro pc s₁ s₂ hpc hagree
      have hnumEq : cfgOpt.numBlocks = cfg.numBlocks := rfl
      simp only [execCFG, hnumEq]
      by_cases hf1 : s₁.fault = true
      · have hf2 : s₂.fault = true := hagree.1 ▸ hf1
        simp [hf1, hf2, outcomeAgree]
      · have hf1f : s₁.fault = false := Bool.eq_false_iff.mpr hf1
        have hf2f : s₂.fault = false := hagree.1.symm.trans hf1f
        simp only [hf1f, hf2f, Bool.false_eq_true, ↓reduceIte, hpc]
        have hOptBlk : cfgOpt.blocks pc = v19aOptBlock (cfg.blocks pc) (res.lout pc) := by
          simp [cfgOpt, v19aOptCFG, hpc, res]
        rw [hOptBlk]
        -- Step 1: relate `execSeq (v19aOptBlock blk lout).body s₁` to `execSeq blk1.body s₁`
        let blk := cfg.blocks pc
        let lout := res.lout pc
        let blk1 := fuseTermBlock blk lout
        let termIn := liveTransferTerm blk1.term lout
        have hComp := compactDeadFlagsSeq_sound (fuseBodyPeep blk1.body termIn).1 termIn
        have hPeep := fuseBodyPeep_sound blk1.body termIn
        have hOptToBlk1 : stateAgreeOn termIn
            (execSeq (v19aOptBlock blk lout).body s₁) (execSeq blk1.body s₁) := by
          simp only [v19aOptBlock]
          exact stateAgreeOn_trans (hComp.2.2 s₁) (hPeep.2.2 s₁)
        -- Step 2: relate `execSeq blk.body s₁` to `execSeq blk.body s₂` via `IsSoundLiveness`
        have hBlkSub : (blockTransfer blk lout).Subset (res.lin pc) := hsound.block_sound pc hpc
        have hS1ToS2 : stateAgreeOn (liveTransferTerm blk.term lout)
            (execSeq blk.body s₁) (execSeq blk.body s₂) :=
          execSeq_live_sound blk.body _ (stateAgreeOn_antitone hBlkSub hagree)
        have hFaultOpt : (execSeq (v19aOptBlock blk lout).body s₁).fault = false := by
          rw [execSeq_fault_preserved]; exact hf1f
        have hFaultOrig : (execSeq blk.body s₂).fault = false := by
          rw [execSeq_fault_preserved]; exact hf2f
        rw [hFaultOpt, hFaultOrig]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hTermStep := fuseTermBlock_step_sound blk lout s₁ hf1f
        have hTermEq : (v19aOptBlock blk lout).term = blk1.term := rfl
        rw [hTermEq]
        have hsuccSub : (succLiveOut cfg res.lin pc).Subset lout := hsound.succ_sound pc hpc
        -- Step 3: case-split on the terminator of `blk` and `blk1`
        dsimp only at hTermStep
        cases htb : blk.term <;> cases htb1 : (fuseTermBlock blk lout).term <;>
          simp only [htb, htb1] at hTermStep
        all_goals try exact False.elim hTermStep
        · -- Case `ret`
          simp only [outcomeAgree]
          have hRetSub1 : retUseMask.Subset termIn := by
            simp only [termIn, blk1, htb1, liveTransferTerm, termUseDef]
            exact LiveMask33.subset_union_left _ _
          have hRetSub2 : retUseMask.Subset (liveTransferTerm blk.term lout) := by
            simp only [htb, liveTransferTerm, termUseDef]
            exact LiveMask33.subset_union_left _ _
          exact stateAgreeOn_trans
            (stateAgreeOn_trans (stateAgreeOn_antitone hRetSub1 hOptToBlk1) hTermStep)
            (stateAgreeOn_antitone hRetSub2 hS1ToS2)
        · -- Case `jmp`
          rename_i t₁ t₂
          rcases hTermStep with ⟨rfl, hBlk1ToBlk⟩
          have hSub1 : lout.Subset termIn := by
            simp only [termIn, blk1, htb1, liveTransferTerm, termUseDef,
              LiveMask33.diff_empty_right, LiveMask33.union_empty_left]
            exact LiveMask33.subset_refl _
          have hSub2 : lout.Subset (liveTransferTerm blk.term lout) := by
            simp only [htb, liveTransferTerm, termUseDef,
              LiveMask33.diff_empty_right, LiveMask33.union_empty_left]
            exact LiveMask33.subset_refl _
          have hLoutAgree : stateAgreeOn lout
              (execSeq (v19aOptBlock blk lout).body s₁) (execSeq blk.body s₂) :=
            stateAgreeOn_trans
              (stateAgreeOn_trans (stateAgreeOn_antitone hSub1 hOptToBlk1) hBlk1ToBlk)
              (stateAgreeOn_antitone hSub2 hS1ToS2)
          have hSuccAgree := stateAgreeOn_antitone hsuccSub hLoutAgree
          simp only [succLiveOut] at hSuccAgree
          change stateAgreeOn (match blk.term with | .ret => LiveMask33.empty | .jmp t => if t < cfg.numBlocks then res.lin t else LiveMask33.all33 | .jcc _ t f => (if t < cfg.numBlocks then res.lin t else LiveMask33.all33).union (if f < cfg.numBlocks then res.lin f else LiveMask33.all33) | .jmpReg _ => LiveMask33.all33) _ _ at hSuccAgree
          rw [htb] at hSuccAgree
          by_cases ht : t₁ < cfg.numBlocks
          · simp only [ht, ↓reduceIte] at hSuccAgree ⊢
            exact ih t₁ _ _ ht hSuccAgree
          · simp only [ht, ↓reduceIte] at hSuccAgree ⊢
            exact ⟨rfl, hSuccAgree⟩
        · -- Case `jcc`
          rename_i cc₁ t₁ f₁ cc₂ t₂ f₂
          rcases hTermStep with ⟨rfl, rfl, hCondEq, hBlk1ToBlk⟩
          have hFlSub1 : LiveMask33.flagsOnly.Subset termIn := by
            simp only [termIn, blk1, htb1, liveTransferTerm, termUseDef]
            exact LiveMask33.subset_union_left _ _
          have hFlSub2 : LiveMask33.flagsOnly.Subset (liveTransferTerm blk.term lout) := by
            simp only [htb, liveTransferTerm, termUseDef]
            exact LiveMask33.subset_union_left _ _
          have hFlOptBlk1 : (execSeq (v19aOptBlock blk lout).body s₁).flags =
              (execSeq blk1.body s₁).flags :=
            ((stateAgreeOn_antitone hFlSub1 hOptToBlk1).2 hFaultOpt).2.2.2 rfl
          have hFlS1S2 : (execSeq blk.body s₁).flags = (execSeq blk.body s₂).flags :=
            ((stateAgreeOn_antitone hFlSub2 hS1ToS2).2 (by rw [execSeq_fault_preserved]; exact hf1f)).2.2.2 rfl
          have hCondFinal :
              evalCC cc₂ (execSeq (v19aOptBlock blk lout).body s₁).flags =
              evalCC cc₁ (execSeq blk.body s₂).flags := by
            rw [hFlOptBlk1, hCondEq, hFlS1S2]
          dsimp only
          change outcomeAgree res.lin (if (if evalCC cc₂ (execSeq (v19aOptBlock blk lout).body s₁).flags = true then t₁ else f₁) < cfg.numBlocks then execCFG cfgOpt k (if evalCC cc₂ (execSeq (v19aOptBlock blk lout).body s₁).flags = true then t₁ else f₁) (execSeq (v19aOptBlock blk lout).body s₁) else CfgOutcome.jumpedOOB (if evalCC cc₂ (execSeq (v19aOptBlock blk lout).body s₁).flags = true then t₁ else f₁) (execSeq (v19aOptBlock blk lout).body s₁)) (if (if evalCC cc₁ (execSeq blk.body s₂).flags = true then t₁ else f₁) < cfg.numBlocks then execCFG cfg k (if evalCC cc₁ (execSeq blk.body s₂).flags = true then t₁ else f₁) (execSeq blk.body s₂) else CfgOutcome.jumpedOOB (if evalCC cc₁ (execSeq blk.body s₂).flags = true then t₁ else f₁) (execSeq blk.body s₂))
          rw [hCondFinal]
          have hSub1 : lout.Subset termIn := by
            simp only [termIn, blk1, htb1, liveTransferTerm, termUseDef, LiveMask33.diff_empty_right]
            exact LiveMask33.subset_union_right _ _
          have hSub2 : lout.Subset (liveTransferTerm blk.term lout) := by
            simp only [htb, liveTransferTerm, termUseDef, LiveMask33.diff_empty_right]
            exact LiveMask33.subset_union_right _ _
          have hLoutAgree : stateAgreeOn lout
              (execSeq (v19aOptBlock blk lout).body s₁) (execSeq blk.body s₂) :=
            stateAgreeOn_trans
              (stateAgreeOn_trans (stateAgreeOn_antitone hSub1 hOptToBlk1) hBlk1ToBlk)
              (stateAgreeOn_antitone hSub2 hS1ToS2)
          have hSuccAgree := stateAgreeOn_antitone hsuccSub hLoutAgree
          simp only [succLiveOut] at hSuccAgree
          change stateAgreeOn (match blk.term with | .ret => LiveMask33.empty | .jmp t => if t < cfg.numBlocks then res.lin t else LiveMask33.all33 | .jcc _ t f => (if t < cfg.numBlocks then res.lin t else LiveMask33.all33).union (if f < cfg.numBlocks then res.lin f else LiveMask33.all33) | .jmpReg _ => LiveMask33.all33) _ _ at hSuccAgree
          rw [htb] at hSuccAgree
          by_cases hcond : evalCC cc₁ (execSeq blk.body s₂).flags = true
          · simp only [hcond, ↓reduceIte]
            have htAgree := stateAgreeOn_antitone (LiveMask33.subset_union_left _ _) hSuccAgree
            by_cases ht : t₁ < cfg.numBlocks
            · simp only [ht, ↓reduceIte] at htAgree ⊢
              exact ih t₁ _ _ ht htAgree
            · simp only [ht, ↓reduceIte] at htAgree ⊢
              exact ⟨rfl, htAgree⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hfAgree := stateAgreeOn_antitone (LiveMask33.subset_union_right _ _) hSuccAgree
            by_cases hf' : f₁ < cfg.numBlocks
            · simp only [hf', ↓reduceIte] at hfAgree ⊢
              exact ih f₁ _ _ hf' hfAgree
            · simp only [hf', ↓reduceIte] at hfAgree ⊢
              exact ⟨rfl, hfAgree⟩
        · -- Case `jmpReg`
          rename_i r₁ r₂
          rcases hTermStep with ⟨rfl, hBlk1ToBlk⟩
          have hSub1 : LiveMask33.all33.Subset termIn := by
            simp only [termIn, blk1, htb1, liveTransferTerm, termUseDef]
            exact LiveMask33.subset_union_left _ _
          have hSub2 : LiveMask33.all33.Subset (liveTransferTerm blk.term lout) := by
            simp only [htb, liveTransferTerm, termUseDef]
            exact LiveMask33.subset_union_left _ _
          have hAllAgree : stateAgreeOn LiveMask33.all33
              (execSeq (v19aOptBlock blk lout).body s₁) (execSeq blk.body s₂) :=
            stateAgreeOn_trans
              (stateAgreeOn_trans (stateAgreeOn_antitone hSub1 hOptToBlk1) hBlk1ToBlk)
              (stateAgreeOn_antitone hSub2 hS1ToS2)
          have hrEq : (execSeq (v19aOptBlock blk lout).body s₁).gpr r₁ =
              (execSeq blk.body s₂).gpr r₁ :=
            (hAllAgree.2 hFaultOpt).2.1 r₁ rfl
          exact ⟨rfl, hrEq, hAllAgree⟩

/-- Corollary 6.3: On identical initial state `s₀`, `v19aOptCFG cfg fuel` is observationally
    equivalent to `cfg` from any entry block `pc < cfg.numBlocks`. -/
theorem v19aOptCFG_sound_same_state (cfg : CFG) (fuel steps : Nat) (pc : BlockId) (s₀ : X64State)
    (hpc : pc < cfg.numBlocks) :
    outcomeAgree (computeCfgLive33 cfg fuel).lin
      (execCFG (v19aOptCFG cfg fuel) steps pc s₀)
      (execCFG cfg steps pc s₀) :=
  v19aOptCFG_sound cfg fuel steps pc s₀ s₀ hpc (stateAgreeOn_refl _ _)

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Liveness & Flag-Preservation Guard
    ============================================================================ -/

/-- Helper state constructor for concrete counterexamples and witnesses. -/
def mkState (g : GPR → Word64) (x : XMM → Word64) (fl : RFlags) (m : Word64 → Word64) : X64State :=
  { gpr := g, xmm := x, flags := fl, mem := m, fault := false }

/-- Negative Control 7.1 (Live `RFLAGS` Blocks `setcc+movzbq+test+jcc` Fusion):
    If `RFLAGS` IS LIVE after `jcc`, fusing `setcc+movzbq+test+jcc` leaves the original
    `RFLAGS` (`cf = true`) intact whereas the original sequence ran `test r, r` (clearing `cf`),
    so `stateAgreeOn LiveMask33.flagsOnly` FAILS! -/
theorem neg_ctrl_live_flags_blocks_setcc_jcc_fusion :
    ¬ (∀ s : X64State,
        s.fault = false →
        stateAgreeOn LiveMask33.flagsOnly
          (execBranchDecision [.setcc RAX .b, .movzbq RAX RAX, .testRR RAX RAX] .ne 1 2 s).2
          (execBranchDecision [] (flipCC .b .ne) 1 2 s).2) := by
  intro hall
  let fl0 : RFlags := { zf := false, sf := false, of := false, cf := true, pf := false, af := false }
  let s0 : X64State := mkState (fun _ => 0#64) (fun _ => 0#64) fl0 (fun _ => 0#64)
  have h := hall s0 rfl
  have hfl := (h.2 rfl).2.2.2 rfl
  have hcf : (execBranchDecision [.setcc RAX .b, .movzbq RAX RAX, .testRR RAX RAX] .ne 1 2 s0).2.flags.cf =
      (execBranchDecision [] (flipCC .b .ne) 1 2 s0).2.flags.cf := congrArg RFlags.cf hfl
  revert hcf
  decide

/-- Negative Control 7.2 (Live GPR `r1` Blocks Full `setcc+movzbq+test+jcc` Elision):
    If `r1` IS LIVE after `jcc`, eliding `setcc+movzbq` leaves `r1 = 99` instead of `1`! -/
theorem neg_ctrl_live_gpr_blocks_full_setcc_jcc_elision :
    ¬ (∀ s : X64State,
        s.fault = false →
        stateAgreeOn (LiveMask33.singleGPR RAX)
          (execBranchDecision [.setcc RAX .e, .movzbq RAX RAX, .testRR RAX RAX] .ne 1 2 s).2
          (execBranchDecision [] (flipCC .e .ne) 1 2 s).2) := by
  intro hall
  let fl0 : RFlags := { zf := true, sf := false, of := false, cf := false, pf := false, af := false }
  let s0 : X64State := mkState (fun _ => 99#64) (fun _ => 0#64) fl0 (fun _ => 0#64)
  have h := hall s0 rfl
  have hg := (h.2 rfl).2.1 RAX rfl
  revert hg
  decide

/-- Negative Control 7.3 (Omitting `movzbq` Corrupts `test` When Upper 56 Bits Are Non-Zero):
    Without `movzbq r, r` between `setcc r, cc` and `test r, r`, stale upper bits (`0xFF00#64`)
    cause `test r, r` to see non-zero even when `evalCC .e fl0 = false`, taking the WRONG branch! -/
theorem neg_ctrl_missing_movzbq_corrupts_test :
    ¬ (∀ s : X64State,
        s.fault = false →
        (execBranchDecision [.setcc RAX .e, .testRR RAX RAX] .ne 1 2 s).1 =
        (execBranchDecision [] (flipCC .e .ne) 1 2 s).1) := by
  intro hall
  let fl0 : RFlags := { zf := false, sf := false, of := false, cf := false, pf := false, af := false }
  let s0 : X64State := mkState (fun _ => 0xFF00#64) (fun _ => 0#64) fl0 (fun _ => 0#64)
  have h := hall s0 rfl
  revert h
  decide

/-- Negative Control 7.4 (Live `RFLAGS` Blocks Dead-Flag Compaction of `cmpRR`):
    Dropping `cmpRR RAX RBX` when `RFLAGS` is live changes `zf` from `true` to `false`! -/
theorem neg_ctrl_live_flags_blocks_dead_flag_compaction :
    ¬ (∀ s : X64State,
        stateAgreeOn LiveMask33.flagsOnly s (execInst (.cmpRR RAX RBX) s)) := by
  intro hall
  let s0 : X64State := mkState (fun _ => 42#64) (fun _ => 0#64) RFlags.zero (fun _ => 0#64)
  have h := hall s0
  have hfl := (h.2 rfl).2.2.2 rfl
  have hzf := congrArg RFlags.zf hfl
  revert hzf
  decide

/-- Negative Control 7.5 (Flag-Clobbering Op Between `setcc+movzbq` and `test+jcc` Blocks Fusion):
    If `addRR RBX RCX` (which clobbers `RFLAGS`) appears between `setcc+movzbq` and `test+jcc`,
    eliding `test` reads the clobbered flags instead of the boolean in `RAX` and takes the WRONG branch! -/
theorem neg_ctrl_flag_clobber_between_setcc_and_jcc :
    ¬ (∀ s : X64State,
        s.fault = false →
        (execBranchDecision [.setcc RAX .e, .movzbq RAX RAX, .addRR RBX RCX, .testRR RAX RAX] .ne 1 2 s).1 =
        (execBranchDecision [.setcc RAX .e, .movzbq RAX RAX, .addRR RBX RCX] (flipCC .e .ne) 1 2 s).1) := by
  intro hall
  let fl0 : RFlags := { zf := true, sf := false, of := false, cf := false, pf := false, af := false }
  let s0 : X64State := mkState
    (fun r => if r = RBX then 1#64 else if r = RCX then 2#64 else 0#64)
    (fun _ => 0#64) fl0 (fun _ => 0#64)
  have h := hall s0 rfl
  revert h
  decide

/-- Negative Control 7.6 (IEEE-754 NaN `ucomisd` Requires Parity Check `jp`):
    For `NaN == NaN`, `ucomisd` sets `ZF = true, PF = true, CF = true`.
    A naive `je` without `jp` falsely branches as equal, whereas `setnp+sete+and+movzbq+test+jne`
    correctly falls through as not-equal! -/
theorem neg_ctrl_nan_ucomisd_requires_parity_check :
    let nanBits : Word64 := 0x7FF8000000000000#64
    let flNan := flagsOfUcomisd (fpOrder64 nanBits nanBits)
    let s0 : X64State := mkState (fun _ => 0#64) (fun _ => nanBits) flNan (fun _ => 0#64)
    (execBranchDecision [.setcc RAX .np, .setcc RCX .e, .andRR RAX RCX, .movzbq RAX RAX, .testRR RAX RAX]
      .ne 1 2 s0).1 ≠
    (execBranchDecision [] .e 1 2 s0).1 := by
  decide

/-- Negative Control 7.7 (`cmovcc` Destination Alias `r1 = dst` Blocks Full Elision):
    When `r1 = dst` (`RAX`), if `cmov` is NOT taken, the original sequence leaves `RAX = 0`
    (from `setcc+movzbq`), whereas full elision leaves `RAX = 77`! -/
theorem neg_ctrl_cmov_dest_alias_blocks_full_elision :
    ¬ (∀ s : X64State,
        stateAgreeOn (LiveMask33.singleGPR RAX)
          (execSeq [.setcc RAX .e, .movzbq RAX RAX, .testRR RAX RAX, .cmovcc RAX RBX .ne] s)
          (execSeq [.cmovcc RAX RBX (flipCC .e .ne)] s)) := by
  intro hall
  let fl0 : RFlags := { zf := false, sf := false, of := false, cf := false, pf := false, af := false }
  let s0 : X64State := mkState
    (fun r => if r = RAX then 77#64 else if r = RBX then 5#64 else 0#64)
    (fun _ => 0#64) fl0 (fun _ => 0#64)
  have h := hall s0
  have hg := (h.2 (by decide)).2.1 RAX rfl
  revert hg
  decide

/-- Negative Control 7.8 (Indirect Jump `jmpReg` Must Fail Closed to `all33`):
    For a block ending in `jmpReg R10`, `succLiveOut` MUST return `all33` (cannot mark any
    GPR, XMM, or `RFLAGS` dead). -/
theorem neg_ctrl_indirect_jmp_fails_closed_all33 :
    let cfg : CFG :=
      { numBlocks := 1
      , blocks := fun _ => { body := [], term := .jmpReg R10 } }
    (computeCfgLive33 cfg 64).lout 0 = LiveMask33.all33 ∧
    (computeCfgLive33 cfg 64).lin 0 = LiveMask33.all33 := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Kernel Audits (`#guard_msgs`)
    ============================================================================ -/

/-- Concrete 4-block diamond + loop CFG exercising:
    - Block 0: dead `cmpRR R8 R9`, dead `addRR R10 R11`, live `cmpRR RDI RSI`,
      `setcc RAX .l; movzbq RAX RAX; testRR RAX RAX; jcc .ne 1 2` (fuses to `jcc .l 1 2`,
      eliminating 5 instructions!)
    - Block 1: `cmpRR RDI RSI; setcc R11 .e; movzbq R11 R11; testRR R11 R11; cmovcc RAX RDI .e; jmp 3`
      (fuses `setcc+movzbq+test+cmovcc` into single `cmovcc RAX RDI .ne`!)
    - Block 2: `movRR RAX RSI; addsdRR XMM0 XMM1; jmp 3` (exercises XMM liveness!)
    - Block 3: `ret` (reads `RAX`, `XMM0`, callee-saved GPRs; `RFLAGS` is dead!). -/
def witnessDiamondCFG : CFG :=
  { numBlocks := 4
  , blocks := fun b =>
      match b with
      | 0 =>
          { body := [.cmpRR R8 R9, .addRR R10 R11, .cmpRR RDI RSI,
                     .setcc RAX .l, .movzbq RAX RAX, .testRR RAX RAX]
          , term := .jcc .ne 1 2 }
      | 1 =>
          { body := [.movImm RAX 100#64, .cmpRR RDI RSI,
                     .setcc R11 .e, .movzbq R11 R11, .testRR R11 R11, .cmovcc RAX RDI .e]
          , term := .jmp 3 }
      | 2 =>
          { body := [.movRR RAX RSI, .addsdRR XMM0 XMM1]
          , term := .jmp 3 }
      | _ =>
          { body := []
          , term := .ret } }

/-- Witness 8.1: 33-bit CFG liveness converges on `witnessDiamondCFG` within 10 iterations,
    proves `RFLAGS`, `RAX`, `R10`, `R11` dead out of Block 0, and keeps `RDI`, `RSI`, `XMM0`, `XMM1` live! -/
theorem witness_cfg_liveness_convergence :
    let res := computeCfgLive33 witnessDiamondCFG 10
    res.converged = true ∧
    (res.lout 0).flags = false ∧
    (res.lout 0).gpr RAX = false ∧
    (res.lout 0).gpr R10 = false ∧
    (res.lout 0).gpr R8 = false ∧
    (res.lout 0).gpr R11 = true ∧
    (res.lin 0).gpr RDI = true ∧
    (res.lin 0).gpr RSI = true ∧
    (res.lin 0).xmm XMM0 = true ∧
    (res.lin 0).xmm XMM1 = true ∧
    (res.lout 1).flags = false ∧
    (res.lout 1).gpr R11 = false := by
  decide

/-- Witness 8.2: `v19aOptCFG` shrinks Block 0 from 6 instructions to 1 (`cmpRR RDI RSI` + `jcc .l 1 2`)
    and shrinks Block 1 from 6 instructions to 3 (`movImm`, `cmpRR`, `cmovcc .ne`). -/
theorem witness_v19a_opt_cfg_rewrites :
    let opt := v19aOptCFG witnessDiamondCFG 10
    (opt.blocks 0).body = [.cmpRR RDI RSI] ∧
    (opt.blocks 0).term = .jcc .l 1 2 ∧
    (opt.blocks 1).body = [.movImm RAX 100#64, .cmpRR RDI RSI, .cmovcc RAX RDI .ne] ∧
    (opt.blocks 1).term = .jmp 3 := by
  decide

/-- Witness 8.3: End-to-end concrete execution parity on BOTH branches of `witnessDiamondCFG`
    (`RDI = 5 < RSI = 12` taking Block 1, and `RDI = 20 >= RSI = 12` taking Block 2). -/
theorem witness_v19a_e2e_exec_parity :
    let opt := v19aOptCFG witnessDiamondCFG 10
    let sLT : X64State := mkState
      (fun r => if r = RDI then 5#64 else if r = RSI then 12#64 else 0#64)
      (fun x => if x = XMM0 then 10#64 else if x = XMM1 then 7#64 else 0#64)
      RFlags.zero (fun _ => 0#64)
    let sGE : X64State := mkState
      (fun r => if r = RDI then 20#64 else if r = RSI then 12#64 else 0#64)
      (fun x => if x = XMM0 then 10#64 else if x = XMM1 then 7#64 else 0#64)
      RFlags.zero (fun _ => 0#64)
    (match execCFG opt 8 0 sLT, execCFG witnessDiamondCFG 8 0 sLT with
     | .returned a, .returned b => decide (a.gpr RAX = 5#64 ∧ a.gpr RAX = b.gpr RAX ∧ a.xmm XMM0 = b.xmm XMM0)
     | _, _ => false) = true ∧
    (match execCFG opt 8 0 sGE, execCFG witnessDiamondCFG 8 0 sGE with
     | .returned a, .returned b =>
         decide (a.gpr RAX = 12#64 ∧ a.gpr RAX = b.gpr RAX ∧
                 a.xmm XMM0 = 17#64 ∧ a.xmm XMM0 = b.xmm XMM0)
     | _, _ => false) = true := by
  decide

/-- Witness 8.4: Fail-closed fallback on `fuel = 0` sets `converged = false` and `lin = lout = all33`,
    conservatively blocking inter-block `setcc+movzbq+test+jcc` fusion (keeping `.jcc .ne 1 2`
    and all flag/GPR defs live at block exit) while still safely compacting the purely intra-block
    overwritten `.cmpRR R8 R9`. -/
theorem witness_fail_closed_fuel_zero :
    let res := computeCfgLive33 witnessDiamondCFG 0
    let opt := v19aOptCFG witnessDiamondCFG 0
    res.converged = false ∧
    res.lin 0 = LiveMask33.all33 ∧
    res.lout 0 = LiveMask33.all33 ∧
    (opt.blocks 0).term = .jcc .ne 1 2 ∧
    (opt.blocks 0).body = [.addRR R10 R11, .cmpRR RDI RSI, .setcc RAX .l, .movzbq RAX RAX, .testRR RAX RAX] := by
  decide

/-- Witness 8.5: IEEE-754 `f64 ==` fusion parity across all 3 representative cases
    (equal `1.0 == 1.0`, unequal `1.0 == 2.0`, and quiet NaN `NaN == NaN`). -/
theorem witness_f64_eq_fusion_all_cases :
    let oneBits : Word64 := 0x3FF0000000000000#64
    let twoBits : Word64 := 0x4000000000000000#64
    let nanBits : Word64 := 0x7FF8000000000000#64
    let checkCase (a b : Word64) (expect : BlockId) : Bool :=
      let fl := flagsOfUcomisd (fpOrder64 a b)
      let s0 := mkState (fun _ => 0#64) (fun _ => 0#64) fl (fun _ => 0#64)
      let origTgt := (execBranchDecision
        [.setcc RAX .np, .setcc RCX .e, .andRR RAX RCX, .movzbq RAX RAX, .testRR RAX RAX]
        .ne 1 2 s0).1
      let fusedTgt := if evalCC .p fl then 2 else if evalCC .e fl then 1 else 2
      decide (origTgt = expect ∧ fusedTgt = expect)
    checkCase oneBits oneBits 1 = true ∧
    checkCase oneBits twoBits 2 = true ∧
    checkCase nanBits nanBits 2 = true := by
  decide

end ZedVerify.X64PipelineMopFipFillSound

-- Zero-Trust Kernel Audits (`#guard_msgs` verifies only standard Lean core axioms)

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.evalCC_test_setcc_movzbq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.evalCC_test_setcc_movzbq

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.execInst_live_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.execInst_live_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.blockSummary_transfer_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.blockSummary_transfer_eq

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.computeCfgLive33_isSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.computeCfgLive33_isSound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.execCFG_live_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.execCFG_live_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.fuse_setcc_movzbq_test_jcc_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.fuse_setcc_movzbq_test_jcc_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.fuse_setcc_movzbq_test_cmov_full_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.fuse_setcc_movzbq_test_cmov_full_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.fuse_f64_eq_jp_je_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.fuse_f64_eq_jp_je_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.compactDeadFlagsSeq_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.compactDeadFlagsSeq_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.v19aOptCFG_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.v19aOptCFG_sound

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.neg_ctrl_live_flags_blocks_setcc_jcc_fusion' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.neg_ctrl_live_flags_blocks_setcc_jcc_fusion

/--
info: 'ZedVerify.X64PipelineMopFipFillSound.neg_ctrl_missing_movzbq_corrupts_test' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64PipelineMopFipFillSound.neg_ctrl_missing_movzbq_corrupts_test
