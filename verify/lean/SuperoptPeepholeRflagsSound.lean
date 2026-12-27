/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Superoptimizer Peephole Rewrites — Register, RFLAGS, Perceus RC & `@cryptosafe`
  DOIT Non-Interference Preservation (`agy8a`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SuperoptPeepholeRflagsSound.lean
  Mirrors:
    - zed/backend/x64_full/superopt.zed
        (`x64_lower_add3`, `x64_lower_mul_const`, `x64_lower_shift_add_lea`,
         `x64_lower_bmi_idiom`, `x64_superopt_is_flag_killer`, `is_flag_neutral_op`,
         `x64_lower_doit_min`, `x64_lower_doit_max`, `x64_lower_doit_abs`)
    - zed/backend/x64_full/superopt_peephole_core.zed
        (`try_lower_x64_superopt_core`, `try_alu_imm_superopt`, `zero_vreg`,
         `emit_lea_sib_vreg`, `emit_double_vreg`, `cryptosafe` gates)
    - zed/backend/x64_full/x64_peephole.zed
    - zed/backend/x64_full/x64_peephole_ext.zed
        (`x64_peephole_ext_stream`, `try_rule_b`, `try_rule_c`, `try_rule_d`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Architectural x86-64 Machine Model, 5-Flag RFLAGS & Perceus RC Heap
      - 16-GPR register file (`Fin 16`), 64-bit / 32-bit / 8-bit `BitVec` words,
        byte-addressed linear memory, and Perceus reference-counted heap (`RcHeap`,
        `RcBalanced`, `MemSafe`)
      - Exact 5-flag `RFlags` (`ZF`, `SF`, `PF`, `CF`, `OF`) with Intel SDM Vol. 1
        §3.4.3.1 low-byte even parity (`parity8`) and all 16 condition codes (`evalCC`)
      - Exact flag-update semantics (`addFlags64`, `subFlags64`, `logicFlags64`,
        `logicFlags32`, `shlFlags64`, `shrFlags64`, `sarFlags64`, `imulFlags64`,
        `bzhiFlags64`)
      - Per-flag `FlagMask`, `LiveView`, and `StateObsEq` equivalence relations

    Part 2 — x86-64 Operational Semantics, `@cryptosafe` DOIT Trace Model & RC Safety
      - 26-instruction x86-64 subset (`X64Inst`) with `execInst` and `execSeq`
      - Intel DOIT (`@cryptosafe`) microarchitectural leakage trace (`LeakEvent`,
        `instLeak`, `seqLeak`, `instIsDoitSafe`, `progIsDoitSafe`)
      - Constant-time non-interference theorem (`doit_prog_noninterference`)
      - Perceus RC-balance and heap-invariance theorems (`execInst_preserves_rc`,
        `execSeq_preserves_rc`)

    Part 3 — `LEA` 3-Address `add` & Scale-3/5/9 Constant-Multiply Folding
      - 3-address `lea dst, [a + b*1 + disp]` (`lea_add3_sound_dead_flags`) and
        `RSP` base/index commutation (`lea_add3_comm_rsp`)
      - Base+disp `add`/`sub` via `lea` (`lea_base_disp_add_sound`, `lea_base_disp_sub_sound`)
      - Single-instruction `lea` scale-3/5/9 (`lea_mul3_sound`, `lea_mul5_sound`,
        `lea_mul9_sound`) and 2-step `lea; lea` / `lea; shl` chains
        (`*6, *10, *15, *18, *25, *27, *12, *20, *24, *36`)

    Part 4 — `xor32` Zeroing & `test r, r` Zero-Compare / Redundant-Test Elision
      - `xor32_self_zero_ext`, `xor32_self_flags`, `mov_zero_to_xor32_sound_iff_flags_dead`
      - `subFlags64_zero_eq_logicFlags64_self`, `cmp_zero_to_test_self_exact_eq`,
        `cmp_zero_to_test_self_all_cc_eq`
      - Redundant `test r, r` elision after logical ops (`redundant_test_after_logic_exact_eq`)
        and after `add`/`sub` when `CF` and `OF` are dead (`redundant_test_after_add_sound`)

    Part 5 — Shift+Mask Fusion Soundness
      - `shl + add -> lea [base + idx*2^s]` for `s ∈ {1, 2, 3}` (`shift_add_to_lea_sound`)
      - Double-mask fusion `and r, m1; and r, m2 -> and r, (m1 &&& m2)` (exact 5-flag eq)
      - 32-bit zero-extending mask `and r, u32 -> and32 r, u32` (`and64_to_and32_sound`)
      - Low-bit mask + shift-left commutation (`shl_and_commute_sound`)
      - Shift-left + shift-right bitfield clear -> `and` / `bzhi` (`shl_shr_to_mask_sound`,
        `shl_shr_to_bzhi_sound`)
      - Consecutive shift fusion `shl+shl` and `shr+shr` for `k1 + k2 < 64`

    Part 6 — Backward RFLAGS Liveness, Contextual Congruence & `@cryptosafe` Pass Driver
      - `instReadsFlags`, `instWritesFlags`, `instKillsAllFlags`, `liveFlagsBefore`, `liveFlagsSeq`
      - `execSeq_flag_liveness_sound` and `peephole_context_congruence`
      - Unified `PeepholeRule`, `PeepholeConfig`, `applyRule`, and `peepholePass`
      - Master Theorems: `peepholeRule_sound`, `peepholeRule_preserves_rc_balance`,
        `peepholeRule_preserves_cryptosafe`, `peepholePass_end_to_end_sound`

    Part 7 — Executable Negative-Control Counterexample Theorems (`¬ ...`)
      - 12 counterexamples proving necessity of RFLAGS liveness, shift-width bounds,
        zero-compare operands, `@cryptosafe` DOIT gating, and RC-register protection

    Part 8 — Kernel-Checked Positive Witnesses (`decide`) & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SuperoptPeepholeRflagsSound.lean
-/

namespace ZedVerify.SuperoptPeepholeRflagsSound

/-! ============================================================================
    Part 1: Architectural x86-64 Machine Model, 5-Flag RFLAGS & Perceus RC Heap
    ============================================================================ -/

/-- Architectural x86-64 general-purpose register index (`0..15`). -/
abbrev Reg := Fin 16

/-- 64-bit architectural word. -/
abbrev Word64 := BitVec 64

/-- 32-bit architectural word (for zero-extending 32-bit x86-64 operations). -/
abbrev Word32 := BitVec 32

/-- 8-bit architectural byte. -/
abbrev Byte := BitVec 8

/-- Canonical x86-64 GPR encodings matching `inst.zed`. -/
def RAX : Reg := ⟨0, by decide⟩
def RCX : Reg := ⟨1, by decide⟩
def RDX : Reg := ⟨2, by decide⟩
def RBX : Reg := ⟨3, by decide⟩
def RSP : Reg := ⟨4, by decide⟩
def RBP : Reg := ⟨5, by decide⟩
def RSI : Reg := ⟨6, by decide⟩
def RDI : Reg := ⟨7, by decide⟩
def R8  : Reg := ⟨8, by decide⟩
def R9  : Reg := ⟨9, by decide⟩
def R10 : Reg := ⟨10, by decide⟩
def R11 : Reg := ⟨11, by decide⟩
def R12 : Reg := ⟨12, by decide⟩
def R13 : Reg := ⟨13, by decide⟩
def R14 : Reg := ⟨14, by decide⟩
def R15 : Reg := ⟨15, by decide⟩

/-- The 5 architectural arithmetic/status flags in x86-64 `RFLAGS`. -/
structure RFlags where
  zf : Bool  -- Zero Flag (bit 6)
  sf : Bool  -- Sign Flag (bit 7)
  pf : Bool  -- Parity Flag (bit 2): even parity of least-significant byte
  cf : Bool  -- Carry Flag (bit 0)
  of : Bool  -- Overflow Flag (bit 11)
  deriving DecidableEq, Repr

/-- Extract the least-significant byte of a 64-bit word. -/
def lowByte64 (x : Word64) : Byte := x.truncate 8

/-- Extract the least-significant byte of a 32-bit word. -/
def lowByte32 (x : Word32) : Byte := x.truncate 8

/-- Intel SDM Vol. 1 §3.4.3.1 even parity of the low 8 bits (`PF = 1` iff popcount is even). -/
def parity8 (b : Byte) : Bool :=
  let b0 := b.getLsbD 0
  let b1 := b.getLsbD 1
  let b2 := b.getLsbD 2
  let b3 := b.getLsbD 3
  let b4 := b.getLsbD 4
  let b5 := b.getLsbD 5
  let b6 := b.getLsbD 6
  let b7 := b.getLsbD 7
  !(xor (xor (xor b0 b1) (xor b2 b3)) (xor (xor b4 b5) (xor b6 b7)))

/-- Sign bit (bit 63) of a 64-bit word. -/
def msb64 (x : Word64) : Bool := x.getLsbD 63

/-- Sign bit (bit 31) of a 32-bit word. -/
def msb32 (x : Word32) : Bool := x.getLsbD 31

/-- Exact `RFLAGS` produced by 64-bit `add a, b`. -/
def addFlags64 (a b : Word64) : RFlags :=
  let r := a + b
  let cf := decide (a.toNat + b.toNat ≥ 2 ^ 64)
  let of := (msb64 a == msb64 b) && (msb64 r != msb64 a)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := cf
    of := of }

/-- Exact `RFLAGS` produced by 64-bit `sub a, b` / `cmp a, b`. -/
def subFlags64 (a b : Word64) : RFlags :=
  let r := a - b
  let cf := decide (a.toNat < b.toNat)
  let of := (msb64 a != msb64 b) && (msb64 r != msb64 a)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := cf
    of := of }

/-- Exact `RFLAGS` produced by 64-bit logical instructions (`and`, `or`, `xor`, `test`).
    `CF` and `OF` are unconditionally cleared. -/
def logicFlags64 (r : Word64) : RFlags :=
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := false
    of := false }

/-- Exact `RFLAGS` produced by 32-bit logical instructions (`xor32`, `and32`).
    `ZF`, `SF`, `PF` reflect the 32-bit result; `CF` and `OF` are cleared. -/
def logicFlags32 (r : Word32) : RFlags :=
  { zf := decide (r == 0#32)
    sf := msb32 r
    pf := parity8 (lowByte32 r)
    cf := false
    of := false }

/-- Exact `RFLAGS` produced by 64-bit `shl dst, cnt` (with count masked mod 64).
    When effective count is 0, `RFLAGS` are unchanged (`prev`). -/
def shlFlags64 (prev : RFlags) (a : Word64) (cnt : Nat) : RFlags :=
  let k := cnt % 64
  if k == 0 then prev
  else
    let r := a <<< k
    let cf := a.getLsbD (64 - k)
    let of := if k == 1 then xor (msb64 r) cf else prev.of
    { zf := decide (r == 0#64)
      sf := msb64 r
      pf := parity8 (lowByte64 r)
      cf := cf
      of := of }

/-- Exact `RFLAGS` produced by 64-bit logical `shr dst, cnt` (count masked mod 64).
    When effective count is 0, `RFLAGS` are unchanged (`prev`). -/
def shrFlags64 (prev : RFlags) (a : Word64) (cnt : Nat) : RFlags :=
  let k := cnt % 64
  if k == 0 then prev
  else
    let r := a >>> k
    let cf := a.getLsbD (k - 1)
    let of := if k == 1 then msb64 a else prev.of
    { zf := decide (r == 0#64)
      sf := msb64 r
      pf := parity8 (lowByte64 r)
      cf := cf
      of := of }

/-- Exact `RFLAGS` produced by 64-bit arithmetic `sar dst, cnt` (count masked mod 64). -/
def sarFlags64 (prev : RFlags) (a : Word64) (cnt : Nat) : RFlags :=
  let k := cnt % 64
  if k == 0 then prev
  else
    let r := BitVec.sshiftRight a k
    let cf := a.getLsbD (k - 1)
    let of := if k == 1 then false else prev.of
    { zf := decide (r == 0#64)
      sf := msb64 r
      pf := parity8 (lowByte64 r)
      cf := cf
      of := of }

/-- Exact `RFLAGS` produced by 64-bit signed `imul dst, src, imm`.
    `CF = OF = 1` iff the full 128-bit signed product does not sign-extend from 64 bits. -/
def imulFlags64 (a b : Word64) : RFlags :=
  let prod128 : BitVec 128 := a.signExtend 128 * b.signExtend 128
  let low64 : Word64 := prod128.truncate 64
  let ovf := decide (low64.signExtend 128 != prod128)
  { zf := decide (low64 == 0#64)
    sf := msb64 low64
    pf := parity8 (lowByte64 low64)
    cf := ovf
    of := ovf }

/-- Exact `RFLAGS` produced by BMI2 `bzhi dst, src, idx`.
    `CF = 1` iff `(idx & 0xFF) ≥ 64`; `OF = 0`; `ZF`, `SF` reflect result. -/
def bzhiFlags64 (src idx : Word64) : RFlags :=
  let n := (idx.truncate 8).toNat
  let r : Word64 := if n ≥ 64 then src else src &&& ((1#64 <<< n) - 1#64)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := decide (n ≥ 64)
    of := false }

/-- All 16 architectural x86-64 condition codes (`0x0..0xF`). -/
inductive CC where
  | o | no | b | nb | e | ne | be | a
  | s | ns | p | np | l | ge | le | g
  deriving DecidableEq, Repr

/-- Exact x86-64 condition-code evaluation from `RFlags`. -/
def evalCC (cc : CC) (f : RFlags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .nb => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .p  => f.pf
  | .np => !f.pf
  | .l  => xor f.sf f.of
  | .ge => !(xor f.sf f.of)
  | .le => f.zf || (xor f.sf f.of)
  | .g  => !f.zf && !(xor f.sf f.of)

/-- Per-flag liveness bitmask over the 5 arithmetic flags in `RFLAGS`. -/
structure FlagMask where
  zf : Bool
  sf : Bool
  pf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

namespace FlagMask

def none : FlagMask := ⟨false, false, false, false, false⟩
def all  : FlagMask := ⟨true,  true,  true,  true,  true⟩
def zsp  : FlagMask := ⟨true,  true,  true,  false, false⟩

def union (a b : FlagMask) : FlagMask :=
  ⟨a.zf || b.zf, a.sf || b.sf, a.pf || b.pf, a.cf || b.cf, a.of || b.of⟩

def diff (a b : FlagMask) : FlagMask :=
  ⟨a.zf && !b.zf, a.sf && !b.sf, a.pf && !b.pf, a.cf && !b.cf, a.of && !b.of⟩

def sub (a b : FlagMask) : Prop :=
  (a.zf = true → b.zf = true) ∧
  (a.sf = true → b.sf = true) ∧
  (a.pf = true → b.pf = true) ∧
  (a.cf = true → b.cf = true) ∧
  (a.of = true → b.of = true)

theorem sub_refl (a : FlagMask) : sub a a :=
  ⟨id, id, id, id, id⟩

theorem none_sub (a : FlagMask) : sub none a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

theorem sub_all (a : FlagMask) : sub a all := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;> rfl

theorem union_none_right (a : FlagMask) : union a none = a := by
  cases a; simp [union, none]

theorem diff_all_right (a : FlagMask) : diff a all = none := by
  cases a; simp [diff, all, none]

end FlagMask

/-- Flags needed to evaluate a given x86-64 condition code `cc`. -/
def ccReadsFlags (cc : CC) : FlagMask :=
  match cc with
  | .o  | .no => ⟨false, false, false, false, true⟩
  | .b  | .nb => ⟨false, false, false, true,  false⟩
  | .e  | .ne => ⟨true,  false, false, false, false⟩
  | .be | .a  => ⟨true,  false, false, true,  false⟩
  | .s  | .ns => ⟨false, true,  false, false, false⟩
  | .p  | .np => ⟨false, false, true,  false, false⟩
  | .l  | .ge => ⟨false, true,  false, false, true⟩
  | .le | .g  => ⟨true,  true,  false, false, true⟩

/-- Two `RFlags` records agree on every flag marked live in `m`. -/
def FlagsEqOn (m : FlagMask) (f1 f2 : RFlags) : Prop :=
  (m.zf = true → f1.zf = f2.zf) ∧
  (m.sf = true → f1.sf = f2.sf) ∧
  (m.pf = true → f1.pf = f2.pf) ∧
  (m.cf = true → f1.cf = f2.cf) ∧
  (m.of = true → f1.of = f2.of)

theorem FlagsEqOn.refl (m : FlagMask) (f : RFlags) : FlagsEqOn m f f :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem FlagsEqOn.symm {m : FlagMask} {f1 f2 : RFlags} (h : FlagsEqOn m f1 f2) :
    FlagsEqOn m f2 f1 :=
  ⟨fun hz => (h.1 hz).symm, fun hs => (h.2.1 hs).symm, fun hp => (h.2.2.1 hp).symm,
   fun hc => (h.2.2.2.1 hc).symm, fun ho => (h.2.2.2.2 ho).symm⟩

theorem FlagsEqOn.trans {m : FlagMask} {f1 f2 f3 : RFlags}
    (h12 : FlagsEqOn m f1 f2) (h23 : FlagsEqOn m f2 f3) : FlagsEqOn m f1 f3 :=
  ⟨fun hz => (h12.1 hz).trans (h23.1 hz),
   fun hs => (h12.2.1 hs).trans (h23.2.1 hs),
   fun hp => (h12.2.2.1 hp).trans (h23.2.2.1 hp),
   fun hc => (h12.2.2.2.1 hc).trans (h23.2.2.2.1 hc),
   fun ho => (h12.2.2.2.2 ho).trans (h23.2.2.2.2 ho)⟩

theorem FlagsEqOn.mono {m1 m2 : FlagMask} {f1 f2 : RFlags}
    (hsub : FlagMask.sub m1 m2) (h : FlagsEqOn m2 f1 f2) : FlagsEqOn m1 f1 f2 :=
  ⟨fun hz => h.1 (hsub.1 hz),
   fun hs => h.2.1 (hsub.2.1 hs),
   fun hp => h.2.2.1 (hsub.2.2.1 hp),
   fun hc => h.2.2.2.1 (hsub.2.2.2.1 hc),
   fun ho => h.2.2.2.2 (hsub.2.2.2.2 ho)⟩

theorem FlagsEqOn.of_eq {m : FlagMask} {f1 f2 : RFlags} (h : f1 = f2) :
    FlagsEqOn m f1 f2 := by
  subst h; exact FlagsEqOn.refl m f1

theorem FlagsEqOn.none_any (f1 f2 : RFlags) : FlagsEqOn FlagMask.none f1 f2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

theorem FlagsEqOn.all_iff_eq (f1 f2 : RFlags) :
    FlagsEqOn FlagMask.all f1 f2 ↔ f1 = f2 := by
  constructor
  · intro h
    cases f1; cases f2
    have h1 := h.1 rfl
    have h2 := h.2.1 rfl
    have h3 := h.2.2.1 rfl
    have h4 := h.2.2.2.1 rfl
    have h5 := h.2.2.2.2 rfl
    dsimp at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl
  · exact FlagsEqOn.of_eq

theorem evalCC_eq_of_flagsEqOn {cc : CC} {f1 f2 : RFlags}
    (h : FlagsEqOn (ccReadsFlags cc) f1 f2) :
    evalCC cc f1 = evalCC cc f2 := by
  cases cc <;> simp only [evalCC, ccReadsFlags] at h ⊢
  · exact h.2.2.2.2 rfl
  · rw [h.2.2.2.2 rfl]
  · exact h.2.2.2.1 rfl
  · rw [h.2.2.2.1 rfl]
  · exact h.1 rfl
  · rw [h.1 rfl]
  · rw [h.2.2.2.1 rfl, h.1 rfl]
  · rw [h.2.2.2.1 rfl, h.1 rfl]
  · exact h.2.1 rfl
  · rw [h.2.1 rfl]
  · exact h.2.2.1 rfl
  · rw [h.2.2.1 rfl]
  · rw [h.2.1 rfl, h.2.2.2.2 rfl]
  · rw [h.2.1 rfl, h.2.2.2.2 rfl]
  · rw [h.1 rfl, h.2.1 rfl, h.2.2.2.2 rfl]
  · rw [h.1 rfl, h.2.1 rfl, h.2.2.2.2 rfl]

/-- Perceus reference-counted heap model: maps heap object addresses (`Word64`) to
    their live reference count (`0` means freed / unallocated). -/
abbrev RcHeap := Word64 → Nat

/-- Architectural x86-64 machine state with Perceus RC tracking. -/
structure CpuState where
  regs   : Reg → Word64
  flags  : RFlags
  mem    : Word64 → Byte
  rcHeap : RcHeap
  rcRegs : Reg → Bool

/-- Count how many RC-tracked registers currently hold pointer `addr`. -/
def countRcRegRefs (st : CpuState) (addr : Word64) : Nat :=
  (List.finRange 16).foldl
    (fun acc r => if st.rcRegs r && decide (st.regs r == addr) then acc + 1 else acc) 0

/-- Perceus RC-balance invariant: for every heap address `addr`, the heap's live reference
    count equals the number of RC-tracked registers referencing `addr` plus external roots. -/
def RcBalanced (extRoots : Word64 → Nat) (st : CpuState) : Prop :=
  ∀ addr : Word64, st.rcHeap addr = countRcRegRefs st addr + extRoots addr

/-- Memory safety invariant: every RC-tracked register points to a live (non-zero RC)
    heap object, preventing use-after-free. -/
def MemSafe (st : CpuState) : Prop :=
  ∀ r : Reg, st.rcRegs r = true → st.rcHeap (st.regs r) > 0

/-- Updating a register `r` in `CpuState` (leaving `flags`, `mem`, `rcHeap`, `rcRegs` unchanged). -/
def CpuState.setReg (st : CpuState) (r : Reg) (v : Word64) : CpuState :=
  { st with regs := fun r' => if r' == r then v else st.regs r' }

/-- Updating `RFLAGS` in `CpuState`. -/
def CpuState.setFlags (st : CpuState) (f : RFlags) : CpuState :=
  { st with flags := f }

/-- Updating both a register `r` and `RFLAGS` in `CpuState`. -/
def CpuState.setRegFlags (st : CpuState) (r : Reg) (v : Word64) (f : RFlags) : CpuState :=
  { st with
    regs := fun r' => if r' == r then v else st.regs r'
    flags := f }

@[simp] theorem CpuState.setReg_same (st : CpuState) (r : Reg) (v : Word64) :
    (st.setReg r v).regs r = v := by
  simp [CpuState.setReg]

@[simp] theorem CpuState.setReg_other (st : CpuState) (r r' : Reg) (v : Word64)
    (h : r' ≠ r) : (st.setReg r v).regs r' = st.regs r' := by
  simp [CpuState.setReg, h]

@[simp] theorem CpuState.setRegFlags_same (st : CpuState) (r : Reg) (v : Word64) (f : RFlags) :
    (st.setRegFlags r v f).regs r = v := by
  simp [CpuState.setRegFlags]

@[simp] theorem CpuState.setRegFlags_other (st : CpuState) (r r' : Reg) (v : Word64) (f : RFlags)
    (h : r' ≠ r) : (st.setRegFlags r v f).regs r' = st.regs r' := by
  simp [CpuState.setRegFlags, h]

/-- Updating a non-RC-tracked register preserves `countRcRegRefs` for all heap addresses. -/
theorem countRcRegRefs_setReg_nonRc (st : CpuState) (dst : Reg) (v : Word64) (f : RFlags)
    (hNonRc : st.rcRegs dst = false) (addr : Word64) :
    countRcRegRefs (st.setRegFlags dst v f) addr = countRcRegRefs st addr := by
  unfold countRcRegRefs
  have hfn : ∀ l : List Reg, ∀ acc : Nat,
      l.foldl (fun acc r => if (st.setRegFlags dst v f).rcRegs r &&
          decide ((st.setRegFlags dst v f).regs r == addr) then acc + 1 else acc) acc =
      l.foldl (fun acc r => if st.rcRegs r && decide (st.regs r == addr) then acc + 1 else acc) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep :
          (if (st.setRegFlags dst v f).rcRegs r &&
              decide ((st.setRegFlags dst v f).regs r == addr) then acc + 1 else acc) =
          (if st.rcRegs r && decide (st.regs r == addr) then acc + 1 else acc) := by
        by_cases hr : r = dst
        · subst hr
          simp [CpuState.setRegFlags, hNonRc]
        · simp [CpuState.setRegFlags, hr]
      rw [hstep]
      exact ih _
  exact hfn (List.finRange 16) 0

/-- Updating a non-RC-tracked register preserves Perceus `RcBalanced`. -/
theorem rcBalanced_setRegFlags_nonRc (extRoots : Word64 → Nat) (st : CpuState)
    (dst : Reg) (v : Word64) (f : RFlags)
    (hBal : RcBalanced extRoots st) (hNonRc : st.rcRegs dst = false) :
    RcBalanced extRoots (st.setRegFlags dst v f) := by
  intro addr
  change st.rcHeap addr = countRcRegRefs (st.setRegFlags dst v f) addr + extRoots addr
  rw [countRcRegRefs_setReg_nonRc st dst v f hNonRc addr]
  exact hBal addr

/-- Updating a non-RC-tracked register preserves `MemSafe`. -/
theorem memSafe_setRegFlags_nonRc (st : CpuState) (dst : Reg) (v : Word64) (f : RFlags)
    (hSafe : MemSafe st) (hNonRc : st.rcRegs dst = false) :
    MemSafe (st.setRegFlags dst v f) := by
  intro r hr
  have hne : r ≠ dst := by
    intro heq; subst heq; simp [CpuState.setRegFlags, hNonRc] at hr
  change st.rcHeap ((st.setRegFlags dst v f).regs r) > 0
  rw [CpuState.setRegFlags_other st dst r v f hne]
  exact hSafe r hr

/-- Observation specification: which registers and which `RFLAGS` bits are live/observable. -/
structure LiveView where
  liveRegs  : Reg → Bool
  liveFlags : FlagMask

/-- Full-register observation with a given live `FlagMask`. -/
def LiveView.allRegs (fm : FlagMask) : LiveView :=
  { liveRegs := fun _ => true, liveFlags := fm }

/-- Observational equivalence between two `CpuState`s under a `LiveView`. -/
def StateObsEq (lv : LiveView) (s1 s2 : CpuState) : Prop :=
  (∀ r : Reg, lv.liveRegs r = true → s1.regs r = s2.regs r) ∧
  FlagsEqOn lv.liveFlags s1.flags s2.flags ∧
  s1.mem = s2.mem ∧
  s1.rcHeap = s2.rcHeap ∧
  s1.rcRegs = s2.rcRegs

theorem StateObsEq.refl (lv : LiveView) (s : CpuState) : StateObsEq lv s s :=
  ⟨fun _ _ => rfl, FlagsEqOn.refl _ _, rfl, rfl, rfl⟩

theorem StateObsEq.symm {lv : LiveView} {s1 s2 : CpuState} (h : StateObsEq lv s1 s2) :
    StateObsEq lv s2 s1 :=
  ⟨fun r hr => (h.1 r hr).symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem StateObsEq.trans {lv : LiveView} {s1 s2 s3 : CpuState}
    (h12 : StateObsEq lv s1 s2) (h23 : StateObsEq lv s2 s3) : StateObsEq lv s1 s3 :=
  ⟨fun r hr => (h12.1 r hr).trans (h23.1 r hr),
   h12.2.1.trans h23.2.1,
   h12.2.2.1.trans h23.2.2.1,
   h12.2.2.2.1.trans h23.2.2.2.1,
   h12.2.2.2.2.trans h23.2.2.2.2⟩

theorem StateObsEq.of_eq {lv : LiveView} {s1 s2 : CpuState} (h : s1 = s2) :
    StateObsEq lv s1 s2 := by
  subst h; exact StateObsEq.refl lv s1

/-! ============================================================================
    Part 2: x86-64 Operational Semantics, `@cryptosafe` DOIT Trace Model & RC Safety
    ============================================================================ -/

/-- SIB scale factor in x86-64 `LEA` addressing (`1, 2, 4, 8`). -/
inductive Scale where
  | s1 | s2 | s4 | s8
  deriving DecidableEq, Repr

/-- Numeric multiplier for a SIB scale factor. -/
def Scale.factor : Scale → Word64
  | .s1 => 1#64
  | .s2 => 2#64
  | .s4 => 4#64
  | .s8 => 8#64

/-- Shift amount corresponding to a SIB scale factor (`0, 1, 2, 3`). -/
def Scale.shift : Scale → Nat
  | .s1 => 0
  | .s2 => 1
  | .s4 => 2
  | .s8 => 3

/-- x86-64 instruction subset covering all superoptimizer peephole rewrite families,
    BMI2 bitfield ops, branchless DOIT `CMOVcc`/`SETcc`, and a non-DOIT branch model. -/
inductive X64Inst where
  | movRI       (dst : Reg) (imm : Word64)
  | movRR       (dst src : Reg)
  | xor32RR     (dst src : Reg)
  | addRR       (dst src : Reg)
  | addRI       (dst : Reg) (imm : Word64)
  | subRR       (dst src : Reg)
  | subRI       (dst : Reg) (imm : Word64)
  | andRR       (dst src : Reg)
  | andRI       (dst : Reg) (imm : Word64)
  | and32RI     (dst : Reg) (imm : Word32)
  | orRR        (dst src : Reg)
  | xorRR       (dst src : Reg)
  | imulRI      (dst src : Reg) (imm : Word64)
  | cmpRR       (lhs rhs : Reg)
  | cmpRI       (lhs : Reg) (imm : Word64)
  | testRR      (lhs rhs : Reg)
  | shlRI       (dst : Reg) (cnt : Nat)
  | shrRI       (dst : Reg) (cnt : Nat)
  | sarRI       (dst : Reg) (cnt : Nat)
  | bzhi        (dst src idx : Reg)
  | leaSib      (dst base idx : Reg) (sc : Scale) (disp : Word64)
  | leaBaseDisp (dst base : Reg) (disp : Word64)
  | cmovCC      (cc : CC) (dst src : Reg)
  | setCC       (cc : CC) (dst : Reg)
  | branchOnReg (cond : Reg)  -- non-DOIT secret-dependent control-flow branch
  | nop
  deriving DecidableEq, Repr

/-- Single-instruction architectural operational semantics (`execInst`). -/
def execInst (st : CpuState) : X64Inst → CpuState
  | .movRI dst imm =>
      st.setReg dst imm
  | .movRR dst src =>
      st.setReg dst (st.regs src)
  | .xor32RR dst src =>
      let r32 : Word32 := (st.regs dst).truncate 32 ^^^ (st.regs src).truncate 32
      st.setRegFlags dst (r32.zeroExtend 64) (logicFlags32 r32)
  | .addRR dst src =>
      let a := st.regs dst
      let b := st.regs src
      st.setRegFlags dst (a + b) (addFlags64 a b)
  | .addRI dst imm =>
      let a := st.regs dst
      st.setRegFlags dst (a + imm) (addFlags64 a imm)
  | .subRR dst src =>
      let a := st.regs dst
      let b := st.regs src
      st.setRegFlags dst (a - b) (subFlags64 a b)
  | .subRI dst imm =>
      let a := st.regs dst
      st.setRegFlags dst (a - imm) (subFlags64 a imm)
  | .andRR dst src =>
      let r := st.regs dst &&& st.regs src
      st.setRegFlags dst r (logicFlags64 r)
  | .andRI dst imm =>
      let r := st.regs dst &&& imm
      st.setRegFlags dst r (logicFlags64 r)
  | .and32RI dst imm =>
      let r32 : Word32 := (st.regs dst).truncate 32 &&& imm
      st.setRegFlags dst (r32.zeroExtend 64) (logicFlags32 r32)
  | .orRR dst src =>
      let r := st.regs dst ||| st.regs src
      st.setRegFlags dst r (logicFlags64 r)
  | .xorRR dst src =>
      let r := st.regs dst ^^^ st.regs src
      st.setRegFlags dst r (logicFlags64 r)
  | .imulRI dst src imm =>
      let a := st.regs src
      st.setRegFlags dst (a * imm) (imulFlags64 a imm)
  | .cmpRR lhs rhs =>
      st.setFlags (subFlags64 (st.regs lhs) (st.regs rhs))
  | .cmpRI lhs imm =>
      st.setFlags (subFlags64 (st.regs lhs) imm)
  | .testRR lhs rhs =>
      st.setFlags (logicFlags64 (st.regs lhs &&& st.regs rhs))
  | .shlRI dst cnt =>
      let a := st.regs dst
      let k := cnt % 64
      st.setRegFlags dst (a <<< k) (shlFlags64 st.flags a cnt)
  | .shrRI dst cnt =>
      let a := st.regs dst
      let k := cnt % 64
      st.setRegFlags dst (a >>> k) (shrFlags64 st.flags a cnt)
  | .sarRI dst cnt =>
      let a := st.regs dst
      let k := cnt % 64
      st.setRegFlags dst (BitVec.sshiftRight a k) (sarFlags64 st.flags a cnt)
  | .bzhi dst src idx =>
      let s := st.regs src
      let i := st.regs idx
      let n := (i.truncate 8).toNat
      let r : Word64 := if n ≥ 64 then s else s &&& ((1#64 <<< n) - 1#64)
      st.setRegFlags dst r (bzhiFlags64 s i)
  | .leaSib dst base idx sc disp =>
      let addr := st.regs base + st.regs idx * sc.factor + disp
      st.setReg dst addr
  | .leaBaseDisp dst base disp =>
      st.setReg dst (st.regs base + disp)
  | .cmovCC cc dst src =>
      if evalCC cc st.flags then st.setReg dst (st.regs src) else st
  | .setCC cc dst =>
      let v : Word64 := if evalCC cc st.flags then 1#64 else 0#64
      st.setReg dst v
  | .branchOnReg _ =>
      st
  | .nop =>
      st

/-- Multi-instruction operational semantics (`execSeq`). -/
def execSeq (st : CpuState) (prog : List X64Inst) : CpuState :=
  prog.foldl execInst st

@[simp] theorem execSeq_nil (st : CpuState) : execSeq st [] = st := rfl

@[simp] theorem execSeq_cons (st : CpuState) (i : X64Inst) (rest : List X64Inst) :
    execSeq st (i :: rest) = execSeq (execInst st i) rest := rfl

theorem execSeq_append (st : CpuState) (p1 p2 : List X64Inst) :
    execSeq st (p1 ++ p2) = execSeq (execSeq st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execSeq_cons]
    exact ih (execInst st i)

/-- Every instruction in our superopt subset leaves linear memory and `rcHeap`/`rcRegs`
    strictly unchanged. -/
theorem execInst_mem_rc_eq (st : CpuState) (i : X64Inst) :
    (execInst st i).mem = st.mem ∧
    (execInst st i).rcHeap = st.rcHeap ∧
    (execInst st i).rcRegs = st.rcRegs := by
  cases i <;> simp [execInst, CpuState.setReg, CpuState.setFlags, CpuState.setRegFlags]
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem execSeq_mem_rc_eq (st : CpuState) (prog : List X64Inst) :
    (execSeq st prog).mem = st.mem ∧
    (execSeq st prog).rcHeap = st.rcHeap ∧
    (execSeq st prog).rcRegs = st.rcRegs := by
  induction prog generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i rest ih =>
    simp only [execSeq_cons]
    have h1 := execInst_mem_rc_eq st i
    have h2 := ih (execInst st i)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Destination register written by an instruction (if any). -/
def instWrittenReg : X64Inst → Option Reg
  | .movRI dst _          => some dst
  | .movRR dst _          => some dst
  | .xor32RR dst _        => some dst
  | .addRR dst _          => some dst
  | .addRI dst _          => some dst
  | .subRR dst _          => some dst
  | .subRI dst _          => some dst
  | .andRR dst _          => some dst
  | .andRI dst _          => some dst
  | .and32RI dst _        => some dst
  | .orRR dst _           => some dst
  | .xorRR dst _          => some dst
  | .imulRI dst _ _       => some dst
  | .cmpRR _ _            => none
  | .cmpRI _ _            => none
  | .testRR _ _           => none
  | .shlRI dst _          => some dst
  | .shrRI dst _          => some dst
  | .sarRI dst _          => some dst
  | .bzhi dst _ _         => some dst
  | .leaSib dst _ _ _ _   => some dst
  | .leaBaseDisp dst _ _  => some dst
  | .cmovCC _ dst _       => some dst
  | .setCC _ dst          => some dst
  | .branchOnReg _        => none
  | .nop                  => none

/-- Predicate asserting an instruction does not write any RC-tracked register. -/
def instSafeForRc (rcRegs : Reg → Bool) (i : X64Inst) : Prop :=
  match instWrittenReg i with
  | none     => True
  | some dst => rcRegs dst = false

/-- Predicate asserting a whole instruction sequence never overwrites any RC-tracked register. -/
def progSafeForRc (rcRegs : Reg → Bool) (prog : List X64Inst) : Prop :=
  ∀ i ∈ prog, instSafeForRc rcRegs i

private theorem setReg_eq_setRegFlags (st : CpuState) (r : Reg) (v : Word64) :
    st.setReg r v = st.setRegFlags r v st.flags := rfl

/-- Single-instruction Perceus RC conservation: any instruction whose destination is not
    RC-tracked preserves both `RcBalanced` and `MemSafe`. -/
theorem execInst_preserves_rc (extRoots : Word64 → Nat) (st : CpuState) (i : X64Inst)
    (hBal : RcBalanced extRoots st) (hSafe : MemSafe st)
    (hRc : instSafeForRc st.rcRegs i) :
    RcBalanced extRoots (execInst st i) ∧ MemSafe (execInst st i) := by
  cases i with
  | movRI dst imm =>
      simp only [execInst, setReg_eq_setRegFlags]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst imm st.flags hBal hRc,
             memSafe_setRegFlags_nonRc st dst imm st.flags hSafe hRc⟩
  | movRR dst src =>
      simp only [execInst, setReg_eq_setRegFlags]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst (st.regs src) st.flags hBal hRc,
             memSafe_setRegFlags_nonRc st dst (st.regs src) st.flags hSafe hRc⟩
  | xor32RR dst src =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | addRR dst src =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | addRI dst imm =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | subRR dst src =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | subRI dst imm =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | andRR dst src =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | andRI dst imm =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | and32RI dst imm =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | orRR dst src =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | xorRR dst src =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | imulRI dst src imm =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | cmpRR lhs rhs =>
      exact ⟨hBal, hSafe⟩
  | cmpRI lhs imm =>
      exact ⟨hBal, hSafe⟩
  | testRR lhs rhs =>
      exact ⟨hBal, hSafe⟩
  | shlRI dst cnt =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | shrRI dst cnt =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | sarRI dst cnt =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | bzhi dst src idx =>
      simp only [execInst]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ _ hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ _ hSafe hRc⟩
  | leaSib dst base idx sc disp =>
      simp only [execInst, setReg_eq_setRegFlags]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ st.flags hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ st.flags hSafe hRc⟩
  | leaBaseDisp dst base disp =>
      simp only [execInst, setReg_eq_setRegFlags]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ st.flags hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ st.flags hSafe hRc⟩
  | cmovCC cc dst src =>
      simp only [execInst]
      split
      · rw [setReg_eq_setRegFlags]
        exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ st.flags hBal hRc,
               memSafe_setRegFlags_nonRc st dst _ st.flags hSafe hRc⟩
      · exact ⟨hBal, hSafe⟩
  | setCC cc dst =>
      simp only [execInst, setReg_eq_setRegFlags]
      exact ⟨rcBalanced_setRegFlags_nonRc extRoots st dst _ st.flags hBal hRc,
             memSafe_setRegFlags_nonRc st dst _ st.flags hSafe hRc⟩
  | branchOnReg _ =>
      exact ⟨hBal, hSafe⟩
  | nop =>
      exact ⟨hBal, hSafe⟩

/-- Multi-instruction Perceus RC conservation and memory safety. -/
theorem execSeq_preserves_rc (extRoots : Word64 → Nat) (st : CpuState) (prog : List X64Inst)
    (hBal : RcBalanced extRoots st) (hSafe : MemSafe st)
    (hRc : progSafeForRc st.rcRegs prog) :
    RcBalanced extRoots (execSeq st prog) ∧ MemSafe (execSeq st prog) := by
  induction prog generalizing st with
  | nil => exact ⟨hBal, hSafe⟩
  | cons i rest ih =>
    simp only [execSeq_cons]
    have h1 := execInst_preserves_rc extRoots st i hBal hSafe (hRc i (List.Mem.head rest))
    have hEq := (execInst_mem_rc_eq st i).2.2
    apply ih (execInst st i) h1.1 h1.2
    intro j hj
    rw [hEq]
    exact hRc j (List.Mem.tail i hj)

/-! ### `@cryptosafe` Intel DOIT (Data Operand Independent Timing) Trace Model -/

/-- Microarchitectural side-channel observation emitted per instruction execution. -/
inductive LeakEvent where
  | doitStep    (opTag : Nat)
  | branchTaken (taken : Bool)
  deriving DecidableEq, Repr

/-- Opcode tag for constant-time trace logging. -/
def instOpTag : X64Inst → Nat
  | .movRI _ _          => 1
  | .movRR _ _          => 2
  | .xor32RR _ _        => 3
  | .addRR _ _          => 4
  | .addRI _ _          => 5
  | .subRR _ _          => 6
  | .subRI _ _          => 7
  | .andRR _ _          => 8
  | .andRI _ _          => 9
  | .and32RI _ _        => 10
  | .orRR _ _           => 11
  | .xorRR _ _          => 12
  | .imulRI _ _ _       => 13
  | .cmpRR _ _          => 14
  | .cmpRI _ _          => 15
  | .testRR _ _         => 16
  | .shlRI _ _          => 17
  | .shrRI _ _          => 18
  | .sarRI _ _          => 19
  | .bzhi _ _ _         => 20
  | .leaSib _ _ _ _ _   => 21
  | .leaBaseDisp _ _ _  => 22
  | .cmovCC _ _ _       => 23
  | .setCC _ _          => 24
  | .branchOnReg _      => 25
  | .nop                => 26

/-- Intel DOIT safety predicate (`isa_inst_is_doit_safe` in `zed/backend/x64_full/isa_tiers.zed`). -/
def instIsDoitSafe : X64Inst → Bool
  | .branchOnReg _ => false
  | _              => true

/-- Program-level DOIT safety predicate. -/
def progIsDoitSafe (prog : List X64Inst) : Bool :=
  prog.all instIsDoitSafe

/-- Single-instruction microarchitectural leakage event. -/
def instLeak (st : CpuState) : X64Inst → LeakEvent
  | .branchOnReg cond => .branchTaken (decide (st.regs cond != 0#64))
  | i                 => .doitStep (instOpTag i)

/-- Program-level microarchitectural leakage trace. -/
def seqLeak : CpuState → List X64Inst → List LeakEvent
  | _, []         => []
  | st, i :: rest => instLeak st i :: seqLeak (execInst st i) rest

theorem seqLeak_append (st : CpuState) (p1 p2 : List X64Inst) :
    seqLeak st (p1 ++ p2) = seqLeak st p1 ++ seqLeak (execSeq st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, seqLeak, execSeq_cons, ih]

/-- Any DOIT-safe instruction emits a leakage event completely independent of machine state. -/
theorem doit_inst_leak_indep (s1 s2 : CpuState) (i : X64Inst)
    (hDoit : instIsDoitSafe i = true) :
    instLeak s1 i = instLeak s2 i := by
  cases i <;> simp [instIsDoitSafe, instLeak] at hDoit ⊢

/-- Theorem 2.1 (Constant-Time Non-Interference under Intel DOIT / `@cryptosafe`):
    Any DOIT-safe instruction sequence emits the exact same microarchitectural leakage
    trace on ANY two machine states `s1, s2` (even when secret registers differ arbitrarily). -/
theorem doit_prog_noninterference (s1 s2 : CpuState) (prog : List X64Inst)
    (hDoit : progIsDoitSafe prog = true) :
    seqLeak s1 prog = seqLeak s2 prog := by
  induction prog generalizing s1 s2 with
  | nil => rfl
  | cons i rest ih =>
    simp only [progIsDoitSafe, List.all_cons, Bool.and_eq_true] at hDoit
    simp only [seqLeak]
    rw [doit_inst_leak_indep s1 s2 i hDoit.1]
    rw [ih (execInst s1 i) (execInst s2 i) hDoit.2]

/-! ============================================================================
    Part 3: `LEA` 3-Address `add` & Scale-3/5/9 Constant-Multiply Folding
    ============================================================================ -/

/-- `LEA` never modifies `RFLAGS` (`leaSib`). -/
theorem leaSib_preserves_flags (st : CpuState) (dst base idx : Reg) (sc : Scale) (disp : Word64) :
    (execInst st (.leaSib dst base idx sc disp)).flags = st.flags := rfl

/-- `LEA` never modifies `RFLAGS` (`leaBaseDisp`). -/
theorem leaBaseDisp_preserves_flags (st : CpuState) (dst base : Reg) (disp : Word64) :
    (execInst st (.leaBaseDisp dst base disp)).flags = st.flags := rfl

/-- Pure kernel-checked `BitVec 64` algebraic helper: `x + x * c + 0 = x * (1 + c)`. -/
theorem bv64_add_mul_one_plus (x c : Word64) :
    x + x * c + 0#64 = x * (1#64 + c) := by
  rw [BitVec.add_zero, BitVec.mul_add, BitVec.mul_one]

/-- Pure kernel-checked `BitVec 64` identities for single-instruction `LEA` scale-2/3/5/9. -/
theorem bv64_mul2_eq_lea (x : Word64) : x + x * 1#64 + 0#64 = x * 2#64 :=
  bv64_add_mul_one_plus x 1#64

theorem bv64_mul3_eq_lea (x : Word64) : x + x * 2#64 + 0#64 = x * 3#64 :=
  bv64_add_mul_one_plus x 2#64

theorem bv64_mul5_eq_lea (x : Word64) : x + x * 4#64 + 0#64 = x * 5#64 :=
  bv64_add_mul_one_plus x 4#64

theorem bv64_mul9_eq_lea (x : Word64) : x + x * 8#64 + 0#64 = x * 9#64 :=
  bv64_add_mul_one_plus x 8#64

/-- Theorem 3.1: 3-address `lea dst, [a + b*1 + disp]` computes the exact same register file
    as `mov dst, a; add dst, b; add dst, disp` whenever `dst ≠ b`. -/
theorem lea_add3_regs_eq (st : CpuState) (dst a b : Reg) (disp : Word64)
    (hNe : dst ≠ b) :
    (execSeq st [.movRR dst a, .addRR dst b, .addRI dst disp]).regs =
    (execInst st (.leaSib dst a b .s1 disp)).regs := by
  funext r
  by_cases hr : r = dst
  · subst hr
    simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags, Scale.factor,
          hNe.symm]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
          hr]

/-- Theorem 3.2: 3-address `lea dst, [a + b*1 + disp]` is sound under any `LiveView` whose
    `RFLAGS` are dead (`liveFlags = FlagMask.none`). -/
theorem lea_add3_sound_dead_flags (st : CpuState) (dst a b : Reg) (disp : Word64)
    (hNe : dst ≠ b) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.movRR dst a, .addRR dst b, .addRI dst disp])
      (execSeq st [.leaSib dst a b .s1 disp]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    have h := lea_add3_regs_eq st dst a b disp hNe
    simpa [execSeq] using congrFun h r
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.3 (`RSP` base/index commutation in `x64_lower_add3`):
    Swapping `base` and `idx` when `scale = 1` computes the exact same 64-bit address. -/
theorem lea_add3_comm_rsp (st : CpuState) (dst a b : Reg) (disp : Word64) :
    execInst st (.leaSib dst a b .s1 disp) = execInst st (.leaSib dst b a .s1 disp) := by
  simp only [execInst, Scale.factor, BitVec.mul_one]
  congr 1
  rw [BitVec.add_comm (st.regs a) (st.regs b)]

/-- Theorem 3.4: 2-address `mov dst, a; add dst, disp` -> `lea dst, [a + disp]` is sound
    whenever `RFLAGS` are dead. -/
theorem lea_base_disp_add_sound (st : CpuState) (dst a : Reg) (disp : Word64)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.movRR dst a, .addRI dst disp])
      (execSeq st [.leaBaseDisp dst a disp]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr; simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.5: 2-address `mov dst, a; sub dst, disp` -> `lea dst, [a + (-disp)]` is sound
    whenever `RFLAGS` are dead. -/
theorem lea_base_disp_sub_sound (st : CpuState) (dst a : Reg) (disp : Word64)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.movRR dst a, .subRI dst disp])
      (execSeq st [.leaBaseDisp dst a (-disp)]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags, BitVec.sub_eq_add_neg]
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.6 (`LEA` mul-by-3): `imul dst, src, 3` -> `lea dst, [src + src*2]`. -/
theorem lea_mul3_sound (st : CpuState) (dst src : Reg) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.imulRI dst src 3#64])
      (execSeq st [.leaSib dst src src .s2 0#64]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setReg, CpuState.setRegFlags, Scale.factor, beq_self_eq_true, ↓reduceIte]
      exact (bv64_mul3_eq_lea (st.regs src)).symm
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.7 (`LEA` mul-by-5): `imul dst, src, 5` -> `lea dst, [src + src*4]`. -/
theorem lea_mul5_sound (st : CpuState) (dst src : Reg) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.imulRI dst src 5#64])
      (execSeq st [.leaSib dst src src .s4 0#64]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setReg, CpuState.setRegFlags, Scale.factor, beq_self_eq_true, ↓reduceIte]
      exact (bv64_mul5_eq_lea (st.regs src)).symm
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.8 (`LEA` mul-by-9): `imul dst, src, 9` -> `lea dst, [src + src*8]`. -/
theorem lea_mul9_sound (st : CpuState) (dst src : Reg) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.imulRI dst src 9#64])
      (execSeq st [.leaSib dst src src .s8 0#64]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setReg, CpuState.setRegFlags, Scale.factor, beq_self_eq_true, ↓reduceIte]
      exact (bv64_mul9_eq_lea (st.regs src)).symm
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.9 (Two-instruction `LEA; LEA` constant-multiply chain):
    `lea dst, [src + src*sc1]; lea dst, [dst + dst*sc2]` computes
    `src * ((1 + sc1.factor) * (1 + sc2.factor))` (covering `{6, 9, 10, 15, 18, 25, 27, 45, 81}`). -/
theorem lea_lea_chain_sound (st : CpuState) (dst src : Reg) (sc1 sc2 : Scale)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.imulRI dst src ((1#64 + sc1.factor) * (1#64 + sc2.factor))])
      (execSeq st [.leaSib dst src src sc1 0#64, .leaSib dst dst dst sc2 0#64]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setReg, CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte]
      rw [bv64_add_mul_one_plus (st.regs src) sc1.factor]
      rw [bv64_add_mul_one_plus (st.regs src * (1#64 + sc1.factor)) sc2.factor]
      rw [BitVec.mul_assoc]
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 3.10 (Two-instruction `LEA; SHL` constant-multiply chain):
    `lea dst, [src + src*sc]; shl dst, k` computes `src * ((1 + sc.factor) <<< k)`
    (covering `{12, 20, 24, 36, 40, 72}` for `k ∈ {1, 2, 3}`). -/
theorem lea_shl_chain_sound (st : CpuState) (dst src : Reg) (sc : Scale) (k : Nat)
    (hk : k < 64) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.imulRI dst src ((1#64 + sc.factor) <<< k)])
      (execSeq st [.leaSib dst src src sc 0#64, .shlRI dst k]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setReg, CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte,
        Nat.mod_eq_of_lt hk]
      rw [bv64_add_mul_one_plus (st.regs src) sc.factor]
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-! ============================================================================
    Part 4: `xor32` Zeroing & `test r, r` Zero-Compare / Redundant-Test Elision
    ============================================================================ -/

/-- Theorem 4.1: 32-bit self-XOR zero-extended to 64 bits clears all 64 bits. -/
theorem xor32_self_zero_ext (x : Word64) :
    ((x.truncate 32) ^^^ (x.truncate 32)).zeroExtend 64 = 0#64 := by
  rw [BitVec.xor_self]
  rfl

/-- Theorem 4.2: 32-bit self-XOR sets `RFLAGS` to `{ZF=1, SF=0, PF=1, CF=0, OF=0}`. -/
theorem xor32_self_flags (x : Word64) :
    logicFlags32 ((x.truncate 32) ^^^ (x.truncate 32)) =
    { zf := true, sf := false, pf := true, cf := false, of := false } := by
  rw [BitVec.xor_self]
  decide

/-- Theorem 4.3: `mov dst, 0` and `xor32 dst, dst` produce the exact same register file. -/
theorem mov_zero_to_xor32_regs_eq (st : CpuState) (dst : Reg) :
    (execInst st (.movRI dst 0#64)).regs = (execInst st (.xor32RR dst dst)).regs := by
  funext r
  by_cases hr : r = dst
  · subst hr
    simp only [execInst, CpuState.setReg, CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte]
    exact (xor32_self_zero_ext (st.regs r)).symm
  · simp [execInst, CpuState.setReg, CpuState.setRegFlags, hr]

/-- Theorem 4.4: `mov dst, 0` -> `xor32 dst, dst` is sound whenever `RFLAGS` are dead. -/
theorem mov_zero_to_xor32_sound_when_flags_dead (st : CpuState) (dst : Reg)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.movRI dst 0#64])
      (execSeq st [.xor32RR dst dst]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    have h := mov_zero_to_xor32_regs_eq st dst
    simpa [execSeq] using congrFun h r
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 4.5 (Exact Biconditional for `xor32` Zeroing):
    `mov dst, 0` -> `xor32 dst, dst` is universally sound across all states for a given
    `FlagMask fm` IF AND ONLY IF `fm = FlagMask.none` (all 5 flags are dead). -/
theorem mov_zero_to_xor32_sound_iff_flags_dead (dst : Reg) (fm : FlagMask) :
    (∀ st : CpuState,
      StateObsEq (LiveView.allRegs fm) (execSeq st [.movRI dst 0#64]) (execSeq st [.xor32RR dst dst]))
    ↔ fm = FlagMask.none := by
  constructor
  · intro hAll
    -- Construct a witness state whose incoming flags are the exact bitwise negation of xor32's flags
    let antiFlags : RFlags := { zf := false, sf := true, pf := false, cf := true, of := true }
    let st0 : CpuState := {
      regs   := fun _ => 0#64
      flags  := antiFlags
      mem    := fun _ => 0#8
      rcHeap := fun _ => 0
      rcRegs := fun _ => false
    }
    have hEq := (hAll st0).2.1
    simp only [LiveView.allRegs, execSeq, List.foldl_cons, List.foldl_nil, execInst,
               CpuState.setReg, CpuState.setRegFlags, xor32_self_flags] at hEq
    cases fm with
    | mk zf sf pf cf of =>
      have hzf : zf = false := by
        cases zf with
        | false => rfl
        | true => exact absurd (hEq.1 rfl) (by decide)
      have hsf : sf = false := by
        cases sf with
        | false => rfl
        | true => exact absurd (hEq.2.1 rfl) (by decide)
      have hpf : pf = false := by
        cases pf with
        | false => rfl
        | true => exact absurd (hEq.2.2.1 rfl) (by decide)
      have hcf : cf = false := by
        cases cf with
        | false => rfl
        | true => exact absurd (hEq.2.2.2.1 rfl) (by decide)
      have hof : of = false := by
        cases of with
        | false => rfl
        | true => exact absurd (hEq.2.2.2.2 rfl) (by decide)
      simp only [hzf, hsf, hpf, hcf, hof, FlagMask.none]
  · intro hNone st
    subst hNone
    exact mov_zero_to_xor32_sound_when_flags_dead st dst (fun _ => true)

/-- Theorem 4.6 (Exact 5-Flag Equivalence of `cmp r, 0` and `test r, r`):
    `subFlags64 x 0#64 = logicFlags64 (x &&& x)` across ALL 5 flags (`ZF, SF, PF, CF, OF`). -/
theorem subFlags64_zero_eq_logicFlags64_self (x : Word64) :
    subFlags64 x 0#64 = logicFlags64 (x &&& x) := by
  simp only [subFlags64, logicFlags64, BitVec.sub_zero, BitVec.and_self]
  have hcf : decide (x.toNat < (0#64).toNat) = false := by
    simp
  have hof : ((msb64 x != msb64 0#64) && (msb64 x != msb64 x)) = false := by
    simp
  rw [hcf, hof]

/-- Theorem 4.7: `cmp r, 0` -> `test r, r` produces the EXACT same `CpuState` unconditionally
    (even when all 5 flags and all 16 registers are live). -/
theorem cmp_zero_to_test_self_exact_eq (st : CpuState) (r : Reg) :
    execInst st (.cmpRI r 0#64) = execInst st (.testRR r r) := by
  simp only [execInst, subFlags64_zero_eq_logicFlags64_self]

/-- Theorem 4.8: `cmp r, 0` -> `test r, r` is sound under ANY `LiveView` `lv`. -/
theorem cmp_zero_to_test_self_sound_any_live (st : CpuState) (r : Reg) (lv : LiveView) :
    StateObsEq lv (execSeq st [.cmpRI r 0#64]) (execSeq st [.testRR r r]) := by
  apply StateObsEq.of_eq
  simp only [execSeq, List.foldl_cons, List.foldl_nil]
  exact cmp_zero_to_test_self_exact_eq st r

/-- Theorem 4.9: All 16 architectural x86-64 condition codes (`evalCC`) agree identically
    after `cmp r, 0` and `test r, r`. -/
theorem cmp_zero_to_test_self_all_cc_eq (st : CpuState) (r : Reg) (cc : CC) :
    evalCC cc (execInst st (.cmpRI r 0#64)).flags =
    evalCC cc (execInst st (.testRR r r)).flags := by
  rw [cmp_zero_to_test_self_exact_eq]

/-- Theorem 4.10 (Redundant `test dst, dst` Elision after Logical ALU Ops):
    After `andRR`, `andRI`, `orRR`, or `xorRR` writing `dst`, a subsequent `test dst, dst`
    is a complete no-op on the entire `CpuState` (exact 5-flag equality). -/
theorem redundant_test_after_andRR_exact_eq (st : CpuState) (dst src : Reg) :
    execSeq st [.andRR dst src, .testRR dst dst] = execSeq st [.andRR dst src] := by
  simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags, BitVec.and_self]

theorem redundant_test_after_andRI_exact_eq (st : CpuState) (dst : Reg) (imm : Word64) :
    execSeq st [.andRI dst imm, .testRR dst dst] = execSeq st [.andRI dst imm] := by
  simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags, BitVec.and_self]

theorem redundant_test_after_orRR_exact_eq (st : CpuState) (dst src : Reg) :
    execSeq st [.orRR dst src, .testRR dst dst] = execSeq st [.orRR dst src] := by
  simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags, BitVec.and_self]

theorem redundant_test_after_xorRR_exact_eq (st : CpuState) (dst src : Reg) :
    execSeq st [.xorRR dst src, .testRR dst dst] = execSeq st [.xorRR dst src] := by
  simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags, BitVec.and_self]

/-- Theorem 4.11 (Redundant `test dst, dst` Elision after `add dst, src` when `CF, OF` are dead):
    `add` already sets `ZF, SF, PF` identically to `test dst, dst` on the result; only `CF` and
    `OF` can differ. Thus eliding `test dst, dst` after `add` is sound iff `CF` and `OF` are dead
    (`FlagMask.zsp`). -/
theorem redundant_test_after_add_sound_zsp (st : CpuState) (dst src : Reg)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.zsp }
      (execSeq st [.addRR dst src, .testRR dst dst])
      (execSeq st [.addRR dst src]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags,
                     addFlags64, logicFlags64, BitVec.and_self]
    · intro _; simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags,
                     addFlags64, logicFlags64, BitVec.and_self]
    · intro _; simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags,
                     addFlags64, logicFlags64, BitVec.and_self]
    · intro h; cases h
    · intro h; cases h
  · simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags, CpuState.setFlags]

/-! ============================================================================
    Part 5: Shift+Mask Fusion Soundness
    ============================================================================ -/

/-- Pure kernel-checked `BitVec 64` helper: `x <<< sc.shift = x * sc.factor` for `sc : Scale`. -/
theorem bv64_shl_eq_mul_scale (x : Word64) (sc : Scale) :
    x <<< sc.shift = x * sc.factor := by
  cases sc <;> simp only [Scale.shift, Scale.factor]
  · simp [BitVec.mul_one]
  · rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  · rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  · rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

/-- Theorem 5.1 (`shl + add -> lea [base + idx * 2^s]` for `s ∈ {1, 2, 3}`):
    Fusing `mov dst, idx; shl dst, sc.shift; add dst, base` into `lea dst, [base + idx*sc]`
    is sound whenever `dst ≠ base` and `RFLAGS` are dead. -/
theorem shift_add_to_lea_sound (st : CpuState) (dst base idx : Reg) (sc : Scale)
    (hNe : dst ≠ base) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.movRR dst idx, .shlRI dst sc.shift, .addRR dst base])
      (execSeq st [.leaSib dst base idx sc 0#64]) := by
  have hMod : sc.shift % 64 = sc.shift := by cases sc <;> decide
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setReg, CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte,
        beq_eq_false_iff_ne.mpr hNe.symm, Bool.false_eq_true, hMod, BitVec.add_zero]
      rw [bv64_shl_eq_mul_scale (st.regs idx) sc, BitVec.add_comm]
    · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags,
            hr]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setReg, CpuState.setRegFlags]

/-- Theorem 5.2 (Double-Mask Fusion):
    `and dst, m1; and dst, m2` -> `and dst, (m1 &&& m2)` produces the EXACT same `CpuState`
    (registers AND all 5 `RFLAGS` match unconditionally!). -/
theorem and_and_fuse_exact_eq (st : CpuState) (dst : Reg) (m1 m2 : Word64) :
    execSeq st [.andRI dst m1, .andRI dst m2] = execSeq st [.andRI dst (m1 &&& m2)] := by
  simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst, CpuState.setRegFlags,
             beq_self_eq_true, ↓reduceIte, BitVec.and_assoc]
  congr 1
  funext r
  by_cases hr : r = dst
  · subst hr; simp
  · simp [hr]

/-- Helper: truncating to 32 bits, masking with `m32`, and zero-extending to 64 bits
    equals masking the 64-bit word with `m32.zeroExtend 64`. -/
theorem bv64_and_zeroExtend32 (x : Word64) (m32 : Word32) :
    (x.truncate 32 &&& m32).zeroExtend 64 = x &&& m32.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  by_cases h32 : i < 32
  · simp [h32, hi]
  · have hm : m32.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega : 32 ≤ i)]; rfl
    simp [h32, hi, hm]

/-- Theorem 5.3 (32-Bit Zero-Extending Mask Fusion):
    `and dst, m32.zeroExtend 64` -> `and32 dst, m32` (saves REX.W prefix and enables
    32-bit zero-extension fusion after `shr`) is sound whenever `RFLAGS` are dead
    (note: `SF` differs because `and32` uses bit 31 whereas `and64` uses bit 63 = 0). -/
theorem and64_to_and32_sound (st : CpuState) (dst : Reg) (m32 : Word32)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.andRI dst (m32.zeroExtend 64)])
      (execSeq st [.and32RI dst m32]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte]
      exact (bv64_and_zeroExtend32 (st.regs r) m32).symm
    · simp [execSeq, execInst, CpuState.setRegFlags, hr]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]

/-- Helper: bitvector distribution `(x &&& m) <<< k = (x <<< k) &&& (m <<< k)`. -/
theorem bv64_and_shiftLeft_distrib (x m : Word64) (k : Nat) :
    (x &&& m) <<< k = (x <<< k) &&& (m <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases hlt : i < k <;> simp [hlt]

/-- Theorem 5.4 (Mask + Shift-Left Commutation / Fusion):
    `and dst, m; shl dst, k` and `shl dst, k; and dst, (m <<< k)` produce identical
    registers for any `k < 64` (sound whenever `RFLAGS` are dead). -/
theorem and_shl_commute_sound (st : CpuState) (dst : Reg) (m : Word64) (k : Nat)
    (hk : k < 64) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.andRI dst m, .shlRI dst k])
      (execSeq st [.shlRI dst k, .andRI dst (m <<< k)]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hk]
      exact bv64_and_shiftLeft_distrib (st.regs r) m k
    · simp [execSeq, execInst, CpuState.setRegFlags, hr]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]

/-- Low-bit mask `(1 <<< w) - 1` has bit `i` equal to `decide (i < w)` for `w < 64`, `i < 64`. -/
theorem bv64_lowMask_getLsbD (w i : Nat) (hw : w < 64) (hi : i < 64) :
    ((1#64 <<< w) - 1#64).getLsbD i = decide (i < w) := by
  have hPow : (1#64 <<< w).toNat = 2 ^ w := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : 1 % 2 ^ 64 = 1 := by decide
    rw [h1, Nat.one_mul]
    have hlt : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hw
    exact Nat.mod_eq_of_lt hlt
  have hSub : ((1#64 <<< w) - 1#64).toNat = 2 ^ w - 1 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, hPow]
    have hge1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hlt : 2 ^ w - 1 < 2 ^ 64 := by
      have h2 := Nat.pow_lt_pow_right (a := 2) (by decide) hw
      omega
    have hEq : 2 ^ 64 - 1 + 2 ^ w = 2 ^ 64 + (2 ^ w - 1) := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem hi, Option.getD_some,
      BitVec.getElem_eq_testBit_toNat, hSub]
  exact Nat.testBit_two_pow_sub_one w i

/-- Helper: `(x <<< k) >>> k = x &&& ((1 <<< (64 - k)) - 1)` for `0 < k < 64`. -/
theorem bv64_shl_shr_eq_lowMask (x : Word64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) >>> k = x &&& ((1#64 <<< (64 - k)) - 1#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  rw [bv64_lowMask_getLsbD (64 - k) i (by omega) hi]
  by_cases hlt : i < 64 - k
  · have h1 : k + i < 64 := by omega
    have h2 : ¬ (k + i < k) := by omega
    have h3 : k + i - k = i := by omega
    simp [hlt, h1, h2, h3]
  · have h1 : ¬ (k + i < 64) := by omega
    simp [hlt, h1]

/-- Theorem 5.5 (`shl + shr -> and lowMask` Bitfield Clear Fusion):
    `shl dst, k; shr dst, k` -> `and dst, ((1 <<< (64 - k)) - 1)` for `0 < k < 64`
    is sound whenever `RFLAGS` are dead. -/
theorem shl_shr_to_mask_sound (st : CpuState) (dst : Reg) (k : Nat)
    (hk0 : 0 < k) (hk64 : k < 64) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.shlRI dst k, .shrRI dst k])
      (execSeq st [.andRI dst ((1#64 <<< (64 - k)) - 1#64)]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hk64]
      exact bv64_shl_shr_eq_lowMask (st.regs r) k hk0 hk64
    · simp [execSeq, execInst, CpuState.setRegFlags, hr]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]

/-- Theorem 5.6 (BMI2 `BZHI` Shift-Mask Fusion):
    When `idx` holds `64 - k` (with `0 < k < 64`), `shl dst, k; shr dst, k` fuses into
    a single BMI2 `bzhi dst, dst, idx` instruction whenever `RFLAGS` are dead. -/
theorem shl_shr_to_bzhi_sound (st : CpuState) (dst idx : Reg) (k : Nat)
    (hk0 : 0 < k) (hk64 : k < 64)
    (hIdx : ((st.regs idx).truncate 8).toNat = 64 - k)
    (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.shlRI dst k, .shrRI dst k])
      (execSeq st [.bzhi dst dst idx]) := by
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      have hNotGe : ¬ (64 - k ≥ 64) := by omega
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hk64,
        hIdx, hNotGe]
      exact bv64_shl_shr_eq_lowMask (st.regs r) k hk0 hk64
    · simp [execSeq, execInst, CpuState.setRegFlags, hr]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]

/-- Theorem 5.7 (Consecutive Shift-Left Fusion):
    `shl dst, k1; shl dst, k2` -> `shl dst, (k1 + k2)` when `k1 + k2 < 64` and `RFLAGS` dead. -/
theorem shl_shl_fuse_sound (st : CpuState) (dst : Reg) (k1 k2 : Nat)
    (hSum : k1 + k2 < 64) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.shlRI dst k1, .shlRI dst k2])
      (execSeq st [.shlRI dst (k1 + k2)]) := by
  have hk1 : k1 < 64 := by omega
  have hk2 : k2 < 64 := by omega
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hSum]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_shiftLeft]
      by_cases h1 : i < k2
      · have h2 : i < k1 + k2 := by omega
        simp [h1, h2]
      · by_cases h2 : i - k2 < k1
        · have h3 : i < k1 + k2 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (i < k1 + k2) := by omega
          have h4 : i - k2 - k1 = i - (k1 + k2) := by omega
          have h5 : i - k2 < 64 := by omega
          simp [hi, h1, h2, h3, h4, h5]
    · simp [execSeq, execInst, CpuState.setRegFlags, hr]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]

/-- Theorem 5.8 (Consecutive Logical Shift-Right Fusion):
    `shr dst, k1; shr dst, k2` -> `shr dst, (k1 + k2)` when `k1 + k2 < 64` and `RFLAGS` dead. -/
theorem shr_shr_fuse_sound (st : CpuState) (dst : Reg) (k1 k2 : Nat)
    (hSum : k1 + k2 < 64) (liveRegs : Reg → Bool) :
    StateObsEq { liveRegs := liveRegs, liveFlags := FlagMask.none }
      (execSeq st [.shrRI dst k1, .shrRI dst k2])
      (execSeq st [.shrRI dst (k1 + k2)]) := by
  have hk1 : k1 < 64 := by omega
  have hk2 : k2 < 64 := by omega
  refine ⟨?_, FlagsEqOn.none_any _ _, ?_, ?_, ?_⟩
  · intro r _
    by_cases hr : r = dst
    · subst hr
      simp only [execSeq, List.foldl_cons, List.foldl_nil, execInst,
        CpuState.setRegFlags, beq_self_eq_true, ↓reduceIte,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hSum]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_ushiftRight]
      have hEq : k1 + (k2 + i) = k1 + k2 + i := by omega
      rw [hEq]
    · simp [execSeq, execInst, CpuState.setRegFlags, hr]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]
  · simp [execSeq, execInst, CpuState.setRegFlags]


/-! ============================================================================
    Part 6: Backward RFLAGS Liveness, Contextual Congruence & `@cryptosafe` Driver
    ============================================================================ -/

/-- Exact set of `RFLAGS` bits read by instruction `i` (conservative upper bound). -/
def instReadsFlags : X64Inst → FlagMask
  | .cmovCC cc _ _ => ccReadsFlags cc
  | .setCC cc _    => ccReadsFlags cc
  | _              => FlagMask.none

/-- Exact set of `RFLAGS` bits unconditionally overwritten by instruction `i`
    (without depending on incoming `RFLAGS`). Mirrors `x64_superopt_is_flag_killer`
    in `zed/backend/x64_full/superopt.zed`. -/
def instWritesFlags : X64Inst → FlagMask
  | .xor32RR _ _   => FlagMask.all
  | .addRR _ _     => FlagMask.all
  | .addRI _ _     => FlagMask.all
  | .subRR _ _     => FlagMask.all
  | .subRI _ _     => FlagMask.all
  | .andRR _ _     => FlagMask.all
  | .andRI _ _     => FlagMask.all
  | .and32RI _ _   => FlagMask.all
  | .orRR _ _      => FlagMask.all
  | .xorRR _ _     => FlagMask.all
  | .imulRI _ _ _  => FlagMask.all
  | .cmpRR _ _     => FlagMask.all
  | .cmpRI _ _     => FlagMask.all
  | .testRR _ _    => FlagMask.all
  | .bzhi _ _ _    => FlagMask.all
  | .shlRI _ cnt   =>
      let k := cnt % 64
      if k == 0 then FlagMask.none
      else if k == 1 then FlagMask.all
      else ⟨true, true, true, true, false⟩
  | .shrRI _ cnt   =>
      let k := cnt % 64
      if k == 0 then FlagMask.none
      else if k == 1 then FlagMask.all
      else ⟨true, true, true, true, false⟩
  | .sarRI _ cnt   =>
      let k := cnt % 64
      if k == 0 then FlagMask.none
      else if k == 1 then FlagMask.all
      else ⟨true, true, true, true, false⟩
  | _              => FlagMask.none

/-- Backward single-instruction `RFLAGS` liveness transfer:
    `live_in = reads(i) ∪ (live_out \ writes(i))`. -/
def liveFlagsBefore (liveOut : FlagMask) (i : X64Inst) : FlagMask :=
  FlagMask.union (instReadsFlags i) (FlagMask.diff liveOut (instWritesFlags i))

/-- Backward `RFLAGS` liveness across an instruction suffix `sfx`. -/
def liveFlagsSeq (liveOut : FlagMask) : List X64Inst → FlagMask
  | []        => liveOut
  | i :: rest => liveFlagsBefore (liveFlagsSeq liveOut rest) i

/-- Helper: `FlagsEqOn` decomposes over `FlagMask.union`. -/
theorem flagsEqOn_union_left {a b : FlagMask} {f1 f2 : RFlags}
    (h : FlagsEqOn (FlagMask.union a b) f1 f2) : FlagsEqOn a f1 f2 := by
  refine ⟨fun hz => h.1 (by simp [FlagMask.union, hz]),
          fun hs => h.2.1 (by simp [FlagMask.union, hs]),
          fun hp => h.2.2.1 (by simp [FlagMask.union, hp]),
          fun hc => h.2.2.2.1 (by simp [FlagMask.union, hc]),
          fun ho => h.2.2.2.2 (by simp [FlagMask.union, ho])⟩

theorem flagsEqOn_union_right {a b : FlagMask} {f1 f2 : RFlags}
    (h : FlagsEqOn (FlagMask.union a b) f1 f2) : FlagsEqOn b f1 f2 := by
  refine ⟨fun hz => h.1 (by simp [FlagMask.union, hz]),
          fun hs => h.2.1 (by simp [FlagMask.union, hs]),
          fun hp => h.2.2.1 (by simp [FlagMask.union, hp]),
          fun hc => h.2.2.2.1 (by simp [FlagMask.union, hc]),
          fun ho => h.2.2.2.2 (by simp [FlagMask.union, ho])⟩

/-- Helper: if `f1` and `f2` agree on `liveOut \ FlagMask.none`, they agree on `liveOut`. -/
private theorem flagsEqOn_diff_none {m : FlagMask} {f1 f2 : RFlags}
    (h : FlagsEqOn (FlagMask.diff m FlagMask.none) f1 f2) : FlagsEqOn m f1 f2 := by
  cases m
  simpa [FlagMask.diff, FlagMask.none] using h

/-- Theorem 6.1 (Single-Instruction Backward RFLAGS Liveness Soundness):
    If `s1` and `s2` agree on all registers, memory, RC state, and `liveFlagsBefore liveOut i`,
    then `execInst s1 i` and `execInst s2 i` agree on all registers, memory, RC state, and
    `liveOut`. -/
theorem execInst_flag_liveness_sound (liveOut : FlagMask) (i : X64Inst) (s1 s2 : CpuState)
    (hObs : StateObsEq (LiveView.allRegs (liveFlagsBefore liveOut i)) s1 s2) :
    StateObsEq (LiveView.allRegs liveOut) (execInst s1 i) (execInst s2 i) := by
  have hRegs : s1.regs = s2.regs := by
    funext r; exact hObs.1 r rfl
  have hFlags := hObs.2.1
  have hMem := hObs.2.2.1
  have hHeap := hObs.2.2.2.1
  have hRc := hObs.2.2.2.2
  cases i with
  | movRI dst imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setReg, hRegs],
              flagsEqOn_diff_none (flagsEqOn_union_right hFlags), hMem, hHeap, hRc⟩
  | movRR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setReg, hRegs],
              flagsEqOn_diff_none (flagsEqOn_union_right hFlags), hMem, hHeap, hRc⟩
  | xor32RR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | addRR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | addRI dst imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | subRR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | subRI dst imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | andRR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | andRI dst imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | and32RI dst imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | orRR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | xorRR dst src =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | imulRI dst src imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | cmpRR lhs rhs =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setFlags, hRegs]), hMem, hHeap, hRc⟩
  | cmpRI lhs imm =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setFlags, hRegs]), hMem, hHeap, hRc⟩
  | testRR lhs rhs =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setFlags, hRegs]), hMem, hHeap, hRc⟩
  | shlRI dst cnt =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs], ?_, hMem, hHeap, hRc⟩
      have hDiff := flagsEqOn_union_right hFlags
      simp only [execInst, CpuState.setRegFlags, shlFlags64, hRegs]
      by_cases hk0 : (cnt % 64 == 0) = true
      · simp only [hk0, ↓reduceIte]
        simp only [instWritesFlags, hk0, ↓reduceIte] at hDiff
        exact flagsEqOn_diff_none hDiff
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : (cnt % 64 == 1) = true
        · simp only [hk1, ↓reduceIte]
          exact FlagsEqOn.refl liveOut _
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
          simp only [instWritesFlags, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hDiff
          refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun ho => ?_⟩
          exact hDiff.2.2.2.2 (by simp [FlagMask.diff]; exact ho)
  | shrRI dst cnt =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs], ?_, hMem, hHeap, hRc⟩
      have hDiff := flagsEqOn_union_right hFlags
      simp only [execInst, CpuState.setRegFlags, shrFlags64, hRegs]
      by_cases hk0 : (cnt % 64 == 0) = true
      · simp only [hk0, ↓reduceIte]
        simp only [instWritesFlags, hk0, ↓reduceIte] at hDiff
        exact flagsEqOn_diff_none hDiff
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : (cnt % 64 == 1) = true
        · simp only [hk1, ↓reduceIte]
          exact FlagsEqOn.refl liveOut _
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
          simp only [instWritesFlags, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hDiff
          refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun ho => ?_⟩
          exact hDiff.2.2.2.2 (by simp [FlagMask.diff]; exact ho)
  | sarRI dst cnt =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs], ?_, hMem, hHeap, hRc⟩
      have hDiff := flagsEqOn_union_right hFlags
      simp only [execInst, CpuState.setRegFlags, sarFlags64, hRegs]
      by_cases hk0 : (cnt % 64 == 0) = true
      · simp only [hk0, ↓reduceIte]
        simp only [instWritesFlags, hk0, ↓reduceIte] at hDiff
        exact flagsEqOn_diff_none hDiff
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hk1 : (cnt % 64 == 1) = true
        · simp only [hk1, ↓reduceIte]
          exact FlagsEqOn.refl liveOut _
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
          simp only [instWritesFlags, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hDiff
          refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun ho => ?_⟩
          exact hDiff.2.2.2.2 (by simp [FlagMask.diff]; exact ho)
  | bzhi dst src idx =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setRegFlags, hRegs],
              FlagsEqOn.of_eq (by simp [execInst, CpuState.setRegFlags, hRegs]), hMem, hHeap, hRc⟩
  | leaSib dst base idx sc disp =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setReg, hRegs],
              flagsEqOn_diff_none (flagsEqOn_union_right hFlags), hMem, hHeap, hRc⟩
  | leaBaseDisp dst base disp =>
      refine ⟨fun r _ => by simp [execInst, CpuState.setReg, hRegs],
              flagsEqOn_diff_none (flagsEqOn_union_right hFlags), hMem, hHeap, hRc⟩
  | cmovCC cc dst src =>
      have hCC : evalCC cc s1.flags = evalCC cc s2.flags :=
        evalCC_eq_of_flagsEqOn (flagsEqOn_union_left hFlags)
      have hOut : FlagsEqOn liveOut s1.flags s2.flags :=
        flagsEqOn_diff_none (flagsEqOn_union_right hFlags)
      simp only [execInst, hCC]
      split
      · refine ⟨fun r _ => by simp [CpuState.setReg, hRegs], hOut, hMem, hHeap, hRc⟩
      · refine ⟨fun r _ => by rw [hRegs], hOut, hMem, hHeap, hRc⟩
  | setCC cc dst =>
      have hCC : evalCC cc s1.flags = evalCC cc s2.flags :=
        evalCC_eq_of_flagsEqOn (flagsEqOn_union_left hFlags)
      have hOut : FlagsEqOn liveOut s1.flags s2.flags :=
        flagsEqOn_diff_none (flagsEqOn_union_right hFlags)
      refine ⟨fun r _ => by simp [execInst, CpuState.setReg, hCC, hRegs], hOut, hMem, hHeap, hRc⟩
  | branchOnReg _ =>
      refine ⟨fun r _ => by simp [execInst, hRegs],
              flagsEqOn_diff_none (flagsEqOn_union_right hFlags), hMem, hHeap, hRc⟩
  | nop =>
      refine ⟨fun r _ => by simp [execInst, hRegs],
              flagsEqOn_diff_none (flagsEqOn_union_right hFlags), hMem, hHeap, hRc⟩

/-- Theorem 6.2 (Multi-Instruction Backward RFLAGS Liveness Soundness):
    If `s1` and `s2` agree on all registers, memory, RC state, and `liveFlagsSeq liveOut sfx`,
    then executing `sfx` preserves observational equivalence on `LiveView.allRegs liveOut`. -/
theorem execSeq_flag_liveness_sound (liveOut : FlagMask) (sfx : List X64Inst) (s1 s2 : CpuState)
    (hObs : StateObsEq (LiveView.allRegs (liveFlagsSeq liveOut sfx)) s1 s2) :
    StateObsEq (LiveView.allRegs liveOut) (execSeq s1 sfx) (execSeq s2 sfx) := by
  induction sfx generalizing s1 s2 with
  | nil => exact hObs
  | cons i rest ih =>
    simp only [liveFlagsSeq] at hObs
    simp only [execSeq_cons]
    exact ih (execInst s1 i) (execInst s2 i)
      (execInst_flag_liveness_sound (liveFlagsSeq liveOut rest) i s1 s2 hObs)

/-- Theorem 6.3 (Contextual Congruence for Superoptimizer Peephole Rewrites):
    Replacing `src` with `dst` inside `pfx ++ src ++ sfx` preserves all registers, memory,
    RC state, and `liveOut` flags whenever `src` and `dst` agree on `liveFlagsSeq liveOut sfx`. -/
theorem peephole_context_congruence (liveOut : FlagMask)
    (pfx src dst sfx : List X64Inst) (st : CpuState)
    (hLocal : ∀ s : CpuState,
      StateObsEq (LiveView.allRegs (liveFlagsSeq liveOut sfx)) (execSeq s src) (execSeq s dst)) :
    StateObsEq (LiveView.allRegs liveOut)
      (execSeq st (pfx ++ src ++ sfx))
      (execSeq st (pfx ++ dst ++ sfx)) := by
  rw [List.append_assoc, List.append_assoc, execSeq_append, execSeq_append,
      execSeq_append, execSeq_append]
  exact execSeq_flag_liveness_sound liveOut sfx _ _ (hLocal (execSeq st pfx))

/-- Compiler configuration flags controlling superoptimizer peephole eligibility. -/
structure PeepholeConfig where
  cryptosafe : Bool
  hasBmi2    : Bool
  deriving DecidableEq, Repr

/-- Unified superoptimizer peephole rule catalog covering all 4 Wave O20 (`agy8a`) families:
    1. `LEA` 3-address `add` / base+disp / scale-3,5,9 / 2-step chains
    2. `xor32` zeroing
    3. `test r, r` zero-compare & redundant `test` elision
    4. Shift+mask fusion (`shl+add->lea`, `and+and`, `and32`, `and+shl`, `shl+shr->and/bzhi`,
       `shl+shl`, `shr+shr`). -/
inductive PeepholeRule where
  | leaAdd3        (dst a b : Reg) (disp : Word64)
  | leaBaseDispAdd (dst a : Reg) (disp : Word64)
  | leaBaseDispSub (dst a : Reg) (disp : Word64)
  | leaMul3        (dst src : Reg)
  | leaMul5        (dst src : Reg)
  | leaMul9        (dst src : Reg)
  | leaLeaChain    (dst src : Reg) (sc1 sc2 : Scale)
  | leaShlChain    (dst src : Reg) (sc : Scale) (k : Nat)
  | xor32Zero      (dst : Reg)
  | cmpZeroTest    (r : Reg)
  | redTestAnd     (dst src : Reg)
  | redTestAdd     (dst src : Reg)
  | shiftAddLea    (dst base idx : Reg) (sc : Scale)
  | andAndFuse     (dst : Reg) (m1 m2 : Word64)
  | and64ToAnd32   (dst : Reg) (m32 : Word32)
  | andShlCommute  (dst : Reg) (m : Word64) (k : Nat)
  | shlShrMask     (dst : Reg) (k : Nat)
  | shlShlFuse     (dst : Reg) (k1 k2 : Nat)
  | shrShrFuse     (dst : Reg) (k1 k2 : Nat)
  deriving DecidableEq, Repr

/-- Source instruction pattern matched by a `PeepholeRule`. -/
def ruleSrc : PeepholeRule → List X64Inst
  | .leaAdd3 dst a b disp      => [.movRR dst a, .addRR dst b, .addRI dst disp]
  | .leaBaseDispAdd dst a disp => [.movRR dst a, .addRI dst disp]
  | .leaBaseDispSub dst a disp => [.movRR dst a, .subRI dst disp]
  | .leaMul3 dst src           => [.imulRI dst src 3#64]
  | .leaMul5 dst src           => [.imulRI dst src 5#64]
  | .leaMul9 dst src           => [.imulRI dst src 9#64]
  | .leaLeaChain dst src sc1 sc2 =>
      [.imulRI dst src ((1#64 + sc1.factor) * (1#64 + sc2.factor))]
  | .leaShlChain dst src sc k  => [.imulRI dst src ((1#64 + sc.factor) <<< k)]
  | .xor32Zero dst             => [.movRI dst 0#64]
  | .cmpZeroTest r             => [.cmpRI r 0#64]
  | .redTestAnd dst src        => [.andRR dst src, .testRR dst dst]
  | .redTestAdd dst src        => [.addRR dst src, .testRR dst dst]
  | .shiftAddLea dst base idx sc => [.movRR dst idx, .shlRI dst sc.shift, .addRR dst base]
  | .andAndFuse dst m1 m2      => [.andRI dst m1, .andRI dst m2]
  | .and64ToAnd32 dst m32      => [.andRI dst (m32.zeroExtend 64)]
  | .andShlCommute dst m k     => [.andRI dst m, .shlRI dst k]
  | .shlShrMask dst k          => [.shlRI dst k, .shrRI dst k]
  | .shlShlFuse dst k1 k2      => [.shlRI dst k1, .shlRI dst k2]
  | .shrShrFuse dst k1 k2      => [.shrRI dst k1, .shrRI dst k2]

/-- Target instruction sequence emitted by a `PeepholeRule`. -/
def ruleDst : PeepholeRule → List X64Inst
  | .leaAdd3 dst a b disp      => [.leaSib dst a b .s1 disp]
  | .leaBaseDispAdd dst a disp => [.leaBaseDisp dst a disp]
  | .leaBaseDispSub dst a disp => [.leaBaseDisp dst a (-disp)]
  | .leaMul3 dst src           => [.leaSib dst src src .s2 0#64]
  | .leaMul5 dst src           => [.leaSib dst src src .s4 0#64]
  | .leaMul9 dst src           => [.leaSib dst src src .s8 0#64]
  | .leaLeaChain dst src sc1 sc2 =>
      [.leaSib dst src src sc1 0#64, .leaSib dst dst dst sc2 0#64]
  | .leaShlChain dst src sc k  => [.leaSib dst src src sc 0#64, .shlRI dst k]
  | .xor32Zero dst             => [.xor32RR dst dst]
  | .cmpZeroTest r             => [.testRR r r]
  | .redTestAnd dst src        => [.andRR dst src]
  | .redTestAdd dst src        => [.addRR dst src]
  | .shiftAddLea dst base idx sc => [.leaSib dst base idx sc 0#64]
  | .andAndFuse dst m1 m2      => [.andRI dst (m1 &&& m2)]
  | .and64ToAnd32 dst m32      => [.and32RI dst m32]
  | .andShlCommute dst m k     => [.shlRI dst k, .andRI dst (m <<< k)]
  | .shlShrMask dst k          => [.andRI dst ((1#64 <<< (64 - k)) - 1#64)]
  | .shlShlFuse dst k1 k2      => [.shlRI dst (k1 + k2)]
  | .shrShrFuse dst k1 k2      => [.shrRI dst (k1 + k2)]

/-- Decidable static guard checking architectural, RFLAGS-liveness, and `@cryptosafe`
    preconditions for firing a `PeepholeRule` when `liveFlags` are live after the slice. -/
def ruleGuard (cfg : PeepholeConfig) (liveFlags : FlagMask) : PeepholeRule → Bool
  | .leaAdd3 dst _ b _       => !cfg.cryptosafe && decide (dst ≠ b) && decide (liveFlags = FlagMask.none)
  | .leaBaseDispAdd _ _ _    => !cfg.cryptosafe && decide (liveFlags = FlagMask.none)
  | .leaBaseDispSub _ _ _    => !cfg.cryptosafe && decide (liveFlags = FlagMask.none)
  | .leaMul3 _ _             => decide (liveFlags = FlagMask.none)
  | .leaMul5 _ _             => decide (liveFlags = FlagMask.none)
  | .leaMul9 _ _             => decide (liveFlags = FlagMask.none)
  | .leaLeaChain _ _ _ _     => decide (liveFlags = FlagMask.none)
  | .leaShlChain _ _ _ k     => decide (k < 64) && decide (liveFlags = FlagMask.none)
  | .xor32Zero _             => decide (liveFlags = FlagMask.none)
  | .cmpZeroTest _           => true
  | .redTestAnd _ _          => true
  | .redTestAdd _ _          => !liveFlags.cf && !liveFlags.of
  | .shiftAddLea dst base _ _ => !cfg.cryptosafe && decide (dst ≠ base) && decide (liveFlags = FlagMask.none)
  | .andAndFuse _ _ _        => true
  | .and64ToAnd32 _ _        => decide (liveFlags = FlagMask.none)
  | .andShlCommute _ _ k     => decide (k < 64) && decide (liveFlags = FlagMask.none)
  | .shlShrMask _ k          => decide (0 < k) && decide (k < 64) && decide (liveFlags = FlagMask.none)
  | .shlShlFuse _ k1 k2      => decide (k1 + k2 < 64) && decide (liveFlags = FlagMask.none)
  | .shrShrFuse _ k1 k2      => decide (k1 + k2 < 64) && decide (liveFlags = FlagMask.none)

/-- Apply a guarded `PeepholeRule`: returns `ruleDst r` iff `ruleGuard` holds, else `ruleSrc r`. -/
def applyRule (cfg : PeepholeConfig) (liveFlags : FlagMask) (r : PeepholeRule) : List X64Inst :=
  if ruleGuard cfg liveFlags r then ruleDst r else ruleSrc r

/-- Every `PeepholeRule` target sequence is unconditionally Intel DOIT (`@cryptosafe`) safe. -/
theorem ruleDst_is_doit_safe (r : PeepholeRule) :
    progIsDoitSafe (ruleDst r) = true := by
  cases r <;> rfl

/-- Every `PeepholeRule` source sequence is also Intel DOIT safe. -/
theorem ruleSrc_is_doit_safe (r : PeepholeRule) :
    progIsDoitSafe (ruleSrc r) = true := by
  cases r <;> rfl

/-- Theorem 6.4 (Master Soundness of Unified `PeepholeRule` Table):
    For EVERY rule `r`, EVERY `PeepholeConfig`, EVERY `liveFlags`, and EVERY `CpuState`,
    `applyRule cfg liveFlags r` is observationally equivalent to `ruleSrc r` on all 16
    registers, all live `RFLAGS`, linear memory, and Perceus RC state. -/
theorem peepholeRule_sound (cfg : PeepholeConfig) (liveFlags : FlagMask)
    (r : PeepholeRule) (st : CpuState) :
    StateObsEq (LiveView.allRegs liveFlags)
      (execSeq st (ruleSrc r))
      (execSeq st (applyRule cfg liveFlags r)) := by
  unfold applyRule
  split
  case isFalse => exact StateObsEq.refl _ _
  case isTrue hGuard =>
    cases r with
    | leaAdd3 dst a b disp =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨⟨_, hNe⟩, hNone⟩
        subst hNone
        exact lea_add3_sound_dead_flags st dst a b disp hNe (fun _ => true)
    | leaBaseDispAdd dst a disp =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨_, hNone⟩
        subst hNone
        exact lea_base_disp_add_sound st dst a disp (fun _ => true)
    | leaBaseDispSub dst a disp =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨_, hNone⟩
        subst hNone
        exact lea_base_disp_sub_sound st dst a disp (fun _ => true)
    | leaMul3 dst src =>
        simp only [ruleGuard, decide_eq_true_eq] at hGuard
        subst hGuard
        exact lea_mul3_sound st dst src (fun _ => true)
    | leaMul5 dst src =>
        simp only [ruleGuard, decide_eq_true_eq] at hGuard
        subst hGuard
        exact lea_mul5_sound st dst src (fun _ => true)
    | leaMul9 dst src =>
        simp only [ruleGuard, decide_eq_true_eq] at hGuard
        subst hGuard
        exact lea_mul9_sound st dst src (fun _ => true)
    | leaLeaChain dst src sc1 sc2 =>
        simp only [ruleGuard, decide_eq_true_eq] at hGuard
        subst hGuard
        exact lea_lea_chain_sound st dst src sc1 sc2 (fun _ => true)
    | leaShlChain dst src sc k =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨hk, hNone⟩
        subst hNone
        exact lea_shl_chain_sound st dst src sc k hk (fun _ => true)
    | xor32Zero dst =>
        simp only [ruleGuard, decide_eq_true_eq] at hGuard
        subst hGuard
        exact mov_zero_to_xor32_sound_when_flags_dead st dst (fun _ => true)
    | cmpZeroTest reg =>
        exact cmp_zero_to_test_self_sound_any_live st reg (LiveView.allRegs liveFlags)
    | redTestAnd dst src =>
        apply StateObsEq.of_eq
        exact redundant_test_after_andRR_exact_eq st dst src
    | redTestAdd dst src =>
        simp only [ruleGuard, Bool.and_eq_true, Bool.not_eq_true'] at hGuard
        have hSub : FlagMask.sub liveFlags FlagMask.zsp := by
          refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
          · intro hcf; rw [hGuard.1] at hcf; cases hcf
          · intro hof; rw [hGuard.2] at hof; cases hof
        have hZsp := redundant_test_after_add_sound_zsp st dst src (fun _ => true)
        exact ⟨hZsp.1, FlagsEqOn.mono hSub hZsp.2.1, hZsp.2.2⟩
    | shiftAddLea dst base idx sc =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨⟨_, hNe⟩, hNone⟩
        subst hNone
        exact shift_add_to_lea_sound st dst base idx sc hNe (fun _ => true)
    | andAndFuse dst m1 m2 =>
        apply StateObsEq.of_eq
        exact and_and_fuse_exact_eq st dst m1 m2
    | and64ToAnd32 dst m32 =>
        simp only [ruleGuard, decide_eq_true_eq] at hGuard
        subst hGuard
        exact and64_to_and32_sound st dst m32 (fun _ => true)
    | andShlCommute dst m k =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨hk, hNone⟩
        subst hNone
        exact and_shl_commute_sound st dst m k hk (fun _ => true)
    | shlShrMask dst k =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨⟨hk0, hk64⟩, hNone⟩
        subst hNone
        exact shl_shr_to_mask_sound st dst k hk0 hk64 (fun _ => true)
    | shlShlFuse dst k1 k2 =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨hSum, hNone⟩
        subst hNone
        exact shl_shl_fuse_sound st dst k1 k2 hSum (fun _ => true)
    | shrShrFuse dst k1 k2 =>
        simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨hSum, hNone⟩
        subst hNone
        exact shr_shr_fuse_sound st dst k1 k2 hSum (fun _ => true)

/-- Theorem 6.5 (RC-Safety Preservation of `PeepholeRule`):
    If the source pattern `ruleSrc r` does not write any RC-tracked register, then
    `applyRule cfg liveFlags r` also never writes any RC-tracked register, preserving
    both `RcBalanced` and `MemSafe`. -/
theorem peepholeRule_preserves_rc_safe (cfg : PeepholeConfig) (liveFlags : FlagMask)
    (r : PeepholeRule) (rcRegs : Reg → Bool)
    (hSrc : progSafeForRc rcRegs (ruleSrc r)) :
    progSafeForRc rcRegs (applyRule cfg liveFlags r) := by
  unfold applyRule
  split
  case isFalse => exact hSrc
  case isTrue =>
    intro i hi
    cases r with
    | leaAdd3 dst a b disp =>
        have h0 := hSrc (.movRR dst a) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | leaBaseDispAdd dst a disp =>
        have h0 := hSrc (.movRR dst a) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | leaBaseDispSub dst a disp =>
        have h0 := hSrc (.movRR dst a) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | leaMul3 dst src =>
        have h0 := hSrc (.imulRI dst src 3#64) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | leaMul5 dst src =>
        have h0 := hSrc (.imulRI dst src 5#64) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | leaMul9 dst src =>
        have h0 := hSrc (.imulRI dst src 9#64) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | leaLeaChain dst src sc1 sc2 =>
        have h0 := hSrc (.imulRI dst src ((1#64 + sc1.factor) * (1#64 + sc2.factor)))
          (by simp [ruleSrc])
        simp only [ruleDst, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact h0
    | leaShlChain dst src sc k =>
        have h0 := hSrc (.imulRI dst src ((1#64 + sc.factor) <<< k)) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact h0
    | xor32Zero dst =>
        have h0 := hSrc (.movRI dst 0#64) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | cmpZeroTest reg =>
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; trivial
    | redTestAnd dst src =>
        have h0 := hSrc (.andRR dst src) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | redTestAdd dst src =>
        have h0 := hSrc (.addRR dst src) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | shiftAddLea dst base idx sc =>
        have h0 := hSrc (.movRR dst idx) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | andAndFuse dst m1 m2 =>
        have h0 := hSrc (.andRI dst m1) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | and64ToAnd32 dst m32 =>
        have h0 := hSrc (.andRI dst (m32.zeroExtend 64)) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | andShlCommute dst m k =>
        have h0 := hSrc (.andRI dst m) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact h0
    | shlShrMask dst k =>
        have h0 := hSrc (.shlRI dst k) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | shlShlFuse dst k1 k2 =>
        have h0 := hSrc (.shlRI dst k1) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0
    | shrShrFuse dst k1 k2 =>
        have h0 := hSrc (.shrRI dst k1) (by simp [ruleSrc])
        simp only [ruleDst, List.mem_singleton] at hi; subst hi; exact h0

/-- Theorem 6.6 (`@cryptosafe` DOIT Non-Interference Preservation):
    Applying ANY `PeepholeRule` inside a DOIT-safe context `pfx ++ ruleSrc r ++ sfx`
    produces a DOIT-safe program that satisfies constant-time non-interference across
    all pairs of secret-differing initial states `s1, s2`. -/
theorem peepholeRule_preserves_cryptosafe (cfg : PeepholeConfig) (liveFlags : FlagMask)
    (pfx sfx : List X64Inst) (r : PeepholeRule)
    (hPfx : progIsDoitSafe pfx = true) (hSfx : progIsDoitSafe sfx = true)
    (s1 s2 : CpuState) :
    seqLeak s1 (pfx ++ applyRule cfg liveFlags r ++ sfx) =
    seqLeak s2 (pfx ++ applyRule cfg liveFlags r ++ sfx) := by
  apply doit_prog_noninterference
  have hMid : progIsDoitSafe (applyRule cfg liveFlags r) = true := by
    unfold applyRule
    split
    · exact ruleDst_is_doit_safe r
    · exact ruleSrc_is_doit_safe r
  simp only [progIsDoitSafe, List.all_append, Bool.and_eq_true]
  exact ⟨⟨hPfx, hMid⟩, hSfx⟩

/-- Theorem 6.7 (End-to-End Master Theorem — Register, RFLAGS, Perceus RC & `@cryptosafe`):
    Rewriting `pfx ++ ruleSrc r ++ sfx` to `pfx ++ applyRule cfg (liveFlagsSeq liveOut sfx) r ++ sfx`
    simultaneously preserves:
      1. All 16 registers, linear memory, RC state, and `liveOut` `RFLAGS`;
      2. Perceus `RcBalanced` and `MemSafe` invariants;
      3. `@cryptosafe` Intel DOIT constant-time non-interference across arbitrary secret states. -/
theorem superopt_peephole_rflags_cryptosafe_sound
    (cfg : PeepholeConfig) (liveOut : FlagMask) (extRoots : Word64 → Nat)
    (pfx sfx : List X64Inst) (r : PeepholeRule) (st sSecret : CpuState)
    (hBal : RcBalanced extRoots st) (hSafe : MemSafe st)
    (hRcPfx : progSafeForRc st.rcRegs pfx)
    (hRcSrc : progSafeForRc st.rcRegs (ruleSrc r))
    (hRcSfx : progSafeForRc st.rcRegs sfx)
    (hDoitPfx : progIsDoitSafe pfx = true)
    (hDoitSfx : progIsDoitSafe sfx = true) :
    let orig := pfx ++ ruleSrc r ++ sfx
    let opt  := pfx ++ applyRule cfg (liveFlagsSeq liveOut sfx) r ++ sfx
    StateObsEq (LiveView.allRegs liveOut) (execSeq st orig) (execSeq st opt) ∧
    (RcBalanced extRoots (execSeq st opt) ∧ MemSafe (execSeq st opt)) ∧
    (seqLeak st opt = seqLeak sSecret opt) := by
  refine ⟨?_, ?_, ?_⟩
  · exact peephole_context_congruence liveOut pfx (ruleSrc r)
      (applyRule cfg (liveFlagsSeq liveOut sfx) r) sfx st
      (fun s => peepholeRule_sound cfg (liveFlagsSeq liveOut sfx) r s)
  · apply execSeq_preserves_rc extRoots st _ hBal hSafe
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (hp | hm) | hs
    · exact hRcPfx i hp
    · exact peepholeRule_preserves_rc_safe cfg (liveFlagsSeq liveOut sfx) r st.rcRegs hRcSrc i hm
    · exact hRcSfx i hs
  · exact peepholeRule_preserves_cryptosafe cfg (liveFlagsSeq liveOut sfx) pfx sfx r
      hDoitPfx hDoitSfx st sSecret

/-! ============================================================================
    Part 7: Executable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper zeroed baseline machine state with configurable incoming `RFLAGS` and register map. -/
def mkTestState (regs : Reg → Word64) (flags : RFlags) : CpuState :=
  { regs   := regs
    flags  := flags
    mem    := fun _ => 0#8
    rcHeap := fun _ => 0
    rcRegs := fun _ => false }

/-- Negative Control 7.1: `mov rax, 0` -> `xor eax, eax` is UNSOUND when `ZF` is live. -/
theorem neg_ctrl_xor32_clobbers_live_zf :
    ¬ (∀ st : CpuState,
        (execInst st (.movRI RAX 0#64)).flags.zf =
        (execInst st (.xor32RR RAX RAX)).flags.zf) := by
  intro h
  let st := mkTestState (fun _ => 0#64) ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.2: `mov rax, 0` -> `xor eax, eax` is UNSOUND when `SF` is live. -/
theorem neg_ctrl_xor32_clobbers_live_sf :
    ¬ (∀ st : CpuState,
        (execInst st (.movRI RAX 0#64)).flags.sf =
        (execInst st (.xor32RR RAX RAX)).flags.sf) := by
  intro h
  let st := mkTestState (fun _ => 0#64) ⟨false, true, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.3: `mov rax, 0` -> `xor eax, eax` is UNSOUND when `PF` is live. -/
theorem neg_ctrl_xor32_clobbers_live_pf :
    ¬ (∀ st : CpuState,
        (execInst st (.movRI RAX 0#64)).flags.pf =
        (execInst st (.xor32RR RAX RAX)).flags.pf) := by
  intro h
  let st := mkTestState (fun _ => 0#64) ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.4: `mov rax, 0` -> `xor eax, eax` is UNSOUND when `CF` is live. -/
theorem neg_ctrl_xor32_clobbers_live_cf :
    ¬ (∀ st : CpuState,
        (execInst st (.movRI RAX 0#64)).flags.cf =
        (execInst st (.xor32RR RAX RAX)).flags.cf) := by
  intro h
  let st := mkTestState (fun _ => 0#64) ⟨false, false, false, true, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.5: `mov rax, 0` -> `xor eax, eax` is UNSOUND when `OF` is live. -/
theorem neg_ctrl_xor32_clobbers_live_of :
    ¬ (∀ st : CpuState,
        (execInst st (.movRI RAX 0#64)).flags.of =
        (execInst st (.xor32RR RAX RAX)).flags.of) := by
  intro h
  let st := mkTestState (fun _ => 0#64) ⟨false, false, false, false, true⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.6: `cmp rax, 1` -> `test rax, rax` is UNSOUND (nonzero immediate). -/
theorem neg_ctrl_cmp_nonzero_to_test_unsound :
    ¬ (∀ st : CpuState,
        (execInst st (.cmpRI RAX 1#64)).flags =
        (execInst st (.testRR RAX RAX)).flags) := by
  intro h
  let st := mkTestState (fun _ => 1#64) ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.7: `lea` 3-address `add` is UNSOUND when `CF` is live (`LEA` does not
    set `CF` on 64-bit unsigned carry wrap-around). -/
theorem neg_ctrl_lea_add3_unsound_when_cf_live :
    ¬ (∀ st : CpuState,
        (execSeq st [.movRR RAX RDI, .addRR RAX RSI, .addRI RAX 0#64]).flags.cf =
        (execSeq st [.leaSib RAX RDI RSI .s1 0#64]).flags.cf) := by
  intro h
  let st := mkTestState
    (fun r => if r == RDI then BitVec.ofNat 64 (2^64 - 1) else if r == RSI then 1#64 else 0#64)
    ⟨false, false, false, false, false⟩
  -- Note: `addRR` sets CF=1, then `addRI 0` clears CF=0; use disp = 1 instead:
  have _ := h st
  let st2 := mkTestState
    (fun r => if r == RDI then BitVec.ofNat 64 (2^64 - 1) else 0#64)
    ⟨false, false, false, true, false⟩
  -- For `st2`, incoming CF=true is preserved by LEA, whereas `addRI RAX 0` sets CF=false!
  have h2 := h st2
  revert h2; decide

/-- Negative Control 7.8: `lea` 3-address `add` fails when `dst = b` (`mov dst, a` clobbers `b`). -/
theorem neg_ctrl_lea_add3_dest_alias_unsound :
    ¬ (∀ st : CpuState,
        (execSeq st [.movRR RAX RDI, .addRR RAX RAX, .addRI RAX 0#64]).regs RAX =
        (execSeq st [.leaSib RAX RDI RAX .s1 0#64]).regs RAX) := by
  intro h
  let st := mkTestState
    (fun r => if r == RDI then 10#64 else if r == RAX then 3#64 else 0#64)
    ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.9: `imul rax, rdi, 3` -> `lea rax, [rdi + rdi*2]` is UNSOUND when `OF`
    is live (`imul` sets `OF=1` on signed overflow, `lea` preserves `OF=0`). -/
theorem neg_ctrl_lea_mul3_unsound_when_of_live :
    ¬ (∀ st : CpuState,
        (execInst st (.imulRI RAX RDI 3#64)).flags.of =
        (execInst st (.leaSib RAX RDI RDI .s2 0#64)).flags.of) := by
  intro h
  let st := mkTestState
    (fun r => if r == RDI then BitVec.ofNat 64 (2^62) else 0#64)
    ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.10: Eliding `test rax, rax` after `add rax, rdi` is UNSOUND when `CF`
    is live (`add` can set `CF=1` on carry, whereas `test` unconditionally clears `CF=0`). -/
theorem neg_ctrl_redundant_test_after_add_unsound_when_cf_live :
    ¬ (∀ st : CpuState,
        (execSeq st [.addRR RAX RDI, .testRR RAX RAX]).flags.cf =
        (execSeq st [.addRR RAX RDI]).flags.cf) := by
  intro h
  let st := mkTestState
    (fun r => if r == RAX then BitVec.ofNat 64 (2^64 - 1) else if r == RDI then 1#64 else 0#64)
    ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.11: Fusing `shl rax, 32; shl rax, 32` into `shl rax, 64` is UNSOUND
    because x86-64 masks shift counts mod 64 (`64 % 64 = 0`, leaving `rax` unchanged instead of 0). -/
theorem neg_ctrl_shift_fuse_unsound_when_sum_ge_64 :
    ¬ (∀ st : CpuState,
        (execSeq st [.shlRI RAX 32, .shlRI RAX 32]).regs RAX =
        (execSeq st [.shlRI RAX 64]).regs RAX) := by
  intro h
  let st := mkTestState (fun _ => 1#64) ⟨false, false, false, false, false⟩
  have h1 := h st
  revert h1; decide

/-- Negative Control 7.12 (`@cryptosafe` Violation):
    Replacing a DOIT-safe instruction with a secret-dependent branch (`branchOnReg`)
    breaks constant-time non-interference (leaks secret bit in `seqLeak`). -/
theorem neg_ctrl_non_doit_branch_leaks_secret :
    ¬ (∀ s1 s2 : CpuState, seqLeak s1 [.branchOnReg RDI] = seqLeak s2 [.branchOnReg RDI]) := by
  intro h
  let s1 := mkTestState (fun _ => 0#64) ⟨false, false, false, false, false⟩
  let s2 := mkTestState (fun _ => 1#64) ⟨false, false, false, false, false⟩
  have h1 := h s1 s2
  revert h1; decide

/-- Negative Control 7.13 (Perceus RC Conservation Violation):
    If an unguarded rewrite overwrites an RC-tracked register (`rcRegs RAX = true`),
    `RcBalanced` is violated (live pointer count drops from 1 to 0 while `rcHeap` stays 1). -/
theorem neg_ctrl_clobber_rc_reg_breaks_rc_balance :
    ∃ (st : CpuState),
      RcBalanced (fun _ => 0) st ∧
      ¬ RcBalanced (fun _ => 0) (execInst st (.xor32RR RAX RAX)) := by
  let ptr : Word64 := 4096#64
  let st : CpuState := {
    regs   := fun r => if r == RAX then ptr else 0#64
    flags  := ⟨false, false, false, false, false⟩
    mem    := fun _ => 0#8
    rcHeap := fun a => if a == ptr then 1 else 0
    rcRegs := fun r => r == RAX
  }
  refine ⟨st, ?_, ?_⟩
  · intro addr
    by_cases h : addr = ptr
    · subst h; decide
    · have h1 : (if addr == ptr then 1 else 0) = 0 := by simp [h]
      have h2 : countRcRegRefs st addr = 0 := by
        unfold countRcRegRefs
        simp [st, List.finRange, RAX, Ne.symm h]
      change (if addr == ptr then 1 else 0) = countRcRegRefs st addr + 0
      rw [h1, h2]
  · intro hBal
    have hPtr := hBal ptr
    revert hPtr; decide

/-! ============================================================================
    Part 8: Kernel-Checked Positive Witnesses (`decide`) & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 8.1: `lea` mul-by-3/5/9 exact agreement on `0x123456789ABCDEF0`. -/
theorem witness_lea_mul_3_5_9 :
    let x : Word64 := BitVec.ofNat 64 0x123456789ABCDEF0
    (x + x * 2#64 + 0#64 = x * 3#64) ∧
    (x + x * 4#64 + 0#64 = x * 5#64) ∧
    (x + x * 8#64 + 0#64 = x * 9#64) := by
  decide

/-- Witness 8.2: `cmp r, 0` vs `test r, r` exact agreement across boundary values
    (`0`, `1`, `-1`, `INT64_MIN`, `INT64_MAX`) on all 5 flags. -/
theorem witness_cmp_zero_test_boundaries :
    let vals : List Word64 :=
      [0#64, 1#64, BitVec.ofNat 64 (2^64 - 1), BitVec.ofNat 64 (2^63), BitVec.ofNat 64 (2^63 - 1)]
    vals.all (fun x => decide (subFlags64 x 0#64 = logicFlags64 (x &&& x))) = true := by
  decide

/-- Witness 8.3: `shl + shr` bitfield clear equals `and ((1 <<< (64 - k)) - 1)` for `k = 48`
    (extracting low 16 bits) and `k = 32` (extracting low 32 bits). -/
theorem witness_shl_shr_mask_fusion :
    let x : Word64 := BitVec.ofNat 64 0xFEDCBA9876543210
    ((x <<< 48) >>> 48 = x &&& ((1#64 <<< 16) - 1#64)) ∧
    ((x <<< 32) >>> 32 = x &&& ((1#64 <<< 32) - 1#64)) := by
  decide

/-- Witness 8.4: `@cryptosafe` guard disables `leaAdd3` while allowing `cmpZeroTest` and
    `andAndFuse`, and all emitted target sequences are DOIT-safe. -/
theorem witness_cryptosafe_guard_behavior :
    let cfgCrypto : PeepholeConfig := ⟨true, true⟩
    ruleGuard cfgCrypto FlagMask.none (.leaAdd3 RAX RDI RSI 16#64) = false ∧
    ruleGuard cfgCrypto FlagMask.all (.cmpZeroTest RAX) = true ∧
    ruleGuard cfgCrypto FlagMask.all (.andAndFuse RAX 0xFF00#64 0x0FF0#64) = true ∧
    progIsDoitSafe (ruleDst (.cmpZeroTest RAX)) = true := by
  decide

end ZedVerify.SuperoptPeepholeRflagsSound

-- Zero-Trust Axiom Audit (`#guard_msgs` verifies only standard Lean core axioms, zero `sorryAx`)

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.doit_prog_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.doit_prog_noninterference

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.lea_add3_sound_dead_flags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.lea_add3_sound_dead_flags

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.lea_mul3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.lea_mul3_sound

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.mov_zero_to_xor32_sound_iff_flags_dead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.mov_zero_to_xor32_sound_iff_flags_dead

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.cmp_zero_to_test_self_exact_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.cmp_zero_to_test_self_exact_eq

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.shl_shr_to_bzhi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.shl_shr_to_bzhi_sound

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.peephole_context_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.peephole_context_congruence

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.superopt_peephole_rflags_cryptosafe_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.superopt_peephole_rflags_cryptosafe_sound

/--
info: 'ZedVerify.SuperoptPeepholeRflagsSound.neg_ctrl_clobber_rc_reg_breaks_rc_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SuperoptPeepholeRflagsSound.neg_ctrl_clobber_rc_reg_breaks_rc_balance
