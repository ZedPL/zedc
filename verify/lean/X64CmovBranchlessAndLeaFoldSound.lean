/-
  Wave 82 — Formal Verification (`w82_lean_06_cmov_lea_sound`):
  x86-64 Branchless `cmovcc` If-Conversion & `LEA` Strength-Reduction Soundness
  (`verify/lean/X64CmovBranchlessAndLeaFoldSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero `sorry`,
  zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `partial`,
  zero `native_decide`).

  Faithfully mirrors the actual Zed x86-64 backend implementation:
  - `zed/backend/x64_full/if_convert.zed`:
    `X64_IF_CONV_K` (`max_arm_insns = 4`, `two_targets = 2`, `cc_inv_bit = 1`),
    `x64_if_op_is_pure_trap_free`, `x64_if_arm_is_pure_trap_free` (pure/trap-free check,
    `@cryptosafe` DOIT secret-shift prohibition, checked-int rejection), 1- & 2-target
    diamond `cmp/test + cmovcc` emission with pure arms evaluated before `cmp`.
  - `zed/backend/x64_full/x64_branchless_cmov.zed`:
    Low-ZIR diamond conversion to branchless `select` (`cmovcc`) with fail-closed guards.
  - `zed/backend/x64_full/superopt.zed`:
    `x64_encode_lea_sib` (`scale ∈ 0..=3` -> `s ∈ {1, 2, 4, 8}`, `index ≠ RSP (4)`,
    `fits_i32 disp`), `LEA1_SCALE` (`{2, 3, 5, 9}`), `LEA2_LEA_PLAN`
    (`{6, 10, 15, 18, 25, 27, 45, 81}`), `LEA2_SHL_PLAN`
    (`{12, 20, 24, 36, 40, 48, 72, 80, 96, 144, 160, 192, 288, 320, 576}`),
    `x64_lower_mul_const`, and 3-operand `x64_lower_add3` with `RSP` base/index commutation.

  Main Results Proved:
  1. Pure-value diamond select -> `cmovcc` preserves exact semantics (dst value, live registers,
     memory, I/O log, `RFLAGS`, zero traps) for both 1-target and 2-target diamonds, and
     guarantees `@cryptosafe` constant-time trace non-interference across arbitrary secret inputs.
  2. `lea [base + idx * s + disp]` for `s ∈ {1, 2, 4, 8}` and `x * {2, 3, 5, 9}` (plus all
     2-step `LEA; LEA` and `LEA; SHL` strength-reduction plans and 3-operand `add3`) equals
     exact modular 64-bit (`BitVec 64`) arithmetic while preserving `RFLAGS` and trace, and
     fails closed on `index = RSP (4)`, invalid scale, or out-of-range displacement.
  3. Side-effecting (`storeMem`, `callExt`, `rcInc`, `rcDec`), trapping (`sdiv`, `udiv`, `srem`,
     `urem`, `checkedAdd`, `checkedSub`, `checkedMul`, `loadMem`, `trapInst`), DOIT-violating
     (`@cryptosafe` secret-dependent shifts), and over-budget branch arms are rejected
     fail-closed, backed by concrete counterexamples (`ce_1`..`ce_7`) proving necessity.
-/

namespace X64CmovBranchlessAndLeaFoldSound

/-! ## 1. x86-64 Machine Model: Registers, 64-bit Words, `RFLAGS`, `CC`, and Leakage Trace -/

/-- Architectural x86-64 general-purpose register index (`0..=15`). -/
abbrev Reg := Fin 16

/-- 64-bit machine word (exact modular `2^64` arithmetic). -/
abbrev Word := BitVec 64

/-- Architectural `RSP` register (`4`), forbidden as a SIB index register. -/
def regRSP : Reg := ⟨4, by decide⟩

/-- Architectural `RBP` register (`5`). -/
def regRBP : Reg := ⟨5, by decide⟩

/-- Architectural `RAX` register (`0`). -/
def regRAX : Reg := ⟨0, by decide⟩

/-- Architectural `RCX` register (`1`). -/
def regRCX : Reg := ⟨1, by decide⟩

/-- Architectural `RDX` register (`2`). -/
def regRDX : Reg := ⟨2, by decide⟩

/-- Architectural `RBX` register (`3`). -/
def regRBX : Reg := ⟨3, by decide⟩

/-- Architectural `RSI` register (`6`). -/
def regRSI : Reg := ⟨6, by decide⟩

/-- Architectural `RDI` register (`7`). -/
def regRDI : Reg := ⟨7, by decide⟩

/-- Architectural x86-64 `RFLAGS` status bits relevant to `cmp`/`cmovcc`/`jcc`. -/
structure RFlags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Standard x86-64 condition codes (`CC`) paired with their bitwise-inverted complements. -/
inductive CC where
  | e   -- ZF = 1
  | ne  -- ZF = 0
  | b   -- CF = 1 (unsigned <)
  | ae  -- CF = 0 (unsigned >=)
  | be  -- CF = 1 ∨ ZF = 1 (unsigned <=)
  | a   -- CF = 0 ∧ ZF = 0 (unsigned >)
  | l   -- SF ≠ OF (signed <)
  | ge  -- SF = OF (signed >=)
  | le  -- ZF = 1 ∨ SF ≠ OF (signed <=)
  | g   -- ZF = 0 ∧ SF = OF (signed >)
  deriving DecidableEq, Repr

/-- Condition-code negation (`cc ^^^ 1` in x86-64 encoding, `X64_IF_CONV_K[#cc_inv_bit] = 1`). -/
def invertCC : CC → CC
  | .e  => .ne
  | .ne => .e
  | .b  => .ae
  | .ae => .b
  | .be => .a
  | .a  => .be
  | .l  => .ge
  | .ge => .l
  | .le => .g
  | .g  => .le

/-- Exact x86-64 `RFLAGS` evaluation for condition code `cc`. -/
def evalCC (cc : CC) (fl : RFlags) : Bool :=
  match cc with
  | .e  => fl.zf
  | .ne => !fl.zf
  | .b  => fl.cf
  | .ae => !fl.cf
  | .be => fl.cf || fl.zf
  | .a  => !fl.cf && !fl.zf
  | .l  => fl.sf != fl.of
  | .ge => fl.sf == fl.of
  | .le => fl.zf || (fl.sf != fl.of)
  | .g  => !fl.zf && (fl.sf == fl.of)

/-- `invertCC` is an exact Boolean complement of `evalCC` across all `RFlags`. -/
theorem evalCC_invert (cc : CC) (fl : RFlags) :
    evalCC (invertCC cc) fl = !(evalCC cc fl) := by
  cases cc <;> cases fl with
  | mk zf cf sf of =>
    cases zf <;> cases cf <;> cases sf <;> cases of <;> rfl

/-- `invertCC` is an involution. -/
theorem invertCC_involutive (cc : CC) : invertCC (invertCC cc) = cc := by
  cases cc <;> rfl

/-- Exact x86-64 `cmp lhs, rhs` flag computation (`lhs - rhs`). -/
def cmpFlags (lhs rhs : Word) : RFlags :=
  let diff := lhs - rhs
  { zf := lhs == rhs
    cf := lhs < rhs
    sf := diff.msb
    of := (lhs.msb != rhs.msb) && (diff.msb != lhs.msb) }

/-- Attacker-observable side-channel and microarchitectural trace events.
    Constant-time (`@cryptosafe`) requires that two runs differing only in secret data
    produce identical `List TraceEvent` traces. -/
inductive TraceEvent where
  | branch (taken : Bool)
  | memRead (addr : Word)
  | memWrite (addr : Word)
  | varTimeShift (count : BitVec 6)
  | extCall (fnId : Nat)
  | trapEvent (code : Nat)
  deriving DecidableEq, Repr

/-- x86-64 architectural + observable trace state. -/
structure MachineState where
  regs  : Reg → Word
  flags : RFlags
  mem   : Word → Word
  ioLog : List (Nat × Word)
  trace : List TraceEvent

/-- Update a single GPR in `MachineState`. -/
def MachineState.setReg (st : MachineState) (r : Reg) (v : Word) : MachineState :=
  { st with regs := fun x => if x == r then v else st.regs x }

/-- Append an observable leakage event to `st.trace`. -/
def MachineState.emitTrace (st : MachineState) (ev : TraceEvent) : MachineState :=
  { st with trace := st.trace ++ [ev] }

/-- Execution outcome: normal completion or synchronous hardware/runtime trap. -/
inductive Outcome where
  | ok (st : MachineState)
  | trap (code : Nat) (st : MachineState)

/-- Register-update helper lemma (same register). -/
@[simp] theorem setReg_regs_self (st : MachineState) (r : Reg) (v : Word) :
    (st.setReg r v).regs r = v := by
  simp [MachineState.setReg]

/-- Register-update helper lemma (distinct register). -/
@[simp] theorem setReg_regs_ne (st : MachineState) {r r' : Reg} (v : Word) (h : r' ≠ r) :
    (st.setReg r v).regs r' = st.regs r' := by
  simp only [MachineState.setReg, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. `LEA` SIB Scale Factor & Exact 64-bit Modular Arithmetic -/

/-- SIB scale exponent (`0..=3`) mapping to scale factor `s ∈ {1, 2, 4, 8}`. -/
abbrev SibScale := Fin 4

/-- Architectural SIB scale multiplier `2^sc ∈ {1, 2, 4, 8}`. -/
def scaleFactor (sc : SibScale) : Word :=
  BitVec.ofNat 64 (1 <<< sc.val)

/-- Exact 64-bit architectural semantics of `lea dst, [base + idx * s + disp32]`. -/
def evalLeaSib (base idx : Word) (sc : SibScale) (disp : BitVec 32) : Word :=
  base + idx * scaleFactor sc + BitVec.signExtend 64 disp

/-- Helper: `(scaleFactor sc).toNat = 2 ^ sc.val`. -/
theorem scaleFactor_toNat (sc : SibScale) :
    (scaleFactor sc).toNat = 2 ^ sc.val := by
  rcases sc with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- `scaleFactor sc` is always one of `{1, 2, 4, 8}`. -/
theorem scaleFactor_values (sc : SibScale) :
    scaleFactor sc = 1#64 ∨ scaleFactor sc = 2#64 ∨
    scaleFactor sc = 4#64 ∨ scaleFactor sc = 8#64 := by
  rcases sc with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

/-- `idx * scaleFactor sc` equals `idx <<< sc.val` for all 64-bit words and `sc ∈ {0,1,2,3}`. -/
theorem mul_scaleFactor_eq_shiftLeft (idx : Word) (sc : SibScale) :
    idx * scaleFactor sc = idx <<< sc.val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, scaleFactor_toNat, Nat.shiftLeft_eq]

/-- `evalLeaSib` equals shift-based effective address `base + (idx <<< sc) + sext64(disp)`. -/
theorem evalLeaSib_eq_shift (base idx : Word) (sc : SibScale) (disp : BitVec 32) :
    evalLeaSib base idx sc disp = base + (idx <<< sc.val) + BitVec.signExtend 64 disp := by
  unfold evalLeaSib
  rw [mul_scaleFactor_eq_shiftLeft]

/-- Explicit expansion of `evalLeaSib` for each architectural scale `s ∈ {1, 2, 4, 8}`. -/
theorem evalLeaSib_explicit_scales (base idx : Word) (disp : BitVec 32) :
    evalLeaSib base idx ⟨0, by decide⟩ disp = base + idx + BitVec.signExtend 64 disp ∧
    evalLeaSib base idx ⟨1, by decide⟩ disp = base + idx * 2#64 + BitVec.signExtend 64 disp ∧
    evalLeaSib base idx ⟨2, by decide⟩ disp = base + idx * 4#64 + BitVec.signExtend 64 disp ∧
    evalLeaSib base idx ⟨3, by decide⟩ disp = base + idx * 8#64 + BitVec.signExtend 64 disp := by
  refine ⟨?_, rfl, rfl, rfl⟩
  apply BitVec.eq_of_toNat_eq
  simp only [evalLeaSib, scaleFactor, BitVec.toNat_add, BitVec.toNat_mul]
  have h1 : (BitVec.ofNat 64 (1 <<< 0)).toNat = 1 := by decide
  rw [h1, Nat.mul_one, Nat.mod_eq_of_lt idx.isLt]

/-- `evalLeaSib` equals exact unsigned modular arithmetic `mod 2^64` for all `s ∈ {1, 2, 4, 8}`. -/
theorem evalLeaSib_eq_mod64 (base idx : Word) (sc : SibScale) (disp : BitVec 32) :
    (evalLeaSib base idx sc disp).toNat =
      (base.toNat + idx.toNat * (2 ^ sc.val) + (BitVec.signExtend 64 disp).toNat) % 2 ^ 64 := by
  unfold evalLeaSib
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, scaleFactor_toNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

/-- General algebraic identity for single-instruction self-LEA:
    `lea [x + x * 2^sc + 0] = x * (1 + 2^sc)` exact over all `BitVec 64`. -/
theorem evalLeaSib_self_eq (x : Word) (sc : SibScale) :
    evalLeaSib x x sc 0#32 = x * BitVec.ofNat 64 (1 + 2 ^ sc.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [evalLeaSib_eq_mod64, BitVec.toNat_mul]
  have hz : (BitVec.signExtend 64 0#32).toNat = 0 := by decide
  have hc : (BitVec.ofNat 64 (1 + 2 ^ sc.val)).toNat = 1 + 2 ^ sc.val := by
    rcases sc with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  rw [hz, hc, Nat.add_zero, Nat.mul_add, Nat.mul_one]

/-- Single-instruction `LEA` multiply strength-reduction (`LEA1_SCALE`: `x * {2, 3, 5, 9}`):
    exact across all `2^64` 64-bit bitvector inputs including wrap-around! -/
theorem lea_mul_2_3_5_9_exact (x : Word) :
    evalLeaSib x x ⟨0, by decide⟩ 0#32 = x * 2#64 ∧
    evalLeaSib x x ⟨1, by decide⟩ 0#32 = x * 3#64 ∧
    evalLeaSib x x ⟨2, by decide⟩ 0#32 = x * 5#64 ∧
    evalLeaSib x x ⟨3, by decide⟩ 0#32 = x * 9#64 :=
  ⟨evalLeaSib_self_eq x ⟨0, by decide⟩,
   evalLeaSib_self_eq x ⟨1, by decide⟩,
   evalLeaSib_self_eq x ⟨2, by decide⟩,
   evalLeaSib_self_eq x ⟨3, by decide⟩⟩

/-- Individual theorem: `lea [x + x*2 + 0] = x * 3` (mod 2^64). -/
theorem lea_mul_3_exact (x : Word) :
    evalLeaSib x x ⟨1, by decide⟩ 0#32 = x * 3#64 :=
  (lea_mul_2_3_5_9_exact x).2.1

/-- Individual theorem: `lea [x + x*4 + 0] = x * 5` (mod 2^64). -/
theorem lea_mul_5_exact (x : Word) :
    evalLeaSib x x ⟨2, by decide⟩ 0#32 = x * 5#64 :=
  (lea_mul_2_3_5_9_exact x).2.2.1

/-- Individual theorem: `lea [x + x*8 + 0] = x * 9` (mod 2^64). -/
theorem lea_mul_9_exact (x : Word) :
    evalLeaSib x x ⟨3, by decide⟩ 0#32 = x * 9#64 :=
  (lea_mul_2_3_5_9_exact x).2.2.2

/-- Exact `LEA; LEA` 2-instruction multiply composition (`LEA2_LEA_PLAN`). -/
def evalLea2Lea (x : Word) (s1 s2 : SibScale) : Word :=
  let t := evalLeaSib x x s1 0#32
  evalLeaSib t t s2 0#32

/-- Exact `LEA; SHL` 2-instruction multiply composition (`LEA2_SHL_PLAN`). -/
def evalLea2Shl (x : Word) (s1 : SibScale) (sh : Nat) : Word :=
  evalLeaSib x x s1 0#32 <<< sh

/-- Helper: `(1 + 2 ^ sc.val) % 2 ^ 64 = 1 + 2 ^ sc.val`. -/
theorem one_add_pow_mod64 (sc : SibScale) : (1 + 2 ^ sc.val) % 2 ^ 64 = 1 + 2 ^ sc.val := by
  rcases sc with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- General algebraic identity for `LEA; LEA` composition over all `BitVec 64`. -/
theorem evalLea2Lea_eq (x : Word) (s1 s2 : SibScale) :
    evalLea2Lea x s1 s2 = x * BitVec.ofNat 64 ((1 + 2 ^ s1.val) * (1 + 2 ^ s2.val)) := by
  unfold evalLea2Lea
  rw [evalLeaSib_self_eq, evalLeaSib_self_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, one_add_pow_mod64]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

/-- General algebraic identity for `LEA; SHL` composition over all `BitVec 64`. -/
theorem evalLea2Shl_eq (x : Word) (s1 : SibScale) (sh : Nat) :
    evalLea2Shl x s1 sh = x * BitVec.ofNat 64 ((1 + 2 ^ s1.val) * 2 ^ sh) := by
  unfold evalLea2Shl
  rw [evalLeaSib_self_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
             Nat.shiftLeft_eq, one_add_pow_mod64]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

/-- Encoded multiply-by-constant strength-reduction plan mirroring `superopt.zed`. -/
inductive MulConstPlan where
  | lea1 (s1 : SibScale)
  | lea2Lea (s1 s2 : SibScale)
  | lea2Shl (s1 : SibScale) (sh : Nat)
  deriving DecidableEq, Repr

/-- Exact mathematical multiplier computed by a `MulConstPlan`. -/
def MulConstPlan.factor : MulConstPlan → Nat
  | .lea1 s1       => 1 + 2 ^ s1.val
  | .lea2Lea s1 s2 => (1 + 2 ^ s1.val) * (1 + 2 ^ s2.val)
  | .lea2Shl s1 sh => (1 + 2 ^ s1.val) * 2 ^ sh

/-- Exact table of all 27 supported constants mirroring `LEA1_SCALE`, `LEA2_LEA_PLAN`,
    and `LEA2_SHL_PLAN` in `zed/backend/x64_full/superopt.zed`. -/
def mulConstTable : List (Nat × MulConstPlan) :=
  [ -- LEA1_SCALE
    (2,   .lea1 ⟨0, by decide⟩),
    (3,   .lea1 ⟨1, by decide⟩),
    (5,   .lea1 ⟨2, by decide⟩),
    (9,   .lea1 ⟨3, by decide⟩),
    -- LEA2_LEA_PLAN
    (6,   .lea2Lea ⟨1, by decide⟩ ⟨0, by decide⟩),
    (10,  .lea2Lea ⟨2, by decide⟩ ⟨0, by decide⟩),
    (15,  .lea2Lea ⟨1, by decide⟩ ⟨2, by decide⟩),
    (18,  .lea2Lea ⟨3, by decide⟩ ⟨0, by decide⟩),
    (25,  .lea2Lea ⟨2, by decide⟩ ⟨2, by decide⟩),
    (27,  .lea2Lea ⟨1, by decide⟩ ⟨3, by decide⟩),
    (45,  .lea2Lea ⟨2, by decide⟩ ⟨3, by decide⟩),
    (81,  .lea2Lea ⟨3, by decide⟩ ⟨3, by decide⟩),
    -- LEA2_SHL_PLAN
    (12,  .lea2Shl ⟨1, by decide⟩ 2),
    (20,  .lea2Shl ⟨2, by decide⟩ 2),
    (24,  .lea2Shl ⟨1, by decide⟩ 3),
    (36,  .lea2Shl ⟨3, by decide⟩ 2),
    (40,  .lea2Shl ⟨2, by decide⟩ 3),
    (48,  .lea2Shl ⟨1, by decide⟩ 4),
    (72,  .lea2Shl ⟨3, by decide⟩ 3),
    (80,  .lea2Shl ⟨2, by decide⟩ 4),
    (96,  .lea2Shl ⟨1, by decide⟩ 5),
    (144, .lea2Shl ⟨3, by decide⟩ 4),
    (160, .lea2Shl ⟨2, by decide⟩ 5),
    (192, .lea2Shl ⟨1, by decide⟩ 6),
    (288, .lea2Shl ⟨3, by decide⟩ 5),
    (320, .lea2Shl ⟨2, by decide⟩ 6),
    (576, .lea2Shl ⟨3, by decide⟩ 6) ]

/-- Every entry `(c, p)` in `mulConstTable` satisfies `p.factor = c`. -/
theorem mulConstTable_all_valid :
    mulConstTable.all (fun e => e.1 == e.2.factor) = true := by
  decide

/-- Exact lookup mirroring `x64_lower_mul_const` in `superopt.zed`, plus fail-closed `RSP` rejection. -/
def x64LowerMulConst (dst src : Reg) (c : Nat) : Option MulConstPlan :=
  if dst == regRSP || src == regRSP then
    none
  else
    (mulConstTable.find? (fun e => e.1 == c)).map Prod.snd

/-- Semantics of a `MulConstPlan` on 64-bit word `x`. -/
def evalMulConstPlan (p : MulConstPlan) (x : Word) : Word :=
  match p with
  | .lea1 s1        => evalLeaSib x x s1 0#32
  | .lea2Lea s1 s2  => evalLea2Lea x s1 s2
  | .lea2Shl s1 sh  => evalLea2Shl x s1 sh

/-- General semantics theorem: every `MulConstPlan` multiplies `x` by `p.factor` (mod `2^64`). -/
theorem evalMulConstPlan_eq_factor (p : MulConstPlan) (x : Word) :
    evalMulConstPlan p x = x * BitVec.ofNat 64 p.factor := by
  cases p with
  | lea1 s1       => exact evalLeaSib_self_eq x s1
  | lea2Lea s1 s2 => exact evalLea2Lea_eq x s1 s2
  | lea2Shl s1 sh => exact evalLea2Shl_eq x s1 sh

/-- Every single plan emitted by `x64LowerMulConst` (all 27 supported constants in `superopt.zed`:
    `{2,3,5,9}`, `{6,10,15,18,25,27,45,81}`, and `{12,20,24,36,40,48,72,80,96,144,160,192,288,320,576}`)
    computes exact 64-bit modular multiplication `x * c` across all `2^64` inputs! -/
theorem x64LowerMulConst_exact (dst src : Reg) (c : Nat) (p : MulConstPlan) (x : Word)
    (h : x64LowerMulConst dst src c = some p) :
    evalMulConstPlan p x = x * BitVec.ofNat 64 c := by
  unfold x64LowerMulConst at h
  split at h
  · cases h
  · cases hfind : mulConstTable.find? (fun e => e.1 == c) with
    | none => simp [hfind] at h
    | some e =>
        simp only [hfind, Option.map_some, Option.some.injEq] at h
        have hmem : e ∈ mulConstTable := List.mem_of_find?_eq_some hfind
        have hbeq : (e.1 == c) = true := @List.find?_some _ (fun x : Nat × MulConstPlan => x.1 == c) _ _ hfind
        have heq_c : e.1 = c := eq_of_beq hbeq
        have hall := List.all_eq_true.mp mulConstTable_all_valid e hmem
        have hfac : e.1 = e.2.factor := eq_of_beq hall
        subst h
        rw [evalMulConstPlan_eq_factor, ← hfac, heq_c]

/-- `x64_encode_lea_sib` validity predicate mirroring `zed/backend/x64_full/superopt.zed`:
    registers in `0..=15`, `index ≠ 4` (`RSP`), `scale ∈ 0..=3`, `disp ∈ [-2^31, 2^31 - 1]`. -/
def leaSibEncodeValid (dst base idx scale : Nat) (disp : Int) : Bool :=
  dst < 16 && base < 16 && idx < 16 && idx != 4 && scale <= 3 &&
    (-2147483648 <= disp) && (disp <= 2147483647)

/-- Fail-closed encoding guard: `index = RSP (4)` or `scale > 3` is always rejected. -/
theorem leaSibEncodeValid_rejects_rsp_and_bad_scale (dst base idx scale : Nat) (disp : Int)
    (h : idx = 4 ∨ scale > 3) :
    leaSibEncodeValid dst base idx scale disp = false := by
  unfold leaSibEncodeValid
  rcases h with rfl | hgt
  · simp
  · have hle : decide (scale ≤ 3) = false := decide_eq_false (Nat.not_le_of_gt hgt)
    simp [hle]

/-- 3-operand `LEA` addition `dst = a + b + disp` mirroring `x64_lower_add3` in `superopt.zed`.
    Commutes `(a, b)` when `b == RSP` so `RSP` is placed in the SIB base slot, and fails closed
    when both `a` and `b` are `RSP`. -/
def x64LowerAdd3 (dst a b : Reg) (disp : BitVec 32) : Option (Reg × Reg × Reg × SibScale × BitVec 32) :=
  if a == regRSP && b == regRSP then
    none
  else if b == regRSP then
    some (dst, b, a, ⟨0, by decide⟩, disp)
  else
    some (dst, a, b, ⟨0, by decide⟩, disp)

/-- `x64LowerAdd3` never puts `RSP` in the SIB index slot and computes exact `a + b + sext64(disp)`. -/
theorem x64LowerAdd3_sound (dst a b : Reg) (disp : BitVec 32)
    (rd rb ri : Reg) (sc : SibScale) (d : BitVec 32)
    (regs : Reg → Word)
    (h : x64LowerAdd3 dst a b disp = some (rd, rb, ri, sc, d)) :
    rd = dst ∧
    ri ≠ regRSP ∧
    evalLeaSib (regs rb) (regs ri) sc d = regs a + regs b + BitVec.signExtend 64 disp := by
  unfold x64LowerAdd3 at h
  by_cases hab : (a == regRSP && b == regRSP) = true
  · simp [hab] at h
  · have habF : (a == regRSP && b == regRSP) = false := Bool.eq_false_iff.mpr hab
    simp only [habF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hb : (b == regRSP) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have ha_ne : a ≠ regRSP := by
        intro ha
        have : (a == regRSP && b == regRSP) = true := by simp [ha, hb]
        exact hab this
      refine ⟨rfl, ha_ne, ?_⟩
      rw [(evalLeaSib_explicit_scales (regs b) (regs a) disp).1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add]
      rw [Nat.add_comm (regs b).toNat (regs a).toNat]
    · have hbF : (b == regRSP) = false := Bool.eq_false_iff.mpr hb
      simp only [hbF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hb_ne : b ≠ regRSP := by
        intro hbe
        exact hb (by simp [hbe])
      refine ⟨rfl, hb_ne, ?_⟩
      exact (evalLeaSib_explicit_scales (regs a) (regs b) disp).1

/-! ## 3. Arm Instruction Semantics, Purity / Trap-Freedom / DOIT Classification -/

/-- Signed 64-bit overflow check for `a + b`. -/
def signedAddOverflows (a b : Word) : Bool :=
  let sum := a + b
  (a.msb == b.msb) && (sum.msb != a.msb)

/-- Signed 64-bit overflow check for `a - b`. -/
def signedSubOverflows (a b : Word) : Bool :=
  let diff := a - b
  (a.msb != b.msb) && (diff.msb != a.msb)

/-- Signed 64-bit overflow check for `a * b` (exact via `Int` product range). -/
def signedMulOverflows (a b : Word) : Bool :=
  let p : Int := a.toInt * b.toInt
  !(decide (-9223372036854775808 ≤ p ∧ p ≤ 9223372036854775807))

/-- Signed division/remainder trap condition (`rhs == 0` or `INT64_MIN / -1`). -/
def signedDivTraps (lhs rhs : Word) : Bool :=
  (rhs == 0#64) || ((lhs == BitVec.intMin 64) && (rhs == (-1 : Word)))

/-- Instruction language for diamond branch arms (pure ALU/LEA/CMOV, trapping ops,
    and side-effecting ops). -/
inductive ArmInst where
  -- Pure, trap-free integer / LEA / CMOV instructions
  | const64    (dst : Reg) (imm : Word)
  | movRR      (dst src : Reg)
  | addRR      (dst lhs rhs : Reg)
  | subRR      (dst lhs rhs : Reg)
  | mulRR      (dst lhs rhs : Reg)
  | andRR      (dst lhs rhs : Reg)
  | orRR       (dst lhs rhs : Reg)
  | xorRR      (dst lhs rhs : Reg)
  | leaSib     (dst base idx : Reg) (sc : SibScale) (disp : BitVec 32)
  | shlRR      (dst lhs amt : Reg) (amtSecret : Bool)
  | shrRR      (dst lhs amt : Reg) (amtSecret : Bool)
  | cmovRR     (cc : CC) (dst src : Reg)
  -- Trapping instructions (may fault at runtime -> MUST NOT be speculated!)
  | sdivRR     (dst lhs rhs : Reg)
  | udivRR     (dst lhs rhs : Reg)
  | sremRR     (dst lhs rhs : Reg)
  | uremRR     (dst lhs rhs : Reg)
  | checkedAdd (dst lhs rhs : Reg)
  | checkedSub (dst lhs rhs : Reg)
  | checkedMul (dst lhs rhs : Reg)
  | loadMem    (dst base : Reg) (disp : BitVec 32)
  | trapInst   (code : Nat)
  -- Side-effecting instructions (mutate memory / IO / RC -> MUST NOT be speculated!)
  | storeMem   (base val : Reg) (disp : BitVec 32)
  | callExt    (fnId : Nat) (arg : Reg)
  | rcInc      (ptr : Reg)
  | rcDec      (ptr : Reg)
  deriving DecidableEq, Repr

/-- Exact purity and trap-freedom classifier mirroring `x64_if_op_is_pure_trap_free`
    in `zed/backend/x64_full/if_convert.zed`. -/
def ArmInst.isPureTrapFree : ArmInst → Bool
  | .const64 _ _          => true
  | .movRR _ _            => true
  | .addRR _ _ _          => true
  | .subRR _ _ _          => true
  | .mulRR _ _ _          => true
  | .andRR _ _ _          => true
  | .orRR _ _ _           => true
  | .xorRR _ _ _          => true
  | .leaSib _ _ idx _ _   => idx != regRSP
  | .shlRR _ _ _ _        => true
  | .shrRR _ _ _ _        => true
  | .cmovRR _ _ _         => true
  | .sdivRR _ _ _         => false
  | .udivRR _ _ _         => false
  | .sremRR _ _ _         => false
  | .uremRR _ _ _         => false
  | .checkedAdd _ _ _     => false
  | .checkedSub _ _ _     => false
  | .checkedMul _ _ _     => false
  | .loadMem _ _ _        => false
  | .trapInst _           => false
  | .storeMem _ _ _       => false
  | .callExt _ _          => false
  | .rcInc _              => false
  | .rcDec _              => false

/-- Intel DOIT `@cryptosafe` check mirroring `doit_ok` in `x64_if_arm_is_pure_trap_free`:
    inside `@cryptosafe`, variable-time shifts with `#secret` shift counts are forbidden. -/
def ArmInst.isDoitSafe (cryptosafe : Bool) : ArmInst → Bool
  | .shlRR _ _ _ amtSecret => !cryptosafe || !amtSecret
  | .shrRR _ _ _ amtSecret => !cryptosafe || !amtSecret
  | _                      => true

/-- Returns `true` iff `inst` reads `RFLAGS` (i.e., is `cmovRR`). -/
def ArmInst.isCmov : ArmInst → Bool
  | .cmovRR _ _ _ => true
  | _             => false

/-- Trapping instruction predicate. -/
def ArmInst.isTrapping : ArmInst → Bool
  | .sdivRR _ _ _     => true
  | .udivRR _ _ _     => true
  | .sremRR _ _ _     => true
  | .uremRR _ _ _     => true
  | .checkedAdd _ _ _ => true
  | .checkedSub _ _ _ => true
  | .checkedMul _ _ _ => true
  | .loadMem _ _ _    => true
  | .trapInst _       => true
  | _                 => false

/-- Side-effecting instruction predicate. -/
def ArmInst.isSideEffecting : ArmInst → Bool
  | .storeMem _ _ _ => true
  | .callExt _ _    => true
  | .rcInc _        => true
  | .rcDec _        => true
  | _               => false

/-- Register written by an instruction (if any). -/
def ArmInst.writtenReg : ArmInst → Option Reg
  | .const64 d _       => some d
  | .movRR d _         => some d
  | .addRR d _ _       => some d
  | .subRR d _ _       => some d
  | .mulRR d _ _       => some d
  | .andRR d _ _       => some d
  | .orRR d _ _        => some d
  | .xorRR d _ _       => some d
  | .leaSib d _ _ _ _  => some d
  | .shlRR d _ _ _     => some d
  | .shrRR d _ _ _     => some d
  | .cmovRR _ d _      => some d
  | .sdivRR d _ _      => some d
  | .udivRR d _ _      => some d
  | .sremRR d _ _      => some d
  | .uremRR d _ _      => some d
  | .checkedAdd d _ _  => some d
  | .checkedSub d _ _  => some d
  | .checkedMul d _ _  => some d
  | .loadMem d _ _     => some d
  | .trapInst _        => none
  | .storeMem _ _ _    => none
  | .callExt _ _       => none
  | .rcInc _           => none
  | .rcDec _           => none

/-- Registers read by an instruction. -/
def ArmInst.readRegs : ArmInst → List Reg
  | .const64 _ _         => []
  | .movRR _ s           => [s]
  | .addRR _ l r         => [l, r]
  | .subRR _ l r         => [l, r]
  | .mulRR _ l r         => [l, r]
  | .andRR _ l r         => [l, r]
  | .orRR _ l r          => [l, r]
  | .xorRR _ l r         => [l, r]
  | .leaSib _ b i _ _    => [b, i]
  | .shlRR _ l a _       => [l, a]
  | .shrRR _ l a _       => [l, a]
  | .cmovRR _ d s        => [d, s]
  | .sdivRR _ l r        => [l, r]
  | .udivRR _ l r        => [l, r]
  | .sremRR _ l r        => [l, r]
  | .uremRR _ l r        => [l, r]
  | .checkedAdd _ l r    => [l, r]
  | .checkedSub _ l r    => [l, r]
  | .checkedMul _ l r    => [l, r]
  | .loadMem _ b _       => [b]
  | .trapInst _          => []
  | .storeMem b v _      => [b, v]
  | .callExt _ a         => [a]
  | .rcInc p             => [p]
  | .rcDec p             => [p]

/-- Pure trap-free instructions are disjoint from trapping instructions. -/
theorem isPureTrapFree_implies_not_trapping (inst : ArmInst)
    (h : inst.isPureTrapFree = true) : inst.isTrapping = false := by
  cases inst <;> simp [ArmInst.isPureTrapFree, ArmInst.isTrapping] at h ⊢

/-- Pure trap-free instructions are disjoint from side-effecting instructions. -/
theorem isPureTrapFree_implies_not_sideEffecting (inst : ArmInst)
    (h : inst.isPureTrapFree = true) : inst.isSideEffecting = false := by
  cases inst <;> simp [ArmInst.isPureTrapFree, ArmInst.isSideEffecting] at h ⊢

/-- Exact x86-64 `cmovcc dst, src` semantics: conditionally moves `src` into `dst`
    without modifying `RFLAGS`, memory, `ioLog`, or emitting any branch trace event. -/
def evalCmovInst (cc : CC) (dst src : Reg) (st : MachineState) : MachineState :=
  if evalCC cc st.flags then st.setReg dst (st.regs src) else st

/-- Exact operational semantics of one `ArmInst`. -/
def evalArmInst (cryptosafe : Bool) (st : MachineState) (inst : ArmInst) : Outcome :=
  match inst with
  | .const64 d imm =>
      .ok (st.setReg d imm)
  | .movRR d s =>
      .ok (st.setReg d (st.regs s))
  | .addRR d l r =>
      let res := st.regs l + st.regs r
      .ok { (st.setReg d res) with flags := cmpFlags res 0#64 }
  | .subRR d l r =>
      let res := st.regs l - st.regs r
      .ok { (st.setReg d res) with flags := cmpFlags (st.regs l) (st.regs r) }
  | .mulRR d l r =>
      let res := st.regs l * st.regs r
      .ok { (st.setReg d res) with flags := cmpFlags res 0#64 }
  | .andRR d l r =>
      let res := st.regs l &&& st.regs r
      .ok { (st.setReg d res) with flags := cmpFlags res 0#64 }
  | .orRR d l r =>
      let res := st.regs l ||| st.regs r
      .ok { (st.setReg d res) with flags := cmpFlags res 0#64 }
  | .xorRR d l r =>
      let res := st.regs l ^^^ st.regs r
      .ok { (st.setReg d res) with flags := cmpFlags res 0#64 }
  | .leaSib d b i sc disp =>
      -- Architectural `LEA`: computes `base + idx * 2^sc + sext64(disp)` and NEVER modifies `RFLAGS`!
      .ok (st.setReg d (evalLeaSib (st.regs b) (st.regs i) sc disp))
  | .shlRR d l a amtSecret =>
      let cnt := (st.regs a).truncate 6
      let res := st.regs l <<< cnt.toNat
      let st1 := { (st.setReg d res) with flags := cmpFlags res 0#64 }
      let st2 := if cryptosafe && amtSecret then st1.emitTrace (.varTimeShift cnt) else st1
      .ok st2
  | .shrRR d l a amtSecret =>
      let cnt := (st.regs a).truncate 6
      let res := st.regs l >>> cnt.toNat
      let st1 := { (st.setReg d res) with flags := cmpFlags res 0#64 }
      let st2 := if cryptosafe && amtSecret then st1.emitTrace (.varTimeShift cnt) else st1
      .ok st2
  | .cmovRR cc d s =>
      .ok (evalCmovInst cc d s st)
  | .sdivRR d l r =>
      if signedDivTraps (st.regs l) (st.regs r) then
        .trap 1 (st.emitTrace (.trapEvent 1))
      else
        .ok (st.setReg d (BitVec.sdiv (st.regs l) (st.regs r)))
  | .udivRR d l r =>
      if st.regs r == 0#64 then
        .trap 1 (st.emitTrace (.trapEvent 1))
      else
        .ok (st.setReg d (st.regs l / st.regs r))
  | .sremRR d l r =>
      if signedDivTraps (st.regs l) (st.regs r) then
        .trap 1 (st.emitTrace (.trapEvent 1))
      else
        .ok (st.setReg d (BitVec.srem (st.regs l) (st.regs r)))
  | .uremRR d l r =>
      if st.regs r == 0#64 then
        .trap 1 (st.emitTrace (.trapEvent 1))
      else
        .ok (st.setReg d (st.regs l % st.regs r))
  | .checkedAdd d l r =>
      if signedAddOverflows (st.regs l) (st.regs r) then
        .trap 2 (st.emitTrace (.trapEvent 2))
      else
        .ok (st.setReg d (st.regs l + st.regs r))
  | .checkedSub d l r =>
      if signedSubOverflows (st.regs l) (st.regs r) then
        .trap 2 (st.emitTrace (.trapEvent 2))
      else
        .ok (st.setReg d (st.regs l - st.regs r))
  | .checkedMul d l r =>
      if signedMulOverflows (st.regs l) (st.regs r) then
        .trap 2 (st.emitTrace (.trapEvent 2))
      else
        .ok (st.setReg d (st.regs l * st.regs r))
  | .loadMem d b disp =>
      let addr := st.regs b + BitVec.signExtend 64 disp
      let st1 := st.emitTrace (.memRead addr)
      if addr == 0#64 then
        .trap 3 (st1.emitTrace (.trapEvent 3))
      else
        .ok (st1.setReg d (st.mem addr))
  | .trapInst code =>
      .trap code (st.emitTrace (.trapEvent code))
  | .storeMem b v disp =>
      let addr := st.regs b + BitVec.signExtend 64 disp
      let st1 := st.emitTrace (.memWrite addr)
      if addr == 0#64 then
        .trap 3 (st1.emitTrace (.trapEvent 3))
      else
        .ok { st1 with mem := fun a => if a == addr then st.regs v else st.mem a }
  | .callExt fnId arg =>
      let st1 := st.emitTrace (.extCall fnId)
      .ok { st1 with ioLog := st.ioLog ++ [(fnId, st.regs arg)] }
  | .rcInc p =>
      let addr := st.regs p
      let st1 := st.emitTrace (.memWrite addr)
      .ok { st1 with mem := fun a => if a == addr then st.mem addr + 1#64 else st.mem a }
  | .rcDec p =>
      let addr := st.regs p
      let st1 := st.emitTrace (.memWrite addr)
      .ok { st1 with mem := fun a => if a == addr then st.mem addr - 1#64 else st.mem a }

/-- `LEA` (`ArmInst.leaSib`) preserves `RFLAGS`, `mem`, `ioLog`, and `trace` identically. -/
theorem leaSib_preserves_rflags_mem_io_trace (cs : Bool) (st : MachineState)
    (d b i : Reg) (sc : SibScale) (disp : BitVec 32) :
    evalArmInst cs st (.leaSib d b i sc disp) =
      .ok (st.setReg d (evalLeaSib (st.regs b) (st.regs i) sc disp)) ∧
    (st.setReg d (evalLeaSib (st.regs b) (st.regs i) sc disp)).flags = st.flags ∧
    (st.setReg d (evalLeaSib (st.regs b) (st.regs i) sc disp)).mem = st.mem ∧
    (st.setReg d (evalLeaSib (st.regs b) (st.regs i) sc disp)).ioLog = st.ioLog ∧
    (st.setReg d (evalLeaSib (st.regs b) (st.regs i) sc disp)).trace = st.trace := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Big-step evaluation of a sequence of arm instructions. -/
def evalArm (cryptosafe : Bool) (st : MachineState) : List ArmInst → Outcome
  | [] => .ok st
  | inst :: rest =>
      match evalArmInst cryptosafe st inst with
      | .ok st'        => evalArm cryptosafe st' rest
      | .trap code st' => .trap code st'

/-- Predicate checking that every instruction in an arm is pure, trap-free, and DOIT-safe. -/
def armIsPureTrapFreeDoit (cryptosafe : Bool) (arm : List ArmInst) : Bool :=
  arm.all (fun inst => inst.isPureTrapFree && inst.isDoitSafe cryptosafe)

/-- All registers written by an arm. -/
def armWrittenRegs (arm : List ArmInst) : List Reg :=
  arm.filterMap ArmInst.writtenReg

/-- All registers read by an arm. -/
def armReadRegs (arm : List ArmInst) : List Reg :=
  arm.flatMap ArmInst.readRegs

/-- Every pure, trap-free, DOIT-safe instruction succeeds (`Outcome.ok`), preserves `mem`,
    `ioLog`, and `trace`, and modifies at most its `writtenReg`. -/
theorem evalArmInst_pure_doit_ok (cs : Bool) (st : MachineState) (inst : ArmInst)
    (hp : inst.isPureTrapFree = true) (hd : inst.isDoitSafe cs = true) :
    ∃ st', evalArmInst cs st inst = .ok st' ∧
      st'.mem = st.mem ∧
      st'.ioLog = st.ioLog ∧
      st'.trace = st.trace ∧
      (∀ r : Reg, inst.writtenReg ≠ some r → st'.regs r = st.regs r) := by
  cases inst with
  | const64 d imm =>
      refine ⟨st.setReg d imm, rfl, rfl, rfl, rfl, ?_⟩
      intro r hr; exact setReg_regs_ne st imm (fun h => hr (by simp [ArmInst.writtenReg, h]))
  | movRR d s =>
      refine ⟨st.setReg d (st.regs s), rfl, rfl, rfl, rfl, ?_⟩
      intro r hr; exact setReg_regs_ne st _ (fun h => hr (by simp [ArmInst.writtenReg, h]))
  | addRR d l r =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | subRR d l r =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | mulRR d l r =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | andRR d l r =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | orRR d l r =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | xorRR d l r =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | leaSib d b i sc disp =>
      refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
      intro x hx; exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | shlRR d l a amtSecret =>
      have hfalse : (cs && amtSecret) = false := by
        cases cs <;> cases amtSecret <;> simp [ArmInst.isDoitSafe] at hd ⊢
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [hfalse, MachineState.setReg]
      · simp [hfalse, MachineState.setReg]
      · simp [hfalse, MachineState.setReg]
      · intro x hx
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | shrRR d l a amtSecret =>
      have hfalse : (cs && amtSecret) = false := by
        cases cs <;> cases amtSecret <;> simp [ArmInst.isDoitSafe] at hd ⊢
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [hfalse, MachineState.setReg]
      · simp [hfalse, MachineState.setReg]
      · simp [hfalse, MachineState.setReg]
      · intro x hx
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
  | cmovRR cc d s =>
      refine ⟨evalCmovInst cc d s st, rfl, ?_, ?_, ?_, ?_⟩
      · unfold evalCmovInst; split <;> rfl
      · unfold evalCmovInst; split <;> rfl
      · unfold evalCmovInst; split <;> rfl
      · intro x hx
        unfold evalCmovInst
        split
        · exact setReg_regs_ne st _ (fun h => hx (by simp [ArmInst.writtenReg, h]))
        · rfl
  | sdivRR _ _ _ | udivRR _ _ _ | sremRR _ _ _ | uremRR _ _ _
  | checkedAdd _ _ _ | checkedSub _ _ _ | checkedMul _ _ _
  | loadMem _ _ _ | trapInst _ | storeMem _ _ _ | callExt _ _ | rcInc _ | rcDec _ =>
      simp [ArmInst.isPureTrapFree] at hp

/-- Lifting `evalArmInst_pure_doit_ok` to an entire arm `List ArmInst`:
    never traps, preserves `mem`, `ioLog`, and `trace`, and modifies only `armWrittenRegs arm`. -/
theorem evalArm_pure_doit_ok (cs : Bool) (arm : List ArmInst) (st : MachineState)
    (h : armIsPureTrapFreeDoit cs arm = true) :
    ∃ st', evalArm cs st arm = .ok st' ∧
      st'.mem = st.mem ∧
      st'.ioLog = st.ioLog ∧
      st'.trace = st.trace ∧
      (∀ r : Reg, r ∉ armWrittenRegs arm → st'.regs r = st.regs r) := by
  induction arm generalizing st with
  | nil =>
      exact ⟨st, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons inst rest ih =>
      simp only [armIsPureTrapFreeDoit, List.all_cons, Bool.and_eq_true] at h
      rcases h with ⟨⟨hp, hd⟩, hrest⟩
      obtain ⟨st1, hev1, hmem1, hio1, htr1, hreg1⟩ := evalArmInst_pure_doit_ok cs st inst hp hd
      obtain ⟨st2, hev2, hmem2, hio2, htr2, hreg2⟩ := ih st1 hrest
      refine ⟨st2, ?_, ?_, ?_, ?_, ?_⟩
      · simp [evalArm, hev1, hev2]
      · exact hmem2.trans hmem1
      · exact hio2.trans hio1
      · exact htr2.trans htr1
      · intro r hr
        have hnot1 : inst.writtenReg ≠ some r := by
          intro heq
          apply hr
          simp [armWrittenRegs, heq]
        have hnot2 : r ∉ armWrittenRegs rest := by
          intro hmem
          apply hr
          simp only [armWrittenRegs, List.filterMap_cons]
          cases hwr : inst.writtenReg with
          | none => exact hmem
          | some w => exact List.mem_cons_of_mem w hmem
        exact (hreg2 r hnot2).trans (hreg1 r hnot1)

/-- Pure register agreement lemma: if `st₁` and `st₂` agree on all registers read
    by a pure DOIT-safe instruction `inst` (and on `flags` if `inst.isCmov = true`), then
    executing `inst` preserves agreement on `inst.writtenReg` as well as on any register `r`
    where `st₁.regs r = st₂.regs r`. -/
theorem evalArmInst_pure_doit_regs_congr (cs : Bool) (inst : ArmInst)
    (st₁ st₂ st₁' st₂' : MachineState)
    (hp : inst.isPureTrapFree = true) (hd : inst.isDoitSafe cs = true)
    (h1 : evalArmInst cs st₁ inst = .ok st₁')
    (h2 : evalArmInst cs st₂ inst = .ok st₂')
    (hreads : ∀ r ∈ inst.readRegs, st₁.regs r = st₂.regs r)
    (hflags : inst.isCmov = true → st₁.flags = st₂.flags) :
    (∀ w, inst.writtenReg = some w → st₁'.regs w = st₂'.regs w) ∧
    (∀ r, st₁.regs r = st₂.regs r → st₁'.regs r = st₂'.regs r) := by
  have haux : ∀ (w : Reg) (v₁ v₂ : Word), v₁ = v₂ →
      (∀ w', some w = some w' → (st₁.setReg w v₁).regs w' = (st₂.setReg w v₂).regs w') ∧
      (∀ r, st₁.regs r = st₂.regs r → (st₁.setReg w v₁).regs r = (st₂.setReg w v₂).regs r) := by
    intro w v₁ v₂ hv
    refine ⟨?_, ?_⟩
    · intro w' hw'
      cases hw'
      simp [hv]
    · intro r hr
      by_cases hrw : r = w
      · subst hrw; simp [hv]
      · simp [setReg_regs_ne _ _ hrw, hr]
  cases inst with
  | const64 d imm =>
      cases h1; cases h2
      exact haux d imm imm rfl
  | movRR d s =>
      cases h1; cases h2
      have hs := hreads s (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs s) (st₂.regs s) hs
  | addRR d l r =>
      cases h1; cases h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have hr := hreads r (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l + st₁.regs r) (st₂.regs l + st₂.regs r) (by rw [hl, hr])
  | subRR d l r =>
      cases h1; cases h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have hr := hreads r (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l - st₁.regs r) (st₂.regs l - st₂.regs r) (by rw [hl, hr])
  | mulRR d l r =>
      cases h1; cases h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have hr := hreads r (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l * st₁.regs r) (st₂.regs l * st₂.regs r) (by rw [hl, hr])
  | andRR d l r =>
      cases h1; cases h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have hr := hreads r (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l &&& st₁.regs r) (st₂.regs l &&& st₂.regs r) (by rw [hl, hr])
  | orRR d l r =>
      cases h1; cases h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have hr := hreads r (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l ||| st₁.regs r) (st₂.regs l ||| st₂.regs r) (by rw [hl, hr])
  | xorRR d l r =>
      cases h1; cases h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have hr := hreads r (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l ^^^ st₁.regs r) (st₂.regs l ^^^ st₂.regs r) (by rw [hl, hr])
  | leaSib d b i sc disp =>
      cases h1; cases h2
      have hb := hreads b (by simp [ArmInst.readRegs])
      have hi := hreads i (by simp [ArmInst.readRegs])
      exact haux d (evalLeaSib (st₁.regs b) (st₁.regs i) sc disp)
                   (evalLeaSib (st₂.regs b) (st₂.regs i) sc disp) (by rw [hb, hi])
  | shlRR d l a amtSecret =>
      have hfalse : (cs && amtSecret) = false := by
        cases cs <;> cases amtSecret <;> simp [ArmInst.isDoitSafe] at hd ⊢
      simp only [evalArmInst, hfalse, Bool.false_eq_true, ↓reduceIte, Outcome.ok.injEq] at h1 h2
      subst h1; subst h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have ha := hreads a (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l <<< ((st₁.regs a).truncate 6).toNat)
                   (st₂.regs l <<< ((st₂.regs a).truncate 6).toNat) (by rw [hl, ha])
  | shrRR d l a amtSecret =>
      have hfalse : (cs && amtSecret) = false := by
        cases cs <;> cases amtSecret <;> simp [ArmInst.isDoitSafe] at hd ⊢
      simp only [evalArmInst, hfalse, Bool.false_eq_true, ↓reduceIte, Outcome.ok.injEq] at h1 h2
      subst h1; subst h2
      have hl := hreads l (by simp [ArmInst.readRegs])
      have ha := hreads a (by simp [ArmInst.readRegs])
      exact haux d (st₁.regs l >>> ((st₁.regs a).truncate 6).toNat)
                   (st₂.regs l >>> ((st₂.regs a).truncate 6).toNat) (by rw [hl, ha])
  | cmovRR cc d s =>
      cases h1; cases h2
      have hfl : st₁.flags = st₂.flags := hflags rfl
      have hd_eq := hreads d (by simp [ArmInst.readRegs])
      have hs_eq := hreads s (by simp [ArmInst.readRegs])
      unfold evalCmovInst
      rw [hfl]
      by_cases hc : evalCC cc st₂.flags = true
      · simp only [hc, ↓reduceIte]
        exact haux d (st₁.regs s) (st₂.regs s) hs_eq
      · have hcF : evalCC cc st₂.flags = false := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun w hw => by cases hw; exact hd_eq, fun r hr => hr⟩
  | sdivRR _ _ _ | udivRR _ _ _ | sremRR _ _ _ | uremRR _ _ _
  | checkedAdd _ _ _ | checkedSub _ _ _ | checkedMul _ _ _
  | loadMem _ _ _ | trapInst _ | storeMem _ _ _ | callExt _ _ | rcInc _ | rcDec _ =>
      simp [ArmInst.isPureTrapFree] at hp

/-- An arm does not read `RFLAGS` (no nested `cmovRR` inside the arm before `cmp`). -/
def armFlagIndependent (arm : List ArmInst) : Bool :=
  arm.all (fun inst => !inst.isCmov)

/-- Lifting register-agreement congruence to a flag-independent pure DOIT-safe arm:
    if `st₁` and `st₂` agree on every register in `armReadRegs arm`, then after executing `arm`,
    `st₁'` and `st₂'` agree on every register in `armWrittenRegs arm` AND on every register `r`
    where `st₁.regs r = st₂.regs r`! -/
theorem evalArm_pure_doit_regs_congr (cs : Bool) (arm : List ArmInst)
    (st₁ st₂ st₁' st₂' : MachineState)
    (hp : armIsPureTrapFreeDoit cs arm = true)
    (hfi : armFlagIndependent arm = true)
    (h1 : evalArm cs st₁ arm = .ok st₁')
    (h2 : evalArm cs st₂ arm = .ok st₂')
    (hreads : ∀ r ∈ armReadRegs arm, st₁.regs r = st₂.regs r) :
    (∀ w ∈ armWrittenRegs arm, st₁'.regs w = st₂'.regs w) ∧
    (∀ r, st₁.regs r = st₂.regs r → st₁'.regs r = st₂'.regs r) := by
  induction arm generalizing st₁ st₂ with
  | nil =>
      cases h1; cases h2
      exact ⟨fun _ h => absurd h (by simp [armWrittenRegs]), fun _ hr => hr⟩
  | cons inst rest ih =>
      simp only [armIsPureTrapFreeDoit, List.all_cons, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨hpi, hdi⟩, hprest⟩
      simp only [armFlagIndependent, List.all_cons, Bool.and_eq_true] at hfi
      rcases hfi with ⟨hfii, hfirest⟩
      obtain ⟨m1, hm1, _, _, _, _⟩ := evalArmInst_pure_doit_ok cs st₁ inst hpi hdi
      obtain ⟨m2, hm2, _, _, _, _⟩ := evalArmInst_pure_doit_ok cs st₂ inst hpi hdi
      simp only [evalArm, hm1] at h1
      simp only [evalArm, hm2] at h2
      have hreads_inst : ∀ r ∈ inst.readRegs, st₁.regs r = st₂.regs r := by
        intro r hr
        exact hreads r (by simp [armReadRegs, hr])
      have hfl_inst : inst.isCmov = true → st₁.flags = st₂.flags := by
        intro hcm
        simp [hcm] at hfii
      obtain ⟨hw_inst, hpres_inst⟩ :=
        evalArmInst_pure_doit_regs_congr cs inst st₁ st₂ m1 m2 hpi hdi hm1 hm2 hreads_inst hfl_inst
      have hreads_rest : ∀ r ∈ armReadRegs rest, m1.regs r = m2.regs r := by
        intro r hr
        by_cases hwr : inst.writtenReg = some r
        · exact hw_inst r hwr
        · apply hpres_inst r
          apply hreads r
          simp only [armReadRegs, List.flatMap_cons, List.mem_append]
          exact Or.inr hr
      obtain ⟨hw_rest, hpres_rest⟩ := ih m1 m2 hprest hfirest h1 h2 hreads_rest
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [armWrittenRegs, List.filterMap_cons] at hw
        cases hwr : inst.writtenReg with
        | none =>
            rw [hwr] at hw
            exact hw_rest w hw
        | some d =>
            rw [hwr] at hw
            rcases List.mem_cons.mp hw with rfl | hmem
            · exact hpres_rest w (hw_inst w hwr)
            · exact hw_rest w hmem
      · intro r hr
        exact hpres_rest r (hpres_inst r hr)

/-! ## 4. Part (1): Diamond Select -> Branchless `cmovcc` Soundness & `@cryptosafe` Constant-Time -/

/-- Exact 1-target `cmovcc` select lowering (`ifconv_emit_select1`):
    - If `thenSrc == dst`: single `cmov(!cc) dst, elseSrc`
    - Otherwise: `mov dst, elseSrc; cmov(cc) dst, thenSrc` -/
def evalSelectCmov (cc : CC) (dst thenSrc elseSrc : Reg) (st : MachineState) : MachineState :=
  if thenSrc == dst then
    evalCmovInst (invertCC cc) dst elseSrc st
  else
    let st1 := st.setReg dst (st.regs elseSrc)
    evalCmovInst cc dst thenSrc st1

/-- Exact semantics of `evalSelectCmov`: writes `if evalCC cc st.flags then st.regs thenSrc else st.regs elseSrc`
    to `dst` and preserves every other register, `flags`, `mem`, `ioLog`, and `trace`! -/
theorem evalSelectCmov_exact (cc : CC) (dst thenSrc elseSrc : Reg) (st : MachineState) :
    evalSelectCmov cc dst thenSrc elseSrc st =
      st.setReg dst (if evalCC cc st.flags then st.regs thenSrc else st.regs elseSrc) := by
  unfold evalSelectCmov evalCmovInst
  by_cases htd : (thenSrc == dst) = true
  · have hteq : thenSrc = dst := eq_of_beq htd
    subst hteq
    simp only [htd, ↓reduceIte, evalCC_invert]
    by_cases hc : evalCC cc st.flags = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | mk regs flags mem ioLog trace =>
        simp only [MachineState.setReg, MachineState.mk.injEq, and_true]
        funext r
        by_cases hr : r = thenSrc
        · subst hr; simp
        · simp [beq_false_of_ne hr]
    · have hcF : evalCC cc st.flags = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have htdF : (thenSrc == dst) = false := Bool.eq_false_iff.mpr htd
    have hne : thenSrc ≠ dst := fun h => htd (by simp [h])
    simp only [htdF, Bool.false_eq_true, ↓reduceIte]
    have hfl : (st.setReg dst (st.regs elseSrc)).flags = st.flags := rfl
    rw [hfl]
    by_cases hc : evalCC cc st.flags = true
    · simp only [hc, ↓reduceIte, setReg_regs_ne st (st.regs elseSrc) hne]
      cases st with
      | mk regs flags mem ioLog trace =>
        simp only [MachineState.setReg, MachineState.mk.injEq, and_true]
        funext r
        by_cases hr : r = dst
        · subst hr; simp
        · simp [beq_false_of_ne hr]
    · have hcF : evalCC cc st.flags = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]

/-- A 1-target diamond CFG `if evalCC cc (cmp cmpLhs cmpRhs) { thenArm; dst := thenSrc }
    else { elseArm; dst := elseSrc }`. -/
structure DiamondSelect where
  cmpLhs      : Reg
  cmpRhs      : Reg
  cc          : CC
  thenArm     : List ArmInst
  elseArm     : List ArmInst
  dst         : Reg
  thenSrc     : Reg
  elseSrc     : Reg
  cryptosafe  : Bool
  maxArmInsns : Nat := 4
  deriving DecidableEq, Repr

/-- Disjointness helper: no element of `xs` occurs in `ys`. -/
def regsDisjoint (xs ys : List Reg) : Bool :=
  xs.all (fun r => !ys.contains r)

/-- Soundness & fail-closed admission guard mirroring `x64_if_arm_is_pure_trap_free` and
    `v3_ifconv_cmp_no_clobber` in `zed/backend/x64_full/if_convert.zed`. -/
def canIfConvertDiamond (d : DiamondSelect) : Bool :=
  let tw := armWrittenRegs d.thenArm
  let ew := armWrittenRegs d.elseArm
  let er := armReadRegs d.elseArm
  (d.thenArm.length ≤ d.maxArmInsns) &&
  (d.elseArm.length ≤ d.maxArmInsns) &&
  armIsPureTrapFreeDoit d.cryptosafe d.thenArm &&
  armIsPureTrapFreeDoit d.cryptosafe d.elseArm &&
  armFlagIndependent d.thenArm &&
  armFlagIndependent d.elseArm &&
  regsDisjoint tw (d.cmpLhs :: d.cmpRhs :: d.elseSrc :: er) &&
  regsDisjoint ew [d.cmpLhs, d.cmpRhs, d.thenSrc]

/-- Fail-closed lowering entry point: returns `some d` (admitted to branchless `cmovcc`)
    or `none` (rejected fail-closed, keeping the original branching CFG untouched). -/
def tryIfConvertDiamond (d : DiamondSelect) : Option DiamondSelect :=
  if canIfConvertDiamond d then some d else none

/-- Original branching diamond CFG semantics: evaluates `cmp`, emits `TraceEvent.branch cond`,
    executes ONLY the selected arm, and assigns `dst`. -/
def evalDiamondBranching (d : DiamondSelect) (st : MachineState) : Outcome :=
  let fl := cmpFlags (st.regs d.cmpLhs) (st.regs d.cmpRhs)
  let cond := evalCC d.cc fl
  let st0 := { (st.emitTrace (.branch cond)) with flags := fl }
  if cond then
    match evalArm d.cryptosafe st0 d.thenArm with
    | .ok st1 => .ok (st1.setReg d.dst (st1.regs d.thenSrc))
    | .trap code st1 => .trap code st1
  else
    match evalArm d.cryptosafe st0 d.elseArm with
    | .ok st1 => .ok (st1.setReg d.dst (st1.regs d.elseSrc))
    | .trap code st1 => .trap code st1

/-- Lowered straight-line branchless `cmovcc` semantics (matching `if_convert.zed`):
    evaluates BOTH pure arms BEFORE `cmp` (so `RFLAGS` is never clobbered), executes `cmp`,
    and selects `dst` via `evalSelectCmov` with ZERO conditional branches! -/
def evalDiamondBranchless (d : DiamondSelect) (st : MachineState) : Outcome :=
  match evalArm d.cryptosafe st d.thenArm with
  | .trap code st1 => .trap code st1
  | .ok st1 =>
      match evalArm d.cryptosafe st1 d.elseArm with
      | .trap code st2 => .trap code st2
      | .ok st2 =>
          let fl := cmpFlags (st2.regs d.cmpLhs) (st2.regs d.cmpRhs)
          let st3 := { st2 with flags := fl }
          .ok (evalSelectCmov d.cc d.dst d.thenSrc d.elseSrc st3)

/-- Helper: extract non-membership from `regsDisjoint`. -/
theorem regsDisjoint_not_mem {xs ys : List Reg} (h : regsDisjoint xs ys = true)
    {r : Reg} (hy : r ∈ ys) : r ∉ xs := by
  intro hx
  unfold regsDisjoint at h
  rw [List.all_eq_true] at h
  have h1 := h r hx
  simp only [Bool.not_eq_true'] at h1
  have hmem : ys.contains r = true := List.elem_eq_true_of_mem hy
  rw [hmem] at h1
  cases h1

/-- **THEOREM 1A (Branchless `cmovcc` Exact Semantic Preservation)**:
    Whenever `canIfConvertDiamond d = true`, for EVERY initial 64-bit `MachineState st`:
    - Both branching and branchless executions succeed without trapping;
    - `dst` receives the **exact same** 64-bit word;
    - Every live register outside `armWrittenRegs d.thenArm ∪ armWrittenRegs d.elseArm` has the
      **exact same** 64-bit word;
    - `mem` and `ioLog` are **identically preserved**;
    - Branchless `trace` equals `st.trace` (ZERO new leakage events!). -/
theorem cmov_diamond_semantic_equiv (d : DiamondSelect) (st : MachineState)
    (hguard : canIfConvertDiamond d = true) :
    ∃ stB stC,
      evalDiamondBranching d st = .ok stB ∧
      evalDiamondBranchless d st = .ok stC ∧
      stC.regs d.dst = stB.regs d.dst ∧
      (∀ r : Reg, r ∉ armWrittenRegs d.thenArm → r ∉ armWrittenRegs d.elseArm →
        stC.regs r = stB.regs r) ∧
      stC.mem = stB.mem ∧
      stC.ioLog = stB.ioLog ∧
      stC.trace = st.trace := by
  unfold canIfConvertDiamond at hguard
  simp only [Bool.and_eq_true] at hguard
  rcases hguard with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpt⟩, hpe⟩, hfit⟩, hfie⟩, hdisjT⟩, hdisjE⟩
  -- Branchless side: thenArm then elseArm
  obtain ⟨st1, hevT, hmemT, hioT, htrT, hregT⟩ := evalArm_pure_doit_ok d.cryptosafe d.thenArm st hpt
  obtain ⟨st2, hevE, hmemE, hioE, htrE, hregE⟩ := evalArm_pure_doit_ok d.cryptosafe d.elseArm st1 hpe
  -- cmpLhs and cmpRhs are untouched by both arms
  have hLhsT : d.cmpLhs ∉ armWrittenRegs d.thenArm :=
    regsDisjoint_not_mem hdisjT (by simp)
  have hRhsT : d.cmpRhs ∉ armWrittenRegs d.thenArm :=
    regsDisjoint_not_mem hdisjT (by simp)
  have hLhsE : d.cmpLhs ∉ armWrittenRegs d.elseArm :=
    regsDisjoint_not_mem hdisjE (by simp)
  have hRhsE : d.cmpRhs ∉ armWrittenRegs d.elseArm :=
    regsDisjoint_not_mem hdisjE (by simp)
  have hfl_eq : cmpFlags (st2.regs d.cmpLhs) (st2.regs d.cmpRhs) =
                cmpFlags (st.regs d.cmpLhs) (st.regs d.cmpRhs) := by
    rw [hregE d.cmpLhs hLhsE, hregT d.cmpLhs hLhsT,
        hregE d.cmpRhs hRhsE, hregT d.cmpRhs hRhsT]
  -- Branching side setup
  let fl := cmpFlags (st.regs d.cmpLhs) (st.regs d.cmpRhs)
  let cond := evalCC d.cc fl
  let st0 := { (st.emitTrace (.branch cond)) with flags := fl }
  let st3 := { st2 with flags := cmpFlags (st2.regs d.cmpLhs) (st2.regs d.cmpRhs) }
  let stC := evalSelectCmov d.cc d.dst d.thenSrc d.elseSrc st3
  have hC_eval : evalDiamondBranchless d st = .ok stC := by
    simp [evalDiamondBranchless, hevT, hevE, stC, st3]
  have hC_sel : stC = st3.setReg d.dst
      (if evalCC d.cc st3.flags then st3.regs d.thenSrc else st3.regs d.elseSrc) :=
    evalSelectCmov_exact d.cc d.dst d.thenSrc d.elseSrc st3
  have hC_flags : st3.flags = fl := hfl_eq
  by_cases hcond : cond = true
  · -- True branch taken
    obtain ⟨stBT, hevBT, hmemBT, hioBT, _, hregBT⟩ :=
      evalArm_pure_doit_ok d.cryptosafe d.thenArm st0 hpt
    let stB := stBT.setReg d.dst (stBT.regs d.thenSrc)
    have hB_eval : evalDiamondBranching d st = .ok stB := by
      unfold evalDiamondBranching
      dsimp only
      change (if cond then
        match evalArm d.cryptosafe st0 d.thenArm with
        | Outcome.ok st1 => Outcome.ok (st1.setReg d.dst (st1.regs d.thenSrc))
        | Outcome.trap code st1 => Outcome.trap code st1
      else
        match evalArm d.cryptosafe st0 d.elseArm with
        | Outcome.ok st1 => Outcome.ok (st1.setReg d.dst (st1.regs d.elseSrc))
        | Outcome.trap code st1 => Outcome.trap code st1) = Outcome.ok stB
      simp only [hcond, ↓reduceIte, hevBT]; rfl
    have hcongrT := evalArm_pure_doit_regs_congr d.cryptosafe d.thenArm st st0 st1 stBT
      hpt hfit hevT hevBT (fun r _ => rfl)
    have hthen_eq : st1.regs d.thenSrc = stBT.regs d.thenSrc :=
      hcongrT.2 d.thenSrc rfl
    have hthen_notE : d.thenSrc ∉ armWrittenRegs d.elseArm :=
      regsDisjoint_not_mem hdisjE (by simp)
    have hst2_then : st2.regs d.thenSrc = stBT.regs d.thenSrc :=
      (hregE d.thenSrc hthen_notE).trans hthen_eq
    refine ⟨stB, stC, hB_eval, hC_eval, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hC_sel, setReg_regs_self, hC_flags]
      have hc : evalCC d.cc fl = true := hcond
      simp only [hc, ↓reduceIte, stB, setReg_regs_self, st3]
      exact hst2_then
    · intro r hrT hrE
      by_cases hrd : r = d.dst
      · subst hrd
        rw [hC_sel, setReg_regs_self, hC_flags]
        have hc : evalCC d.cc fl = true := hcond
        simp only [hc, ↓reduceIte, stB, setReg_regs_self, st3]
        exact hst2_then
      · rw [hC_sel, setReg_regs_ne _ _ hrd]
        simp only [stB, setReg_regs_ne _ _ hrd, st3]
        rw [hregE r hrE, hregT r hrT, hregBT r hrT]
        rfl
    · rw [hC_sel]; simp [stB, st3, hmemE, hmemT, hmemBT, st0, MachineState.emitTrace, MachineState.setReg]
    · rw [hC_sel]; simp [stB, st3, hioE, hioT, hioBT, st0, MachineState.emitTrace, MachineState.setReg]
    · rw [hC_sel]; simp [st3, htrE, htrT, MachineState.setReg]
  · -- False branch taken
    have hcondF : cond = false := Bool.eq_false_iff.mpr hcond
    obtain ⟨stBE, hevBE, hmemBE, hioBE, _, hregBE⟩ :=
      evalArm_pure_doit_ok d.cryptosafe d.elseArm st0 hpe
    let stB := stBE.setReg d.dst (stBE.regs d.elseSrc)
    have hB_eval : evalDiamondBranching d st = .ok stB := by
      unfold evalDiamondBranching
      dsimp only
      change (if cond then
        match evalArm d.cryptosafe st0 d.thenArm with
        | Outcome.ok st1 => Outcome.ok (st1.setReg d.dst (st1.regs d.thenSrc))
        | Outcome.trap code st1 => Outcome.trap code st1
      else
        match evalArm d.cryptosafe st0 d.elseArm with
        | Outcome.ok st1 => Outcome.ok (st1.setReg d.dst (st1.regs d.elseSrc))
        | Outcome.trap code st1 => Outcome.trap code st1) = Outcome.ok stB
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte, hevBE]; rfl
    have hreadsE : ∀ r ∈ armReadRegs d.elseArm, st1.regs r = st0.regs r := by
      intro r hr
      have hrNotT : r ∉ armWrittenRegs d.thenArm :=
        regsDisjoint_not_mem hdisjT (by simp [hr])
      exact hregT r hrNotT
    have hcongrE := evalArm_pure_doit_regs_congr d.cryptosafe d.elseArm st1 st0 st2 stBE
      hpe hfie hevE hevBE hreadsE
    have helseSrcNotT : d.elseSrc ∉ armWrittenRegs d.thenArm :=
      regsDisjoint_not_mem hdisjT (by simp)
    have helse_eq : st2.regs d.elseSrc = stBE.regs d.elseSrc :=
      hcongrE.2 d.elseSrc (hregT d.elseSrc helseSrcNotT)
    refine ⟨stB, stC, hB_eval, hC_eval, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hC_sel, setReg_regs_self, hC_flags]
      have hc : evalCC d.cc fl = false := hcondF
      simp only [hc, Bool.false_eq_true, ↓reduceIte, stB, setReg_regs_self, st3]
      exact helse_eq
    · intro r hrT hrE
      by_cases hrd : r = d.dst
      · subst hrd
        rw [hC_sel, setReg_regs_self, hC_flags]
        have hc : evalCC d.cc fl = false := hcondF
        simp only [hc, Bool.false_eq_true, ↓reduceIte, stB, setReg_regs_self, st3]
        exact helse_eq
      · rw [hC_sel, setReg_regs_ne _ _ hrd]
        simp only [stB, setReg_regs_ne _ _ hrd, st3]
        rw [hregE r hrE, hregT r hrT, hregBE r hrE]
        rfl
    · rw [hC_sel]; simp [stB, st3, hmemE, hmemT, hmemBE, st0, MachineState.emitTrace, MachineState.setReg]
    · rw [hC_sel]; simp [stB, st3, hioE, hioT, hioBE, st0, MachineState.emitTrace, MachineState.setReg]
    · rw [hC_sel]; simp [st3, htrE, htrT, MachineState.setReg]

/-- **THEOREM 1B (`@cryptosafe` Constant-Time Trace Non-Interference)**:
    For ANY two initial states `st₁, st₂` with equal prior trace (`st₁.trace = st₂.trace`),
    regardless of arbitrary differences in secret registers (including secret `cmpLhs`, `cmpRhs`
    that flip the branch condition from `true` to `false`), executing the branchless `cmovcc`
    lowering produces **bit-for-bit identical** leakage traces! -/
theorem cmov_diamond_cryptosafe_ct_noninterference (d : DiamondSelect)
    (st₁ st₂ : MachineState)
    (hguard : canIfConvertDiamond d = true)
    (htr : st₁.trace = st₂.trace) :
    ∃ stC₁ stC₂,
      evalDiamondBranchless d st₁ = .ok stC₁ ∧
      evalDiamondBranchless d st₂ = .ok stC₂ ∧
      stC₁.trace = stC₂.trace := by
  obtain ⟨_, stC₁, _, hC₁, _, _, _, _, htr₁⟩ := cmov_diamond_semantic_equiv d st₁ hguard
  obtain ⟨_, stC₂, _, hC₂, _, _, _, _, htr₂⟩ := cmov_diamond_semantic_equiv d st₂ hguard
  exact ⟨stC₁, stC₂, hC₁, hC₂, by rw [htr₁, htr₂, htr]⟩

/-- 2-target `cmovcc` select lowering (matching `X64IfConvSite` with `num_targets = 2` in
    `zed/backend/x64_full/if_convert.zed`): selects `(dstX, dstY)` using the same `RFLAGS`
    without re-executing `cmp`. -/
def evalSelect2Cmov (cc : CC) (dstX thenX elseX dstY thenY elseY : Reg)
    (st : MachineState) : MachineState :=
  let st1 := evalSelectCmov cc dstX thenX elseX st
  evalSelectCmov cc dstY thenY elseY st1

/-- **THEOREM 1C (2-Target `cmovcc` Soundness & Constant-Time Preservation)**:
    When `dstX` does not alias `dstY`, `thenY`, or `elseY`, sequential `cmovcc` for two phi
    targets preserves `RFLAGS` across the first select, computes exact conditional values for
    both `dstX` and `dstY`, and emits ZERO trace events! -/
theorem cmov_2target_sound_and_ct (cc : CC) (dstX thenX elseX dstY thenY elseY : Reg)
    (st : MachineState)
    (hXY : dstX ≠ dstY) (hXtY : thenY ≠ dstX) (hXeY : elseY ≠ dstX) :
    let st' := evalSelect2Cmov cc dstX thenX elseX dstY thenY elseY st
    st'.regs dstX = (if evalCC cc st.flags then st.regs thenX else st.regs elseX) ∧
    st'.regs dstY = (if evalCC cc st.flags then st.regs thenY else st.regs elseY) ∧
    st'.flags = st.flags ∧
    st'.mem = st.mem ∧
    st'.ioLog = st.ioLog ∧
    st'.trace = st.trace := by
  dsimp only [evalSelect2Cmov]
  rw [evalSelectCmov_exact, evalSelectCmov_exact]
  have hfl : (st.setReg dstX (if evalCC cc st.flags then st.regs thenX else st.regs elseX)).flags =
             st.flags := rfl
  rw [hfl]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [setReg_regs_ne _ _ hXY, setReg_regs_self]
  · rw [setReg_regs_self]
    by_cases hc : evalCC cc st.flags = true
    · simp only [hc, ↓reduceIte, setReg_regs_ne _ _ hXtY]
    · have hcF : evalCC cc st.flags = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte, setReg_regs_ne _ _ hXeY]

/-! ## 5. Part (3): Fail-Closed Rejection of Side-Effecting, Trapping & DOIT-Violating Arms -/

/-- Helper: if an arm contains an instruction failing `isPureTrapFree`, `armIsPureTrapFreeDoit` is `false`. -/
theorem armIsPureTrapFreeDoit_false_of_impure (cs : Bool) (arm : List ArmInst) (inst : ArmInst)
    (hmem : inst ∈ arm) (hbad : inst.isPureTrapFree = false) :
    armIsPureTrapFreeDoit cs arm = false := by
  unfold armIsPureTrapFreeDoit
  cases hall : arm.all (fun i => i.isPureTrapFree && i.isDoitSafe cs) with
  | false => rfl
  | true =>
      rw [List.all_eq_true] at hall
      have hi := hall inst hmem
      simp [hbad] at hi

/-- Helper: if an arm contains an instruction failing `isDoitSafe`, `armIsPureTrapFreeDoit` is `false`. -/
theorem armIsPureTrapFreeDoit_false_of_doit_fail (cs : Bool) (arm : List ArmInst) (inst : ArmInst)
    (hmem : inst ∈ arm) (hbad : inst.isDoitSafe cs = false) :
    armIsPureTrapFreeDoit cs arm = false := by
  unfold armIsPureTrapFreeDoit
  cases hall : arm.all (fun i => i.isPureTrapFree && i.isDoitSafe cs) with
  | false => rfl
  | true =>
      rw [List.all_eq_true] at hall
      have hi := hall inst hmem
      simp [hbad] at hi

/-- Every trapping instruction has `isPureTrapFree = false`. -/
theorem trapping_implies_not_pure (inst : ArmInst) (h : inst.isTrapping = true) :
    inst.isPureTrapFree = false := by
  cases inst <;> simp [ArmInst.isTrapping, ArmInst.isPureTrapFree] at h ⊢

/-- Every side-effecting instruction has `isPureTrapFree = false`. -/
theorem sideEffecting_implies_not_pure (inst : ArmInst) (h : inst.isSideEffecting = true) :
    inst.isPureTrapFree = false := by
  cases inst <;> simp [ArmInst.isSideEffecting, ArmInst.isPureTrapFree] at h ⊢

/-- **THEOREM 3A (Fail-Closed Rejection of Trapping Branch Arms)**:
    If ANY instruction in either `thenArm` or `elseArm` can trap (`sdiv`, `udiv`, `srem`, `urem`,
    `checkedAdd`, `checkedSub`, `checkedMul`, `loadMem`, `trapInst`), `canIfConvertDiamond`
    returns `false` and `tryIfConvertDiamond` returns `none`! -/
theorem reject_trapping_arm_fail_closed (d : DiamondSelect) (inst : ArmInst)
    (hmem : inst ∈ d.thenArm ∨ inst ∈ d.elseArm)
    (htrap : inst.isTrapping = true) :
    canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none := by
  have hnp := trapping_implies_not_pure inst htrap
  have hfalse : canIfConvertDiamond d = false := by
    unfold canIfConvertDiamond
    rcases hmem with ht | he
    · have h1 := armIsPureTrapFreeDoit_false_of_impure d.cryptosafe d.thenArm inst ht hnp
      simp [h1]
    · have h1 := armIsPureTrapFreeDoit_false_of_impure d.cryptosafe d.elseArm inst he hnp
      simp [h1]
  exact ⟨hfalse, by simp [tryIfConvertDiamond, hfalse]⟩

/-- **THEOREM 3B (Fail-Closed Rejection of Side-Effecting Branch Arms)**:
    If ANY instruction in either `thenArm` or `elseArm` is side-effecting (`storeMem`, `callExt`,
    `rcInc`, `rcDec`), `canIfConvertDiamond` returns `false` and `tryIfConvertDiamond` returns `none`! -/
theorem reject_side_effecting_arm_fail_closed (d : DiamondSelect) (inst : ArmInst)
    (hmem : inst ∈ d.thenArm ∨ inst ∈ d.elseArm)
    (heff : inst.isSideEffecting = true) :
    canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none := by
  have hnp := sideEffecting_implies_not_pure inst heff
  have hfalse : canIfConvertDiamond d = false := by
    unfold canIfConvertDiamond
    rcases hmem with ht | he
    · have h1 := armIsPureTrapFreeDoit_false_of_impure d.cryptosafe d.thenArm inst ht hnp
      simp [h1]
    · have h1 := armIsPureTrapFreeDoit_false_of_impure d.cryptosafe d.elseArm inst he hnp
      simp [h1]
  exact ⟨hfalse, by simp [tryIfConvertDiamond, hfalse]⟩

/-- **THEOREM 3C (Fail-Closed Rejection of `@cryptosafe` DOIT Secret-Shift Arms)**:
    Inside `@cryptosafe`, if either arm contains a shift (`shlRR` or `shrRR`) with a secret shift
    amount (`amtSecret = true`), `canIfConvertDiamond` returns `false` and `tryIfConvertDiamond`
    returns `none`! -/
theorem reject_cryptosafe_secret_shift_fail_closed (d : DiamondSelect) (inst : ArmInst)
    (hcs : d.cryptosafe = true)
    (hmem : inst ∈ d.thenArm ∨ inst ∈ d.elseArm)
    (hshift : (∃ dst l a, inst = .shlRR dst l a true) ∨ (∃ dst l a, inst = .shrRR dst l a true)) :
    canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none := by
  have hdoit : inst.isDoitSafe d.cryptosafe = false := by
    rcases hshift with ⟨dst, l, a, rfl⟩ | ⟨dst, l, a, rfl⟩ <;> simp [ArmInst.isDoitSafe, hcs]
  have hfalse : canIfConvertDiamond d = false := by
    unfold canIfConvertDiamond
    rcases hmem with ht | he
    · have h1 := armIsPureTrapFreeDoit_false_of_doit_fail d.cryptosafe d.thenArm inst ht hdoit
      simp [h1]
    · have h1 := armIsPureTrapFreeDoit_false_of_doit_fail d.cryptosafe d.elseArm inst he hdoit
      simp [h1]
  exact ⟨hfalse, by simp [tryIfConvertDiamond, hfalse]⟩

/-- **THEOREM 3D (Fail-Closed Rejection of Over-Budget Arms)**:
    If either arm exceeds `d.maxArmInsns`, `canIfConvertDiamond` returns `false`. -/
theorem reject_over_budget_arm_fail_closed (d : DiamondSelect)
    (hbig : d.thenArm.length > d.maxArmInsns ∨ d.elseArm.length > d.maxArmInsns) :
    canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none := by
  have hfalse : canIfConvertDiamond d = false := by
    unfold canIfConvertDiamond
    rcases hbig with ht | he
    · have h1 : decide (d.thenArm.length ≤ d.maxArmInsns) = false :=
        decide_eq_false (Nat.not_le_of_gt ht)
      simp [h1]
    · have h1 : decide (d.elseArm.length ≤ d.maxArmInsns) = false :=
        decide_eq_false (Nat.not_le_of_gt he)
      simp [h1]
  exact ⟨hfalse, by simp [tryIfConvertDiamond, hfalse]⟩

/-! ## 6. Concrete Negative Controls (`ce_1`..`ce_7`) Proving Necessity of Every Guard -/

/-- Sample initial state with `RAX = 10`, `RCX = 10` (so `cmp RAX, RCX` is `e`),
    `RDX = 0` (divisor = 0), `RBX = 4096` (valid heap address), `RSI = 42`, `RDI = 0x7FFFFFFFFFFFFFFF`. -/
def sampleState : MachineState :=
  { regs := fun r =>
      if r == regRAX then 10#64
      else if r == regRCX then 10#64
      else if r == regRDX then 0#64
      else if r == regRBX then 4096#64
      else if r == regRSI then 42#64
      else if r == regRDI then 0x7FFFFFFFFFFFFFFF#64
      else 1#64
    flags := { zf := false, cf := false, sf := false, of := false }
    mem   := fun _ => 0#64
    ioLog := []
    trace := [] }

/-- **CE_1 (Trapping `udiv` by Zero in Untaken Arm)**:
    `if (RAX == RCX) { R8 := 1 } else { R9 := RAX / RDX }` with `RDX = 0`:
    branching succeeds (`ok`), speculative branchless `cmovcc` TRAPS (`trap 1`),
    and `tryIfConvertDiamond` rejects it fail-closed (`none`)! -/
theorem ce_1_trapping_div_zero_rejected :
    let r8 : Reg := ⟨8, by decide⟩
    let r9 : Reg := ⟨9, by decide⟩
    let r10 : Reg := ⟨10, by decide⟩
    let d : DiamondSelect :=
      { cmpLhs := regRAX, cmpRhs := regRCX, cc := .e
        thenArm := [.const64 r8 1#64]
        elseArm := [.udivRR r9 regRAX regRDX]
        dst := r10, thenSrc := r8, elseSrc := r9, cryptosafe := false }
    tryIfConvertDiamond d = none ∧
    (∃ stB, evalDiamondBranching d sampleState = .ok stB ∧ stB.regs r10 = 1#64) ∧
    (∃ stT, evalDiamondBranchless d sampleState = .trap 1 stT) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · refine ⟨_, rfl, by decide⟩
  · exact ⟨_, rfl⟩

/-- **CE_2 (Side-Effecting `storeMem` in Untaken Arm)**:
    `if (RAX == RCX) { R8 := 1 } else { store [RBX], RSI; R9 := 2 }`:
    branching leaves `mem[4096] = 0`, speculative branchless `cmovcc` corrupts `mem[4096] = 42`,
    and `tryIfConvertDiamond` rejects it fail-closed (`none`)! -/
theorem ce_2_side_effecting_store_rejected :
    let r8 : Reg := ⟨8, by decide⟩
    let r9 : Reg := ⟨9, by decide⟩
    let r10 : Reg := ⟨10, by decide⟩
    let d : DiamondSelect :=
      { cmpLhs := regRAX, cmpRhs := regRCX, cc := .e
        thenArm := [.const64 r8 1#64]
        elseArm := [.storeMem regRBX regRSI 0#32, .const64 r9 2#64]
        dst := r10, thenSrc := r8, elseSrc := r9, cryptosafe := false }
    tryIfConvertDiamond d = none ∧
    (∃ stB stC,
      evalDiamondBranching d sampleState = .ok stB ∧
      evalDiamondBranchless d sampleState = .ok stC ∧
      stB.mem 4096#64 = 0#64 ∧
      stC.mem 4096#64 = 42#64) := by
  refine ⟨by decide, ⟨_, _, rfl, rfl, by decide, by decide⟩⟩

/-- **CE_3 (Side-Effecting External Call in Untaken Arm)**:
    `if (RAX == RCX) { R8 := 1 } else { callExt 7 RSI; R9 := 2 }`:
    branching leaves `ioLog = []`, speculative branchless `cmovcc` emits `(7, 42)` into `ioLog`,
    and `tryIfConvertDiamond` rejects it fail-closed (`none`)! -/
theorem ce_3_side_effecting_call_rejected :
    let r8 : Reg := ⟨8, by decide⟩
    let r9 : Reg := ⟨9, by decide⟩
    let r10 : Reg := ⟨10, by decide⟩
    let d : DiamondSelect :=
      { cmpLhs := regRAX, cmpRhs := regRCX, cc := .e
        thenArm := [.const64 r8 1#64]
        elseArm := [.callExt 7 regRSI, .const64 r9 2#64]
        dst := r10, thenSrc := r8, elseSrc := r9, cryptosafe := false }
    tryIfConvertDiamond d = none ∧
    (∃ stB stC,
      evalDiamondBranching d sampleState = .ok stB ∧
      evalDiamondBranchless d sampleState = .ok stC ∧
      stB.ioLog = [] ∧
      stC.ioLog = [(7, 42#64)]) := by
  refine ⟨by decide, ⟨_, _, rfl, rfl, rfl, rfl⟩⟩

/-- **CE_4 (Checked Signed Overflow in Untaken Arm)**:
    `if (RAX == RCX) { R8 := 1 } else { R9 := checkedAdd RDI, RAX }` with `RDI = INT64_MAX`:
    branching succeeds (`ok`), speculative branchless `cmovcc` traps (`trap 2`),
    and `tryIfConvertDiamond` rejects it fail-closed (`none`)! -/
theorem ce_4_checked_overflow_rejected :
    let r8 : Reg := ⟨8, by decide⟩
    let r9 : Reg := ⟨9, by decide⟩
    let r10 : Reg := ⟨10, by decide⟩
    let d : DiamondSelect :=
      { cmpLhs := regRAX, cmpRhs := regRCX, cc := .e
        thenArm := [.const64 r8 1#64]
        elseArm := [.checkedAdd r9 regRDI regRAX]
        dst := r10, thenSrc := r8, elseSrc := r9, cryptosafe := false }
    tryIfConvertDiamond d = none ∧
    (∃ stB, evalDiamondBranching d sampleState = .ok stB ∧ stB.regs r10 = 1#64) ∧
    (∃ stT, evalDiamondBranchless d sampleState = .trap 2 stT) := by
  refine ⟨by decide, ⟨_, rfl, by decide⟩, ⟨_, rfl⟩⟩

/-- **CE_5 (`@cryptosafe` DOIT Secret-Shift Rejected Fail-Closed)**:
    Inside `@cryptosafe`, a shift with `amtSecret = true` leaks `TraceEvent.varTimeShift`
    and is rejected fail-closed by `tryIfConvertDiamond`! -/
theorem ce_5_cryptosafe_secret_shift_rejected :
    let r8 : Reg := ⟨8, by decide⟩
    let r9 : Reg := ⟨9, by decide⟩
    let r10 : Reg := ⟨10, by decide⟩
    let d : DiamondSelect :=
      { cmpLhs := regRAX, cmpRhs := regRCX, cc := .e
        thenArm := [.shlRR r8 regRSI regRDX true]
        elseArm := [.const64 r9 2#64]
        dst := r10, thenSrc := r8, elseSrc := r9, cryptosafe := true }
    tryIfConvertDiamond d = none := by
  decide

/-- **CE_6 (Unlowered Branching Diamond Leaks Secret Condition)**:
    On two states differing only in `RCX` (`10` vs `11`), the branching diamond produces
    distinct observable traces (`[branch true] ≠ [branch false]`), whereas the lowered
    branchless `cmovcc` produces identical traces (`[] = []`)! -/
theorem ce_6_branching_leaks_secret_vs_cmov_ct :
    let r8 : Reg := ⟨8, by decide⟩
    let r9 : Reg := ⟨9, by decide⟩
    let r10 : Reg := ⟨10, by decide⟩
    let d : DiamondSelect :=
      { cmpLhs := regRAX, cmpRhs := regRCX, cc := .e
        thenArm := [.const64 r8 100#64]
        elseArm := [.const64 r9 200#64]
        dst := r10, thenSrc := r8, elseSrc := r9, cryptosafe := true }
    let st1 := sampleState
    let st2 := sampleState.setReg regRCX 11#64
    canIfConvertDiamond d = true ∧
    (∃ stB1 stB2,
      evalDiamondBranching d st1 = .ok stB1 ∧
      evalDiamondBranching d st2 = .ok stB2 ∧
      stB1.trace ≠ stB2.trace) ∧
    (∃ stC1 stC2,
      evalDiamondBranchless d st1 = .ok stC1 ∧
      evalDiamondBranchless d st2 = .ok stC2 ∧
      stC1.trace = stC2.trace) := by
  refine ⟨by decide, ⟨_, _, rfl, rfl, by decide⟩, ⟨_, _, rfl, rfl, rfl⟩⟩

/-- **CE_7 (`RSP` SIB Index & Out-of-Range Scale Rejected Fail-Closed)**:
    `x64LowerMulConst` rejects `RSP` (`reg = 4`) as `src` or `dst`, and `leaSibEncodeValid`
    rejects `idx = 4` (`RSP`) and `scale = 4` fail-closed! -/
theorem ce_7_lea_rsp_and_bad_scale_rejected :
    x64LowerMulConst regRAX regRSP 3 = none ∧
    x64LowerMulConst regRSP regRAX 5 = none ∧
    leaSibEncodeValid 0 0 4 1 0 = false ∧
    leaSibEncodeValid 0 0 1 4 0 = false := by
  decide

/-! ## 7. Master Soundness Theorem -/

/-- **Master Theorem (`x64_cmov_branchless_and_lea_fold_master_sound`)**:
    Unified zero-trust proof of all three required pillars for x86-64 branchless `cmovcc`
    if-conversion and `LEA` strength-reduction:
    1. Pure-value diamond select -> `cmovcc` preserves exact 64-bit semantics (dst, live regs,
       memory, I/O log, zero traps) and guarantees `@cryptosafe` constant-time trace
       non-interference across arbitrary secret inputs (1-target and 2-target).
    2. `lea [base + idx * s + disp]` for `s ∈ {1, 2, 4, 8}` equals exact modular 64-bit
       arithmetic, `x * {2, 3, 5, 9}` (and all 27 `LEA`/`LEA+SHL` constant-multiply plans)
       are exact across all `2^64` inputs, and `LEA` preserves `RFLAGS` and trace.
    3. Any side-effecting, trapping, `@cryptosafe` DOIT-violating, or over-budget branch arm
       is rejected fail-closed (`canIfConvertDiamond = false`, `tryIfConvertDiamond = none`). -/
theorem x64_cmov_branchless_and_lea_fold_master_sound :
    -- (1a) 1-target pure diamond select -> cmovcc exact semantic preservation
    (∀ (d : DiamondSelect) (st : MachineState),
      canIfConvertDiamond d = true →
      ∃ stB stC,
        evalDiamondBranching d st = .ok stB ∧
        evalDiamondBranchless d st = .ok stC ∧
        stC.regs d.dst = stB.regs d.dst ∧
        (∀ r : Reg, r ∉ armWrittenRegs d.thenArm → r ∉ armWrittenRegs d.elseArm →
          stC.regs r = stB.regs r) ∧
        stC.mem = stB.mem ∧
        stC.ioLog = stB.ioLog ∧
        stC.trace = st.trace) ∧
    -- (1b) @cryptosafe constant-time trace non-interference
    (∀ (d : DiamondSelect) (st₁ st₂ : MachineState),
      canIfConvertDiamond d = true →
      st₁.trace = st₂.trace →
      ∃ stC₁ stC₂,
        evalDiamondBranchless d st₁ = .ok stC₁ ∧
        evalDiamondBranchless d st₂ = .ok stC₂ ∧
        stC₁.trace = stC₂.trace) ∧
    -- (2a) LEA [base + idx * s + disp] exact modular 64-bit arithmetic for s ∈ {1,2,4,8}
    (∀ (base idx : Word) (sc : SibScale) (disp : BitVec 32),
      (evalLeaSib base idx sc disp).toNat =
        (base.toNat + idx.toNat * (2 ^ sc.val) + (BitVec.signExtend 64 disp).toNat) % 2 ^ 64) ∧
    -- (2b) LEA x * {2, 3, 5, 9} exact across all 2^64 inputs
    (∀ (x : Word),
      evalLeaSib x x ⟨0, by decide⟩ 0#32 = x * 2#64 ∧
      evalLeaSib x x ⟨1, by decide⟩ 0#32 = x * 3#64 ∧
      evalLeaSib x x ⟨2, by decide⟩ 0#32 = x * 5#64 ∧
      evalLeaSib x x ⟨3, by decide⟩ 0#32 = x * 9#64) ∧
    -- (2c) All 27 superopt LEA / LEA+SHL constant-multiply plans exact across all 2^64 inputs
    (∀ (dst src : Reg) (c : Nat) (p : MulConstPlan) (x : Word),
      x64LowerMulConst dst src c = some p →
      evalMulConstPlan p x = x * BitVec.ofNat 64 c) ∧
    -- (3a) Trapping branch arms rejected fail-closed
    (∀ (d : DiamondSelect) (inst : ArmInst),
      (inst ∈ d.thenArm ∨ inst ∈ d.elseArm) →
      inst.isTrapping = true →
      canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none) ∧
    -- (3b) Side-effecting branch arms rejected fail-closed
    (∀ (d : DiamondSelect) (inst : ArmInst),
      (inst ∈ d.thenArm ∨ inst ∈ d.elseArm) →
      inst.isSideEffecting = true →
      canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none) ∧
    -- (3c) @cryptosafe DOIT secret-shift arms rejected fail-closed
    (∀ (d : DiamondSelect) (inst : ArmInst),
      d.cryptosafe = true →
      (inst ∈ d.thenArm ∨ inst ∈ d.elseArm) →
      ((∃ dst l a, inst = .shlRR dst l a true) ∨ (∃ dst l a, inst = .shrRR dst l a true)) →
      canIfConvertDiamond d = false ∧ tryIfConvertDiamond d = none) :=
  ⟨cmov_diamond_semantic_equiv,
   cmov_diamond_cryptosafe_ct_noninterference,
   evalLeaSib_eq_mod64,
   lea_mul_2_3_5_9_exact,
   x64LowerMulConst_exact,
   reject_trapping_arm_fail_closed,
   reject_side_effecting_arm_fail_closed,
   reject_cryptosafe_secret_shift_fail_closed⟩

end X64CmovBranchlessAndLeaFoldSound

/-! ## 8. Zero-Trust Axiom Audit -/

#print axioms X64CmovBranchlessAndLeaFoldSound.x64_cmov_branchless_and_lea_fold_master_sound
#print axioms X64CmovBranchlessAndLeaFoldSound.cmov_diamond_semantic_equiv
#print axioms X64CmovBranchlessAndLeaFoldSound.cmov_diamond_cryptosafe_ct_noninterference
#print axioms X64CmovBranchlessAndLeaFoldSound.cmov_2target_sound_and_ct
#print axioms X64CmovBranchlessAndLeaFoldSound.evalLeaSib_eq_mod64
#print axioms X64CmovBranchlessAndLeaFoldSound.lea_mul_2_3_5_9_exact
#print axioms X64CmovBranchlessAndLeaFoldSound.x64LowerMulConst_exact
#print axioms X64CmovBranchlessAndLeaFoldSound.x64LowerAdd3_sound
#print axioms X64CmovBranchlessAndLeaFoldSound.reject_trapping_arm_fail_closed
#print axioms X64CmovBranchlessAndLeaFoldSound.reject_side_effecting_arm_fail_closed
#print axioms X64CmovBranchlessAndLeaFoldSound.reject_cryptosafe_secret_shift_fail_closed
#print axioms X64CmovBranchlessAndLeaFoldSound.ce_1_trapping_div_zero_rejected
#print axioms X64CmovBranchlessAndLeaFoldSound.ce_6_branching_leaks_secret_vs_cmov_ct
