/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Branchless Diamond-to-`cmov`/`setcc`/`csel` CFG If-Conversion Soundness,
  Trap/Memory-Fault Safety, Register-Allocation Anti-Clobber, and
  `@cryptosafe` Constant-Time (DOIT / ARMv8.4-DIT) Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IfConvertBranchlessCmovSound.lean
  Mirrors:
    - `zed/backend/x64_full/if_convert.zed` (`x64_if_op_is_pure_trap_free`,
      `x64_if_arm_is_pure_trap_free`, `x64_detect_if_conv_at`,
      `x64_if_conv_site_ra_safe`, `x64_lower_if_conv_site`)
    - `zed/backend/x64_full/x64_shrink_ifconv_helpers.zed` (`sw_if_swap_cc`,
      `ifconv_vloc`, `ifconv_is_imm_const`, `ifconv_arm_located`,
      `ifconv_loc_clobbers`, `ifconv_emit_cmp`, `ifconv_emit_select1`,
      `ifconv_lower_arm_slice`)
    - `zed/backend/arm64_full/if_convert.zed` (`arm64_if_op_is_pure_trap_free`,
      `arm64_if_arm_is_pure_trap_free`, `arm64_analyze_if_convert`,
      `arm64_lower_if_conv_site`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Architectural Condition Codes, `RFLAGS` / `NZCV` Algebra,
             `setcc`+`movzx`, `cmovcc`/`csel` & Comparison-Swap Involution
    Part 2 — Low-ZIR Pure vs. Trapping/Side-Effecting IR, Operational Semantics,
             Trap/Memory-Fault Model & Pure-Arm Totality Theorems
    Part 3 — Diamond / 1-Arm / 2-Target CFG Semantics & Register-Allocation
             Anti-Clobber (`x64_if_conv_site_ra_safe`) Verification
    Part 4 — Concrete Branchless Lowering (`cmp`/`test` + `cmovcc`/`csel` + `setcc`),
             Exact Value-Equivalence Soundness, Preservation & Progress Lemmas
    Part 5 — `@cryptosafe` Constant-Time (DOIT / ARMv8.4-DIT) Microarchitectural
             Leakage-Trace Security Preservation & Constant Step-Count Invariance
    Part 6 — Master End-to-End Composition Theorem
    Part 7 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Strict Necessity of Every Guard & Side-Condition
    Part 8 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IfConvertBranchlessCmovSound.lean
-/

namespace ZedVerify.IfConvertBranchlessCmovSound

/-! ============================================================================
    Part 1: Architectural Condition Codes, `RFLAGS` / `NZCV` Algebra,
            `setcc`+`movzx`, `cmovcc`/`csel` & Comparison-Swap Involution
    ============================================================================ -/

/-- 64-bit architectural machine word (`i64` / `ptr` GPR value). -/
abbrev Word := BitVec 64

/-- 64-bit linear memory address. -/
abbrev Addr := BitVec 64

/-- Architectural general-purpose register index (`0..15`, matching x86-64 GPRs). -/
abbrev MReg := Fin 16

/-- Virtual SSA register / instruction index. -/
abbrev VReg := Nat

/-- Basic block identifier. -/
abbrev BlockId := Nat

/-- Architectural condition codes covering all 14 integer/flag x86-64 `CC` / AArch64 `A64_COND`
    predicates used by `if_convert.zed` (`o/no`, `b/ae`, `e/ne`, `be/a`, `s/ns`, `l/ge`, `le/g`). -/
inductive CondCode where
  | o   : CondCode   -- Overflow (`OF = 1`)
  | no  : CondCode   -- Not overflow (`OF = 0`)
  | b   : CondCode   -- Unsigned below (`CF = 1`)
  | ae  : CondCode   -- Unsigned above-or-equal (`CF = 0`)
  | e   : CondCode   -- Equal (`ZF = 1`)
  | ne  : CondCode   -- Not equal (`ZF = 0`)
  | be  : CondCode   -- Unsigned below-or-equal (`CF = 1 ∨ ZF = 1`)
  | a   : CondCode   -- Unsigned above (`CF = 0 ∧ ZF = 0`)
  | s   : CondCode   -- Sign negative (`SF = 1`)
  | ns  : CondCode   -- Sign non-negative (`SF = 0`)
  | l   : CondCode   -- Signed less (`SF ≠ OF`)
  | ge  : CondCode   -- Signed greater-or-equal (`SF = OF`)
  | le  : CondCode   -- Signed less-or-equal (`ZF = 1 ∨ SF ≠ OF`)
  | g   : CondCode   -- Signed greater (`ZF = 0 ∧ SF = OF`)
  deriving DecidableEq, Repr

/-- Encodes a `CondCode` to its canonical x86-64 4-bit opcode nibble (`0..15`),
    matching `inst.CC` in `zed/backend/x64_full/inst.zed`. -/
def ccCode : CondCode → Nat
  | .o  => 0
  | .no => 1
  | .b  => 2
  | .ae => 3
  | .e  => 4
  | .ne => 5
  | .be => 6
  | .a  => 7
  | .s  => 8
  | .ns => 9
  | .l  => 12
  | .ge => 13
  | .le => 14
  | .g  => 15

/-- Exact condition-code negation (`bitXor(cc, 1)` in `if_convert.zed`). -/
def invertCC : CondCode → CondCode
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
  | .l  => .ge
  | .ge => .l
  | .le => .g
  | .g  => .le

/-- Exact operand-swap involution for `C cmp x` → `x swap(cmp) C`, mirroring
    `CC_SWAP_MAP` / `sw_if_swap_cc` in `x64_shrink_ifconv_helpers.zed`. -/
def swapCC : CondCode → Option CondCode
  | .b  => some .a
  | .ae => some .be
  | .e  => some .e
  | .ne => some .ne
  | .be => some .ae
  | .a  => some .b
  | .l  => some .g
  | .ge => some .le
  | .le => some .ge
  | .g  => some .l
  | .o  => none
  | .no => none
  | .s  => none
  | .ns => none

theorem invertCC_involutive (cc : CondCode) : invertCC (invertCC cc) = cc := by
  cases cc <;> rfl

theorem ccCode_invertCC (cc : CondCode) : ccCode (invertCC cc) = ccCode cc ^^^ 1 := by
  cases cc <;> decide

theorem ccCode_le_15 (cc : CondCode) : ccCode cc ≤ 15 := by
  cases cc <;> decide

theorem swapCC_involutive (cc cc' : CondCode) (h : swapCC cc = some cc') :
    swapCC cc' = some cc := by
  cases cc <;> simp [swapCC] at h <;> subst h <;> rfl

theorem swapCC_invertCC (cc cc' : CondCode) (h : swapCC cc = some cc') :
    swapCC (invertCC cc) = some (invertCC cc') := by
  cases cc <;> simp [swapCC] at h <;> subst h <;> rfl

/-- Architectural x86-64 `RFLAGS` / AArch64 `NZCV` condition flags (`ZF, SF, OF, CF`). -/
structure RFlags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Default zeroed flags. -/
def RFlags.zero : RFlags := ⟨false, false, false, false⟩

/-- Evaluates a `CondCode` against architectural `RFlags`. -/
def evalCC (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => (!f.cf) && (!f.zf)
  | .s  => f.sf
  | .ns => !f.sf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => (!f.zf) && (f.sf == f.of)

theorem evalCC_invertCC (cc : CondCode) (f : RFlags) :
    evalCC (invertCC cc) f = !(evalCC cc f) := by
  cases cc <;> cases f with
  | mk zf sf of cf => cases zf <;> cases sf <;> cases of <;> cases cf <;> decide

/-- Exact signed-overflow predicate for 64-bit two's-complement subtraction `a - b`:
    `OF = 1` iff `msb(a) ≠ msb(b)` and `msb(a - b) ≠ msb(a)`. -/
def subOverflow64 (a b : Word) : Bool :=
  let r := a - b
  (a.msb != b.msb) && (r.msb != a.msb)

/-- Exact signed-overflow predicate for 64-bit two's-complement addition `a + b`:
    `OF = 1` iff `msb(a) == msb(b)` and `msb(a + b) ≠ msb(a)`. -/
def addOverflow64 (a b : Word) : Bool :=
  let r := a + b
  (a.msb == b.msb) && (r.msb != a.msb)

/-- Exact signed-overflow predicate for 64-bit signed multiplication `a * b`:
    `OF = 1` iff the exact mathematical signed product `a.toInt * b.toInt` falls outside
    `[-2^63, 2^63 - 1]`. -/
def mulOverflow64 (a b : Word) : Bool :=
  let prod := a.toInt * b.toInt
  decide (prod < -(2 ^ 63 : Int) ∨ prod ≥ (2 ^ 63 : Int))

/-- Architectural `cmp a, b` (`a - b`) flag computation. -/
def cmpFlags (a b : Word) : RFlags :=
  let r := a - b
  { zf := r == 0#64
  , sf := r.msb
  , of := subOverflow64 a b
  , cf := decide (a.toNat < b.toNat) }

/-- Architectural `test a, b` (`a &&& b`) flag computation (`OF = 0, CF = 0`). -/
def testFlags (a b : Word) : RFlags :=
  let r := a &&& b
  { zf := r == 0#64
  , sf := r.msb
  , of := false
  , cf := false }

/-! ### Bit-Exact `cmpFlags` Relational Theorems -/

private theorem sub_eq_zero_iff (a b : Word) : (a - b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hne : a - b ≠ 0#64 := by
      intro hz
      apply h
      apply BitVec.eq_of_toNat_eq
      have h0 : (a - b).toNat = 0 := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_sub] at h0
      have ha : a.toNat < 2 ^ 64 := a.isLt
      have hb : b.toNat < 2 ^ 64 := b.isLt
      omega
    simp [h, hne]

theorem cmpFlags_zf (a b : Word) : (cmpFlags a b).zf = decide (a = b) := by
  simp [cmpFlags, sub_eq_zero_iff]

theorem cmpFlags_cf (a b : Word) : (cmpFlags a b).cf = decide (a.toNat < b.toNat) := rfl

private theorem msb_eq_decide_toInt_neg (x : Word) : x.msb = decide (x.toInt < 0) :=
  BitVec.msb_eq_toInt

private theorem word_toInt_eq_toNat (x : Word) :
    x.toInt = if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Int) := by
  simp only [BitVec.toInt]
  rfl

private theorem subOverflow_xor_sf_eq_slt (a b : Word) :
    ((a - b).msb != subOverflow64 a b) = decide (a.toInt < b.toInt) := by
  unfold subOverflow64
  simp only [msb_eq_decide_toInt_neg]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hSubNat : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  simp only [word_toInt_eq_toNat]
  by_cases haHalf : 2 * a.toNat < 2 ^ 64 <;>
  by_cases hbHalf : 2 * b.toNat < 2 ^ 64 <;>
  by_cases hsHalf : 2 * (a - b).toNat < 2 ^ 64 <;>
  by_cases hCmp : a.toNat < b.toNat
  all_goals
    simp only [haHalf, hbHalf, hsHalf, ↓reduceIte]
    have hMod : (a - b).toNat = if a.toNat < b.toNat then 2 ^ 64 + a.toNat - b.toNat else a.toNat - b.toNat := by
      rw [hSubNat]
      by_cases hlt : a.toNat < b.toNat
      · simp only [hlt, ↓reduceIte]
        have h1 : 2 ^ 64 - b.toNat + a.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1]; omega
      · simp only [hlt, ↓reduceIte]
        have h1 : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hCmp, ↓reduceIte] at hMod
    simp only [hMod] at hsHalf ⊢
    by_cases h1 : (if 2 * a.toNat < 2 ^ 64 then (a.toNat : Int) else (a.toNat : Int) - 2 ^ 64) <
                  (if 2 * b.toNat < 2 ^ 64 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64)
    all_goals
      simp only [haHalf, hbHalf, ↓reduceIte] at h1
      first
      | omega
      | (repeat (first
          | rw [decide_eq_true (by omega : (_ : Int) < _)]
          | rw [decide_eq_false (by omega : ¬ ((_ : Int) < _))])
         rfl)

theorem evalCC_e_cmpFlags (a b : Word) :
    evalCC .e (cmpFlags a b) = decide (a = b) := by
  simp [evalCC, cmpFlags_zf]

theorem evalCC_ne_cmpFlags (a b : Word) :
    evalCC .ne (cmpFlags a b) = decide (a ≠ b) := by
  simp [evalCC, cmpFlags_zf]

theorem evalCC_b_cmpFlags (a b : Word) :
    evalCC .b (cmpFlags a b) = decide (a.toNat < b.toNat) := rfl

theorem evalCC_ae_cmpFlags (a b : Word) :
    evalCC .ae (cmpFlags a b) = decide (b.toNat ≤ a.toNat) := by
  simp [evalCC, cmpFlags]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem evalCC_be_cmpFlags (a b : Word) :
    evalCC .be (cmpFlags a b) = decide (a.toNat ≤ b.toNat) := by
  simp [evalCC, cmpFlags, sub_eq_zero_iff]
  by_cases h1 : a.toNat < b.toNat
  · have hle : a.toNat ≤ b.toNat := Nat.le_of_lt h1
    simp [h1, hle]
  · by_cases h2 : a = b
    · subst h2; simp
    · have hne : a.toNat ≠ b.toNat := fun heq => h2 (BitVec.eq_of_toNat_eq heq)
      have hgt : ¬ (a.toNat ≤ b.toNat) := by omega
      simp [h1, h2, hgt]

theorem evalCC_a_cmpFlags (a b : Word) :
    evalCC .a (cmpFlags a b) = decide (b.toNat < a.toNat) := by
  have h := evalCC_invertCC .be (cmpFlags a b)
  simp only [invertCC] at h
  rw [h, evalCC_be_cmpFlags]
  by_cases hlt : b.toNat < a.toNat <;> simp [hlt] <;> omega

theorem evalCC_l_cmpFlags (a b : Word) :
    evalCC .l (cmpFlags a b) = decide (a.toInt < b.toInt) := by
  simpa [evalCC, cmpFlags] using subOverflow_xor_sf_eq_slt a b

theorem evalCC_ge_cmpFlags (a b : Word) :
    evalCC .ge (cmpFlags a b) = decide (b.toInt ≤ a.toInt) := by
  have h := evalCC_invertCC .l (cmpFlags a b)
  simp only [invertCC] at h
  rw [h, evalCC_l_cmpFlags]
  by_cases hle : b.toInt ≤ a.toInt <;> simp [hle] <;> omega

theorem evalCC_le_cmpFlags (a b : Word) :
    evalCC .le (cmpFlags a b) = decide (a.toInt ≤ b.toInt) := by
  simp only [evalCC, cmpFlags_zf]
  have hL : ((cmpFlags a b).sf != (cmpFlags a b).of) = decide (a.toInt < b.toInt) :=
    evalCC_l_cmpFlags a b
  rw [hL]
  by_cases h1 : a = b
  · subst h1; simp
  · have hne : a.toInt ≠ b.toInt := fun heq => h1 (BitVec.eq_of_toInt_eq heq)
    by_cases h2 : a.toInt < b.toInt
    · have hle : a.toInt ≤ b.toInt := Int.le_of_lt h2
      simp [h1, h2, hle]
    · have hgt : ¬ (a.toInt ≤ b.toInt) := by omega
      simp [h1, h2, hgt]

theorem evalCC_g_cmpFlags (a b : Word) :
    evalCC .g (cmpFlags a b) = decide (b.toInt < a.toInt) := by
  have h := evalCC_invertCC .le (cmpFlags a b)
  simp only [invertCC] at h
  rw [h, evalCC_le_cmpFlags]
  by_cases hlt : b.toInt < a.toInt <;> simp [hlt] <;> omega

/-- Exact soundness of `sw_if_swap_cc` (`C cmp x` → `x swap(cmp) C`) in
    `x64_shrink_ifconv_helpers.zed`: swapping operands and applying `swapCC`
    preserves `evalCC` identically for all 10 relational condition codes. -/
theorem evalCC_cmpFlags_swap (cc cc' : CondCode) (h : swapCC cc = some cc') (a b : Word) :
    evalCC cc' (cmpFlags b a) = evalCC cc (cmpFlags a b) := by
  cases cc <;> simp [swapCC] at h <;> subst h
  · simp [evalCC_a_cmpFlags, evalCC_b_cmpFlags]
  · simp [evalCC_be_cmpFlags, evalCC_ae_cmpFlags]
  · simp [evalCC_e_cmpFlags, eq_comm]
  · simp [evalCC_ne_cmpFlags, ne_comm]
  · simp [evalCC_ae_cmpFlags, evalCC_be_cmpFlags]
  · simp [evalCC_b_cmpFlags, evalCC_a_cmpFlags]
  · simp [evalCC_g_cmpFlags, evalCC_l_cmpFlags]
  · simp [evalCC_le_cmpFlags, evalCC_ge_cmpFlags]
  · simp [evalCC_ge_cmpFlags, evalCC_le_cmpFlags]
  · simp [evalCC_l_cmpFlags, evalCC_g_cmpFlags]

/-- Exact soundness of `cmp r, 0` → `test r, r` lowering in `ifconv_emit_cmp`:
    `cmpFlags a 0#64` and `testFlags a a` produce identical `RFLAGS` (`ZF, SF, OF, CF`)! -/
theorem cmpFlags_zero_eq_testFlags_self (a : Word) :
    cmpFlags a 0#64 = testFlags a a := by
  have hSub0 : a - 0#64 = a := by simp
  have hAnd : a &&& a = a := by simp
  have hOf : subOverflow64 a 0#64 = false := by
    simp [subOverflow64, hSub0]
  simp [cmpFlags, testFlags, hSub0, hAnd, hOf]

theorem evalCC_cmpFlags_zero_eq_testSelf (cc : CondCode) (a : Word) :
    evalCC cc (cmpFlags a 0#64) = evalCC cc (testFlags a a) := by
  rw [cmpFlags_zero_eq_testFlags_self]

theorem evalCC_ne_testSelf (a : Word) :
    evalCC .ne (testFlags a a) = decide (a ≠ 0#64) := by
  rw [← evalCC_cmpFlags_zero_eq_testSelf, evalCC_ne_cmpFlags]

theorem evalCC_e_testSelf (a : Word) :
    evalCC .e (testFlags a a) = decide (a = 0#64) := by
  rw [← evalCC_cmpFlags_zero_eq_testSelf, evalCC_e_cmpFlags]

/-- Architectural `set<cc> r8; movzx r64, r8` result (`1#64` if condition holds, `0#64` otherwise). -/
def evalSetccMovzx (cc : CondCode) (f : RFlags) : Word :=
  if evalCC cc f then 1#64 else 0#64

/-- Key `setcc`-elision lemma: materializing `set<cc> + movzx` and testing `test r, r` with `cc = ne`
    yields the exact same boolean as `evalCC cc f` directly (justifying `elide_cmp` in `if_convert.zed`). -/
theorem evalCC_ne_testSelf_setccMovzx (cc : CondCode) (f : RFlags) :
    evalCC .ne (testFlags (evalSetccMovzx cc f) (evalSetccMovzx cc f)) = evalCC cc f := by
  rw [evalCC_ne_testSelf]
  unfold evalSetccMovzx
  cases evalCC cc f <;> decide

/-- Architectural `cmov<cc> dst, src` / AArch64 `csel` value selection semantics. -/
def cmovVal (cond : Bool) (dst src : Word) : Word :=
  if cond then src else dst

theorem cmovVal_true (dst src : Word) : cmovVal true dst src = src := rfl
theorem cmovVal_false (dst src : Word) : cmovVal false dst src = dst := rfl

/-- Coalescing inversion identity used by `ifconv_emit_select1` when `rd == rt`:
    `cmov(!cc) then_v, else_v = cmov(cc) else_v, then_v`. -/
theorem cmovVal_not_swap (c : Bool) (elseVal thenVal : Word) :
    cmovVal (!c) thenVal elseVal = cmovVal c elseVal thenVal := by
  cases c <;> rfl

theorem cmovVal_invertCC (cc : CondCode) (f : RFlags) (elseVal thenVal : Word) :
    cmovVal (evalCC (invertCC cc) f) thenVal elseVal = cmovVal (evalCC cc f) elseVal thenVal := by
  rw [evalCC_invertCC, cmovVal_not_swap]

/-! ============================================================================
    Part 2: Low-ZIR Pure vs. Trapping/Side-Effecting IR, Operational Semantics,
            Trap/Memory-Fault Model & Pure-Arm Totality Theorems
    ============================================================================ -/

/-- IR value type (`TY` in `x64_full/ir.zed` and `VTY` in `arm64_full/ir_consts.zed`). -/
inductive ValTy where
  | i64  : ValTy
  | ptr  : ValTy
  | f64  : ValTy
  | void : ValTy
  deriving DecidableEq, Repr

/-- Whether a type is GPR-eligible for `cmov`/`csel` (`i64` on x64, `i64`/`ptr` on arm64). -/
def ValTy.isGpr : ValTy → Bool
  | .i64 => true
  | .ptr => true
  | _    => false

/-- Architectural trap / fault categories that must NEVER be speculated by if-conversion. -/
inductive TrapKind where
  | divByZero      : TrapKind
  | signedOverflow : TrapKind
  | memFault       : TrapKind
  | callEffect     : TrapKind
  | explicitTrap   : TrapKind
  deriving DecidableEq, Repr

/-- Low-ZIR instruction opcodes covering both pure trap-free integer ALU/const/cmp/select
    instructions and trapping/side-effecting instructions (`sdiv`, `udiv`, `loadI64`,
    `storeI64`, `call`, `trap`, checked-overflow `add`/`sub`/`mul`). -/
inductive IrOp where
  | constI64 (imm : Word) : IrOp
  | add      (a0 a1 : VReg) (checked : Bool) : IrOp
  | sub      (a0 a1 : VReg) (checked : Bool) : IrOp
  | mul      (a0 a1 : VReg) (checked : Bool) : IrOp
  | and_     (a0 a1 : VReg) : IrOp
  | or_      (a0 a1 : VReg) : IrOp
  | xor_     (a0 a1 : VReg) : IrOp
  | shl      (a0 a1 : VReg) : IrOp
  | sar      (a0 a1 : VReg) : IrOp
  | shr      (a0 a1 : VReg) : IrOp
  | neg      (a0 : VReg) : IrOp
  | cmp      (a0 a1 : VReg) (cc : CondCode) (checked : Bool) : IrOp
  | select   (c t e : VReg) : IrOp
  | sdiv     (a0 a1 : VReg) : IrOp
  | udiv     (a0 a1 : VReg) : IrOp
  | loadI64  (addr : VReg) : IrOp
  | storeI64 (addr val : VReg) : IrOp
  | call     (fid : Nat) (arg : VReg) : IrOp
  | trap     : IrOp
  deriving DecidableEq, Repr

/-- A single Low-ZIR instruction writing SSA destination `dst`. -/
structure IrInst where
  dst : VReg
  op  : IrOp
  ty  : ValTy
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is a shift opcode (`shl`, `sar`, `shr`), matching `is_shift_op`
    in `x64_full/if_convert.zed` and `ir_op_is_shift` in `arm64_full/if_convert.zed`. -/
def IrOp.isShift : IrOp → Bool
  | .shl _ _ => true
  | .sar _ _ => true
  | .shr _ _ => true
  | _        => false

/-- Returns the shift-amount operand `a1` when `op` is a shift instruction. -/
def IrOp.shiftAmt : IrOp → Option VReg
  | .shl _ a1 => some a1
  | .sar _ a1 => some a1
  | .shr _ a1 => some a1
  | _         => none

/-- Returns the exact list of SSA virtual registers read by `op`. -/
def IrOp.reads : IrOp → List VReg
  | .constI64 _     => []
  | .add a0 a1 _    => [a0, a1]
  | .sub a0 a1 _    => [a0, a1]
  | .mul a0 a1 _    => [a0, a1]
  | .and_ a0 a1     => [a0, a1]
  | .or_ a0 a1      => [a0, a1]
  | .xor_ a0 a1     => [a0, a1]
  | .shl a0 a1      => [a0, a1]
  | .sar a0 a1      => [a0, a1]
  | .shr a0 a1      => [a0, a1]
  | .neg a0         => [a0]
  | .cmp a0 a1 _ _  => [a0, a1]
  | .select c t e   => [c, t, e]
  | .sdiv a0 a1     => [a0, a1]
  | .udiv a0 a1     => [a0, a1]
  | .loadI64 a      => [a]
  | .storeI64 a v   => [a, v]
  | .call _ a       => [a]
  | .trap           => []

/-- Pure trap-free opcode predicate mirroring `x64_if_op_is_pure_trap_free` + `chk_ok`
    and `arm64_if_op_is_pure_trap_free` + `!ir_op_is_checked_int`. -/
def opIsPureTrapFree : IrOp → Bool
  | .constI64 _       => true
  | .add _ _ checked  => !checked
  | .sub _ _ checked  => !checked
  | .mul _ _ checked  => !checked
  | .and_ _ _         => true
  | .or_ _ _          => true
  | .xor_ _ _         => true
  | .shl _ _          => true
  | .sar _ _          => true
  | .shr _ _          => true
  | .neg _            => true
  | .cmp _ _ _ chk    => !chk
  | .select _ _ _     => true
  | .sdiv _ _         => false
  | .udiv _ _         => false
  | .loadI64 _        => false
  | .storeI64 _ _     => false
  | .call _ _         => false
  | .trap             => false

/-- Maximum pure arm length (`X64_IF_CONV_K[#max_arm_insns] = 4`, `A64_IF_CONV_K[#max_arm_insns] = 4`). -/
def MAX_ARM_INSNS : Nat := 4

/-- Checks whether an instruction is pure, trap-free, and GPR-typed. -/
def instIsPureTrapFree (inst : IrInst) : Bool :=
  opIsPureTrapFree inst.op && inst.ty.isGpr

/-- Checks whether an arm instruction slice is short (`≤ MAX_ARM_INSNS`), pure, trap-free,
    and GPR-typed, mirroring `x64_if_arm_is_pure_trap_free` / `arm64_if_arm_is_pure_trap_free`. -/
def armIsPureTrapFree (arm : List IrInst) : Bool :=
  decide (arm.length ≤ MAX_ARM_INSNS) && arm.all instIsPureTrapFree

/-- Linear memory model with explicit page readability/writability permissions. -/
structure Memory where
  readable : Addr → Bool
  writable : Addr → Bool
  read     : Addr → Word

/-- Functional memory store preserving permissions. -/
def Memory.write (m : Memory) (a : Addr) (v : Word) : Memory :=
  { m with read := fun a' => if a' = a then v else m.read a' }

/-- SSA register environment mapping `VReg` to 64-bit `Word`. -/
abbrev VEnv := VReg → Word

/-- Functional environment update. -/
def updateEnv (env : VEnv) (v : VReg) (w : Word) : VEnv :=
  fun v' => if v' = v then w else env v'

@[simp] theorem updateEnv_same (env : VEnv) (v : VReg) (w : Word) :
    updateEnv env v w v = w := by
  simp [updateEnv]

@[simp] theorem updateEnv_ne (env : VEnv) (v v' : VReg) (w : Word) (h : v' ≠ v) :
    updateEnv env v w v' = env v' := by
  simp [updateEnv, h]

/-- Full IR execution state: SSA environment, linear memory, and observable call/effect log. -/
structure IrState where
  env     : VEnv
  mem     : Memory
  effects : List (Nat × Word)

/-- Result of executing an IR instruction, arm, or CFG region: either normal state or a trap. -/
inductive Outcome where
  | ok      (s : IrState) : Outcome
  | trapped (k : TrapKind) : Outcome

/-- Canonical `INT64_MIN` (`-2^63 = 0x8000000000000000`). -/
def INT64_MIN : Word := 0x8000000000000000#64

/-- Canonical `-1` (`0xFFFFFFFFFFFFFFFF`). -/
def NEG_ONE : Word := 0xFFFFFFFFFFFFFFFF#64

/-- Pure evaluation of an ALU/const/cmp/select instruction (returns `Word` without trapping). -/
def evalPureOp (env : VEnv) : IrOp → Word
  | .constI64 imm    => imm
  | .add a0 a1 _     => env a0 + env a1
  | .sub a0 a1 _     => env a0 - env a1
  | .mul a0 a1 _     => env a0 * env a1
  | .and_ a0 a1      => env a0 &&& env a1
  | .or_ a0 a1       => env a0 ||| env a1
  | .xor_ a0 a1      => env a0 ^^^ env a1
  | .shl a0 a1       => env a0 <<< (env a1 &&& 63#64)
  | .sar a0 a1       => BitVec.sshiftRight (env a0) ((env a1 &&& 63#64).toNat)
  | .shr a0 a1       => env a0 >>> (env a1 &&& 63#64)
  | .neg a0          => -env a0
  | .cmp a0 a1 cc _  => evalSetccMovzx cc (cmpFlags (env a0) (env a1))
  | .select c t e    => if env c != 0#64 then env t else env e
  | _                => 0#64

/-- Exact operational semantics of one Low-ZIR instruction, modeling traps (`divByZero`,
    `signedOverflow`, `memFault`, `explicitTrap`), memory stores, and call effects. -/
def evalIrInst (s : IrState) (inst : IrInst) : Outcome :=
  match inst.op with
  | .constI64 imm =>
    .ok { s with env := updateEnv s.env inst.dst imm }
  | .add a0 a1 checked =>
    if checked && addOverflow64 (s.env a0) (s.env a1) then
      .trapped .signedOverflow
    else
      .ok { s with env := updateEnv s.env inst.dst (s.env a0 + s.env a1) }
  | .sub a0 a1 checked =>
    if checked && subOverflow64 (s.env a0) (s.env a1) then
      .trapped .signedOverflow
    else
      .ok { s with env := updateEnv s.env inst.dst (s.env a0 - s.env a1) }
  | .mul a0 a1 checked =>
    if checked && mulOverflow64 (s.env a0) (s.env a1) then
      .trapped .signedOverflow
    else
      .ok { s with env := updateEnv s.env inst.dst (s.env a0 * s.env a1) }
  | .and_ a0 a1 =>
    .ok { s with env := updateEnv s.env inst.dst (s.env a0 &&& s.env a1) }
  | .or_ a0 a1 =>
    .ok { s with env := updateEnv s.env inst.dst (s.env a0 ||| s.env a1) }
  | .xor_ a0 a1 =>
    .ok { s with env := updateEnv s.env inst.dst (s.env a0 ^^^ s.env a1) }
  | .shl a0 a1 =>
    .ok { s with env := updateEnv s.env inst.dst (s.env a0 <<< (s.env a1 &&& 63#64)) }
  | .sar a0 a1 =>
    .ok { s with env := updateEnv s.env inst.dst (BitVec.sshiftRight (s.env a0) ((s.env a1 &&& 63#64).toNat)) }
  | .shr a0 a1 =>
    .ok { s with env := updateEnv s.env inst.dst (s.env a0 >>> (s.env a1 &&& 63#64)) }
  | .neg a0 =>
    .ok { s with env := updateEnv s.env inst.dst (-s.env a0) }
  | .cmp a0 a1 cc checked =>
    if checked then
      .trapped .signedOverflow
    else
      .ok { s with env := updateEnv s.env inst.dst (evalSetccMovzx cc (cmpFlags (s.env a0) (s.env a1))) }
  | .select c t e =>
    .ok { s with env := updateEnv s.env inst.dst (if s.env c != 0#64 then s.env t else s.env e) }
  | .sdiv a0 a1 =>
    let x := s.env a0
    let y := s.env a1
    if y == 0#64 then .trapped .divByZero
    else if x == INT64_MIN && y == NEG_ONE then .trapped .signedOverflow
    else .ok { s with env := updateEnv s.env inst.dst (BitVec.sdiv x y) }
  | .udiv a0 a1 =>
    let x := s.env a0
    let y := s.env a1
    if y == 0#64 then .trapped .divByZero
    else .ok { s with env := updateEnv s.env inst.dst (x / y) }
  | .loadI64 addr =>
    let a := s.env addr
    if s.mem.readable a then
      .ok { s with env := updateEnv s.env inst.dst (s.mem.read a) }
    else
      .trapped .memFault
  | .storeI64 addr val =>
    let a := s.env addr
    let v := s.env val
    if s.mem.writable a then
      .ok { s with mem := s.mem.write a v }
    else
      .trapped .memFault
  | .call fid arg =>
    let v := s.env arg
    .ok { s with
          env := updateEnv s.env inst.dst v
          effects := s.effects ++ [(fid, v)] }
  | .trap =>
    .trapped .explicitTrap

/-- Sequential execution of a list of Low-ZIR instructions, propagating traps immediately. -/
def evalArm (s : IrState) : List IrInst → Outcome
  | [] => .ok s
  | i :: rest =>
    match evalIrInst s i with
    | .ok s' => evalArm s' rest
    | .trapped k => .trapped k

/-- Pure-only environment transition for a verified pure arm (total, never traps). -/
def evalPureArmEnv (env : VEnv) : List IrInst → VEnv
  | [] => env
  | i :: rest => evalPureArmEnv (updateEnv env i.dst (evalPureOp env i.op)) rest

/-- Set of SSA virtual registers written by an arm. -/
def armWrites (arm : List IrInst) : List VReg :=
  arm.map (·.dst)

/-- Set of SSA virtual registers read by an arm. -/
def armReads (arm : List IrInst) : List VReg :=
  arm.flatMap (fun i => i.op.reads)

/-! ### Pure-Arm Totality, Zero-Trap, Zero-Memory-Mutation & Frame Theorems -/

theorem evalIrInst_pure_ok (s : IrState) (inst : IrInst) (hPure : opIsPureTrapFree inst.op = true) :
    evalIrInst s inst = .ok { s with env := updateEnv s.env inst.dst (evalPureOp s.env inst.op) } := by
  cases hOp : inst.op <;> simp [hOp, opIsPureTrapFree] at hPure
  all_goals simp [evalIrInst, evalPureOp, hOp, hPure]

theorem evalArm_pure_ok (s : IrState) (arm : List IrInst)
    (hPure : arm.all instIsPureTrapFree = true) :
    evalArm s arm = .ok { s with env := evalPureArmEnv s.env arm } := by
  induction arm generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, instIsPureTrapFree] at hPure
    have hi : evalIrInst s i = .ok { s with env := updateEnv s.env i.dst (evalPureOp s.env i.op) } :=
      evalIrInst_pure_ok s i hPure.1.1
    simp only [evalArm, hi, evalPureArmEnv]
    exact ih { s with env := updateEnv s.env i.dst (evalPureOp s.env i.op) } hPure.2

theorem evalArm_pure_never_traps (s : IrState) (arm : List IrInst)
    (hPure : armIsPureTrapFree arm = true) :
    ∃ env', evalArm s arm = .ok { s with env := env' } := by
  simp only [armIsPureTrapFree, Bool.and_eq_true] at hPure
  exact ⟨evalPureArmEnv s.env arm, evalArm_pure_ok s arm hPure.2⟩

theorem evalArm_append (s : IrState) (a1 a2 : List IrInst) :
    evalArm s (a1 ++ a2) =
      match evalArm s a1 with
      | .ok s' => evalArm s' a2
      | .trapped k => .trapped k := by
  induction a1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, evalArm]
    cases evalIrInst s i with
    | ok s' => exact ih s'
    | trapped k => rfl

theorem evalPureArmEnv_append (env : VEnv) (a1 a2 : List IrInst) :
    evalPureArmEnv env (a1 ++ a2) = evalPureArmEnv (evalPureArmEnv env a1) a2 := by
  induction a1 generalizing env with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, evalPureArmEnv]
    exact ih _

/-- Frame theorem: any SSA register `v` not written by `arm` retains its exact value. -/
theorem evalPureArmEnv_preserves_unwritten (env : VEnv) (arm : List IrInst) (v : VReg)
    (hNotWritten : v ∉ armWrites arm) :
    evalPureArmEnv env arm v = env v := by
  induction arm generalizing env with
  | nil => rfl
  | cons i rest ih =>
    simp only [armWrites, List.map_cons, List.mem_cons, not_or] at hNotWritten
    simp only [evalPureArmEnv]
    rw [ih (updateEnv env i.dst (evalPureOp env i.op)) hNotWritten.2]
    exact updateEnv_ne env i.dst v _ hNotWritten.1

/-- Read-agreement lemma for a single pure opcode. -/
theorem evalPureOp_agree_on_reads (env1 env2 : VEnv) (op : IrOp)
    (hAgree : ∀ r, r ∈ op.reads → env1 r = env2 r) :
    evalPureOp env1 op = evalPureOp env2 op := by
  cases op with
  | constI64 _ => rfl
  | add a0 a1 _ =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | sub a0 a1 _ =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | mul a0 a1 _ =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | and_ a0 a1 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | or_ a0 a1 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | xor_ a0 a1 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | shl a0 a1 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | sar a0 a1 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | shr a0 a1 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | neg a0 =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads])]
  | cmp a0 a1 cc _ =>
    simp only [evalPureOp]
    rw [hAgree a0 (by simp [IrOp.reads]), hAgree a1 (by simp [IrOp.reads])]
  | select c t e =>
    simp only [evalPureOp]
    rw [hAgree c (by simp [IrOp.reads]), hAgree t (by simp [IrOp.reads]), hAgree e (by simp [IrOp.reads])]
  | sdiv _ _ => rfl
  | udiv _ _ => rfl
  | loadI64 _ => rfl
  | storeI64 _ _ => rfl
  | call _ _ => rfl
  | trap => rfl

/-- Read-agreement theorem for a pure arm. -/
theorem evalPureArmEnv_agree_on_reads (env1 env2 : VEnv) (arm : List IrInst) (v : VReg)
    (hReads : ∀ r, r ∈ armReads arm → env1 r = env2 r)
    (hV : v ∈ armWrites arm ∨ env1 v = env2 v) :
    evalPureArmEnv env1 arm v = evalPureArmEnv env2 arm v := by
  induction arm generalizing env1 env2 with
  | nil =>
    cases hV with
    | inl hIn => cases hIn
    | inr hEq => exact hEq
  | cons i rest ih =>
    simp only [armReads, List.flatMap_cons, List.mem_append] at hReads
    have hOp : evalPureOp env1 i.op = evalPureOp env2 i.op :=
      evalPureOp_agree_on_reads env1 env2 i.op (fun r hr => hReads r (Or.inl hr))
    simp only [evalPureArmEnv, hOp]
    apply ih
    · intro r hr
      by_cases hEq : r = i.dst
      · subst hEq; simp
      · simp [updateEnv, hEq, hReads r (Or.inr hr)]
    · simp only [armWrites, List.map_cons, List.mem_cons] at hV
      cases hV with
      | inl hW =>
        cases hW with
        | inl hDst => subst hDst; exact Or.inr (by simp)
        | inr hRest => exact Or.inl hRest
      | inr hEq =>
        by_cases hDst : v = i.dst
        · subst hDst; exact Or.inr (by simp)
        · exact Or.inr (by simp [updateEnv, hDst, hEq])

/-! ============================================================================
    Part 3: Diamond / 1-Arm / 2-Target CFG Semantics & Register-Allocation
            Anti-Clobber (`x64_if_conv_site_ra_safe`) Verification
    ============================================================================ -/

/-- Branch condition specification at a `br_if` terminator, mirroring `X64CmpCtx` / `A64CmpCtx`. -/
inductive CmpSpec where
  | fusedCmp    (lhs rhs : VReg) (cc : CondCode) : CmpSpec
  | testNonZero (condV : VReg) : CmpSpec
  deriving DecidableEq, Repr

/-- Evaluates a `CmpSpec` in SSA environment `env`. -/
def evalCmpSpec (env : VEnv) : CmpSpec → Bool
  | .fusedCmp lhs rhs cc => evalCC cc (cmpFlags (env lhs) (env rhs))
  | .testNonZero condV   => evalCC .ne (testFlags (env condV) (env condV))

/-- Returns the SSA registers read by a `CmpSpec`. -/
def CmpSpec.reads : CmpSpec → List VReg
  | .fusedCmp lhs rhs _ => [lhs, rhs]
  | .testNonZero condV  => [condV]

theorem evalCmpSpec_agree_on_reads (env1 env2 : VEnv) (c : CmpSpec)
    (hAgree : ∀ r, r ∈ c.reads → env1 r = env2 r) :
    evalCmpSpec env1 c = evalCmpSpec env2 c := by
  cases c with
  | fusedCmp lhs rhs cc =>
    simp only [evalCmpSpec]
    rw [hAgree lhs (by simp [CmpSpec.reads]), hAgree rhs (by simp [CmpSpec.reads])]
  | testNonZero condV =>
    simp only [evalCmpSpec]
    rw [hAgree condV (by simp [CmpSpec.reads])]

/-- Join-block phi specification for 1-target (`x == y`) and 2-target (`x != y`) sites. -/
inductive PhiSpec where
  | oneTarget (dstX thenX elseX : VReg) : PhiSpec
  | twoTarget (dstX thenX elseX dstY thenY elseY : VReg) : PhiSpec
  deriving DecidableEq, Repr

/-- Target distinctness invariant (`dx != dy` in `build_2target_site`). -/
def PhiSpec.targetsOk : PhiSpec → Bool
  | .oneTarget _ _ _           => true
  | .twoTarget dx _ _ dy _ _   => decide (dx ≠ dy)

/-- List of phi destination vregs. -/
def PhiSpec.dsts : PhiSpec → List VReg
  | .oneTarget dx _ _         => [dx]
  | .twoTarget dx _ _ dy _ _  => [dx, dy]

/-- List of `then`-arm phi source vregs. -/
def PhiSpec.thenSrcs : PhiSpec → List VReg
  | .oneTarget _ tx _         => [tx]
  | .twoTarget _ tx _ _ ty _  => [tx, ty]

/-- List of `else`-arm phi source vregs. -/
def PhiSpec.elseSrcs : PhiSpec → List VReg
  | .oneTarget _ _ ex         => [ex]
  | .twoTarget _ _ ex _ _ ey  => [ex, ey]

/-- Parallel phi commit for the `then` branch. -/
def PhiSpec.applyThen (env : VEnv) : PhiSpec → VEnv
  | .oneTarget dx tx _ =>
    updateEnv env dx (env tx)
  | .twoTarget dx tx _ dy ty _ =>
    let vx := env tx
    let vy := env ty
    updateEnv (updateEnv env dx vx) dy vy

/-- Parallel phi commit for the `else` branch. -/
def PhiSpec.applyElse (env : VEnv) : PhiSpec → VEnv
  | .oneTarget dx _ ex =>
    updateEnv env dx (env ex)
  | .twoTarget dx _ ex dy _ ey =>
    let vx := env ex
    let vy := env ey
    updateEnv (updateEnv env dx vx) dy vy

/-- Branchless parallel `cmov`/`csel` phi commit. -/
def PhiSpec.applySelect (cond : Bool) (env : VEnv) : PhiSpec → VEnv
  | .oneTarget dx tx ex =>
    updateEnv env dx (cmovVal cond (env ex) (env tx))
  | .twoTarget dx tx ex dy ty ey =>
    let vx := cmovVal cond (env ex) (env tx)
    let vy := cmovVal cond (env ey) (env ty)
    updateEnv (updateEnv env dx vx) dy vy

theorem PhiSpec.applySelect_true (env : VEnv) (phi : PhiSpec) :
    phi.applySelect true env = phi.applyThen env := by
  cases phi <;> rfl

theorem PhiSpec.applySelect_false (env : VEnv) (phi : PhiSpec) :
    phi.applySelect false env = phi.applyElse env := by
  cases phi <;> rfl

/-- Parallel 2-target phi order-swap invariance (`build_2target` in `if_convert.zed`). -/
theorem PhiSpec.twoTarget_swap_comm (env : VEnv) (dx dy : VReg) (vx vy : Word) (hNe : dx ≠ dy) :
    updateEnv (updateEnv env dx vx) dy vy = updateEnv (updateEnv env dy vy) dx vx := by
  funext v
  by_cases h1 : v = dy
  · subst h1
    have h2 : v ≠ dx := Ne.symm hNe
    simp [updateEnv, h2]
  · by_cases h2 : v = dx
    · subst h2; simp [updateEnv, h1]
    · simp [updateEnv, h1, h2]

/-- A CFG if-conversion site covering 2-arm diamonds, 1-arm normal `if-then`, and 1-arm inverted `if-not-then`. -/
structure DiamondSite where
  cmp        : CmpSpec
  thenArm    : List IrInst
  elseArm    : List IrInst
  hasElse    : Bool
  phi        : PhiSpec
  invertCond : Bool
  deriving DecidableEq, Repr

/-- Effective branch condition for `site` (negated when `invertCond = true`). -/
def evalSiteCond (env : VEnv) (site : DiamondSite) : Bool :=
  let b := evalCmpSpec env site.cmp
  if site.invertCond then !b else b

/-- Source branching CFG operational semantics. -/
def evalDiamondCFG (s : IrState) (site : DiamondSite) : Outcome :=
  if evalSiteCond s.env site then
    match evalArm s site.thenArm with
    | .ok s1     => .ok { s1 with env := site.phi.applyThen s1.env }
    | .trapped k => .trapped k
  else
    let armE := if site.hasElse then site.elseArm else []
    match evalArm s armE with
    | .ok s1     => .ok { s1 with env := site.phi.applyElse s1.env }
    | .trapped k => .trapped k

/-- Lowered branchless if-conversion operational semantics. -/
def evalBranchlessIfConv (s : IrState) (site : DiamondSite) : Outcome :=
  match evalArm s site.thenArm with
  | .trapped k => .trapped k
  | .ok s1 =>
    let armE := if site.hasElse then site.elseArm else []
    match evalArm s1 armE with
    | .trapped k => .trapped k
    | .ok s2 =>
      let c := evalSiteCond s2.env site
      .ok { s2 with env := site.phi.applySelect c s2.env }

/-! ### Register-Allocation Location & Anti-Clobber Model (`x64_if_conv_site_ra_safe`) -/

/-- Physical allocation location for an SSA vreg, mirroring `ifconv_vloc` & `ifconv_is_imm_const`. -/
inductive PhysLoc where
  | gpr      (r : MReg) : PhysLoc
  | spill    (slot : Nat) : PhysLoc
  | immConst (w : Word) : PhysLoc
  | unalloc  : PhysLoc
  deriving DecidableEq, Repr

/-- Register allocation map from SSA `VReg` to `PhysLoc`. -/
abbrev RegAlloc := VReg → PhysLoc

/-- Exact mirror of `ifconv_loc_clobbers` in `x64_shrink_ifconv_helpers.zed`. -/
def locClobbers (ra : RegAlloc) (w r : VReg) : Bool :=
  match ra w, ra r with
  | .immConst _, _ => false
  | _, .immConst _ => false
  | .unalloc, _    => true
  | _, .unalloc    => true
  | lw, lr         => decide (lw = lr)

/-- Checks whether writing `w` clobbers any vreg in list `rs` (mirrors `write_clobbers_arm_reads`). -/
def writeClobbersAny (ra : RegAlloc) (w : VReg) (rs : List VReg) : Bool :=
  rs.any (fun r => locClobbers ra w r)

/-- Checks whether every instruction and operand in `arm` has a valid location (`ifconv_arm_located`). -/
def armLocated (ra : RegAlloc) (arm : List IrInst) : Bool :=
  arm.all fun i =>
    let wOk := match i.op with
      | .constI64 _ => true
      | _           => ra i.dst != .unalloc
    wOk && i.op.reads.all (fun r => ra r != .unalloc)

/-- Exact mirror of `x64_if_conv_site_ra_safe` in `zed/backend/x64_full/if_convert.zed`. -/
def siteRaSafe (ra : RegAlloc) (site : DiamondSite) : Bool :=
  let elseArmEff := if site.hasElse then site.elseArm else []
  armLocated ra site.thenArm &&
  (!site.hasElse || armLocated ra site.elseArm) &&
  (armWrites site.thenArm).all (fun w =>
    !writeClobbersAny ra w site.cmp.reads &&
    !writeClobbersAny ra w site.phi.elseSrcs &&
    (!site.hasElse || !writeClobbersAny ra w (armReads elseArmEff))) &&
  (!site.hasElse || (armWrites site.elseArm).all (fun w =>
    !writeClobbersAny ra w site.cmp.reads &&
    !writeClobbersAny ra w site.phi.thenSrcs))

/-- List-disjointness predicate (`ws` and `rs` share no SSA vreg). -/
def listDisjoint (ws rs : List VReg) : Bool :=
  ws.all (fun w => rs.all (fun r => decide (w ≠ r)))

theorem listDisjoint_iff (ws rs : List VReg) :
    listDisjoint ws rs = true ↔ ∀ w ∈ ws, ∀ r ∈ rs, w ≠ r := by
  simp only [listDisjoint, List.all_eq_true, decide_eq_true_eq]

theorem not_mem_of_listDisjoint {ws rs : List VReg} (hDisj : listDisjoint ws rs = true)
    {r : VReg} (hr : r ∈ rs) : r ∉ ws := by
  intro hw
  exact ((listDisjoint_iff ws rs).mp hDisj r hw r hr) rfl

/-- SSA-level site safety predicate checked by `if_convert.zed`. -/
def siteSsaSafe (site : DiamondSite) : Bool :=
  let elseArmEff := if site.hasElse then site.elseArm else []
  armIsPureTrapFree site.thenArm &&
  (!site.hasElse || armIsPureTrapFree site.elseArm) &&
  site.phi.targetsOk &&
  listDisjoint (armWrites site.thenArm) site.cmp.reads &&
  listDisjoint (armWrites site.thenArm) site.phi.elseSrcs &&
  (!site.hasElse || listDisjoint (armWrites site.thenArm) (armReads elseArmEff)) &&
  (!site.hasElse || listDisjoint (armWrites site.elseArm) site.cmp.reads) &&
  (!site.hasElse || listDisjoint (armWrites site.elseArm) site.phi.thenSrcs)

/-- Fundamental bridge from physical RA anti-clobber (`locClobbers`) to SSA non-aliasing. -/
theorem locClobbers_false_implies_ne (ra : RegAlloc) (w r : VReg)
    (hNonImm : ∀ imm, ra r ≠ .immConst imm)
    (hNoClob : locClobbers ra w r = false) :
    w ≠ r := by
  intro hEq
  subst hEq
  unfold locClobbers at hNoClob
  cases hRw : ra w with
  | immConst imm => exact hNonImm imm hRw
  | unalloc => simp [hRw] at hNoClob
  | gpr g => simp [hRw] at hNoClob
  | spill sp => simp [hRw] at hNoClob

theorem writeClobbersAny_false_implies_ne (ra : RegAlloc) (w : VReg) (rs : List VReg)
    (hNonImm : ∀ r ∈ rs, ∀ imm, ra r ≠ .immConst imm)
    (hNoClob : writeClobbersAny ra w rs = false) :
    ∀ r ∈ rs, w ≠ r := by
  intro r hr
  have hFalse : locClobbers ra w r = false := by
    simp only [writeClobbersAny, List.any_eq_false] at hNoClob
    cases h : locClobbers ra w r with
    | false => rfl
    | true => exact False.elim (hNoClob r hr h)
  exact locClobbers_false_implies_ne ra w r (hNonImm r hr) hFalse

/-- Observational equivalence of two `IrState`s on a live-vreg predicate `live`. -/
def IrStateEqOn (live : VReg → Bool) (s1 s2 : IrState) : Prop :=
  s1.mem = s2.mem ∧
  s1.effects = s2.effects ∧
  (∀ v, live v = true → s1.env v = s2.env v)

/-- Live-set for a diamond site. -/
def siteLiveMask (site : DiamondSite) (v : VReg) : Bool :=
  let elseArmEff := if site.hasElse then site.elseArm else []
  decide (v ∈ site.phi.dsts) ||
  (decide (v ∉ armWrites site.thenArm) && decide (v ∉ armWrites elseArmEff))

/-! ### Core Exact Value-Equivalence & Zero-Trap Soundness Theorem -/

/-- Under `siteSsaSafe`, the source CFG diamond NEVER traps. -/
theorem evalDiamondCFG_pure_ok (s : IrState) (site : DiamondSite)
    (hSafe : siteSsaSafe site = true) :
    evalDiamondCFG s site =
      if evalSiteCond s.env site then
        .ok { s with env := site.phi.applyThen (evalPureArmEnv s.env site.thenArm) }
      else
        let armE := if site.hasElse then site.elseArm else []
        .ok { s with env := site.phi.applyElse (evalPureArmEnv s.env armE) } := by
  simp only [siteSsaSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hSafe
  have hThenPure : site.thenArm.all instIsPureTrapFree = true := by
    have ht := hSafe.1.1.1.1.1.1.1
    simp only [armIsPureTrapFree, Bool.and_eq_true] at ht
    exact ht.2
  have hElsePure : (if site.hasElse then site.elseArm else []).all instIsPureTrapFree = true := by
    cases hHE : site.hasElse with
    | false => rfl
    | true =>
      have he := hSafe.1.1.1.1.1.1.2
      simp only [hHE, Bool.true_eq_false, false_or, armIsPureTrapFree, Bool.and_eq_true] at he
      exact he.2
  unfold evalDiamondCFG
  cases hC : evalSiteCond s.env site with
  | true =>
    simp only [↓reduceIte]
    rw [evalArm_pure_ok s site.thenArm hThenPure]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalArm_pure_ok s (if site.hasElse then site.elseArm else []) hElsePure]

/-- Under `siteSsaSafe`, the lowered branchless `cmov`/`csel` execution NEVER traps. -/
theorem evalBranchlessIfConv_pure_ok (s : IrState) (site : DiamondSite)
    (hSafe : siteSsaSafe site = true) :
    let armE := if site.hasElse then site.elseArm else []
    let env1 := evalPureArmEnv s.env site.thenArm
    let env2 := evalPureArmEnv env1 armE
    evalBranchlessIfConv s site =
      .ok { s with env := site.phi.applySelect (evalSiteCond env2 site) env2 } := by
  simp only [siteSsaSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hSafe
  have hThenPure : site.thenArm.all instIsPureTrapFree = true := by
    have ht := hSafe.1.1.1.1.1.1.1
    simp only [armIsPureTrapFree, Bool.and_eq_true] at ht
    exact ht.2
  have hElsePure : (if site.hasElse then site.elseArm else []).all instIsPureTrapFree = true := by
    cases hHE : site.hasElse with
    | false => rfl
    | true =>
      have he := hSafe.1.1.1.1.1.1.2
      simp only [hHE, Bool.true_eq_false, false_or, armIsPureTrapFree, Bool.and_eq_true] at he
      exact he.2
  unfold evalBranchlessIfConv
  rw [evalArm_pure_ok s site.thenArm hThenPure]
  dsimp only
  rw [evalArm_pure_ok { s with env := evalPureArmEnv s.env site.thenArm }
        (if site.hasElse then site.elseArm else []) hElsePure]

/-- Master IR-Level Exact Value-Equivalence Soundness Theorem. -/
theorem ifConvert_value_equiv_sound (s : IrState) (site : DiamondSite)
    (hSafe : siteSsaSafe site = true) :
    ∃ sCfg sBr,
      evalDiamondCFG s site = .ok sCfg ∧
      evalBranchlessIfConv s site = .ok sBr ∧
      IrStateEqOn (siteLiveMask site) sBr sCfg := by
  have hCfg := evalDiamondCFG_pure_ok s site hSafe
  have hBr := evalBranchlessIfConv_pure_ok s site hSafe
  simp only [siteSsaSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hSafe
  have hDisjThenCmp   := hSafe.1.1.1.1.2
  have hDisjThenElseS := hSafe.1.1.1.2
  have hDisjThenElseR := hSafe.1.1.2
  have hDisjElseCmp   := hSafe.1.2
  have hDisjElseThenS := hSafe.2
  let armE := if site.hasElse then site.elseArm else []
  let env1 := evalPureArmEnv s.env site.thenArm
  let env2 := evalPureArmEnv env1 armE
  have hCondEq : evalSiteCond env2 site = evalSiteCond s.env site := by
    have hCmp : evalCmpSpec env2 site.cmp = evalCmpSpec s.env site.cmp := by
      apply evalCmpSpec_agree_on_reads
      intro r hr
      have hNotInElse : r ∉ armWrites armE := by
        cases hHE : site.hasElse with
        | false => simp [armE, hHE, armWrites]
        | true =>
          simp only [hHE, Bool.true_eq_false, false_or] at hDisjElseCmp
          simp only [armE, hHE, ↓reduceIte]
          exact not_mem_of_listDisjoint hDisjElseCmp hr
      have hNotInThen : r ∉ armWrites site.thenArm :=
        not_mem_of_listDisjoint hDisjThenCmp hr
      calc env2 r
          = env1 r := evalPureArmEnv_preserves_unwritten env1 armE r hNotInElse
        _ = s.env r := evalPureArmEnv_preserves_unwritten s.env site.thenArm r hNotInThen
    simp only [evalSiteCond, hCmp]
  have hThenSrcEq : ∀ r ∈ site.phi.thenSrcs, env2 r = env1 r := by
    intro r hr
    have hNotInElse : r ∉ armWrites armE := by
      cases hHE : site.hasElse with
      | false => simp [armE, hHE, armWrites]
      | true =>
        simp only [hHE, Bool.true_eq_false, false_or] at hDisjElseThenS
        simp only [armE, hHE, ↓reduceIte]
        exact not_mem_of_listDisjoint hDisjElseThenS hr
    exact evalPureArmEnv_preserves_unwritten env1 armE r hNotInElse
  have hElseSrcEq : ∀ r ∈ site.phi.elseSrcs, env2 r = evalPureArmEnv s.env armE r := by
    intro r hr
    apply evalPureArmEnv_agree_on_reads env1 s.env armE r
    · intro rd hrd
      have hNotInThen : rd ∉ armWrites site.thenArm := by
        cases hHE : site.hasElse with
        | false => simp [armE, hHE, armReads] at hrd
        | true =>
          simp only [hHE, Bool.true_eq_false, false_or] at hDisjThenElseR
          simp only [armE, hHE, ↓reduceIte] at hrd
          simp only [↓reduceIte] at hDisjThenElseR
          exact not_mem_of_listDisjoint hDisjThenElseR hrd
      exact evalPureArmEnv_preserves_unwritten s.env site.thenArm rd hNotInThen
    · right
      have hNotInThen : r ∉ armWrites site.thenArm :=
        not_mem_of_listDisjoint hDisjThenElseS hr
      exact evalPureArmEnv_preserves_unwritten s.env site.thenArm r hNotInThen
  cases hC : evalSiteCond s.env site with
  | true =>
    refine ⟨{ s with env := site.phi.applyThen env1 },
            { s with env := site.phi.applySelect (evalSiteCond env2 site) env2 },
            ?_, ?_, ?_⟩
    · simpa [hC, env1] using hCfg
    · simpa [armE, env1, env2] using hBr
    · refine ⟨rfl, rfl, ?_⟩
      intro v hv
      rw [hCondEq, hC, PhiSpec.applySelect_true]
      cases hPhi : site.phi with
      | oneTarget dx tx ex =>
        simp only [PhiSpec.applyThen]
        by_cases hvx : v = dx
        · subst hvx
          simp only [updateEnv_same]
          exact hThenSrcEq tx (by simp [hPhi, PhiSpec.thenSrcs])
        · simp only [updateEnv_ne _ _ _ _ hvx]
          simp only [siteLiveMask, hPhi, PhiSpec.dsts, List.mem_singleton, hvx, decide_false,
                     Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
          exact evalPureArmEnv_preserves_unwritten env1 armE v hv.2
      | twoTarget dx tx ex dy ty ey =>
        simp only [PhiSpec.applyThen]
        by_cases hvy : v = dy
        · subst hvy
          simp only [updateEnv_same]
          exact hThenSrcEq ty (by simp [hPhi, PhiSpec.thenSrcs])
        · simp only [updateEnv_ne _ _ _ _ hvy]
          by_cases hvx : v = dx
          · subst hvx
            simp only [updateEnv_same]
            exact hThenSrcEq tx (by simp [hPhi, PhiSpec.thenSrcs])
          · simp only [updateEnv_ne _ _ _ _ hvx]
            have hv' : v ∉ armWrites site.thenArm ∧ v ∉ armWrites armE := by
              simp [siteLiveMask, hPhi, PhiSpec.dsts, hvx, hvy] at hv
              exact hv
            exact evalPureArmEnv_preserves_unwritten env1 armE v hv'.2
  | false =>
    refine ⟨{ s with env := site.phi.applyElse (evalPureArmEnv s.env armE) },
            { s with env := site.phi.applySelect (evalSiteCond env2 site) env2 },
            ?_, ?_, ?_⟩
    · simpa [hC, armE] using hCfg
    · simpa [armE, env1, env2] using hBr
    · refine ⟨rfl, rfl, ?_⟩
      intro v hv
      rw [hCondEq, hC, PhiSpec.applySelect_false]
      cases hPhi : site.phi with
      | oneTarget dx tx ex =>
        simp only [PhiSpec.applyElse]
        by_cases hvx : v = dx
        · subst hvx
          simp only [updateEnv_same]
          exact hElseSrcEq ex (by simp [hPhi, PhiSpec.elseSrcs])
        · simp only [updateEnv_ne _ _ _ _ hvx]
          simp only [siteLiveMask, hPhi, PhiSpec.dsts, List.mem_singleton, hvx, decide_false,
                     Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
          calc env2 v
              = env1 v := evalPureArmEnv_preserves_unwritten env1 armE v hv.2
            _ = s.env v := evalPureArmEnv_preserves_unwritten s.env site.thenArm v hv.1
            _ = evalPureArmEnv s.env armE v := (evalPureArmEnv_preserves_unwritten s.env armE v hv.2).symm
      | twoTarget dx tx ex dy ty ey =>
        simp only [PhiSpec.applyElse]
        by_cases hvy : v = dy
        · subst hvy
          simp only [updateEnv_same]
          exact hElseSrcEq ey (by simp [hPhi, PhiSpec.elseSrcs])
        · simp only [updateEnv_ne _ _ _ _ hvy]
          by_cases hvx : v = dx
          · subst hvx
            simp only [updateEnv_same]
            exact hElseSrcEq ex (by simp [hPhi, PhiSpec.elseSrcs])
          · simp only [updateEnv_ne _ _ _ _ hvx]
            have hv' : v ∉ armWrites site.thenArm ∧ v ∉ armWrites armE := by
              simp [siteLiveMask, hPhi, PhiSpec.dsts, hvx, hvy] at hv
              exact hv
            calc env2 v
                = env1 v := evalPureArmEnv_preserves_unwritten env1 armE v hv'.2
              _ = s.env v := evalPureArmEnv_preserves_unwritten s.env site.thenArm v hv'.1
              _ = evalPureArmEnv s.env armE v := (evalPureArmEnv_preserves_unwritten s.env armE v hv'.2).symm

/-! ============================================================================
    Part 4: Concrete Branchless Lowering (`cmp`/`test` + `cmovcc`/`csel` + `setcc`),
            Machine-Level Soundness, Small-Step Preservation & Progress Lemmas
    ============================================================================ -/

/-- Concrete x86-64 architectural scratch registers used by `x64_lower_if_conv_site`. -/
def regRAX : MReg := ⟨0, by decide⟩
def regRCX : MReg := ⟨1, by decide⟩
def regRDX : MReg := ⟨2, by decide⟩
def regR10 : MReg := ⟨10, by decide⟩
def regR11 : MReg := ⟨11, by decide⟩

/-- Concrete branchless machine instructions emitted by `ifconv_emit_cmp`,
    `ifconv_emit_select1`, and `x64_lower_if_conv_site`. -/
inductive MachInst where
  | mMovRR      (dst src : MReg) : MachInst
  | mConst      (dst : MReg) (imm : Word) : MachInst
  | mLoadSpill  (dst : MReg) (slot : Nat) : MachInst
  | mStoreSpill (slot : Nat) (src : MReg) : MachInst
  | mCmpRR      (r0 r1 : MReg) : MachInst
  | mCmpRI      (r0 : MReg) (imm : Word) : MachInst
  | mTestRR     (r0 r1 : MReg) : MachInst
  | mSetccMovzx (dst : MReg) (cc : CondCode) : MachInst
  | mCmov       (cc : CondCode) (dst src : MReg) : MachInst
  deriving DecidableEq, Repr

/-- Concrete machine register file (`MReg → Word`) and spill-slot frame (`Nat → Word`). -/
structure MachState where
  regs   : MReg → Word
  spills : Nat → Word
  flags  : RFlags
  mem    : Memory

def writeMReg (rf : MReg → Word) (r : MReg) (w : Word) : MReg → Word :=
  fun r' => if r' = r then w else rf r'

def writeSpill (sp : Nat → Word) (slot : Nat) (w : Word) : Nat → Word :=
  fun s' => if s' = slot then w else sp s'

@[simp] theorem writeMReg_same (rf : MReg → Word) (r : MReg) (w : Word) :
    writeMReg rf r w r = w := by simp [writeMReg]

@[simp] theorem writeMReg_ne (rf : MReg → Word) (r r' : MReg) (w : Word) (h : r' ≠ r) :
    writeMReg rf r w r' = rf r' := by simp [writeMReg, h]

@[simp] theorem writeSpill_same (sp : Nat → Word) (s : Nat) (w : Word) :
    writeSpill sp s w s = w := by simp [writeSpill]

@[simp] theorem writeSpill_ne (sp : Nat → Word) (s s' : Nat) (w : Word) (h : s' ≠ s) :
    writeSpill sp s w s' = sp s' := by simp [writeSpill, h]

/-- Exact single-instruction semantics for branchless machine instructions. -/
def execMachInst (ms : MachState) : MachInst → MachState
  | .mMovRR dst src       => { ms with regs := writeMReg ms.regs dst (ms.regs src) }
  | .mConst dst imm       => { ms with regs := writeMReg ms.regs dst imm }
  | .mLoadSpill dst slot  => { ms with regs := writeMReg ms.regs dst (ms.spills slot) }
  | .mStoreSpill slot src => { ms with spills := writeSpill ms.spills slot (ms.regs src) }
  | .mCmpRR r0 r1         => { ms with flags := cmpFlags (ms.regs r0) (ms.regs r1) }
  | .mCmpRI r0 imm        => { ms with flags := cmpFlags (ms.regs r0) imm }
  | .mTestRR r0 r1        => { ms with flags := testFlags (ms.regs r0) (ms.regs r1) }
  | .mSetccMovzx dst cc   => { ms with regs := writeMReg ms.regs dst (evalSetccMovzx cc ms.flags) }
  | .mCmov cc dst src     =>
    { ms with regs := writeMReg ms.regs dst (cmovVal (evalCC cc ms.flags) (ms.regs dst) (ms.regs src)) }

/-- Big-step execution of a linear branchless machine instruction sequence. -/
def execMachProg (ms : MachState) : List MachInst → MachState
  | []        => ms
  | i :: rest => execMachProg (execMachInst ms i) rest

theorem execMachProg_append (ms : MachState) (p1 p2 : List MachInst) :
    execMachProg ms (p1 ++ p2) = execMachProg (execMachProg ms p1) p2 := by
  induction p1 generalizing ms with
  | nil => rfl
  | cons i rest ih => exact ih (execMachInst ms i)

/-- Every branchless machine instruction preserves linear heap memory `mem`. -/
theorem execMachInst_preserves_mem (ms : MachState) (mi : MachInst) :
    (execMachInst ms mi).mem = ms.mem := by
  cases mi <;> rfl

theorem execMachProg_preserves_mem (ms : MachState) (prog : List MachInst) :
    (execMachProg ms prog).mem = ms.mem := by
  induction prog generalizing ms with
  | nil => rfl
  | cons i rest ih =>
    rw [execMachProg, ih, execMachInst_preserves_mem]

/-- `cmovcc` / `csel` NEVER disturbs `RFLAGS`. -/
theorem mCmov_preserves_flags (ms : MachState) (cc : CondCode) (dst src : MReg) :
    (execMachInst ms (.mCmov cc dst src)).flags = ms.flags := rfl

theorem mLoadSpill_preserves_flags (ms : MachState) (dst : MReg) (slot : Nat) :
    (execMachInst ms (.mLoadSpill dst slot)).flags = ms.flags := rfl

theorem mStoreSpill_preserves_flags (ms : MachState) (slot : Nat) (src : MReg) :
    (execMachInst ms (.mStoreSpill slot src)).flags = ms.flags := rfl

theorem mConst_preserves_flags (ms : MachState) (dst : MReg) (imm : Word) :
    (execMachInst ms (.mConst dst imm)).flags = ms.flags := rfl

theorem mMovRR_preserves_flags (ms : MachState) (dst src : MReg) :
    (execMachInst ms (.mMovRR dst src)).flags = ms.flags := rfl

/-! ### Small-Step Preservation & Deterministic Progress for Branchless Programs -/

/-- Small-step transition relation `(prog, ms) ⟶ (prog', ms')` for branchless machine code. -/
inductive MachStep : (List MachInst × MachState) → (List MachInst × MachState) → Prop where
  | step (i : MachInst) (rest : List MachInst) (ms : MachState) :
      MachStep (i :: rest, ms) (rest, execMachInst ms i)

/-- Indexed multi-step transitive closure (`MachSteps n c1 c2`: exactly `n` steps). -/
inductive MachSteps : Nat → (List MachInst × MachState) → (List MachInst × MachState) → Prop where
  | refl (c : List MachInst × MachState) : MachSteps 0 c c
  | trans {n : Nat} {c1 c2 c3 : List MachInst × MachState}
      (h1 : MachStep c1 c2) (h2 : MachSteps n c2 c3) : MachSteps (n + 1) c1 c3

theorem machStep_preserves_mem {c1 c2 : List MachInst × MachState} (h : MachStep c1 c2) :
    c2.2.mem = c1.2.mem := by
  cases h with
  | step i _ ms => exact execMachInst_preserves_mem ms i

theorem machSteps_preserves_mem {n : Nat} {c1 c2 : List MachInst × MachState}
    (h : MachSteps n c1 c2) : c2.2.mem = c1.2.mem := by
  induction h with
  | refl _ => rfl
  | trans h1 _ ih => exact ih.trans (machStep_preserves_mem h1)

/-- Deterministic Progress & Exact Step-Count Theorem. -/
theorem machProg_progress_exact_steps (prog : List MachInst) (ms : MachState) :
    MachSteps prog.length (prog, ms) ([], execMachProg ms prog) := by
  induction prog generalizing ms with
  | nil => exact MachSteps.refl ([], ms)
  | cons i rest ih =>
    exact MachSteps.trans (MachStep.step i rest ms) (ih (execMachInst ms i))

/-! ### Exact Machine-Level Soundness of `ifconv_emit_cmp`, `ifconv_emit_select1`, and 2-Target `cmovcc` -/

def readPhysLoc (ms : MachState) : PhysLoc → Word
  | .gpr r        => ms.regs r
  | .spill slot   => ms.spills slot
  | .immConst imm => imm
  | .unalloc      => 0#64

def emitLoadLoc (loc : PhysLoc) (dst : MReg) : List MachInst :=
  match loc with
  | .gpr r        => if r = dst then [] else [.mMovRR dst r]
  | .spill slot   => [.mLoadSpill dst slot]
  | .immConst imm => [.mConst dst imm]
  | .unalloc      => []

def emitRegOrLoad (loc : PhysLoc) (tmp : MReg) : List MachInst × MReg :=
  match loc with
  | .gpr r => ([], r)
  | _      => (emitLoadLoc loc tmp, tmp)

theorem emitLoadLoc_preserves_flags (ms : MachState) (loc : PhysLoc) (dst : MReg) :
    (execMachProg ms (emitLoadLoc loc dst)).flags = ms.flags := by
  cases loc with
  | gpr r =>
    unfold emitLoadLoc
    by_cases h : r = dst <;> simp [h, execMachProg, mMovRR_preserves_flags]
  | spill slot => rfl
  | immConst imm => rfl
  | unalloc => rfl

theorem emitLoadLoc_loads_value (ms : MachState) (loc : PhysLoc) (dst : MReg)
    (hAlloc : loc ≠ .unalloc) :
    (execMachProg ms (emitLoadLoc loc dst)).regs dst = readPhysLoc ms loc := by
  cases loc with
  | gpr r =>
    by_cases h : r = dst
    · subst h; simp [emitLoadLoc, execMachProg, readPhysLoc]
    · simp [emitLoadLoc, h, execMachProg, execMachInst, readPhysLoc]
  | spill slot => simp [emitLoadLoc, execMachProg, execMachInst, readPhysLoc]
  | immConst imm => simp [emitLoadLoc, execMachProg, execMachInst, readPhysLoc]
  | unalloc => exact False.elim (hAlloc rfl)

theorem emitLoadLoc_preserves_other_reg (ms : MachState) (loc : PhysLoc) (dst r : MReg)
    (hNe : r ≠ dst) :
    (execMachProg ms (emitLoadLoc loc dst)).regs r = ms.regs r := by
  cases loc with
  | gpr g =>
    unfold emitLoadLoc
    by_cases h : g = dst
    · simp [h, execMachProg]
    · simp [h, execMachProg, execMachInst, hNe]
  | spill slot => simp [emitLoadLoc, execMachProg, execMachInst, hNe]
  | immConst imm => simp [emitLoadLoc, execMachProg, execMachInst, hNe]
  | unalloc => rfl

theorem emitLoadLoc_preserves_spills (ms : MachState) (loc : PhysLoc) (dst : MReg) :
    (execMachProg ms (emitLoadLoc loc dst)).spills = ms.spills := by
  cases loc with
  | gpr g =>
    unfold emitLoadLoc
    by_cases h : g = dst <;> simp [h, execMachProg, execMachInst]
  | spill slot => rfl
  | immConst imm => rfl
  | unalloc => rfl

theorem emitRegOrLoad_preserves_flags (ms : MachState) (loc : PhysLoc) (tmp : MReg) :
    (execMachProg ms (emitRegOrLoad loc tmp).1).flags = ms.flags := by
  cases loc with
  | gpr r => rfl
  | spill slot => rfl
  | immConst imm => rfl
  | unalloc => rfl

theorem emitRegOrLoad_value (ms : MachState) (loc : PhysLoc) (tmp : MReg)
    (hAlloc : loc ≠ .unalloc) :
    (execMachProg ms (emitRegOrLoad loc tmp).1).regs (emitRegOrLoad loc tmp).2 =
      readPhysLoc ms loc := by
  cases loc with
  | gpr g => rfl
  | spill slot => simp [emitRegOrLoad, emitLoadLoc, execMachProg, execMachInst, readPhysLoc]
  | immConst imm => simp [emitRegOrLoad, emitLoadLoc, execMachProg, execMachInst, readPhysLoc]
  | unalloc => exact False.elim (hAlloc rfl)

theorem emitRegOrLoad_preserves_other_reg (ms : MachState) (loc : PhysLoc) (tmp r : MReg)
    (hNe : r ≠ tmp) :
    (execMachProg ms (emitRegOrLoad loc tmp).1).regs r = ms.regs r := by
  cases loc with
  | gpr g => rfl
  | spill slot => simp [emitRegOrLoad, emitLoadLoc, execMachProg, execMachInst, hNe]
  | immConst imm => simp [emitRegOrLoad, emitLoadLoc, execMachProg, execMachInst, hNe]
  | unalloc => rfl

/-- Exact mirror of `ifconv_emit_cmp` in `x64_shrink_ifconv_helpers.zed` covering all 6 cases. -/
def emitCmpMach (lhsLoc : PhysLoc) (rhsLoc? : Option PhysLoc) (cc : CondCode) :
    List MachInst × CondCode :=
  match rhsLoc? with
  | none =>
    let (p1, r0) := emitRegOrLoad lhsLoc regR10
    (p1 ++ [.mTestRR r0 r0], cc)
  | some rhsLoc =>
    if rhsLoc == .immConst 0#64 then
      let (p1, r0) := emitRegOrLoad lhsLoc regR10
      (p1 ++ [.mTestRR r0 r0], cc)
    else
      match lhsLoc, swapCC cc with
      | .immConst v0, some sw =>
        if v0 == 0#64 then
          let (p1, r1) := emitRegOrLoad rhsLoc regR10
          (p1 ++ [.mTestRR r1 r1], sw)
        else
          match rhsLoc with
          | .immConst v1 =>
            let (p1, r0) := emitRegOrLoad lhsLoc regR10
            (p1 ++ [.mCmpRI r0 v1], cc)
          | _ =>
            let (p1, r1) := emitRegOrLoad rhsLoc regR10
            (p1 ++ [.mCmpRI r1 v0], sw)
      | _, _ =>
        match rhsLoc with
        | .immConst v1 =>
          let (p1, r0) := emitRegOrLoad lhsLoc regR10
          (p1 ++ [.mCmpRI r0 v1], cc)
        | _ =>
          match lhsLoc, swapCC cc with
          | .immConst v0, some sw =>
            let (p1, r1) := emitRegOrLoad rhsLoc regR10
            (p1 ++ [.mCmpRI r1 v0], sw)
          | _, _ =>
            let (p1, r0) := emitRegOrLoad lhsLoc regR10
            let (p2, r1) := emitRegOrLoad rhsLoc regR11
            (p1 ++ p2 ++ [.mCmpRR r0 r1], cc)

/-- Exact Machine-Level Soundness of `ifconv_emit_cmp` (2-operand comparison). -/
theorem emitCmpMach_binary_sound (ms : MachState) (lhsLoc rhsLoc : PhysLoc) (cc : CondCode)
    (hLAlloc : lhsLoc ≠ .unalloc) (hRAlloc : rhsLoc ≠ .unalloc)
    (hLNotR11 : lhsLoc ≠ .gpr regR11) (hRNotR10 : rhsLoc ≠ .gpr regR10) :
    let (prog, effCC) := emitCmpMach lhsLoc (some rhsLoc) cc
    evalCC effCC (execMachProg ms prog).flags =
      evalCC cc (cmpFlags (readPhysLoc ms lhsLoc) (readPhysLoc ms rhsLoc)) := by
  have h10ne11 : regR10 ≠ regR11 := by decide
  unfold emitCmpMach
  by_cases hR0 : rhsLoc == .immConst 0#64
  · have hEq : rhsLoc = .immConst 0#64 := beq_iff_eq.mp hR0
    subst hEq
    simp only [hR0, ↓reduceIte, execMachProg_append, execMachProg, execMachInst, readPhysLoc]
    rw [emitRegOrLoad_value ms lhsLoc regR10 hLAlloc]
    exact (evalCC_cmpFlags_zero_eq_testSelf cc (readPhysLoc ms lhsLoc)).symm
  · simp only [hR0, Bool.false_eq_true, ↓reduceIte]
    have hCmpRR :
        let p1 := (emitRegOrLoad lhsLoc regR10).1
        let r0 := (emitRegOrLoad lhsLoc regR10).2
        let p2 := (emitRegOrLoad rhsLoc regR11).1
        let r1 := (emitRegOrLoad rhsLoc regR11).2
        evalCC cc (execMachProg ms (p1 ++ p2 ++ [.mCmpRR r0 r1])).flags =
          evalCC cc (cmpFlags (readPhysLoc ms lhsLoc) (readPhysLoc ms rhsLoc)) := by
      simp only [execMachProg_append, execMachProg, execMachInst]
      let ms1 := execMachProg ms (emitRegOrLoad lhsLoc regR10).1
      have hr0_1 : ms1.regs (emitRegOrLoad lhsLoc regR10).2 = readPhysLoc ms lhsLoc :=
        emitRegOrLoad_value ms lhsLoc regR10 hLAlloc
      have hr0Ne11 : (emitRegOrLoad lhsLoc regR10).2 ≠ regR11 := by
        cases lhsLoc with
        | gpr gl => exact fun h => hLNotR11 (by simp [emitRegOrLoad] at h; rw [h])
        | spill _ => exact h10ne11
        | immConst _ => exact h10ne11
        | unalloc => exact False.elim (hLAlloc rfl)
      have hr0_2 : (execMachProg ms1 (emitRegOrLoad rhsLoc regR11).1).regs (emitRegOrLoad lhsLoc regR10).2 =
          readPhysLoc ms lhsLoc :=
        (emitRegOrLoad_preserves_other_reg ms1 rhsLoc regR11 _ hr0Ne11).trans hr0_1
      have hRhsPres : readPhysLoc ms1 rhsLoc = readPhysLoc ms rhsLoc := by
        cases rhsLoc with
        | gpr gr =>
          have hGrNe10 : gr ≠ regR10 := fun h => hRNotR10 (by rw [h])
          exact emitRegOrLoad_preserves_other_reg ms lhsLoc regR10 gr hGrNe10
        | spill sp =>
          cases lhsLoc with
          | gpr _ => rfl
          | spill _ => rfl
          | immConst _ => rfl
          | unalloc => rfl
        | immConst _ => rfl
        | unalloc => rfl
      have hr1_2 : (execMachProg ms1 (emitRegOrLoad rhsLoc regR11).1).regs (emitRegOrLoad rhsLoc regR11).2 =
          readPhysLoc ms rhsLoc :=
        (emitRegOrLoad_value ms1 rhsLoc regR11 hRAlloc).trans hRhsPres
      rw [hr0_2, hr1_2]
    cases lhsLoc with
    | immConst v0 =>
      by_cases hv0 : v0 = 0#64
      · subst hv0
        cases hSw : swapCC cc with
        | some sw =>
          simp only [beq_self_eq_true, ↓reduceIte, execMachProg_append, execMachProg, execMachInst, readPhysLoc]
          rw [emitRegOrLoad_value ms rhsLoc regR10 hRAlloc]
          rw [← evalCC_cmpFlags_zero_eq_testSelf sw (readPhysLoc ms rhsLoc)]
          exact evalCC_cmpFlags_swap cc sw hSw 0#64 (readPhysLoc ms rhsLoc)
        | none =>
          cases rhsLoc with
          | immConst v1 =>
            simp only [execMachProg_append, execMachProg, execMachInst, emitRegOrLoad,
                       emitLoadLoc, writeMReg_same, readPhysLoc]
          | gpr _ => exact hCmpRR
          | spill _ => exact hCmpRR
          | unalloc => exact False.elim (hRAlloc rfl)
      · have hv0b : (v0 == 0#64) = false := beq_false_of_ne hv0
        cases rhsLoc with
        | immConst v1 =>
          cases hSw : swapCC cc with
          | some sw =>
            simp only [hv0b, Bool.false_eq_true, ↓reduceIte, execMachProg_append, execMachProg,
                       execMachInst, emitRegOrLoad, emitLoadLoc, writeMReg_same, readPhysLoc]
          | none =>
            simp only [execMachProg_append, execMachProg, execMachInst, emitRegOrLoad,
                       emitLoadLoc, writeMReg_same, readPhysLoc]
        | gpr gr =>
          cases hSw : swapCC cc with
          | some sw =>
            simp only [hv0b, Bool.false_eq_true, ↓reduceIte, execMachProg_append, execMachProg,
                       execMachInst, emitRegOrLoad, readPhysLoc]
            exact evalCC_cmpFlags_swap cc sw hSw v0 (ms.regs gr)
          | none =>
            exact hCmpRR
        | spill sr =>
          cases hSw : swapCC cc with
          | some sw =>
            simp only [hv0b, Bool.false_eq_true, ↓reduceIte, execMachProg_append, execMachProg,
                       execMachInst, emitRegOrLoad, emitLoadLoc, writeMReg_same, readPhysLoc]
            exact evalCC_cmpFlags_swap cc sw hSw v0 (ms.spills sr)
          | none =>
            exact hCmpRR
        | unalloc => exact False.elim (hRAlloc rfl)
    | gpr gl =>
      cases rhsLoc with
      | immConst v1 =>
        simp only [execMachProg_append, execMachProg, execMachInst, emitRegOrLoad, readPhysLoc]
      | gpr _ => exact hCmpRR
      | spill _ => exact hCmpRR
      | unalloc => exact False.elim (hRAlloc rfl)
    | spill sl =>
      cases rhsLoc with
      | immConst v1 =>
        simp only [execMachProg_append, execMachProg, execMachInst, emitRegOrLoad,
                   emitLoadLoc, writeMReg_same, readPhysLoc]
      | gpr _ => exact hCmpRR
      | spill _ => exact hCmpRR
      | unalloc => exact False.elim (hRAlloc rfl)
    | unalloc => exact False.elim (hLAlloc rfl)

/-- Exact Machine-Level Soundness of `ifconv_emit_cmp` (`testNonZero` unary fallback). -/
theorem emitCmpMach_unary_sound (ms : MachState) (lhsLoc : PhysLoc) (cc : CondCode)
    (hLAlloc : lhsLoc ≠ .unalloc) :
    let (prog, effCC) := emitCmpMach lhsLoc none cc
    evalCC effCC (execMachProg ms prog).flags =
      evalCC cc (testFlags (readPhysLoc ms lhsLoc) (readPhysLoc ms lhsLoc)) := by
  unfold emitCmpMach
  simp only [execMachProg_append, execMachProg, execMachInst]
  rw [emitRegOrLoad_value ms lhsLoc regR10 hLAlloc]

/-- Exact mirror of all 4 cases of `ifconv_emit_select1` in `x64_shrink_ifconv_helpers.zed`. -/
def emitSelect1Mach (cc : CondCode) (dstLoc thenLoc elseLoc : PhysLoc) : List MachInst :=
  match dstLoc with
  | .gpr rd =>
    if elseLoc == .gpr rd then
      let (p1, rs) := emitRegOrLoad thenLoc regRDX
      p1 ++ [.mCmov cc rd rs]
    else if thenLoc == .gpr rd then
      let (p1, rs) := emitRegOrLoad elseLoc regRDX
      p1 ++ [.mCmov (invertCC cc) rd rs]
    else
      let p1 := emitLoadLoc elseLoc rd
      let (p2, rs) := emitRegOrLoad thenLoc regRDX
      p1 ++ p2 ++ [.mCmov cc rd rs]
  | .spill sp =>
    let p1 := emitLoadLoc elseLoc regRAX
    let (p2, rs) := emitRegOrLoad thenLoc regRDX
    p1 ++ p2 ++ [.mCmov cc regRAX rs, .mStoreSpill sp regRAX]
  | _ => []

/-- Exact Machine-Level Soundness of `ifconv_emit_select1`. -/
theorem emitSelect1Mach_sound (ms : MachState) (cc : CondCode)
    (dstLoc thenLoc elseLoc : PhysLoc)
    (hDst : (∃ rd, dstLoc = .gpr rd ∧ rd ≠ regRDX) ∨ (∃ sp, dstLoc = .spill sp))
    (hThenAlloc : thenLoc ≠ .unalloc) (hElseAlloc : elseLoc ≠ .unalloc)
    (hThenNotRax : thenLoc ≠ .gpr regRAX) :
    readPhysLoc (execMachProg ms (emitSelect1Mach cc dstLoc thenLoc elseLoc)) dstLoc =
      cmovVal (evalCC cc ms.flags) (readPhysLoc ms elseLoc) (readPhysLoc ms thenLoc) := by
  have hRaxNeRdx : regRAX ≠ regRDX := by decide
  rcases hDst with ⟨rd, rfl, hRdNeRdx⟩ | ⟨sp, rfl⟩
  · unfold emitSelect1Mach
    by_cases hElseRd : elseLoc == .gpr rd
    · have hElseEq : elseLoc = .gpr rd := beq_iff_eq.mp hElseRd
      subst hElseEq
      simp only [hElseRd, ↓reduceIte, execMachProg_append, execMachProg, execMachInst]
      change writeMReg _ rd (cmovVal _ _ _) rd = cmovVal _ (ms.regs rd) (readPhysLoc ms thenLoc)
      rw [writeMReg_same, emitRegOrLoad_preserves_flags,
          emitRegOrLoad_preserves_other_reg ms thenLoc regRDX rd hRdNeRdx,
          emitRegOrLoad_value ms thenLoc regRDX hThenAlloc]
    · by_cases hThenRd : thenLoc == .gpr rd
      · have hThenEq : thenLoc = .gpr rd := beq_iff_eq.mp hThenRd
        subst hThenEq
        simp only [hElseRd, hThenRd, Bool.false_eq_true, ↓reduceIte, execMachProg_append,
                   execMachProg, execMachInst]
        change writeMReg _ rd (cmovVal _ _ _) rd = cmovVal _ (readPhysLoc ms elseLoc) (ms.regs rd)
        rw [writeMReg_same, emitRegOrLoad_preserves_flags,
            emitRegOrLoad_preserves_other_reg ms elseLoc regRDX rd hRdNeRdx,
            emitRegOrLoad_value ms elseLoc regRDX hElseAlloc, cmovVal_invertCC]
      · have hThenNeRd : thenLoc ≠ .gpr rd := fun h => hThenRd (beq_iff_eq.mpr h)
        simp only [hElseRd, hThenRd, Bool.false_eq_true, ↓reduceIte, execMachProg_append,
                   execMachProg, execMachInst]
        let ms1 := execMachProg ms (emitLoadLoc elseLoc rd)
        have hFlags1 : ms1.flags = ms.flags := emitLoadLoc_preserves_flags ms elseLoc rd
        have hRd1 : ms1.regs rd = readPhysLoc ms elseLoc := emitLoadLoc_loads_value ms elseLoc rd hElseAlloc
        have hThenPres : readPhysLoc ms1 thenLoc = readPhysLoc ms thenLoc := by
          cases thenLoc with
          | gpr gt =>
            have hGtNeRd : gt ≠ rd := fun h => hThenNeRd (by rw [h])
            exact emitLoadLoc_preserves_other_reg ms elseLoc rd gt hGtNeRd
          | spill s =>
            simp only [readPhysLoc, ms1, emitLoadLoc_preserves_spills]
          | immConst _ => rfl
          | unalloc => rfl
        change writeMReg _ rd (cmovVal _ _ _) rd = cmovVal _ (readPhysLoc ms elseLoc) (readPhysLoc ms thenLoc)
        rw [writeMReg_same, emitRegOrLoad_preserves_flags, hFlags1,
            emitRegOrLoad_preserves_other_reg ms1 thenLoc regRDX rd hRdNeRdx, hRd1,
            emitRegOrLoad_value ms1 thenLoc regRDX hThenAlloc, hThenPres]
  · simp only [emitSelect1Mach, execMachProg_append, execMachProg, execMachInst, writeMReg_same]
    let ms1 := execMachProg ms (emitLoadLoc elseLoc regRAX)
    have hFlags1 : ms1.flags = ms.flags := emitLoadLoc_preserves_flags ms elseLoc regRAX
    have hRax1 : ms1.regs regRAX = readPhysLoc ms elseLoc := emitLoadLoc_loads_value ms elseLoc regRAX hElseAlloc
    have hThenPres : readPhysLoc ms1 thenLoc = readPhysLoc ms thenLoc := by
      cases thenLoc with
      | gpr gt =>
        have hGtNeRax : gt ≠ regRAX := fun h => hThenNotRax (by rw [h])
        exact emitLoadLoc_preserves_other_reg ms elseLoc regRAX gt hGtNeRax
      | spill s =>
        simp only [readPhysLoc, ms1, emitLoadLoc_preserves_spills]
      | immConst _ => rfl
      | unalloc => rfl
    change writeSpill _ sp (cmovVal _ _ _) sp = cmovVal _ (readPhysLoc ms elseLoc) (readPhysLoc ms thenLoc)
    rw [writeSpill_same, emitRegOrLoad_preserves_flags, hFlags1,
        emitRegOrLoad_preserves_other_reg ms1 thenLoc regRDX regRAX hRaxNeRdx, hRax1,
        emitRegOrLoad_value ms1 thenLoc regRDX hThenAlloc, hThenPres]

def emitStoreLoc (dstLoc : PhysLoc) (src : MReg) : List MachInst :=
  match dstLoc with
  | .gpr rd   => if rd = src then [] else [.mMovRR rd src]
  | .spill sp => [.mStoreSpill sp src]
  | _         => []

def emitSelect2Mach (cc : CondCode) (dstX thenX elseX dstY thenY elseY : PhysLoc) : List MachInst :=
  let p1 := emitLoadLoc elseX regRAX
  let (p2, rtx) := emitRegOrLoad thenX regRDX
  let p3 := [.mCmov cc regRAX rtx]
  let p4 := emitLoadLoc elseY regRCX
  let (p5, rty) := emitRegOrLoad thenY regR10
  let p6 := [.mCmov cc regRCX rty]
  let p7 := emitStoreLoc dstX regRAX
  let p8 := emitStoreLoc dstY regRCX
  p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8

/-- Exact Machine-Level Soundness of 2-target parallel `cmovcc` lowering (`emitSelect2Mach`). -/
theorem emitSelect2Mach_parallel_sound (ms : MachState) (cc : CondCode)
    (dstX thenX elseX dstY thenY elseY : PhysLoc)
    (hDistinct : dstX ≠ dstY)
    (hDstXAlloc : (∃ r, dstX = .gpr r) ∨ (∃ s, dstX = .spill s))
    (hDstYAlloc : (∃ r, dstY = .gpr r) ∨ (∃ s, dstY = .spill s))
    (hNoScratch : ∀ loc ∈ [dstX, thenX, elseX, dstY, thenY, elseY],
      loc ≠ .unalloc ∧ loc ≠ .gpr regRAX ∧ loc ≠ .gpr regRCX ∧
      loc ≠ .gpr regRDX ∧ loc ≠ .gpr regR10) :
    let ms' := execMachProg ms (emitSelect2Mach cc dstX thenX elseX dstY thenY elseY)
    readPhysLoc ms' dstX = cmovVal (evalCC cc ms.flags) (readPhysLoc ms elseX) (readPhysLoc ms thenX) ∧
    readPhysLoc ms' dstY = cmovVal (evalCC cc ms.flags) (readPhysLoc ms elseY) (readPhysLoc ms thenY) := by
  have hScr : ∀ loc ∈ [dstX, thenX, elseX, dstY, thenY, elseY],
      loc ≠ .unalloc ∧ loc ≠ .gpr regRAX ∧ loc ≠ .gpr regRCX ∧
      loc ≠ .gpr regRDX ∧ loc ≠ .gpr regR10 := hNoScratch
  have hDX := hScr dstX (by simp)
  have hTX := hScr thenX (by simp)
  have hEX := hScr elseX (by simp)
  have hDY := hScr dstY (by simp)
  have hTY := hScr thenY (by simp)
  have hEY := hScr elseY (by simp)
  have hRaxRdx : regRAX ≠ regRDX := by decide
  have hRaxRcx : regRAX ≠ regRCX := by decide
  have hRaxR10 : regRAX ≠ regR10 := by decide
  have hRcxR10 : regRCX ≠ regR10 := by decide
  have hPresLoad : ∀ (st : MachState) (src loc : PhysLoc) (s : MReg),
      loc ≠ .gpr s → readPhysLoc (execMachProg st (emitLoadLoc src s)) loc = readPhysLoc st loc := by
    intro st src loc s hNe
    cases loc with
    | gpr g =>
      have hg : g ≠ s := fun h => hNe (by rw [h])
      exact emitLoadLoc_preserves_other_reg st src s g hg
    | spill sp => simp [readPhysLoc, emitLoadLoc_preserves_spills]
    | immConst _ => rfl
    | unalloc => rfl
  have hPresRegOrLoad : ∀ (st : MachState) (src loc : PhysLoc) (s : MReg),
      loc ≠ .gpr s → readPhysLoc (execMachProg st (emitRegOrLoad src s).1) loc = readPhysLoc st loc := by
    intro st src loc s hNe
    cases src with
    | gpr _ => rfl
    | spill sp => exact hPresLoad st (.spill sp) loc s hNe
    | immConst w => exact hPresLoad st (.immConst w) loc s hNe
    | unalloc => rfl
  have hPresCmov : ∀ (st : MachState) (c : CondCode) (d s : MReg) (loc : PhysLoc),
      loc ≠ .gpr d → readPhysLoc (execMachInst st (.mCmov c d s)) loc = readPhysLoc st loc := by
    intro st c d s loc hNe
    cases loc with
    | gpr g =>
      have hg : g ≠ d := fun h => hNe (by rw [h])
      simp [readPhysLoc, execMachInst, hg]
    | spill _ => rfl
    | immConst _ => rfl
    | unalloc => rfl
  unfold emitSelect2Mach
  simp only [execMachProg_append]
  let ms1 := execMachProg ms (emitLoadLoc elseX regRAX)
  let ms2 := execMachProg ms1 (emitRegOrLoad thenX regRDX).1
  let ms3 := execMachProg ms2 [.mCmov cc regRAX (emitRegOrLoad thenX regRDX).2]
  let ms4 := execMachProg ms3 (emitLoadLoc elseY regRCX)
  let ms5 := execMachProg ms4 (emitRegOrLoad thenY regR10).1
  let ms6 := execMachProg ms5 [.mCmov cc regRCX (emitRegOrLoad thenY regR10).2]
  let ms7 := execMachProg ms6 (emitStoreLoc dstX regRAX)
  let ms8 := execMachProg ms7 (emitStoreLoc dstY regRCX)
  have hf1 : ms1.flags = ms.flags := emitLoadLoc_preserves_flags ms elseX regRAX
  have hf2 : ms2.flags = ms.flags := (emitRegOrLoad_preserves_flags ms1 thenX regRDX).trans hf1
  have hf3 : ms3.flags = ms.flags := hf2
  have hf4 : ms4.flags = ms.flags := (emitLoadLoc_preserves_flags ms3 elseY regRCX).trans hf3
  have hf5 : ms5.flags = ms.flags := (emitRegOrLoad_preserves_flags ms4 thenY regR10).trans hf4
  have hRax1 : ms1.regs regRAX = readPhysLoc ms elseX := emitLoadLoc_loads_value ms elseX regRAX hEX.1
  have hRax2 : ms2.regs regRAX = readPhysLoc ms elseX :=
    (emitRegOrLoad_preserves_other_reg ms1 thenX regRDX regRAX hRaxRdx).trans hRax1
  have hTxVal : ms2.regs (emitRegOrLoad thenX regRDX).2 = readPhysLoc ms thenX := by
    rw [emitRegOrLoad_value ms1 thenX regRDX hTX.1]
    exact hPresLoad ms elseX thenX regRAX hTX.2.1
  have hRax3 : ms3.regs regRAX = cmovVal (evalCC cc ms.flags) (readPhysLoc ms elseX) (readPhysLoc ms thenX) := by
    simp only [ms3, execMachProg, execMachInst, writeMReg_same, hf2, hRax2, hTxVal]
  have hRax4 : ms4.regs regRAX = ms3.regs regRAX := emitLoadLoc_preserves_other_reg ms3 elseY regRCX regRAX hRaxRcx
  have hRax5 : ms5.regs regRAX = ms3.regs regRAX :=
    (emitRegOrLoad_preserves_other_reg ms4 thenY regR10 regRAX hRaxR10).trans hRax4
  have hRax6 : ms6.regs regRAX = ms3.regs regRAX := by
    simp only [ms6, execMachProg, execMachInst, writeMReg_ne _ _ _ _ hRaxRcx, hRax5]
  have hEy3 : readPhysLoc ms3 elseY = readPhysLoc ms elseY := by
    calc readPhysLoc ms3 elseY
        = readPhysLoc ms2 elseY := hPresCmov ms2 cc regRAX _ elseY hEY.2.1
      _ = readPhysLoc ms1 elseY := hPresRegOrLoad ms1 thenX elseY regRDX hEY.2.2.2.1
      _ = readPhysLoc ms elseY  := hPresLoad ms elseX elseY regRAX hEY.2.1
  have hTy4 : readPhysLoc ms4 thenY = readPhysLoc ms thenY := by
    calc readPhysLoc ms4 thenY
        = readPhysLoc ms3 thenY := hPresLoad ms3 elseY thenY regRCX hTY.2.2.1
      _ = readPhysLoc ms2 thenY := hPresCmov ms2 cc regRAX _ thenY hTY.2.1
      _ = readPhysLoc ms1 thenY := hPresRegOrLoad ms1 thenX thenY regRDX hTY.2.2.2.1
      _ = readPhysLoc ms thenY  := hPresLoad ms elseX thenY regRAX hTY.2.1
  have hRcx4 : ms4.regs regRCX = readPhysLoc ms elseY :=
    (emitLoadLoc_loads_value ms3 elseY regRCX hEY.1).trans hEy3
  have hRcx5 : ms5.regs regRCX = readPhysLoc ms elseY :=
    (emitRegOrLoad_preserves_other_reg ms4 thenY regR10 regRCX hRcxR10).trans hRcx4
  have hTyVal : ms5.regs (emitRegOrLoad thenY regR10).2 = readPhysLoc ms thenY :=
    (emitRegOrLoad_value ms4 thenY regR10 hTY.1).trans hTy4
  have hRcx6 : ms6.regs regRCX = cmovVal (evalCC cc ms.flags) (readPhysLoc ms elseY) (readPhysLoc ms thenY) := by
    simp only [ms6, execMachProg, execMachInst, writeMReg_same, hf5, hRcx5, hTyVal]
  have hRcx7 : ms7.regs regRCX = ms6.regs regRCX := by
    rcases hDstXAlloc with ⟨rx, hrx⟩ | ⟨sx, hsx⟩
    · have hRxNeRcx : rx ≠ regRCX := fun h => hDX.2.2.1 (by rw [hrx, h])
      have hRxNeRax : rx ≠ regRAX := fun h => hDX.2.1 (by rw [hrx, h])
      simp [ms7, emitStoreLoc, hrx, hRxNeRax, execMachProg, execMachInst, writeMReg_ne _ _ _ _ (Ne.symm hRxNeRcx)]
    · simp [ms7, emitStoreLoc, hsx, execMachProg, execMachInst]
  have hDstX7 : readPhysLoc ms7 dstX = ms6.regs regRAX := by
    rcases hDstXAlloc with ⟨rx, hrx⟩ | ⟨sx, hsx⟩
    · have hRxNeRax : rx ≠ regRAX := fun h => hDX.2.1 (by rw [hrx, h])
      simp [ms7, emitStoreLoc, hrx, hRxNeRax, execMachProg, execMachInst, readPhysLoc]
    · simp [ms7, emitStoreLoc, hsx, execMachProg, execMachInst, readPhysLoc]
  constructor
  · have hPresX : readPhysLoc ms8 dstX = readPhysLoc ms7 dstX := by
      rcases hDstYAlloc with ⟨ry, hry⟩ | ⟨sy, hsy⟩
      · have hRyNeRcx : ry ≠ regRCX := fun h => hDY.2.2.1 (by rw [hry, h])
        simp only [ms8, emitStoreLoc, hry, hRyNeRcx, ↓reduceIte, execMachProg, execMachInst]
        rcases hDstXAlloc with ⟨rx, hrx⟩ | ⟨sx, hsx⟩
        · have hRxNeRy : rx ≠ ry := fun h => hDistinct (by rw [hrx, hry, h])
          simp [hrx, readPhysLoc, writeMReg_ne _ _ _ _ hRxNeRy]
        · simp [hsx, readPhysLoc]
      · simp only [ms8, emitStoreLoc, hsy, execMachProg, execMachInst]
        rcases hDstXAlloc with ⟨rx, hrx⟩ | ⟨sx, hsx⟩
        · simp [hrx, readPhysLoc]
        · have hSxNeSy : sx ≠ sy := fun h => hDistinct (by rw [hsx, hsy, h])
          simp [hsx, readPhysLoc, writeSpill_ne _ _ _ _ hSxNeSy]
    rw [hPresX, hDstX7, hRax6, hRax3]
  · have hDstY8 : readPhysLoc ms8 dstY = ms7.regs regRCX := by
      rcases hDstYAlloc with ⟨ry, hry⟩ | ⟨sy, hsy⟩
      · have hRyNeRcx : ry ≠ regRCX := fun h => hDY.2.2.1 (by rw [hry, h])
        simp [ms8, emitStoreLoc, hry, hRyNeRcx, execMachProg, execMachInst, readPhysLoc]
      · simp [ms8, emitStoreLoc, hsy, execMachProg, execMachInst, readPhysLoc]
    rw [hDstY8, hRcx7, hRcx6]

/-! ============================================================================
    Part 5: `@cryptosafe` Constant-Time (DOIT / ARMv8.4-DIT) Microarchitectural
            Leakage-Trace Security Preservation & Constant Step-Count Invariance
    ============================================================================ -/

/-- Security classification lattice for `@cryptosafe` functions (`#public` vs. `#secret`). -/
inductive SecLevel where
  | pub    : SecLevel
  | secret : SecLevel
  deriving DecidableEq, Repr

/-- Join in the 2-point security lattice (`pub ⊔ pub = pub`, otherwise `secret`). -/
def SecLevel.join : SecLevel → SecLevel → SecLevel
  | .pub, .pub => .pub
  | _,    _    => .secret

/-- Static security taint map (`vreg_sec` in `x64_full/if_convert.zed` & `arm64_full/if_convert.zed`). -/
abbrev SecMap := VReg → SecLevel

/-- Microarchitectural side-channel observation events emitted during execution under
    Intel DOIT (Data Operand Independent Timing) / ARMv8.4-DIT:
    - `obsBranch b` : conditional branch direction (`taken` / `not-taken`) — leaks via BTB/PHT!
    - `obsMemAddr a` : memory load/store address — leaks via L1D cache line!
    - `obsShiftAmt k` : shift count operand — variable-time on non-DOIT / forbidden on `#secret`!
    - `obsDivOperands x y` : hardware divider operands — variable-latency on x86-64/ARM64!
    - `obsCall fid` : control-flow call target!
    - `obsTrap k` : observable fault/trap!
    - `obsConstTimeAlu` : constant-time pure ALU / `cmp` / `test` / `cmovcc` / `csel` step
      (data-independent timing under DOIT / DIT). -/
inductive ObsEvent where
  | obsBranch      (taken : Bool) : ObsEvent
  | obsMemAddr     (addr : Addr)  : ObsEvent
  | obsShiftAmt    (amt : Word)   : ObsEvent
  | obsDivOperands (x y : Word)   : ObsEvent
  | obsCall        (fid : Nat)    : ObsEvent
  | obsTrap        (k : TrapKind) : ObsEvent
  | obsConstTimeAlu               : ObsEvent
  deriving DecidableEq, Repr

/-- Sequence of microarchitectural side-channel observations. -/
abbrev LeakageTrace := List ObsEvent

/-- Low-equivalence of two IR states with respect to `sec`:
    all `#public` SSA registers, linear memory, and call effects agree identically,
    while `#secret` SSA registers may hold arbitrary distinct 64-bit values. -/
def LowEquiv (sec : SecMap) (s1 s2 : IrState) : Prop :=
  s1.mem = s2.mem ∧
  s1.effects = s2.effects ∧
  (∀ v, sec v = .pub → s1.env v = s2.env v)

theorem LowEquiv.refl (sec : SecMap) (s : IrState) : LowEquiv sec s s :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem LowEquiv.symm {sec : SecMap} {s1 s2 : IrState} (h : LowEquiv sec s1 s2) :
    LowEquiv sec s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, fun v hv => (h.2.2 v hv).symm⟩

theorem LowEquiv.trans {sec : SecMap} {s1 s2 s3 : IrState}
    (h12 : LowEquiv sec s1 s2) (h23 : LowEquiv sec s2 s3) :
    LowEquiv sec s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, fun v hv => (h12.2.2 v hv).trans (h23.2.2 v hv)⟩

/-- Exact microarchitectural leakage emitted by one Low-ZIR instruction. -/
def instLeakage (s : IrState) (inst : IrInst) : LeakageTrace :=
  match inst.op with
  | .constI64 _       => [.obsConstTimeAlu]
  | .add a0 a1 chk    =>
    if chk && addOverflow64 (s.env a0) (s.env a1) then [.obsTrap .signedOverflow]
    else [.obsConstTimeAlu]
  | .sub a0 a1 chk    =>
    if chk && subOverflow64 (s.env a0) (s.env a1) then [.obsTrap .signedOverflow]
    else [.obsConstTimeAlu]
  | .mul a0 a1 chk    =>
    if chk && mulOverflow64 (s.env a0) (s.env a1) then [.obsTrap .signedOverflow]
    else [.obsConstTimeAlu]
  | .and_ _ _         => [.obsConstTimeAlu]
  | .or_ _ _          => [.obsConstTimeAlu]
  | .xor_ _ _         => [.obsConstTimeAlu]
  | .shl _ a1         => [.obsShiftAmt (s.env a1 &&& 63#64)]
  | .sar _ a1         => [.obsShiftAmt (s.env a1 &&& 63#64)]
  | .shr _ a1         => [.obsShiftAmt (s.env a1 &&& 63#64)]
  | .neg _            => [.obsConstTimeAlu]
  | .cmp _ _ _ chk    => if chk then [.obsTrap .signedOverflow] else [.obsConstTimeAlu]
  | .select _ _ _     => [.obsConstTimeAlu]
  | .sdiv a0 a1       => [.obsDivOperands (s.env a0) (s.env a1)]
  | .udiv a0 a1       => [.obsDivOperands (s.env a0) (s.env a1)]
  | .loadI64 addr     => [.obsMemAddr (s.env addr)]
  | .storeI64 addr _  => [.obsMemAddr (s.env addr)]
  | .call fid _       => [.obsCall fid]
  | .trap             => [.obsTrap .explicitTrap]

/-- Sequential microarchitectural leakage trace of an arm slice. -/
def armLeakage (s : IrState) : List IrInst → LeakageTrace
  | [] => []
  | i :: rest =>
    instLeakage s i ++
    match evalIrInst s i with
    | .ok s'     => armLeakage s' rest
    | .trapped _ => []

/-- Microarchitectural leakage trace of the source branching CFG diamond:
    explicitly leaks `obsBranch (evalSiteCond s.env site)` followed by only the taken arm! -/
def diamondCFGLeakage (s : IrState) (site : DiamondSite) : LeakageTrace :=
  let c := evalSiteCond s.env site
  .obsBranch c ::
    if c then
      armLeakage s site.thenArm
    else
      let armE := if site.hasElse then site.elseArm else []
      armLeakage s armE

/-- Microarchitectural leakage trace of the lowered branchless `cmov`/`csel` region:
    executes `thenArm`, then `elseArm` (if present), then constant-time `cmp` + `cmov`/`csel`
    with ZERO conditional branches! -/
def branchlessIfConvLeakage (s : IrState) (site : DiamondSite) : LeakageTrace :=
  let t1 := armLeakage s site.thenArm
  match evalArm s site.thenArm with
  | .trapped _ => t1
  | .ok s1 =>
    let armE := if site.hasElse then site.elseArm else []
    let t2 := armLeakage s1 armE
    match evalArm s1 armE with
    | .trapped _ => t1 ++ t2
    | .ok _ =>
      let selectSteps := match site.phi with
        | .oneTarget _ _ _        => [.obsConstTimeAlu, .obsConstTimeAlu]
        | .twoTarget _ _ _ _ _ _  => [.obsConstTimeAlu, .obsConstTimeAlu, .obsConstTimeAlu]
      t1 ++ t2 ++ selectSteps

/-- Exact instruction step count of the lowered branchless region. -/
def branchlessStepCount (site : DiamondSite) : Nat :=
  let elseLen := if site.hasElse then site.elseArm.length else 0
  let selLen := match site.phi with
    | .oneTarget _ _ _       => 2
    | .twoTarget _ _ _ _ _ _ => 3
  site.thenArm.length + elseLen + selLen

/-- DOIT / ARMv8.4-DIT `@cryptosafe` check for a single instruction, mirroring
    `doit_ok` in `zed/backend/x64_full/if_convert.zed` and `dit_ok` in
    `zed/backend/arm64_full/if_convert.zed`:
    1. Instruction must be pure & trap-free (`instIsPureTrapFree`).
    2. If `inst.op` is a shift (`shl`, `sar`, `shr`), its shift-amount operand `a1` MUST be `#pub`. -/
def instCryptoSafe (sec : SecMap) (inst : IrInst) : Bool :=
  instIsPureTrapFree inst &&
  match inst.op.shiftAmt with
  | some a1 => decide (sec a1 = .pub)
  | none    => true

/-- Taint-flow soundness invariant for an instruction under static security typing `sec`:
    if `dst` is typed `#pub`, every read operand of `inst.op` must also be `#pub`. -/
def instTaintOk (sec : SecMap) (inst : IrInst) : Bool :=
  match sec inst.dst with
  | .secret => true
  | .pub    => inst.op.reads.all (fun r => decide (sec r = .pub))

/-- `@cryptosafe` + taint-soundness check for an arm slice. -/
def armCryptoSafe (sec : SecMap) (arm : List IrInst) : Bool :=
  armIsPureTrapFree arm &&
  arm.all (fun i => instCryptoSafe sec i && instTaintOk sec i)

/-- Full `@cryptosafe` admissibility predicate for a branchless if-conversion site. -/
def siteCryptoSafe (sec : SecMap) (site : DiamondSite) : Bool :=
  siteSsaSafe site &&
  armCryptoSafe sec site.thenArm &&
  (!site.hasElse || armCryptoSafe sec site.elseArm)

/-- Formal Constant-Time Security definition (non-interference on microarchitectural leakage traces):
    any two `LowEquiv` initial states produce bit-identical `LeakageTrace`s. -/
def ConstantTime (sec : SecMap) (traceFn : IrState → LeakageTrace) : Prop :=
  ∀ s1 s2, LowEquiv sec s1 s2 → traceFn s1 = traceFn s2

/-! ### Constant-Time Preservation & Step-Count Invariance Proofs -/

theorem evalIrInst_preserves_lowEquiv (sec : SecMap) (s1 s2 : IrState) (inst : IrInst)
    (hLow : LowEquiv sec s1 s2)
    (hPure : opIsPureTrapFree inst.op = true)
    (hTaint : instTaintOk sec inst = true) :
    LowEquiv sec
      { s1 with env := updateEnv s1.env inst.dst (evalPureOp s1.env inst.op) }
      { s2 with env := updateEnv s2.env inst.dst (evalPureOp s2.env inst.op) } := by
  have _ := hPure
  refine ⟨hLow.1, hLow.2.1, ?_⟩
  intro v hv
  by_cases hEq : v = inst.dst
  · subst hEq
    simp only [updateEnv_same]
    simp only [instTaintOk, hv, List.all_eq_true, decide_eq_true_eq] at hTaint
    exact evalPureOp_agree_on_reads s1.env s2.env inst.op (fun r hr => hLow.2.2 r (hTaint r hr))
  · simp only [updateEnv_ne _ _ _ _ hEq]
    exact hLow.2.2 v hv

theorem instLeakage_constant_time (sec : SecMap) (s1 s2 : IrState) (inst : IrInst)
    (hLow : LowEquiv sec s1 s2)
    (hCs : instCryptoSafe sec inst = true) :
    instLeakage s1 inst = instLeakage s2 inst := by
  simp only [instCryptoSafe, instIsPureTrapFree, Bool.and_eq_true] at hCs
  cases hOp : inst.op with
  | constI64 _ => simp [instLeakage, hOp]
  | add a0 a1 chk =>
    simp [hOp, opIsPureTrapFree] at hCs
    simp [instLeakage, hOp, hCs.1.1]
  | sub a0 a1 chk =>
    simp [hOp, opIsPureTrapFree] at hCs
    simp [instLeakage, hOp, hCs.1.1]
  | mul a0 a1 chk =>
    simp [hOp, opIsPureTrapFree] at hCs
    simp [instLeakage, hOp, hCs.1.1]
  | and_ _ _ => simp [instLeakage, hOp]
  | or_ _ _  => simp [instLeakage, hOp]
  | xor_ _ _ => simp [instLeakage, hOp]
  | shl a0 a1 =>
    simp only [hOp, IrOp.shiftAmt, decide_eq_true_eq] at hCs
    simp only [instLeakage, hOp, hLow.2.2 a1 hCs.2]
  | sar a0 a1 =>
    simp only [hOp, IrOp.shiftAmt, decide_eq_true_eq] at hCs
    simp only [instLeakage, hOp, hLow.2.2 a1 hCs.2]
  | shr a0 a1 =>
    simp only [hOp, IrOp.shiftAmt, decide_eq_true_eq] at hCs
    simp only [instLeakage, hOp, hLow.2.2 a1 hCs.2]
  | neg _ => simp [instLeakage, hOp]
  | cmp a0 a1 cc chk =>
    simp [hOp, opIsPureTrapFree] at hCs
    simp [instLeakage, hOp, hCs.1.1]
  | select _ _ _ => simp [instLeakage, hOp]
  | sdiv _ _ => simp [hOp, opIsPureTrapFree] at hCs
  | udiv _ _ => simp [hOp, opIsPureTrapFree] at hCs
  | loadI64 _ => simp [hOp, opIsPureTrapFree] at hCs
  | storeI64 _ _ => simp [hOp, opIsPureTrapFree] at hCs
  | call _ _ => simp [hOp, opIsPureTrapFree] at hCs
  | trap => simp [hOp, opIsPureTrapFree] at hCs

theorem armLeakage_and_lowEquiv_preserved (sec : SecMap) (arm : List IrInst)
    (hCs : arm.all (fun i => instCryptoSafe sec i && instTaintOk sec i) = true) :
    ∀ s1 s2, LowEquiv sec s1 s2 →
      armLeakage s1 arm = armLeakage s2 arm ∧
      LowEquiv sec
        { s1 with env := evalPureArmEnv s1.env arm }
        { s2 with env := evalPureArmEnv s2.env arm } := by
  induction arm with
  | nil =>
    intro s1 s2 hLow
    exact ⟨rfl, hLow⟩
  | cons i rest ih =>
    intro s1 s2 hLow
    simp only [List.all_cons, Bool.and_eq_true] at hCs
    have hInstCs : instCryptoSafe sec i = true := hCs.1.1
    have hInstTaint : instTaintOk sec i = true := hCs.1.2
    have hOpPure : opIsPureTrapFree i.op = true := by
      simp only [instCryptoSafe, instIsPureTrapFree, Bool.and_eq_true] at hInstCs
      exact hInstCs.1.1
    have hLk1 : instLeakage s1 i = instLeakage s2 i :=
      instLeakage_constant_time sec s1 s2 i hLow hInstCs
    have hEval1 : evalIrInst s1 i = .ok { s1 with env := updateEnv s1.env i.dst (evalPureOp s1.env i.op) } :=
      evalIrInst_pure_ok s1 i hOpPure
    have hEval2 : evalIrInst s2 i = .ok { s2 with env := updateEnv s2.env i.dst (evalPureOp s2.env i.op) } :=
      evalIrInst_pure_ok s2 i hOpPure
    have hLow' := evalIrInst_preserves_lowEquiv sec s1 s2 i hLow hOpPure hInstTaint
    have hRec := ih hCs.2 _ _ hLow'
    constructor
    · simp only [armLeakage, hEval1, hEval2, hLk1, hRec.1]
    · exact hRec.2

/-- Master `@cryptosafe` Constant-Time Preservation Theorem:
    for ANY `site` passing `siteCryptoSafe sec site = true` — even when the branch condition
    `site.cmp` depends on `#secret` operands — the lowered branchless `cmov`/`csel` execution
    is strictly `ConstantTime sec` (produces bit-identical microarchitectural leakage traces
    across all `LowEquiv` inputs, with ZERO secret-dependent branches, memory accesses, or shifts). -/
theorem ifConvert_cryptosafe_constant_time (sec : SecMap) (site : DiamondSite)
    (hCs : siteCryptoSafe sec site = true) :
    ConstantTime sec (fun s => branchlessIfConvLeakage s site) := by
  intro s1 s2 hLow
  simp only [siteCryptoSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hCs
  have hThenCs : site.thenArm.all (fun i => instCryptoSafe sec i && instTaintOk sec i) = true := by
    have ht := hCs.1.2
    simp only [armCryptoSafe, Bool.and_eq_true] at ht
    exact ht.2
  have hThenPure : site.thenArm.all instIsPureTrapFree = true := by
    have ht := hCs.1.2
    simp only [armCryptoSafe, armIsPureTrapFree, Bool.and_eq_true] at ht
    exact ht.1.2
  have hElseCs : (if site.hasElse then site.elseArm else []).all
      (fun i => instCryptoSafe sec i && instTaintOk sec i) = true := by
    cases hHE : site.hasElse with
    | false => rfl
    | true =>
      have he := hCs.2
      simp only [hHE, Bool.true_eq_false, false_or, armCryptoSafe, Bool.and_eq_true] at he
      exact he.2
  have hElsePure : (if site.hasElse then site.elseArm else []).all instIsPureTrapFree = true := by
    cases hHE : site.hasElse with
    | false => rfl
    | true =>
      have he := hCs.2
      simp only [hHE, Bool.true_eq_false, false_or, armCryptoSafe, armIsPureTrapFree, Bool.and_eq_true] at he
      exact he.1.2
  have hT := armLeakage_and_lowEquiv_preserved sec site.thenArm hThenCs s1 s2 hLow
  have hEvalT1 := evalArm_pure_ok s1 site.thenArm hThenPure
  have hEvalT2 := evalArm_pure_ok s2 site.thenArm hThenPure
  let armE := if site.hasElse then site.elseArm else []
  have hE := armLeakage_and_lowEquiv_preserved sec armE hElseCs _ _ hT.2
  have hEvalE1 := evalArm_pure_ok { s1 with env := evalPureArmEnv s1.env site.thenArm } armE hElsePure
  have hEvalE2 := evalArm_pure_ok { s2 with env := evalPureArmEnv s2.env site.thenArm } armE hElsePure
  unfold branchlessIfConvLeakage
  simp only [hEvalT1, hEvalT2]
  simp only [armE] at hEvalE1 hEvalE2 hE
  rw [hEvalE1, hEvalE2, hT.1, hE.1]

/-- Exact Constant Step-Count Invariance Theorem:
    the length of `branchlessIfConvLeakage s site` equals `branchlessStepCount site`,
    strictly independent of all register values (public or secret) and branch condition outcome. -/
theorem armLeakage_pure_length (s : IrState) (arm : List IrInst)
    (hPure : arm.all instIsPureTrapFree = true) :
    (armLeakage s arm).length = arm.length := by
  induction arm generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, instIsPureTrapFree] at hPure
    have hEval := evalIrInst_pure_ok s i hPure.1.1
    have hLen1 : (instLeakage s i).length = 1 := by
      have hOpPure : opIsPureTrapFree i.op = true := hPure.1.1
      cases hOp : i.op <;> simp [hOp, opIsPureTrapFree] at hOpPure
      all_goals simp [instLeakage, hOp, hOpPure]
    simp only [armLeakage, hEval, List.length_append, hLen1, List.length_cons]
    rw [ih _ hPure.2]
    omega

theorem ifConvert_constant_step_count (s : IrState) (site : DiamondSite)
    (hSafe : siteSsaSafe site = true) :
    (branchlessIfConvLeakage s site).length = branchlessStepCount site := by
  simp only [siteSsaSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hSafe
  have hThenPure : site.thenArm.all instIsPureTrapFree = true := by
    have ht := hSafe.1.1.1.1.1.1.1
    simp only [armIsPureTrapFree, Bool.and_eq_true] at ht
    exact ht.2
  have hElsePure : (if site.hasElse then site.elseArm else []).all instIsPureTrapFree = true := by
    cases hHE : site.hasElse with
    | false => rfl
    | true =>
      have he := hSafe.1.1.1.1.1.1.2
      simp only [hHE, Bool.true_eq_false, false_or, armIsPureTrapFree, Bool.and_eq_true] at he
      exact he.2
  have hEvalT := evalArm_pure_ok s site.thenArm hThenPure
  let armE := if site.hasElse then site.elseArm else []
  have hEvalE := evalArm_pure_ok { s with env := evalPureArmEnv s.env site.thenArm } armE hElsePure
  unfold branchlessIfConvLeakage branchlessStepCount
  simp only [hEvalT]
  simp only [armE] at hEvalE
  rw [hEvalE]
  have hLenT := armLeakage_pure_length s site.thenArm hThenPure
  have hLenE := armLeakage_pure_length { s with env := evalPureArmEnv s.env site.thenArm }
                  (if site.hasElse then site.elseArm else []) hElsePure
  have hArmELen : (if site.hasElse then site.elseArm else []).length =
      if site.hasElse then site.elseArm.length else 0 := by
    cases site.hasElse <;> rfl
  cases site.phi with
  | oneTarget _ _ _ =>
    simp only [List.length_append, hLenT, hLenE, hArmELen, List.length_cons, List.length_nil]
  | twoTarget _ _ _ _ _ _ =>
    simp only [List.length_append, hLenT, hLenE, hArmELen, List.length_cons, List.length_nil]

/-! ============================================================================
    Part 6: Master End-to-End Composition Theorem
    ============================================================================ -/

/-- Master End-to-End Branchless If-Conversion Soundness Theorem:
    Combines:
    1. Exact Value Equivalence, Memory Preservation, & Effect Preservation (`ifConvert_value_equiv_sound`)
    2. Trap-Freedom / Totality of both Source & Lowered Execution
    3. `@cryptosafe` Constant-Time Microarchitectural Leakage-Trace Security (`ifConvert_cryptosafe_constant_time`)
    4. Exact Constant Step-Count Invariance (`ifConvert_constant_step_count`) -/
theorem if_convert_branchless_cmov_sound (sec : SecMap) (site : DiamondSite)
    (hCs : siteCryptoSafe sec site = true) :
    (∀ s : IrState,
      ∃ sCfg sBr,
        evalDiamondCFG s site = .ok sCfg ∧
        evalBranchlessIfConv s site = .ok sBr ∧
        IrStateEqOn (siteLiveMask site) sBr sCfg ∧
        (branchlessIfConvLeakage s site).length = branchlessStepCount site) ∧
    ConstantTime sec (fun s => branchlessIfConvLeakage s site) := by
  have hSafe : siteSsaSafe site = true := by
    simp only [siteCryptoSafe, Bool.and_eq_true] at hCs
    exact hCs.1.1
  constructor
  · intro s
    rcases ifConvert_value_equiv_sound s site hSafe with ⟨sCfg, sBr, hCfg, hBr, hEq⟩
    exact ⟨sCfg, sBr, hCfg, hBr, hEq, ifConvert_constant_step_count s site hSafe⟩
  · exact ifConvert_cryptosafe_constant_time sec site hCs

/-! ============================================================================
    Part 7: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Guard & Side-Condition
    ============================================================================ -/

/-- Helper default all-unmapped memory for counterexamples. -/
def emptyMem : Memory :=
  { readable := fun _ => false
  , writable := fun _ => false
  , read     := fun _ => 0#64 }

/-- Helper all-writable/readable zeroed memory for counterexamples. -/
def rwZeroMem : Memory :=
  { readable := fun _ => true
  , writable := fun _ => true
  , read     := fun _ => 0#64 }

/-- Helper initial state constructor. -/
def mkState (env : VEnv) (mem : Memory) : IrState :=
  { env := env, mem := mem, effects := [] }

/-- Negative Control 1 (`sdiv` Trap Speculation):
    If an arm contains `sdiv` and the pure-arm guard is bypassed, speculating `thenArm`
    when the branch condition is `false` (divisor = `0`) introduces a spurious `divByZero` trap
    even though the source CFG succeeds cleanly! -/
theorem neg_ctrl_speculating_sdiv_by_zero_traps :
    ∃ (s : IrState) (site : DiamondSite),
      siteSsaSafe site = false ∧
      (∃ sCfg, evalDiamondCFG s site = .ok sCfg) ∧
      evalBranchlessIfConv s site = .trapped .divByZero := by
  -- v0 = 10 (dividend), v1 = 0 (divisor), cond: v1 != 0 (false!)
  -- thenArm: v2 = sdiv v0, v1 (traps if speculated!)
  -- elseArm: v3 = const 42
  let env : VEnv := fun v =>
    if v = 0 then 10#64
    else if v = 1 then 0#64
    else 0#64
  let s := mkState env emptyMem
  let site : DiamondSite :=
    { cmp        := .testNonZero 1
    , thenArm    := [{ dst := 2, op := .sdiv 0 1, ty := .i64 }]
    , elseArm    := [{ dst := 3, op := .constI64 42#64, ty := .i64 }]
    , hasElse    := true
    , phi        := .oneTarget 4 2 3
    , invertCond := false }
  refine ⟨s, site, ?_, ?_, ?_⟩
  · decide
  · refine ⟨{ s with env := site.phi.applyElse (evalPureArmEnv s.env site.elseArm) }, ?_⟩
    simp [evalDiamondCFG, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          evalPureArmEnv, evalPureOp, s, site, env, mkState]
  · simp [evalBranchlessIfConv, evalArm, evalIrInst, s, site, env, mkState]

/-- Negative Control 2 (`loadI64` Memory-Fault Speculation):
    If an arm contains `loadI64` and the pure-arm guard is bypassed, speculating a null-pointer
    dereference when the guard `ptr != 0` is `false` triggers a fatal `memFault` (SIGSEGV),
    whereas the source CFG never dereferences the unmapped address! -/
theorem neg_ctrl_speculating_unmapped_load_faults :
    ∃ (s : IrState) (site : DiamondSite),
      siteSsaSafe site = false ∧
      (∃ sCfg, evalDiamondCFG s site = .ok sCfg) ∧
      evalBranchlessIfConv s site = .trapped .memFault := by
  let env : VEnv := fun _ => 0#64
  let s := mkState env emptyMem
  let site : DiamondSite :=
    { cmp        := .testNonZero 0
    , thenArm    := [{ dst := 1, op := .loadI64 0, ty := .i64 }]
    , elseArm    := [{ dst := 2, op := .constI64 7#64, ty := .i64 }]
    , hasElse    := true
    , phi        := .oneTarget 3 1 2
    , invertCond := false }
  refine ⟨s, site, ?_, ?_, ?_⟩
  · decide
  · refine ⟨{ s with env := site.phi.applyElse (evalPureArmEnv s.env site.elseArm) }, ?_⟩
    simp [evalDiamondCFG, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          evalPureArmEnv, evalPureOp, s, site, env, mkState]
  · simp [evalBranchlessIfConv, evalArm, evalIrInst, s, site, env, mkState, emptyMem]

/-- Negative Control 3 (`storeI64` Side-Effect Memory Corruption):
    If an arm contains `storeI64` and is speculated when the condition is `false`, the branchless
    execution silently mutates linear heap memory at address `0x1000`, diverging from the source
    CFG whose heap at `0x1000` remains `0`! -/
theorem neg_ctrl_speculating_store_corrupts_memory :
    ∃ (s : IrState) (site : DiamondSite) (sCfg sBr : IrState),
      siteSsaSafe site = false ∧
      evalDiamondCFG s site = .ok sCfg ∧
      evalBranchlessIfConv s site = .ok sBr ∧
      sBr.mem.read 0x1000#64 ≠ sCfg.mem.read 0x1000#64 := by
  -- v0 = 0 (cond = false), v1 = 0x1000 (addr), v2 = 0xDEAD (val)
  let env : VEnv := fun v =>
    if v = 0 then 0#64
    else if v = 1 then 0x1000#64
    else if v = 2 then 0xDEAD#64
    else 0#64
  let s := mkState env rwZeroMem
  let site : DiamondSite :=
    { cmp        := .testNonZero 0
    , thenArm    := [{ dst := 3, op := .storeI64 1 2, ty := .i64 }]
    , elseArm    := [{ dst := 4, op := .constI64 1#64, ty := .i64 }]
    , hasElse    := true
    , phi        := .oneTarget 5 2 4
    , invertCond := false }
  let sCfg : IrState := { s with env := updateEnv (updateEnv env 4 1#64) 5 1#64 }
  let sBr  : IrState :=
    { env     := updateEnv (updateEnv env 4 1#64) 5 1#64
    , mem     := rwZeroMem.write 0x1000#64 0xDEAD#64
    , effects := [] }
  refine ⟨s, site, sCfg, sBr, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [evalDiamondCFG, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          PhiSpec.applyElse, s, site, sCfg, env, mkState, rwZeroMem]
  · simp [evalBranchlessIfConv, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          PhiSpec.applySelect, cmovVal, s, site, sBr, env, mkState, rwZeroMem]
  · decide

/-- Negative Control 4 (Checked-Overflow Arithmetic `add (checked := true)`):
    Mirrors `BI_RELOC[#ir_int_checked]` / `ir_op_is_checked_int` guard in `if_convert.zed`:
    if a checked `add` is speculated on `INT64_MAX + 1` when the guard is `false`, it triggers
    a spurious `signedOverflow` trap even though the source CFG succeeds cleanly! -/
theorem neg_ctrl_speculating_checked_add_overflow_traps :
    ∃ (s : IrState) (site : DiamondSite),
      siteSsaSafe site = false ∧
      (∃ sCfg, evalDiamondCFG s site = .ok sCfg) ∧
      evalBranchlessIfConv s site = .trapped .signedOverflow := by
  -- v0 = 0 (cond = false), v1 = INT64_MAX (0x7FFFFFFFFFFFFFFF), v2 = 1
  let env : VEnv := fun v =>
    if v = 0 then 0#64
    else if v = 1 then 0x7FFFFFFFFFFFFFFF#64
    else if v = 2 then 1#64
    else 0#64
  let s := mkState env emptyMem
  let site : DiamondSite :=
    { cmp        := .testNonZero 0
    , thenArm    := [{ dst := 3, op := .add 1 2 true, ty := .i64 }]
    , elseArm    := [{ dst := 4, op := .constI64 0#64, ty := .i64 }]
    , hasElse    := true
    , phi        := .oneTarget 5 3 4
    , invertCond := false }
  have hOv : addOverflow64 0x7FFFFFFFFFFFFFFF#64 1#64 = true := by decide
  refine ⟨s, site, ?_, ?_, ?_⟩
  · decide
  · refine ⟨{ s with env := site.phi.applyElse (evalPureArmEnv s.env site.elseArm) }, ?_⟩
    simp [evalDiamondCFG, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          evalPureArmEnv, evalPureOp, s, site, env, mkState]
  · simp [evalBranchlessIfConv, evalArm, evalIrInst, hOv, s, site, env, mkState]

/-- Negative Control 5 (RA Anti-Clobber: `thenArm` Overwrites `cmp` Operand):
    Proves why `listDisjoint (armWrites site.thenArm) site.cmp.reads` (and `siteRaSafe`)
    is strictly necessary: if hoisted `thenArm` overwrites the comparison operand `v0` from
    `1` to `0`, the late `cmp` evaluates `false` instead of `true`, selecting the wrong branch! -/
theorem neg_ctrl_ra_clobber_cmp_operand_unsound :
    ∃ (s : IrState) (site : DiamondSite) (sCfg sBr : IrState),
      siteSsaSafe site = false ∧
      evalDiamondCFG s site = .ok sCfg ∧
      evalBranchlessIfConv s site = .ok sBr ∧
      sBr.env 5 ≠ sCfg.env 5 := by
  -- v0 = 1 (cond: v0 != 0 is TRUE), v1 = 100, v2 = 200
  -- thenArm clobbers v0 := 0!
  let env : VEnv := fun v =>
    if v = 0 then 1#64
    else if v = 1 then 100#64
    else if v = 2 then 200#64
    else 0#64
  let s := mkState env emptyMem
  let site : DiamondSite :=
    { cmp        := .testNonZero 0
    , thenArm    := [{ dst := 0, op := .constI64 0#64, ty := .i64 }]
    , elseArm    := []
    , hasElse    := false
    , phi        := .oneTarget 5 1 2
    , invertCond := false }
  let sCfg : IrState := { s with env := updateEnv (updateEnv env 0 0#64) 5 100#64 }
  let sBr  : IrState := { s with env := updateEnv (updateEnv env 0 0#64) 5 200#64 }
  refine ⟨s, site, sCfg, sBr, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [evalDiamondCFG, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          PhiSpec.applyThen, s, site, sCfg, env, mkState, emptyMem]
  · simp [evalBranchlessIfConv, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          PhiSpec.applySelect, cmovVal, s, site, sBr, env, mkState, emptyMem]
  · decide

/-- Negative Control 6 (RA Anti-Clobber: `thenArm` Clobbers `elseArm` Read Operand):
    Proves why `write_clobbers_arm_reads` (`listDisjoint (armWrites thenArm) (armReads elseArm)`)
    is strictly necessary: if hoisted `thenArm` writes `v1` which `elseArm` reads, executing
    `thenArm` before `elseArm` corrupts `elseArm`'s computed result when the condition is `false`! -/
theorem neg_ctrl_ra_clobber_else_read_unsound :
    ∃ (s : IrState) (site : DiamondSite) (sCfg sBr : IrState),
      siteSsaSafe site = false ∧
      evalDiamondCFG s site = .ok sCfg ∧
      evalBranchlessIfConv s site = .ok sBr ∧
      sBr.env 5 ≠ sCfg.env 5 := by
  -- v0 = 0 (cond = FALSE), v1 = 10, v2 = 1
  -- thenArm clobbers v1 := 999
  -- elseArm computes v3 := v1 + v2 (should be 11, becomes 1000!)
  let env : VEnv := fun v =>
    if v = 0 then 0#64
    else if v = 1 then 10#64
    else if v = 2 then 1#64
    else 0#64
  let s := mkState env emptyMem
  let site : DiamondSite :=
    { cmp        := .testNonZero 0
    , thenArm    := [{ dst := 1, op := .constI64 999#64, ty := .i64 }]
    , elseArm    := [{ dst := 3, op := .add 1 2 false, ty := .i64 }]
    , hasElse    := true
    , phi        := .oneTarget 5 1 3
    , invertCond := false }
  let sCfg : IrState := { s with env := updateEnv (updateEnv env 3 11#64) 5 11#64 }
  let sBr  : IrState :=
    { s with env := updateEnv (updateEnv (updateEnv env 1 999#64) 3 1000#64) 5 1000#64 }
  refine ⟨s, site, sCfg, sBr, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [evalDiamondCFG, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          PhiSpec.applyElse, s, site, sCfg, env, mkState, emptyMem]
  · simp [evalBranchlessIfConv, evalSiteCond, evalCmpSpec, evalCC, testFlags, evalArm, evalIrInst,
          PhiSpec.applySelect, cmovVal, s, site, sBr, env, mkState, emptyMem]
  · decide

/-- Negative Control 7 (2-Target Parallel Swap Clobber):
    Proves why `x64_lower_if_conv_site` / `arm64_lower_if_conv_site` MUST stage both `cmov`
    results in scratch registers (`rax`/`rcx` or `x8`/`x16`) before writing `dst_x` and `dst_y`:
    if `dst_x = r4, then_x = r5, else_x = r4` and `dst_y = r5, then_y = r4, else_y = r5`
    (a conditional swap of `r4` and `r5`), naive sequential `cmov r4, r5; cmov r5, r4`
    overwrites `r4` before the second `cmov` reads it, producing `(r5, r5)` instead of `(r5, r4)`! -/
theorem neg_ctrl_2target_sequential_store_clobber_unsound :
    ∃ (ms : MachState) (r4 r5 : MReg),
      let flags := cmpFlags 1#64 0#64
      let ms0 := { ms with flags := flags }
      let naive := execMachProg ms0 [.mCmov .ne r4 r5, .mCmov .ne r5 r4]
      let staged := execMachProg ms0
        (emitSelect2Mach .ne (.gpr r4) (.gpr r5) (.gpr r4) (.gpr r5) (.gpr r4) (.gpr r5))
      naive.regs r5 ≠ staged.regs r5 := by
  let r4 : MReg := ⟨4, by decide⟩
  let r5 : MReg := ⟨5, by decide⟩
  let ms : MachState :=
    { regs   := fun r => if r = r4 then 11#64 else if r = r5 then 22#64 else 0#64
    , spills := fun _ => 0#64
    , flags  := RFlags.zero
    , mem    := emptyMem }
  refine ⟨ms, r4, r5, ?_⟩
  decide

/-- Negative Control 8 (`@cryptosafe` DOIT / ARMv8.4-DIT Secret Shift-Amount Leak):
    Proves why `doit_ok` / `dit_ok` forbids `#secret` shift amounts on `shl`/`sar`/`shr`:
    if `a1` is `#secret`, two `LowEquiv` states with different shift counts (`1` vs. `7`)
    produce distinct microarchitectural `LeakageTrace`s, violating `ConstantTime`! -/
theorem neg_ctrl_cryptosafe_secret_shift_leaks :
    ∃ (sec : SecMap) (site : DiamondSite) (s1 s2 : IrState),
      siteSsaSafe site = true ∧
      siteCryptoSafe sec site = false ∧
      LowEquiv sec s1 s2 ∧
      branchlessIfConvLeakage s1 site ≠ branchlessIfConvLeakage s2 site := by
  -- v0 = pub (val = 5), v1 = secret (shift amount: 1 vs 7), v2 = pub (cond = 1)
  let sec : SecMap := fun v => if v = 1 then .secret else .pub
  let site : DiamondSite :=
    { cmp        := .testNonZero 2
    , thenArm    := [{ dst := 3, op := .shl 0 1, ty := .i64 }]
    , elseArm    := []
    , hasElse    := false
    , phi        := .oneTarget 4 3 0
    , invertCond := false }
  let s1 := mkState (fun v => if v = 0 then 5#64 else if v = 1 then 1#64 else 1#64) emptyMem
  let s2 := mkState (fun v => if v = 0 then 5#64 else if v = 1 then 7#64 else 1#64) emptyMem
  refine ⟨sec, site, s1, s2, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · refine ⟨rfl, rfl, ?_⟩
    intro v hv
    by_cases h1 : v = 1
    · subst h1; simp [sec] at hv
    · simp [s1, s2, mkState, h1]
  · decide

/-- Negative Control 9 (Unconverted Secret-Condition Branch Leaks via BTB/PHT):
    Proves why if-conversion is security-critical for `@cryptosafe`: on a secret condition,
    the unconverted branching `diamondCFGLeakage` violates `ConstantTime` (`obsBranch true`
    vs. `obsBranch false`), whereas the branchless `branchlessIfConvLeakage` is strictly
    `ConstantTime` on the exact same `site` and states! -/
theorem neg_ctrl_unconverted_secret_branch_leaks :
    ∃ (sec : SecMap) (site : DiamondSite) (s1 s2 : IrState),
      siteCryptoSafe sec site = true ∧
      LowEquiv sec s1 s2 ∧
      diamondCFGLeakage s1 site ≠ diamondCFGLeakage s2 site ∧
      branchlessIfConvLeakage s1 site = branchlessIfConvLeakage s2 site := by
  -- v0 = secret (cond: 1 vs 0), v1 = pub (10), v2 = pub (20)
  let sec : SecMap := fun v => if v = 0 then .secret else .pub
  let site : DiamondSite :=
    { cmp        := .testNonZero 0
    , thenArm    := [{ dst := 3, op := .constI64 10#64, ty := .i64 }]
    , elseArm    := [{ dst := 4, op := .constI64 20#64, ty := .i64 }]
    , hasElse    := true
    , phi        := .oneTarget 5 3 4
    , invertCond := false }
  let s1 := mkState (fun v => if v = 0 then 1#64 else 0#64) emptyMem
  let s2 := mkState (fun v => if v = 0 then 0#64 else 0#64) emptyMem
  refine ⟨sec, site, s1, s2, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨rfl, rfl, ?_⟩
    intro v hv
    by_cases h0 : v = 0
    · subst h0; simp [sec] at hv
    · simp [s1, s2, mkState, h0]
  · decide
  · rfl

/-- Negative Control 10 (Uninverted/Wrong `CC_SWAP_MAP` Breaks `C cmp x` → `x cmp C`):
    Proves why `sw_if_swap_cc` MUST map `.l` → `.g` (NOT `.l` → `.l` or `.l` → `.ge`):
    swapping operands of `0 < 5` without swapping `.l` to `.g` evaluates `5 < 0` (`false ≠ true`),
    and mapping `.l` to `.ge` fails at equality `5 < 5` (`false` vs `5 ≥ 5` = `true`)! -/
theorem neg_ctrl_wrong_cc_swap_breaks_cmp_imm :
    (evalCC .l (cmpFlags 5#64 0#64) ≠ evalCC .l (cmpFlags 0#64 5#64)) ∧
    (evalCC .ge (cmpFlags 5#64 5#64) ≠ evalCC .l (cmpFlags 5#64 5#64)) := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
            Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Witness 1: Full 2-arm diamond `if (x < 10) { y = x + 1 } else { y = x - 1 }`
    passes `siteCryptoSafe`, executes branchlessly via `cmp + cmov`, and matches CFG exactly. -/
theorem witness_2arm_diamond_signed_lt :
    let sec : SecMap := fun v => if v = 0 then .secret else .secret
    let site : DiamondSite :=
      { cmp        := .fusedCmp 0 1 .l
      , thenArm    := [{ dst := 2, op := .add 0 3 false, ty := .i64 }]
      , elseArm    := [{ dst := 4, op := .sub 0 3 false, ty := .i64 }]
      , hasElse    := true
      , phi        := .oneTarget 5 2 4
      , invertCond := false }
    siteCryptoSafe sec site = true ∧
    branchlessStepCount site = 4 := by
  decide

/-- Witness 2: 1-arm inverted `if-not-then` (`invertCond = true`, `hasElse = false`)
    passes `siteSsaSafe` and lowers cleanly in 3 steps (`thenArm` + `cmp` + `cmov`). -/
theorem witness_1arm_inverted_if_then :
    let site : DiamondSite :=
      { cmp        := .fusedCmp 0 1 .e
      , thenArm    := [{ dst := 2, op := .neg 0, ty := .i64 }]
      , elseArm    := []
      , hasElse    := false
      , phi        := .oneTarget 3 2 0
      , invertCond := true }
    siteSsaSafe site = true ∧
    branchlessStepCount site = 3 := by
  decide

/-- Witness 3: 2-target conditional swap (`(x, y) := cond ? (y, x) : (x, y)`)
    evaluated via staged `emitSelect2Mach` swaps `11` and `22` without clobbering! -/
theorem witness_2target_conditional_swap_machine :
    let r4 : MReg := ⟨4, by decide⟩
    let r5 : MReg := ⟨5, by decide⟩
    let ms : MachState :=
      { regs   := fun r => if r = r4 then 11#64 else if r = r5 then 22#64 else 0#64
      , spills := fun _ => 0#64
      , flags  := cmpFlags 1#64 0#64
      , mem    := emptyMem }
    let ms' := execMachProg ms
      (emitSelect2Mach .ne (.gpr r4) (.gpr r5) (.gpr r4) (.gpr r5) (.gpr r4) (.gpr r5))
    ms'.regs r4 = 22#64 ∧ ms'.regs r5 = 11#64 := by
  decide

/-- Witness 4: Immediate-LHS operand swap (`10 < x` lowered to `cmp x, 10` with `cc = .g`)
    via `emitCmpMach` matches `evalCC .l (cmpFlags 10 x)` on concrete machine state. -/
theorem witness_emitCmpMach_lhs_imm_swap :
    let r6 : MReg := ⟨6, by decide⟩
    let ms : MachState :=
      { regs   := fun r => if r = r6 then 25#64 else 0#64
      , spills := fun _ => 0#64
      , flags  := RFlags.zero
      , mem    := emptyMem }
    let (prog, effCC) := emitCmpMach (.immConst 10#64) (some (.gpr r6)) .l
    effCC = .g ∧
    evalCC effCC (execMachProg ms prog).flags = true := by
  decide

/-- Witness 5: Coalesced `ifconv_emit_select1` when `dst == then` emits inverted `cmov(!cc)`
    and produces the exact selected word on both `true` and `false` flags. -/
theorem witness_emitSelect1_coalesced_then_inverted :
    let r6 : MReg := ⟨6, by decide⟩
    let r7 : MReg := ⟨7, by decide⟩
    let msT : MachState :=
      { regs   := fun r => if r = r6 then 111#64 else if r = r7 then 222#64 else 0#64
      , spills := fun _ => 0#64
      , flags  := cmpFlags 5#64 5#64
      , mem    := emptyMem }
    let msF : MachState := { msT with flags := cmpFlags 5#64 6#64 }
    (execMachProg msT (emitSelect1Mach .e (.gpr r6) (.gpr r6) (.gpr r7))).regs r6 = 111#64 ∧
    (execMachProg msF (emitSelect1Mach .e (.gpr r6) (.gpr r6) (.gpr r7))).regs r6 = 222#64 := by
  decide

end ZedVerify.IfConvertBranchlessCmovSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.evalCC_cmpFlags_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.evalCC_cmpFlags_swap

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.evalCC_ne_testSelf_setccMovzx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.evalCC_ne_testSelf_setccMovzx

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.evalArm_pure_never_traps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.evalArm_pure_never_traps

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.ifConvert_value_equiv_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.ifConvert_value_equiv_sound

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.emitCmpMach_binary_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.emitCmpMach_binary_sound

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.emitSelect1Mach_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.emitSelect1Mach_sound

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.emitSelect2Mach_parallel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.emitSelect2Mach_parallel_sound

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.ifConvert_cryptosafe_constant_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.ifConvert_cryptosafe_constant_time

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.ifConvert_constant_step_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.ifConvert_constant_step_count

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.if_convert_branchless_cmov_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.if_convert_branchless_cmov_sound

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.neg_ctrl_speculating_sdiv_by_zero_traps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.neg_ctrl_speculating_sdiv_by_zero_traps

/-- info: 'ZedVerify.IfConvertBranchlessCmovSound.neg_ctrl_cryptosafe_secret_shift_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.IfConvertBranchlessCmovSound.neg_ctrl_cryptosafe_secret_shift_leaks
