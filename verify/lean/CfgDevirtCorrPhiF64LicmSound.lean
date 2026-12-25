/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v18b CFG Devirtualization, Correlated Branch PHI Simplification, and
  Non-Trapping IEEE-754 f64 Loop-Invariant Code Motion

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CfgDevirtCorrPhiF64LicmSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering the five v18b optimization pillars in
  `zed/selfhost/stage1_driver/`:
    - `ir_opt_devirt.zed` (closure & indirect-call devirtualization)
    - `ir_opt_cfg_simplify.zed` + `ir_opt_cfg_devirt_ext.zed` (`cfg_clone_multi_br_cmps`)
    - `ir_opt_corr_branch.zed` + `ir_opt_cfg_devirt_ext.zed` (`ext_subsume_and_leaves`, `ext_swap_cc`)
    - `ir_opt_phi_simplify.zed` (invariant PHI collapse, symmetric-self dedup, unused PHI prune)
    - `ir_opt_f64_mem.zed` + `ir_opt_cfg_devirt_ext.zed` (`f64_hoist_allpaths_ro_loads`, `allpaths_deref`)

  Structure:
    Part 1 — Low-ZIR SSA Core, Bit-Exact IEEE-754 Binary64 Model, Condition-Code
             Algebra (`swapCC`, `negCC`), and Heap / RC-Header Memory Model
    Part 2 — CFG Operational Semantics, Parallel PHI Copy Semantics, Execution
             Determinism, and Non-Trapping Instruction Lemmas
    Part 3 — Closure & Indirect-Call Devirtualization Soundness (`AllocClass`,
             `overlapsSlot0`, `isClobberForBase`, `scanRangeForSlot0`,
             PHI-Box Resolution, Direct-Call & Tail-Call Rewrites)
    Part 4 — CFG Simplification: Jump-Threading, PHI Trampoline Collapse, and
             Multi-Use Branch `IR_CMP` Cloning Soundness
    Part 5 — Correlated Branch Fact Propagation & Bounded Unsigned `<u` (`CC_B`)
             `IR_AND` Guard Subsumption (`LIM28` No-Overflow Algebra)
    Part 6 — PHI Web Simplification Soundness (Loop-Invariant Collapse,
             Symmetric-Self Deduplication, Unused PHI Pruning, `@cryptosafe`)
    Part 7 — Non-Trapping IEEE-754 `f64` LICM & All-Paths Read-Only Load Hoisting
             (`offBit` Injection, Must-Dataflow `avail_out` Soundness, Zero-Trip Safety)
    Part 8 — Constructive Negative-Control Counterexample Theorems (8 Guard Necessity Proofs)
    Part 9 — Concrete Executable Kernel Witnesses (`decide`), Master End-to-End
             Composition Theorem, and Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CfgDevirtCorrPhiF64LicmSound.lean
-/

namespace ZedVerify.CfgDevirtCorrPhiF64LicmSound

/-! ============================================================================
    Part 1: Low-ZIR SSA Core, Bit-Exact IEEE-754 Binary64 Model,
            Condition-Code Algebra, and Heap / RC-Header Memory Model
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Basic block identifier inside an `IrFunc`. -/
abbrev BlockId := Nat

/-- Function symbol table identifier. -/
abbrev SymId := Nat

/-- Heap object base address. -/
abbrev Addr := Nat

/-- Signed byte offset from a heap base pointer (RC header lives at `-16`, payload at `≥ -8`). -/
abbrev Offset := Int

/-- Low-ZIR scalar/pointer value types (`TY_I64`, `TY_F64`, `TY_PTR`). -/
inductive ValTy where
  | tyI64 : ValTy
  | tyF64 : ValTy
  | tyPtr : ValTy
  deriving DecidableEq, Repr

/-- Runtime Low-ZIR value with bit-exact 64-bit representation for both `i64` and IEEE-754 `f64`. -/
inductive Val where
  | vI64 (u : UInt64) : Val
  | vF64 (bits : UInt64) : Val
  | vPtr (a : Addr) : Val
  deriving DecidableEq, Repr

/-- Returns the static `ValTy` carried by a runtime `Val`. -/
def Val.ty : Val → ValTy
  | .vI64 _ => .tyI64
  | .vF64 _ => .tyF64
  | .vPtr _ => .tyPtr

/-- Extracts raw `UInt64` bits from an `i64` or `f64` value. -/
def Val.asBits? : Val → Option UInt64
  | .vI64 u => some u
  | .vF64 b => some b
  | .vPtr _ => none

/-- Extracts boolean truthiness (`≠ 0`) from an `i64` value. -/
def Val.isTrueI64? : Val → Option Bool
  | .vI64 u => some (u != 0)
  | _       => none

/-- Canonical `i64` encoding of a boolean (`1` for `true`, `0` for `false`). -/
def boolToU64 (b : Bool) : UInt64 := if b then 1 else 0

theorem boolToU64_ne_zero (b : Bool) : (boolToU64 b != 0) = b := by
  cases b <;> rfl

theorem boolToU64_eq_one_iff (b : Bool) : boolToU64 b = 1 ↔ b = true := by
  cases b <;> decide

theorem boolToU64_eq_zero_iff (b : Bool) : boolToU64 b = 0 ↔ b = false := by
  cases b <;> decide

/-! ### Bit-Exact IEEE-754 Binary64 Model -/

/-- Sign bit (bit 63) of an IEEE-754 binary64 bit pattern. -/
def f64Sign (b : UInt64) : Bool := (b >>> 63) != 0

/-- 11-bit biased exponent (bits 62..52) of an IEEE-754 binary64 bit pattern. -/
def f64Exp (b : UInt64) : UInt64 := (b >>> 52) &&& 0x7ff

/-- 52-bit significand fraction (bits 51..0) of an IEEE-754 binary64 bit pattern. -/
def f64Frac (b : UInt64) : UInt64 := b &&& 0x000fffffffffffff

/-- `true` iff `b` encodes an IEEE-754 binary64 NaN (exponent all 1s, nonzero fraction). -/
def f64IsNaN (b : UInt64) : Bool := f64Exp b == 0x7ff && f64Frac b != 0

/-- `true` iff `b` encodes `+Inf` or `-Inf`. -/
def f64IsInf (b : UInt64) : Bool := f64Exp b == 0x7ff && f64Frac b == 0

/-- `true` iff `b` encodes `+0.0` or `-0.0`. -/
def f64IsZero (b : UInt64) : Bool := f64Exp b == 0 && f64Frac b == 0

/-- `true` iff `b` encodes a finite IEEE-754 binary64 value (normal, subnormal, or signed zero). -/
def f64IsFinite (b : UInt64) : Bool := f64Exp b != 0x7ff

/-- Canonical quiet NaN bit pattern (`0x7ff8000000000000`). -/
def f64CanonicalQNaN : UInt64 := 0x7ff8000000000000

/-- Positive zero bit pattern (`+0.0`). -/
def f64PosZero : UInt64 := 0x0000000000000000

/-- Negative zero bit pattern (`-0.0`). -/
def f64NegZero : UInt64 := 0x8000000000000000

/-- Positive infinity bit pattern (`+Inf`). -/
def f64PosInf : UInt64 := 0x7ff0000000000000

/-- Negative infinity bit pattern (`-Inf`). -/
def f64NegInf : UInt64 := 0xfff0000000000000

/-- Sign-bit flip (`fneg`): toggles bit 63 without trapping on NaN or Inf. -/
def f64NegBits (b : UInt64) : UInt64 := b ^^^ 0x8000000000000000

/-- Clear sign bit (`fabs`): clears bit 63 without trapping on NaN or Inf. -/
def f64AbsBits (b : UInt64) : UInt64 := b &&& 0x7fffffffffffffff

/-- Low-ZIR `IR_F64_FROM_BITS` semantics: reinterprets `vI64 u` as `vF64 u`. -/
def f64FromBits : Val → Option Val
  | .vI64 u => some (.vF64 u)
  | _       => none

/-- Low-ZIR `IR_F64_TO_BITS` semantics: reinterprets `vF64 b` as `vI64 b`. -/
def f64ToBits : Val → Option Val
  | .vF64 b => some (.vI64 b)
  | _       => none

theorem f64FromBits_toBits (b : UInt64) :
    (f64ToBits (.vF64 b) >>= f64FromBits) = some (.vF64 b) := rfl

theorem f64ToBits_fromBits (u : UInt64) :
    (f64FromBits (.vI64 u) >>= f64ToBits) = some (.vI64 u) := rfl

theorem f64NegBits_involutive (b : UInt64) : f64NegBits (f64NegBits b) = b := by
  unfold f64NegBits
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_xor, BitVec.xor_assoc]

theorem f64AbsBits_idempotent (b : UInt64) : f64AbsBits (f64AbsBits b) = f64AbsBits b := by
  unfold f64AbsBits
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, BitVec.and_assoc]

theorem f64NegBits_preserves_exp (b : UInt64) : f64Exp (f64NegBits b) = f64Exp b := by
  unfold f64Exp f64NegBits
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_xor,
    BitVec.getLsbD_and]
  by_cases h11 : i < 11
  · have hbit : (9223372036854775808#64).getLsbD (52 + i) = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hbit]
  · have hmask : (2047#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      have h1 : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2047 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      omega
    simp [hmask]

theorem f64NegBits_preserves_frac (b : UInt64) : f64Frac (f64NegBits b) = f64Frac b := by
  unfold f64Frac f64NegBits
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases h52 : i < 52
  · have hbit : (9223372036854775808#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      have h1 : (9223372036854775808 : Nat) = 2 ^ 63 := by decide
      rw [h1, Nat.pow_div (by omega) (by omega)]
      have hpos : 63 - i = (62 - i) + 1 := by omega
      rw [hpos, Nat.pow_succ]
      omega
    simp [hbit]
  · have hmask : (4503599627370495#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      have h1 : (4503599627370495 : Nat) < 2 ^ 52 := by decide
      have h2 : 2 ^ 52 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 4503599627370495 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      omega
    simp [hmask]

theorem f64NegBits_preserves_nan (b : UInt64) : f64IsNaN (f64NegBits b) = f64IsNaN b := by
  unfold f64IsNaN
  rw [f64NegBits_preserves_exp, f64NegBits_preserves_frac]

theorem f64AbsBits_preserves_exp (b : UInt64) : f64Exp (f64AbsBits b) = f64Exp b := by
  unfold f64Exp f64AbsBits
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and]
  by_cases h11 : i < 11
  · have hbit : (9223372036854775807#64).getLsbD (52 + i) = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hbit]
  · have hmask : (2047#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      have h1 : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2047 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      omega
    simp [hmask]

theorem f64AbsBits_preserves_frac (b : UInt64) : f64Frac (f64AbsBits b) = f64Frac b := by
  unfold f64Frac f64AbsBits
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
  by_cases h52 : i < 52
  · have hbit : (9223372036854775807#64).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hi, ?_⟩
      have h1 : (9223372036854775807 : Nat) = 2 ^ 63 - 1 := by decide
      rw [h1]
      have hdiv : (2 ^ 63 - 1) / 2 ^ i = 2 ^ (63 - i) - 1 := by
        have hp : 2 ^ 63 = 2 ^ (63 - i) * 2 ^ i := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos _
        have hq : 1 ≤ 2 ^ (63 - i) := Nat.one_le_two_pow
        have hsub : (2 ^ (63 - i) - 1) * 2 ^ i = 2 ^ 63 - 2 ^ i := by
          rw [Nat.sub_mul, Nat.one_mul, hp]
        have hlo : (2 ^ (63 - i) - 1) * 2 ^ i ≤ 2 ^ 63 - 1 := by omega
        have hhi : 2 ^ 63 - 1 < (2 ^ (63 - i) - 1 + 1) * 2 ^ i := by
          have h1 : 2 ^ (63 - i) - 1 + 1 = 2 ^ (63 - i) := by omega
          rw [h1, ← hp]; omega
        exact Nat.div_eq_of_lt_le hlo hhi
      rw [hdiv]
      have hpos2 : 63 - i = (62 - i) + 1 := by omega
      rw [hpos2, Nat.pow_succ]
      have hge : 1 ≤ 2 ^ (62 - i) := Nat.one_le_two_pow
      omega
    simp [hbit]
  · have hmask : (4503599627370495#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      have h1 : (4503599627370495 : Nat) < 2 ^ 52 := by decide
      have h2 : 2 ^ 52 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 4503599627370495 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      omega
    simp [hmask]

theorem f64AbsBits_preserves_nan (b : UInt64) : f64IsNaN (f64AbsBits b) = f64IsNaN b := by
  unfold f64IsNaN
  rw [f64AbsBits_preserves_exp, f64AbsBits_preserves_frac]

theorem f64_posZero_negZero_distinct_bits : f64PosZero ≠ f64NegZero := by decide

theorem f64_canonicalQNaN_isNaN : f64IsNaN f64CanonicalQNaN = true := by decide

/-- Non-trapping IEEE-754 `f64` ALU opcodes supported by Low-ZIR.
    Every opcode is a total function on `UInt64` bit patterns (IEEE-754 default
    non-stop exception handling: invalid/div-by-zero/overflow/underflow/inexact
    produce NaN/±Inf/subnormal/±0 without trapping). -/
inductive F64AluOp where
  | fadd : F64AluOp
  | fsub : F64AluOp
  | fmul : F64AluOp
  | fdiv : F64AluOp
  | fmin : F64AluOp
  | fmax : F64AluOp
  | fneg : F64AluOp
  | fabs : F64AluOp
  deriving DecidableEq, Repr

/-- Deterministic total IEEE-754 `f64` ALU semantics parameterized by an abstract
    IEEE-754 binary oracle `F64Oracle` for arithmetic ops, with exact bit semantics
    for `fneg` and `fabs`. Crucially, `evalF64Alu` is ALWAYS total (never traps). -/
structure F64Oracle where
  evalBin : F64AluOp → UInt64 → UInt64 → UInt64

/-- Total evaluation of any `F64AluOp`: never traps on any bit pattern. -/
def evalF64Alu (orc : F64Oracle) (op : F64AluOp) (a b : UInt64) : UInt64 :=
  match op with
  | .fneg => f64NegBits a
  | .fabs => f64AbsBits a
  | _     => orc.evalBin op a b

/-- IEEE-754 comparison predicates (ordered & unordered), also strictly non-trapping. -/
inductive FCmpCC where
  | oeq : FCmpCC
  | one : FCmpCC
  | olt : FCmpCC
  | ole : FCmpCC
  | ogt : FCmpCC
  | oge : FCmpCC
  | uno : FCmpCC
  deriving DecidableEq, Repr

/-- Deterministic total oracle for IEEE-754 `fcmp` (always returns `Bool`, never traps). -/
structure FCmpOracle where
  evalFCmp : FCmpCC → UInt64 → UInt64 → Bool

/-! ### Integer Condition-Code Algebra (`ext_swap_cc` & `negCC`) -/

/-- Integer comparison condition codes matching `inst.CC` in `zed/selfhost/stage1_driver/`. -/
inductive CmpCC where
  | eq  : CmpCC  -- `==`
  | ne  : CmpCC  -- `!=`
  | slt : CmpCC  -- signed `<`  (`CC[#l]`)
  | sle : CmpCC  -- signed `<=` (`CC[#le]`)
  | sgt : CmpCC  -- signed `>`  (`CC[#g]`)
  | sge : CmpCC  -- signed `>=` (`CC[#ge]`)
  | ult : CmpCC  -- unsigned `<u` (`CC[#b]`)
  | ule : CmpCC  -- unsigned `<=u` (`CC[#be]`)
  | ugt : CmpCC  -- unsigned `>u` (`CC[#a]`)
  | uge : CmpCC  -- unsigned `>=u` (`CC[#ae]`)
  deriving DecidableEq, Repr

/-- Operand-reversal condition code map matching `ext_swap_cc` (`SWAP_CC`) in `ir_opt_cfg_devirt_ext.zed`. -/
def swapCC : CmpCC → CmpCC
  | .eq  => .eq
  | .ne  => .ne
  | .slt => .sgt
  | .sle => .sge
  | .sgt => .slt
  | .sge => .sle
  | .ult => .ugt
  | .ule => .uge
  | .ugt => .ult
  | .uge => .ule

/-- Logical negation of a condition code. -/
def negCC : CmpCC → CmpCC
  | .eq  => .ne
  | .ne  => .eq
  | .slt => .sge
  | .sle => .sgt
  | .sgt => .sle
  | .sge => .slt
  | .ult => .uge
  | .ule => .ugt
  | .ugt => .ule
  | .uge => .ult

/-- Two's-complement signed interpretation of a 64-bit `UInt64` word. -/
def u64ToSigned (x : UInt64) : Int :=
  if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Int)

/-- Exact 64-bit integer comparison semantics. -/
def evalCmpCC (cc : CmpCC) (a b : UInt64) : Bool :=
  match cc with
  | .eq  => a == b
  | .ne  => a != b
  | .slt => decide (u64ToSigned a < u64ToSigned b)
  | .sle => decide (u64ToSigned a ≤ u64ToSigned b)
  | .sgt => decide (u64ToSigned a > u64ToSigned b)
  | .sge => decide (u64ToSigned a ≥ u64ToSigned b)
  | .ult => decide (a.toNat < b.toNat)
  | .ule => decide (a.toNat ≤ b.toNat)
  | .ugt => decide (a.toNat > b.toNat)
  | .uge => decide (a.toNat ≥ b.toNat)

theorem swapCC_involutive (cc : CmpCC) : swapCC (swapCC cc) = cc := by
  cases cc <;> rfl

theorem negCC_involutive (cc : CmpCC) : negCC (negCC cc) = cc := by
  cases cc <;> rfl

theorem swapCC_negCC_comm (cc : CmpCC) : swapCC (negCC cc) = negCC (swapCC cc) := by
  cases cc <;> rfl

theorem evalCmpCC_swap (cc : CmpCC) (a b : UInt64) :
    evalCmpCC (swapCC cc) b a = evalCmpCC cc a b := by
  cases cc with
  | eq =>
    simp only [swapCC, evalCmpCC]
    by_cases h : b = a
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  | ne =>
    simp only [swapCC, evalCmpCC]
    by_cases h : b = a
    · subst h; simp
    · simp [bne, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  | slt => simp [swapCC, evalCmpCC, gt_iff_lt]
  | sle => simp [swapCC, evalCmpCC, ge_iff_le]
  | sgt => simp [swapCC, evalCmpCC, gt_iff_lt]
  | sge => simp [swapCC, evalCmpCC, ge_iff_le]
  | ult => simp [swapCC, evalCmpCC, gt_iff_lt]
  | ule => simp [swapCC, evalCmpCC, ge_iff_le]
  | ugt => simp [swapCC, evalCmpCC, gt_iff_lt]
  | uge => simp [swapCC, evalCmpCC, ge_iff_le]

theorem evalCmpCC_neg (cc : CmpCC) (a b : UInt64) :
    evalCmpCC (negCC cc) a b = !(evalCmpCC cc a b) := by
  cases cc with
  | eq =>
    simp only [negCC, evalCmpCC]
    by_cases h : a = b
    · subst h; simp
    · simp [bne, beq_false_of_ne h]
  | ne =>
    simp only [negCC, evalCmpCC]
    by_cases h : a = b
    · subst h; simp
    · simp [bne, beq_false_of_ne h]
  | slt =>
    simp only [negCC, evalCmpCC]
    by_cases h : u64ToSigned a < u64ToSigned b
    · have h2 : ¬ (u64ToSigned a ≥ u64ToSigned b) := by omega
      simp [h, h2]
    · have h2 : u64ToSigned a ≥ u64ToSigned b := by omega
      simp [h, h2]
  | sle =>
    simp only [negCC, evalCmpCC]
    by_cases h : u64ToSigned a ≤ u64ToSigned b
    · have h2 : ¬ (u64ToSigned a > u64ToSigned b) := by omega
      simp [h, h2]
    · have h2 : u64ToSigned a > u64ToSigned b := by omega
      simp [h, h2]
  | sgt =>
    simp only [negCC, evalCmpCC]
    by_cases h : u64ToSigned a > u64ToSigned b
    · have h2 : ¬ (u64ToSigned a ≤ u64ToSigned b) := by omega
      simp [h, h2]
    · have h2 : u64ToSigned a ≤ u64ToSigned b := by omega
      simp [h, h2]
  | sge =>
    simp only [negCC, evalCmpCC]
    by_cases h : u64ToSigned a ≥ u64ToSigned b
    · have h2 : ¬ (u64ToSigned a < u64ToSigned b) := by omega
      simp [h, h2]
    · have h2 : u64ToSigned a < u64ToSigned b := by omega
      simp [h, h2]
  | ult =>
    simp only [negCC, evalCmpCC]
    by_cases h : a.toNat < b.toNat
    · have h2 : ¬ (a.toNat ≥ b.toNat) := by omega
      simp [h, h2]
    · have h2 : a.toNat ≥ b.toNat := by omega
      simp [h, h2]
  | ule =>
    simp only [negCC, evalCmpCC]
    by_cases h : a.toNat ≤ b.toNat
    · have h2 : ¬ (a.toNat > b.toNat) := by omega
      simp [h, h2]
    · have h2 : a.toNat > b.toNat := by omega
      simp [h, h2]
  | ugt =>
    simp only [negCC, evalCmpCC]
    by_cases h : a.toNat > b.toNat
    · have h2 : ¬ (a.toNat ≤ b.toNat) := by omega
      simp [h, h2]
    · have h2 : a.toNat ≤ b.toNat := by omega
      simp [h, h2]
  | uge =>
    simp only [negCC, evalCmpCC]
    by_cases h : a.toNat ≥ b.toNat
    · have h2 : ¬ (a.toNat < b.toNat) := by omega
      simp [h, h2]
    · have h2 : a.toNat < b.toNat := by omega
      simp [h, h2]

/-! ### Heap & RC-Header Memory Model -/

/-- Dedicated byte offset for Perceus reference-count header (`-16`), excluded from
    read-only load hoisting by `imm != -16` in `is_cand_ld` (`ir_opt_cfg_devirt_ext.zed`). -/
def rcHeaderOff : Offset := -16

/-- Byte-addressed 64-bit word heap with explicit mapping (`none` = unmapped / traps on access)
    and monotone next-allocation counter. -/
structure Heap where
  mem      : Addr → Offset → Option UInt64
  nextAddr : Addr

/-- Empty heap with no mapped addresses. -/
def Heap.empty : Heap :=
  { mem := fun _ _ => none, nextAddr := 1 }

/-- Reads an 8-byte word at `(a, off)`. Returns `none` if unmapped (memory fault / trap). -/
def Heap.read (h : Heap) (a : Addr) (off : Offset) : Option UInt64 :=
  h.mem a off

/-- Returns `true` iff `(a, off)` is mapped in `h`. -/
def Heap.isMapped (h : Heap) (a : Addr) (off : Offset) : Prop :=
  (h.mem a off).isSome = true

/-- Writes an 8-byte word `w` at `(a, off)`, preserving `nextAddr`. -/
def Heap.write (h : Heap) (a : Addr) (off : Offset) (w : UInt64) : Heap :=
  { h with
    mem := fun a' off' =>
      if a' == a && off' == off then some w else h.mem a' off' }

/-- Perceus `s1_rc_dup` / `IR_RC_DUP_INLINE` effect on heap: increments the RC header
    word at `(a, -16)` if mapped, leaving EVERY payload offset `off ≠ -16` untouched! -/
def Heap.rcDup (h : Heap) (a : Addr) : Heap :=
  match h.mem a rcHeaderOff with
  | some rc => h.write a rcHeaderOff (rc + 1)
  | none    => h

/-- Allocates a fresh closure pair (`s1_box_pair*`) at `h.nextAddr` with RC header `1` at `-16`,
    code pointer `cp` at slot `0`, and env pointer `envW` at slot `8`. -/
def Heap.allocBoxPair (h : Heap) (cp envW : UInt64) : Addr × Heap :=
  let a := h.nextAddr
  let h1 : Heap :=
    { mem := fun a' off' =>
        if a' == a then
          if off' == rcHeaderOff then some 1
          else if off' == 0 then some cp
          else if off' == 8 then some envW
          else none
        else h.mem a' off'
      nextAddr := a + 1 }
  (a, h1)

/-- Allocates a fresh zero-initialized box (`s1_box_alloc*` / `zed_s1_alloc`) at `h.nextAddr`. -/
def Heap.allocBox (h : Heap) : Addr × Heap :=
  h.allocBoxPair 0 0

/-- Wipes (`IR_WIPE`) slot `0` and slot `8` of `a` to zero. -/
def Heap.wipe (h : Heap) (a : Addr) : Heap :=
  (h.write a 0 0).write a 8 0

theorem Heap.read_write_same (h : Heap) (a : Addr) (off : Offset) (w : UInt64) :
    (h.write a off w).read a off = some w := by
  simp [Heap.read, Heap.write]

theorem Heap.read_write_other_addr (h : Heap) (a a' : Addr) (off off' : Offset) (w : UInt64)
    (hne : a' ≠ a) :
    (h.write a off w).read a' off' = h.read a' off' := by
  simp [Heap.read, Heap.write, hne]

theorem Heap.read_write_other_off (h : Heap) (a : Addr) (off off' : Offset) (w : UInt64)
    (hne : off' ≠ off) :
    (h.write a off w).read a off' = h.read a off' := by
  simp [Heap.read, Heap.write, hne]

theorem Heap.read_rcDup_payload (h : Heap) (a a' : Addr) (off : Offset)
    (hne : off ≠ rcHeaderOff) :
    (h.rcDup a).read a' off = h.read a' off := by
  unfold Heap.rcDup
  cases h.mem a rcHeaderOff with
  | none => rfl
  | some rc =>
    by_cases ha : a' = a
    · subst ha; exact Heap.read_write_other_off h a' rcHeaderOff off (rc + 1) hne
    · exact Heap.read_write_other_addr h a a' rcHeaderOff off (rc + 1) ha

theorem Heap.read_rcDup_header (h : Heap) (a : Addr) (rc : UInt64)
    (hm : h.read a rcHeaderOff = some rc) :
    (h.rcDup a).read a rcHeaderOff = some (rc + 1) := by
  unfold Heap.rcDup Heap.read at *
  rw [hm]
  exact Heap.read_write_same h a rcHeaderOff (rc + 1)

theorem Heap.allocBoxPair_read_slot0 (h : Heap) (cp envW : UInt64) :
    let res := h.allocBoxPair cp envW
    res.2.read res.1 0 = some cp := by
  simp [Heap.allocBoxPair, Heap.read, rcHeaderOff]

theorem Heap.allocBoxPair_read_slot8 (h : Heap) (cp envW : UInt64) :
    let res := h.allocBoxPair cp envW
    res.2.read res.1 8 = some envW := by
  simp [Heap.allocBoxPair, Heap.read, rcHeaderOff]

theorem Heap.allocBoxPair_read_other (h : Heap) (cp envW : UInt64) (a' : Addr) (off : Offset)
    (hne : a' ≠ h.nextAddr) :
    (h.allocBoxPair cp envW).2.read a' off = h.read a' off := by
  simp [Heap.allocBoxPair, Heap.read, hne]

theorem Heap.isMapped_write_mono (h : Heap) (a a' : Addr) (off off' : Offset) (w : UInt64)
    (hm : h.isMapped a' off') :
    (h.write a off w).isMapped a' off' := by
  unfold Heap.isMapped Heap.write at *
  by_cases hc : (a' == a && off' == off) = true
  · simp [hc]
  · simp [hc, hm]

theorem Heap.isMapped_rcDup_mono (h : Heap) (a a' : Addr) (off : Offset)
    (hm : h.isMapped a' off) :
    (h.rcDup a).isMapped a' off := by
  unfold Heap.rcDup
  cases h.mem a rcHeaderOff with
  | none => exact hm
  | some rc => exact Heap.isMapped_write_mono h a a' rcHeaderOff off (rc + 1) hm

/-! ============================================================================
    Part 2: CFG Operational Semantics, Parallel PHI Copy Semantics,
            Execution Determinism, and Non-Trapping Instruction Lemmas
    ============================================================================ -/

/-- Register environment mapping SSA registers to optional runtime values. -/
abbrev RegEnv := Reg → Option Val

/-- Empty register environment. -/
def RegEnv.empty : RegEnv := fun _ => none

/-- Functional update of a single SSA register. -/
def RegEnv.set (env : RegEnv) (r : Reg) (v : Val) : RegEnv :=
  fun r' => if r' == r then some v else env r'

theorem RegEnv.set_same (env : RegEnv) (r : Reg) (v : Val) :
    env.set r v r = some v := by
  simp [RegEnv.set]

theorem RegEnv.set_other (env : RegEnv) (r r' : Reg) (v : Val) (hne : r' ≠ r) :
    env.set r v r' = env r' := by
  have hbeq : (r' == r) = false := beq_false_of_ne hne
  simp [RegEnv.set, hbeq]

/-- Parallel PHI copy semantics on a CFG `jmp` edge: all source registers are read
    simultaneously from `srcEnv` before any destination register is written.
    Matches Low-ZIR `IR_JMP` (`phi_dsts`, `phi_srcs`). -/
def applyPhiCopies (srcEnv : RegEnv) (copies : List (Reg × Reg)) : RegEnv :=
  copies.foldl (fun acc (dst, src) =>
    match srcEnv src with
    | some v => acc.set dst v
    | none   => acc) srcEnv

/-- Helper lemma: `applyPhiCopies` leaves any register not in `copies.map Prod.fst` untouched. -/
theorem applyPhiCopies_untouched (srcEnv : RegEnv) (copies : List (Reg × Reg)) (r : Reg)
    (hnot : ∀ p ∈ copies, p.1 ≠ r) :
    applyPhiCopies srcEnv copies r = srcEnv r := by
  unfold applyPhiCopies
  suffices h : ∀ (acc : RegEnv), acc r = srcEnv r →
      (copies.foldl (fun a (dst, src) =>
        match srcEnv src with
        | some v => a.set dst v
        | none   => a) acc) r = srcEnv r by
    exact h srcEnv rfl
  induction copies with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun p hp => hnot p (List.mem_cons_of_mem hd hp))
    have hne : r ≠ hd.1 := Ne.symm (hnot hd (List.mem_cons_self ..))
    cases hsrc : srcEnv hd.2 with
    | none => exact hacc
    | some v =>
      dsimp only
      rw [RegEnv.set_other acc hd.1 r v hne]
      exact hacc

/-- Helper lemma: if `(dst, src) ∈ copies`, no other entry targets `dst`,
    and `srcEnv src = some v`, then `applyPhiCopies srcEnv copies dst = some v`. -/
theorem applyPhiCopies_lookup (srcEnv : RegEnv) (copies : List (Reg × Reg))
    (dst src : Reg) (v : Val)
    (hsrc : srcEnv src = some v)
    (hmem : (dst, src) ∈ copies)
    (huniq : ∀ p ∈ copies, p.1 = dst → p.2 = src) :
    applyPhiCopies srcEnv copies dst = some v := by
  unfold applyPhiCopies
  suffices h : ∀ (cs : List (Reg × Reg)) (acc : RegEnv),
      (∀ p ∈ cs, p.1 = dst → p.2 = src) →
      ((dst, src) ∈ cs ∨ acc dst = some v) →
      (cs.foldl (fun a (d, s) =>
        match srcEnv s with
        | some w => a.set d w
        | none   => a) acc) dst = some v by
    exact h copies srcEnv huniq (Or.inl hmem)
  intro cs
  induction cs with
  | nil =>
    intro acc _ hor
    cases hor with
    | inl h => cases h
    | inr h => exact h
  | cons hd tl ih =>
    intro acc hu hor
    simp only [List.foldl_cons]
    apply ih _ (fun p hp => hu p (List.mem_cons_of_mem hd hp))
    by_cases hhd : hd.1 = dst
    · have hsrc2 : hd.2 = src := hu hd (List.mem_cons_self ..) hhd
      right
      rw [hhd, hsrc2, hsrc]
      exact RegEnv.set_same acc dst v
    · cases hor with
      | inl hm =>
        cases List.mem_cons.mp hm with
        | inl heq =>
          have : hd.1 = dst := by rw [← heq]
          exact absurd this hhd
        | inr htl => exact Or.inl htl
      | inr hacc =>
        right
        cases hsrc2 : srcEnv hd.2 with
        | none => exact hacc
        | some w =>
          dsimp only
          rw [RegEnv.set_other acc hd.1 dst w (Ne.symm hhd)]
          exact hacc

/-- Low-ZIR SSA instruction set covering all v18b passes. -/
inductive Instr where
  | constI64     (dst : Reg) (imm : UInt64) : Instr
  | addI64       (dst a b : Reg) : Instr
  | subI64       (dst a b : Reg) : Instr
  | mulI64       (dst a b : Reg) : Instr
  | shlI64       (dst a b : Reg) : Instr
  | shrI64       (dst a b : Reg) : Instr
  | bitAndI64    (dst a b : Reg) : Instr
  | cmpI64       (dst : Reg) (cc : CmpCC) (a b : Reg) : Instr
  | f64FromBitsI (dst src : Reg) : Instr
  | f64ToBitsI   (dst src : Reg) : Instr
  | f64Alu       (dst : Reg) (op : F64AluOp) (a b : Reg) : Instr
  | fcmpI        (dst : Reg) (cc : FCmpCC) (a b : Reg) : Instr
  | selectI      (dst cond tVal fVal : Reg) : Instr
  | loadI64      (dst base : Reg) (off : Offset) : Instr
  | loadF64      (dst base : Reg) (off : Offset) : Instr
  | storeI64     (base : Reg) (off : Offset) (val : Reg) : Instr
  | storeF64     (base : Reg) (off : Offset) (val : Reg) : Instr
  | boxPairAlloc (dst cp envReg : Reg) : Instr
  | boxAlloc     (dst : Reg) : Instr
  | rcDup        (base : Reg) : Instr
  | intRcGuard   (v : Reg) : Instr
  | roExtCall    (dst : Reg) (sym : SymId) (args : List Reg) : Instr
  | mutExtCall   (dst : Reg) (sym : SymId) (args : List Reg) : Instr
  | divS         (dst a b : Reg) : Instr
  | modS         (dst a b : Reg) : Instr
  | wipeI        (base : Reg) : Instr
  | callDirect   (dst : Reg) (sym : SymId) (args : List Reg) : Instr
  | callIndirect (dst fnPtr : Reg) (args : List Reg) : Instr
  deriving DecidableEq, Repr

/-- Returns the destination register defined by an instruction, if any. -/
def Instr.dst? : Instr → Option Reg
  | .constI64 d _       => some d
  | .addI64 d _ _       => some d
  | .subI64 d _ _       => some d
  | .mulI64 d _ _       => some d
  | .shlI64 d _ _       => some d
  | .shrI64 d _ _       => some d
  | .bitAndI64 d _ _    => some d
  | .cmpI64 d _ _ _     => some d
  | .f64FromBitsI d _   => some d
  | .f64ToBitsI d _     => some d
  | .f64Alu d _ _ _     => some d
  | .fcmpI d _ _ _      => some d
  | .selectI d _ _ _    => some d
  | .loadI64 d _ _      => some d
  | .loadF64 d _ _      => some d
  | .storeI64 _ _ _     => none
  | .storeF64 _ _ _     => none
  | .boxPairAlloc d _ _ => some d
  | .boxAlloc d         => some d
  | .rcDup _            => none
  | .intRcGuard _       => none
  | .roExtCall d _ _    => some d
  | .mutExtCall d _ _   => some d
  | .divS d _ _         => some d
  | .modS d _ _         => some d
  | .wipeI _            => none
  | .callDirect d _ _   => some d
  | .callIndirect d _ _ => some d

/-- CFG block terminator matching Low-ZIR `IR_JMP`, `IR_BR_IF`, `IR_RET`, `IR_TAIL_CALL*`. -/
inductive Terminator where
  | jmp              (target : BlockId) (phiCopies : List (Reg × Reg)) : Terminator
  | brIf             (cond : Reg) (tBlk fBlk : BlockId) : Terminator
  | ret              (val : Reg) : Terminator
  | tailCallDirect   (sym : SymId) (args : List Reg) : Terminator
  | tailCallIndirect (fnPtr : Reg) (args : List Reg) : Terminator
  deriving DecidableEq, Repr

/-- A single SSA basic block with block parameters (PHIs), body, and terminator. -/
structure BasicBlock where
  id     : BlockId
  params : List (Reg × ValTy)
  body   : List Instr
  term   : Terminator
  deriving DecidableEq, Repr

/-- Observable call event recorded during execution (for proving devirtualization
    preserves exact call targets, arguments, and return values). -/
structure CallEvent where
  sym  : SymId
  args : List Val
  deriving DecidableEq, Repr

/-- Runtime call oracle providing deterministic semantics for direct/indirect/external calls. -/
structure CallOracle where
  evalCall     : SymId → List Val → Heap → Option (Val × Heap)
  evalRoExt    : SymId → List Val → Heap → Option Val
  evalMutExt   : SymId → List Val → Heap → Option (Val × Heap)
  /-- Symbol table mapping code-pointer word to `SymId`. -/
  symOfCodePtr : UInt64 → Option SymId

/-- Combined runtime oracle for deterministic Low-ZIR execution. -/
structure ExecOracle where
  f64  : F64Oracle
  fcmp : FCmpOracle
  call : CallOracle

/-- Runtime execution state: register file, heap, and recorded call trace. -/
structure ExecState where
  env   : RegEnv
  heap  : Heap
  trace : List CallEvent

/-- Outcome of executing a single instruction or block sequence. -/
inductive StepRes where
  | ok   (st : ExecState) : StepRes
  | trap : StepRes

/-- Outcome of executing a function with bounded fuel. -/
inductive FuncRes where
  | returned   (v : Val) (heap : Heap) (trace : List CallEvent) : FuncRes
  | tailCalled (ev : CallEvent) (heap : Heap) (trace : List CallEvent) : FuncRes
  | trapped    : FuncRes
  | outOfFuel  : FuncRes

/-- Helper to evaluate a list of register arguments from `env`. -/
def evalArgs (env : RegEnv) : List Reg → Option (List Val)
  | []      => some []
  | r :: rs => do
      let v ← env r
      let vs ← evalArgs env rs
      pure (v :: vs)

/-- Deterministic single-instruction operational semantics. -/
def execInstr (orc : ExecOracle) (st : ExecState) (ins : Instr) : StepRes :=
  match ins with
  | .constI64 d imm =>
      .ok { st with env := st.env.set d (.vI64 imm) }
  | .addI64 d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) => .ok { st with env := st.env.set d (.vI64 (x + y)) }
      | _, _ => .trap
  | .subI64 d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) => .ok { st with env := st.env.set d (.vI64 (x - y)) }
      | _, _ => .trap
  | .mulI64 d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) => .ok { st with env := st.env.set d (.vI64 (x * y)) }
      | _, _ => .trap
  | .shlI64 d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) => .ok { st with env := st.env.set d (.vI64 (x <<< (y &&& 63))) }
      | _, _ => .trap
  | .shrI64 d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) => .ok { st with env := st.env.set d (.vI64 (x >>> (y &&& 63))) }
      | _, _ => .trap
  | .bitAndI64 d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) => .ok { st with env := st.env.set d (.vI64 (x &&& y)) }
      | _, _ => .trap
  | .cmpI64 d cc a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) =>
          .ok { st with env := st.env.set d (.vI64 (boolToU64 (evalCmpCC cc x y))) }
      | _, _ => .trap
  | .f64FromBitsI d s =>
      match st.env s >>= f64FromBits with
      | some v => .ok { st with env := st.env.set d v }
      | none   => .trap
  | .f64ToBitsI d s =>
      match st.env s >>= f64ToBits with
      | some v => .ok { st with env := st.env.set d v }
      | none   => .trap
  | .f64Alu d op a b =>
      match st.env a, st.env b with
      | some (.vF64 x), some (.vF64 y) =>
          .ok { st with env := st.env.set d (.vF64 (evalF64Alu orc.f64 op x y)) }
      | _, _ => .trap
  | .fcmpI d cc a b =>
      match st.env a, st.env b with
      | some (.vF64 x), some (.vF64 y) =>
          .ok { st with env := st.env.set d (.vI64 (boolToU64 (orc.fcmp.evalFCmp cc x y))) }
      | _, _ => .trap
  | .selectI d c tv fv =>
      match st.env c, st.env tv, st.env fv with
      | some (.vI64 cv), some v1, some v2 =>
          .ok { st with env := st.env.set d (if cv != 0 then v1 else v2) }
      | _, _, _ => .trap
  | .loadI64 d base off =>
      match st.env base with
      | some (.vPtr a) =>
          match st.heap.read a off with
          | some w => .ok { st with env := st.env.set d (.vI64 w) }
          | none   => .trap
      | _ => .trap
  | .loadF64 d base off =>
      match st.env base with
      | some (.vPtr a) =>
          match st.heap.read a off with
          | some w => .ok { st with env := st.env.set d (.vF64 w) }
          | none   => .trap
      | _ => .trap
  | .storeI64 base off v =>
      match st.env base, st.env v with
      | some (.vPtr a), some (.vI64 w) =>
          if (st.heap.read a off).isSome then
            .ok { st with heap := st.heap.write a off w }
          else .trap
      | _, _ => .trap
  | .storeF64 base off v =>
      match st.env base, st.env v with
      | some (.vPtr a), some (.vF64 w) =>
          if (st.heap.read a off).isSome then
            .ok { st with heap := st.heap.write a off w }
          else .trap
      | _, _ => .trap
  | .boxPairAlloc d cp ev =>
      match st.env cp, st.env ev with
      | some (.vI64 cpw), some (.vI64 evw) =>
          let (a, h') := st.heap.allocBoxPair cpw evw
          .ok { st with env := st.env.set d (.vPtr a), heap := h' }
      | _, _ => .trap
  | .boxAlloc d =>
      let (a, h') := st.heap.allocBox
      .ok { st with env := st.env.set d (.vPtr a), heap := h' }
  | .rcDup base =>
      match st.env base with
      | some (.vPtr a) => .ok { st with heap := st.heap.rcDup a }
      | _ => .trap
  | .intRcGuard _ =>
      .ok st
  | .roExtCall d sym args =>
      match evalArgs st.env args with
      | some vs =>
          match orc.call.evalRoExt sym vs st.heap with
          | some rv => .ok { st with env := st.env.set d rv }
          | none    => .trap
      | none => .trap
  | .mutExtCall d sym args =>
      match evalArgs st.env args with
      | some vs =>
          match orc.call.evalMutExt sym vs st.heap with
          | some (rv, h') =>
              .ok { env := st.env.set d rv, heap := h', trace := st.trace ++ [{ sym := sym, args := vs }] }
          | none => .trap
      | none => .trap
  | .divS d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) =>
          if y == 0 || (x == 0x8000000000000000 && y == 0xffffffffffffffff) then .trap
          else .ok { st with env := st.env.set d (.vI64 (x / y)) }
      | _, _ => .trap
  | .modS d a b =>
      match st.env a, st.env b with
      | some (.vI64 x), some (.vI64 y) =>
          if y == 0 || (x == 0x8000000000000000 && y == 0xffffffffffffffff) then .trap
          else .ok { st with env := st.env.set d (.vI64 (x % y)) }
      | _, _ => .trap
  | .wipeI base =>
      match st.env base with
      | some (.vPtr a) => .ok { st with heap := st.heap.wipe a }
      | _ => .trap
  | .callDirect d sym args =>
      match evalArgs st.env args with
      | some vs =>
          match orc.call.evalCall sym vs st.heap with
          | some (rv, h') =>
              .ok { env := st.env.set d rv, heap := h', trace := st.trace ++ [{ sym := sym, args := vs }] }
          | none => .trap
      | none => .trap
  | .callIndirect d fnPtr args =>
      match st.env fnPtr, evalArgs st.env args with
      | some (.vI64 ptrW), some vs =>
          match orc.call.symOfCodePtr ptrW with
          | some sym =>
              match orc.call.evalCall sym vs st.heap with
              | some (rv, h') =>
                  .ok { env := st.env.set d rv, heap := h', trace := st.trace ++ [{ sym := sym, args := vs }] }
              | none => .trap
          | none => .trap
      | _, _ => .trap

/-- Executes a sequential list of instructions, stopping immediately on trap. -/
def execInstrs (orc : ExecOracle) (st : ExecState) : List Instr → StepRes
  | []        => .ok st
  | i :: rest =>
      match execInstr orc st i with
      | .ok st' => execInstrs orc st' rest
      | .trap   => .trap

theorem execInstrs_append (orc : ExecOracle) (st : ExecState) (xs ys : List Instr) :
    execInstrs orc st (xs ++ ys) =
      match execInstrs orc st xs with
      | .ok st' => execInstrs orc st' ys
      | .trap   => .trap := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, execInstrs]
    cases execInstr orc st x with
    | trap => rfl
    | ok st' => exact ih st'

/-- Non-trapping lemma: `f64Alu` NEVER traps when both operands are well-typed `vF64` values,
    regardless of NaN, `±Inf`, or `±0.0` (including `fdiv` by `0.0`). -/
theorem execInstr_f64Alu_never_traps (orc : ExecOracle) (st : ExecState)
    (d : Reg) (op : F64AluOp) (a b : Reg) (x y : UInt64)
    (ha : st.env a = some (.vF64 x)) (hb : st.env b = some (.vF64 y)) :
    execInstr orc st (.f64Alu d op a b) =
      .ok { st with env := st.env.set d (.vF64 (evalF64Alu orc.f64 op x y)) } := by
  simp [execInstr, ha, hb]

/-- Non-trapping lemma: `fcmpI` NEVER traps on well-typed `vF64` operands. -/
theorem execInstr_fcmpI_never_traps (orc : ExecOracle) (st : ExecState)
    (d : Reg) (cc : FCmpCC) (a b : Reg) (x y : UInt64)
    (ha : st.env a = some (.vF64 x)) (hb : st.env b = some (.vF64 y)) :
    execInstr orc st (.fcmpI d cc a b) =
      .ok { st with env := st.env.set d (.vI64 (boolToU64 (orc.fcmp.evalFCmp cc x y))) } := by
  simp [execInstr, ha, hb]

/-- Non-trapping lemma: `cmpI64` NEVER traps on well-typed `vI64` operands. -/
theorem execInstr_cmpI64_never_traps (orc : ExecOracle) (st : ExecState)
    (d : Reg) (cc : CmpCC) (a b : Reg) (x y : UInt64)
    (ha : st.env a = some (.vI64 x)) (hb : st.env b = some (.vI64 y)) :
    execInstr orc st (.cmpI64 d cc a b) =
      .ok { st with env := st.env.set d (.vI64 (boolToU64 (evalCmpCC cc x y))) } := by
  simp [execInstr, ha, hb]

/-- `execInstr` only modifies `ins.dst?` in `env`. -/
theorem execInstr_preserves_other_reg (orc : ExecOracle) (st st' : ExecState)
    (ins : Instr) (r : Reg)
    (hexec : execInstr orc st ins = .ok st')
    (hne : ins.dst? ≠ some r) :
    st'.env r = st.env r := by
  cases ins <;> simp only [execInstr] at hexec
  all_goals
    repeat (split at hexec <;> try contradiction)
    all_goals
      injection hexec with hst
      subst hst
      first
      | rfl
      | exact RegEnv.set_other st.env _ r _ (fun h => hne (by simp [Instr.dst?, h]))

/-- Executes a CFG function with bounded fuel starting at block `cur`. -/
def execFunc (orc : ExecOracle) (blocks : BlockId → Option BasicBlock) :
    Nat → BlockId → ExecState → FuncRes
  | 0, _, _ => .outOfFuel
  | fuel + 1, cur, st =>
      match blocks cur with
      | none => .trapped
      | some blk =>
          match execInstrs orc st blk.body with
          | .trap => .trapped
          | .ok st1 =>
              match blk.term with
              | .jmp target copies =>
                  let st2 := { st1 with env := applyPhiCopies st1.env copies }
                  execFunc orc blocks fuel target st2
              | .brIf cond tBlk fBlk =>
                  match st1.env cond with
                  | some (.vI64 cv) =>
                      let next := if cv != 0 then tBlk else fBlk
                      execFunc orc blocks fuel next st1
                  | _ => .trapped
              | .ret v =>
                  match st1.env v with
                  | some rv => .returned rv st1.heap st1.trace
                  | none    => .trapped
              | .tailCallDirect sym args =>
                  match evalArgs st1.env args with
                  | some vs => .tailCalled { sym := sym, args := vs } st1.heap st1.trace
                  | none    => .trapped
              | .tailCallIndirect fnPtr args =>
                  match st1.env fnPtr, evalArgs st1.env args with
                  | some (.vI64 ptrW), some vs =>
                      match orc.call.symOfCodePtr ptrW with
                      | some sym => .tailCalled { sym := sym, args := vs } st1.heap st1.trace
                      | none     => .trapped
                  | _, _ => .trapped

/-! ============================================================================
    Part 3: Closure & Indirect-Call Devirtualization Soundness
            (`zed/selfhost/stage1_driver/ir_opt_devirt.zed`)
    ============================================================================ -/

/-- Allocation classification matching `classify_non_escaping_alloc` (`0, 1, 2, 3`)
    in `zed/selfhost/stage1_driver/ir_opt_devirt.zed`:
    - `escapingUnknown` (`0`): escaping or unknown allocation
    - `nonEscBox`       (`1`): non-escaping `s1_box_alloc*`/`zed_s1_alloc`
    - `nonEscPair`      (`2`): non-escaping `s1_box_pair*` (arg0 = code pointer)
    - `escPair`         (`3`): escaping `s1_box_pair*` (v18b extension) -/
inductive AllocClass where
  | escapingUnknown : AllocClass
  | nonEscBox       : AllocClass
  | nonEscPair      : AllocClass
  | escPair         : AllocClass
  deriving DecidableEq, Repr

/-- `true` iff the allocation is non-escaping (`1` or `2`). -/
def AllocClass.isNonEsc : AllocClass → Bool
  | .nonEscBox  => true
  | .nonEscPair => true
  | _           => false

/-- `true` iff the allocation is a `s1_box_pair*` (`2` or `3`), initializing slot 0 directly. -/
def AllocClass.isPair : AllocClass → Bool
  | .nonEscPair => true
  | .escPair    => true
  | _           => false

/-- Byte-overlap predicate for 8-byte slot 0 (`[base + 0 .. base + 7]`):
    matches `off > -8 && off < 8` (`DV_K[#word_bytes] = 8`) in `is_clobber_for_base`. -/
def overlapsSlot0 (off : Offset) : Bool :=
  decide (off > -8 ∧ off < 8)

theorem overlapsSlot0_zero : overlapsSlot0 0 = true := by decide
theorem overlapsSlot0_eight : overlapsSlot0 8 = false := by decide
theorem overlapsSlot0_neg_eight : overlapsSlot0 (-8) = false := by decide
theorem overlapsSlot0_rcHeader : overlapsSlot0 rcHeaderOff = false := by decide
theorem overlapsSlot0_four : overlapsSlot0 4 = true := by decide

/-- Exact clobber predicate matching `is_clobber_for_base` in `ir_opt_devirt.zed` (v18b):
    - `storeI64`/`storeF64`: if `stBase == baseReg` then `overlapsSlot0 off` else `!nonEsc`
    - `wipeI`: `stBase == baseReg || !nonEsc`
    - `rcDup` / `intRcGuard` / `roExtCall`: NEVER a clobber (even for escaping `s1_box_pair*`!)
    - `mutExtCall` / `callDirect` / `callIndirect`: `!nonEsc`
    - All other pure/load/alloc instructions: `false`. -/
def isClobberForBase (baseReg : Reg) (nonEsc : Bool) : Instr → Bool
  | .storeI64 stBase off _ => if stBase == baseReg then overlapsSlot0 off else !nonEsc
  | .storeF64 stBase off _ => if stBase == baseReg then overlapsSlot0 off else !nonEsc
  | .wipeI stBase          => (stBase == baseReg) || !nonEsc
  | .mutExtCall _ _ _      => !nonEsc
  | .callDirect _ _ _      => !nonEsc
  | .callIndirect _ _ _    => !nonEsc
  | .rcDup _               => false
  | .intRcGuard _          => false
  | .roExtCall _ _ _       => false
  | _                      => false

/-- Call framing property for a non-escaping local allocation `a`: any callee that does not
    receive `vPtr a` among its arguments cannot mutate slot 0 of `a`. -/
def CallFrameForAddr (orc : ExecOracle) (a : Addr) : Prop :=
  (∀ sym vs h rv h', orc.call.evalCall sym vs h = some (rv, h') →
    (∀ v ∈ vs, v ≠ .vPtr a) → h'.read a 0 = h.read a 0) ∧
  (∀ sym vs h rv h', orc.call.evalMutExt sym vs h = some (rv, h') →
    (∀ v ∈ vs, v ≠ .vPtr a) → h'.read a 0 = h.read a 0)

/-- Helper: if `baseReg ∉ args` and every other register does not hold `vPtr a`,
    then `evalArgs st.env args` contains no `vPtr a`. -/
theorem evalArgs_no_ptr (env : RegEnv) (baseReg : Reg) (a : Addr) (args : List Reg) (vs : List Val)
    (hnoalias : ∀ r a', r ≠ baseReg → env r = some (.vPtr a') → a' ≠ a)
    (hnotmem : baseReg ∉ args)
    (heval : evalArgs env args = some vs) :
    ∀ v ∈ vs, v ≠ .vPtr a := by
  induction args generalizing vs with
  | nil =>
    simp [evalArgs] at heval
    subst heval
    intro v hv; cases hv
  | cons r rs ih =>
    simp only [evalArgs, bind, Option.bind] at heval
    cases hr : env r with
    | none => simp [hr] at heval
    | some vr =>
      simp only [hr] at heval
      cases hrs : evalArgs env rs with
      | none => simp [hrs] at heval
      | some vrs =>
        simp only [hrs, pure, Option.some.injEq] at heval
        subst heval
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq =>
          subst heq
          intro hptr
          subst hptr
          have hne : r ≠ baseReg := fun h => hnotmem (h ▸ List.mem_cons_self ..)
          exact hnoalias r a hne hr rfl
        | inr htl =>
          exact ih vrs (fun hm => hnotmem (List.mem_cons_of_mem r hm)) hrs v htl

/-- Returns `true` iff `ins` does not pass `baseReg` as a call argument (part of
    `base_is_non_escaping` in `ir_opt_devirt.zed`). -/
def instrDoesNotEscapeBase (baseReg : Reg) : Instr → Bool
  | .mutExtCall _ _ args   => !args.contains baseReg
  | .callDirect _ _ args   => !args.contains baseReg
  | .callIndirect _ _ args => !args.contains baseReg
  | _                      => true

/-- Core single-step slot-0 preservation theorem: any instruction with
    `isClobberForBase baseReg nonEsc ins = false` (and non-escaping call framing when
    `nonEsc = true`) leaves `heap.read a 0` completely unchanged! -/
theorem execInstr_non_clobber_preserves_slot0
    (orc : ExecOracle) (st st' : ExecState) (baseReg : Reg) (a : Addr) (nonEsc : Bool) (ins : Instr)
    (hbase : st.env baseReg = some (.vPtr a))
    (halt  : a < st.heap.nextAddr)
    (hnoalias : nonEsc = true → ∀ r a', r ≠ baseReg → st.env r = some (.vPtr a') → a' ≠ a)
    (hframe : nonEsc = true → CallFrameForAddr orc a)
    (hnoesc : nonEsc = true → instrDoesNotEscapeBase baseReg ins = true)
    (hnoclob : isClobberForBase baseReg nonEsc ins = false)
    (hexec : execInstr orc st ins = .ok st') :
    st'.heap.read a 0 = st.heap.read a 0 := by
  cases ins with
  | constI64 d imm =>
    simp [execInstr] at hexec; subst hexec; rfl
  | addI64 d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | subI64 d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | mulI64 d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | shlI64 d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | shrI64 d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | bitAndI64 d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | cmpI64 d cc x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy => subst hexec; rfl
  | f64FromBitsI d s =>
    simp only [execInstr] at hexec
    cases hm : (st.env s >>= f64FromBits) <;> simp [hm] at hexec
    case some v => subst hexec; rfl
  | f64ToBitsI d s =>
    simp only [execInstr] at hexec
    cases hm : (st.env s >>= f64ToBits) <;> simp [hm] at hexec
    case some v => subst hexec; rfl
  | f64Alu d op x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vF64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vF64 uy => subst hexec; rfl
  | fcmpI d cc x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vF64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vF64 uy => subst hexec; rfl
  | selectI d c tv fv =>
    simp only [execInstr] at hexec
    cases hc : st.env c with
    | none => simp [hc] at hexec
    | some vc =>
      cases vc <;> simp [hc] at hexec
      case vI64 cv =>
        cases ht : st.env tv with
        | none => simp [ht] at hexec
        | some v1 =>
          cases hf : st.env fv with
          | none => simp [hf] at hexec
          | some v2 =>
            simp [ht, hf] at hexec; subst hexec; rfl
  | loadI64 d b off =>
    simp only [execInstr] at hexec
    cases hb : st.env b with
    | none => simp [hb] at hexec
    | some vb =>
      cases vb <;> simp [hb] at hexec
      case vPtr pa =>
        cases hr : st.heap.read pa off <;> simp [hr] at hexec
        case some w => subst hexec; rfl
  | loadF64 d b off =>
    simp only [execInstr] at hexec
    cases hb : st.env b with
    | none => simp [hb] at hexec
    | some vb =>
      cases vb <;> simp [hb] at hexec
      case vPtr pa =>
        cases hr : st.heap.read pa off <;> simp [hr] at hexec
        case some w => subst hexec; rfl
  | storeI64 stBase off v =>
    simp only [execInstr] at hexec
    cases hb : st.env stBase with
    | none => simp [hb] at hexec
    | some vb =>
      cases vb <;> simp [hb] at hexec
      case vPtr pa =>
        cases hv : st.env v with
        | none => simp [hv] at hexec
        | some vv =>
          cases vv <;> simp [hv] at hexec
          case vI64 w =>
            split at hexec <;> simp at hexec
            subst hexec
            simp only [isClobberForBase] at hnoclob
            by_cases heq : stBase = baseReg
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte] at hnoclob
              have hpa : pa = a := by
                rw [hbase] at hb
                injection hb with h1
                injection h1 with h2
                exact h2.symm
              subst hpa
              have hoff : (0 : Offset) ≠ off := by
                intro h0; subst h0; simp [overlapsSlot0] at hnoclob
              exact Heap.read_write_other_off st.heap pa off 0 w hoff
            · have hbeq : (stBase == baseReg) = false := beq_false_of_ne heq
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hnoclob
              have hne : a ≠ pa := Ne.symm (hnoalias hnoclob stBase pa heq hb)
              exact Heap.read_write_other_addr st.heap pa a off 0 w hne
  | storeF64 stBase off v =>
    simp only [execInstr] at hexec
    cases hb : st.env stBase with
    | none => simp [hb] at hexec
    | some vb =>
      cases vb <;> simp [hb] at hexec
      case vPtr pa =>
        cases hv : st.env v with
        | none => simp [hv] at hexec
        | some vv =>
          cases vv <;> simp [hv] at hexec
          case vF64 w =>
            split at hexec <;> simp at hexec
            subst hexec
            simp only [isClobberForBase] at hnoclob
            by_cases heq : stBase = baseReg
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte] at hnoclob
              have hpa : pa = a := by
                rw [hbase] at hb
                injection hb with h1
                injection h1 with h2
                exact h2.symm
              subst hpa
              have hoff : (0 : Offset) ≠ off := by
                intro h0; subst h0; simp [overlapsSlot0] at hnoclob
              exact Heap.read_write_other_off st.heap pa off 0 w hoff
            · have hbeq : (stBase == baseReg) = false := beq_false_of_ne heq
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hnoclob
              have hne : a ≠ pa := Ne.symm (hnoalias hnoclob stBase pa heq hb)
              exact Heap.read_write_other_addr st.heap pa a off 0 w hne
  | boxPairAlloc d cp ev =>
    simp only [execInstr] at hexec
    cases hc : st.env cp with
    | none => simp [hc] at hexec
    | some vc =>
      cases vc <;> simp [hc] at hexec
      case vI64 cpw =>
        cases he : st.env ev with
        | none => simp [he] at hexec
        | some ve =>
          cases ve <;> simp [he] at hexec
          case vI64 evw =>
            subst hexec
            exact Heap.allocBoxPair_read_other st.heap cpw evw a 0 (Nat.ne_of_lt halt)
  | boxAlloc d =>
    simp only [execInstr, StepRes.ok.injEq] at hexec
    subst hexec
    exact Heap.allocBoxPair_read_other st.heap 0 0 a 0 (Nat.ne_of_lt halt)
  | rcDup b =>
    simp only [execInstr] at hexec
    cases hb : st.env b with
    | none => simp [hb] at hexec
    | some vb =>
      cases vb <;> simp [hb] at hexec
      case vPtr pa =>
        subst hexec
        exact Heap.read_rcDup_payload st.heap pa a 0 (by decide)
  | intRcGuard _ =>
    simp [execInstr] at hexec; subst hexec; rfl
  | roExtCall d sym args =>
    simp only [execInstr] at hexec
    cases ha : evalArgs st.env args with
    | none => simp [ha] at hexec
    | some vs =>
      cases hr : orc.call.evalRoExt sym vs st.heap <;> simp [ha, hr] at hexec
      case some rv => subst hexec; rfl
  | mutExtCall d sym args =>
    simp only [isClobberForBase, Bool.not_eq_false'] at hnoclob
    simp only [execInstr] at hexec
    cases ha : evalArgs st.env args with
    | none => simp [ha] at hexec
    | some vs =>
      cases hr : orc.call.evalMutExt sym vs st.heap with
      | none => simp [ha, hr] at hexec
      | some p =>
        simp [ha, hr] at hexec
        subst hexec
        have hnotc : baseReg ∉ args := by
          have h1 := hnoesc hnoclob
          simp only [instrDoesNotEscapeBase, Bool.not_eq_true'] at h1
          intro hmem
          have hc : args.contains baseReg = true := List.contains_iff_mem.mpr hmem
          rw [hc] at h1; exact Bool.false_ne_true h1.symm
        have hnoptr := evalArgs_no_ptr st.env baseReg a args vs (hnoalias hnoclob) hnotc ha
        exact (hframe hnoclob).2 sym vs st.heap p.1 p.2 hr hnoptr
  | divS d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy =>
            split at hexec <;> simp at hexec
            subst hexec; rfl
  | modS d x y =>
    simp only [execInstr] at hexec
    cases hx : st.env x with
    | none => simp [hx] at hexec
    | some vx =>
      cases vx <;> simp [hx] at hexec
      case vI64 ux =>
        cases hy : st.env y with
        | none => simp [hy] at hexec
        | some vy =>
          cases vy <;> simp [hy] at hexec
          case vI64 uy =>
            split at hexec <;> simp at hexec
            subst hexec; rfl
  | wipeI stBase =>
    simp only [execInstr] at hexec
    cases hb : st.env stBase with
    | none => simp [hb] at hexec
    | some vb =>
      cases vb <;> simp [hb] at hexec
      case vPtr pa =>
        subst hexec
        simp only [isClobberForBase, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false'] at hnoclob
        have hne : a ≠ pa := Ne.symm (hnoalias hnoclob.2 stBase pa hnoclob.1 hb)
        unfold Heap.wipe
        rw [Heap.read_write_other_addr _ pa a 8 0 0 hne, Heap.read_write_other_addr _ pa a 0 0 0 hne]
  | callDirect d sym args =>
    simp only [isClobberForBase, Bool.not_eq_false'] at hnoclob
    simp only [execInstr] at hexec
    cases ha : evalArgs st.env args with
    | none => simp [ha] at hexec
    | some vs =>
      cases hr : orc.call.evalCall sym vs st.heap with
      | none => simp [ha, hr] at hexec
      | some p =>
        simp [ha, hr] at hexec
        subst hexec
        have hnotc : baseReg ∉ args := by
          have h1 := hnoesc hnoclob
          simp only [instrDoesNotEscapeBase, Bool.not_eq_true'] at h1
          intro hmem
          have hc : args.contains baseReg = true := List.contains_iff_mem.mpr hmem
          rw [hc] at h1; exact Bool.false_ne_true h1.symm
        have hnoptr := evalArgs_no_ptr st.env baseReg a args vs (hnoalias hnoclob) hnotc ha
        exact (hframe hnoclob).1 sym vs st.heap p.1 p.2 hr hnoptr
  | callIndirect d fnPtr args =>
    simp only [isClobberForBase, Bool.not_eq_false'] at hnoclob
    simp only [execInstr] at hexec
    cases hf : st.env fnPtr with
    | none => simp [hf] at hexec
    | some vf =>
      cases vf <;> simp [hf] at hexec
      case vI64 ptrW =>
        cases ha : evalArgs st.env args with
        | none => simp [ha] at hexec
        | some vs =>
          cases hs : orc.call.symOfCodePtr ptrW with
          | none => simp [ha, hs] at hexec
          | some sym =>
            cases hr : orc.call.evalCall sym vs st.heap with
            | none => simp [ha, hs, hr] at hexec
            | some p =>
              simp [ha, hs, hr] at hexec
              subst hexec
              have hnotc : baseReg ∉ args := by
                have h1 := hnoesc hnoclob
                simp only [instrDoesNotEscapeBase, Bool.not_eq_true'] at h1
                intro hmem
                have hc : args.contains baseReg = true := List.contains_iff_mem.mpr hmem
                rw [hc] at h1; exact Bool.false_ne_true h1.symm
              have hnoptr := evalArgs_no_ptr st.env baseReg a args vs (hnoalias hnoclob) hnotc ha
              exact (hframe hnoclob).1 sym vs st.heap p.1 p.2 hr hnoptr

/-- Result of backward slot-0 scan matching `ScanRes` (`kind ∈ {0, 1, 2, -1}`) in `ir_opt_devirt.zed`. -/
inductive ScanRes where
  | clean        : ScanRes
  | foundVal     (valReg : Reg) : ScanRes
  | reachedParam : ScanRes
  | clobbered    : ScanRes
  deriving DecidableEq, Repr

/-- Backward scan of an instruction sequence (provided in reverse order, from just before
    the load back to block start) for a slot-0 definition or clobber of `baseReg`. -/
def scanRevForSlot0 (baseReg : Reg) (cls : AllocClass) : List Instr → ScanRes
  | [] => .clean
  | ins :: rest =>
      match ins with
      | .boxPairAlloc d cp _ =>
          if d == baseReg then
            if cls.isPair then .foundVal cp else .clobbered
          else scanRevForSlot0 baseReg cls rest
      | .boxAlloc d =>
          if d == baseReg then .clobbered else scanRevForSlot0 baseReg cls rest
      | .storeI64 stBase 0 valReg =>
          if stBase == baseReg then .foundVal valReg
          else if isClobberForBase baseReg cls.isNonEsc ins then .clobbered
          else scanRevForSlot0 baseReg cls rest
      | _ =>
          if isClobberForBase baseReg cls.isNonEsc ins then .clobbered
          else scanRevForSlot0 baseReg cls rest

/-- Direct-call devirtualization soundness (`IR_CALL_INDIRECT` → `IR_CALL`):
    whenever `st.env fnPtr = some (.vI64 ptrW)` and `orc.call.symOfCodePtr ptrW = some sym`,
    rewriting `callIndirect d fnPtr args` to `callDirect d sym args` produces the EXACT same
    `StepRes` (register state, heap, and call trace). -/
theorem devirt_callIndirect_sound (orc : ExecOracle) (st : ExecState)
    (d fnPtr : Reg) (ptrW : UInt64) (sym : SymId) (args : List Reg)
    (hfn  : st.env fnPtr = some (.vI64 ptrW))
    (hsym : orc.call.symOfCodePtr ptrW = some sym) :
    execInstr orc st (.callIndirect d fnPtr args) =
    execInstr orc st (.callDirect d sym args) := by
  simp only [execInstr, hfn]
  cases evalArgs st.env args <;> simp [hsym]

/-- Tail-call devirtualization soundness (`IR_TAIL_CALL_INDIRECT` → `IR_TAIL_CALL`):
    whenever `st.env fnPtr = some (.vI64 ptrW)` and `orc.call.symOfCodePtr ptrW = some sym`,
    replacing `tailCallIndirect fnPtr args` with `tailCallDirect sym args` in block `cur`
    produces the exact same `FuncRes`. -/
theorem devirt_tailCallIndirect_sound (orc : ExecOracle)
    (blocks : BlockId → Option BasicBlock) (cur : BlockId) (blk : BasicBlock)
    (fuel : Nat) (st st1 : ExecState)
    (fnPtr : Reg) (ptrW : UInt64) (sym : SymId) (args : List Reg)
    (hblk  : blocks cur = some blk)
    (hterm : blk.term = .tailCallIndirect fnPtr args)
    (hbody : execInstrs orc st blk.body = .ok st1)
    (hfn   : st1.env fnPtr = some (.vI64 ptrW))
    (hsym  : orc.call.symOfCodePtr ptrW = some sym) :
    let blocks' : BlockId → Option BasicBlock :=
      fun b => if b == cur then some { blk with term := .tailCallDirect sym args } else blocks b
    execFunc orc blocks' (fuel + 1) cur st = execFunc orc blocks (fuel + 1) cur st := by
  simp only [execFunc, beq_self_eq_true, ↓reduceIte, hblk, hbody, hterm, hfn]
  cases evalArgs st1.env args <;> simp [hsym]

/-- Multi-predecessor PHI-box resolution (`resolve_slot0_phi_base` in `ir_opt_devirt.zed`):
    if every predecessor edge `e` targeting block-param `bp` delivers a closure box whose
    slot-0 holds `ptrW`, then on entry to the merge block from any predecessor `e`,
    `bp`'s slot-0 holds `ptrW`. -/
theorem resolve_slot0_phi_base_sound {Edge : Type}
    (edgeEnv : Edge → RegEnv) (edgeHeap : Edge → Heap) (edgeCopies : Edge → List (Reg × Reg))
    (bp : Reg) (ptrW : UInt64)
    (hpred : ∀ e : Edge, ∃ src a,
      (bp, src) ∈ edgeCopies e ∧
      (∀ p ∈ edgeCopies e, p.1 = bp → p.2 = src) ∧
      edgeEnv e src = some (.vPtr a) ∧
      (edgeHeap e).read a 0 = some ptrW) :
    ∀ e : Edge, ∃ a,
      applyPhiCopies (edgeEnv e) (edgeCopies e) bp = some (.vPtr a) ∧
      (edgeHeap e).read a 0 = some ptrW := by
  intro e
  rcases hpred e with ⟨src, a, hmem, huniq, hsrc, hslot⟩
  exact ⟨a, applyPhiCopies_lookup (edgeEnv e) (edgeCopies e) bp src (.vPtr a) hsrc hmem huniq, hslot⟩


/-! ============================================================================
    Part 4: CFG Simplification — Jump-Threading, PHI Trampoline Collapse, and
            Multi-Use Branch `IR_CMP` Cloning Soundness
            (`ir_opt_cfg_simplify.zed` & `cfg_clone_multi_br_cmps`)
    ============================================================================ -/

/-- Looks up the source register assigned to `r` by a parallel PHI copy list `copies`,
    defaulting to `r` itself if `r` is not overwritten by `copies`. -/
def phiSrcOrSelf (copies : List (Reg × Reg)) (r : Reg) : Reg :=
  match copies.find? (fun p => p.1 == r) with
  | some p => p.2
  | none   => r

/-- Composes two sequential parallel PHI copy lists (`P -> T` with `c1`, then `T -> D` with `c2`)
    for PHI trampoline collapse: each `(d, s) ∈ c2` reads `phiSrcOrSelf c1 s` directly from `P`. -/
def composePhiCopies (c1 c2 : List (Reg × Reg)) : List (Reg × Reg) :=
  c2.map (fun (d, s) => (d, phiSrcOrSelf c1 s))

/-- Helper: if `c1` has unique destination registers and `srcEnv` defines all sources in `c1`,
    then `applyPhiCopies srcEnv c1 r = srcEnv (phiSrcOrSelf c1 r)`. -/
theorem applyPhiCopies_eq_phiSrcOrSelf (srcEnv : RegEnv) (c1 : List (Reg × Reg)) (r : Reg)
    (huniq : ∀ p q, p ∈ c1 → q ∈ c1 → p.1 = q.1 → p.2 = q.2)
    (hdef : ∀ p ∈ c1, (srcEnv p.2).isSome = true) :
    applyPhiCopies srcEnv c1 r = srcEnv (phiSrcOrSelf c1 r) := by
  unfold phiSrcOrSelf
  cases hfind : c1.find? (fun p => p.1 == r) with
  | none =>
    have hnot : ∀ p ∈ c1, p.1 ≠ r := by
      intro p hp heq
      have hf := List.find?_eq_none.mp hfind p hp
      simp [heq] at hf
    exact applyPhiCopies_untouched srcEnv c1 r hnot
  | some p =>
    have hmem : p ∈ c1 := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = r := by
      have h := List.find?_some hfind
      exact beq_iff_eq.mp h
    have hsome : (srcEnv p.2).isSome = true := hdef p hmem
    cases hval : srcEnv p.2 with
    | none => simp [hval] at hsome
    | some v =>
      have hp_eq : (r, p.2) ∈ c1 := by
        cases p with
        | mk d s =>
          simp only at hp1
          subst hp1
          exact hmem
      have hu : ∀ q ∈ c1, q.1 = r → q.2 = p.2 := by
        intro q hq hq1
        exact huniq q (r, p.2) hq hp_eq hq1
      exact applyPhiCopies_lookup srcEnv c1 r p.2 v hval hp_eq hu

/-- PHI Trampoline Collapse Soundness (`ir_opt_cfg_simplify.zed`):
    for every register `d` targeted by `c2` (with unique destinations in `c1` and `c2`),
    applying `c1` then `c2` produces the EXACT same value in `d` as applying `composePhiCopies c1 c2`
    in one step directly from `srcEnv`! -/
theorem phi_trampoline_collapse_sound (srcEnv : RegEnv) (c1 c2 : List (Reg × Reg))
    (d s : Reg)
    (huniq1 : ∀ p q, p ∈ c1 → q ∈ c1 → p.1 = q.1 → p.2 = q.2)
    (hdef1  : ∀ p ∈ c1, (srcEnv p.2).isSome = true)
    (hmem2  : (d, s) ∈ c2)
    (huniq2 : ∀ q ∈ c2, q.1 = d → q.2 = s)
    (hdefS  : ∃ v, srcEnv (phiSrcOrSelf c1 s) = some v) :
    applyPhiCopies (applyPhiCopies srcEnv c1) c2 d =
    applyPhiCopies srcEnv (composePhiCopies c1 c2) d := by
  rcases hdefS with ⟨v, hv⟩
  have hmid : applyPhiCopies srcEnv c1 s = some v := by
    rw [applyPhiCopies_eq_phiSrcOrSelf srcEnv c1 s huniq1 hdef1, hv]
  have hlhs : applyPhiCopies (applyPhiCopies srcEnv c1) c2 d = some v :=
    applyPhiCopies_lookup (applyPhiCopies srcEnv c1) c2 d s v hmid hmem2 huniq2
  have hmemC : (d, phiSrcOrSelf c1 s) ∈ composePhiCopies c1 c2 :=
    List.mem_map.mpr ⟨(d, s), hmem2, rfl⟩
  have huniqC : ∀ q ∈ composePhiCopies c1 c2, q.1 = d → q.2 = phiSrcOrSelf c1 s := by
    intro q hq hq1
    rcases List.mem_map.mp hq with ⟨⟨qd, qs⟩, hqmem, rfl⟩
    simp only at hq1
    have hqs : qs = s := huniq2 (qd, qs) hqmem hq1
    rw [hqs]
  have hrhs : applyPhiCopies srcEnv (composePhiCopies c1 c2) d = some v :=
    applyPhiCopies_lookup srcEnv (composePhiCopies c1 c2) d (phiSrcOrSelf c1 s) v hv hmemC huniqC
  rw [hlhs, hrhs]

/-- Jump-Threading Soundness (`bp; const; cmp; br_if` in `ir_opt_cfg_simplify.zed`):
    when a block `B` has body `[constI64 kReg kVal, cmpI64 cReg cc bp kReg]` and terminator
    `brIf cReg tBlk fBlk` (with `kReg ≠ bp`), entering `B` with `bp = vI64 v` branches to
    `if evalCmpCC cc v kVal then tBlk else fBlk` without trapping and with unchanged heap & trace. -/
theorem jump_threading_bp_const_cmp_sound (orc : ExecOracle)
    (blocks : BlockId → Option BasicBlock)
    (bId tBlk fBlk : BlockId) (bp kReg cReg : Reg) (cc : CmpCC) (v kVal : UInt64)
    (fuel : Nat) (st : ExecState)
    (hblk : blocks bId = some {
      id := bId,
      params := [(bp, .tyI64)],
      body := [.constI64 kReg kVal, .cmpI64 cReg cc bp kReg],
      term := .brIf cReg tBlk fBlk })
    (hne : bp ≠ kReg)
    (hbp : st.env bp = some (.vI64 v)) :
    let st1 : ExecState :=
      { st with env := (st.env.set kReg (.vI64 kVal)).set cReg (.vI64 (boolToU64 (evalCmpCC cc v kVal))) }
    let nextBlk := if evalCmpCC cc v kVal then tBlk else fBlk
    execFunc orc blocks (fuel + 1) bId st = execFunc orc blocks fuel nextBlk st1 := by
  simp only [execFunc, hblk, execInstrs, execInstr]
  have hbp1 : (st.env.set kReg (.vI64 kVal)) bp = some (.vI64 v) := by
    rw [RegEnv.set_other st.env kReg bp (.vI64 kVal) hne, hbp]
  have hk1 : (st.env.set kReg (.vI64 kVal)) kReg = some (.vI64 kVal) :=
    RegEnv.set_same st.env kReg (.vI64 kVal)
  simp only [hbp1, hk1, RegEnv.set_same, boolToU64_ne_zero]

/-- Multi-Use Branch `IR_CMP` Cloning Soundness (`cfg_clone_multi_br_cmps` in
    `ir_opt_cfg_devirt_ext.zed`):
    when `cmpI64 origC cc x y` was previously computed and neither `x` nor `y` was overwritten
    (so `st.env origC = some (.vI64 (boolToU64 (evalCmpCC cc vx vy)))` with `st.env x = some (.vI64 vx)`
    and `st.env y = some (.vI64 vy)`), cloning `cmpI64 freshC cc x y` directly before
    `brIf freshC tBlk fBlk` selects the EXACT same branch target (`tBlk` or `fBlk`) without
    trapping and leaves heap, trace, and all registers `≠ freshC` identical! -/
theorem clone_multi_br_cmp_sound (orc : ExecOracle) (st : ExecState)
    (origC freshC x y : Reg) (cc : CmpCC) (vx vy : UInt64)
    (tBlk fBlk : BlockId)
    (hx : st.env x = some (.vI64 vx))
    (hy : st.env y = some (.vI64 vy))
    (hc : st.env origC = some (.vI64 (boolToU64 (evalCmpCC cc vx vy)))) :
    ∃ st',
      execInstr orc st (.cmpI64 freshC cc x y) = .ok st' ∧
      st'.heap = st.heap ∧
      st'.trace = st.trace ∧
      (∀ r, r ≠ freshC → st'.env r = st.env r) ∧
      (match st'.env freshC with
       | some (.vI64 cv) => (if cv != 0 then tBlk else fBlk)
       | _ => fBlk) =
      (match st.env origC with
       | some (.vI64 cv) => (if cv != 0 then tBlk else fBlk)
       | _ => fBlk) := by
  refine ⟨{ st with env := st.env.set freshC (.vI64 (boolToU64 (evalCmpCC cc vx vy))) },
    ?_, rfl, rfl, ?_, ?_⟩
  · exact execInstr_cmpI64_never_traps orc st freshC cc x y vx vy hx hy
  · intro r hne
    exact RegEnv.set_other st.env freshC r _ hne
  · simp only [RegEnv.set_same, hc]

/-! ============================================================================
    Part 5: Correlated Branch Fact Propagation & Bounded Unsigned `<u` (`CC_B`)
            `IR_AND` Guard Subsumption (`ir_opt_corr_branch.zed` & `ext_subsume_and_leaves`)
    ============================================================================ -/

/-- Dominator-scoped boolean/comparison fact recorded along a single-predecessor `IR_BR_IF` edge
    in `ir_opt_corr_branch.zed`. -/
inductive BranchFact where
  | isTrue   (r : Reg) : BranchFact
  | isFalse  (r : Reg) : BranchFact
  | cmpTrue  (cc : CmpCC) (a b : Reg) : BranchFact
  | cmpFalse (cc : CmpCC) (a b : Reg) : BranchFact
  deriving DecidableEq, Repr

/-- Denotational validity of a `BranchFact` in a register environment `env`. -/
def factHolds (env : RegEnv) : BranchFact → Prop
  | .isTrue r        => ∃ u, env r = some (.vI64 u) ∧ (u != 0) = true
  | .isFalse r       => env r = some (.vI64 0)
  | .cmpTrue cc a b  => ∃ x y, env a = some (.vI64 x) ∧ env b = some (.vI64 y) ∧ evalCmpCC cc x y = true
  | .cmpFalse cc a b => ∃ x y, env a = some (.vI64 x) ∧ env b = some (.vI64 y) ∧ evalCmpCC cc x y = false

/-- Registers mentioned by a `BranchFact`. -/
def BranchFact.regs : BranchFact → List Reg
  | .isTrue r        => [r]
  | .isFalse r       => [r]
  | .cmpTrue _ a b   => [a, b]
  | .cmpFalse _ a b  => [a, b]

/-- Any instruction that does not overwrite the registers of `fact` preserves `factHolds`. -/
theorem factHolds_preserved_by_instr (orc : ExecOracle) (st st' : ExecState)
    (ins : Instr) (fact : BranchFact)
    (hexec : execInstr orc st ins = .ok st')
    (hdisj : ∀ r ∈ fact.regs, ins.dst? ≠ some r)
    (hhold : factHolds st.env fact) :
    factHolds st'.env fact := by
  cases fact with
  | isTrue r =>
    rcases hhold with ⟨u, hr, hnz⟩
    refine ⟨u, ?_, hnz⟩
    rw [execInstr_preserves_other_reg orc st st' ins r hexec (hdisj r (List.mem_cons_self ..)), hr]
  | isFalse r =>
    simp only [factHolds] at *
    rw [execInstr_preserves_other_reg orc st st' ins r hexec (hdisj r (List.mem_cons_self ..)), hhold]
  | cmpTrue cc a b =>
    rcases hhold with ⟨x, y, ha, hb, hcmp⟩
    refine ⟨x, y, ?_, ?_, hcmp⟩
    · rw [execInstr_preserves_other_reg orc st st' ins a hexec (hdisj a (by simp [BranchFact.regs])), ha]
    · rw [execInstr_preserves_other_reg orc st st' ins b hexec (hdisj b (by simp [BranchFact.regs])), hb]
  | cmpFalse cc a b =>
    rcases hhold with ⟨x, y, ha, hb, hcmp⟩
    refine ⟨x, y, ?_, ?_, hcmp⟩
    · rw [execInstr_preserves_other_reg orc st st' ins a hexec (hdisj a (by simp [BranchFact.regs])), ha]
    · rw [execInstr_preserves_other_reg orc st st' ins b hexec (hdisj b (by simp [BranchFact.regs])), hb]

/-- Swapping operands via `swapCC` preserves `BranchFact.cmpTrue` validity. -/
theorem factHolds_cmpTrue_swap (env : RegEnv) (cc : CmpCC) (a b : Reg)
    (h : factHolds env (.cmpTrue cc a b)) :
    factHolds env (.cmpTrue (swapCC cc) b a) := by
  rcases h with ⟨x, y, ha, hb, hcmp⟩
  exact ⟨y, x, hb, ha, by rw [evalCmpCC_swap, hcmp]⟩

/-- Negating via `negCC` converts `BranchFact.cmpFalse` into `BranchFact.cmpTrue`. -/
theorem factHolds_cmpFalse_to_neg (env : RegEnv) (cc : CmpCC) (a b : Reg)
    (h : factHolds env (.cmpFalse cc a b)) :
    factHolds env (.cmpTrue (negCC cc) a b) := by
  rcases h with ⟨x, y, ha, hb, hcmp⟩
  exact ⟨x, y, ha, hb, by rw [evalCmpCC_neg, hcmp]; rfl⟩

/-- Correlated-branch `IR_SELECT` folding soundness (`ir_opt_corr_branch.zed`):
    - If `factHolds st.env (.isTrue c)` holds, `selectI d c tv fv` evaluates identically to copying `tv`.
    - If `factHolds st.env (.isFalse c)` holds, `selectI d c tv fv` evaluates identically to copying `fv`. -/
theorem corrBranch_fold_select_true (orc : ExecOracle) (st : ExecState)
    (d c tv fv : Reg) (v1 v2 : Val)
    (hf  : factHolds st.env (.isTrue c))
    (htv : st.env tv = some v1)
    (hfv : st.env fv = some v2) :
    execInstr orc st (.selectI d c tv fv) = .ok { st with env := st.env.set d v1 } := by
  rcases hf with ⟨u, hc, hnz⟩
  simp [execInstr, hc, htv, hfv, hnz]

theorem corrBranch_fold_select_false (orc : ExecOracle) (st : ExecState)
    (d c tv fv : Reg) (v1 v2 : Val)
    (hf  : factHolds st.env (.isFalse c))
    (htv : st.env tv = some v1)
    (hfv : st.env fv = some v2) :
    execInstr orc st (.selectI d c tv fv) = .ok { st with env := st.env.set d v2 } := by
  simp only [factHolds] at hf
  simp [execInstr, hf, htv, hfv]

/-- Correlated-branch `IR_BR_IF` folding soundness:
    when `factHolds st.env (.isTrue c)` holds at a dominated block `cur`, replacing
    `brIf c tBlk fBlk` with `jmp tBlk []` preserves exact `execFunc` semantics. -/
theorem corrBranch_fold_brIf_true (orc : ExecOracle)
    (blocks : BlockId → Option BasicBlock) (cur tBlk fBlk : BlockId) (blk : BasicBlock)
    (c : Reg) (fuel : Nat) (st st1 : ExecState)
    (hblk  : blocks cur = some blk)
    (hterm : blk.term = .brIf c tBlk fBlk)
    (hbody : execInstrs orc st blk.body = .ok st1)
    (hf    : factHolds st1.env (.isTrue c)) :
    let blocks' : BlockId → Option BasicBlock :=
      fun b => if b == cur then some { blk with term := .jmp tBlk [] } else blocks b
    execFunc orc blocks' (fuel + 1) cur st = execFunc orc blocks' fuel tBlk st1 ∧
    execFunc orc blocks (fuel + 1) cur st = execFunc orc blocks fuel tBlk st1 := by
  rcases hf with ⟨u, hc, hnz⟩
  constructor
  · simp only [execFunc, beq_self_eq_true, ↓reduceIte, hbody, applyPhiCopies, List.foldl_nil]
  · simp only [execFunc, hblk, hbody, hterm, hc, hnz, ↓reduceIte]

/-! ### Bounded Unsigned `<u` (`CC_B`) `IR_AND` Guard Subsumption (`LIM28` Algebra) -/

/-- Exact upper bound `LIM28 = 2^28 = 268435456` from `ir_opt_cfg_devirt_ext.zed` line 34. -/
def LIM28 : Nat := 268435456

/-- No-wraparound theorem for bounded linear index expressions `b + m * s` in 64-bit unsigned
    arithmetic (matching `mark_bounded_terms` + `decomp_lhs` with ≤ 4 steps × scale ≤ 16,
    so `m ≤ 64`, `b < LIM28`, `s < LIM28`). -/
theorem bounded_linear_lt_u64_max (b s : UInt64) (m : Nat)
    (hb : b.toNat < LIM28) (hs : s.toNat < LIM28) (hm : m ≤ 64) :
    b.toNat + m * s.toNat < 2 ^ 64 := by
  unfold LIM28 at hb hs
  have h1 : m * s.toNat ≤ 64 * 268435456 := Nat.mul_le_mul hm (Nat.le_of_lt hs)
  omega

/-- Exact non-wrapping `UInt64` addition of `b + (UInt64.ofNat m) * s` under the `LIM28` bound. -/
theorem bounded_linear_u64_toNat (b s : UInt64) (m : Nat)
    (hb : b.toNat < LIM28) (hs : s.toNat < LIM28) (hm : m ≤ 64) :
    (b + UInt64.ofNat m * s).toNat = b.toNat + m * s.toNat := by
  have htot : b.toNat + m * s.toNat < 2 ^ 64 := bounded_linear_lt_u64_max b s m hb hs hm
  have hm_lt : m < 2 ^ 64 := by omega
  have hms_lt : m * s.toNat < 2 ^ 64 := by omega
  have hm_eq : (UInt64.ofNat m).toNat = m := by
    change m % 2 ^ 64 = m
    exact Nat.mod_eq_of_lt hm_lt
  have hmul : (UInt64.ofNat m * s).toNat = m * s.toNat := by
    rw [UInt64.toNat_mul, hm_eq, Nat.mod_eq_of_lt hms_lt]
  rw [UInt64.toNat_add, hmul, Nat.mod_eq_of_lt htot]

/-- Core Unsigned `<u` (`CC_B`) Guard Subsumption Theorem (`ext_subsume_and_leaves`):
    under `b < LIM28`, `s < LIM28`, `m1 ≤ m2 ≤ 64`, for ANY upper limit `L : UInt64`:
      `(b + m1 * s <u L) && (b + m2 * s <u L) = (b + m2 * s <u L)`.
    Hence the weaker guard `b + m1 * s <u L` is 100% redundant and safely eliminated! -/
theorem ult_subsumption_sound (b s L : UInt64) (m1 m2 : Nat)
    (hb : b.toNat < LIM28) (hs : s.toNat < LIM28)
    (hle : m1 ≤ m2) (hm2 : m2 ≤ 64) :
    (evalCmpCC .ult (b + UInt64.ofNat m1 * s) L &&
     evalCmpCC .ult (b + UInt64.ofNat m2 * s) L) =
    evalCmpCC .ult (b + UInt64.ofNat m2 * s) L := by
  have h1 : (b + UInt64.ofNat m1 * s).toNat = b.toNat + m1 * s.toNat :=
    bounded_linear_u64_toNat b s m1 hb hs (Nat.le_trans hle hm2)
  have h2 : (b + UInt64.ofNat m2 * s).toNat = b.toNat + m2 * s.toNat :=
    bounded_linear_u64_toNat b s m2 hb hs hm2
  have hmono : b.toNat + m1 * s.toNat ≤ b.toNat + m2 * s.toNat :=
    Nat.add_le_add_left (Nat.mul_le_mul_right s.toNat hle) b.toNat
  simp only [evalCmpCC, h1, h2]
  by_cases hlt2 : b.toNat + m2 * s.toNat < L.toNat
  · have hlt1 : b.toNat + m1 * s.toNat < L.toNat := Nat.lt_of_le_of_lt hmono hlt2
    simp [hlt1, hlt2]
  · simp [hlt2]

/-- Specialized zero-offset subsumption: `b <u L` is subsumed by `b + m2 * s <u L`
    (matching branch `s1 == -1 && m1 == 0 && s2 >= 0 && m2 >= 1` in `ext_subsume_and_leaves`). -/
theorem ult_subsumption_base_zero_sound (b s L : UInt64) (m2 : Nat)
    (hb : b.toNat < LIM28) (hs : s.toNat < LIM28) (hm2 : m2 ≤ 64) :
    (evalCmpCC .ult b L && evalCmpCC .ult (b + UInt64.ofNat m2 * s) L) =
    evalCmpCC .ult (b + UInt64.ofNat m2 * s) L := by
  have h := ult_subsumption_sound b s L 0 m2 hb hs (Nat.zero_le m2) hm2
  have hadd : b + UInt64.ofNat 0 * s = b := by simp
  rw [hadd] at h
  exact h

/-- Abstract `IR_AND` guard leaf for formalizing `dedup_and_leaves` & `ext_subsume_and_leaves`. -/
inductive AndLeaf where
  | constBool (b : Bool) : AndLeaf
  | cmpLeaf   (cc : CmpCC) (a b : Reg) : AndLeaf
  deriving DecidableEq, Repr

/-- Evaluates a single `AndLeaf` under register environment `env` (returns `false` on missing reg). -/
def evalAndLeaf (env : RegEnv) : AndLeaf → Bool
  | .constBool b => b
  | .cmpLeaf cc a b =>
      match env a, env b with
      | some (.vI64 x), some (.vI64 y) => evalCmpCC cc x y
      | _, _ => false

/-- Conjunction of a list of `IR_AND` guard leaves. -/
def evalAndLeaves (env : RegEnv) (lvs : List AndLeaf) : Bool :=
  lvs.all (evalAndLeaf env)

/-- Equivalence predicate between two `AndLeaf`s matching `dedup_and_leaves` in
    `ir_opt_cfg_devirt_ext.zed` (exact equality OR swapped-operand `swapCC` equality). -/
def andLeafEquiv (p v : AndLeaf) : Bool :=
  match p, v with
  | .cmpLeaf pc p0 p1, .cmpLeaf vc v0 v1 =>
      (p0 == v0 && p1 == v1 && pc == vc) ||
      (p0 == v1 && p1 == v0 && swapCC pc == vc)
  | _, _ => p == v

theorem andLeafEquiv_sound (env : RegEnv) (p v : AndLeaf)
    (heq : andLeafEquiv p v = true) :
    evalAndLeaf env p = evalAndLeaf env v := by
  cases p with
  | constBool bp =>
    cases v with
    | constBool bv =>
      simp only [andLeafEquiv, beq_iff_eq, AndLeaf.constBool.injEq] at heq
      subst heq; rfl
    | cmpLeaf _ _ _ => simp [andLeafEquiv] at heq
  | cmpLeaf pc p0 p1 =>
    cases v with
    | constBool _ => simp [andLeafEquiv] at heq
    | cmpLeaf vc v0 v1 =>
      simp only [andLeafEquiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, hcc⟩
      · rfl
      · subst hcc
        simp only [evalAndLeaf]
        cases env p0 with
        | none =>
          cases env p1 with
          | none => rfl
          | some vv1 => cases vv1 <;> rfl
        | some vv0 =>
          cases vv0 with
          | vI64 x =>
            cases env p1 with
            | none => rfl
            | some vv1 =>
              cases vv1 with
              | vI64 y => exact (evalCmpCC_swap pc x y).symm
              | vF64 _ => rfl
              | vPtr _ => rfl
          | vF64 _ =>
            cases env p1 with
            | none => rfl
            | some vv1 => cases vv1 <;> rfl
          | vPtr _ =>
            cases env p1 with
            | none => rfl
            | some vv1 => cases vv1 <;> rfl

/-- Deduplicates `AndLeaf`s (dropping `constBool true` and equivalent duplicates via `andLeafEquiv`). -/
def dedupAndLeavesAux (acc : List AndLeaf) : List AndLeaf → List AndLeaf
  | [] => acc
  | v :: rest =>
      let dropTrue := (v == .constBool true)
      let isDup := acc.any (fun p => andLeafEquiv p v)
      if dropTrue || isDup then dedupAndLeavesAux acc rest
      else dedupAndLeavesAux (acc ++ [v]) rest

def dedupAndLeaves (lvs : List AndLeaf) : List AndLeaf :=
  dedupAndLeavesAux [] lvs

theorem dedupAndLeavesAux_sound (env : RegEnv) (acc lvs : List AndLeaf) :
    evalAndLeaves env (dedupAndLeavesAux acc lvs) =
    (evalAndLeaves env acc && evalAndLeaves env lvs) := by
  induction lvs generalizing acc with
  | nil => simp [dedupAndLeavesAux, evalAndLeaves]
  | cons v rest ih =>
    simp only [dedupAndLeavesAux]
    split
    · rename_i hdrop
      rw [ih]
      simp only [evalAndLeaves, List.all_cons]
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hdrop
      rcases hdrop with rfl | ⟨p, hpmem, heqv⟩
      · simp [evalAndLeaf]
      · have hpeq : evalAndLeaf env p = evalAndLeaf env v := andLeafEquiv_sound env p v heqv
        by_cases hacc : acc.all (evalAndLeaf env) = true
        · have hp : evalAndLeaf env p = true := List.all_eq_true.mp hacc p hpmem
          rw [hpeq] at hp
          simp [hacc, hp]
        · have haccF : acc.all (evalAndLeaf env) = false := Bool.eq_false_iff.mpr hacc
          simp [haccF]
    · rw [ih]
      simp [evalAndLeaves, Bool.and_assoc]

/-- Main `dedupAndLeaves` Soundness Theorem: dropping always-true leaves and
    swapped/identical duplicate comparisons preserves exact boolean conjunction semantics! -/
theorem dedupAndLeaves_sound (env : RegEnv) (lvs : List AndLeaf) :
    evalAndLeaves env (dedupAndLeaves lvs) = evalAndLeaves env lvs := by
  unfold dedupAndLeaves
  rw [dedupAndLeavesAux_sound]
  simp [evalAndLeaves]

/-! ============================================================================
    Part 6: PHI Web Simplification Soundness
            (`zed/selfhost/stage1_driver/ir_opt_phi_simplify.zed`)
    ============================================================================ -/

/-- Abstract single-header loop execution model for PHI-web induction proofs:
    - `initEnv`: register environment upon entering header `H` on iteration `0`
    - `stepBody`: deterministic body transformer inside the loop
    - `backCopies`: parallel PHI copy list on the loop back-edge targeting `H` -/
def iterLoopEnv (stepBody : RegEnv → RegEnv) (backCopies : List (Reg × Reg))
    (initEnv : RegEnv) : Nat → RegEnv
  | 0     => initEnv
  | n + 1 => applyPhiCopies (stepBody (iterLoopEnv stepBody backCopies initEnv n)) backCopies

/-- Loop-Invariant / Self-Referential PHI Collapse Theorem (`ir_opt_phi_simplify.zed`):
    suppose PHI `p` enters header `H` with `initEnv p = initEnv v` (same `ValTy`, dominating `v`),
    `v` is loop-invariant (neither `stepBody` nor `backCopies` modifies `v`),
    `stepBody` does not overwrite `p`, and the back-edge assigns `p := p` OR `p := v`.
    Then on EVERY loop iteration `n : Nat`, `iterLoopEnv ... n p = initEnv v`! -/
theorem invariant_phi_always_eq_dom_val
    (stepBody : RegEnv → RegEnv) (backCopies : List (Reg × Reg))
    (initEnv : RegEnv) (p v : Reg) (valV : Val)
    (hinitV : initEnv v = some valV)
    (hinitP : initEnv p = some valV)
    (hbodyV : ∀ env, stepBody env v = env v)
    (hbodyP : ∀ env, stepBody env p = env p)
    (hbackV : ∀ q ∈ backCopies, q.1 ≠ v)
    (hbackP : ∃ src, (src = p ∨ src = v) ∧
      (p, src) ∈ backCopies ∧
      (∀ q ∈ backCopies, q.1 = p → q.2 = src)) :
    ∀ n : Nat,
      iterLoopEnv stepBody backCopies initEnv n p = some valV ∧
      iterLoopEnv stepBody backCopies initEnv n v = some valV := by
  intro n
  induction n with
  | zero => exact ⟨hinitP, hinitV⟩
  | succ k ih =>
    rcases ih with ⟨ihP, ihV⟩
    rcases hbackP with ⟨src, hsrc_or, hmemP, huniqP⟩
    simp only [iterLoopEnv]
    constructor
    · have hsrcVal : stepBody (iterLoopEnv stepBody backCopies initEnv k) src = some valV := by
        cases hsrc_or with
        | inl hsp => subst hsp; rw [hbodyP, ihP]
        | inr hsv => subst hsv; rw [hbodyV, ihV]
      exact applyPhiCopies_lookup _ backCopies p src valV hsrcVal hmemP huniqP
    · rw [applyPhiCopies_untouched _ backCopies v hbackV, hbodyV, ihV]

/-- Symmetric-Self / Identical-Incoming PHI Deduplication Theorem (`ir_opt_phi_simplify.zed`):
    suppose two same-block PHIs `p1, p2` start with equal values (`initEnv p1 = initEnv p2`),
    neither is overwritten by `stepBody`, and on the back-edge EITHER:
    - both are symmetric self-copies (`(p1, p1) ∈ backCopies ∧ (p2, p2) ∈ backCopies`), OR
    - both read the exact same source register `s` (`(p1, s) ∈ backCopies ∧ (p2, s) ∈ backCopies`).
    Then on EVERY loop iteration `n : Nat`, `iterLoopEnv ... n p1 = iterLoopEnv ... n p2`! -/
theorem symmetric_self_phi_dedup_sound
    (stepBody : RegEnv → RegEnv) (backCopies : List (Reg × Reg))
    (initEnv : RegEnv) (p1 p2 : Reg)
    (hinit  : initEnv p1 = initEnv p2)
    (hdef0  : (initEnv p1).isSome = true)
    (hbody1 : ∀ env, stepBody env p1 = env p1)
    (hbody2 : ∀ env, stepBody env p2 = env p2)
    (hback  :
      ((p1, p1) ∈ backCopies ∧ (∀ q ∈ backCopies, q.1 = p1 → q.2 = p1) ∧
       (p2, p2) ∈ backCopies ∧ (∀ q ∈ backCopies, q.1 = p2 → q.2 = p2)) ∨
      (∃ s, (∀ env, (stepBody env s).isSome = true) ∧
       (p1, s) ∈ backCopies ∧ (∀ q ∈ backCopies, q.1 = p1 → q.2 = s) ∧
       (p2, s) ∈ backCopies ∧ (∀ q ∈ backCopies, q.1 = p2 → q.2 = s))) :
    ∀ n : Nat,
      iterLoopEnv stepBody backCopies initEnv n p1 =
      iterLoopEnv stepBody backCopies initEnv n p2 ∧
      (iterLoopEnv stepBody backCopies initEnv n p1).isSome = true := by
  intro n
  induction n with
  | zero => exact ⟨hinit, hdef0⟩
  | succ k ih =>
    rcases ih with ⟨iheq, ihdef⟩
    simp only [iterLoopEnv]
    cases hback with
    | inl hsym =>
      rcases hsym with ⟨hm1, hu1, hm2, hu2⟩
      cases hv : iterLoopEnv stepBody backCopies initEnv k p1 with
      | none => simp [hv] at ihdef
      | some w =>
        have hv1 : stepBody (iterLoopEnv stepBody backCopies initEnv k) p1 = some w := by
          rw [hbody1, hv]
        have hv2 : stepBody (iterLoopEnv stepBody backCopies initEnv k) p2 = some w := by
          rw [hbody2, ← iheq, hv]
        have h1 := applyPhiCopies_lookup _ backCopies p1 p1 w hv1 hm1 hu1
        have h2 := applyPhiCopies_lookup _ backCopies p2 p2 w hv2 hm2 hu2
        rw [h1, h2]
        exact ⟨rfl, rfl⟩
    | inr hsame =>
      rcases hsame with ⟨s, hsdef, hm1, hu1, hm2, hu2⟩
      have hsd := hsdef (iterLoopEnv stepBody backCopies initEnv k)
      cases hv : stepBody (iterLoopEnv stepBody backCopies initEnv k) s with
      | none => simp [hv] at hsd
      | some w =>
        have h1 := applyPhiCopies_lookup _ backCopies p1 s w hv hm1 hu1
        have h2 := applyPhiCopies_lookup _ backCopies p2 s w hv hm2 hu2
        rw [h1, h2]
        exact ⟨rfl, rfl⟩

/-- Unused PHI Pruning Soundness (`ir_opt_phi_simplify.zed`):
    filtering out any copy `(p, _)` targeting a dead register `p` from `copies` leaves
    `applyPhiCopies env copies r` identical for every live register `r ≠ p`! -/
theorem unused_phi_prune_sound (srcEnv : RegEnv) (copies : List (Reg × Reg)) (deadP r : Reg)
    (hne : r ≠ deadP) :
    applyPhiCopies srcEnv (copies.filter (fun q => q.1 != deadP)) r =
    applyPhiCopies srcEnv copies r := by
  unfold applyPhiCopies
  suffices h : ∀ (acc1 acc2 : RegEnv), acc1 r = acc2 r →
      (copies.filter (fun q => q.1 != deadP)).foldl (fun a (d, s) =>
        match srcEnv s with
        | some v => a.set d v
        | none   => a) acc1 r =
      copies.foldl (fun a (d, s) =>
        match srcEnv s with
        | some v => a.set d v
        | none   => a) acc2 r by
    exact h srcEnv srcEnv rfl
  induction copies with
  | nil => intro acc1 acc2 heq; exact heq
  | cons hd tl ih =>
    intro acc1 acc2 heq
    simp only [List.filter_cons]
    by_cases hhd : (hd.1 != deadP) = true
    · simp only [hhd, ↓reduceIte, List.foldl_cons]
      apply ih
      cases hsrc : srcEnv hd.2 with
      | none => exact heq
      | some v =>
        dsimp only
        by_cases hrd : r = hd.1
        · subst hrd
          rw [RegEnv.set_same, RegEnv.set_same]
        · rw [RegEnv.set_other acc1 hd.1 r v hrd, RegEnv.set_other acc2 hd.1 r v hrd, heq]
    · have hhdF : (hd.1 != deadP) = false := Bool.eq_false_iff.mpr hhd
      have heqd : hd.1 = deadP := by
        simp only [bne, Bool.not_eq_false', beq_iff_eq] at hhdF
        exact hhdF
      simp only [hhdF, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      apply ih
      cases hsrc : srcEnv hd.2 with
      | none => exact heq
      | some v =>
        dsimp only
        rw [heqd, RegEnv.set_other acc2 deadP r v hne]
        exact heq

/-- `@cryptosafe` Fail-Closed Pass Wrapper: when `cryptosafe = true`, every optimization
    pass in v18b (`ir_opt_corr_branch`, `ir_opt_phi_simplify`, `ir_opt_f64_mem`,
    `f64_hoist_allpaths_ro_loads`) is guaranteed to be the identity function! -/
def runPassGated {α : Type} (cryptosafe : Bool) (pass : α → α) (x : α) : α :=
  if cryptosafe then x else pass x

theorem runPassGated_cryptosafe_id {α : Type} (pass : α → α) (x : α) :
    runPassGated true pass x = x := rfl


/-! ============================================================================
    Part 7: Non-Trapping IEEE-754 `f64` LICM & All-Paths Read-Only Load Hoisting
            (`ir_opt_f64_mem.zed` & `f64_hoist_allpaths_ro_loads`)
    ============================================================================ -/

/-- Exact bitcast roundtrip cancellation (`cancel_rt` in `ir_opt_f64_mem.zed`):
    executing `f64ToBitsI tmp x; f64FromBitsI dst tmp` on any `vF64 b` (including NaN
    payloads and `-0.0`) writes the exact original `vF64 b` into `dst` without trapping! -/
theorem f64_roundtrip_to_from_sound (orc : ExecOracle) (st : ExecState)
    (x tmp dst : Reg) (b : UInt64)
    (hx : st.env x = some (.vF64 b)) :
    execInstrs orc st [.f64ToBitsI tmp x, .f64FromBitsI dst tmp] =
    .ok { st with env := (st.env.set tmp (.vI64 b)).set dst (.vF64 b) } := by
  simp [execInstrs, execInstr, f64ToBits, f64FromBits, hx, RegEnv.set_same]

/-- Exact reverse bitcast roundtrip cancellation:
    executing `f64FromBitsI tmp x; f64ToBitsI dst tmp` on any `vI64 u` writes `vI64 u` into `dst`. -/
theorem f64_roundtrip_from_to_sound (orc : ExecOracle) (st : ExecState)
    (x tmp dst : Reg) (u : UInt64)
    (hx : st.env x = some (.vI64 u)) :
    execInstrs orc st [.f64FromBitsI tmp x, .f64ToBitsI dst tmp] =
    .ok { st with env := (st.env.set tmp (.vF64 u)).set dst (.vI64 u) } := by
  simp [execInstrs, execInstr, f64FromBits, f64ToBits, hx, RegEnv.set_same]

/-- Direct `load_f64` fusion soundness (`fuse_mem` in `ir_opt_f64_mem.zed`):
    `loadI64 tmp base off; f64FromBitsI dst tmp` produces the exact same `vF64 w` in `dst`
    (and identical heap/trace) as a single fused `loadF64 dst base off`! -/
theorem f64_load_fusion_sound (orc : ExecOracle) (st : ExecState)
    (base tmp dst : Reg) (off : Offset) (a : Addr) (w : UInt64)
    (hbase : st.env base = some (.vPtr a))
    (hmem  : st.heap.read a off = some w) :
    (execInstrs orc st [.loadI64 tmp base off, .f64FromBitsI dst tmp] =
      .ok { st with env := (st.env.set tmp (.vI64 w)).set dst (.vF64 w) }) ∧
    (execInstr orc st (.loadF64 dst base off) =
      .ok { st with env := st.env.set dst (.vF64 w) }) := by
  constructor
  · simp [execInstrs, execInstr, hbase, hmem, RegEnv.set_same, f64FromBits]
  · simp [execInstr, hbase, hmem]

/-- Direct `store_f64` fusion soundness (`fuse_mem` in `ir_opt_f64_mem.zed`):
    `f64ToBitsI tmp val; storeI64 base off tmp` produces the exact same heap state as
    a single fused `storeF64 base off val` (when `base ≠ tmp`). -/
theorem f64_store_fusion_sound (orc : ExecOracle) (st : ExecState)
    (base val tmp : Reg) (off : Offset) (a : Addr) (w oldW : UInt64)
    (hne   : base ≠ tmp)
    (hbase : st.env base = some (.vPtr a))
    (hval  : st.env val = some (.vF64 w))
    (hmap  : st.heap.read a off = some oldW) :
    (execInstrs orc st [.f64ToBitsI tmp val, .storeI64 base off tmp] =
      .ok { st with env := st.env.set tmp (.vI64 w), heap := st.heap.write a off w }) ∧
    (execInstr orc st (.storeF64 base off val) =
      .ok { st with heap := st.heap.write a off w }) := by
  constructor
  · simp only [execInstrs, execInstr, hval, bind, Option.bind, f64ToBits]
    rw [RegEnv.set_other st.env tmp base (.vI64 w) hne, hbase, RegEnv.set_same]
    simp [hmap]
  · simp [execInstr, hbase, hval, hmap]

/-- Non-Trapping Pure IEEE-754 `f64` LICM Zero-Trip & Multi-Trip Soundness:
    hoisting a loop-invariant `f64Alu d op a b` (including `fdiv` by `±0.0`, `NaN`, or `±Inf`)
    into preheader `pre` NEVER traps on a 0-trip loop and produces the exact same bit pattern
    `evalF64Alu orc.f64 op x y` as computing it inside the loop on every iteration! -/
theorem f64_pure_licm_nontrapping_sound (orc : ExecOracle) (stPre stLoop : ExecState)
    (d a b : Reg) (op : F64AluOp) (x y : UInt64)
    (haPre  : stPre.env a = some (.vF64 x))
    (hbPre  : stPre.env b = some (.vF64 y))
    (haLoop : stLoop.env a = some (.vF64 x))
    (hbLoop : stLoop.env b = some (.vF64 y)) :
    (∃ stPre', execInstr orc stPre (.f64Alu d op a b) = .ok stPre' ∧
      stPre'.env d = some (.vF64 (evalF64Alu orc.f64 op x y)) ∧
      stPre'.heap = stPre.heap ∧ stPre'.trace = stPre.trace) ∧
    (∃ stLoop', execInstr orc stLoop (.f64Alu d op a b) = .ok stLoop' ∧
      stLoop'.env d = some (.vF64 (evalF64Alu orc.f64 op x y))) := by
  constructor
  · refine ⟨{ stPre with env := stPre.env.set d (.vF64 (evalF64Alu orc.f64 op x y)) },
      execInstr_f64Alu_never_traps orc stPre d op a b x y haPre hbPre,
      RegEnv.set_same _ _ _, rfl, rfl⟩
  · refine ⟨{ stLoop with env := stLoop.env.set d (.vF64 (evalF64Alu orc.f64 op x y)) },
      execInstr_f64Alu_never_traps orc stLoop d op a b x y haLoop hbLoop,
      RegEnv.set_same _ _ _⟩

/-! ### Exact-Offset Bitmask (`off_bit`) & All-Paths Dereference Availability (`allpaths_deref`) -/

/-- Exact offset-to-bitmask encoder matching `off_bit` in `ir_opt_cfg_devirt_ext.zed` line 354:
    aligned 8-byte offsets in `[-8, 232]` map to `1 <<< ((off + 8) / 8)` (bits `0..30`);
    all other offsets (including RC header `-16`) map to `0`. -/
def offBit (off : Offset) : Nat :=
  if -8 ≤ off ∧ off ≤ 232 ∧ (off + 8) % 8 == 0 then
    1 <<< ((off + 8) / 8).toNat
  else 0

theorem offBit_rcHeader_zero : offBit rcHeaderOff = 0 := by decide

theorem offBit_neg8 : offBit (-8) = 1 := by decide
theorem offBit_zero : offBit 0 = 2 := by decide
theorem offBit_eight : offBit 8 = 4 := by decide
theorem offBit_232 : offBit 232 = 1 <<< 30 := by decide
theorem offBit_unaligned_4 : offBit 4 = 0 := by decide
theorem offBit_oob_240 : offBit 240 = 0 := by decide

/-- Bit index `(off + 8) / 8` is injective on aligned offsets in `[-8, 232]`. -/
theorem offBit_idx_injective (o1 o2 : Int)
    (h1 : -8 ≤ o1 ∧ o1 ≤ 232 ∧ (o1 + 8) % 8 = 0)
    (h2 : -8 ≤ o2 ∧ o2 ≤ 232 ∧ (o2 + 8) % 8 = 0)
    (heq : ((o1 + 8) / 8).toNat = ((o2 + 8) / 8).toNat) :
    o1 = o2 := by
  rcases h1 with ⟨h1a, h1b, h1c⟩
  rcases h2 with ⟨h2a, h2b, h2c⟩
  have hn1 : 0 ≤ (o1 + 8) / 8 := Int.ediv_nonneg (by omega) (by omega)
  have hn2 : 0 ≤ (o2 + 8) / 8 := Int.ediv_nonneg (by omega) (by omega)
  have h1' : (((o1 + 8) / 8).toNat : Int) = (o1 + 8) / 8 := Int.toNat_of_nonneg hn1
  have h2' : (((o2 + 8) / 8).toNat : Int) = (o2 + 8) / 8 := Int.toNat_of_nonneg hn2
  have hq : (o1 + 8) / 8 = (o2 + 8) / 8 := by omega
  omega

/-- Abstract must-dataflow availability map `BlockId → Addr → Offset → Bool`,
    representing the per-base bitmask `avail_out[b]` computed by `allpaths_deref`. -/
abbrev AvailMap := BlockId → Addr → Offset → Bool

/-- Post-fixpoint specification of the forward must-dataflow equations in `allpaths_deref`
    (`ir_opt_cfg_devirt_ext.zed` lines 384–410):
    - Entry block `0`: `availOut 0 a off → gen 0 a off`
    - Non-entry block `b > 0`: `availOut b a off → gen b a off ∨ (preds b ≠ [] ∧ ∀ p ∈ preds b, availOut p a off)`. -/
def IsAvailPostFixpoint (preds : BlockId → List BlockId) (gen availOut : AvailMap) : Prop :=
  (∀ a off, availOut 0 a off = true → gen 0 a off = true) ∧
  (∀ b a off, b > 0 → availOut b a off = true →
    gen b a off = true ∨ (preds b ≠ [] ∧ ∀ p ∈ preds b, availOut p a off = true))

/-- Valid CFG path predicate ending at `b` starting from entry block `0`:
    every transition `p → q` in the path satisfies `p ∈ preds q`. -/
inductive ValidPath (preds : BlockId → List BlockId) : BlockId → List BlockId → Prop where
  | entry : ValidPath preds 0 [0]
  | step  {p q : BlockId} {π : List BlockId}
      (hpath : ValidPath preds p π)
      (hedge : p ∈ preds q)
      (hpos  : q > 0) :
      ValidPath preds q (q :: π)

/-- Fundamental All-Paths Dereference Availability Theorem (`allpaths_deref` soundness):
    if `availOut` is a post-fixpoint of the must-dataflow equations and `availOut b a off = true`,
    then on EVERY valid execution path `π` from entry `0` to block `b`, there exists some block
    `b' ∈ π` that dereferenced `(a, off)` (`gen b' a off = true`)! -/
theorem availOut_implies_deref_on_all_paths
    (preds : BlockId → List BlockId) (gen availOut : AvailMap)
    (hfp : IsAvailPostFixpoint preds gen availOut)
    (b : BlockId) (π : List BlockId) (a : Addr) (off : Offset)
    (hpath : ValidPath preds b π)
    (hav   : availOut b a off = true) :
    ∃ b' ∈ π, gen b' a off = true := by
  induction hpath with
  | entry =>
    exact ⟨0, List.mem_cons_self .., hfp.1 a off hav⟩
  | @step p q π' hpath' hedge hpos ih =>
    cases hfp.2 q a off hpos hav with
    | inl hgen =>
      exact ⟨q, List.mem_cons_self .., hgen⟩
    | inr hall =>
      have havP : availOut p a off = true := hall.2 p hedge
      rcases ih havP with ⟨b', hmem, hgen⟩
      exact ⟨b', List.mem_cons_of_mem q hmem, hgen⟩

/-! ### Read-Only Loop Heap-Frame & All-Paths Load Hoisting Soundness -/

/-- Read-only loop instruction predicate matching `f64_hoist_allpaths_ro_loads`
    (`ir_opt_cfg_devirt_ext.zed` lines 485–486):
    forbids `storeI64`, `storeF64`, `wipeI`, `mutExtCall`, `callDirect`, `callIndirect`,
    while permitting `rcDup`, `intRcGuard`, `roExtCall` (`s1_arr_len`, `s1_arr_at`,
    `s1_rc_dup`, `s1_arr_get*`, `s1_box_get*`, `s1_f64_*`), loads, and all pure ALU ops. -/
def isRoLoopInstr : Instr → Bool
  | .storeI64 _ _ _     => false
  | .storeF64 _ _ _     => false
  | .wipeI _            => false
  | .mutExtCall _ _ _   => false
  | .callDirect _ _ _   => false
  | .callIndirect _ _ _ => false
  | _                   => true

/-- Candidate hoistable load predicate matching `is_cand_ld` (`ir_opt_cfg_devirt_ext.zed` line 413):
    must be `loadI64` or `loadF64`, untainted (`taint dst = false`), and `off ≠ -16` (`rcHeaderOff`). -/
def isCandHoistLoad (taint : Reg → Bool) : Instr → Bool
  | .loadI64 d _ off => !taint d && (off != rcHeaderOff)
  | .loadF64 d _ off => !taint d && (off != rcHeaderOff)
  | _                => false

/-- Single-instruction RO-loop heap preservation theorem:
    ANY instruction `ins` with `isRoLoopInstr ins = true` preserves `heap.read a off`
    for EVERY existing address `a < st.heap.nextAddr` and EVERY payload offset `off ≠ rcHeaderOff`!
    Crucially, `rcDup` mutates ONLY `rcHeaderOff` (`-16`), so all payload offsets are invariant! -/
theorem execInstr_roLoop_preserves_payload
    (orc : ExecOracle) (st st' : ExecState) (ins : Instr) (a : Addr) (off : Offset)
    (hro   : isRoLoopInstr ins = true)
    (halt  : a < st.heap.nextAddr)
    (hpay  : off ≠ rcHeaderOff)
    (hexec : execInstr orc st ins = .ok st') :
    st'.heap.read a off = st.heap.read a off ∧ a < st'.heap.nextAddr := by
  cases ins <;> simp only [isRoLoopInstr] at hro
  all_goals try contradiction
  all_goals simp only [execInstr] at hexec
  all_goals
    repeat (split at hexec <;> try contradiction)
    all_goals
      injection hexec with hst
      subst hst
      first
      | exact ⟨rfl, halt⟩
      | exact ⟨Heap.allocBoxPair_read_other st.heap _ _ a off (Nat.ne_of_lt halt),
               Nat.lt_succ_of_lt halt⟩
      | exact ⟨Heap.read_rcDup_payload st.heap _ a off hpay, by unfold Heap.rcDup; cases st.heap.mem _ rcHeaderOff <;> simp [Heap.write, halt]⟩

/-- Multi-instruction RO-loop heap preservation theorem:
    executing ANY sequence of RO-loop instructions preserves `heap.read a off` for every
    `a < st.heap.nextAddr` and `off ≠ rcHeaderOff`. -/
theorem execInstrs_roLoop_preserves_payload
    (orc : ExecOracle) (st st' : ExecState) (body : List Instr) (a : Addr) (off : Offset)
    (hro   : ∀ ins ∈ body, isRoLoopInstr ins = true)
    (halt  : a < st.heap.nextAddr)
    (hpay  : off ≠ rcHeaderOff)
    (hexec : execInstrs orc st body = .ok st') :
    st'.heap.read a off = st.heap.read a off ∧ a < st'.heap.nextAddr := by
  induction body generalizing st with
  | nil =>
    simp [execInstrs] at hexec
    subst hexec
    exact ⟨rfl, halt⟩
  | cons ins rest ih =>
    simp only [execInstrs] at hexec
    cases hstep : execInstr orc st ins with
    | trap => simp [hstep] at hexec
    | ok st1 =>
      simp only [hstep] at hexec
      have h1 := execInstr_roLoop_preserves_payload orc st st1 ins a off
        (hro ins (List.mem_cons_self ..)) halt hpay hstep
      have h2 := ih st1 (fun i hi => hro i (List.mem_cons_of_mem ins hi)) h1.2 hexec
      exact ⟨h2.1.trans h1.1, h2.2⟩

/-- Main All-Paths Read-Only `loadF64` Hoisting Soundness Theorem (`f64_hoist_allpaths_ro_loads`):
    given a candidate load `loadF64 dst base off` (`off ≠ -16`) in a read-only loop whose base
    register `base` is loop-invariant (`vPtr a`, `a < stPre.heap.nextAddr`) and whose slot `(a, off)`
    is guaranteed mapped at preheader `pre` (via `availOut pre a off = true` from `allpaths_deref`):
    1. Executing `loadF64 dst base off` in `pre` NEVER traps (even when the loop executes 0 trips!)
       and yields `some (.vF64 w)` with unchanged heap and call trace.
    2. After ANY sequence of RO-loop instructions leading from `pre` to the original load site,
       executing `loadF64 dst base off` inside the loop reads the EXACT SAME `UInt64` bit pattern `w`! -/
theorem hoist_ro_loadF64_allpaths_sound
    (orc : ExecOracle) (stPre stLoop : ExecState) (loopPrefix : List Instr)
    (dst base : Reg) (off : Offset) (a : Addr) (w : UInt64)
    (hpay    : off ≠ rcHeaderOff)
    (hro     : ∀ ins ∈ loopPrefix, isRoLoopInstr ins = true)
    (hbaseP  : stPre.env base = some (.vPtr a))
    (hbaseL  : stLoop.env base = some (.vPtr a))
    (halt    : a < stPre.heap.nextAddr)
    (hmapped : stPre.heap.read a off = some w)
    (hrun    : execInstrs orc stPre loopPrefix = .ok stLoop) :
    (execInstr orc stPre (.loadF64 dst base off) =
      .ok { stPre with env := stPre.env.set dst (.vF64 w) }) ∧
    (execInstr orc stLoop (.loadF64 dst base off) =
      .ok { stLoop with env := stLoop.env.set dst (.vF64 w) }) := by
  have hinv := execInstrs_roLoop_preserves_payload orc stPre stLoop loopPrefix a off hro halt hpay hrun
  have hloopRead : stLoop.heap.read a off = some w := hinv.1.trans hmapped
  constructor
  · simp [execInstr, hbaseP, hmapped]
  · simp [execInstr, hbaseL, hloopRead]

/-- Analogous All-Paths Read-Only `loadI64` Hoisting Soundness Theorem. -/
theorem hoist_ro_loadI64_allpaths_sound
    (orc : ExecOracle) (stPre stLoop : ExecState) (loopPrefix : List Instr)
    (dst base : Reg) (off : Offset) (a : Addr) (w : UInt64)
    (hpay    : off ≠ rcHeaderOff)
    (hro     : ∀ ins ∈ loopPrefix, isRoLoopInstr ins = true)
    (hbaseP  : stPre.env base = some (.vPtr a))
    (hbaseL  : stLoop.env base = some (.vPtr a))
    (halt    : a < stPre.heap.nextAddr)
    (hmapped : stPre.heap.read a off = some w)
    (hrun    : execInstrs orc stPre loopPrefix = .ok stLoop) :
    (execInstr orc stPre (.loadI64 dst base off) =
      .ok { stPre with env := stPre.env.set dst (.vI64 w) }) ∧
    (execInstr orc stLoop (.loadI64 dst base off) =
      .ok { stLoop with env := stLoop.env.set dst (.vI64 w) }) := by
  have hinv := execInstrs_roLoop_preserves_payload orc stPre stLoop loopPrefix a off hro halt hpay hrun
  have hloopRead : stLoop.heap.read a off = some w := hinv.1.trans hmapped
  constructor
  · simp [execInstr, hbaseP, hmapped]
  · simp [execInstr, hbaseL, hloopRead]

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every v18b Soundness Guard)
    ============================================================================ -/

/-- Default deterministic test oracle used in constructive counterexamples and witnesses. -/
def testOracle : ExecOracle :=
  { f64  := { evalBin := fun _ x y => x ^^^ y }
    fcmp := { evalFCmp := fun _ x y => x == y }
    call := {
      evalCall     := fun sym _ h => some (.vI64 (UInt64.ofNat (sym * 100 + 7)), h)
      evalRoExt    := fun sym _ _ => some (.vI64 (UInt64.ofNat sym))
      evalMutExt   := fun sym _ h => some (.vI64 (UInt64.ofNat sym), h)
      symOfCodePtr := fun w => some w.toNat
    } }

/-- Negative Control 1: Omitting the `LIM28` no-overflow guard in unsigned `<u` (`CC_B`)
    `and`-guard subsumption is UNSOUND!
    With `b = 0xffffffffffffffff`, `s = 1`, `m1 = 0`, `m2 = 1`, `L = 10`:
    `b + 1` wraps to `0 <u 10` (`true`), while `b + 0 = 2^64 - 1 <u 10` is `false`! -/
theorem neg_ctrl_1_unbounded_ult_subsumption_wraps :
    let b : UInt64 := 0xffffffffffffffff
    let s : UInt64 := 1
    let L : UInt64 := 10
    (evalCmpCC .ult (b + UInt64.ofNat 0 * s) L &&
     evalCmpCC .ult (b + UInt64.ofNat 1 * s) L) ≠
    evalCmpCC .ult (b + UInt64.ofNat 1 * s) L := by
  decide

/-- Negative Control 2: Devirtualizing past an intervening slot-0 store (or overlapping
    offset `4`) is UNSOUND — `isClobberForBase` MUST reject both `off = 0` and `off = 4`. -/
theorem neg_ctrl_2_devirt_clobbered_slot0_unsound :
    let h0 := (Heap.empty.allocBoxPair 10 99).2
    let a  := (Heap.empty.allocBoxPair 10 99).1
    let h1 := h0.write a 0 20
    h0.read a 0 = some 10 ∧
    h1.read a 0 = some 20 ∧
    h0.read a 0 ≠ h1.read a 0 ∧
    isClobberForBase 1 true (.storeI64 1 0 2) = true ∧
    isClobberForBase 1 true (.storeI64 1 4 2) = true := by
  decide

/-- Negative Control 3: Hoisting offset `-16` (`rcHeaderOff`) across an RO loop containing
    `s1_rc_dup` (`rcDup`) is UNSOUND!
    Even though `isRoLoopInstr (.rcDup 1) = true`, `rcDup` increments `(a, -16)` from `1` to `2`!
    This proves why `imm != -16` in `is_cand_ld` (`ir_opt_cfg_devirt_ext.zed`) is mandatory. -/
theorem neg_ctrl_3_hoist_rc_header_minus16_unsound :
    let alloc := Heap.empty.allocBoxPair 42 0
    let a := alloc.1
    let h0 := alloc.2
    let h1 := h0.rcDup a
    isRoLoopInstr (.rcDup 1) = true ∧
    isCandHoistLoad (fun _ => false) (.loadI64 2 1 rcHeaderOff) = false ∧
    h0.read a rcHeaderOff = some 1 ∧
    h1.read a rcHeaderOff = some 2 ∧
    h0.read a rcHeaderOff ≠ h1.read a rcHeaderOff := by
  decide

/-- Negative Control 4: Hoisting a `loadF64` whose slot `(a, 0)` is NOT in `availOut[pre]`
    (unmapped at `pre`) introduces a spurious trap on a 0-trip loop! -/
theorem neg_ctrl_4_hoist_unmapped_zero_trip_traps :
    let stPre : ExecState :=
      { env := RegEnv.empty.set 1 (.vPtr 99), heap := Heap.empty, trace := [] }
    execInstr testOracle stPre (.loadF64 2 1 0) = .trap ∧
    execInstrs testOracle stPre [] = .ok stPre := by
  constructor <;> rfl

/-- Negative Control 5: A `storeF64` inside a loop invalidates hoisting `loadF64` to `pre`
    (`isRoLoopInstr (.storeF64 ...) = false`), because the stored value changes across iterations. -/
theorem neg_ctrl_5_hoist_across_store_in_loop_unsound :
    let alloc := Heap.empty.allocBoxPair 0x3ff0000000000000 0
    let a := alloc.1
    let h0 := alloc.2
    let h1 := h0.write a 0 0x4000000000000000
    isRoLoopInstr (.storeF64 1 0 3) = false ∧
    h0.read a 0 = some 0x3ff0000000000000 ∧
    h1.read a 0 = some 0x4000000000000000 ∧
    h0.read a 0 ≠ h1.read a 0 := by
  decide

/-- Negative Control 6: A non-invariant PHI receiving `1` on entry and `2` on the back-edge
    cannot be collapsed to its entry value `1`. -/
theorem neg_ctrl_6_phi_collapse_non_invariant_unsound :
    let initEnv : RegEnv := (RegEnv.empty.set 1 (.vI64 1)).set 2 (.vI64 2)
    let env0 := iterLoopEnv id [(1, 2)] initEnv 0
    let env1 := iterLoopEnv id [(1, 2)] initEnv 1
    env0 1 = some (.vI64 1) ∧ env1 1 = some (.vI64 2) ∧ env0 1 ≠ env1 1 := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Negative Control 7: Integer `divS` traps on divisor `0` whereas IEEE-754 `f64Alu .fdiv`
    on `+0.0` does NOT trap — proving why non-trapping `f64` LICM is sound on 0-trip loops
    while unguarded integer `divS` hoisting is UNSOUND! -/
theorem neg_ctrl_7_int_div_traps_unlike_f64_div :
    let stI : ExecState :=
      { env := (RegEnv.empty.set 1 (.vI64 10)).set 2 (.vI64 0), heap := Heap.empty, trace := [] }
    let stF : ExecState :=
      { env := (RegEnv.empty.set 1 (.vF64 0x3ff0000000000000)).set 2 (.vF64 f64PosZero),
        heap := Heap.empty, trace := [] }
    execInstr testOracle stI (.divS 3 1 2) = .trap ∧
    (match execInstr testOracle stF (.f64Alu 3 .fdiv 1 2) with
     | .ok _ => true
     | .trap => false) = true := by
  constructor <;> rfl

/-- Negative Control 8: In `@cryptosafe` mode, `runPassGated true` MUST leave the IR unchanged
    even when the underlying pass would rewrite it. -/
theorem neg_ctrl_8_cryptosafe_blocks_pass :
    runPassGated true (fun (n : Nat) => n + 1) 42 = 42 ∧
    runPassGated false (fun (n : Nat) => n + 1) 42 = 43 := by
  decide

/-! ============================================================================
    Part 9: Concrete Executable Kernel Witnesses (`decide`), Master End-to-End
            Composition Theorem, and Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1 (Closure Devirt): Escaping `boxPairAlloc` (sym `7`) followed by `rcDup`
    (non-clobber!) and `loadI64` slot 0 resolves to `7`, and `callIndirect` equals `callDirect 7`. -/
theorem witness_1_escaping_pair_rcdup_devirt :
    let st0 : ExecState :=
      { env := (RegEnv.empty.set 1 (.vI64 7)).set 2 (.vI64 0), heap := Heap.empty, trace := [] }
    let prog : List Instr :=
      [.boxPairAlloc 3 1 2, .rcDup 3, .loadI64 4 3 0]
    scanRevForSlot0 3 .escPair [.rcDup 3, .boxPairAlloc 3 1 2] = .foundVal 1 ∧
    (match execInstrs testOracle st0 prog with
     | .ok st1 =>
         match execInstr testOracle st1 (.callIndirect 5 4 [2]),
               execInstr testOracle st1 (.callDirect 5 7 [2]) with
         | .ok sa, .ok sb => sa.env 5 == sb.env 5 && sa.trace == sb.trace && sa.env 5 == some (.vI64 707)
         | _, _ => false
     | .trap => false) = true := by
  decide

/-- Witness 2 (PHI Trampoline Collapse): Composing `P -> T` copies `[(10, 1), (11, 2)]` with
    `T -> D` copies `[(20, 11), (21, 10)]` matches two-step execution on both `20` and `21`. -/
theorem witness_2_phi_trampoline_collapse :
    let env0 : RegEnv := (RegEnv.empty.set 1 (.vI64 111)).set 2 (.vI64 222)
    let c1 : List (Reg × Reg) := [(10, 1), (11, 2)]
    let c2 : List (Reg × Reg) := [(20, 11), (21, 10)]
    let twoStep := applyPhiCopies (applyPhiCopies env0 c1) c2
    let collapsed := applyPhiCopies env0 (composePhiCopies c1 c2)
    twoStep 20 = collapsed 20 ∧ twoStep 21 = collapsed 21 ∧
    collapsed 20 = some (.vI64 222) ∧ collapsed 21 = some (.vI64 111) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 3 (Correlated `and`-Leaf Dedup & Bounded `<u` Subsumption):
    `dedupAndLeaves` drops `constBool true` and swapped duplicate `cmpLeaf .ugt 2 1` of `cmpLeaf .ult 1 2`,
    and bounded `b + 1 <u L ∧ b + 3 <u L` equals `b + 3 <u L` for `b = 100 < LIM28, L = 102`. -/
theorem witness_3_corr_and_dedup_and_subsume :
    let lvs : List AndLeaf :=
      [.constBool true, .cmpLeaf .ult 1 2, .cmpLeaf .ugt 2 1, .cmpLeaf .eq 1 1]
    dedupAndLeaves lvs = [.cmpLeaf .ult 1 2, .cmpLeaf .eq 1 1] ∧
    (evalCmpCC .ult ((100 : UInt64) + 1) 102 &&
     evalCmpCC .ult ((100 : UInt64) + 3) 102) =
    evalCmpCC .ult ((100 : UInt64) + 3) 102 := by
  decide

/-- Witness 4 (Symmetric-Self PHI Dedup): Two PHIs `10, 11` initialized to `42` with
    symmetric self-copies `[(10, 10), (11, 11)]` remain equal at iterations `0, 1, 5`. -/
theorem witness_4_symmetric_self_phi_dedup :
    let env0 : RegEnv := (RegEnv.empty.set 10 (.vI64 42)).set 11 (.vI64 42)
    let cs : List (Reg × Reg) := [(10, 10), (11, 11)]
    iterLoopEnv id cs env0 0 10 = iterLoopEnv id cs env0 0 11 ∧
    iterLoopEnv id cs env0 1 10 = iterLoopEnv id cs env0 1 11 ∧
    iterLoopEnv id cs env0 5 10 = iterLoopEnv id cs env0 5 11 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 5 (Bit-Exact IEEE-754 `f64` NaN Payload & `-0.0` Roundtrip):
    Both a custom quiet NaN payload (`0x7ff8000000001234`) and `-0.0` (`0x8000000000000000`)
    survive `f64ToBits`/`f64FromBits` and `f64NegBits` bit-for-bit without canonicalization or trapping. -/
theorem witness_5_ieee754_nan_payload_and_negzero :
    let qnan : UInt64 := 0x7ff8000000001234
    f64IsNaN qnan = true ∧
    f64IsNaN (f64NegBits qnan) = true ∧
    f64NegBits (f64NegBits qnan) = qnan ∧
    f64NegBits f64NegZero = f64PosZero ∧
    (f64ToBits (.vF64 qnan) >>= f64FromBits) = some (.vF64 qnan) := by
  decide

/-- Witness 6 (All-Paths RO `loadF64` Hoisting):
    Loading `f64` from slot `0` of a `boxPairAlloc` in preheader `pre` vs after `rcDup` inside
    a read-only loop produces the exact same `vF64 0x3ff0000000000000` (`1.0`). -/
theorem witness_6_allpaths_ro_loadF64_hoist :
    let alloc := Heap.empty.allocBoxPair 0x3ff0000000000000 0
    let a := alloc.1
    let stPre : ExecState :=
      { env := RegEnv.empty.set 1 (.vPtr a), heap := alloc.2, trace := [] }
    isRoLoopInstr (.rcDup 1) = true ∧
    isCandHoistLoad (fun _ => false) (.loadF64 2 1 0) = true ∧
    (match execInstr testOracle stPre (.loadF64 2 1 0),
           execInstrs testOracle stPre [.rcDup 1, .loadF64 2 1 0] with
     | .ok s1, .ok s2 => s1.env 2 == s2.env 2 && s1.env 2 == some (.vF64 0x3ff0000000000000)
     | _, _ => false) = true := by
  decide

/-! ### Master End-to-End Composition Soundness Theorem -/

/-- Master Wave O26 v18b Soundness Theorem bundling all five optimization pillars:
    1. Indirect-call devirtualization preserves exact `StepRes` (value, heap, call trace).
    2. Multi-use branch `IR_CMP` cloning preserves exact branch target & state.
    3. Bounded unsigned `<u` (`CC_B`) `and`-guard subsumption under `LIM28` preserves exact boolean semantics.
    4. Loop-invariant PHI collapse preserves exact register values for all iterations `n : Nat`.
    5. All-paths read-only `loadF64` hoisting (`off ≠ -16`) never traps at preheader `pre` and
       yields the exact same bit-for-bit IEEE-754 `f64` value across any RO loop prefix. -/
theorem v18b_cfg_devirt_corr_phi_f64_licm_master_soundness
    (orc : ExecOracle) :
    -- (1) Indirect-call devirtualization soundness
    (∀ st d fnPtr ptrW sym args,
      st.env fnPtr = some (.vI64 ptrW) →
      orc.call.symOfCodePtr ptrW = some sym →
      execInstr orc st (.callIndirect d fnPtr args) = execInstr orc st (.callDirect d sym args)) ∧
    -- (2) Multi-use branch cmp cloning soundness
    (∀ st origC freshC x y cc vx vy (tBlk fBlk : BlockId),
      st.env x = some (.vI64 vx) →
      st.env y = some (.vI64 vy) →
      st.env origC = some (.vI64 (boolToU64 (evalCmpCC cc vx vy))) →
      ∃ st', execInstr orc st (.cmpI64 freshC cc x y) = .ok st' ∧
        st'.heap = st.heap ∧ st'.trace = st.trace ∧
        (match st'.env freshC with | some (.vI64 cv) => (if cv != 0 then tBlk else fBlk) | _ => fBlk) =
        (match st.env origC with | some (.vI64 cv) => (if cv != 0 then tBlk else fBlk) | _ => fBlk)) ∧
    -- (3) Bounded `<u` guard subsumption under LIM28
    (∀ b s L m1 m2,
      b.toNat < LIM28 → s.toNat < LIM28 → m1 ≤ m2 → m2 ≤ 64 →
      (evalCmpCC .ult (b + UInt64.ofNat m1 * s) L &&
       evalCmpCC .ult (b + UInt64.ofNat m2 * s) L) =
      evalCmpCC .ult (b + UInt64.ofNat m2 * s) L) ∧
    -- (4) Loop-invariant PHI collapse for all iterations n
    (∀ stepBody backCopies initEnv p v valV,
      initEnv v = some valV → initEnv p = some valV →
      (∀ env, stepBody env v = env v) → (∀ env, stepBody env p = env p) →
      (∀ q ∈ backCopies, q.1 ≠ v) →
      (∃ src, (src = p ∨ src = v) ∧ (p, src) ∈ backCopies ∧ (∀ q ∈ backCopies, q.1 = p → q.2 = src)) →
      ∀ n, iterLoopEnv stepBody backCopies initEnv n p = some valV) ∧
    -- (5) All-paths read-only f64 load hoisting soundness
    (∀ stPre stLoop loopPrefix dst base off a w,
      off ≠ rcHeaderOff →
      (∀ ins ∈ loopPrefix, isRoLoopInstr ins = true) →
      stPre.env base = some (.vPtr a) →
      stLoop.env base = some (.vPtr a) →
      a < stPre.heap.nextAddr →
      stPre.heap.read a off = some w →
      execInstrs orc stPre loopPrefix = .ok stLoop →
      execInstr orc stPre (.loadF64 dst base off) = .ok { stPre with env := stPre.env.set dst (.vF64 w) } ∧
      execInstr orc stLoop (.loadF64 dst base off) = .ok { stLoop with env := stLoop.env.set dst (.vF64 w) }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st d fnPtr ptrW sym args hfn hsym
    exact devirt_callIndirect_sound orc st d fnPtr ptrW sym args hfn hsym
  · intro st origC freshC x y cc vx vy tBlk fBlk hx hy hc
    rcases clone_multi_br_cmp_sound orc st origC freshC x y cc vx vy tBlk fBlk hx hy hc with
      ⟨st', hex, hheap, htr, _, hbr⟩
    exact ⟨st', hex, hheap, htr, hbr⟩
  · intro b s L m1 m2 hb hs hle hm2
    exact ult_subsumption_sound b s L m1 m2 hb hs hle hm2
  · intro stepBody backCopies initEnv p v valV hV hP hbV hbP hbkV hbkP n
    exact (invariant_phi_always_eq_dom_val stepBody backCopies initEnv p v valV
      hV hP hbV hbP hbkV hbkP n).1
  · intro stPre stLoop loopPrefix dst base off a w hpay hro hbP hbL halt hmap hrun
    exact hoist_ro_loadF64_allpaths_sound orc stPre stLoop loopPrefix dst base off a w
      hpay hro hbP hbL halt hmap hrun

end ZedVerify.CfgDevirtCorrPhiF64LicmSound


/-! ### Zero-Trust Axiom Audit (`#guard_msgs`) -/

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.f64NegBits_preserves_nan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.f64NegBits_preserves_nan

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.f64AbsBits_preserves_nan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.f64AbsBits_preserves_nan

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.evalCmpCC_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.evalCmpCC_swap

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.evalCmpCC_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.evalCmpCC_neg

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.execInstr_non_clobber_preserves_slot0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.execInstr_non_clobber_preserves_slot0

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.devirt_callIndirect_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.devirt_callIndirect_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.devirt_tailCallIndirect_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.devirt_tailCallIndirect_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.resolve_slot0_phi_base_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.resolve_slot0_phi_base_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.phi_trampoline_collapse_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.phi_trampoline_collapse_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.jump_threading_bp_const_cmp_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.jump_threading_bp_const_cmp_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.clone_multi_br_cmp_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.clone_multi_br_cmp_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.ult_subsumption_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.ult_subsumption_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.dedupAndLeaves_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.dedupAndLeaves_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.invariant_phi_always_eq_dom_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.invariant_phi_always_eq_dom_val

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.symmetric_self_phi_dedup_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.symmetric_self_phi_dedup_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.unused_phi_prune_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.unused_phi_prune_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.availOut_implies_deref_on_all_paths' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.availOut_implies_deref_on_all_paths

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.execInstrs_roLoop_preserves_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.execInstrs_roLoop_preserves_payload

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.hoist_ro_loadF64_allpaths_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.hoist_ro_loadF64_allpaths_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.hoist_ro_loadI64_allpaths_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.hoist_ro_loadI64_allpaths_sound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.neg_ctrl_1_unbounded_ult_subsumption_wraps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.neg_ctrl_1_unbounded_ult_subsumption_wraps

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.neg_ctrl_3_hoist_rc_header_minus16_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.neg_ctrl_3_hoist_rc_header_minus16_unsound

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.witness_1_escaping_pair_rcdup_devirt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.witness_1_escaping_pair_rcdup_devirt

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.witness_5_ieee754_nan_payload_and_negzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.witness_5_ieee754_nan_payload_and_negzero

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.witness_6_allpaths_ro_loadF64_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.witness_6_allpaths_ro_loadF64_hoist

/-- info: 'ZedVerify.CfgDevirtCorrPhiF64LicmSound.v18b_cfg_devirt_corr_phi_f64_licm_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CfgDevirtCorrPhiF64LicmSound.v18b_cfg_devirt_corr_phi_f64_licm_master_soundness
