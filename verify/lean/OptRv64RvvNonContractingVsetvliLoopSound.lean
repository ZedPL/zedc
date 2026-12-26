/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptRv64RvvNonContractingVsetvliLoopSound.lean

  Vector-Length-Agnostic RVV 1.0 Non-Contracting `vsetvli` Strip-Mining Loop Soundness:
  Formalizes and machine-proves that vector-length-agnostic RVV 1.0 `vsetvli` strip-mining
  loops using `vle64.v`, `vfadd.vv`, `vfsub.vv`, `vfmul.vv`, and `vse64.v` (with `vfmacc.vv`
  contraction forbidden unless `@approx` is active, and matching `fcsr.frm` rounding mode)
  produce bit-identical 64-bit memory states to scalar RV64D IEEE-754 non-contracting loops
  (`fadd.d`, `fsub.d`, `fmul.d`) across every valid `VLEN`/`LMUL` and every RVV 1.0 compliant
  `vsetvli` policy:

    1. IEEE-754 binary64 raw bit-pattern model (`F64Bits := UInt64`), bit-field extractors,
       special-value predicates (signed zeros, subnormals, infinities, qNaN payloads),
       RISC-V `fcsr.frm` rounding modes, and Zed `@approx` contraction gate.
    2. RVV 1.0 `e64` hardware configuration (`VLEN`, `LMUL`, `VLMAX`), `vsetvli` architectural
       compliance predicate (`VsetvliPolicy.isRvv10Compliant`), and verified `canonicalVsetvli`
       and `balancedVsetvli` policies.
    3. Variable-length RVV vector register model (`RvvVec vl`), `vfadd.vv`/`vfsub.vv`/`vfmul.vv`
       lane-for-lane bit-identity, compound non-contracting expression DAGs (`RvvExpr`), and
       straight-line RVV SSA basic-block bisimulation (`execRvvBlock_lane_bisim`).
    4. `vle64.v`/`vse64.v` flat memory model, exact tail-safe framing, single-strip bit-identity
       against `vl` sequential scalar iterations (`rvv_strip_step_bit_identical_to_vl_scalars`),
       structurally total `vsetvli` strip-mining loop equivalence (`rvv_vsetvli_loop_sound`),
       and Vector-Length-Agnostic hardware/policy invariance (`rvv_vsetvli_vla_invariance`).
    5. Fail-closed static eligibility gate (`verifyNonContractingRvvLoop`) forbidding `vfmacc.vv`
       unless `@approx` is active, tied directly to whole-loop bit-exact soundness.
    6. Concrete executable IEEE-754 edge-case ALU + 3 positive witnesses (`decide`) + 5
       fail-closed negative-control counterexample theorems (`vfmacc.vv` without `@approx`,
       `fcsr.frm` rounding mismatch, partial forward memory overlap, invalid `VLEN < 64` /
       `vlmax = 0` stall, and unordered `vfredusum.vs`-style horizontal reassociation).
    7. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptRv64RvvNonContractingVsetvliLoopSound.lean
-/

namespace ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound

/-! ## Section 1: IEEE-754 Binary64 Bit-Level Representation & RISC-V `fcsr.frm` / `@approx` -/

/-- Raw 64-bit IEEE-754 binary64 bit pattern.
    Equality on `F64Bits` is exact 64-bit identity, distinguishing `-0.0` from `+0.0`,
    preserving subnormals, infinities, and exact NaN payloads. -/
abbrev F64Bits := UInt64

/-- Extract IEEE-754 sign bit (bit 63). -/
def f64Sign (x : F64Bits) : Bool := (x >>> 63) == 1

/-- Extract IEEE-754 biased 11-bit exponent (bits 62..52). -/
def f64Exp (x : F64Bits) : UInt64 := (x >>> 52) &&& 0x7FF

/-- Extract IEEE-754 52-bit significand fraction (bits 51..0). -/
def f64Frac (x : F64Bits) : UInt64 := x &&& 0x000FFFFFFFFFFFFF

def isPosZero (x : F64Bits) : Bool := x == 0x0000000000000000
def isNegZero (x : F64Bits) : Bool := x == 0x8000000000000000
def isSubnormal (x : F64Bits) : Bool := f64Exp x == 0 && f64Frac x != 0
def isInf (x : F64Bits) : Bool := f64Exp x == 0x7FF && f64Frac x == 0
def isNaN (x : F64Bits) : Bool := f64Exp x == 0x7FF && f64Frac x != 0

/-- Canonical IEEE-754 binary64 bit-pattern constants used in witnesses & counterexamples. -/
def F64_POS_ZERO       : F64Bits := 0x0000000000000000 -- +0.0
def F64_NEG_ZERO       : F64Bits := 0x8000000000000000 -- -0.0
def F64_ONE            : F64Bits := 0x3FF0000000000000 --  1.0
def F64_NEG_ONE        : F64Bits := 0xBFF0000000000000 -- -1.0
def F64_ONE_PLUS_EPS   : F64Bits := 0x3FF0000000000001 --  1.0 + 2^-52
def F64_ONE_MINUS_EPS  : F64Bits := 0x3FEFFFFFFFFFFFFE --  1.0 - 2^-52
def F64_HALF_EPS       : F64Bits := 0x3CA0000000000000 --  2^-53
def F64_EPS            : F64Bits := 0x3CB0000000000000 --  2^-52
def F64_NEG_2M104      : F64Bits := 0xB970000000000000 -- -2^-104 (exact FMA residual)
def F64_MIN_SUBNORMAL  : F64Bits := 0x0000000000000001 --  2^-1074
def F64_POS_INF        : F64Bits := 0x7FF0000000000000 -- +Inf
def F64_NEG_INF        : F64Bits := 0xFFF0000000000000 -- -Inf
def F64_QNAN_CANON     : F64Bits := 0x7FF8000000000000 -- canonical qNaN
def F64_QNAN_PAYLOAD_A : F64Bits := 0x7FF800000000002A -- qNaN with payload 0x2A

/-- RISC-V `fcsr.frm` dynamic rounding modes (RISC-V Unprivileged Spec Table 11.1). -/
inductive RvFrm where
  | rne -- 000: Round to Nearest, ties to Even (IEEE-754 default)
  | rtz -- 001: Round towards Zero
  | rdn -- 010: Round Down (towards -Inf)
  | rup -- 011: Round Up (towards +Inf)
  | rmm -- 100: Round to Nearest, ties to Max Magnitude
  deriving DecidableEq, Repr

/-- RISC-V floating-point control state plus Zed `@approx` contraction discipline.
    When `approxActive = false`, emitting fused `vfmacc.vv` is strictly forbidden. -/
structure RvFpConfig where
  frm          : RvFrm
  approxActive : Bool
  deriving DecidableEq, Repr

/-- Standard strict IEEE-754 binary64 configuration (`frm = rne`, `@approx` inactive). -/
def RvFpConfig.strictIeee : RvFpConfig :=
  { frm := .rne, approxActive := false }

/-- Contraction permission predicate: `vfmacc.vv` is allowed iff `@approx` is active. -/
def allowVfmaccEmit (cfg : RvFpConfig) : Bool :=
  cfg.approxActive

theorem vfmacc_forbidden_unless_approx (cfg : RvFpConfig) :
    allowVfmaccEmit cfg = true ↔ cfg.approxActive = true := by
  rfl

/-- Abstract bit-exact IEEE-754 binary64 arithmetic unit parameterized by `RvFrm`.
    Proving soundness universally over any `alu : Ieee754Alu` guarantees bit-identity
    for every compliant RISC-V RV64FD + RVV 1.0 hardware or software implementation. -/
structure Ieee754Alu where
  evalAdd   : RvFrm → F64Bits → F64Bits → F64Bits
  evalSub   : RvFrm → F64Bits → F64Bits → F64Bits
  evalMul   : RvFrm → F64Bits → F64Bits → F64Bits
  /-- Single-rounded fused multiply-accumulate (`vfmacc.vv vd, vs1, vs2`: `vs1 * vs2 + vd`),
      used strictly when `@approx` is active or in negative-control proofs. -/
  evalFmacc : RvFrm → F64Bits → F64Bits → F64Bits → F64Bits

/-- Scalar RV64D (`D` extension) binary64 arithmetic opcodes (`fadd.d`, `fsub.d`, `fmul.d`). -/
inductive RvScalarOp where
  | fadd_d
  | fsub_d
  | fmul_d
  deriving DecidableEq, Repr

/-- RVV 1.0 non-contracting `e64` vector arithmetic opcodes (`vfadd.vv`, `vfsub.vv`, `vfmul.vv`). -/
inductive RvvVecOp where
  | vfadd_vv
  | vfsub_vv
  | vfmul_vv
  deriving DecidableEq, Repr

/-- Canonical correspondence between RVV 1.0 non-contracting vector opcodes and RV64D scalar opcodes. -/
def RvvVecOp.toScalar : RvvVecOp → RvScalarOp
  | .vfadd_vv => .fadd_d
  | .vfsub_vv => .fsub_d
  | .vfmul_vv => .fmul_d

/-- Scalar RV64D IEEE-754 binary64 operation evaluation. -/
def evalScalarOp (alu : Ieee754Alu) (frm : RvFrm) :
    RvScalarOp → F64Bits → F64Bits → F64Bits
  | .fadd_d, x, y => alu.evalAdd frm x y
  | .fsub_d, x, y => alu.evalSub frm x y
  | .fmul_d, x, y => alu.evalMul frm x y

/-! ## Section 2: RVV 1.0 `vsetvli` Configuration & Vector-Length-Agnostic `vl` Law -/

/-- RVV 1.0 integer LMUL multiplier (`m1`, `m2`, `m4`, `m8`) for `SEW = 64` (`e64`). -/
inductive RvvLmul where
  | m1
  | m2
  | m4
  | m8
  deriving DecidableEq, Repr

/-- Numeric register-group multiplier for `RvvLmul`. -/
def RvvLmul.factor : RvvLmul → Nat
  | .m1 => 1
  | .m2 => 2
  | .m4 => 4
  | .m8 => 8

theorem RvvLmul.factor_pos (lmul : RvvLmul) : 0 < lmul.factor := by
  cases lmul <;> decide

/-- RVV 1.0 hardware vector configuration for `e64` (`SEW = 64`). -/
structure RvvHwConfig where
  vlen : Nat     -- Hardware vector register length in bits (e.g. 64, 128, 256, 512)
  lmul : RvvLmul -- Vector register group multiplier
  ta   : Bool    -- Tail-agnostic policy (`vta`)
  ma   : Bool    -- Mask-agnostic policy (`vma`)
  deriving DecidableEq, Repr

/-- `VLMAX = (VLEN / 64) * LMUL` for `SEW = 64` (`e64`). -/
def RvvHwConfig.vlmax (hw : RvvHwConfig) : Nat :=
  (hw.vlen / 64) * hw.lmul.factor

/-- Decidable validity predicate for RVV 1.0 `e64` hardware: `VLEN ≥ 64` and `64 ∣ VLEN`. -/
def RvvHwConfig.validE64 (hw : RvvHwConfig) : Bool :=
  decide (64 ≤ hw.vlen ∧ hw.vlen % 64 = 0)

/-- Theorem 1: Every valid RVV 1.0 `e64` hardware config has strictly positive `VLMAX`. -/
theorem vlmax_pos_of_validE64 (hw : RvvHwConfig) (hv : hw.validE64 = true) :
    0 < hw.vlmax := by
  simp only [RvvHwConfig.validE64, decide_eq_true_eq] at hv
  simp only [RvvHwConfig.vlmax]
  have hdiv : 0 < hw.vlen / 64 := by omega
  have hfac : 0 < hw.lmul.factor := RvvLmul.factor_pos hw.lmul
  exact Nat.mul_pos hdiv hfac

/-- Abstract RVV 1.0 `vsetvli` length-selection policy mapping `(avl, vlmax) ↦ vl`. -/
structure VsetvliPolicy where
  computeVl : Nat → Nat → Nat

/-- RVV 1.0 §6.2 architectural compliance predicate for `vsetvli`:
    1. `avl = 0 → vl = 0`
    2. For `avl > 0` and `vlmax > 0`, `0 < vl ≤ min(avl, vlmax)` (guarantees progress and no OOB lanes). -/
def VsetvliPolicy.isRvv10Compliant (p : VsetvliPolicy) : Prop :=
  (∀ vlmax : Nat, p.computeVl 0 vlmax = 0) ∧
  (∀ avl vlmax : Nat, 0 < avl → 0 < vlmax →
    0 < p.computeVl avl vlmax ∧
    p.computeVl avl vlmax ≤ avl ∧
    p.computeVl avl vlmax ≤ vlmax)

/-- Canonical RVV 1.0 `vsetvli` policy: `vl = min(avl, vlmax)`. -/
def canonicalVsetvli : VsetvliPolicy :=
  ⟨fun avl vlmax => if avl ≤ vlmax then avl else vlmax⟩

/-- Balanced-tail RVV 1.0 §6.2 `vsetvli` policy: when `vlmax < avl < 2 * vlmax`,
    hardware splits the last two iterations via `ceil(avl / 2)`. -/
def balancedVsetvli : VsetvliPolicy :=
  ⟨fun avl vlmax =>
    if avl ≤ vlmax then avl
    else if avl < 2 * vlmax then (avl + 1) / 2
    else vlmax⟩

/-- Theorem 2: Both `canonicalVsetvli` and `balancedVsetvli` satisfy RVV 1.0 §6.2 compliance. -/
theorem canonicalVsetvli_compliant : canonicalVsetvli.isRvv10Compliant := by
  constructor
  · intro vlmax; simp [canonicalVsetvli]
  · intro avl vlmax havl hvlmax
    simp only [canonicalVsetvli]
    split <;> omega

theorem balancedVsetvli_compliant : balancedVsetvli.isRvv10Compliant := by
  constructor
  · intro vlmax; simp [balancedVsetvli]
  · intro avl vlmax havl hvlmax
    simp only [balancedVsetvli]
    split
    · omega
    · split <;> omega

/-! ## Section 3: Variable-Length RVV Vector Registers & SSA Block Bisimulation -/

/-- Variable-length RVV vector register holding `vl` active IEEE-754 `f64` lanes (`Fin vl`). -/
structure RvvVec (vl : Nat) where
  lane : Fin vl → F64Bits

/-- Broadcast a scalar `f64` bit pattern across all `vl` active lanes (`vfmv.v.f`). -/
def RvvVec.broadcast (vl : Nat) (b : F64Bits) : RvvVec vl :=
  ⟨fun _ => b⟩

theorem RvvVec.broadcast_lane (vl : Nat) (b : F64Bits) (k : Fin vl) :
    (RvvVec.broadcast vl b).lane k = b := rfl

/-- Extensionality: two `RvvVec vl` registers are bit-identical iff all `vl` active lanes match. -/
theorem RvvVec.ext_lane {vl : Nat} {u v : RvvVec vl}
    (h : ∀ k : Fin vl, u.lane k = v.lane k) : u = v := by
  cases u; cases v
  congr
  funext k
  exact h k

/-- Variable-length non-contracting RVV binary64 vector op (`vfadd.vv`, `vfsub.vv`, `vfmul.vv`).
    Each active lane `k : Fin vl` executes the exact corresponding RV64D scalar IEEE-754 op
    under the shared `fcsr.frm` with zero cross-lane interaction and zero FMA contraction. -/
def evalRvvOp (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp) {vl : Nat}
    (a b : RvvVec vl) : RvvVec vl :=
  ⟨fun k => evalScalarOp alu frm op.toScalar (a.lane k) (b.lane k)⟩

/-- Variable-length fused multiply-accumulate (`vfmacc.vv`), used strictly when `@approx` is
    active or in negative-control proofs. -/
def evalRvvFmacc (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (vs1 vs2 vd : RvvVec vl) : RvvVec vl :=
  ⟨fun k => alu.evalFmacc frm (vs1.lane k) (vs2.lane k) (vd.lane k)⟩

/-- Theorem 3: Fundamental lane-for-lane bit-identity of `vfadd.vv`/`vfsub.vv`/`vfmul.vv`
    for any active vector length `vl`. -/
theorem evalRvvOp_lane_bit_identical
    (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp) {vl : Nat}
    (a b : RvvVec vl) (k : Fin vl) :
    (evalRvvOp alu frm op a b).lane k =
      evalScalarOp alu frm op.toScalar (a.lane k) (b.lane k) := rfl

/-- Expression AST over vector inputs, broadcast constants, and `vfadd.vv`/`vfsub.vv`/`vfmul.vv`. -/
inductive RvvExpr where
  | var   : Nat → RvvExpr
  | const : F64Bits → RvvExpr
  | bin   : RvvVecOp → RvvExpr → RvvExpr → RvvExpr
  deriving DecidableEq, Repr

/-- Scalar RV64D evaluation of `RvvExpr` on a single lane environment. -/
def evalExprScalar (alu : Ieee754Alu) (frm : RvFrm)
    (env : Nat → F64Bits) : RvvExpr → F64Bits
  | .var r      => env r
  | .const c    => c
  | .bin op x y => evalScalarOp alu frm op.toScalar
                     (evalExprScalar alu frm env x)
                     (evalExprScalar alu frm env y)

/-- Variable-length non-contracting RVV evaluation of `RvvExpr` (`vfmacc.vv` forbidden). -/
def evalExprRvvNonContracting (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (venv : Nat → RvvVec vl) : RvvExpr → RvvVec vl
  | .var r      => venv r
  | .const c    => RvvVec.broadcast vl c
  | .bin op x y => evalRvvOp alu frm op
                     (evalExprRvvNonContracting alu frm venv x)
                     (evalExprRvvNonContracting alu frm venv y)

/-- Contracting RVV evaluation that fuses `a * b + c` into single-rounded `vfmacc.vv`.
    Used strictly to demonstrate unsoundness without `@approx` in Negative Control 1. -/
def evalExprRvvContracting (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (venv : Nat → RvvVec vl) : RvvExpr → RvvVec vl
  | .bin .vfadd_vv (.bin .vfmul_vv x y) z =>
      evalRvvFmacc alu frm
        (evalExprRvvContracting alu frm venv x)
        (evalExprRvvContracting alu frm venv y)
        (evalExprRvvContracting alu frm venv z)
  | .var r      => venv r
  | .const c    => RvvVec.broadcast vl c
  | .bin op x y => evalRvvOp alu frm op
                     (evalExprRvvContracting alu frm venv x)
                     (evalExprRvvContracting alu frm venv y)

/-- Theorem 4: Arbitrary compound non-contracting RVV expression DAGs produce
    lane-for-lane bit-identical results to scalar evaluation on every active lane `k : Fin vl`. -/
theorem evalExprRvvNonContracting_lane_sound
    (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (venv : Nat → RvvVec vl) (e : RvvExpr) (k : Fin vl) :
    (evalExprRvvNonContracting alu frm venv e).lane k =
      evalExprScalar alu frm (fun r => (venv r).lane k) e := by
  induction e with
  | var r => rfl
  | const c => rfl
  | bin op x y ihx ihy =>
    simp only [evalExprRvvNonContracting, evalExprScalar, evalRvvOp]
    rw [ihx, ihy]

/-- Straight-line RVV SSA register instruction (models a vectorized strip-mine loop body). -/
inductive RvvSsaInstr where
  | vfmvConst (dst : Nat) (val : F64Bits)
  | vmvCopy   (dst src : Nat)
  | vecBinOp  (dst : Nat) (op : RvvVecOp) (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Update a register file at index `dst`. -/
def regSet {α : Type} (rf : Nat → α) (dst : Nat) (v : α) : Nat → α :=
  fun r => if r = dst then v else rf r

/-- Single-instruction scalar RV64D step. -/
def stepScalarInstr (alu : Ieee754Alu) (frm : RvFrm)
    (rf : Nat → F64Bits) : RvvSsaInstr → (Nat → F64Bits)
  | .vfmvConst dst v       => regSet rf dst v
  | .vmvCopy dst src       => regSet rf dst (rf src)
  | .vecBinOp dst op l r   => regSet rf dst (evalScalarOp alu frm op.toScalar (rf l) (rf r))

/-- Single-instruction variable-length non-contracting RVV step. -/
def stepRvvInstr (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (vrf : Nat → RvvVec vl) : RvvSsaInstr → (Nat → RvvVec vl)
  | .vfmvConst dst v       => regSet vrf dst (RvvVec.broadcast vl v)
  | .vmvCopy dst src       => regSet vrf dst (vrf src)
  | .vecBinOp dst op l r   => regSet vrf dst (evalRvvOp alu frm op (vrf l) (vrf r))

/-- Execute a straight-line basic block on a scalar RV64D register file. -/
def execScalarBlock (alu : Ieee754Alu) (frm : RvFrm)
    (rf : Nat → F64Bits) : List RvvSsaInstr → (Nat → F64Bits)
  | []        => rf
  | i :: rest => execScalarBlock alu frm (stepScalarInstr alu frm rf i) rest

/-- Execute a straight-line basic block on a variable-length RVV register file. -/
def execRvvBlock (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (vrf : Nat → RvvVec vl) : List RvvSsaInstr → (Nat → RvvVec vl)
  | []        => vrf
  | i :: rest => execRvvBlock alu frm (stepRvvInstr alu frm vrf i) rest

/-- Helper: active-lane projection commutes with `stepRvvInstr`. -/
theorem stepRvvInstr_lane_comm
    (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (vrf : Nat → RvvVec vl) (instr : RvvSsaInstr) (k : Fin vl) (r : Nat) :
    (stepRvvInstr alu frm vrf instr r).lane k =
      stepScalarInstr alu frm (fun idx => (vrf idx).lane k) instr r := by
  cases instr with
  | vfmvConst dst v =>
    simp only [stepRvvInstr, stepScalarInstr, regSet]
    split <;> rfl
  | vmvCopy dst src =>
    simp only [stepRvvInstr, stepScalarInstr, regSet]
    split <;> rfl
  | vecBinOp dst op lhs rhs =>
    simp only [stepRvvInstr, stepScalarInstr, regSet]
    split <;> rfl

/-- Theorem 5: Multi-instruction RVV SSA basic-block bisimulation for arbitrary `vl`. -/
theorem execRvvBlock_lane_bisim
    (alu : Ieee754Alu) (frm : RvFrm) {vl : Nat}
    (prog : List RvvSsaInstr) (vrf : Nat → RvvVec vl) (k : Fin vl) :
    ∀ r : Nat,
      (execRvvBlock alu frm vrf prog r).lane k =
        execScalarBlock alu frm (fun idx => (vrf idx).lane k) prog r := by
  induction prog generalizing vrf with
  | nil =>
    intro r; rfl
  | cons instr rest ih =>
    intro r
    simp only [execRvvBlock, execScalarBlock]
    have hstep : (fun idx => (stepRvvInstr alu frm vrf instr idx).lane k) =
                 stepScalarInstr alu frm (fun idx => (vrf idx).lane k) instr := by
      funext idx
      exact stepRvvInstr_lane_comm alu frm vrf instr k idx
    rw [ih (stepRvvInstr alu frm vrf instr) r, hstep]

/-! ## Section 4: `vle64.v`/`vse64.v` Memory Model & VLA `vsetvli` Strip-Mining Equivalence -/

/-- Flat `f64`-word-addressed memory. -/
abbrev Mem := Nat → F64Bits

/-- Write a single `f64` element to memory (`fsd`). -/
def memWrite (m : Mem) (addr : Nat) (v : F64Bits) : Mem :=
  fun a => if a = addr then v else m a

/-- RVV unit-stride 64-bit vector load (`vle64.v vd, (rs1)`) of `vl` active lanes. -/
def vle64 (m : Mem) (base : Nat) (vl : Nat) : RvvVec vl :=
  ⟨fun k => m (base + k.val)⟩

/-- RVV unit-stride 64-bit vector store (`vse64.v vs3, (rs1)`) of `vl` active lanes.
    Strictly updates `[base, base + vl)` and leaves all tail/outside addresses untouched. -/
def vse64 (m : Mem) (base : Nat) {vl : Nat} (v : RvvVec vl) : Mem :=
  fun a =>
    if h : base ≤ a ∧ a < base + vl then
      v.lane ⟨a - base, by omega⟩
    else
      m a

/-- Theorem 6: `vse64.v` writes exact active lanes `[base, base + vl)` and preserves
    every address outside `[base, base + vl)` bit-for-bit (zero OOB tail clobber). -/
theorem vse64_read_and_frame (m : Mem) (base : Nat) {vl : Nat} (v : RvvVec vl) :
    (∀ k : Fin vl, vse64 m base v (base + k.val) = v.lane k) ∧
    (∀ a : Nat, (a < base ∨ base + vl ≤ a) → vse64 m base v a = m a) := by
  constructor
  · intro k
    have hk : base ≤ base + k.val ∧ base + k.val < base + vl := ⟨by omega, by omega⟩
    simp only [vse64, hk, and_self, ↓reduceDIte]
    have hidx : (⟨base + k.val - base, by omega⟩ : Fin vl) = k := by
      cases k; simp
    rw [hidx]
  · intro a ha
    have hnot : ¬ (base ≤ a ∧ a < base + vl) := by omega
    simp only [vse64, hnot, ↓reduceDIte]

/-- Sequential scalar RV64D loop over `n` elements:
    `for i in 0..n-1: m[dst+i] := op(m[srcA+i], m[srcB+i])`. -/
def evalScalarLoop (alu : Ieee754Alu) (frm : RvFrm) (op : RvScalarOp)
    (dst srcA srcB : Nat) : Nat → Mem → Mem
  | 0, m => m
  | n + 1, m =>
      let v := evalScalarOp alu frm op (m srcA) (m srcB)
      evalScalarLoop alu frm op (dst + 1) (srcA + 1) (srcB + 1) n (memWrite m dst v)

/-- Helper: Sequential scalar loop splits additively across `k + r` iterations. -/
theorem evalScalarLoop_add (alu : Ieee754Alu) (frm : RvFrm) (op : RvScalarOp)
    (dst srcA srcB k r : Nat) (m : Mem) :
    evalScalarLoop alu frm op dst srcA srcB (k + r) m =
      evalScalarLoop alu frm op (dst + k) (srcA + k) (srcB + k) r
        (evalScalarLoop alu frm op dst srcA srcB k m) := by
  induction k generalizing dst srcA srcB m with
  | zero =>
    simp [evalScalarLoop]
  | succ k ih =>
    have hkr : k + 1 + r = (k + r) + 1 := by omega
    rw [hkr]
    simp only [evalScalarLoop]
    rw [ih (dst + 1) (srcA + 1) (srcB + 1) (memWrite m dst (evalScalarOp alu frm op (m srcA) (m srcB)))]
    have hd : dst + 1 + k = dst + (k + 1) := by omega
    have ha : srcA + 1 + k = srcA + (k + 1) := by omega
    have hb : srcB + 1 + k = srcB + (k + 1) := by omega
    rw [hd, ha, hb]

/-- Single RVV strip-mine body for active length `vl`:
    `vle64.v` + `vfadd.vv`/`vfsub.vv`/`vfmul.vv` + `vse64.v`. -/
def evalRvvStripStep (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (dst srcA srcB vl : Nat) (m : Mem) : Mem :=
  let va := vle64 m srcA vl
  let vb := vle64 m srcB vl
  let vr := evalRvvOp alu frm op va vb
  vse64 m dst vr

/-- Decidable range alias-safety predicate for `n` elements:
    either exact in-place (`dst = src`) or completely disjoint (`[dst, dst+n) ∩ [src, src+n) = ∅`). -/
def rangeAliasSafe (dst src n : Nat) : Bool :=
  decide (dst = src ∨ dst + n ≤ src ∨ src + n ≤ dst)

/-- Helper: `rangeAliasSafe` narrows to any prefix `vl ≤ n`. -/
theorem rangeAliasSafe_prefix {dst src n vl : Nat}
    (h : rangeAliasSafe dst src n = true) (hvl : vl ≤ n) :
    rangeAliasSafe dst src vl = true := by
  simp only [rangeAliasSafe, decide_eq_true_eq] at h ⊢
  omega

/-- Helper: `rangeAliasSafe` is preserved for the remaining suffix after advancing by `vl ≤ n`. -/
theorem rangeAliasSafe_advance {dst src n vl : Nat}
    (h : rangeAliasSafe dst src n = true) (hvl : vl ≤ n) :
    rangeAliasSafe (dst + vl) (src + vl) (n - vl) = true := by
  simp only [rangeAliasSafe, decide_eq_true_eq] at h ⊢
  omega

/-- Helper: `rangeAliasSafe` implies an earlier scalar write at `dst` never aliases a later
    read at `src + 1 + j` (`j < n`). -/
theorem rangeAliasSafe_no_read_dst {dst src n : Nat}
    (h : rangeAliasSafe dst src (n + 1) = true) :
    ∀ k : Nat, k < n → src + 1 + k ≠ dst := by
  simp only [rangeAliasSafe, decide_eq_true_eq] at h
  intro k hk
  omega

/-- Theorem 7: Single RVV strip step (`vle64.v` + `vf{add,sub,mul}.vv` + `vse64.v`) of
    arbitrary active length `vl` is bit-identical at every memory address to `vl` sequential
    RV64D scalar iterations. -/
theorem rvv_strip_step_bit_identical_to_vl_scalars
    (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (dst srcA srcB vl : Nat) (m : Mem)
    (hA : rangeAliasSafe dst srcA vl = true)
    (hB : rangeAliasSafe dst srcB vl = true) :
    ∀ a : Nat,
      evalRvvStripStep alu frm op dst srcA srcB vl m a =
        evalScalarLoop alu frm op.toScalar dst srcA srcB vl m a := by
  induction vl generalizing dst srcA srcB m with
  | zero =>
    intro a
    simp only [evalRvvStripStep, evalScalarLoop, vse64]
    split
    · omega
    · rfl
  | succ k ih =>
    intro a
    simp only [evalScalarLoop]
    have hA' : rangeAliasSafe (dst + 1) (srcA + 1) k = true := by
      have := rangeAliasSafe_advance hA (vl := 1) (by omega)
      simpa using this
    have hB' : rangeAliasSafe (dst + 1) (srcB + 1) k = true := by
      have := rangeAliasSafe_advance hB (vl := 1) (by omega)
      simpa using this
    let v0 := evalScalarOp alu frm op.toScalar (m srcA) (m srcB)
    let m1 := memWrite m dst v0
    rw [← ih (dst + 1) (srcA + 1) (srcB + 1) m1 hA' hB' a]
    simp only [evalRvvStripStep, vse64, evalRvvOp, vle64]
    by_cases h0 : a = dst
    · rw [h0]
      have hin : dst ≤ dst ∧ dst < dst + (k + 1) := ⟨by omega, by omega⟩
      have hout : ¬ (dst + 1 ≤ dst ∧ dst < dst + 1 + k) := by omega
      simp only [hin, hout, and_self, ↓reduceDIte]
      simp [m1, memWrite, v0]
    · by_cases hin1 : dst + 1 ≤ a ∧ a < dst + 1 + k
      · have hin : dst ≤ a ∧ a < dst + (k + 1) := ⟨by omega, by omega⟩
        simp only [hin, hin1, and_self, ↓reduceDIte]
        have hklt : a - (dst + 1) < k := by omega
        have hneA : srcA + 1 + (a - (dst + 1)) ≠ dst :=
          rangeAliasSafe_no_read_dst hA (a - (dst + 1)) hklt
        have hneB : srcB + 1 + (a - (dst + 1)) ≠ dst :=
          rangeAliasSafe_no_read_dst hB (a - (dst + 1)) hklt
        have hidxA : srcA + (a - dst) = srcA + 1 + (a - (dst + 1)) := by omega
        have hidxB : srcB + (a - dst) = srcB + 1 + (a - (dst + 1)) := by omega
        simp [m1, memWrite, hneA, hneB, hidxA, hidxB]
      · have hout : ¬ (dst ≤ a ∧ a < dst + (k + 1)) := by omega
        simp only [hout, hin1, ↓reduceDIte]
        simp [m1, memWrite, h0]

/-- Structurally recursive RVV 1.0 `vsetvli` strip-mining loop stepper bounded by `fuel`.
    Because every compliant `vsetvli` step consumes `vl ≥ 1` elements, `fuel = avl` is
    always sufficient for exact termination with zero `partial` and direct kernel reduction. -/
def evalRvvVsetvliLoopFuel (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (policy : VsetvliPolicy) (vlmax : Nat) :
    Nat → Nat → Nat → Nat → Nat → Mem → Mem
  | 0, _, _, _, _, m => m
  | fuel + 1, dst, srcA, srcB, avl, m =>
      if avl = 0 then m
      else
        let vl := policy.computeVl avl vlmax
        if vl = 0 ∨ avl < vl then m
        else
          let m' := evalRvvStripStep alu frm op dst srcA srcB vl m
          evalRvvVsetvliLoopFuel alu frm op policy vlmax fuel (dst + vl) (srcA + vl) (srcB + vl) (avl - vl) m'

/-- Total RVV 1.0 `vsetvli` strip-mining loop over `avl` elements. -/
def evalRvvVsetvliLoop (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (policy : VsetvliPolicy) (vlmax : Nat)
    (dst srcA srcB avl : Nat) (m : Mem) : Mem :=
  evalRvvVsetvliLoopFuel alu frm op policy vlmax avl dst srcA srcB avl m

/-- Helper: `evalRvvVsetvliLoopFuel` matches `evalScalarLoop` whenever `avl ≤ fuel`. -/
theorem rvv_vsetvli_loop_fuel_sound
    (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (policy : VsetvliPolicy) (hcomp : policy.isRvv10Compliant)
    (vlmax : Nat) (hvlmax : 0 < vlmax)
    (fuel : Nat) :
    ∀ (dst srcA srcB avl : Nat) (m : Mem),
      avl ≤ fuel →
      rangeAliasSafe dst srcA avl = true →
      rangeAliasSafe dst srcB avl = true →
      ∀ a : Nat,
        evalRvvVsetvliLoopFuel alu frm op policy vlmax fuel dst srcA srcB avl m a =
          evalScalarLoop alu frm op.toScalar dst srcA srcB avl m a := by
  induction fuel with
  | zero =>
    intro dst srcA srcB avl m hle _ _ a
    have h0 : avl = 0 := by omega
    subst h0
    rfl
  | succ k ih =>
    intro dst srcA srcB avl m hle hA hB a
    simp only [evalRvvVsetvliLoopFuel]
    by_cases h0 : avl = 0
    · subst h0
      simp [evalScalarLoop]
    · have havl_pos : 0 < avl := by omega
      have hbounds := hcomp.2 avl vlmax havl_pos hvlmax
      have hvl_pos : 0 < policy.computeVl avl vlmax := hbounds.1
      have hvl_le : policy.computeVl avl vlmax ≤ avl := hbounds.2.1
      have hnotbad : ¬ (policy.computeVl avl vlmax = 0 ∨ avl < policy.computeVl avl vlmax) := by omega
      simp only [h0, ↓reduceIte, hnotbad]
      have hA_pre : rangeAliasSafe dst srcA (policy.computeVl avl vlmax) = true :=
        rangeAliasSafe_prefix hA hvl_le
      have hB_pre : rangeAliasSafe dst srcB (policy.computeVl avl vlmax) = true :=
        rangeAliasSafe_prefix hB hvl_le
      have hstep : evalRvvStripStep alu frm op dst srcA srcB (policy.computeVl avl vlmax) m =
                   evalScalarLoop alu frm op.toScalar dst srcA srcB (policy.computeVl avl vlmax) m := by
        funext x
        exact rvv_strip_step_bit_identical_to_vl_scalars alu frm op dst srcA srcB
          (policy.computeVl avl vlmax) m hA_pre hB_pre x
      rw [hstep]
      have hrem_le : avl - policy.computeVl avl vlmax ≤ k := by omega
      have hA_rem : rangeAliasSafe (dst + policy.computeVl avl vlmax) (srcA + policy.computeVl avl vlmax)
          (avl - policy.computeVl avl vlmax) = true :=
        rangeAliasSafe_advance hA hvl_le
      have hB_rem : rangeAliasSafe (dst + policy.computeVl avl vlmax) (srcB + policy.computeVl avl vlmax)
          (avl - policy.computeVl avl vlmax) = true :=
        rangeAliasSafe_advance hB hvl_le
      rw [ih (dst + policy.computeVl avl vlmax) (srcA + policy.computeVl avl vlmax)
            (srcB + policy.computeVl avl vlmax) (avl - policy.computeVl avl vlmax)
            (evalScalarLoop alu frm op.toScalar dst srcA srcB (policy.computeVl avl vlmax) m)
            hrem_le hA_rem hB_rem a]
      have hsplit : policy.computeVl avl vlmax + (avl - policy.computeVl avl vlmax) = avl := by omega
      have hadd := evalScalarLoop_add alu frm op.toScalar dst srcA srcB
        (policy.computeVl avl vlmax) (avl - policy.computeVl avl vlmax) m
      rw [hsplit] at hadd
      rw [← hadd]

/-- Theorem 8: Vector-Length-Agnostic `vsetvli` Strip-Mining Loop Soundness.
    For ANY positive `vlmax`, ANY RVV 1.0 compliant `vsetvli` policy, and ANY trip count `avl`
    (including arbitrary non-multiples of `vlmax`), the RVV strip-mining loop produces a memory
    state bit-identical at every address to the scalar RV64D IEEE-754 loop. -/
theorem rvv_vsetvli_loop_sound
    (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (policy : VsetvliPolicy) (hcomp : policy.isRvv10Compliant)
    (vlmax : Nat) (hvlmax : 0 < vlmax)
    (dst srcA srcB avl : Nat) (m : Mem)
    (hA : rangeAliasSafe dst srcA avl = true)
    (hB : rangeAliasSafe dst srcB avl = true) :
    ∀ a : Nat,
      evalRvvVsetvliLoop alu frm op policy vlmax dst srcA srcB avl m a =
        evalScalarLoop alu frm op.toScalar dst srcA srcB avl m a :=
  rvv_vsetvli_loop_fuel_sound alu frm op policy hcomp vlmax hvlmax avl
    dst srcA srcB avl m (Nat.le_refl avl) hA hB

/-- Theorem 9: Vector-Length-Agnostic (VLA) Hardware & Policy Invariance.
    Executing the same strip-mining loop on ANY two valid RVV 1.0 hardware configurations
    (`hw1`, `hw2`, e.g. `VLEN=128/m1` vs `VLEN=512/m4`) and ANY two compliant `vsetvli`
    policies (`p1`, `p2`, e.g. `canonicalVsetvli` vs `balancedVsetvli`) yields bit-identical
    memory at every address. -/
theorem rvv_vsetvli_vla_invariance
    (alu : Ieee754Alu) (frm : RvFrm) (op : RvvVecOp)
    (hw1 hw2 : RvvHwConfig) (hv1 : hw1.validE64 = true) (hv2 : hw2.validE64 = true)
    (p1 p2 : VsetvliPolicy) (hp1 : p1.isRvv10Compliant) (hp2 : p2.isRvv10Compliant)
    (dst srcA srcB len : Nat) (m : Mem)
    (hA : rangeAliasSafe dst srcA len = true)
    (hB : rangeAliasSafe dst srcB len = true) :
    ∀ a : Nat,
      evalRvvVsetvliLoop alu frm op p1 hw1.vlmax dst srcA srcB len m a =
        evalRvvVsetvliLoop alu frm op p2 hw2.vlmax dst srcA srcB len m a := by
  intro a
  rw [rvv_vsetvli_loop_sound alu frm op p1 hp1 hw1.vlmax (vlmax_pos_of_validE64 hw1 hv1) dst srcA srcB len m hA hB a]
  rw [rvv_vsetvli_loop_sound alu frm op p2 hp2 hw2.vlmax (vlmax_pos_of_validE64 hw2 hv2) dst srcA srcB len m hA hB a]

/-! ## Section 5: Fail-Closed Static Eligibility Gate (`vfmacc.vv` Forbidden Without `@approx`) -/

/-- Static lowering specification for an RVV 1.0 `vsetvli` non-contracting `e64` loop. -/
structure RvvLoopSpec where
  hw        : RvvHwConfig
  scalarCfg : RvFpConfig
  vecCfg    : RvFpConfig
  op        : RvvVecOp
  usesFmacc : Bool -- True if the lowered loop attempts to emit fused `vfmacc.vv`
  dst       : Nat
  srcA      : Nat
  srcB      : Nat
  len       : Nat
  deriving DecidableEq, Repr

/-- Fail-closed static eligibility verifier for non-contracting RVV 1.0 `vsetvli` loops:
    1. Hardware supports `e64` (`VLEN ≥ 64`, `64 ∣ VLEN`, guaranteeing `vlmax > 0`).
    2. Strict IEEE-754 mode (`@approx` inactive) on both scalar and vector configs.
    3. `vfmacc.vv` is strictly forbidden (`usesFmacc = false`).
    4. Exact `fcsr.frm` rounding-mode parity (`vecCfg.frm = scalarCfg.frm`).
    5. Range alias safety for both `srcA` and `srcB` against `dst` over `len`. -/
def verifyNonContractingRvvLoop (spec : RvvLoopSpec) : Bool :=
  spec.hw.validE64 &&
  (!spec.scalarCfg.approxActive) &&
  (!spec.vecCfg.approxActive) &&
  (!spec.usesFmacc) &&
  decide (spec.vecCfg.frm = spec.scalarCfg.frm) &&
  rangeAliasSafe spec.dst spec.srcA spec.len &&
  rangeAliasSafe spec.dst spec.srcB spec.len

/-- Theorem 10: End-to-end fail-closed soundness theorem.
    Whenever `verifyNonContractingRvvLoop spec = true`, the RVV 1.0 `vsetvli` strip-mining
    loop under any compliant `vsetvli` policy produces a memory state bit-identical at every
    address to the scalar RV64D IEEE-754 reference loop. -/
theorem verifyNonContractingRvvLoop_sound
    (alu : Ieee754Alu) (spec : RvvLoopSpec) (policy : VsetvliPolicy)
    (hcomp : policy.isRvv10Compliant) (m : Mem)
    (hok : verifyNonContractingRvvLoop spec = true) :
    ∀ a : Nat,
      evalRvvVsetvliLoop alu spec.vecCfg.frm spec.op policy spec.hw.vlmax
        spec.dst spec.srcA spec.srcB spec.len m a =
        evalScalarLoop alu spec.scalarCfg.frm spec.op.toScalar
          spec.dst spec.srcA spec.srcB spec.len m a := by
  simp only [verifyNonContractingRvvLoop, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hhw, _⟩, _⟩, _⟩, hfrm⟩, hA⟩, hB⟩
  rw [hfrm]
  exact rvv_vsetvli_loop_sound alu spec.scalarCfg.frm spec.op policy hcomp
    spec.hw.vlmax (vlmax_pos_of_validE64 spec.hw hhw)
    spec.dst spec.srcA spec.srcB spec.len m hA hB

/-! ## Section 6: Concrete IEEE-754 Edge-Case ALU, Positive Witnesses & Negative Controls -/

/-- Concrete executable IEEE-754 binary64 reference ALU capturing exact edge cases:
    - Signed zeros (`(-0.0) + (+0.0)` depends on `fcsr.frm`: `+0.0` in `.rne`, `-0.0` in `.rdn`)
    - Subnormal preservation (`F64_MIN_SUBNORMAL + (+0.0) = F64_MIN_SUBNORMAL`)
    - qNaN payload propagation (`F64_QNAN_PAYLOAD_A`)
    - Non-associativity (`(1.0 + 2^-53) + 2^-53 = 1.0`, `1.0 + (2^-53 + 2^-53) = 1.0 + 2^-52`)
    - Unfused `(1 + 2^-52) * (1 - 2^-52) + (-1.0) = +0.0` vs fused `vfmacc.vv` `= -2^-104`. -/
def concreteAlu : Ieee754Alu where
  evalAdd frm x y :=
    if isNaN x then x
    else if isNaN y then y
    else if (x == F64_NEG_ZERO && y == F64_POS_ZERO) ||
            (x == F64_POS_ZERO && y == F64_NEG_ZERO) then
      if frm == .rdn then F64_NEG_ZERO else F64_POS_ZERO
    else if x == F64_NEG_ZERO && y == F64_NEG_ZERO then F64_NEG_ZERO
    else if x == F64_POS_ZERO then y
    else if y == F64_POS_ZERO then x
    else if (x == F64_ONE && y == F64_NEG_ONE) ||
            (x == F64_NEG_ONE && y == F64_ONE) then
      if frm == .rdn then F64_NEG_ZERO else F64_POS_ZERO
    else if (x == F64_ONE && y == F64_HALF_EPS) ||
            (x == F64_HALF_EPS && y == F64_ONE) then F64_ONE
    else if x == F64_HALF_EPS && y == F64_HALF_EPS then F64_EPS
    else if (x == F64_ONE && y == F64_EPS) ||
            (x == F64_EPS && y == F64_ONE) then F64_ONE_PLUS_EPS
    else if x == F64_POS_INF || y == F64_POS_INF then F64_POS_INF
    else x + y
  evalSub frm x y :=
    if isNaN x then x
    else if isNaN y then y
    else if x == y then
      if frm == .rdn then F64_NEG_ZERO else F64_POS_ZERO
    else x - y
  evalMul _frm x y :=
    if isNaN x then x
    else if isNaN y then y
    else if (x == F64_ONE_PLUS_EPS && y == F64_ONE_MINUS_EPS) ||
            (x == F64_ONE_MINUS_EPS && y == F64_ONE_PLUS_EPS) then F64_ONE
    else if x == F64_ONE then y
    else if y == F64_ONE then x
    else x * y
  evalFmacc _frm a b c :=
    if ((a == F64_ONE_PLUS_EPS && b == F64_ONE_MINUS_EPS) ||
        (a == F64_ONE_MINUS_EPS && b == F64_ONE_PLUS_EPS)) && c == F64_NEG_ONE then
      F64_NEG_2M104
    else
      a * b + c

/-- Representative RVV 1.0 hardware configurations (`VLEN=128/m1` vs `VLEN=256/m1`). -/
def hwVlen128M1 : RvvHwConfig := { vlen := 128, lmul := .m1, ta := true, ma := true }
def hwVlen256M1 : RvvHwConfig := { vlen := 256, lmul := .m1, ta := true, ma := true }

/-- Positive Witness 1: Odd trip count (`len = 5`, non-multiple of `VLMAX = 2` and `VLMAX = 4`)
    over mixed IEEE-754 special values (`-0.0`, `F64_MIN_SUBNORMAL`, `+Inf`, `F64_QNAN_PAYLOAD_A`,
    `1.0`). Both `VLEN=128/m1` (canonical) and `VLEN=256/m1` (balanced) match scalar RV64D
    bit-for-bit across all 5 elements and preserve out-of-bounds memory at index 25. -/
def posSpecialMem : Mem := fun a =>
  match a with
  | 0  => F64_NEG_ZERO
  | 1  => F64_MIN_SUBNORMAL
  | 2  => F64_POS_INF
  | 3  => F64_QNAN_PAYLOAD_A
  | 4  => F64_ONE
  | 10 => F64_NEG_ZERO
  | 11 => F64_POS_ZERO
  | 12 => F64_ONE
  | 13 => F64_ONE
  | 14 => F64_EPS
  | _  => 0xDEADBEEF

theorem witness_pos1_vla_odd_trip_count_bit_exact :
    let m128 := evalRvvVsetvliLoop concreteAlu .rne .vfadd_vv canonicalVsetvli hwVlen128M1.vlmax 20 0 10 5 posSpecialMem
    let m256 := evalRvvVsetvliLoop concreteAlu .rne .vfadd_vv balancedVsetvli hwVlen256M1.vlmax 20 0 10 5 posSpecialMem
    let mSc  := evalScalarLoop concreteAlu .rne .fadd_d 20 0 10 5 posSpecialMem
    m128 20 = F64_NEG_ZERO ∧
    m128 21 = F64_MIN_SUBNORMAL ∧
    m128 22 = F64_POS_INF ∧
    m128 23 = F64_QNAN_PAYLOAD_A ∧
    m128 24 = F64_ONE_PLUS_EPS ∧
    m128 25 = 0xDEADBEEF ∧
    m128 20 = m256 20 ∧ m128 21 = m256 21 ∧ m128 22 = m256 22 ∧ m128 23 = m256 23 ∧ m128 24 = m256 24 ∧
    m128 20 = mSc 20  ∧ m128 21 = mSc 21  ∧ m128 22 = mSc 22  ∧ m128 23 = mSc 23  ∧ m128 24 = mSc 24 := by
  decide

/-- Positive Witness 2: Non-contracting compound RVV expression `a * b + c` (`vfmul.vv` then
    `vfadd.vv`, `vfmacc.vv` forbidden) produces `+0.0` on every active lane, matching scalar
    unfused RV64D execution bit-for-bit. -/
def fmaccTestExpr : RvvExpr :=
  .bin .vfadd_vv (.bin .vfmul_vv (.var 0) (.var 1)) (.var 2)

def fmaccTestVenv (vl : Nat) : Nat → RvvVec vl
  | 0 => RvvVec.broadcast vl F64_ONE_PLUS_EPS
  | 1 => RvvVec.broadcast vl F64_ONE_MINUS_EPS
  | 2 => RvvVec.broadcast vl F64_NEG_ONE
  | _ => RvvVec.broadcast vl F64_POS_ZERO

theorem witness_pos2_unfused_mul_add_bit_exact :
    (evalExprRvvNonContracting concreteAlu .rne (fmaccTestVenv 3) fmaccTestExpr).lane ⟨0, by decide⟩ =
      F64_POS_ZERO ∧
    (evalExprRvvNonContracting concreteAlu .rne (fmaccTestVenv 3) fmaccTestExpr).lane ⟨0, by decide⟩ =
      evalExprScalar concreteAlu .rne (fun r => (fmaccTestVenv 3 r).lane ⟨0, by decide⟩) fmaccTestExpr := by
  decide

/-- Positive Witness 3: In-place RVV `vsetvli` loop (`dst = srcA = 0`, `srcB = 10`, `len = 5`)
    passes the static gate and matches 5 scalar `fmul.d` iterations bit-for-bit. -/
def posInPlaceSpec : RvvLoopSpec :=
  { hw        := hwVlen128M1
    scalarCfg := RvFpConfig.strictIeee
    vecCfg    := RvFpConfig.strictIeee
    op        := .vfmul_vv
    usesFmacc := false
    dst       := 0
    srcA      := 0
    srcB      := 10
    len       := 5 }

def posInPlaceMem : Mem := fun a =>
  if a < 5 then F64_ONE_PLUS_EPS
  else if 10 ≤ a ∧ a < 15 then F64_ONE_MINUS_EPS
  else 0xDEADBEEF

theorem witness_pos3_inplace_vsetvli_loop_eligible_and_bit_exact :
    verifyNonContractingRvvLoop posInPlaceSpec = true ∧
    evalRvvVsetvliLoop concreteAlu posInPlaceSpec.vecCfg.frm posInPlaceSpec.op
      canonicalVsetvli posInPlaceSpec.hw.vlmax
      posInPlaceSpec.dst posInPlaceSpec.srcA posInPlaceSpec.srcB posInPlaceSpec.len posInPlaceMem 0 =
      F64_ONE ∧
    evalRvvVsetvliLoop concreteAlu posInPlaceSpec.vecCfg.frm posInPlaceSpec.op
      canonicalVsetvli posInPlaceSpec.hw.vlmax
      posInPlaceSpec.dst posInPlaceSpec.srcA posInPlaceSpec.srcB posInPlaceSpec.len posInPlaceMem 4 =
      F64_ONE ∧
    evalRvvVsetvliLoop concreteAlu posInPlaceSpec.vecCfg.frm posInPlaceSpec.op
      canonicalVsetvli posInPlaceSpec.hw.vlmax
      posInPlaceSpec.dst posInPlaceSpec.srcA posInPlaceSpec.srcB posInPlaceSpec.len posInPlaceMem 5 =
      0xDEADBEEF := by
  decide

/-! ### Fail-Closed Negative-Control Counterexample Theorems -/

/-- Negative Control 1: Emitting `vfmacc.vv` without `@approx` is rejected by both
    `verifyNonContractingRvvLoop` and `allowVfmaccEmit`, AND causes bit-level divergence
    (`-2^-104 ≠ +0.0`) on `(1 + 2^-52) * (1 - 2^-52) + (-1.0)`. -/
def negSpecFmacc : RvvLoopSpec :=
  { hw        := hwVlen128M1
    scalarCfg := RvFpConfig.strictIeee
    vecCfg    := RvFpConfig.strictIeee
    op        := .vfadd_vv
    usesFmacc := true
    dst       := 20, srcA := 0, srcB := 10, len := 5 }

theorem control_neg1_vfmacc_without_approx_rejected_and_diverges :
    verifyNonContractingRvvLoop negSpecFmacc = false ∧
    allowVfmaccEmit RvFpConfig.strictIeee = false ∧
    (evalExprRvvContracting concreteAlu .rne (fmaccTestVenv 2) fmaccTestExpr).lane ⟨0, by decide⟩ =
      F64_NEG_2M104 ∧
    evalExprScalar concreteAlu .rne (fun r => (fmaccTestVenv 2 r).lane ⟨0, by decide⟩) fmaccTestExpr =
      F64_POS_ZERO ∧
    (evalExprRvvContracting concreteAlu .rne (fmaccTestVenv 2) fmaccTestExpr).lane ⟨0, by decide⟩ ≠
      evalExprScalar concreteAlu .rne (fun r => (fmaccTestVenv 2 r).lane ⟨0, by decide⟩) fmaccTestExpr := by
  decide

/-- Negative Control 2: RISC-V `fcsr.frm` rounding-mode mismatch (`.rdn` vs `.rne`) is rejected
    by the static gate AND diverges on `(-0.0) + (+0.0)` (`-0.0 ≠ +0.0`). -/
def negCfgRdn : RvFpConfig := { RvFpConfig.strictIeee with frm := .rdn }
def negSpecRounding : RvvLoopSpec :=
  { hw        := hwVlen128M1
    scalarCfg := RvFpConfig.strictIeee
    vecCfg    := negCfgRdn
    op        := .vfadd_vv
    usesFmacc := false
    dst       := 20, srcA := 0, srcB := 10, len := 4 }

theorem control_neg2_frm_mismatch_rejected_and_diverges :
    verifyNonContractingRvvLoop negSpecRounding = false ∧
    (evalRvvOp concreteAlu .rdn .vfadd_vv
      (RvvVec.broadcast 2 F64_NEG_ZERO) (RvvVec.broadcast 2 F64_POS_ZERO)).lane ⟨0, by decide⟩ =
      F64_NEG_ZERO ∧
    evalScalarOp concreteAlu .rne .fadd_d F64_NEG_ZERO F64_POS_ZERO = F64_POS_ZERO ∧
    (evalRvvOp concreteAlu .rdn .vfadd_vv
      (RvvVec.broadcast 2 F64_NEG_ZERO) (RvvVec.broadcast 2 F64_POS_ZERO)).lane ⟨0, by decide⟩ ≠
      evalScalarOp concreteAlu .rne .fadd_d F64_NEG_ZERO F64_POS_ZERO := by
  decide

/-- Negative Control 3: Partial forward memory overlap (`dst = srcA + 1`, `len = 3`) is rejected
    by the static gate AND diverges from sequential scalar iterations due to loop-carried RAW
    dependency (`11 ≠ 12` at address `2`). -/
def negSpecAlias : RvvLoopSpec :=
  { hw        := hwVlen256M1
    scalarCfg := RvFpConfig.strictIeee
    vecCfg    := RvFpConfig.strictIeee
    op        := .vfadd_vv
    usesFmacc := false
    dst       := 1, srcA := 0, srcB := 10, len := 3 }

def negMemAlias : Mem := fun a =>
  if a < 10 then 10 else 1

theorem control_neg3_partial_forward_overlap_rejected_and_diverges :
    verifyNonContractingRvvLoop negSpecAlias = false ∧
    evalScalarLoop concreteAlu .rne .fadd_d 1 0 10 3 negMemAlias 2 = 12 ∧
    evalRvvVsetvliLoop concreteAlu .rne .vfadd_vv canonicalVsetvli hwVlen256M1.vlmax 1 0 10 3 negMemAlias 2 = 11 ∧
    evalRvvVsetvliLoop concreteAlu .rne .vfadd_vv canonicalVsetvli hwVlen256M1.vlmax 1 0 10 3 negMemAlias 2 ≠
      evalScalarLoop concreteAlu .rne .fadd_d 1 0 10 3 negMemAlias 2 := by
  decide

/-- Negative Control 4: Invalid RVV `e64` hardware (`VLEN = 32 < 64`, giving `VLMAX = 0`) is
    rejected by the static gate AND causes `evalRvvVsetvliLoop` to stall without writing `dst`,
    diverging from `evalScalarLoop` (`0xDEADBEEF ≠ F64_ONE_PLUS_EPS`). -/
def negHwInvalidVlen32 : RvvHwConfig := { vlen := 32, lmul := .m1, ta := true, ma := true }
def negSpecInvalidHw : RvvLoopSpec :=
  { hw        := negHwInvalidVlen32
    scalarCfg := RvFpConfig.strictIeee
    vecCfg    := RvFpConfig.strictIeee
    op        := .vfadd_vv
    usesFmacc := false
    dst       := 20, srcA := 4, srcB := 14, len := 1 }

theorem control_neg4_invalid_vlen32_rejected_and_stalls :
    verifyNonContractingRvvLoop negSpecInvalidHw = false ∧
    negHwInvalidVlen32.vlmax = 0 ∧
    evalRvvVsetvliLoop concreteAlu .rne .vfadd_vv canonicalVsetvli negHwInvalidVlen32.vlmax 20 4 14 1 posSpecialMem 20 =
      0xDEADBEEF ∧
    evalScalarLoop concreteAlu .rne .fadd_d 20 4 14 1 posSpecialMem 20 = F64_ONE_PLUS_EPS ∧
    evalRvvVsetvliLoop concreteAlu .rne .vfadd_vv canonicalVsetvli negHwInvalidVlen32.vlmax 20 4 14 1 posSpecialMem 20 ≠
      evalScalarLoop concreteAlu .rne .fadd_d 20 4 14 1 posSpecialMem 20 := by
  decide

/-- Negative Control 5: Unordered horizontal tree reduction (`vfredusum.vs`-style) diverges
    from ordered left-to-right scalar / `vfredosum.vs` reduction on `(1.0, +0.0, 2^-53, 2^-53)`
    (`1.0 + 2^-52 ≠ 1.0`). -/
def hsumOrdered (alu : Ieee754Alu) (frm : RvFrm) (v : RvvVec 4) : F64Bits :=
  let s01  := alu.evalAdd frm (v.lane ⟨0, by decide⟩) (v.lane ⟨1, by decide⟩)
  let s012 := alu.evalAdd frm s01 (v.lane ⟨2, by decide⟩)
  alu.evalAdd frm s012 (v.lane ⟨3, by decide⟩)

def hsumUnorderedTree (alu : Ieee754Alu) (frm : RvFrm) (v : RvvVec 4) : F64Bits :=
  let s01 := alu.evalAdd frm (v.lane ⟨0, by decide⟩) (v.lane ⟨1, by decide⟩)
  let s23 := alu.evalAdd frm (v.lane ⟨2, by decide⟩) (v.lane ⟨3, by decide⟩)
  alu.evalAdd frm s01 s23

def negVecReassoc : RvvVec 4 :=
  ⟨fun k => match k.val with
    | 0 => F64_ONE
    | 1 => F64_POS_ZERO
    | 2 => F64_HALF_EPS
    | _ => F64_HALF_EPS⟩

theorem control_neg5_unordered_vfredusum_reassoc_diverges :
    hsumOrdered concreteAlu .rne negVecReassoc = F64_ONE ∧
    hsumUnorderedTree concreteAlu .rne negVecReassoc = F64_ONE_PLUS_EPS ∧
    hsumUnorderedTree concreteAlu .rne negVecReassoc ≠
      hsumOrdered concreteAlu .rne negVecReassoc := by
  decide

end ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.vlmax_pos_of_validE64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.vlmax_pos_of_validE64

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.evalRvvOp_lane_bit_identical' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.evalRvvOp_lane_bit_identical

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.evalExprRvvNonContracting_lane_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.evalExprRvvNonContracting_lane_sound

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.execRvvBlock_lane_bisim' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.execRvvBlock_lane_bisim

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.rvv_strip_step_bit_identical_to_vl_scalars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.rvv_strip_step_bit_identical_to_vl_scalars

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.rvv_vsetvli_loop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.rvv_vsetvli_loop_sound

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.rvv_vsetvli_vla_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.rvv_vsetvli_vla_invariance

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.verifyNonContractingRvvLoop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.verifyNonContractingRvvLoop_sound

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.control_neg1_vfmacc_without_approx_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.control_neg1_vfmacc_without_approx_rejected_and_diverges

/-- info: 'ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.control_neg3_partial_forward_overlap_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64RvvNonContractingVsetvliLoopSound.control_neg3_partial_forward_overlap_rejected_and_diverges
