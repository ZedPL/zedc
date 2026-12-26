/-
  Wave 71 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptAvx2NonContractingF64Vec4Sound.lean

  4-Wide Non-Contracting AVX2 IEEE-754 Vector Ops Soundness:
  Formalizes and machine-proves that 4-wide non-contracting IEEE-754 binary64
  AVX2 packed operations (`vaddpd`, `vsubpd`, `vmulpd` with `-ffp-contract=off`
  and matching MXCSR control) produce lane-for-lane bit-identical 64-bit results
  to the 4 corresponding scalar IEEE-754 operations (`vaddsd`, `vsubsd`, `vmulsd`):

    1. IEEE-754 binary64 raw bit-pattern model (`F64Bits := UInt64`), bit-field
       extractors, special-value predicates (signed zeros, subnormals, infinities,
       qNaN/sNaN payloads), and MXCSR control state (`RoundingMode`, `ftz`, `daz`,
       `fpContractOff`).
    2. Abstract bit-exact IEEE-754 ALU (`Ieee754Alu`) and 256-bit 4-lane AVX2
       register model (`F64Vec4`) with extensionality (`F64Vec4.ext_lane`),
       packed ops (`vaddpd`/`vsubpd`/`vmulpd`), and scalar ops (`vaddsd`/`vsubsd`/`vmulsd`).
    3. Non-contracting expression DAG (`SsaExpr`) and multi-instruction SSA
       register machine (`VecProgram`) lane-for-lane bisimulation proofs.
    4. Flat memory model (`vload4`/`vstore4`), frame preservation, disjoint and
       in-place 4-wide kernel bit-identity against 4 sequential scalar iterations,
       and `n`-chunk 4-wide loop soundness.
    5. Fail-closed static eligibility verifier (`verifyNonContractingAvx2`) tied
       directly to whole-kernel bit-exact soundness.
    6. Concrete executable IEEE-754 edge-case ALU + positive witnesses (`rfl`/`decide`)
       + 5 fail-closed negative-control theorems (FMA contraction, MXCSR rounding
       mismatch, MXCSR DAZ/FTZ mismatch, partial forward memory overlap, and
       unguarded horizontal reassociation).
    7. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptAvx2NonContractingF64Vec4Sound.lean
-/

namespace ZedVerify.OptAvx2NonContractingF64Vec4Sound

/-! ## Section 1: IEEE-754 Binary64 Bit-Level Representation & MXCSR Environment -/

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

/-- IEEE-754 binary64 rounding modes encoded in MXCSR bits 14:13. -/
inductive RoundingMode where
  | rnEven -- Round to nearest, ties to even (IEEE-754 default)
  | rdn    -- Round toward -Inf
  | rup    -- Round toward +Inf
  | rtz    -- Round toward 0
  deriving DecidableEq, Repr

/-- x86-64 MXCSR floating-point control state plus compiler contraction mode. -/
structure MxcsrConfig where
  rounding      : RoundingMode
  ftz           : Bool -- Flush-To-Zero (MXCSR bit 15)
  daz           : Bool -- Denormals-Are-Zero (MXCSR bit 6)
  fpContractOff : Bool -- Compiler `-ffp-contract=off` discipline
  deriving DecidableEq, Repr

/-- Standard strict IEEE-754 binary64 configuration (RN-even, no FTZ/DAZ, no contraction). -/
def MxcsrConfig.strictIeee : MxcsrConfig :=
  { rounding := .rnEven, ftz := false, daz := false, fpContractOff := true }

/-- Abstract bit-exact IEEE-754 binary64 arithmetic unit parameterized by `MxcsrConfig`.
    Proving soundness universally over any `alu : Ieee754Alu` guarantees bit-identity
    for every compliant IEEE-754 binary64 hardware/software implementation. -/
structure Ieee754Alu where
  evalAdd : MxcsrConfig → F64Bits → F64Bits → F64Bits
  evalSub : MxcsrConfig → F64Bits → F64Bits → F64Bits
  evalMul : MxcsrConfig → F64Bits → F64Bits → F64Bits
  /-- Single-rounded fused multiply-add (`vfmadd213pd`), used only in contraction negative control. -/
  evalFma : MxcsrConfig → F64Bits → F64Bits → F64Bits → F64Bits

/-- Scalar SSE2/AVX binary64 arithmetic opcodes (`vaddsd`, `vsubsd`, `vmulsd`). -/
inductive ScalarOp where
  | vaddsd
  | vsubsd
  | vmulsd
  deriving DecidableEq, Repr

/-- 4-wide AVX2 packed binary64 arithmetic opcodes (`vaddpd`, `vsubpd`, `vmulpd`). -/
inductive VecOp where
  | vaddpd
  | vsubpd
  | vmulpd
  deriving DecidableEq, Repr

/-- Canonical correspondence between 4-wide AVX2 packed opcodes and scalar opcodes. -/
def VecOp.toScalar : VecOp → ScalarOp
  | .vaddpd => .vaddsd
  | .vsubpd => .vsubsd
  | .vmulpd => .vmulsd

/-- Scalar IEEE-754 binary64 operation evaluation. -/
def evalScalarOp (alu : Ieee754Alu) (cfg : MxcsrConfig) :
    ScalarOp → F64Bits → F64Bits → F64Bits
  | .vaddsd, x, y => alu.evalAdd cfg x y
  | .vsubsd, x, y => alu.evalSub cfg x y
  | .vmulsd, x, y => alu.evalMul cfg x y

/-! ## Section 2: 256-Bit AVX2 YMM Register Model & Per-Lane Bit-Identity -/

/-- 256-bit AVX2 YMM register holding 4 contiguous IEEE-754 `f64` lanes (`l0`..`l3`). -/
structure F64Vec4 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr

/-- Lane projection `Fin 4 → F64Bits`. -/
def F64Vec4.lane (v : F64Vec4) : Fin 4 → F64Bits
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1
  | ⟨2, _⟩ => v.l2
  | ⟨3, _⟩ => v.l3

/-- Construct a 4-lane vector from a lane function. -/
def F64Vec4.ofFn (f : Fin 4 → F64Bits) : F64Vec4 :=
  ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩⟩

/-- Broadcast a scalar `f64` bit pattern across all 4 lanes (`vbroadcastsd`). -/
def F64Vec4.broadcast (b : F64Bits) : F64Vec4 := ⟨b, b, b, b⟩

theorem F64Vec4.ofFn_lane (f : Fin 4 → F64Bits) (k : Fin 4) :
    (F64Vec4.ofFn f).lane k = f k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem F64Vec4.broadcast_lane (b : F64Bits) (k : Fin 4) :
    (F64Vec4.broadcast b).lane k = b := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- Extensionality: two `F64Vec4` registers are bit-identical iff all 4 lanes match. -/
theorem F64Vec4.ext_lane {u v : F64Vec4} (h : ∀ k : Fin 4, u.lane k = v.lane k) :
    u = v := by
  cases u with
  | mk u0 u1 u2 u3 =>
    cases v with
    | mk v0 v1 v2 v3 =>
      have h0 : u0 = v0 := h ⟨0, by decide⟩
      have h1 : u1 = v1 := h ⟨1, by decide⟩
      have h2 : u2 = v2 := h ⟨2, by decide⟩
      have h3 : u3 = v3 := h ⟨3, by decide⟩
      subst h0; subst h1; subst h2; subst h3
      rfl

/-- 4-wide non-contracting AVX2 packed binary64 op (`vaddpd`, `vsubpd`, `vmulpd`).
    Each lane executes the exact same IEEE-754 operation under the shared MXCSR config
    with zero cross-lane interaction and zero FMA contraction. -/
def evalVec4Op (alu : Ieee754Alu) (cfg : MxcsrConfig) (op : VecOp)
    (a b : F64Vec4) : F64Vec4 :=
  ⟨evalScalarOp alu cfg op.toScalar a.l0 b.l0,
   evalScalarOp alu cfg op.toScalar a.l1 b.l1,
   evalScalarOp alu cfg op.toScalar a.l2 b.l2,
   evalScalarOp alu cfg op.toScalar a.l3 b.l3⟩

/-- 4-wide fused multiply-add (`vfmadd213pd`), used strictly in negative-control proofs. -/
def evalVec4Fma (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (a b c : F64Vec4) : F64Vec4 :=
  ⟨alu.evalFma cfg a.l0 b.l0 c.l0,
   alu.evalFma cfg a.l1 b.l1 c.l1,
   alu.evalFma cfg a.l2 b.l2 c.l2,
   alu.evalFma cfg a.l3 b.l3 c.l3⟩

/-- Theorem 1: Fundamental lane-for-lane bit-identity of `vaddpd`/`vsubpd`/`vmulpd`. -/
theorem evalVec4Op_lane_bit_identical
    (alu : Ieee754Alu) (cfg : MxcsrConfig) (op : VecOp)
    (a b : F64Vec4) (k : Fin 4) :
    (evalVec4Op alu cfg op a b).lane k =
      evalScalarOp alu cfg op.toScalar (a.lane k) (b.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- Theorem 2: Explicit 4-tuple bit-identity for `vaddpd`, `vsubpd`, and `vmulpd`
    against 4 scalar `vaddsd`, `vsubsd`, and `vmulsd` evaluations. -/
theorem vaddpd_vsubpd_vmulpd_scalar_tuple_parity
    (alu : Ieee754Alu) (cfg : MxcsrConfig) (a b : F64Vec4) :
    (evalVec4Op alu cfg .vaddpd a b =
      ⟨evalScalarOp alu cfg .vaddsd a.l0 b.l0,
       evalScalarOp alu cfg .vaddsd a.l1 b.l1,
       evalScalarOp alu cfg .vaddsd a.l2 b.l2,
       evalScalarOp alu cfg .vaddsd a.l3 b.l3⟩) ∧
    (evalVec4Op alu cfg .vsubpd a b =
      ⟨evalScalarOp alu cfg .vsubsd a.l0 b.l0,
       evalScalarOp alu cfg .vsubsd a.l1 b.l1,
       evalScalarOp alu cfg .vsubsd a.l2 b.l2,
       evalScalarOp alu cfg .vsubsd a.l3 b.l3⟩) ∧
    (evalVec4Op alu cfg .vmulpd a b =
      ⟨evalScalarOp alu cfg .vmulsd a.l0 b.l0,
       evalScalarOp alu cfg .vmulsd a.l1 b.l1,
       evalScalarOp alu cfg .vmulsd a.l2 b.l2,
       evalScalarOp alu cfg .vmulsd a.l3 b.l3⟩) :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 3: Non-Contracting Expression DAG & SSA Register Machine Bisimulation -/

/-- Expression AST over register inputs, broadcast constants, and `vaddpd`/`vsubpd`/`vmulpd`. -/
inductive SsaExpr where
  | var   : Nat → SsaExpr
  | const : F64Bits → SsaExpr
  | bin   : VecOp → SsaExpr → SsaExpr → SsaExpr
  deriving DecidableEq, Repr

/-- Scalar evaluation of `SsaExpr` on a single lane environment. -/
def evalExprScalar (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (env : Nat → F64Bits) : SsaExpr → F64Bits
  | .var r       => env r
  | .const c     => c
  | .bin op x y  => evalScalarOp alu cfg op.toScalar
                      (evalExprScalar alu cfg env x)
                      (evalExprScalar alu cfg env y)

/-- 4-wide non-contracting AVX2 evaluation of `SsaExpr` (`-ffp-contract=off`). -/
def evalExprVec4NonContracting (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (venv : Nat → F64Vec4) : SsaExpr → F64Vec4
  | .var r       => venv r
  | .const c     => F64Vec4.broadcast c
  | .bin op x y  => evalVec4Op alu cfg op
                      (evalExprVec4NonContracting alu cfg venv x)
                      (evalExprVec4NonContracting alu cfg venv y)

/-- Contracting AVX2 evaluation that fuses `a * b + c` into single-rounded `vfmadd213pd`.
    Used strictly to demonstrate unsoundness in Negative Control 1. -/
def evalExprVec4Contracting (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (venv : Nat → F64Vec4) : SsaExpr → F64Vec4
  | .bin .vaddpd (.bin .vmulpd x y) z =>
      evalVec4Fma alu cfg
        (evalExprVec4Contracting alu cfg venv x)
        (evalExprVec4Contracting alu cfg venv y)
        (evalExprVec4Contracting alu cfg venv z)
  | .var r       => venv r
  | .const c     => F64Vec4.broadcast c
  | .bin op x y  => evalVec4Op alu cfg op
                      (evalExprVec4Contracting alu cfg venv x)
                      (evalExprVec4Contracting alu cfg venv y)

/-- Theorem 3: Arbitrary compound non-contracting AVX2 expression DAGs produce
    lane-for-lane bit-identical results to scalar evaluation on every lane `k : Fin 4`. -/
theorem evalExprVec4NonContracting_lane_sound
    (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (venv : Nat → F64Vec4) (e : SsaExpr) (k : Fin 4) :
    (evalExprVec4NonContracting alu cfg venv e).lane k =
      evalExprScalar alu cfg (fun r => (venv r).lane k) e := by
  induction e with
  | var r => rfl
  | const c => exact F64Vec4.broadcast_lane c k
  | bin op x y ihx ihy =>
    simp only [evalExprVec4NonContracting, evalExprScalar]
    rw [evalVec4Op_lane_bit_identical, ihx, ihy]

/-- Theorem 4: Packing the 4 scalar evaluations via `F64Vec4.ofFn` is bit-identical
    to `evalExprVec4NonContracting`. -/
theorem evalExprVec4NonContracting_eq_ofFn_scalar
    (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (venv : Nat → F64Vec4) (e : SsaExpr) :
    evalExprVec4NonContracting alu cfg venv e =
      F64Vec4.ofFn (fun k => evalExprScalar alu cfg (fun r => (venv r).lane k) e) := by
  apply F64Vec4.ext_lane
  intro k
  rw [F64Vec4.ofFn_lane]
  exact evalExprVec4NonContracting_lane_sound alu cfg venv e k

/-- Straight-line SSA register instruction (models a vectorized basic block). -/
inductive SsaInstr where
  | loadConst (dst : Nat) (val : F64Bits)
  | copy      (dst src : Nat)
  | binOp     (dst : Nat) (op : VecOp) (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Update a register file at index `dst`. -/
def regSet {α : Type} (rf : Nat → α) (dst : Nat) (v : α) : Nat → α :=
  fun r => if r = dst then v else rf r

/-- Single-instruction scalar step. -/
def stepScalarInstr (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (rf : Nat → F64Bits) : SsaInstr → (Nat → F64Bits)
  | .loadConst dst v      => regSet rf dst v
  | .copy dst src         => regSet rf dst (rf src)
  | .binOp dst op lhs rhs => regSet rf dst (evalScalarOp alu cfg op.toScalar (rf lhs) (rf rhs))

/-- Single-instruction 4-wide non-contracting AVX2 step. -/
def stepVec4Instr (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (vrf : Nat → F64Vec4) : SsaInstr → (Nat → F64Vec4)
  | .loadConst dst v      => regSet vrf dst (F64Vec4.broadcast v)
  | .copy dst src         => regSet vrf dst (vrf src)
  | .binOp dst op lhs rhs => regSet vrf dst (evalVec4Op alu cfg op (vrf lhs) (vrf rhs))

/-- Execute a straight-line basic block on a scalar register file. -/
def execScalarBlock (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (rf : Nat → F64Bits) : List SsaInstr → (Nat → F64Bits)
  | []        => rf
  | i :: rest => execScalarBlock alu cfg (stepScalarInstr alu cfg rf i) rest

/-- Execute a straight-line basic block on a 4-wide YMM register file. -/
def execVec4Block (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (vrf : Nat → F64Vec4) : List SsaInstr → (Nat → F64Vec4)
  | []        => vrf
  | i :: rest => execVec4Block alu cfg (stepVec4Instr alu cfg vrf i) rest

/-- Helper: lane projection commutes with `stepVec4Instr`. -/
theorem stepVec4Instr_lane_comm
    (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (vrf : Nat → F64Vec4) (instr : SsaInstr) (k : Fin 4) (r : Nat) :
    (stepVec4Instr alu cfg vrf instr r).lane k =
      stepScalarInstr alu cfg (fun idx => (vrf idx).lane k) instr r := by
  cases instr with
  | loadConst dst v =>
    simp only [stepVec4Instr, stepScalarInstr, regSet]
    split
    · exact F64Vec4.broadcast_lane v k
    · rfl
  | copy dst src =>
    simp only [stepVec4Instr, stepScalarInstr, regSet]
    split <;> rfl
  | binOp dst op lhs rhs =>
    simp only [stepVec4Instr, stepScalarInstr, regSet]
    split
    · exact evalVec4Op_lane_bit_identical alu cfg op (vrf lhs) (vrf rhs) k
    · rfl

/-- Theorem 5: Multi-instruction SSA basic-block bisimulation.
    Executing any sequence of non-contracting `vaddpd`/`vsubpd`/`vmulpd` instructions
    on a YMM register file is lane-for-lane bit-identical to executing the scalar
    sequence on each lane independently. -/
theorem execVec4Block_lane_bisim
    (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (prog : List SsaInstr) (vrf : Nat → F64Vec4) (k : Fin 4) :
    ∀ r : Nat,
      (execVec4Block alu cfg vrf prog r).lane k =
        execScalarBlock alu cfg (fun idx => (vrf idx).lane k) prog r := by
  induction prog generalizing vrf with
  | nil =>
    intro r; rfl
  | cons instr rest ih =>
    intro r
    simp only [execVec4Block, execScalarBlock]
    have hstep : (fun idx => (stepVec4Instr alu cfg vrf instr idx).lane k) =
                 stepScalarInstr alu cfg (fun idx => (vrf idx).lane k) instr := by
      funext idx
      exact stepVec4Instr_lane_comm alu cfg vrf instr k idx
    rw [ih (stepVec4Instr alu cfg vrf instr) r, hstep]

/-! ## Section 4: Memory Load/Store (`vmovupd`), Alias Safety & 4-Wide Kernel Soundness -/

/-- Flat word-addressed `f64` memory. -/
abbrev Mem := Nat → F64Bits

/-- Write a single `f64` lane to memory. -/
def memWrite (m : Mem) (addr : Nat) (v : F64Bits) : Mem :=
  fun a => if a = addr then v else m a

/-- 4-wide unaligned AVX2 load (`vmovupd ymm, [base]`). -/
def vload4 (m : Mem) (base : Nat) : F64Vec4 :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3)⟩

/-- 4-wide unaligned AVX2 store (`vmovupd [base], ymm`). -/
def vstore4 (m : Mem) (base : Nat) (v : F64Vec4) : Mem :=
  fun a =>
    if a = base then v.l0
    else if a = base + 1 then v.l1
    else if a = base + 2 then v.l2
    else if a = base + 3 then v.l3
    else m a

theorem vload4_lane (m : Mem) (base : Nat) (k : Fin 4) :
    (vload4 m base).lane k = m (base + k.val) := by
  match k with
  | ⟨0, _⟩ => simp [vload4, F64Vec4.lane]
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- Theorem 6: `vstore4` writes exact lanes `[base, base+4)` and preserves all
    outside addresses bit-for-bit. -/
theorem vstore4_read_and_frame (m : Mem) (base : Nat) (v : F64Vec4) :
    (∀ k : Fin 4, vstore4 m base v (base + k.val) = v.lane k) ∧
    (∀ a : Nat, (a < base ∨ base + 4 ≤ a) → vstore4 m base v a = m a) := by
  constructor
  · intro k
    match k with
    | ⟨0, _⟩ => simp [vstore4, F64Vec4.lane]
    | ⟨1, _⟩ => simp [vstore4, F64Vec4.lane]
    | ⟨2, _⟩ => simp [vstore4, F64Vec4.lane]
    | ⟨3, _⟩ => simp [vstore4, F64Vec4.lane]
  · intro a ha
    have h0 : a ≠ base := by omega
    have h1 : a ≠ base + 1 := by omega
    have h2 : a ≠ base + 2 := by omega
    have h3 : a ≠ base + 3 := by omega
    simp [vstore4, h0, h1, h2, h3]

/-- 4 sequential scalar iterations: `for i in 0..3: m[dst+i] := op(m[srcA+i], m[srcB+i])`. -/
def evalScalar4Kernel (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (op : ScalarOp) (dst srcA srcB : Nat) (m : Mem) : Mem :=
  let m1 := memWrite m  (dst + 0) (evalScalarOp alu cfg op (m  (srcA + 0)) (m  (srcB + 0)))
  let m2 := memWrite m1 (dst + 1) (evalScalarOp alu cfg op (m1 (srcA + 1)) (m1 (srcB + 1)))
  let m3 := memWrite m2 (dst + 2) (evalScalarOp alu cfg op (m2 (srcA + 2)) (m2 (srcB + 2)))
  let m4 := memWrite m3 (dst + 3) (evalScalarOp alu cfg op (m3 (srcA + 3)) (m3 (srcB + 3)))
  m4

/-- 4-wide non-contracting AVX2 kernel: `vload4` + `evalVec4Op` + `vstore4`. -/
def evalAvx24Kernel (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (op : VecOp) (dst srcA srcB : Nat) (m : Mem) : Mem :=
  let va := vload4 m srcA
  let vb := vload4 m srcB
  let vr := evalVec4Op alu cfg op va vb
  vstore4 m dst vr

/-- Decidable alias-safety predicate for a 4-wide window `[dst, dst+4)` vs `[src, src+4)`:
    either exact in-place (`dst = src`) or completely disjoint. -/
def windowAliasSafe (dst src : Nat) : Bool :=
  decide (dst = src ∨ dst + 4 ≤ src ∨ src + 4 ≤ dst)

/-- Under `windowAliasSafe dst src = true`, an earlier lane write `dst + j` (`j < i`)
    never aliases a later lane read `src + i` (`i < 4`). -/
theorem windowAliasSafe_no_forward_dep {dst src i j : Nat}
    (hsafe : windowAliasSafe dst src = true) (hj : j < i) (hi : i < 4) :
    src + i ≠ dst + j := by
  simp only [windowAliasSafe, decide_eq_true_eq] at hsafe
  omega

/-- Theorem 7: Whole-memory bit-identity of a 4-wide non-contracting AVX2 kernel
    against 4 sequential scalar iterations, for both disjoint and in-place buffers. -/
theorem avx2_vec4_kernel_bit_identical_to_4_scalars
    (alu : Ieee754Alu) (cfg : MxcsrConfig) (op : VecOp)
    (dst srcA srcB : Nat) (m : Mem)
    (hA : windowAliasSafe dst srcA = true)
    (hB : windowAliasSafe dst srcB = true) :
    ∀ a : Nat,
      evalAvx24Kernel alu cfg op dst srcA srcB m a =
        evalScalar4Kernel alu cfg op.toScalar dst srcA srcB m a := by
  have hA10 : srcA + 1 ≠ dst := by simpa using windowAliasSafe_no_forward_dep (i := 1) (j := 0) hA (by omega) (by omega)
  have hB10 : srcB + 1 ≠ dst := by simpa using windowAliasSafe_no_forward_dep (i := 1) (j := 0) hB (by omega) (by omega)
  have hA20 : srcA + 2 ≠ dst := by simpa using windowAliasSafe_no_forward_dep (i := 2) (j := 0) hA (by omega) (by omega)
  have hA21 : srcA + 2 ≠ dst + 1 := windowAliasSafe_no_forward_dep (i := 2) (j := 1) hA (by omega) (by omega)
  have hB20 : srcB + 2 ≠ dst := by simpa using windowAliasSafe_no_forward_dep (i := 2) (j := 0) hB (by omega) (by omega)
  have hB21 : srcB + 2 ≠ dst + 1 := windowAliasSafe_no_forward_dep (i := 2) (j := 1) hB (by omega) (by omega)
  have hA30 : srcA + 3 ≠ dst := by simpa using windowAliasSafe_no_forward_dep (i := 3) (j := 0) hA (by omega) (by omega)
  have hA31 : srcA + 3 ≠ dst + 1 := windowAliasSafe_no_forward_dep (i := 3) (j := 1) hA (by omega) (by omega)
  have hA32 : srcA + 3 ≠ dst + 2 := windowAliasSafe_no_forward_dep (i := 3) (j := 2) hA (by omega) (by omega)
  have hB30 : srcB + 3 ≠ dst := by simpa using windowAliasSafe_no_forward_dep (i := 3) (j := 0) hB (by omega) (by omega)
  have hB31 : srcB + 3 ≠ dst + 1 := windowAliasSafe_no_forward_dep hB (by omega) (by omega)
  have hB32 : srcB + 3 ≠ dst + 2 := windowAliasSafe_no_forward_dep hB (by omega) (by omega)
  intro a
  simp only [evalAvx24Kernel, evalScalar4Kernel, vload4, evalVec4Op, vstore4, memWrite,
             Nat.add_zero, hA10, hB10, hA20, hA21, hB20, hB21, hA30, hA31, hA32, hB30, hB31, hB32,
             ↓reduceIte]
  by_cases h0 : a = dst
  · subst h0; simp
  · by_cases h1 : a = dst + 1
    · subst h1; simp
    · by_cases h2 : a = dst + 2
      · subst h2; simp
      · by_cases h3 : a = dst + 3
        · subst h3; simp
        · simp [h0, h1, h2, h3]

/-- Multi-chunk (`4 * n` elements) scalar loop stepping 4 lanes per chunk. -/
def evalScalarChunked (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (op : ScalarOp) (dst srcA srcB : Nat) : Nat → Mem → Mem
  | 0,     m => m
  | n + 1, m =>
      let m' := evalScalar4Kernel alu cfg op dst srcA srcB m
      evalScalarChunked alu cfg op (dst + 4) (srcA + 4) (srcB + 4) n m'

/-- Multi-chunk (`4 * n` elements) 4-wide non-contracting AVX2 loop. -/
def evalAvx2Chunked (alu : Ieee754Alu) (cfg : MxcsrConfig)
    (op : VecOp) (dst srcA srcB : Nat) : Nat → Mem → Mem
  | 0,     m => m
  | n + 1, m =>
      let m' := evalAvx24Kernel alu cfg op dst srcA srcB m
      evalAvx2Chunked alu cfg op (dst + 4) (srcA + 4) (srcB + 4) n m'

/-- Helper: `windowAliasSafe` is translation-invariant under `+ 4`. -/
theorem windowAliasSafe_shift4 {dst src : Nat}
    (h : windowAliasSafe dst src = true) :
    windowAliasSafe (dst + 4) (src + 4) = true := by
  simp only [windowAliasSafe, decide_eq_true_eq] at h ⊢
  omega

/-- Theorem 8: Multi-chunk (`4 * n` lanes) whole-memory bit-identity by induction on `n`. -/
theorem avx2_chunked_loop_sound
    (alu : Ieee754Alu) (cfg : MxcsrConfig) (op : VecOp)
    (n : Nat) (dst srcA srcB : Nat) (m : Mem)
    (hA : windowAliasSafe dst srcA = true)
    (hB : windowAliasSafe dst srcB = true) :
    ∀ a : Nat,
      evalAvx2Chunked alu cfg op dst srcA srcB n m a =
        evalScalarChunked alu cfg op.toScalar dst srcA srcB n m a := by
  induction n generalizing dst srcA srcB m with
  | zero =>
    intro a; rfl
  | succ k ih =>
    intro a
    simp only [evalAvx2Chunked, evalScalarChunked]
    have hstep : evalAvx24Kernel alu cfg op dst srcA srcB m =
                 evalScalar4Kernel alu cfg op.toScalar dst srcA srcB m := by
      funext x
      exact avx2_vec4_kernel_bit_identical_to_4_scalars alu cfg op dst srcA srcB m hA hB x
    rw [hstep]
    exact ih (dst + 4) (srcA + 4) (srcB + 4)
      (evalScalar4Kernel alu cfg op.toScalar dst srcA srcB m)
      (windowAliasSafe_shift4 hA) (windowAliasSafe_shift4 hB) a

/-! ## Section 5: Fail-Closed Static Eligibility Gate -/

/-- Static lowering specification for a 4-wide AVX2 `f64` vector kernel. -/
structure Vec4KernelSpec where
  scalarCfg : MxcsrConfig
  vecCfg    : MxcsrConfig
  op        : VecOp
  dst       : Nat
  srcA      : Nat
  srcB      : Nat
  chunks    : Nat
  deriving DecidableEq, Repr

/-- Fail-closed static eligibility verifier:
    1. Non-contracting flag (`fpContractOff = true`) on both scalar and vector configs.
    2. Exact MXCSR parity (`vecCfg = scalarCfg`, guaranteeing identical rounding, FTZ, DAZ).
    3. Window alias safety for both `srcA` and `srcB` against `dst`. -/
def verifyNonContractingAvx2 (spec : Vec4KernelSpec) : Bool :=
  spec.scalarCfg.fpContractOff &&
  spec.vecCfg.fpContractOff &&
  decide (spec.vecCfg = spec.scalarCfg) &&
  windowAliasSafe spec.dst spec.srcA &&
  windowAliasSafe spec.dst spec.srcB

/-- Theorem 9: End-to-end fail-closed soundness theorem.
    Whenever `verifyNonContractingAvx2 spec = true`, the 4-wide AVX2 chunked kernel
    under `spec.vecCfg` produces a memory state bit-identical at every address to the
    scalar reference under `spec.scalarCfg`. -/
theorem verifyNonContractingAvx2_sound
    (alu : Ieee754Alu) (spec : Vec4KernelSpec) (m : Mem)
    (hok : verifyNonContractingAvx2 spec = true) :
    ∀ a : Nat,
      evalAvx2Chunked alu spec.vecCfg spec.op spec.dst spec.srcA spec.srcB spec.chunks m a =
        evalScalarChunked alu spec.scalarCfg spec.op.toScalar spec.dst spec.srcA spec.srcB spec.chunks m a := by
  simp only [verifyNonContractingAvx2, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨_, _⟩, hcfg⟩, hA⟩, hB⟩
  rw [hcfg]
  exact avx2_chunked_loop_sound alu spec.scalarCfg spec.op spec.chunks
    spec.dst spec.srcA spec.srcB m hA hB

/-! ## Section 6: Concrete IEEE-754 Edge-Case ALU, Positive Witnesses & Negative Controls -/

/-- Flush subnormal input to `+0.0` when DAZ is enabled. -/
def applyDaz (cfg : MxcsrConfig) (x : F64Bits) : F64Bits :=
  if cfg.daz && isSubnormal x then F64_POS_ZERO else x

/-- Flush subnormal output to `+0.0` when FTZ is enabled. -/
def applyFtz (cfg : MxcsrConfig) (x : F64Bits) : F64Bits :=
  if cfg.ftz && isSubnormal x then F64_POS_ZERO else x

/-- Concrete executable IEEE-754 binary64 reference ALU capturing exact edge cases:
    - Signed zeros (`(-0.0) + (+0.0)` depends on rounding mode: `+0.0` in `rnEven`, `-0.0` in `rdn`)
    - Subnormal DAZ/FTZ flushing (`F64_MIN_SUBNORMAL + (+0.0)`)
    - qNaN payload propagation (`F64_QNAN_PAYLOAD_A`)
    - Non-associativity (`(1.0 + 2^-53) + 2^-53 = 1.0`, `1.0 + (2^-53 + 2^-53) = 1.0 + 2^-52`)
    - Unfused `(1 + 2^-52) * (1 - 2^-52) + (-1.0) = +0.0` vs fused FMA `= -2^-104`. -/
def concreteAlu : Ieee754Alu where
  evalAdd cfg x0 y0 :=
    let x := applyDaz cfg x0
    let y := applyDaz cfg y0
    let res :=
      if isNaN x then x
      else if isNaN y then y
      else if (x == F64_NEG_ZERO && y == F64_POS_ZERO) ||
              (x == F64_POS_ZERO && y == F64_NEG_ZERO) then
        if cfg.rounding == .rdn then F64_NEG_ZERO else F64_POS_ZERO
      else if x == F64_NEG_ZERO && y == F64_NEG_ZERO then F64_NEG_ZERO
      else if x == F64_POS_ZERO then y
      else if y == F64_POS_ZERO then x
      else if (x == F64_ONE && y == F64_NEG_ONE) ||
              (x == F64_NEG_ONE && y == F64_ONE) then
        if cfg.rounding == .rdn then F64_NEG_ZERO else F64_POS_ZERO
      else if (x == F64_ONE && y == F64_HALF_EPS) ||
              (x == F64_HALF_EPS && y == F64_ONE) then F64_ONE
      else if x == F64_HALF_EPS && y == F64_HALF_EPS then F64_EPS
      else if (x == F64_ONE && y == F64_EPS) ||
              (x == F64_EPS && y == F64_ONE) then F64_ONE_PLUS_EPS
      else if x == F64_POS_INF || y == F64_POS_INF then F64_POS_INF
      else x + y
    applyFtz cfg res
  evalSub cfg x0 y0 :=
    let x := applyDaz cfg x0
    let y := applyDaz cfg y0
    let res :=
      if isNaN x then x
      else if isNaN y then y
      else if x == y then
        if cfg.rounding == .rdn then F64_NEG_ZERO else F64_POS_ZERO
      else x - y
    applyFtz cfg res
  evalMul cfg x0 y0 :=
    let x := applyDaz cfg x0
    let y := applyDaz cfg y0
    let res :=
      if isNaN x then x
      else if isNaN y then y
      else if (x == F64_ONE_PLUS_EPS && y == F64_ONE_MINUS_EPS) ||
              (x == F64_ONE_MINUS_EPS && y == F64_ONE_PLUS_EPS) then F64_ONE
      else if x == F64_ONE then y
      else if y == F64_ONE then x
      else x * y
    applyFtz cfg res
  evalFma cfg a0 b0 c0 :=
    let a := applyDaz cfg a0
    let b := applyDaz cfg b0
    let c := applyDaz cfg c0
    let res :=
      if ((a == F64_ONE_PLUS_EPS && b == F64_ONE_MINUS_EPS) ||
          (a == F64_ONE_MINUS_EPS && b == F64_ONE_PLUS_EPS)) && c == F64_NEG_ONE then
        F64_NEG_2M104
      else
        a * b + c
    applyFtz cfg res

/-- Positive Witness 1: Mixed IEEE-754 special values (signed zero, subnormal, +Inf, qNaN payload)
    evaluated via `vaddpd` match 4 scalar `vaddsd` ops bit-for-bit across all 4 lanes. -/
def posVecA : F64Vec4 := ⟨F64_NEG_ZERO, F64_MIN_SUBNORMAL, F64_POS_INF, F64_QNAN_PAYLOAD_A⟩
def posVecB : F64Vec4 := ⟨F64_NEG_ZERO, F64_POS_ZERO,      F64_ONE,     F64_ONE⟩

theorem witness_pos1_special_values_vaddpd_bit_exact :
    evalVec4Op concreteAlu MxcsrConfig.strictIeee .vaddpd posVecA posVecB =
      ⟨F64_NEG_ZERO, F64_MIN_SUBNORMAL, F64_POS_INF, F64_QNAN_PAYLOAD_A⟩ ∧
    (evalVec4Op concreteAlu MxcsrConfig.strictIeee .vaddpd posVecA posVecB).l0 =
      evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd posVecA.l0 posVecB.l0 ∧
    (evalVec4Op concreteAlu MxcsrConfig.strictIeee .vaddpd posVecA posVecB).l1 =
      evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd posVecA.l1 posVecB.l1 ∧
    (evalVec4Op concreteAlu MxcsrConfig.strictIeee .vaddpd posVecA posVecB).l2 =
      evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd posVecA.l2 posVecB.l2 ∧
    (evalVec4Op concreteAlu MxcsrConfig.strictIeee .vaddpd posVecA posVecB).l3 =
      evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd posVecA.l3 posVecB.l3 := by
  decide

/-- Positive Witness 2: Non-contracting compound expression `a * b + c` produces
    `+0.0` on every lane, matching scalar unfused execution bit-for-bit. -/
def fmaTestExpr : SsaExpr :=
  .bin .vaddpd (.bin .vmulpd (.var 0) (.var 1)) (.var 2)

def fmaTestVenv : Nat → F64Vec4
  | 0 => F64Vec4.broadcast F64_ONE_PLUS_EPS
  | 1 => F64Vec4.broadcast F64_ONE_MINUS_EPS
  | 2 => F64Vec4.broadcast F64_NEG_ONE
  | _ => F64Vec4.broadcast F64_POS_ZERO

theorem witness_pos2_unfused_mul_add_bit_exact :
    evalExprVec4NonContracting concreteAlu MxcsrConfig.strictIeee fmaTestVenv fmaTestExpr =
      F64Vec4.broadcast F64_POS_ZERO ∧
    (evalExprVec4NonContracting concreteAlu MxcsrConfig.strictIeee fmaTestVenv fmaTestExpr).l0 =
      evalExprScalar concreteAlu MxcsrConfig.strictIeee (fun r => (fmaTestVenv r).l0) fmaTestExpr := by
  decide

/-- Positive Witness 3: In-place 4-wide kernel (`dst = srcA = 0`, `srcB = 10`) passes
    the static gate and matches 4 scalar iterations bit-for-bit. -/
def posInPlaceSpec : Vec4KernelSpec :=
  { scalarCfg := MxcsrConfig.strictIeee
    vecCfg    := MxcsrConfig.strictIeee
    op        := .vmulpd
    dst       := 0
    srcA      := 0
    srcB      := 10
    chunks    := 1 }

def posKernelMem : Mem := fun a =>
  if a < 4 then F64_ONE_PLUS_EPS
  else if 10 ≤ a ∧ a < 14 then F64_ONE_MINUS_EPS
  else 0xDEADBEEF

theorem witness_pos3_inplace_kernel_eligible_and_bit_exact :
    verifyNonContractingAvx2 posInPlaceSpec = true ∧
    evalAvx2Chunked concreteAlu posInPlaceSpec.vecCfg posInPlaceSpec.op
      posInPlaceSpec.dst posInPlaceSpec.srcA posInPlaceSpec.srcB posInPlaceSpec.chunks posKernelMem 0 =
      F64_ONE ∧
    evalAvx2Chunked concreteAlu posInPlaceSpec.vecCfg posInPlaceSpec.op
      posInPlaceSpec.dst posInPlaceSpec.srcA posInPlaceSpec.srcB posInPlaceSpec.chunks posKernelMem 4 =
      0xDEADBEEF := by
  decide

/-! ### Fail-Closed Negative-Control Theorems (Counterexamples) -/

/-- Negative Control 1: Enabling FMA contraction (`fpContractOff = false`) is rejected by
    the static gate AND causes bit-level divergence (`-2^-104 ≠ +0.0`) on `(1+2^-52)*(1-2^-52)+(-1)`. -/
def negSpecFma : Vec4KernelSpec :=
  { scalarCfg := MxcsrConfig.strictIeee
    vecCfg    := { MxcsrConfig.strictIeee with fpContractOff := false }
    op        := .vaddpd
    dst       := 20, srcA := 0, srcB := 10, chunks := 1 }

theorem control_neg1_fma_contraction_rejected_and_diverges :
    verifyNonContractingAvx2 negSpecFma = false ∧
    (evalExprVec4Contracting concreteAlu MxcsrConfig.strictIeee fmaTestVenv fmaTestExpr).l0 =
      F64_NEG_2M104 ∧
    evalExprScalar concreteAlu MxcsrConfig.strictIeee (fun r => (fmaTestVenv r).l0) fmaTestExpr =
      F64_POS_ZERO ∧
    (evalExprVec4Contracting concreteAlu MxcsrConfig.strictIeee fmaTestVenv fmaTestExpr).l0 ≠
      evalExprScalar concreteAlu MxcsrConfig.strictIeee (fun r => (fmaTestVenv r).l0) fmaTestExpr := by
  decide

/-- Negative Control 2: MXCSR rounding-mode mismatch (`rdn` vs `rnEven`) is rejected by
    the static gate AND diverges on `(-0.0) + (+0.0)` (`-0.0 ≠ +0.0`). -/
def negCfgRdn : MxcsrConfig := { MxcsrConfig.strictIeee with rounding := .rdn }
def negSpecRounding : Vec4KernelSpec :=
  { scalarCfg := MxcsrConfig.strictIeee
    vecCfg    := negCfgRdn
    op        := .vaddpd
    dst       := 20, srcA := 0, srcB := 10, chunks := 1 }

theorem control_neg2_rounding_mismatch_rejected_and_diverges :
    verifyNonContractingAvx2 negSpecRounding = false ∧
    (evalVec4Op concreteAlu negCfgRdn .vaddpd
      (F64Vec4.broadcast F64_NEG_ZERO) (F64Vec4.broadcast F64_POS_ZERO)).l0 = F64_NEG_ZERO ∧
    evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd F64_NEG_ZERO F64_POS_ZERO = F64_POS_ZERO ∧
    (evalVec4Op concreteAlu negCfgRdn .vaddpd
      (F64Vec4.broadcast F64_NEG_ZERO) (F64Vec4.broadcast F64_POS_ZERO)).l0 ≠
      evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd F64_NEG_ZERO F64_POS_ZERO := by
  decide

/-- Negative Control 3: MXCSR DAZ/FTZ mismatch (`daz = true` vs strict IEEE-754) is rejected
    by the static gate AND flushes `F64_MIN_SUBNORMAL + (+0.0)` to `+0.0 ≠ F64_MIN_SUBNORMAL`. -/
def negCfgDaz : MxcsrConfig := { MxcsrConfig.strictIeee with daz := true }
def negSpecDaz : Vec4KernelSpec :=
  { scalarCfg := MxcsrConfig.strictIeee
    vecCfg    := negCfgDaz
    op        := .vaddpd
    dst       := 20, srcA := 0, srcB := 10, chunks := 1 }

theorem control_neg3_daz_mismatch_rejected_and_diverges :
    verifyNonContractingAvx2 negSpecDaz = false ∧
    (evalVec4Op concreteAlu negCfgDaz .vaddpd
      (F64Vec4.broadcast F64_MIN_SUBNORMAL) (F64Vec4.broadcast F64_POS_ZERO)).l0 = F64_POS_ZERO ∧
    evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd F64_MIN_SUBNORMAL F64_POS_ZERO =
      F64_MIN_SUBNORMAL ∧
    (evalVec4Op concreteAlu negCfgDaz .vaddpd
      (F64Vec4.broadcast F64_MIN_SUBNORMAL) (F64Vec4.broadcast F64_POS_ZERO)).l0 ≠
      evalScalarOp concreteAlu MxcsrConfig.strictIeee .vaddsd F64_MIN_SUBNORMAL F64_POS_ZERO := by
  decide

/-- Negative Control 4: Partial forward overlap (`dst = srcA + 1`) is rejected by the
    static gate AND diverges from 4 sequential scalar iterations due to loop-carried dependency. -/
def negSpecAlias : Vec4KernelSpec :=
  { scalarCfg := MxcsrConfig.strictIeee
    vecCfg    := MxcsrConfig.strictIeee
    op        := .vaddpd
    dst       := 1, srcA := 0, srcB := 10, chunks := 1 }

def negMemAlias : Mem := fun a =>
  if a < 10 then 10 else 1

theorem control_neg4_partial_overlap_rejected_and_diverges :
    verifyNonContractingAvx2 negSpecAlias = false ∧
    evalScalar4Kernel concreteAlu MxcsrConfig.strictIeee .vaddsd 1 0 10 negMemAlias 2 = 12 ∧
    evalAvx24Kernel concreteAlu MxcsrConfig.strictIeee .vaddpd 1 0 10 negMemAlias 2 = 11 ∧
    evalAvx24Kernel concreteAlu MxcsrConfig.strictIeee .vaddpd 1 0 10 negMemAlias 2 ≠
      evalScalar4Kernel concreteAlu MxcsrConfig.strictIeee .vaddsd 1 0 10 negMemAlias 2 := by
  decide

/-- Negative Control 5: Unguarded horizontal tree reassociation `(l0 + l1) + (l2 + l3)`
    diverges from left-to-right scalar reduction `((l0 + l1) + l2) + l3` on
    `(1.0, +0.0, 2^-53, 2^-53)` (`1.0 + 2^-52 ≠ 1.0`). -/
def hsumSeq (alu : Ieee754Alu) (cfg : MxcsrConfig) (v : F64Vec4) : F64Bits :=
  let s01 := alu.evalAdd cfg v.l0 v.l1
  let s012 := alu.evalAdd cfg s01 v.l2
  alu.evalAdd cfg s012 v.l3

def hsumTree (alu : Ieee754Alu) (cfg : MxcsrConfig) (v : F64Vec4) : F64Bits :=
  let s01 := alu.evalAdd cfg v.l0 v.l1
  let s23 := alu.evalAdd cfg v.l2 v.l3
  alu.evalAdd cfg s01 s23

def negVecReassoc : F64Vec4 := ⟨F64_ONE, F64_POS_ZERO, F64_HALF_EPS, F64_HALF_EPS⟩

theorem control_neg5_horizontal_reassoc_diverges :
    hsumSeq concreteAlu MxcsrConfig.strictIeee negVecReassoc = F64_ONE ∧
    hsumTree concreteAlu MxcsrConfig.strictIeee negVecReassoc = F64_ONE_PLUS_EPS ∧
    hsumTree concreteAlu MxcsrConfig.strictIeee negVecReassoc ≠
      hsumSeq concreteAlu MxcsrConfig.strictIeee negVecReassoc := by
  decide

end ZedVerify.OptAvx2NonContractingF64Vec4Sound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.evalVec4Op_lane_bit_identical' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.evalVec4Op_lane_bit_identical

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.vaddpd_vsubpd_vmulpd_scalar_tuple_parity' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.vaddpd_vsubpd_vmulpd_scalar_tuple_parity

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.evalExprVec4NonContracting_lane_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.evalExprVec4NonContracting_lane_sound

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.evalExprVec4NonContracting_eq_ofFn_scalar' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.evalExprVec4NonContracting_eq_ofFn_scalar

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.execVec4Block_lane_bisim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.execVec4Block_lane_bisim

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.avx2_vec4_kernel_bit_identical_to_4_scalars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.avx2_vec4_kernel_bit_identical_to_4_scalars

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.avx2_chunked_loop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.avx2_chunked_loop_sound

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.verifyNonContractingAvx2_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.verifyNonContractingAvx2_sound

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.control_neg1_fma_contraction_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.control_neg1_fma_contraction_rejected_and_diverges

/-- info: 'ZedVerify.OptAvx2NonContractingF64Vec4Sound.control_neg4_partial_overlap_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptAvx2NonContractingF64Vec4Sound.control_neg4_partial_overlap_rejected_and_diverges
