/-!
# 256-Bit AVX2 4x f64 Vector Loop Lowering: Non-Contracting IEEE-754 Bit-Exact Lane Equivalence

Formally proves in standalone zero-trust Lean 4.36 (`Init` only, zero Mathlib,
zero `sorry`/`axiom`/`admit`/`unsafe`/`implemented_by`/`native_decide`):

1. **Bit-Exact IEEE-754 Binary64 Model (`F64Bits`)**:
   - Concrete 64-bit representation (`UInt64`) with sign/exponent/fraction extractors,
     special-value predicates (`+0.0`, `-0.0`, `±∞`, `NaN`, subnormal, finite),
     bitwise IEEE-754 negation (`vxorpd` sign-mask) and absolute value (`vandpd` abs-mask),
     and parametric IEEE-754 binary64 arithmetic oracle (`IeeeF64Ops`) with separate
     non-contracting `add`/`sub`/`mul`/`div`/`sqrt` vs. fused `fma`.
2. **256-Bit AVX2 YMM 4x f64 Register & Instruction Semantics (`Ymm4F64`)**:
   - Exact 4-lane (`Fin 4`) register model with extensionality, `vmovupd` 4-wide load/store,
     `vbroadcastsd`, `vaddpd`, `vsubpd`, `vmulpd`, `vdivpd`, `vsqrtpd`, `vxorpd` (sign flip),
     `vandpd` (abs), and branchless `vcmppd`+`vblendvpd` select.
   - Lane-wise homomorphism lemmas proving every non-contracting AVX2 instruction matches
     scalar IEEE-754 semantics bit-for-bit on every lane `k : Fin 4`.
3. **Scalar Loop IR & Linear Memory Aliasing Model (`LinMem`, `ScalarLoop`, `Avx2Loop`)**:
   - Flat linear address space `LinMem := Nat → F64Bits` modeling real pointer overlap.
   - Checked lowering gate `lowerLoop` enforcing: `AVX2` ISA availability, `!isCryptosafe`,
     `strictIeeeNonContract = true`, and decidable buffer non-aliasing (disjoint from `dst`
     on `[0, n)` OR exact same-index in-place `base b = dstBase`).
   - Lowering emits `n / 4` 4-wide AVX2 main-loop iterations followed by `n % 4` scalar
     epilogue iterations, strictly forbidding FMA contraction (`vfmadd213pd`) even when
     the host CPU advertises `hasFma = true`.
4. **Master Soundness & Frame Preservation**:
   - Exact lane homomorphism (`evalAvx2Expr_lane`), read-independence under non-aliasing,
     4-lane chunk = 4 consecutive scalar iterations (`avx2_chunk_eq_four_scalar_steps`),
     vector prefix equivalence (`avx2_vec_loop_eq_scalar_prefix`), frame preservation outside
     `[dstBase, dstBase + n)`, 4-lane independent outer-accumulator equivalence, and full
     end-to-end bit-exact equivalence (`lowerLoop_bit_exact_sound`) for all trip counts `n`.
5. **Six Concrete Negative-Control Refutation Theorems**:
   - NC1: FMA contraction (`vfmadd213pd`) breaks bit-exactness on `a = 1 + 2^-52`,
     `b = 1 - 2^-52`, `c = -1.0` (`0x0000000000000000 ≠ 0xB970000000000000`).
   - NC2: Horizontal / tree reduction reassociation breaks bit-exactness on
     `acc = 2^53, x0 = 1, x1 = 1, x2 = 0, x3 = 0` (`2^53 ≠ 2^53 + 2`).
   - NC3: Loop-carried shifted aliasing (`dst[i] = dst[i - 1] + 1`) breaks unchecked
     4-wide vectorization and is rejected fail-closed by `lowerLoop`.
   - NC4: Omitting the scalar epilogue breaks bit-exactness on `n = 5` (`n % 4 ≠ 0`).
   - NC5: Algebraic `x + (+0.0) ↦ x` breaks bit-exactness on `-0.0` (`+0.0 ≠ -0.0`).
   - NC6: Lowering gate rejects missing `AVX2`, `@cryptosafe` functions, and contracting mode.

Standalone zero-trust kernel proof; pure Lean 4 core + `Init` only.
-/

namespace ZedVerify.Avx2F64FourLaneNonContractSound

-- ============================================================================
-- Section 1: Concrete IEEE-754 Binary64 Bit-Level Model (`F64Bits`)
-- ============================================================================

/-- Exact 64-bit IEEE-754 binary64 bit pattern. Equality is bit-for-bit `UInt64` equality. -/
abbrev F64Bits := UInt64

/-- Bit-level IEEE-754 binary64 constants. -/
def f64PosZero : F64Bits := 0x0000000000000000
def f64NegZero : F64Bits := 0x8000000000000000
def f64One     : F64Bits := 0x3FF0000000000000
def f64NegOne  : F64Bits := 0xBFF0000000000000
def f64PosInf  : F64Bits := 0x7FF0000000000000
def f64NegInf  : F64Bits := 0xFFF0000000000000
def f64QNaN    : F64Bits := 0x7FF8000000000000
def f64SignMask : F64Bits := 0x8000000000000000
def f64AbsMask  : F64Bits := 0x7FFFFFFFFFFFFFFF

/-- Concrete FMA contraction witness constants:
    `f64OnePlusEps = 1 + 2^-52`, `f64OneMinusEps = 1 - 2^-52`, `f64Neg2PowNeg104 = -2^-104`. -/
def f64OnePlusEps    : F64Bits := 0x3FF0000000000001
def f64OneMinusEps   : F64Bits := 0x3FEFFFFFFFFFFFFE
def f64Neg2PowNeg104 : F64Bits := 0xB970000000000000

/-- Concrete reduction reassociation witness constants: `2^53` and `2^53 + 2`. -/
def f64TwoPow53      : F64Bits := 0x4340000000000000
def f64TwoPow53Plus2 : F64Bits := 0x4340000000000001

/-- Extract the IEEE-754 sign bit (`true` iff negative). -/
def f64SignBit (x : F64Bits) : Bool := (x >>> 63) == 1

/-- Extract the 11-bit biased exponent field `[62:52]`. -/
def f64ExpBits (x : F64Bits) : Nat := ((x >>> 52) &&& 0x7FF).toNat

/-- Extract the 52-bit trailing significand field `[51:0]`. -/
def f64FracBits (x : F64Bits) : Nat := (x &&& 0x000FFFFFFFFFFFFF).toNat

/-- IEEE-754 binary64 classification predicates. -/
def f64IsNaN (x : F64Bits) : Bool := f64ExpBits x == 0x7FF && f64FracBits x != 0
def f64IsInf (x : F64Bits) : Bool := f64ExpBits x == 0x7FF && f64FracBits x == 0
def f64IsZero (x : F64Bits) : Bool := f64ExpBits x == 0 && f64FracBits x == 0
def f64IsSubnormal (x : F64Bits) : Bool := f64ExpBits x == 0 && f64FracBits x != 0
def f64IsFinite (x : F64Bits) : Bool := f64ExpBits x != 0x7FF

/-- Bit-exact IEEE-754 negation (`xor` with sign-bit mask `0x8000_0000_0000_0000`). -/
def f64Neg (x : F64Bits) : F64Bits := x ^^^ f64SignMask

/-- Bit-exact IEEE-754 absolute value (`and` with `0x7FFF_FFFF_FFFF_FFFF`). -/
def f64Abs (x : F64Bits) : F64Bits := x &&& f64AbsMask

theorem f64Neg_involutive (x : F64Bits) : f64Neg (f64Neg x) = x := by
  unfold f64Neg
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

theorem f64Abs_idempotent (x : F64Bits) : f64Abs (f64Abs x) = f64Abs x := by
  unfold f64Abs
  rw [UInt64.and_assoc, UInt64.and_self]

theorem f64Neg_posZero : f64Neg f64PosZero = f64NegZero := by decide
theorem f64Neg_negZero : f64Neg f64NegZero = f64PosZero := by decide
theorem f64PosZero_ne_negZero : f64PosZero ≠ f64NegZero := by decide
theorem f64Abs_negZero : f64Abs f64NegZero = f64PosZero := by decide
theorem f64QNaN_isNaN : f64IsNaN f64QNaN = true := by decide
theorem f64PosInf_isInf : f64IsInf f64PosInf = true := by decide

/-- Parametric IEEE-754 binary64 arithmetic oracle (RNE / active MXCSR rounding mode).
    Separates non-contracting `add`/`sub`/`mul`/`div`/`sqrt` from fused `fma` so that
    soundness holds universally for true hardware IEEE-754 semantics. -/
structure IeeeF64Ops where
  add  : F64Bits → F64Bits → F64Bits
  sub  : F64Bits → F64Bits → F64Bits
  mul  : F64Bits → F64Bits → F64Bits
  div  : F64Bits → F64Bits → F64Bits
  sqrt : F64Bits → F64Bits
  lt   : F64Bits → F64Bits → Bool
  fma  : F64Bits → F64Bits → F64Bits → F64Bits

/-- Unary scalar IEEE-754 operations supported in non-contracting AVX2 lowering. -/
inductive F64UnaryOp where
  | neg
  | abs
  | sqrt
  deriving DecidableEq, Repr

/-- Binary scalar IEEE-754 operations supported in non-contracting AVX2 lowering. -/
inductive F64BinOp where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

/-- Scalar evaluation of unary IEEE-754 operation. -/
def evalUnary (ops : IeeeF64Ops) : F64UnaryOp → F64Bits → F64Bits
  | .neg,  x => f64Neg x
  | .abs,  x => f64Abs x
  | .sqrt, x => ops.sqrt x

/-- Scalar evaluation of binary IEEE-754 operation. -/
def evalBin (ops : IeeeF64Ops) : F64BinOp → F64Bits → F64Bits → F64Bits
  | .add, x, y => ops.add x y
  | .sub, x, y => ops.sub x y
  | .mul, x, y => ops.mul x y
  | .div, x, y => ops.div x y

-- ============================================================================
-- Section 2: 256-Bit AVX2 YMM 4x f64 Register & Instruction Semantics
-- ============================================================================

/-- 256-bit AVX2 YMM register holding 4 IEEE-754 binary64 lanes (`l0`..`l3`). -/
structure Ymm4F64 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr

/-- 4-lane comparison mask produced by `vcmppd` (per-lane boolean mask). -/
structure YmmMask4 where
  m0 : Bool
  m1 : Bool
  m2 : Bool
  m3 : Bool
  deriving DecidableEq, Repr

/-- Extract lane `k : Fin 4` from a 256-bit `Ymm4F64` register. -/
def Ymm4F64.lane (v : Ymm4F64) : Fin 4 → F64Bits
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1
  | ⟨2, _⟩ => v.l2
  | ⟨3, _⟩ => v.l3

/-- Extract lane `k : Fin 4` from a 4-lane comparison mask. -/
def YmmMask4.lane (m : YmmMask4) : Fin 4 → Bool
  | ⟨0, _⟩ => m.m0
  | ⟨1, _⟩ => m.m1
  | ⟨2, _⟩ => m.m2
  | ⟨3, _⟩ => m.m3

/-- Construct a `Ymm4F64` from a lane function `Fin 4 → F64Bits`. -/
def Ymm4F64.ofFn (f : Fin 4 → F64Bits) : Ymm4F64 :=
  { l0 := f ⟨0, by decide⟩
    l1 := f ⟨1, by decide⟩
    l2 := f ⟨2, by decide⟩
    l3 := f ⟨3, by decide⟩ }

theorem Ymm4F64.ext {u v : Ymm4F64} (h : ∀ k : Fin 4, u.lane k = v.lane k) : u = v := by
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

theorem Ymm4F64.lane_ofFn (f : Fin 4 → F64Bits) (k : Fin 4) :
    (Ymm4F64.ofFn f).lane k = f k := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Flat linear memory mapping 64-bit word addresses (`Nat`) to `F64Bits`. -/
abbrev LinMem := Nat → F64Bits

/-- Single scalar 64-bit store at linear word address `addr`. -/
def memWrite (mem : LinMem) (addr : Nat) (val : F64Bits) : LinMem :=
  fun a => if a == addr then val else mem a

theorem memWrite_eq (mem : LinMem) (addr : Nat) (val : F64Bits) :
    memWrite mem addr val addr = val := by
  simp [memWrite]

theorem memWrite_ne (mem : LinMem) (addr a : Nat) (val : F64Bits) (hne : a ≠ addr) :
    memWrite mem addr val a = mem a := by
  unfold memWrite
  have hbeq : (a == addr) = false := beq_false_of_ne hne
  simp [hbeq]

/-- `vmovupd ymm, [base]` — 256-bit unaligned load of 4 contiguous `f64` elements. -/
def vmovupdLoad (mem : LinMem) (base : Nat) : Ymm4F64 :=
  { l0 := mem (base + 0)
    l1 := mem (base + 1)
    l2 := mem (base + 2)
    l3 := mem (base + 3) }

/-- `vmovupd [base], ymm` — 256-bit unaligned store of 4 contiguous `f64` elements. -/
def vmovupdStore (mem : LinMem) (base : Nat) (v : Ymm4F64) : LinMem :=
  let m0 := memWrite mem (base + 0) v.l0
  let m1 := memWrite m0  (base + 1) v.l1
  let m2 := memWrite m1  (base + 2) v.l2
  memWrite m2 (base + 3) v.l3

/-- `vbroadcastsd ymm, x` — splat a scalar `f64` into all 4 lanes. -/
def vbroadcastsd (x : F64Bits) : Ymm4F64 :=
  { l0 := x, l1 := x, l2 := x, l3 := x }

/-- `vaddpd`, `vsubpd`, `vmulpd`, `vdivpd` — 4-wide non-contracting binary IEEE-754 ops. -/
def vaddpd (ops : IeeeF64Ops) (a b : Ymm4F64) : Ymm4F64 :=
  { l0 := ops.add a.l0 b.l0, l1 := ops.add a.l1 b.l1
    l2 := ops.add a.l2 b.l2, l3 := ops.add a.l3 b.l3 }

def vsubpd (ops : IeeeF64Ops) (a b : Ymm4F64) : Ymm4F64 :=
  { l0 := ops.sub a.l0 b.l0, l1 := ops.sub a.l1 b.l1
    l2 := ops.sub a.l2 b.l2, l3 := ops.sub a.l3 b.l3 }

def vmulpd (ops : IeeeF64Ops) (a b : Ymm4F64) : Ymm4F64 :=
  { l0 := ops.mul a.l0 b.l0, l1 := ops.mul a.l1 b.l1
    l2 := ops.mul a.l2 b.l2, l3 := ops.mul a.l3 b.l3 }

def vdivpd (ops : IeeeF64Ops) (a b : Ymm4F64) : Ymm4F64 :=
  { l0 := ops.div a.l0 b.l0, l1 := ops.div a.l1 b.l1
    l2 := ops.div a.l2 b.l2, l3 := ops.div a.l3 b.l3 }

/-- `vsqrtpd`, `vxorpd` (sign flip), `vandpd` (abs) — 4-wide unary IEEE-754 ops. -/
def vsqrtpd (ops : IeeeF64Ops) (a : Ymm4F64) : Ymm4F64 :=
  { l0 := ops.sqrt a.l0, l1 := ops.sqrt a.l1
    l2 := ops.sqrt a.l2, l3 := ops.sqrt a.l3 }

def vxorpdSign (a : Ymm4F64) : Ymm4F64 :=
  { l0 := f64Neg a.l0, l1 := f64Neg a.l1
    l2 := f64Neg a.l2, l3 := f64Neg a.l3 }

def vandpdAbs (a : Ymm4F64) : Ymm4F64 :=
  { l0 := f64Abs a.l0, l1 := f64Abs a.l1
    l2 := f64Abs a.l2, l3 := f64Abs a.l3 }

/-- `vcmppd` (`_CMP_LT_OQ`) — 4-wide ordered less-than comparison. -/
def vcmppdLt (ops : IeeeF64Ops) (a b : Ymm4F64) : YmmMask4 :=
  { m0 := ops.lt a.l0 b.l0, m1 := ops.lt a.l1 b.l1
    m2 := ops.lt a.l2 b.l2, m3 := ops.lt a.l3 b.l3 }

/-- `vblendvpd` — 4-wide per-lane conditional select. -/
def vblendvpd (mask : YmmMask4) (tVal fVal : Ymm4F64) : Ymm4F64 :=
  { l0 := if mask.m0 then tVal.l0 else fVal.l0
    l1 := if mask.m1 then tVal.l1 else fVal.l1
    l2 := if mask.m2 then tVal.l2 else fVal.l2
    l3 := if mask.m3 then tVal.l3 else fVal.l3 }

/-- `vfmadd213pd` — contracting 4-wide fused multiply-add (FORBIDDEN in non-contracting mode;
    defined solely to state and prove the negative-control refutation theorem). -/
def vfmadd213pd (ops : IeeeF64Ops) (a b c : Ymm4F64) : Ymm4F64 :=
  { l0 := ops.fma a.l0 b.l0 c.l0, l1 := ops.fma a.l1 b.l1 c.l1
    l2 := ops.fma a.l2 b.l2 c.l2, l3 := ops.fma a.l3 b.l3 c.l3 }

-- Lane-wise homomorphism lemmas for all AVX2 instructions.

theorem vmovupdLoad_lane (mem : LinMem) (base : Nat) (k : Fin 4) :
    (vmovupdLoad mem base).lane k = mem (base + k.val) := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem vbroadcastsd_lane (x : F64Bits) (k : Fin 4) :
    (vbroadcastsd x).lane k = x := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem vaddpd_lane (ops : IeeeF64Ops) (a b : Ymm4F64) (k : Fin 4) :
    (vaddpd ops a b).lane k = ops.add (a.lane k) (b.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vsubpd_lane (ops : IeeeF64Ops) (a b : Ymm4F64) (k : Fin 4) :
    (vsubpd ops a b).lane k = ops.sub (a.lane k) (b.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vmulpd_lane (ops : IeeeF64Ops) (a b : Ymm4F64) (k : Fin 4) :
    (vmulpd ops a b).lane k = ops.mul (a.lane k) (b.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vdivpd_lane (ops : IeeeF64Ops) (a b : Ymm4F64) (k : Fin 4) :
    (vdivpd ops a b).lane k = ops.div (a.lane k) (b.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vsqrtpd_lane (ops : IeeeF64Ops) (a : Ymm4F64) (k : Fin 4) :
    (vsqrtpd ops a).lane k = ops.sqrt (a.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vxorpdSign_lane (a : Ymm4F64) (k : Fin 4) :
    (vxorpdSign a).lane k = f64Neg (a.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vandpdAbs_lane (a : Ymm4F64) (k : Fin 4) :
    (vandpdAbs a).lane k = f64Abs (a.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vcmppdLt_lane (ops : IeeeF64Ops) (a b : Ymm4F64) (k : Fin 4) :
    (vcmppdLt ops a b).lane k = ops.lt (a.lane k) (b.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vblendvpd_lane (mask : YmmMask4) (tVal fVal : Ymm4F64) (k : Fin 4) :
    (vblendvpd mask tVal fVal).lane k =
      if mask.lane k then tVal.lane k else fVal.lane k := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vfmadd213pd_lane (ops : IeeeF64Ops) (a b c : Ymm4F64) (k : Fin 4) :
    (vfmadd213pd ops a b c).lane k = ops.fma (a.lane k) (b.lane k) (c.lane k) := by
  rcases k with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vxorpdSign_involutive (a : Ymm4F64) : vxorpdSign (vxorpdSign a) = a := by
  apply Ymm4F64.ext
  intro k
  rw [vxorpdSign_lane, vxorpdSign_lane, f64Neg_involutive]

theorem vmovupdStore_outside (mem : LinMem) (base : Nat) (v : Ymm4F64) (addr : Nat)
    (hout : ¬(base ≤ addr ∧ addr < base + 4)) :
    vmovupdStore mem base v addr = mem addr := by
  unfold vmovupdStore
  have h3 : addr ≠ base + 3 := by omega
  have h2 : addr ≠ base + 2 := by omega
  have h1 : addr ≠ base + 1 := by omega
  have h0 : addr ≠ base + 0 := by omega
  rw [memWrite_ne _ _ _ _ h3, memWrite_ne _ _ _ _ h2,
      memWrite_ne _ _ _ _ h1, memWrite_ne _ _ _ _ h0]

theorem vmovupdStore_lane (mem : LinMem) (base : Nat) (v : Ymm4F64) (k : Fin 4) :
    vmovupdStore mem base v (base + k.val) = v.lane k := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    change vmovupdStore mem base v (base + 0) = v.l0
    unfold vmovupdStore
    rw [memWrite_ne _ _ _ _ (by omega), memWrite_ne _ _ _ _ (by omega),
        memWrite_ne _ _ _ _ (by omega), memWrite_eq]
  | 1, _ =>
    change vmovupdStore mem base v (base + 1) = v.l1
    unfold vmovupdStore
    rw [memWrite_ne _ _ _ _ (by omega), memWrite_ne _ _ _ _ (by omega), memWrite_eq]
  | 2, _ =>
    change vmovupdStore mem base v (base + 2) = v.l2
    unfold vmovupdStore
    rw [memWrite_ne _ _ _ _ (by omega), memWrite_eq]
  | 3, _ =>
    change vmovupdStore mem base v (base + 3) = v.l3
    unfold vmovupdStore
    rw [memWrite_eq]

-- ============================================================================
-- Section 3: Scalar Loop IR, Non-Contracting AVX2 IR, & Aliasing Gate
-- ============================================================================

/-- Scalar elementwise loop body expression indexed by iteration `i`.
    Each `load base` reads `mem (base + i)`. -/
inductive ScalarExpr where
  | const  (bits : F64Bits)
  | load   (base : Nat)
  | unary  (op : F64UnaryOp) (e : ScalarExpr)
  | binary (op : F64BinOp) (e1 e2 : ScalarExpr)
  | select (cL cR tVal fVal : ScalarExpr)
  deriving DecidableEq, Repr

/-- Scalar evaluation of `ScalarExpr` at loop iteration `i`. -/
def evalScalarExpr (ops : IeeeF64Ops) : ScalarExpr → LinMem → Nat → F64Bits
  | .const bits,        _,   _ => bits
  | .load base,         mem, i => mem (base + i)
  | .unary op e,        mem, i => evalUnary ops op (evalScalarExpr ops e mem i)
  | .binary op e1 e2,   mem, i =>
      evalBin ops op (evalScalarExpr ops e1 mem i) (evalScalarExpr ops e2 mem i)
  | .select cL cR tV fV, mem, i =>
      if ops.lt (evalScalarExpr ops cL mem i) (evalScalarExpr ops cR mem i)
      then evalScalarExpr ops tV mem i
      else evalScalarExpr ops fV mem i

/-- Collect all source buffer base addresses referenced by a `ScalarExpr`. -/
def ScalarExpr.loadBases : ScalarExpr → List Nat
  | .const _            => []
  | .load base          => [base]
  | .unary _ e          => e.loadBases
  | .binary _ e1 e2     => e1.loadBases ++ e2.loadBases
  | .select cL cR tV fV => cL.loadBases ++ cR.loadBases ++ tV.loadBases ++ fV.loadBases

/-- Contiguous scalar `f64` loop: `for i in 0..tripCount { mem[dstBase + i] = body(i) }`. -/
structure ScalarLoop where
  dstBase   : Nat
  tripCount : Nat
  body      : ScalarExpr
  deriving DecidableEq, Repr

/-- Execute `count` consecutive scalar iterations starting at index `start`. -/
def execScalarRange (ops : IeeeF64Ops) (loop : ScalarLoop) :
    Nat → Nat → LinMem → LinMem
  | _,     0,     mem => mem
  | start, n + 1, mem =>
      let val  := evalScalarExpr ops loop.body mem start
      let mem' := memWrite mem (loop.dstBase + start) val
      execScalarRange ops loop (start + 1) n mem'

/-- Execute the full scalar loop `i = 0 .. loop.tripCount - 1`. -/
def execScalarLoop (ops : IeeeF64Ops) (loop : ScalarLoop) (mem : LinMem) : LinMem :=
  execScalarRange ops loop 0 loop.tripCount mem

theorem execScalarRange_add (ops : IeeeF64Ops) (loop : ScalarLoop)
    (start n m : Nat) (mem : LinMem) :
    execScalarRange ops loop start (n + m) mem =
      execScalarRange ops loop (start + n) m (execScalarRange ops loop start n mem) := by
  induction n generalizing start mem with
  | zero =>
    simp [execScalarRange]
  | succ k ih =>
    have hstep : k + 1 + m = (k + m) + 1 := by omega
    rw [hstep]
    simp only [execScalarRange]
    rw [ih (start + 1)]
    have hidx : start + 1 + k = start + (k + 1) := by omega
    rw [hidx]

theorem execScalarRange_outside (ops : IeeeF64Ops) (loop : ScalarLoop)
    (start count : Nat) (mem : LinMem) (addr : Nat)
    (hout : ¬(loop.dstBase + start ≤ addr ∧ addr < loop.dstBase + start + count)) :
    execScalarRange ops loop start count mem addr = mem addr := by
  induction count generalizing start mem with
  | zero => rfl
  | succ k ih =>
    simp only [execScalarRange]
    have hne : addr ≠ loop.dstBase + start := by omega
    have hout' : ¬(loop.dstBase + (start + 1) ≤ addr ∧
                   addr < loop.dstBase + (start + 1) + k) := by omega
    rw [ih (start + 1) _ hout', memWrite_ne _ _ _ _ hne]

/-- 256-bit AVX2 non-contracting vector expression IR.
    Structurally excludes fused multiply-add (`vfmadd213pd`). -/
inductive Avx2Expr where
  | vbroadcastsd (bits : F64Bits)
  | vmovupdLoad  (base : Nat)
  | vxorpdSign   (e : Avx2Expr)
  | vandpdAbs    (e : Avx2Expr)
  | vsqrtpd      (e : Avx2Expr)
  | vaddpd       (e1 e2 : Avx2Expr)
  | vsubpd       (e1 e2 : Avx2Expr)
  | vmulpd       (e1 e2 : Avx2Expr)
  | vdivpd       (e1 e2 : Avx2Expr)
  | vblendLt     (cL cR tVal fVal : Avx2Expr)
  deriving DecidableEq, Repr

/-- Vector evaluation of `Avx2Expr` at 4-wide chunk base index `baseIdx`. -/
def evalAvx2Expr (ops : IeeeF64Ops) : Avx2Expr → LinMem → Nat → Ymm4F64
  | .vbroadcastsd bits,     _,   _       => vbroadcastsd bits
  | .vmovupdLoad base,      mem, baseIdx => vmovupdLoad mem (base + baseIdx)
  | .vxorpdSign e,          mem, baseIdx => vxorpdSign (evalAvx2Expr ops e mem baseIdx)
  | .vandpdAbs e,           mem, baseIdx => vandpdAbs (evalAvx2Expr ops e mem baseIdx)
  | .vsqrtpd e,             mem, baseIdx => vsqrtpd ops (evalAvx2Expr ops e mem baseIdx)
  | .vaddpd e1 e2,          mem, baseIdx =>
      vaddpd ops (evalAvx2Expr ops e1 mem baseIdx) (evalAvx2Expr ops e2 mem baseIdx)
  | .vsubpd e1 e2,          mem, baseIdx =>
      vsubpd ops (evalAvx2Expr ops e1 mem baseIdx) (evalAvx2Expr ops e2 mem baseIdx)
  | .vmulpd e1 e2,          mem, baseIdx =>
      vmulpd ops (evalAvx2Expr ops e1 mem baseIdx) (evalAvx2Expr ops e2 mem baseIdx)
  | .vdivpd e1 e2,          mem, baseIdx =>
      vdivpd ops (evalAvx2Expr ops e1 mem baseIdx) (evalAvx2Expr ops e2 mem baseIdx)
  | .vblendLt cL cR tV fV,  mem, baseIdx =>
      vblendvpd
        (vcmppdLt ops (evalAvx2Expr ops cL mem baseIdx) (evalAvx2Expr ops cR mem baseIdx))
        (evalAvx2Expr ops tV mem baseIdx)
        (evalAvx2Expr ops fV mem baseIdx)

/-- Structural lowering from `ScalarExpr` to non-contracting `Avx2Expr`.
    Every `mul` followed by `add` lowers to `vaddpd (vmulpd ...) ...` (two rounding steps). -/
def lowerExpr : ScalarExpr → Avx2Expr
  | .const bits            => .vbroadcastsd bits
  | .load base             => .vmovupdLoad base
  | .unary .neg e          => .vxorpdSign (lowerExpr e)
  | .unary .abs e          => .vandpdAbs (lowerExpr e)
  | .unary .sqrt e         => .vsqrtpd (lowerExpr e)
  | .binary .add e1 e2     => .vaddpd (lowerExpr e1) (lowerExpr e2)
  | .binary .sub e1 e2     => .vsubpd (lowerExpr e1) (lowerExpr e2)
  | .binary .mul e1 e2     => .vmulpd (lowerExpr e1) (lowerExpr e2)
  | .binary .div e1 e2     => .vdivpd (lowerExpr e1) (lowerExpr e2)
  | .select cL cR tV fV    =>
      .vblendLt (lowerExpr cL) (lowerExpr cR) (lowerExpr tV) (lowerExpr fV)

/-- Lowered 256-bit AVX2 4-wide loop + scalar cleanup epilogue. -/
structure Avx2Loop where
  dstBase       : Nat
  vecIters      : Nat
  epilogueCount : Nat
  vecBody       : Avx2Expr
  epilogueBody  : ScalarExpr
  deriving DecidableEq, Repr

/-- Execute `chunks` consecutive 4-wide AVX2 vector iterations starting at `baseIdx`. -/
def execAvx2VecRange (ops : IeeeF64Ops) (dstBase : Nat) (vecBody : Avx2Expr) :
    Nat → Nat → LinMem → LinMem
  | _,       0,     mem => mem
  | baseIdx, q + 1, mem =>
      let vec  := evalAvx2Expr ops vecBody mem baseIdx
      let mem' := vmovupdStore mem (dstBase + baseIdx) vec
      execAvx2VecRange ops dstBase vecBody (baseIdx + 4) q mem'

/-- Execute the full lowered AVX2 loop: `vecIters` 4-wide chunks followed by `epilogueCount`
    scalar cleanup iterations. -/
def execAvx2Loop (ops : IeeeF64Ops) (vloop : Avx2Loop) (mem : LinMem) : LinMem :=
  let memAfterVec := execAvx2VecRange ops vloop.dstBase vloop.vecBody 0 vloop.vecIters mem
  let epilogueLoop : ScalarLoop :=
    { dstBase := vloop.dstBase
      tripCount := 4 * vloop.vecIters + vloop.epilogueCount
      body := vloop.epilogueBody }
  execScalarRange ops epilogueLoop (4 * vloop.vecIters) vloop.epilogueCount memAfterVec

/-- Lowering gate configuration mirroring `zed/backend/x64_full/simd_avx2_lower.zed`. -/
structure LowerConfig where
  hasAvx2               : Bool
  hasFma                : Bool
  isCryptosafe          : Bool
  strictIeeeNonContract : Bool
  deriving DecidableEq, Repr

/-- Decidable single-buffer non-aliasing predicate against destination `[dstBase, dstBase + n)`:
    either the source range `[srcBase, srcBase + n)` is completely disjoint from `dst`, OR
    `srcBase = dstBase` (exact same-index in-place update with zero cross-lane dependence). -/
def bufSafeForVec (dstBase n srcBase : Nat) : Bool :=
  decide (srcBase + n ≤ dstBase ∨ dstBase + n ≤ srcBase ∨ srcBase = dstBase)

/-- Decidable non-aliasing check over all loads in a scalar loop body. -/
def checkNonAliasing (loop : ScalarLoop) : Bool :=
  loop.body.loadBases.all (bufSafeForVec loop.dstBase loop.tripCount)

/-- Prop-level non-aliasing invariant for a buffer base relative to `(dstBase, n)`. -/
def BufNoCrossLaneAlias (dstBase n srcBase : Nat) : Prop :=
  srcBase + n ≤ dstBase ∨ dstBase + n ≤ srcBase ∨ srcBase = dstBase

/-- Prop-level non-aliasing invariant for every load inside a `ScalarExpr`. -/
def ExprNoCrossLaneAlias (dstBase n : Nat) : ScalarExpr → Prop
  | .const _            => True
  | .load base          => BufNoCrossLaneAlias dstBase n base
  | .unary _ e          => ExprNoCrossLaneAlias dstBase n e
  | .binary _ e1 e2     =>
      ExprNoCrossLaneAlias dstBase n e1 ∧ ExprNoCrossLaneAlias dstBase n e2
  | .select cL cR tV fV =>
      ExprNoCrossLaneAlias dstBase n cL ∧ ExprNoCrossLaneAlias dstBase n cR ∧
      ExprNoCrossLaneAlias dstBase n tV ∧ ExprNoCrossLaneAlias dstBase n fV

/-- Checked 256-bit AVX2 non-contracting lowering gate.
    Returns `none` fail-closed if `AVX2` is absent, the function is `@cryptosafe`,
    `strictIeeeNonContract` is disabled, or any buffer fails non-aliasing. -/
def lowerLoop (cfg : LowerConfig) (loop : ScalarLoop) : Option Avx2Loop :=
  if cfg.hasAvx2 && !cfg.isCryptosafe && cfg.strictIeeeNonContract && checkNonAliasing loop then
    some
      { dstBase       := loop.dstBase
        vecIters      := loop.tripCount / 4
        epilogueCount := loop.tripCount % 4
        vecBody       := lowerExpr loop.body
        epilogueBody  := loop.body }
  else
    none

-- ============================================================================
-- Section 4: Core Preservation, Lane Homomorphism, & Bit-Exact Soundness Proofs
-- ============================================================================

/-- Bridge from decidable `List.all` check to structural `ExprNoCrossLaneAlias`. -/
theorem all_bufSafe_implies_exprNoAlias (dstBase n : Nat) (e : ScalarExpr)
    (h : e.loadBases.all (bufSafeForVec dstBase n) = true) :
    ExprNoCrossLaneAlias dstBase n e := by
  induction e with
  | const _ => trivial
  | load base =>
    simp only [ScalarExpr.loadBases, List.all_cons, List.all_nil, Bool.and_true] at h
    unfold bufSafeForVec at h
    unfold ExprNoCrossLaneAlias BufNoCrossLaneAlias
    exact of_decide_eq_true h
  | unary _ e ih =>
    exact ih h
  | binary _ e1 e2 ih1 ih2 =>
    simp only [ScalarExpr.loadBases, List.all_append, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | select cL cR tV fV ihL ihR ihT ihF =>
    simp only [ScalarExpr.loadBases, List.all_append, Bool.and_eq_true] at h
    exact ⟨ihL h.1.1.1, ihR h.1.1.2, ihT h.1.2, ihF h.2⟩

/-- Key aliasing lemma: if `BufNoCrossLaneAlias dstBase n srcBase`, then writing to
    `dstBase + j` (`j < n`, `j ≠ i`) cannot alter the value read at `srcBase + i` (`i < n`). -/
theorem bufNoAlias_addr_ne {dstBase n srcBase i j : Nat}
    (hsafe : BufNoCrossLaneAlias dstBase n srcBase)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    srcBase + i ≠ dstBase + j := by
  rcases hsafe with hleft | hright | hsame
  · omega
  · omega
  · omega

/-- Read-independence under non-aliasing: updating `mem` at `dstBase + j` (`j ≠ i`) leaves
    `evalScalarExpr ops e mem i` bit-for-bit unchanged. -/
theorem evalScalarExpr_memWrite_indep (ops : IeeeF64Ops) (dstBase n : Nat)
    (e : ScalarExpr) (hsafe : ExprNoCrossLaneAlias dstBase n e)
    (mem : LinMem) (i j : Nat) (val : F64Bits)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    evalScalarExpr ops e (memWrite mem (dstBase + j) val) i =
      evalScalarExpr ops e mem i := by
  induction e with
  | const _ => rfl
  | load base =>
    simp only [evalScalarExpr]
    exact memWrite_ne mem (dstBase + j) (base + i) val
      (bufNoAlias_addr_ne hsafe hi hj hij)
  | unary op e ih =>
    simp only [evalScalarExpr]
    rw [ih hsafe]
  | binary op e1 e2 ih1 ih2 =>
    simp only [evalScalarExpr]
    rw [ih1 hsafe.1, ih2 hsafe.2]
  | select cL cR tV fV ihL ihR ihT ihF =>
    simp only [evalScalarExpr]
    rw [ihL hsafe.1, ihR hsafe.2.1, ihT hsafe.2.2.1, ihF hsafe.2.2.2]

/-- Exact lane-wise homomorphism: lane `k : Fin 4` of evaluating `lowerExpr e` at `baseIdx`
    is bit-for-bit identical to scalar evaluation of `e` at `baseIdx + k.val`. -/
theorem evalAvx2Expr_lane (ops : IeeeF64Ops) (e : ScalarExpr)
    (mem : LinMem) (baseIdx : Nat) (k : Fin 4) :
    (evalAvx2Expr ops (lowerExpr e) mem baseIdx).lane k =
      evalScalarExpr ops e mem (baseIdx + k.val) := by
  induction e with
  | const bits =>
    exact vbroadcastsd_lane bits k
  | load base =>
    simp only [lowerExpr, evalAvx2Expr, evalScalarExpr]
    rw [vmovupdLoad_lane]
    have haddr : base + baseIdx + k.val = base + (baseIdx + k.val) := by omega
    rw [haddr]
  | unary op e ih =>
    cases op with
    | neg =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalUnary]
      rw [vxorpdSign_lane, ih]
    | abs =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalUnary]
      rw [vandpdAbs_lane, ih]
    | sqrt =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalUnary]
      rw [vsqrtpd_lane, ih]
  | binary op e1 e2 ih1 ih2 =>
    cases op with
    | add =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalBin]
      rw [vaddpd_lane, ih1, ih2]
    | sub =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalBin]
      rw [vsubpd_lane, ih1, ih2]
    | mul =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalBin]
      rw [vmulpd_lane, ih1, ih2]
    | div =>
      simp only [lowerExpr, evalAvx2Expr, evalScalarExpr, evalBin]
      rw [vdivpd_lane, ih1, ih2]
  | select cL cR tV fV ihL ihR ihT ihF =>
    simp only [lowerExpr, evalAvx2Expr, evalScalarExpr]
    rw [vblendvpd_lane, vcmppdLt_lane, ihL, ihR, ihT, ihF]

/-- Explicit non-contracting preservation for the FMA-tempting pattern `a * b + c`:
    every lane computes `ops.add (ops.mul ...) ...` (two separate IEEE-754 roundings),
    never `ops.fma`. -/
theorem non_contracting_mul_add_lane_exact (ops : IeeeF64Ops) (a b c : ScalarExpr)
    (mem : LinMem) (baseIdx : Nat) (k : Fin 4) :
    (evalAvx2Expr ops (lowerExpr (.binary .add (.binary .mul a b) c)) mem baseIdx).lane k =
      ops.add
        (ops.mul (evalScalarExpr ops a mem (baseIdx + k.val))
                 (evalScalarExpr ops b mem (baseIdx + k.val)))
        (evalScalarExpr ops c mem (baseIdx + k.val)) := by
  exact evalAvx2Expr_lane ops (.binary .add (.binary .mul a b) c) mem baseIdx k

/-- One 256-bit AVX2 4-wide vector chunk at `baseIdx` (`baseIdx + 4 ≤ tripCount`) produces
    a pointwise bit-exact identical memory state to 4 consecutive scalar iterations. -/
theorem avx2_chunk_eq_four_scalar_steps (ops : IeeeF64Ops) (loop : ScalarLoop)
    (hsafe : ExprNoCrossLaneAlias loop.dstBase loop.tripCount loop.body)
    (mem : LinMem) (baseIdx : Nat) (hbound : baseIdx + 4 ≤ loop.tripCount) (addr : Nat) :
    vmovupdStore mem (loop.dstBase + baseIdx)
      (evalAvx2Expr ops (lowerExpr loop.body) mem baseIdx) addr =
    execScalarRange ops loop baseIdx 4 mem addr := by
  -- Unroll the 4 scalar iterations explicitly.
  have hv0 : (evalAvx2Expr ops (lowerExpr loop.body) mem baseIdx).l0 =
      evalScalarExpr ops loop.body mem baseIdx := by
    simpa [Ymm4F64.lane] using evalAvx2Expr_lane ops loop.body mem baseIdx ⟨0, by decide⟩
  have hv1 : (evalAvx2Expr ops (lowerExpr loop.body) mem baseIdx).l1 =
      evalScalarExpr ops loop.body mem (baseIdx + 1) := by
    simpa [Ymm4F64.lane] using evalAvx2Expr_lane ops loop.body mem baseIdx ⟨1, by decide⟩
  have hv2 : (evalAvx2Expr ops (lowerExpr loop.body) mem baseIdx).l2 =
      evalScalarExpr ops loop.body mem (baseIdx + 2) := by
    simpa [Ymm4F64.lane] using evalAvx2Expr_lane ops loop.body mem baseIdx ⟨2, by decide⟩
  have hv3 : (evalAvx2Expr ops (lowerExpr loop.body) mem baseIdx).l3 =
      evalScalarExpr ops loop.body mem (baseIdx + 3) := by
    simpa [Ymm4F64.lane] using evalAvx2Expr_lane ops loop.body mem baseIdx ⟨3, by decide⟩
  -- Show each later scalar iteration's read is unaffected by earlier writes in the 4-lane chunk.
  let v0 := evalScalarExpr ops loop.body mem baseIdx
  let m1 := memWrite mem (loop.dstBase + baseIdx) v0
  have he1 : evalScalarExpr ops loop.body m1 (baseIdx + 1) =
      evalScalarExpr ops loop.body mem (baseIdx + 1) :=
    evalScalarExpr_memWrite_indep ops loop.dstBase loop.tripCount loop.body hsafe
      mem (baseIdx + 1) baseIdx v0 (by omega) (by omega) (by omega)
  let v1 := evalScalarExpr ops loop.body mem (baseIdx + 1)
  let m2 := memWrite m1 (loop.dstBase + (baseIdx + 1)) v1
  have he2 : evalScalarExpr ops loop.body m2 (baseIdx + 2) =
      evalScalarExpr ops loop.body mem (baseIdx + 2) := by
    rw [evalScalarExpr_memWrite_indep ops loop.dstBase loop.tripCount loop.body hsafe
          m1 (baseIdx + 2) (baseIdx + 1) v1 (by omega) (by omega) (by omega)]
    exact evalScalarExpr_memWrite_indep ops loop.dstBase loop.tripCount loop.body hsafe
      mem (baseIdx + 2) baseIdx v0 (by omega) (by omega) (by omega)
  let v2 := evalScalarExpr ops loop.body mem (baseIdx + 2)
  let m3 := memWrite m2 (loop.dstBase + (baseIdx + 2)) v2
  have he3 : evalScalarExpr ops loop.body m3 (baseIdx + 3) =
      evalScalarExpr ops loop.body mem (baseIdx + 3) := by
    rw [evalScalarExpr_memWrite_indep ops loop.dstBase loop.tripCount loop.body hsafe
          m2 (baseIdx + 3) (baseIdx + 2) v2 (by omega) (by omega) (by omega)]
    rw [evalScalarExpr_memWrite_indep ops loop.dstBase loop.tripCount loop.body hsafe
          m1 (baseIdx + 3) (baseIdx + 1) v1 (by omega) (by omega) (by omega)]
    exact evalScalarExpr_memWrite_indep ops loop.dstBase loop.tripCount loop.body hsafe
      mem (baseIdx + 3) baseIdx v0 (by omega) (by omega) (by omega)
  -- Unfold both sides and match the 4 writes.
  simp only [execScalarRange, vmovupdStore]
  rw [hv0, hv1, hv2, hv3]
  have ha0 : loop.dstBase + baseIdx + 0 = loop.dstBase + baseIdx := by omega
  have ha1 : loop.dstBase + baseIdx + 1 = loop.dstBase + (baseIdx + 1) := by omega
  have ha2 : loop.dstBase + baseIdx + 2 = loop.dstBase + (baseIdx + 1 + 1) := by omega
  have ha3 : loop.dstBase + baseIdx + 3 = loop.dstBase + (baseIdx + 1 + 1 + 1) := by omega
  have hi2 : baseIdx + 1 + 1 = baseIdx + 2 := by omega
  have hi3 : baseIdx + 1 + 1 + 1 = baseIdx + 3 := by omega
  rw [ha0, ha1, ha2, ha3, hi2, hi3]
  change (memWrite (memWrite (memWrite m1 (loop.dstBase + (baseIdx + 1)) v1)
            (loop.dstBase + (baseIdx + 2)) v2)
            (loop.dstBase + (baseIdx + 3))
            (evalScalarExpr ops loop.body mem (baseIdx + 3))) addr =
         (memWrite (memWrite (memWrite m1
            (loop.dstBase + (baseIdx + 1)) (evalScalarExpr ops loop.body m1 (baseIdx + 1)))
            (loop.dstBase + (baseIdx + 2))
            (evalScalarExpr ops loop.body
              (memWrite m1 (loop.dstBase + (baseIdx + 1))
                (evalScalarExpr ops loop.body m1 (baseIdx + 1))) (baseIdx + 2)))
            (loop.dstBase + (baseIdx + 3))
            (evalScalarExpr ops loop.body
              (memWrite
                (memWrite m1 (loop.dstBase + (baseIdx + 1))
                  (evalScalarExpr ops loop.body m1 (baseIdx + 1)))
                (loop.dstBase + (baseIdx + 2))
                (evalScalarExpr ops loop.body
                  (memWrite m1 (loop.dstBase + (baseIdx + 1))
                    (evalScalarExpr ops loop.body m1 (baseIdx + 1))) (baseIdx + 2)))
              (baseIdx + 3))) addr
  rw [he1]
  change (memWrite (memWrite (memWrite m1 (loop.dstBase + (baseIdx + 1)) v1)
            (loop.dstBase + (baseIdx + 2)) v2)
            (loop.dstBase + (baseIdx + 3))
            (evalScalarExpr ops loop.body mem (baseIdx + 3))) addr =
         (memWrite (memWrite m2
            (loop.dstBase + (baseIdx + 2)) (evalScalarExpr ops loop.body m2 (baseIdx + 2)))
            (loop.dstBase + (baseIdx + 3))
            (evalScalarExpr ops loop.body
              (memWrite m2 (loop.dstBase + (baseIdx + 2))
                (evalScalarExpr ops loop.body m2 (baseIdx + 2)))
              (baseIdx + 3))) addr
  rw [he2]
  change (memWrite m3 (loop.dstBase + (baseIdx + 3))
            (evalScalarExpr ops loop.body mem (baseIdx + 3))) addr =
         (memWrite m3 (loop.dstBase + (baseIdx + 3))
            (evalScalarExpr ops loop.body m3 (baseIdx + 3))) addr
  rw [he3]

/-- Helper: functional extensionality on `LinMem` for inductive loop steps. -/
theorem avx2_chunk_eq_four_scalar_steps_mem (ops : IeeeF64Ops) (loop : ScalarLoop)
    (hsafe : ExprNoCrossLaneAlias loop.dstBase loop.tripCount loop.body)
    (mem : LinMem) (baseIdx : Nat) (hbound : baseIdx + 4 ≤ loop.tripCount) :
    vmovupdStore mem (loop.dstBase + baseIdx)
      (evalAvx2Expr ops (lowerExpr loop.body) mem baseIdx) =
    execScalarRange ops loop baseIdx 4 mem :=
  funext (avx2_chunk_eq_four_scalar_steps ops loop hsafe mem baseIdx hbound)

/-- Induction over `q` 4-wide AVX2 chunks: the vectorized main loop is bit-exact
    identical to `4 * q` consecutive scalar iterations. -/
theorem avx2_vec_loop_eq_scalar_prefix (ops : IeeeF64Ops) (loop : ScalarLoop)
    (hsafe : ExprNoCrossLaneAlias loop.dstBase loop.tripCount loop.body)
    (baseIdx q : Nat) (hbound : baseIdx + 4 * q ≤ loop.tripCount) (mem : LinMem) :
    execAvx2VecRange ops loop.dstBase (lowerExpr loop.body) baseIdx q mem =
      execScalarRange ops loop baseIdx (4 * q) mem := by
  induction q generalizing baseIdx mem with
  | zero =>
    simp [execAvx2VecRange, execScalarRange]
  | succ k ih =>
    simp only [execAvx2VecRange]
    have h4 : baseIdx + 4 ≤ loop.tripCount := by omega
    have hrem : (baseIdx + 4) + 4 * k ≤ loop.tripCount := by omega
    rw [avx2_chunk_eq_four_scalar_steps_mem ops loop hsafe mem baseIdx h4]
    rw [ih (baseIdx + 4) hrem (execScalarRange ops loop baseIdx 4 mem)]
    have hsplit : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [hsplit, execScalarRange_add]

/-- **Main Lowering Soundness Theorem**: Whenever `lowerLoop cfg loop = some vloop`,
    executing the 256-bit AVX2 4-wide loop + scalar cleanup epilogue yields a memory state
    **bit-for-bit identical** at EVERY address `addr : Nat` to executing the original scalar
    loop — for ANY IEEE-754 oracle `ops` and ANY trip count `n` (including `n = 0`, `n < 4`,
    and non-multiples of 4), even when `cfg.hasFma = true`. -/
theorem lowerLoop_bit_exact_sound (ops : IeeeF64Ops) (cfg : LowerConfig)
    (loop : ScalarLoop) (vloop : Avx2Loop)
    (hlower : lowerLoop cfg loop = some vloop) (mem : LinMem) (addr : Nat) :
    execAvx2Loop ops vloop mem addr = execScalarLoop ops loop mem addr := by
  unfold lowerLoop at hlower
  split at hlower
  · rename_i hgate
    injection hlower with hv
    subst hv
    simp only [Bool.and_eq_true] at hgate
    have hcheck : checkNonAliasing loop = true := hgate.2
    have hsafe : ExprNoCrossLaneAlias loop.dstBase loop.tripCount loop.body :=
      all_bufSafe_implies_exprNoAlias loop.dstBase loop.tripCount loop.body hcheck
    unfold execAvx2Loop execScalarLoop
    dsimp only
    have hqbound : 0 + 4 * (loop.tripCount / 4) ≤ loop.tripCount := by omega
    rw [avx2_vec_loop_eq_scalar_prefix ops loop hsafe 0 (loop.tripCount / 4) hqbound mem]
    have hdivmod : loop.tripCount = 4 * (loop.tripCount / 4) + loop.tripCount % 4 := by omega
    have heqLoop :
        ({ dstBase := loop.dstBase
           tripCount := 4 * (loop.tripCount / 4) + loop.tripCount % 4
           body := loop.body } : ScalarLoop) = loop := by
      cases loop
      simp only [ScalarLoop.mk.injEq, true_and, and_true]
      omega
    rw [heqLoop]
    have hsplit := execScalarRange_add ops loop 0 (4 * (loop.tripCount / 4)) (loop.tripCount % 4) mem
    rw [Nat.zero_add] at hsplit
    rw [← hdivmod] at hsplit
    rw [hsplit]
  · cases hlower

/-- **Frame Preservation Theorem**: Lowered AVX2 execution never modifies any memory
    address outside `[loop.dstBase, loop.dstBase + loop.tripCount)`. -/
theorem lowerLoop_frame_preserved (ops : IeeeF64Ops) (cfg : LowerConfig)
    (loop : ScalarLoop) (vloop : Avx2Loop)
    (hlower : lowerLoop cfg loop = some vloop) (mem : LinMem) (addr : Nat)
    (hout : ¬(loop.dstBase ≤ addr ∧ addr < loop.dstBase + loop.tripCount)) :
    execAvx2Loop ops vloop mem addr = mem addr := by
  rw [lowerLoop_bit_exact_sound ops cfg loop vloop hlower mem addr]
  unfold execScalarLoop
  apply execScalarRange_outside
  omega

-- ============================================================================
-- Section 5: 4-Lane Independent Outer Accumulator (`#outerAcc4F64`) Soundness
-- ============================================================================

/-- 4-lane independent outer-accumulator step (no cross-lane reassociation):
    each lane `k : Fin 4` updates its own accumulator `acc[k] := ops.add acc[k] (step k)`. -/
def avx2OuterAccStep (ops : IeeeF64Ops) (acc delta : Ymm4F64) : Ymm4F64 :=
  vaddpd ops acc delta

/-- Run `n` iterations of 4-lane independent outer accumulation on `Ymm4F64`. -/
def execAvx2OuterAcc (ops : IeeeF64Ops) (deltas : Nat → Ymm4F64) :
    Nat → Ymm4F64 → Ymm4F64
  | 0,     acc => acc
  | n + 1, acc => execAvx2OuterAcc ops deltas n (avx2OuterAccStep ops acc (deltas n))

/-- Run `n` iterations of scalar accumulation on a single lane `k : Fin 4`. -/
def execScalarLaneAcc (ops : IeeeF64Ops) (deltas : Nat → Ymm4F64) (k : Fin 4) :
    Nat → F64Bits → F64Bits
  | 0,     acc => acc
  | n + 1, acc => execScalarLaneAcc ops deltas k n (ops.add acc ((deltas n).lane k))

/-- Each lane of a 4-lane independent outer-accumulator loop is bit-exact identical
    to its corresponding scalar accumulator loop (no horizontal reassociation). -/
theorem avx2_outer_acc4_lane_bit_exact (ops : IeeeF64Ops) (deltas : Nat → Ymm4F64)
    (n : Nat) (init : Ymm4F64) (k : Fin 4) :
    (execAvx2OuterAcc ops deltas n init).lane k =
      execScalarLaneAcc ops deltas k n (init.lane k) := by
  induction n generalizing init with
  | zero => rfl
  | succ m ih =>
    simp only [execAvx2OuterAcc, execScalarLaneAcc, avx2OuterAccStep]
    rw [ih, vaddpd_lane]

-- ============================================================================
-- Section 6: Six Concrete Negative-Control Refutation Theorems
-- ============================================================================

/-- Concrete hardware-faithful IEEE-754 RNE witness oracle on the exact bit patterns
    used in our negative controls (defaults to `+0.0` outside the witness inputs). -/
def witnessIeeeOps : IeeeF64Ops where
  add x y :=
    if x == f64One && y == f64NegOne then f64PosZero
    else if x == f64NegZero && y == f64PosZero then f64PosZero
    else if x == f64TwoPow53 && y == f64One then f64TwoPow53
    else if x == f64TwoPow53 && y == f64PosZero then f64TwoPow53
    else if x == f64One && y == f64One then 0x4000000000000000 -- 2.0
    else if x == f64TwoPow53 && y == 0x4000000000000000 then f64TwoPow53Plus2
    else if x == f64TwoPow53Plus2 && y == f64PosZero then f64TwoPow53Plus2
    else if x == f64PosZero && y == f64One then f64One
    else if x == f64One && y == f64PosZero then f64One
    else if x == 0x4000000000000000 && y == f64One then 0x4008000000000000 -- 3.0
    else if x == 0x4008000000000000 && y == f64One then 0x4010000000000000 -- 4.0
    else f64PosZero
  sub _ _ := f64PosZero
  mul x y :=
    -- Exact IEEE-754 RNE: (1 + 2^-52) * (1 - 2^-52) = 1 - 2^-104 rounds to 1.0!
    if x == f64OnePlusEps && y == f64OneMinusEps then f64One
    else f64PosZero
  div _ _ := f64PosZero
  sqrt _ := f64PosZero
  lt _ _ := false
  fma x y z :=
    -- Exact IEEE-754 FMA: rn((1 + 2^-52)*(1 - 2^-52) + (-1.0)) = rn(-2^-104) = -2^-104!
    if x == f64OnePlusEps && y == f64OneMinusEps && z == f64NegOne then f64Neg2PowNeg104
    else f64PosZero

/-- Arithmetic justification in exact `ℤ` for NC1:
    In units of `2^-104`, `(2^52 + 1) * (2^52 - 1) = 2^104 - 1`, so:
    - distance to `1.0 = 2^104 * 2^-104` is `1 * 2^-104`, strictly less than
      half a ULP below `1.0` (`2^-54 = 2^50 * 2^-104`), hence `rn(a * b) = 1.0`,
      and `rn(rn(a * b) + (-1.0)) = 0.0`;
    - fused `a * b + (-1.0) = -1 * 2^-104` is exact and nonzero (`≠ 0.0`). -/
theorem fma_witness_exact_int_identity :
    let aScaled : Int := (2 ^ 52 : Int) + 1
    let bScaled : Int := (2 ^ 52 : Int) - 1
    let cScaled : Int := -(2 ^ 104 : Int)
    aScaled * bScaled = (2 ^ 104 : Int) - 1 ∧
    aScaled * bScaled + cScaled = -1 ∧
    ((2 ^ 104 : Int) - aScaled * bScaled) < (2 ^ 50 : Int) := by
  decide

/-- **Negative Control 1 (FMA Contraction Refutation)**:
    Contracting `vaddpd (vmulpd a b) c` into `vfmadd213pd a b c` breaks bit-exact
    equivalence with scalar non-contracting IEEE-754 execution on
    `a = 1 + 2^-52`, `b = 1 - 2^-52`, `c = -1.0`. -/
theorem neg_ctrl_1_fma_contraction_breaks_bit_exactness :
    let va := vbroadcastsd f64OnePlusEps
    let vb := vbroadcastsd f64OneMinusEps
    let vc := vbroadcastsd f64NegOne
    (vaddpd witnessIeeeOps (vmulpd witnessIeeeOps va vb) vc).lane ⟨0, by decide⟩ = f64PosZero ∧
    (vfmadd213pd witnessIeeeOps va vb vc).lane ⟨0, by decide⟩ = f64Neg2PowNeg104 ∧
    (vfmadd213pd witnessIeeeOps va vb vc).lane ⟨0, by decide⟩ ≠
      (vaddpd witnessIeeeOps (vmulpd witnessIeeeOps va vb) vc).lane ⟨0, by decide⟩ := by
  decide

/-- **Negative Control 2 (Reduction Reassociation Refutation)**:
    Reassociating a scalar left-fold reduction `((((acc + x0) + x1) + x2) + x3)` into
    a 4-lane tree reduction `((acc + x2) + (x0 + x1)) + x3` breaks bit-exact IEEE-754
    equivalence on `acc = 2^53`, `x0 = 1.0`, `x1 = 1.0`, `x2 = 0.0`, `x3 = 0.0`. -/
theorem neg_ctrl_2_reduction_reassociation_breaks_bit_exactness :
    let acc := f64TwoPow53
    let x0  := f64One
    let x1  := f64One
    let x2  := f64PosZero
    let x3  := f64PosZero
    let scalarLeftFold :=
      witnessIeeeOps.add
        (witnessIeeeOps.add
          (witnessIeeeOps.add (witnessIeeeOps.add acc x0) x1) x2) x3
    let treeVecReduce :=
      witnessIeeeOps.add
        (witnessIeeeOps.add (witnessIeeeOps.add acc x2) (witnessIeeeOps.add x0 x1)) x3
    scalarLeftFold = f64TwoPow53 ∧
    treeVecReduce = f64TwoPow53Plus2 ∧
    treeVecReduce ≠ scalarLeftFold := by
  decide

/-- **Negative Control 3 (Loop-Carried Aliasing Refutation)**:
    For `dst[i] = mem[dstBase - 1 + i] + 1.0` (`dstBase = 1`, `srcBase = 0`, `tripCount = 4`):
    (a) Unchecked 4-wide AVX2 execution disagrees with scalar execution at address `2`;
    (b) `lowerLoop` rejects the aliased loop fail-closed (`= none`). -/
theorem neg_ctrl_3_aliased_loop_carried_dep_breaks_vectorization :
    let aliasedLoop : ScalarLoop :=
      { dstBase   := 1
        tripCount := 4
        body      := .binary .add (.load 0) (.const f64One) }
    let cfg : LowerConfig :=
      { hasAvx2 := true, hasFma := true, isCryptosafe := false, strictIeeeNonContract := true }
    let initMem : LinMem := fun _ => f64PosZero
    let uncheckedVecMem :=
      vmovupdStore initMem aliasedLoop.dstBase
        (evalAvx2Expr witnessIeeeOps (lowerExpr aliasedLoop.body) initMem 0)
    let scalarMem := execScalarLoop witnessIeeeOps aliasedLoop initMem
    uncheckedVecMem 2 ≠ scalarMem 2 ∧
    lowerLoop cfg aliasedLoop = none := by
  decide

/-- **Negative Control 4 (Missing Scalar Epilogue Refutation)**:
    For `tripCount = 5` (`5 % 4 = 1 ≠ 0`), executing only the `5 / 4 = 1` 4-wide AVX2
    vector chunk without the scalar cleanup epilogue disagrees with scalar execution
    at tail index `4` (address `dstBase + 4`). -/
theorem neg_ctrl_4_missing_epilogue_fails_non_mult4_trip_count :
    let loop5 : ScalarLoop :=
      { dstBase   := 10
        tripCount := 5
        body      := .const f64One }
    let initMem : LinMem := fun _ => f64PosZero
    let vecOnlyMem :=
      execAvx2VecRange witnessIeeeOps loop5.dstBase (lowerExpr loop5.body) 0 (loop5.tripCount / 4)
        initMem
    let scalarMem := execScalarLoop witnessIeeeOps loop5 initMem
    vecOnlyMem 14 = f64PosZero ∧
    scalarMem 14 = f64One ∧
    vecOnlyMem 14 ≠ scalarMem 14 := by
  decide

/-- **Negative Control 5 (Signed-Zero Additive Identity Refutation)**:
    Under IEEE-754 RNE, `(-0.0) + (+0.0) = +0.0 ≠ -0.0`, refuting algebraic elimination
    of `+ 0.0` in non-contracting AVX2 vector lowering. -/
theorem neg_ctrl_5_signed_zero_add_identity_refuted :
    let vx := vbroadcastsd f64NegZero
    let v0 := vbroadcastsd f64PosZero
    (vaddpd witnessIeeeOps vx v0).lane ⟨0, by decide⟩ = f64PosZero ∧
    (vaddpd witnessIeeeOps vx v0).lane ⟨0, by decide⟩ ≠ vx.lane ⟨0, by decide⟩ := by
  decide

/-- **Negative Control 6 (Lowering Gate Rejections)**:
    `lowerLoop` fails closed (`= none`) whenever `hasAvx2 = false`, `isCryptosafe = true`,
    or `strictIeeeNonContract = false`. -/
theorem neg_ctrl_6_gate_rejects_missing_avx2_cryptosafe_or_contracting (loop : ScalarLoop) :
    (∀ fma cs s, lowerLoop ⟨false, fma, cs, s⟩ loop = none) ∧
    (∀ avx fma s, lowerLoop ⟨avx, fma, true, s⟩ loop = none) ∧
    (∀ avx fma cs, lowerLoop ⟨avx, fma, cs, false⟩ loop = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fma cs s; simp [lowerLoop]
  · intro avx fma s; simp [lowerLoop]
  · intro avx fma cs; simp [lowerLoop]

-- ============================================================================
-- Section 7: Master Soundness Theorem & Zero-Trust Axiom Verification
-- ============================================================================

/-- Positive witness 1: Disjoint AXPY `dst[i] = a[i] * b[i] + c[i]` with non-multiple-of-4
    trip count `n = 7` lowers cleanly even when `hasFma = true` and produces `1` vector chunk
    + `3` scalar epilogue iterations. -/
theorem positive_witness_disjoint_axpy_n7 :
    let cfg : LowerConfig :=
      { hasAvx2 := true, hasFma := true, isCryptosafe := false, strictIeeeNonContract := true }
    let axpyLoop : ScalarLoop :=
      { dstBase   := 100
        tripCount := 7
        body      := .binary .add (.binary .mul (.load 0) (.load 20)) (.load 40) }
    ∃ vloop, lowerLoop cfg axpyLoop = some vloop ∧
      vloop.vecIters = 1 ∧ vloop.epilogueCount = 3 := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- Positive witness 2: Exact same-index in-place update `a[i] = a[i] * s + b` (`srcBase = dstBase`)
    passes the aliasing gate and lowers with bit-exact equivalence. -/
theorem positive_witness_inplace_same_index :
    let cfg : LowerConfig :=
      { hasAvx2 := true, hasFma := true, isCryptosafe := false, strictIeeeNonContract := true }
    let inplaceLoop : ScalarLoop :=
      { dstBase   := 64
        tripCount := 13
        body      := .binary .add (.binary .mul (.load 64) (.const f64OnePlusEps)) (.const f64NegOne) }
    ∃ vloop, lowerLoop cfg inplaceLoop = some vloop ∧
      vloop.vecIters = 3 ∧ vloop.epilogueCount = 1 := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- **Master Soundness Theorem**:
    Combines:
    1. Exact per-lane homomorphism for every non-contracting AVX2 instruction and expression;
    2. Explicit non-contracting `a * b + c` rounding preservation (never fused to `vfmadd213pd`);
    3. End-to-end bit-exact equivalence (`execAvx2Loop = execScalarLoop`) across all trip
       counts `n` (including scalar epilogue) and all memory addresses `addr : Nat`;
    4. Frame preservation outside `[dstBase, dstBase + tripCount)`;
    5. 4-lane independent outer-accumulator (`#outerAcc4F64`) bit-exactness;
    6. Bit-exact involutivity of `vxorpd` sign negation (including `-0.0` and NaN payloads);
    7. All six concrete negative-control refutations (FMA contraction, reduction reassociation,
       loop-carried aliasing, missing scalar epilogue, signed-zero identity, and gate failures). -/
theorem avx2_f64_four_lane_noncontract_master_sound :
    -- (1) Expression-level lane homomorphism
    (∀ (ops : IeeeF64Ops) (e : ScalarExpr) (mem : LinMem) (baseIdx : Nat) (k : Fin 4),
      (evalAvx2Expr ops (lowerExpr e) mem baseIdx).lane k =
        evalScalarExpr ops e mem (baseIdx + k.val)) ∧
    -- (2) Non-contracting mul-add preserves two distinct IEEE-754 roundings
    (∀ (ops : IeeeF64Ops) (a b c : ScalarExpr) (mem : LinMem) (baseIdx : Nat) (k : Fin 4),
      (evalAvx2Expr ops (lowerExpr (.binary .add (.binary .mul a b) c)) mem baseIdx).lane k =
        ops.add
          (ops.mul (evalScalarExpr ops a mem (baseIdx + k.val))
                   (evalScalarExpr ops b mem (baseIdx + k.val)))
          (evalScalarExpr ops c mem (baseIdx + k.val))) ∧
    -- (3) End-to-end 4-wide AVX2 + scalar epilogue bit-exact equivalence
    (∀ (ops : IeeeF64Ops) (cfg : LowerConfig) (loop : ScalarLoop) (vloop : Avx2Loop),
      lowerLoop cfg loop = some vloop →
      ∀ (mem : LinMem) (addr : Nat),
        execAvx2Loop ops vloop mem addr = execScalarLoop ops loop mem addr) ∧
    -- (4) Frame preservation outside destination range
    (∀ (ops : IeeeF64Ops) (cfg : LowerConfig) (loop : ScalarLoop) (vloop : Avx2Loop),
      lowerLoop cfg loop = some vloop →
      ∀ (mem : LinMem) (addr : Nat),
        ¬(loop.dstBase ≤ addr ∧ addr < loop.dstBase + loop.tripCount) →
        execAvx2Loop ops vloop mem addr = mem addr) ∧
    -- (5) 4-lane independent outer-accumulator bit-exactness
    (∀ (ops : IeeeF64Ops) (deltas : Nat → Ymm4F64) (n : Nat) (init : Ymm4F64) (k : Fin 4),
      (execAvx2OuterAcc ops deltas n init).lane k =
        execScalarLaneAcc ops deltas k n (init.lane k)) ∧
    -- (6) Bit-exact sign-negation involutivity on all 256-bit YMM patterns
    (∀ (v : Ymm4F64), vxorpdSign (vxorpdSign v) = v) ∧
    -- (7) All six negative-control refutations (NC1..NC6)
    ((vfmadd213pd witnessIeeeOps (vbroadcastsd f64OnePlusEps)
        (vbroadcastsd f64OneMinusEps) (vbroadcastsd f64NegOne)).lane ⟨0, by decide⟩ ≠
      (vaddpd witnessIeeeOps
        (vmulpd witnessIeeeOps (vbroadcastsd f64OnePlusEps) (vbroadcastsd f64OneMinusEps))
        (vbroadcastsd f64NegOne)).lane ⟨0, by decide⟩ ∧
     witnessIeeeOps.add
       (witnessIeeeOps.add (witnessIeeeOps.add f64TwoPow53 f64PosZero)
         (witnessIeeeOps.add f64One f64One)) f64PosZero ≠
     witnessIeeeOps.add
       (witnessIeeeOps.add
         (witnessIeeeOps.add (witnessIeeeOps.add f64TwoPow53 f64One) f64One)
         f64PosZero) f64PosZero ∧
     (let aliasedLoop : ScalarLoop :=
        { dstBase := 1, tripCount := 4, body := .binary .add (.load 0) (.const f64One) }
      let cfg : LowerConfig :=
        { hasAvx2 := true, hasFma := true, isCryptosafe := false, strictIeeeNonContract := true }
      let initMem : LinMem := fun _ => f64PosZero
      vmovupdStore initMem aliasedLoop.dstBase
        (evalAvx2Expr witnessIeeeOps (lowerExpr aliasedLoop.body) initMem 0) 2 ≠
        execScalarLoop witnessIeeeOps aliasedLoop initMem 2 ∧
      lowerLoop cfg aliasedLoop = none) ∧
     (let loop5 : ScalarLoop := { dstBase := 10, tripCount := 5, body := .const f64One }
      let initMem : LinMem := fun _ => f64PosZero
      execAvx2VecRange witnessIeeeOps loop5.dstBase (lowerExpr loop5.body) 0 (loop5.tripCount / 4)
        initMem 14 ≠ execScalarLoop witnessIeeeOps loop5 initMem 14) ∧
     ((vaddpd witnessIeeeOps (vbroadcastsd f64NegZero) (vbroadcastsd f64PosZero)).lane ⟨0, by decide⟩ ≠
      (vbroadcastsd f64NegZero).lane ⟨0, by decide⟩) ∧
     (∀ loop,
       (∀ fma cs s, lowerLoop ⟨false, fma, cs, s⟩ loop = none) ∧
       (∀ avx fma s, lowerLoop ⟨avx, fma, true, s⟩ loop = none) ∧
       (∀ avx fma cs, lowerLoop ⟨avx, fma, cs, false⟩ loop = none))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalAvx2Expr_lane
  · exact non_contracting_mul_add_lane_exact
  · exact fun ops cfg loop vloop h mem addr =>
      lowerLoop_bit_exact_sound ops cfg loop vloop h mem addr
  · exact fun ops cfg loop vloop h mem addr hout =>
      lowerLoop_frame_preserved ops cfg loop vloop h mem addr hout
  · exact avx2_outer_acc4_lane_bit_exact
  · exact vxorpdSign_involutive
  · exact ⟨neg_ctrl_1_fma_contraction_breaks_bit_exactness.2.2,
           neg_ctrl_2_reduction_reassociation_breaks_bit_exactness.2.2,
           neg_ctrl_3_aliased_loop_carried_dep_breaks_vectorization,
           neg_ctrl_4_missing_epilogue_fails_non_mult4_trip_count.2.2,
           neg_ctrl_5_signed_zero_add_identity_refuted.2,
           neg_ctrl_6_gate_rejects_missing_avx2_cryptosafe_or_contracting⟩

end ZedVerify.Avx2F64FourLaneNonContractSound

#print axioms ZedVerify.Avx2F64FourLaneNonContractSound.avx2_f64_four_lane_noncontract_master_sound
