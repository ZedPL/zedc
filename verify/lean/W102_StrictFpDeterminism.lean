/-
  ZedPL W102 — Non-Contracted IEEE-754 Strict Floating-Point Determinism
  Formalizes non-contracted IEEE-754 binary64 expression evaluation
  (`round(round(a * b) + c)` vs fused `fma(a, b, c)`) and proves that strict
  evaluation order with disabled FMA contraction and canonical quiet-NaN
  normalization yields bit-identical 64-bit results across x86-64, ARM64,
  RV64, and WASM targets.
  Module: verify/lean/W102_StrictFpDeterminism.lean
  Self-contained stdlib-only Lean 4 proof (pure Init, zero unproven assumptions,
  zero warnings under `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.W102.StrictFpDeterminism

/-! ## Section 1: IEEE-754 Binary64 Bit Constants & Canonical Quiet NaN -/
def posZeroBits : UInt64 := 0x0000000000000000
def negZeroBits : UInt64 := 0x8000000000000000
def posInfBits  : UInt64 := 0x7ff0000000000000
def negInfBits  : UInt64 := 0xfff0000000000000
def canonQNaN   : UInt64 := 0x7ff8000000000000  -- ARM64 / RV64 / WASM / Zed canonical qNaN
def x86QNaN     : UInt64 := 0xfff8000000000000  -- x86-64 hardware indeterminate negative qNaN

def isNaNBits (b : UInt64) : Bool :=
  (((b >>> 52) &&& 0x7ff) == 0x7ff) && ((b &&& 0xfffffffffffff) != 0)
def canonicalizeBits (b : UInt64) : UInt64 := if isNaNBits b then canonQNaN else b

theorem isNaNBits_canonQNaN : isNaNBits canonQNaN = true := by decide
theorem isNaNBits_x86QNaN : isNaNBits x86QNaN = true := by decide
theorem x86QNaN_ne_canonQNaN : x86QNaN ≠ canonQNaN := by decide
theorem canonicalizeBits_of_isNaN {b : UInt64} (h : isNaNBits b = true) :
    canonicalizeBits b = canonQNaN := by simp [canonicalizeBits, h]
theorem canonicalizeBits_idempotent (b : UInt64) :
    canonicalizeBits (canonicalizeBits b) = canonicalizeBits b := by
  unfold canonicalizeBits; by_cases h : isNaNBits b = true <;> simp [h, isNaNBits_canonQNaN]

/-! ## Section 2: Exact Dyadic Rationals & IEEE-754 Binary64 RNE Arithmetic -/
structure Dyadic where
  mant : Int
  exp  : Int
  deriving DecidableEq, Repr

namespace Dyadic
def add (x y : Dyadic) : Dyadic :=
  if x.exp ≤ y.exp then ⟨x.mant + y.mant * Int.ofNat (2 ^ (y.exp - x.exp).toNat), x.exp⟩
  else ⟨x.mant * Int.ofNat (2 ^ (x.exp - y.exp).toNat) + y.mant, y.exp⟩
def mul (x y : Dyadic) : Dyadic := ⟨x.mant * y.mant, x.exp + y.exp⟩
end Dyadic

inductive F64Val where
  | zero (neg : Bool) | inf (neg : Bool) | nan | finite (neg : Bool) (d : Dyadic)
  deriving DecidableEq, Repr

def decodeF64 (b : UInt64) : F64Val :=
  let neg := (b >>> 63) != 0
  let exp := ((b >>> 52) &&& 0x7ff).toNat
  let frac := (b &&& 0xfffffffffffff).toNat
  if exp == 2047 then if frac == 0 then .inf neg else .nan
  else if exp == 0 then
    if frac == 0 then .zero neg
    else .finite neg ⟨if neg then -(Int.ofNat frac) else Int.ofNat frac, -1074⟩
  else
    let sig := (2 ^ 52) + frac
    .finite neg ⟨if neg then -(Int.ofNat sig) else Int.ofNat sig, Int.ofNat exp - 1075⟩

def encodeZero (neg : Bool) : UInt64 := if neg then negZeroBits else posZeroBits
def encodeInf  (neg : Bool) : UInt64 := if neg then negInfBits  else posInfBits

def packNormalOrSubnormal (neg : Bool) (sig : Nat) (exp : Int) : UInt64 :=
  if sig == 0 then encodeZero neg
  else if exp > 971 then encodeInf neg
  else
    let signBit : UInt64 := if neg then ((1 : UInt64) <<< 63) else 0
    if exp == -1074 && sig < 2 ^ 52 then signBit ||| UInt64.ofNat sig
    else signBit ||| (UInt64.ofNat (exp + 1075).toNat <<< 52) ||| UInt64.ofNat (sig - 2 ^ 52)

def roundShiftRNE (m k : Nat) : Nat :=
  if k == 0 then m
  else
    let q := m / (2 ^ k); let r := m % (2 ^ k); let half := 2 ^ (k - 1)
    if r > half then q + 1 else if r < half then q else if q % 2 == 1 then q + 1 else q

def roundDyadicRNE (d : Dyadic) (zeroSign : Bool := false) : UInt64 :=
  if d.mant == 0 then encodeZero zeroSign
  else
    let neg := d.mant < 0; let m := d.mant.natAbs
    let targetExp : Int := max (d.exp + Int.ofNat (Nat.log2 m) - 52) (-1074)
    let (roundedSig, finalExp) : Nat × Int :=
      if d.exp ≥ targetExp then (m * (2 ^ (d.exp - targetExp).toNat), targetExp)
      else
        let rSig := roundShiftRNE m (targetExp - d.exp).toNat
        if rSig == 2 ^ 53 then (2 ^ 52, targetExp + 1) else (rSig, targetExp)
    packNormalOrSubnormal neg roundedSig finalExp

def ieeeNegRaw (b : UInt64) : UInt64 := b ^^^ negZeroBits

def ieeeAddRaw (dn a b : UInt64) : UInt64 :=
  match decodeF64 a, decodeF64 b with
  | .nan, _ | _, .nan => dn
  | .inf sa, .inf sb => if sa == sb then encodeInf sa else dn
  | .inf sa, _ => encodeInf sa
  | _, .inf sb => encodeInf sb
  | .zero sa, .zero sb => encodeZero (sa && sb)
  | .zero _, .finite _ _ => b
  | .finite _ _, .zero _ => a
  | .finite _ da, .finite _ db => roundDyadicRNE (Dyadic.add da db) false

def ieeeSubRaw (dn a b : UInt64) : UInt64 := ieeeAddRaw dn a (ieeeNegRaw b)

def ieeeMulRaw (dn a b : UInt64) : UInt64 :=
  match decodeF64 a, decodeF64 b with
  | .nan, _ | _, .nan | .inf _, .zero _ | .zero _, .inf _ => dn
  | .inf sa, .inf sb | .inf sa, .finite sb _ | .finite sa _, .inf sb => encodeInf (sa != sb)
  | .zero sa, .zero sb | .zero sa, .finite sb _ | .finite sa _, .zero sb => encodeZero (sa != sb)
  | .finite sa da, .finite sb db => roundDyadicRNE (Dyadic.mul da db) (sa != sb)

def ieeeDivRaw (dn a b : UInt64) : UInt64 :=
  match decodeF64 a, decodeF64 b with
  | .nan, _ | _, .nan | .inf _, .inf _ | .zero _, .zero _ => dn
  | .inf sa, .zero sb | .inf sa, .finite sb _ | .finite sa _, .zero sb => encodeInf (sa != sb)
  | .zero sa, .inf sb | .finite sa _, .inf sb | .zero sa, .finite sb _ => encodeZero (sa != sb)
  | .finite sa da, .finite sb db =>
    let neg := sa != sb; let scaled := da.mant.natAbs * (2 ^ 110)
    let q := scaled / db.mant.natAbs
    let qSticky := if scaled % db.mant.natAbs == 0 then q * 2 else q * 2 + 1
    let m : Int := if neg then -(Int.ofNat qSticky) else Int.ofNat qSticky
    roundDyadicRNE ⟨m, da.exp - db.exp - 111⟩ neg

/-- Single-rounded IEEE-754 fused multiply-add: `round(a * b + c)`. -/
def ieeeFmaRaw (dn a b c : UInt64) : UInt64 :=
  match decodeF64 a, decodeF64 b with
  | .nan, _ | _, .nan | .inf _, .zero _ | .zero _, .inf _ => dn
  | .inf sa, .inf sb | .inf sa, .finite sb _ | .finite sa _, .inf sb =>
    let sp := sa != sb
    match decodeF64 c with
    | .nan => dn | .inf sc => if sp == sc then encodeInf sp else dn | _ => encodeInf sp
  | .zero sa, .zero sb | .zero sa, .finite sb _ | .finite sa _, .zero sb =>
    let sp := sa != sb
    match decodeF64 c with
    | .nan => dn | .inf sc => encodeInf sc | .zero sc => encodeZero (sp && sc) | .finite _ _ => c
  | .finite sa da, .finite sb db =>
    let prod := Dyadic.mul da db
    match decodeF64 c with
    | .nan => dn | .inf sc => encodeInf sc
    | .zero _ => roundDyadicRNE prod (sa != sb)
    | .finite _ dc => roundDyadicRNE (Dyadic.add prod dc) false

inductive BinOp where | add | sub | mul | div deriving DecidableEq, Repr
def evalBinOpRaw (dn : UInt64) : BinOp → UInt64 → UInt64 → UInt64
  | .add => ieeeAddRaw dn | .sub => ieeeSubRaw dn | .mul => ieeeMulRaw dn | .div => ieeeDivRaw dn
def ieeeNegStrict (b : UInt64) : UInt64 := canonicalizeBits (ieeeNegRaw b)
def evalBinOpStrict (op : BinOp) (a b : UInt64) : UInt64 :=
  canonicalizeBits (evalBinOpRaw canonQNaN op a b)
def ieeeFmaStrict (a b c : UInt64) : UInt64 := canonicalizeBits (ieeeFmaRaw canonQNaN a b c)

/-! ## Section 3: Hardware-NaN Invariance Under Canonicalization -/
theorem canonicalize_add_indep (dn : UInt64) (hdn : isNaNBits dn = true) (a b : UInt64) :
    canonicalizeBits (ieeeAddRaw dn a b) = canonicalizeBits (ieeeAddRaw canonQNaN a b) := by
  unfold ieeeAddRaw
  cases decodeF64 a <;> cases decodeF64 b <;>
    simp only [canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]
  rename_i sa sb
  by_cases h : (sa == sb) = true
  · simp [h]
  · simp [h, canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]

theorem canonicalize_mul_indep (dn : UInt64) (hdn : isNaNBits dn = true) (a b : UInt64) :
    canonicalizeBits (ieeeMulRaw dn a b) = canonicalizeBits (ieeeMulRaw canonQNaN a b) := by
  unfold ieeeMulRaw
  cases decodeF64 a <;> cases decodeF64 b <;>
    simp only [canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]

theorem canonicalize_div_indep (dn : UInt64) (hdn : isNaNBits dn = true) (a b : UInt64) :
    canonicalizeBits (ieeeDivRaw dn a b) = canonicalizeBits (ieeeDivRaw canonQNaN a b) := by
  unfold ieeeDivRaw
  cases decodeF64 a <;> cases decodeF64 b <;>
    simp only [canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]

theorem canonicalize_binOp_indep (dn : UInt64) (hdn : isNaNBits dn = true)
    (op : BinOp) (a b : UInt64) :
    canonicalizeBits (evalBinOpRaw dn op a b) = evalBinOpStrict op a b := by
  cases op with
  | add => exact canonicalize_add_indep dn hdn a b
  | sub => exact canonicalize_add_indep dn hdn a (ieeeNegRaw b)
  | mul => exact canonicalize_mul_indep dn hdn a b
  | div => exact canonicalize_div_indep dn hdn a b

theorem canonicalize_fma_indep (dn : UInt64) (hdn : isNaNBits dn = true) (a b c : UInt64) :
    canonicalizeBits (ieeeFmaRaw dn a b c) = ieeeFmaStrict a b c := by
  unfold ieeeFmaStrict ieeeFmaRaw
  cases decodeF64 a <;> cases decodeF64 b <;>
    simp only [canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]
  all_goals
    cases decodeF64 c <;>
      simp only [canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]
  all_goals
    split
    · rfl
    · simp only [canonicalizeBits_of_isNaN hdn, canonicalizeBits_of_isNaN isNaNBits_canonQNaN]

/-! ## Section 4: Concrete 53-Bit Binary64 Separation Witnesses (FMA & Reassociation) -/
def f64_one_plus_eps       : UInt64 := 0x3ff0000000000001  -- 1 + 2^-52
def f64_one_minus_eps      : UInt64 := 0x3feffffffffffffe  -- 1 - 2^-52
def f64_neg_one            : UInt64 := 0xbff0000000000000  -- -1.0
def f64_neg_two_pow_neg104 : UInt64 := 0xb970000000000000  -- -2^-104
def f64_one                : UInt64 := 0x3ff0000000000000  -- 1.0
def f64_half_eps           : UInt64 := 0x3ca0000000000000  -- 2^-53

theorem witness_noncontracted_val :
    evalBinOpStrict .add (evalBinOpStrict .mul f64_one_plus_eps f64_one_minus_eps) f64_neg_one =
      posZeroBits := by decide
theorem witness_fma_val :
    ieeeFmaStrict f64_one_plus_eps f64_one_minus_eps f64_neg_one =
      f64_neg_two_pow_neg104 := by decide
theorem ieee64_noncontracted_ne_fma :
    ∃ a b c : UInt64, evalBinOpStrict .add (evalBinOpStrict .mul a b) c ≠ ieeeFmaStrict a b c := by
  refine ⟨f64_one_plus_eps, f64_one_minus_eps, f64_neg_one, ?_⟩
  rw [witness_noncontracted_val, witness_fma_val]; decide
theorem ieee64_add_nonassociative :
    ∃ a b c : UInt64,
      evalBinOpStrict .add (evalBinOpStrict .add a b) c ≠
      evalBinOpStrict .add a (evalBinOpStrict .add b c) :=
  ⟨f64_one, f64_half_eps, f64_half_eps, by decide⟩

/-! ## Section 5: Expression AST, Strict Reference Semantics & Four-Target ISA Model -/
inductive FpExpr where
  | lit (bits : UInt64) | var (id : Nat) | neg (e : FpExpr)
  | bin (op : BinOp) (l r : FpExpr) | explicitFma (a b c : FpExpr)
  deriving DecidableEq, Repr
abbrev FpEnv := Nat → UInt64

def evalStrict (env : FpEnv) : FpExpr → UInt64
  | .lit b             => canonicalizeBits b
  | .var i             => canonicalizeBits (env i)
  | .neg e             => ieeeNegStrict (evalStrict env e)
  | .bin op l r        => evalBinOpStrict op (evalStrict env l) (evalStrict env r)
  | .explicitFma a b c => ieeeFmaStrict (evalStrict env a) (evalStrict env b) (evalStrict env c)

inductive TargetISA where | x86_64 | arm64 | rv64 | wasm deriving DecidableEq, Repr
def hwDefaultNaN : TargetISA → UInt64
  | .x86_64 => x86QNaN | .arm64 => canonQNaN | .rv64 => canonQNaN | .wasm => canonQNaN
theorem hwDefaultNaN_isNaN (t : TargetISA) : isNaNBits (hwDefaultNaN t) = true := by
  cases t <;> decide
def hwHasFma : TargetISA → Bool
  | .x86_64 => true | .arm64 => true | .rv64 => true | .wasm => false

structure TargetConfig where
  isa                 : TargetISA
  allowFmaContraction : Bool
  canonicalizeNan     : Bool
  deriving DecidableEq, Repr

def strictConfig (t : TargetISA) : TargetConfig :=
  { isa := t, allowFmaContraction := false, canonicalizeNan := true }

inductive TargetInst (t : TargetISA) where
  | const (bits : UInt64) | load (id : Nat) | neg (x : TargetInst t)
  | bin (op : BinOp) (l r : TargetInst t) | fma (a b c : TargetInst t)
  deriving DecidableEq, Repr

def lowerExpr (cfg : TargetConfig) : FpExpr → TargetInst cfg.isa
  | .lit b => .const b
  | .var i => .load i
  | .neg e => .neg (lowerExpr cfg e)
  | .bin .add (.bin .mul a b) c =>
    if cfg.allowFmaContraction && hwHasFma cfg.isa then
      .fma (lowerExpr cfg a) (lowerExpr cfg b) (lowerExpr cfg c)
    else .bin .add (.bin .mul (lowerExpr cfg a) (lowerExpr cfg b)) (lowerExpr cfg c)
  | .bin .add c (.bin .mul a b) =>
    if cfg.allowFmaContraction && hwHasFma cfg.isa then
      .fma (lowerExpr cfg a) (lowerExpr cfg b) (lowerExpr cfg c)
    else .bin .add (lowerExpr cfg c) (.bin .mul (lowerExpr cfg a) (lowerExpr cfg b))
  | .bin op l r => .bin op (lowerExpr cfg l) (lowerExpr cfg r)
  | .explicitFma a b c => .fma (lowerExpr cfg a) (lowerExpr cfg b) (lowerExpr cfg c)

def postOp (cfg : TargetConfig) (b : UInt64) : UInt64 :=
  if cfg.canonicalizeNan then canonicalizeBits b else b

def execTarget (cfg : TargetConfig) (env : FpEnv) : TargetInst cfg.isa → UInt64
  | .const b    => postOp cfg b
  | .load i     => postOp cfg (env i)
  | .neg x      => postOp cfg (ieeeNegRaw (execTarget cfg env x))
  | .bin op l r => postOp cfg (evalBinOpRaw (hwDefaultNaN cfg.isa) op
                     (execTarget cfg env l) (execTarget cfg env r))
  | .fma a b c  => postOp cfg (ieeeFmaRaw (hwDefaultNaN cfg.isa)
                     (execTarget cfg env a) (execTarget cfg env b) (execTarget cfg env c))

def evalOnTarget (cfg : TargetConfig) (env : FpEnv) (e : FpExpr) : UInt64 :=
  execTarget cfg env (lowerExpr cfg e)

/-! ## Section 6: Strict Lowering Soundness & Cross-Target Bit-Identity Theorems -/
theorem lowerExpr_strict_bin (t : TargetISA) (op : BinOp) (l r : FpExpr) :
    lowerExpr (strictConfig t) (.bin op l r) =
      .bin op (lowerExpr (strictConfig t) l) (lowerExpr (strictConfig t) r) := by
  cases op with
  | sub | mul | div => rfl
  | add =>
    cases l with
    | bin opL _ _ =>
      cases opL with
      | mul => rfl
      | add | sub | div => cases r with | bin opR _ _ => cases opR <;> rfl | _ => rfl
    | _ => cases r with | bin opR _ _ => cases opR <;> rfl | _ => rfl

theorem evalOnTarget_strict_eq_evalStrict (t : TargetISA) (env : FpEnv) (e : FpExpr) :
    evalOnTarget (strictConfig t) env e = evalStrict env e := by
  unfold evalOnTarget
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | neg x ih =>
    change canonicalizeBits (ieeeNegRaw (execTarget (strictConfig t) env (lowerExpr (strictConfig t) x))) =
      ieeeNegStrict (evalStrict env x)
    rw [ih]; rfl
  | bin op l r ihl ihr =>
    rw [lowerExpr_strict_bin]
    change canonicalizeBits (evalBinOpRaw (hwDefaultNaN t) op
      (execTarget (strictConfig t) env (lowerExpr (strictConfig t) l))
      (execTarget (strictConfig t) env (lowerExpr (strictConfig t) r))) =
      evalBinOpStrict op (evalStrict env l) (evalStrict env r)
    rw [ihl, ihr]; exact canonicalize_binOp_indep (hwDefaultNaN t) (hwDefaultNaN_isNaN t) op _ _
  | explicitFma a b c iha ihb ihc =>
    change canonicalizeBits (ieeeFmaRaw (hwDefaultNaN t)
      (execTarget (strictConfig t) env (lowerExpr (strictConfig t) a))
      (execTarget (strictConfig t) env (lowerExpr (strictConfig t) b))
      (execTarget (strictConfig t) env (lowerExpr (strictConfig t) c))) =
      ieeeFmaStrict (evalStrict env a) (evalStrict env b) (evalStrict env c)
    rw [iha, ihb, ihc]; exact canonicalize_fma_indep (hwDefaultNaN t) (hwDefaultNaN_isNaN t) _ _ _

theorem cross_target_bit_identical (t1 t2 : TargetISA) (env : FpEnv) (e : FpExpr) :
    evalOnTarget (strictConfig t1) env e = evalOnTarget (strictConfig t2) env e := by
  rw [evalOnTarget_strict_eq_evalStrict t1 env e, evalOnTarget_strict_eq_evalStrict t2 env e]

theorem four_target_bit_identical (env : FpEnv) (e : FpExpr) :
    evalOnTarget (strictConfig .x86_64) env e = evalOnTarget (strictConfig .arm64) env e ∧
    evalOnTarget (strictConfig .arm64) env e  = evalOnTarget (strictConfig .rv64) env e ∧
    evalOnTarget (strictConfig .rv64) env e   = evalOnTarget (strictConfig .wasm) env e ∧
    evalOnTarget (strictConfig .x86_64) env e = evalOnTarget (strictConfig .wasm) env e :=
  ⟨cross_target_bit_identical .x86_64 .arm64 env e, cross_target_bit_identical .arm64 .rv64 env e,
   cross_target_bit_identical .rv64 .wasm env e, cross_target_bit_identical .x86_64 .wasm env e⟩

/-! ## Section 7: Negative Controls & Linearized SSA Evaluation-Order Preservation -/
theorem fma_contraction_breaks_x64_vs_wasm :
    ∃ (e : FpExpr) (env : FpEnv),
      evalOnTarget { isa := .x86_64, allowFmaContraction := true, canonicalizeNan := true } env e ≠
      evalOnTarget { isa := .wasm,   allowFmaContraction := true, canonicalizeNan := true } env e :=
  ⟨.bin .add (.bin .mul (.lit f64_one_plus_eps) (.lit f64_one_minus_eps)) (.lit f64_neg_one),
   fun _ => posZeroBits, by decide⟩

theorem noncanon_nan_breaks_x64_vs_arm64 :
    ∃ (e : FpExpr) (env : FpEnv),
      evalOnTarget { isa := .x86_64, allowFmaContraction := false, canonicalizeNan := false } env e ≠
      evalOnTarget { isa := .arm64,  allowFmaContraction := false, canonicalizeNan := false } env e :=
  ⟨.bin .div (.lit posZeroBits) (.lit posZeroBits), fun _ => posZeroBits, by decide⟩

inductive SsaInst where
  | const (dst : Nat) (bits : UInt64) | load (dst varId : Nat) | neg (dst src : Nat)
  | bin (op : BinOp) (dst l r : Nat) | fma (dst a b c : Nat)
  deriving DecidableEq, Repr

abbrev RegFile := Nat → UInt64
def regSet (rf : RegFile) (r : Nat) (v : UInt64) : RegFile := fun k => if k == r then v else rf k
theorem regSet_eq (rf : RegFile) (r : Nat) (v : UInt64) : regSet rf r v r = v := by simp [regSet]
theorem regSet_ne (rf : RegFile) {r k : Nat} (h : k ≠ r) (v : UInt64) :
    regSet rf r v k = rf k := by simp [regSet, beq_false_of_ne h]

def stepSsa (env : FpEnv) (rf : RegFile) : SsaInst → RegFile
  | .const d b    => regSet rf d (canonicalizeBits b)
  | .load d i     => regSet rf d (canonicalizeBits (env i))
  | .neg d s      => regSet rf d (ieeeNegStrict (rf s))
  | .bin op d l r => regSet rf d (evalBinOpStrict op (rf l) (rf r))
  | .fma d a b c  => regSet rf d (ieeeFmaStrict (rf a) (rf b) (rf c))

def execSsa (env : FpEnv) (rf : RegFile) : List SsaInst → RegFile
  | [] => rf | i :: is => execSsa env (stepSsa env rf i) is

theorem execSsa_append (env : FpEnv) (rf : RegFile) (p1 p2 : List SsaInst) :
    execSsa env rf (p1 ++ p2) = execSsa env (execSsa env rf p1) p2 := by
  induction p1 generalizing rf with | nil => rfl | cons i is ih => exact ih (stepSsa env rf i)

def compileSsa (e : FpExpr) (nextReg : Nat) : List SsaInst × Nat × Nat :=
  match e with
  | .lit b => ([.const nextReg b], nextReg, nextReg + 1)
  | .var i => ([.load nextReg i], nextReg, nextReg + 1)
  | .neg x => let (px, rx, n1) := compileSsa x nextReg; (px ++ [.neg n1 rx], n1, n1 + 1)
  | .bin op l r =>
    let (pl, rl, n1) := compileSsa l nextReg; let (pr, rr, n2) := compileSsa r n1
    (pl ++ pr ++ [.bin op n2 rl rr], n2, n2 + 1)
  | .explicitFma a b c =>
    let (pa, ra, n1) := compileSsa a nextReg; let (pb, rb, n2) := compileSsa b n1
    let (pc, rc, n3) := compileSsa c n2; (pa ++ pb ++ pc ++ [.fma n3 ra rb rc], n3, n3 + 1)

theorem compileSsa_sound (env : FpEnv) (e : FpExpr) :
    ∀ (nextReg : Nat) (rf : RegFile),
      let (prog, resReg, nextReg') := compileSsa e nextReg
      let rf' := execSsa env rf prog
      nextReg ≤ resReg ∧ resReg < nextReg' ∧
      rf' resReg = evalStrict env e ∧ ∀ k, k < nextReg → rf' k = rf k := by
  induction e with
  | lit _ =>
    intro nextReg rf
    refine ⟨Nat.le_refl _, Nat.lt_succ_self _, by simp [execSsa, stepSsa, evalStrict, regSet_eq], ?_⟩
    intro k hk; simp [execSsa, stepSsa, regSet_ne rf (Nat.ne_of_lt hk)]
  | var _ =>
    intro nextReg rf
    refine ⟨Nat.le_refl _, Nat.lt_succ_self _, by simp [execSsa, stepSsa, evalStrict, regSet_eq], ?_⟩
    intro k hk; simp [execSsa, stepSsa, regSet_ne rf (Nat.ne_of_lt hk)]
  | neg x ih =>
    intro nextReg rf; obtain ⟨hge, hlt, hval, hframe⟩ := ih nextReg rf
    simp only [compileSsa, execSsa_append, execSsa, stepSsa, evalStrict]
    refine ⟨Nat.le_trans hge (Nat.le_of_lt hlt), Nat.lt_succ_self _, by rw [regSet_eq, hval], ?_⟩
    intro k hk
    have hne := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_trans hge (Nat.le_of_lt hlt)))
    rw [regSet_ne _ hne, hframe k hk]
  | bin op l r ihl ihr =>
    intro nextReg rf
    obtain ⟨hgeL, hltL, hvalL, hframeL⟩ := ihl nextReg rf
    obtain ⟨hgeR, hltR, hvalR, hframeR⟩ :=
      ihr (compileSsa l nextReg).2.2 (execSsa env rf (compileSsa l nextReg).1)
    simp only [compileSsa, execSsa_append, execSsa, stepSsa, evalStrict]
    have hle1 := Nat.le_trans hgeL (Nat.le_of_lt hltL)
    have hle2 := Nat.le_trans hgeR (Nat.le_of_lt hltR)
    refine ⟨Nat.le_trans hle1 hle2, Nat.lt_succ_self _, ?_, ?_⟩
    · rw [regSet_eq, hframeR _ hltL, hvalL, hvalR]
    · intro k hk
      have hne := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_trans hle1 hle2))
      rw [regSet_ne _ hne, hframeR k (Nat.lt_of_lt_of_le hk hle1), hframeL k hk]
  | explicitFma a b c iha ihb ihc =>
    intro nextReg rf
    obtain ⟨hgeA, hltA, hvalA, hframeA⟩ := iha nextReg rf
    obtain ⟨hgeB, hltB, hvalB, hframeB⟩ :=
      ihb (compileSsa a nextReg).2.2 (execSsa env rf (compileSsa a nextReg).1)
    obtain ⟨hgeC, hltC, hvalC, hframeC⟩ :=
      ihc (compileSsa b (compileSsa a nextReg).2.2).2.2
        (execSsa env (execSsa env rf (compileSsa a nextReg).1) (compileSsa b (compileSsa a nextReg).2.2).1)
    simp only [compileSsa, execSsa_append, execSsa, stepSsa, evalStrict]
    have hle1 := Nat.le_trans hgeA (Nat.le_of_lt hltA)
    have hle2 := Nat.le_trans hgeB (Nat.le_of_lt hltB)
    have hle3 := Nat.le_trans hgeC (Nat.le_of_lt hltC)
    refine ⟨Nat.le_trans hle1 (Nat.le_trans hle2 hle3), Nat.lt_succ_self _, ?_, ?_⟩
    · rw [regSet_eq, hframeC _ (Nat.lt_of_lt_of_le hltA hle2), hframeB _ hltA, hvalA,
          hframeC _ hltB, hvalB, hvalC]
    · intro k hk
      have hne := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_trans hle1 (Nat.le_trans hle2 hle3)))
      rw [regSet_ne _ hne, hframeC k (Nat.lt_of_lt_of_le hk (Nat.le_trans hle1 hle2)),
          hframeB k (Nat.lt_of_lt_of_le hk hle1), hframeA k hk]

/-! ## Section 8: Master W102 Strict FP Determinism Theorem -/
theorem w102_strict_fp_determinism_master :
    (∀ (t1 t2 : TargetISA) (env : FpEnv) (e : FpExpr),
      evalOnTarget (strictConfig t1) env e = evalOnTarget (strictConfig t2) env e) ∧
    (∀ (t : TargetISA) (env : FpEnv) (e : FpExpr) (rf : RegFile),
      let (prog, resReg, _) := compileSsa e 0
      execSsa env rf prog resReg = evalOnTarget (strictConfig t) env e) ∧
    (∃ a b c : UInt64, evalBinOpStrict .add (evalBinOpStrict .mul a b) c ≠ ieeeFmaStrict a b c) ∧
    (∃ a b c : UInt64,
      evalBinOpStrict .add (evalBinOpStrict .add a b) c ≠
      evalBinOpStrict .add a (evalBinOpStrict .add b c)) ∧
    (∃ (e : FpExpr) (env : FpEnv),
      evalOnTarget { isa := .x86_64, allowFmaContraction := true, canonicalizeNan := true } env e ≠
      evalOnTarget { isa := .wasm,   allowFmaContraction := true, canonicalizeNan := true } env e) ∧
    (∃ (e : FpExpr) (env : FpEnv),
      evalOnTarget { isa := .x86_64, allowFmaContraction := false, canonicalizeNan := false } env e ≠
      evalOnTarget { isa := .arm64,  allowFmaContraction := false, canonicalizeNan := false } env e) := by
  refine ⟨cross_target_bit_identical, ?_, ieee64_noncontracted_ne_fma,
          ieee64_add_nonassociative, fma_contraction_breaks_x64_vs_wasm,
          noncanon_nan_breaks_x64_vs_arm64⟩
  intro t env e rf
  rw [evalOnTarget_strict_eq_evalStrict]
  exact (compileSsa_sound env e 0 rf).2.2.1

end ZedVerify.W102.StrictFpDeterminism
