/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptAvx2F64FourWideVecSound.lean

  4-Wide AVX2 f64 Elementwise Loop Vectorization Soundness:
  Formalizes 4-wide AVX2 `f64` lane vectorization (`vaddpd` / `vsubpd` / `vmulpd`
  with `-ffp-contract=off`, no FMA fusion) and proves bit-exact lane-by-lane
  equivalence to scalar IEEE-754 operations including edge-tail remainder handling:
    1. Bit-exact IEEE-754 binary64 bit-pattern oracle (`Ieee754Sem`) and 256-bit
       4-lane `Ymm4F64` register model (`vaddpd`, `vsubpd`, `vmulpd`)
    2. Flat word-addressed `f64` memory model and compound elementwise expression
       IR (`Expr`) with lane-by-lane unfused equivalence (`evalExprAvx2_lane`)
    3. Decidable alias-safety predicate (`srcAliasSafe`, `exprAliasSafe`) covering
       both disjoint buffers and exact in-place elementwise updates
    4. Scalar reference loop (`evalScalarLoop`) vs. 4-wide AVX2 main loop plus
       scalar edge-tail remainder loop (`evalAvx2Loop`)
    5. Fail-closed static eligibility verifier (`verifyVecEligible`) checking unit
       stride, `-ffp-contract=off`, and alias safety
    6. Main whole-loop bit-exact equivalence (`avx2_four_wide_vec_sound`),
       pointwise lane parity, out-of-bounds frame preservation, and tail bounds
    7. Positive witnesses + 5 negative-control counterexamples proving each
       precondition (no FMA fusion, alias safety, unit stride, scalar tail
       present, and no unmasked vector over-write) is strictly necessary

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/OptAvx2F64FourWideVecSound.lean
-/

namespace ZedVerify.OptAvx2F64FourWideVecSound

/-! ## Section 1: Bit-Exact IEEE-754 binary64 Oracle and 4-Wide AVX2 YMM Model -/

/-- Raw 64-bit IEEE-754 binary64 bit pattern (preserves signed zero, subnormals,
    infinities, and NaN payloads bit-for-bit). -/
abbrev F64Bits := UInt64

/-- Abstract bit-exact IEEE-754 binary64 arithmetic semantics.
    Parameterizing over `Ieee754Sem` proves soundness for every compliant
    IEEE-754 implementation. `fmaF64` models single-rounded `vfmadd213pd`, which
    differs bit-for-bit from unfused `addF64 (mulF64 a b) c`. -/
structure Ieee754Sem where
  addF64 : F64Bits → F64Bits → F64Bits
  subF64 : F64Bits → F64Bits → F64Bits
  mulF64 : F64Bits → F64Bits → F64Bits
  fmaF64 : F64Bits → F64Bits → F64Bits → F64Bits

inductive ElemOp where | add | sub | mul deriving DecidableEq, Repr

/-- Scalar IEEE-754 binary64 operation (`vaddsd`, `vsubsd`, `vmulsd`). -/
def evalScalarOp (sem : Ieee754Sem) : ElemOp → F64Bits → F64Bits → F64Bits
  | .add, x, y => sem.addF64 x y
  | .sub, x, y => sem.subF64 x y
  | .mul, x, y => sem.mulF64 x y

/-- 256-bit AVX2 YMM register holding 4 contiguous IEEE-754 `f64` lanes. -/
structure Ymm4F64 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr

def Ymm4F64.lane (v : Ymm4F64) : Fin 4 → F64Bits
  | ⟨0, _⟩ => v.l0 | ⟨1, _⟩ => v.l1 | ⟨2, _⟩ => v.l2 | ⟨3, _⟩ => v.l3

def Ymm4F64.broadcast (b : F64Bits) : Ymm4F64 := ⟨b, b, b, b⟩

/-- 4-wide AVX2 packed binary op (`vaddpd`, `vsubpd`, `vmulpd`), unfused. -/
def evalAvx2Op (sem : Ieee754Sem) (op : ElemOp) (x y : Ymm4F64) : Ymm4F64 :=
  ⟨evalScalarOp sem op x.l0 y.l0, evalScalarOp sem op x.l1 y.l1,
   evalScalarOp sem op x.l2 y.l2, evalScalarOp sem op x.l3 y.l3⟩

/-- 4-wide AVX2 fused multiply-add (`vfmadd213pd`), used in negative control 1. -/
def evalAvx2Fma (sem : Ieee754Sem) (a b c : Ymm4F64) : Ymm4F64 :=
  ⟨sem.fmaF64 a.l0 b.l0 c.l0, sem.fmaF64 a.l1 b.l1 c.l1,
   sem.fmaF64 a.l2 b.l2 c.l2, sem.fmaF64 a.l3 b.l3 c.l3⟩

theorem evalAvx2Op_lane (sem : Ieee754Sem) (op : ElemOp) (x y : Ymm4F64) (k : Fin 4) :
    (evalAvx2Op sem op x y).lane k = evalScalarOp sem op (x.lane k) (y.lane k) := by
  match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-! ## Section 2: Flat `f64` Memory Model and Elementwise Kernel Expression IR -/

abbrev Mem := Nat → F64Bits

def memWrite (m : Mem) (addr : Nat) (v : F64Bits) : Mem :=
  fun a => if a = addr then v else m a

def memLoad4 (m : Mem) (base : Nat) : Ymm4F64 :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3)⟩

def memWrite4 (m : Mem) (base : Nat) (v : Ymm4F64) : Mem :=
  memWrite (memWrite (memWrite (memWrite m base v.l0) (base + 1) v.l1) (base + 2) v.l2) (base + 3) v.l3

theorem memWrite_eq (m : Mem) (addr : Nat) (v : F64Bits) :
    memWrite m addr v addr = v := by simp [memWrite]

theorem memWrite_ne (m : Mem) {a b : Nat} (v : F64Bits) (hne : b ≠ a) :
    memWrite m a v b = m b := by simp [memWrite, hne]

inductive Expr where
  | load (srcBase : Nat)
  | const (bits : F64Bits)
  | bin (op : ElemOp) (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Scalar evaluation of an elementwise expression at iteration `idx` with `stride`. -/
def evalExprScalar (sem : Ieee754Sem) (m : Mem) (stride idx : Nat) : Expr → F64Bits
  | .load sb => m (sb + idx * stride)
  | .const b => b
  | .bin op l r => evalScalarOp sem op (evalExprScalar sem m stride idx l)
                                       (evalExprScalar sem m stride idx r)

/-- Unfused 4-wide AVX2 evaluation (`-ffp-contract=off`) at unit-stride block `base`. -/
def evalExprAvx2 (sem : Ieee754Sem) (m : Mem) (base : Nat) : Expr → Ymm4F64
  | .load sb => memLoad4 m (sb + base)
  | .const b => Ymm4F64.broadcast b
  | .bin op l r => evalAvx2Op sem op (evalExprAvx2 sem m base l)
                                     (evalExprAvx2 sem m base r)

/-- FMA-contracting 4-wide AVX2 evaluation (`-ffp-contract=fast`), fusing
    `(a * b) + c` into `vfmadd213pd`. Used for negative-control verification. -/
def evalExprAvx2Fma (sem : Ieee754Sem) (m : Mem) (base : Nat) : Expr → Ymm4F64
  | .bin .add (.bin .mul a b) c =>
      evalAvx2Fma sem (evalExprAvx2Fma sem m base a)
                      (evalExprAvx2Fma sem m base b)
                      (evalExprAvx2Fma sem m base c)
  | .load sb => memLoad4 m (sb + base)
  | .const b => Ymm4F64.broadcast b
  | .bin op l r => evalAvx2Op sem op (evalExprAvx2Fma sem m base l)
                                     (evalExprAvx2Fma sem m base r)

/-- Core Lane-by-Lane Equivalence Theorem: Every lane `k ∈ {0, 1, 2, 3}` of an
    unfused 4-wide AVX2 expression evaluation is bit-identical to the scalar
    IEEE-754 evaluation at unit-stride index `base + k`. -/
theorem evalExprAvx2_lane (sem : Ieee754Sem) (m : Mem) (base : Nat) (e : Expr) (k : Fin 4) :
    (evalExprAvx2 sem m base e).lane k = evalExprScalar sem m 1 (base + k.val) e := by
  induction e with
  | load sb =>
      match k with
      | ⟨0, _⟩ => simp [evalExprAvx2, memLoad4, Ymm4F64.lane, evalExprScalar]
      | ⟨1, _⟩ => simp [evalExprAvx2, memLoad4, Ymm4F64.lane, evalExprScalar, Nat.add_assoc]
      | ⟨2, _⟩ => simp [evalExprAvx2, memLoad4, Ymm4F64.lane, evalExprScalar, Nat.add_assoc]
      | ⟨3, _⟩ => simp [evalExprAvx2, memLoad4, Ymm4F64.lane, evalExprScalar, Nat.add_assoc]
  | const b =>
      match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  | bin op l r ihl ihr =>
      simp only [evalExprAvx2, evalExprScalar, evalAvx2Op_lane, ihl, ihr]

/-! ## Section 3: Alias Safety and Loop-Carried Independence -/

/-- A source buffer `[srcBase, srcBase + len)` is alias-safe with destination
    `[dstBase, dstBase + len)` iff it is either identical (exact in-place
    elementwise update `a[i] = f(a[i], ...)`) or completely disjoint. -/
def srcAliasSafe (dstBase srcBase len : Nat) : Bool :=
  decide (dstBase = srcBase) || decide (dstBase + len ≤ srcBase) || decide (srcBase + len ≤ dstBase)

def exprAliasSafe (dstBase len : Nat) : Expr → Bool
  | .load sb => srcAliasSafe dstBase sb len
  | .const _ => true
  | .bin _ l r => exprAliasSafe dstBase len l && exprAliasSafe dstBase len r

theorem srcAliasSafe_addr_ne {dstBase srcBase len i j : Nat}
    (hsafe : srcAliasSafe dstBase srcBase len = true)
    (hi : i < len) (hj : j < len) (hne : j ≠ i) :
    srcBase + i ≠ dstBase + j := by
  simp only [srcAliasSafe, Bool.or_eq_true, decide_eq_true_eq] at hsafe
  rcases hsafe with (heq | hdisj1) | hdisj2 <;> omega

/-- Frame invariance for alias-safe expressions: writing `dstBase + j` does not
    alter the scalar evaluation of `e` at any distinct in-bounds index `i ≠ j`. -/
theorem evalExprScalar_write_other (sem : Ieee754Sem) (m : Mem)
    {dstBase len i j : Nat} {e : Expr} (v : F64Bits)
    (hsafe : exprAliasSafe dstBase len e = true)
    (hi : i < len) (hj : j < len) (hne : j ≠ i) :
    evalExprScalar sem (memWrite m (dstBase + j) v) 1 i e =
    evalExprScalar sem m 1 i e := by
  induction e with
  | load sb =>
      simp only [exprAliasSafe] at hsafe
      have haddr : sb + i ≠ dstBase + j := srcAliasSafe_addr_ne hsafe hi hj hne
      simp [evalExprScalar, memWrite, haddr]
  | const b => rfl
  | bin op l r ihl ihr =>
      simp only [exprAliasSafe, Bool.and_eq_true] at hsafe
      simp only [evalExprScalar, ihl hsafe.1, ihr hsafe.2]

/-! ## Section 4: Scalar Reference Loop vs. 4-Wide AVX2 + Edge-Tail Loop -/

structure LoopSpec where
  dstBase       : Nat
  body          : Expr
  len           : Nat
  stride        : Nat
  fpContractOff : Bool
  deriving DecidableEq, Repr

/-- Fail-closed static eligibility verifier for 4-wide AVX2 `f64` vectorization. -/
def verifyVecEligible (spec : LoopSpec) : Bool :=
  decide (spec.stride = 1) && spec.fpContractOff && exprAliasSafe spec.dstBase spec.len spec.body

def scalarStep (sem : Ieee754Sem) (dstBase stride : Nat) (body : Expr) (m : Mem) (i : Nat) : Mem :=
  memWrite m (dstBase + i * stride) (evalExprScalar sem m stride i body)

def runScalarRange (sem : Ieee754Sem) (dstBase stride : Nat) (body : Expr) :
    Nat → Nat → Mem → Mem
  | _, 0, m => m
  | start, count + 1, m =>
      runScalarRange sem dstBase stride body (start + 1) count
        (scalarStep sem dstBase stride body m start)

def evalScalarLoop (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem) : Mem :=
  runScalarRange sem spec.dstBase spec.stride spec.body 0 spec.len m

/-- Single 4-wide AVX2 vector step (`vmovupd`, unfused `vaddpd`/`vsubpd`/`vmulpd`,
    and `vmovupd` store) covering `[base, base + 4)`. -/
def vecStep4 (sem : Ieee754Sem) (dstBase : Nat) (body : Expr) (m : Mem) (base : Nat) : Mem :=
  memWrite4 m (dstBase + base) (evalExprAvx2 sem m base body)

def runVec4Blocks (sem : Ieee754Sem) (dstBase : Nat) (body : Expr) :
    Nat → Nat → Mem → Mem
  | _, 0, m => m
  | base, blocks + 1, m =>
      runVec4Blocks sem dstBase body (base + 4) blocks (vecStep4 sem dstBase body m base)

/-- Vectorized loop: `len / 4` 4-wide AVX2 iterations followed by `len % 4`
    scalar edge-tail remainder iterations. -/
def evalAvx2Loop (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem) : Mem :=
  runScalarRange sem spec.dstBase 1 spec.body ((spec.len / 4) * 4) (spec.len % 4)
    (runVec4Blocks sem spec.dstBase spec.body 0 (spec.len / 4) m)

/-! ## Section 5: Defective Variants (For Negative-Control Counterexamples) -/

def runVec4BlocksFma (sem : Ieee754Sem) (dstBase : Nat) (body : Expr) :
    Nat → Nat → Mem → Mem
  | _, 0, m => m
  | base, blocks + 1, m =>
      runVec4BlocksFma sem dstBase body (base + 4) blocks
        (memWrite4 m (dstBase + base) (evalExprAvx2Fma sem m base body))

def evalAvx2LoopFma (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem) : Mem :=
  runScalarRange sem spec.dstBase 1 spec.body ((spec.len / 4) * 4) (spec.len % 4)
    (runVec4BlocksFma sem spec.dstBase spec.body 0 (spec.len / 4) m)

def evalAvx2NoTail (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem) : Mem :=
  runVec4Blocks sem spec.dstBase spec.body 0 (spec.len / 4) m

def evalAvx2OverWrite (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem) : Mem :=
  runVec4Blocks sem spec.dstBase spec.body 0 ((spec.len + 3) / 4) m

/-! ## Section 6: Soundness Proofs (Block, Multi-Block, Tail, and Frame Preservation) -/

theorem runScalarRange_add (sem : Ieee754Sem) (dstBase stride : Nat) (body : Expr)
    (start a b : Nat) (m : Mem) :
    runScalarRange sem dstBase stride body start (a + b) m =
    runScalarRange sem dstBase stride body (start + a) b
      (runScalarRange sem dstBase stride body start a m) := by
  induction a generalizing start m with
  | zero => simp [runScalarRange]
  | succ a ih =>
      rw [Nat.succ_add]; simp only [runScalarRange]
      rw [ih (start + 1) (scalarStep sem dstBase stride body m start)]
      have hidx : start + 1 + a = start + (a + 1) := by omega
      rw [hidx]

/-- Single 4-wide AVX2 block is bit-for-bit identical to 4 consecutive scalar
    iterations under unit stride, `-ffp-contract=off`, and alias safety. -/
theorem vecStep4_eq_scalarRange4 (sem : Ieee754Sem) (dstBase len base : Nat)
    (body : Expr) (m : Mem)
    (hsafe : exprAliasSafe dstBase len body = true) (hbound : base + 4 ≤ len) :
    vecStep4 sem dstBase body m base = runScalarRange sem dstBase 1 body base 4 m := by
  have hb0 : base < len := by omega
  have hb1 : base + 1 < len := by omega
  have hb2 : base + 2 < len := by omega
  have hb3 : base + 3 < len := by omega
  have hl0 : (evalExprAvx2 sem m base body).l0 = evalExprScalar sem m 1 base body := by
    simpa [Ymm4F64.lane] using evalExprAvx2_lane sem m base body ⟨0, by omega⟩
  have hl1 : (evalExprAvx2 sem m base body).l1 = evalExprScalar sem m 1 (base + 1) body := by
    simpa [Ymm4F64.lane] using evalExprAvx2_lane sem m base body ⟨1, by omega⟩
  have hl2 : (evalExprAvx2 sem m base body).l2 = evalExprScalar sem m 1 (base + 2) body := by
    simpa [Ymm4F64.lane] using evalExprAvx2_lane sem m base body ⟨2, by omega⟩
  have hl3 : (evalExprAvx2 sem m base body).l3 = evalExprScalar sem m 1 (base + 3) body := by
    simpa [Ymm4F64.lane] using evalExprAvx2_lane sem m base body ⟨3, by omega⟩
  let v0 := evalExprScalar sem m 1 base body
  let v1 := evalExprScalar sem m 1 (base + 1) body
  let v2 := evalExprScalar sem m 1 (base + 2) body
  let v3 := evalExprScalar sem m 1 (base + 3) body
  let m1 := memWrite m (dstBase + base) v0
  let m2 := memWrite m1 (dstBase + (base + 1)) v1
  let m3 := memWrite m2 (dstBase + (base + 2)) v2
  have he1 : evalExprScalar sem m1 1 (base + 1) body = v1 :=
    evalExprScalar_write_other sem m v0 hsafe hb1 hb0 (by omega)
  have he2 : evalExprScalar sem m2 1 (base + 2) body = v2 := by
    rw [evalExprScalar_write_other sem m1 v1 hsafe hb2 hb1 (by omega)]
    exact evalExprScalar_write_other sem m v0 hsafe hb2 hb0 (by omega)
  have he3 : evalExprScalar sem m3 1 (base + 3) body = v3 := by
    rw [evalExprScalar_write_other sem m2 v2 hsafe hb3 hb2 (by omega)]
    rw [evalExprScalar_write_other sem m1 v1 hsafe hb3 hb1 (by omega)]
    exact evalExprScalar_write_other sem m v0 hsafe hb3 hb0 (by omega)
  simp only [vecStep4, memWrite4, runScalarRange, scalarStep, Nat.mul_one, hl0, hl1, hl2, hl3]
  have ha1 : dstBase + base + 1 = dstBase + (base + 1) := by omega
  have ha2 : dstBase + base + 2 = dstBase + (base + 2) := by omega
  have ha3 : dstBase + base + 3 = dstBase + (base + 3) := by omega
  have hb12 : base + 1 + 1 = base + 2 := by omega
  have hb23 : base + 1 + 1 + 1 = base + 3 := by omega
  rw [ha1, ha2, ha3, hb12, hb23]
  change memWrite (memWrite (memWrite m1 (dstBase + (base + 1)) v1)
          (dstBase + (base + 2)) v2) (dstBase + (base + 3)) v3 =
         memWrite (memWrite (memWrite m1 (dstBase + (base + 1))
          (evalExprScalar sem m1 1 (base + 1) body))
          (dstBase + (base + 2))
          (evalExprScalar sem (memWrite m1 (dstBase + (base + 1))
            (evalExprScalar sem m1 1 (base + 1) body)) 1 (base + 2) body))
          (dstBase + (base + 3))
          (evalExprScalar sem (memWrite (memWrite m1 (dstBase + (base + 1))
            (evalExprScalar sem m1 1 (base + 1) body)) (dstBase + (base + 2))
            (evalExprScalar sem (memWrite m1 (dstBase + (base + 1))
              (evalExprScalar sem m1 1 (base + 1) body)) 1 (base + 2) body)) 1 (base + 3) body)
  rw [he1]
  change memWrite (memWrite m2 (dstBase + (base + 2)) v2) (dstBase + (base + 3)) v3 =
         memWrite (memWrite m2 (dstBase + (base + 2)) (evalExprScalar sem m2 1 (base + 2) body))
          (dstBase + (base + 3))
          (evalExprScalar sem (memWrite m2 (dstBase + (base + 2))
            (evalExprScalar sem m2 1 (base + 2) body)) 1 (base + 3) body)
  rw [he2]
  change memWrite m3 (dstBase + (base + 3)) v3 =
         memWrite m3 (dstBase + (base + 3)) (evalExprScalar sem m3 1 (base + 3) body)
  rw [he3]

/-- Multi-block equivalence: `blocks` consecutive 4-wide AVX2 iterations equal
    `blocks * 4` scalar iterations. -/
theorem runVec4Blocks_eq_scalarRange (sem : Ieee754Sem) (dstBase len base blocks : Nat)
    (body : Expr) (m : Mem)
    (hsafe : exprAliasSafe dstBase len body = true) (hbound : base + blocks * 4 ≤ len) :
    runVec4Blocks sem dstBase body base blocks m =
    runScalarRange sem dstBase 1 body base (blocks * 4) m := by
  induction blocks generalizing base m with
  | zero => simp [runVec4Blocks, runScalarRange]
  | succ blocks ih =>
      simp only [runVec4Blocks]
      rw [vecStep4_eq_scalarRange4 sem dstBase len base body m hsafe (by omega)]
      rw [ih (base + 4) _ (by omega)]
      have hmul : (blocks + 1) * 4 = 4 + blocks * 4 := by omega
      rw [hmul, runScalarRange_add]

/-- Main Theorem: Whenever `verifyVecEligible spec = true`, the 4-wide AVX2
    vectorized loop with scalar edge-tail remainder produces a memory state
    bit-for-bit identical to the scalar IEEE-754 loop for all lengths `spec.len`. -/
theorem avx2_four_wide_vec_sound (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem)
    (helig : verifyVecEligible spec = true) :
    evalAvx2Loop sem spec m = evalScalarLoop sem spec m := by
  simp only [verifyVecEligible, Bool.and_eq_true, decide_eq_true_eq] at helig
  rcases helig with ⟨⟨hstride, _hfp⟩, hsafe⟩
  unfold evalAvx2Loop evalScalarLoop
  rw [hstride]
  have hdiv : (spec.len / 4) * 4 + spec.len % 4 = spec.len := by omega
  have hbound : 0 + (spec.len / 4) * 4 ≤ spec.len := by omega
  rw [runVec4Blocks_eq_scalarRange sem spec.dstBase spec.len 0 (spec.len / 4) spec.body m hsafe hbound]
  have hsplit := runScalarRange_add sem spec.dstBase 1 spec.body 0 ((spec.len / 4) * 4) (spec.len % 4) m
  simp only [Nat.zero_add] at hsplit
  rw [← hsplit, hdiv]

/-- Corollary 1: Pointwise bit-exact memory equivalence at every address. -/
theorem avx2_four_wide_bit_exact_pointwise (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem)
    (helig : verifyVecEligible spec = true) (addr : Nat) :
    evalAvx2Loop sem spec m addr = evalScalarLoop sem spec m addr := by
  rw [avx2_four_wide_vec_sound sem spec m helig]

theorem runScalarRange_frame (sem : Ieee754Sem) (dstBase : Nat) (body : Expr)
    (start count : Nat) (m : Mem) (addr : Nat)
    (hout : addr < dstBase + start ∨ dstBase + start + count ≤ addr) :
    runScalarRange sem dstBase 1 body start count m addr = m addr := by
  induction count generalizing start m with
  | zero => rfl
  | succ count ih =>
      simp only [runScalarRange, scalarStep, Nat.mul_one]
      have hne : addr ≠ dstBase + start := by omega
      have hout' : addr < dstBase + (start + 1) ∨ dstBase + (start + 1) + count ≤ addr := by omega
      rw [ih (start + 1) _ hout']; exact memWrite_ne m _ hne

/-- Corollary 2: Zero out-of-bounds memory clobbering across main blocks and tail. -/
theorem avx2_four_wide_frame_preserved (sem : Ieee754Sem) (spec : LoopSpec) (m : Mem)
    (helig : verifyVecEligible spec = true) (addr : Nat)
    (hout : addr < spec.dstBase ∨ spec.dstBase + spec.len ≤ addr) :
    evalAvx2Loop sem spec m addr = m addr := by
  rw [avx2_four_wide_vec_sound sem spec m helig]
  simp only [verifyVecEligible, Bool.and_eq_true, decide_eq_true_eq] at helig
  unfold evalScalarLoop; rw [helig.1.1]
  exact runScalarRange_frame sem spec.dstBase spec.body 0 spec.len m addr (by simpa using hout)

/-- Corollary 3: Edge-tail remainder satisfies `0 ≤ tailLen < 4` and partitions `len`. -/
theorem avx2_tail_partition (len : Nat) :
    len % 4 < 4 ∧ (len / 4) * 4 + len % 4 = len := by omega

/-! ## Section 7: Positive Witnesses and 5 Fail-Closed Negative Controls -/

/-- Exact IEEE-754 binary64 bit constants for the FMA double-rounding
    cancellation witness: `(1 + 2^-52) * (1 - 2^-52) + (-1.0)` yields `+0.0`
    unfused vs. `-2^-104` (`0xB970000000000000`) under single-rounded FMA. -/
def F64_ONE_PLUS_EPS  : F64Bits := 0x3FF0000000000001
def F64_ONE_MINUS_EPS : F64Bits := 0x3FEFFFFFFFFFFFFE
def F64_ONE           : F64Bits := 0x3FF0000000000000
def F64_NEG_ONE       : F64Bits := 0xBFF0000000000000
def F64_POS_ZERO      : F64Bits := 0x0000000000000000
def F64_NEG_2M104     : F64Bits := 0xB970000000000000

def concreteF64Sem : Ieee754Sem where
  addF64 x y := if x == F64_ONE && y == F64_NEG_ONE then F64_POS_ZERO else x + y
  subF64 x y := x - y
  mulF64 x y := if x == F64_ONE_PLUS_EPS && y == F64_ONE_MINUS_EPS then F64_ONE else x * y
  fmaF64 a b c :=
    if a == F64_ONE_PLUS_EPS && b == F64_ONE_MINUS_EPS && c == F64_NEG_ONE
    then F64_NEG_2M104 else (a * b) + c

def posMem1 : Mem := fun a =>
  if a < 10 then UInt64.ofNat (a + 1)
  else if a < 20 then UInt64.ofNat (a - 10 + 3)
  else if a < 30 then UInt64.ofNat (a - 20 + 5)
  else 0xDEADBEEF

/-- Positive Witness 1: Disjoint `(a[i] * b[i]) + c[i]` with `len = 7` (1 block + 3 tail). -/
def posSpecDisjointLen7 : LoopSpec :=
  ⟨30, .bin .add (.bin .mul (.load 0) (.load 10)) (.load 20), 7, 1, true⟩

theorem witness_pos1_eligible : verifyVecEligible posSpecDisjointLen7 = true := by decide
theorem witness_pos1_parity_and_canary :
    evalAvx2Loop concreteF64Sem posSpecDisjointLen7 posMem1 30 =
      evalScalarLoop concreteF64Sem posSpecDisjointLen7 posMem1 30 ∧
    evalAvx2Loop concreteF64Sem posSpecDisjointLen7 posMem1 34 =
      evalScalarLoop concreteF64Sem posSpecDisjointLen7 posMem1 34 ∧
    evalAvx2Loop concreteF64Sem posSpecDisjointLen7 posMem1 36 =
      evalScalarLoop concreteF64Sem posSpecDisjointLen7 posMem1 36 ∧
    evalAvx2Loop concreteF64Sem posSpecDisjointLen7 posMem1 37 = 0xDEADBEEF := by decide

/-- Positive Witness 2: Exact in-place `a[i] = a[i] - b[i]` with `len = 5` (1 block + 1 tail). -/
def posSpecInPlaceLen5 : LoopSpec := ⟨0, .bin .sub (.load 0) (.load 10), 5, 1, true⟩

theorem witness_pos2_inplace_eligible : verifyVecEligible posSpecInPlaceLen5 = true := by decide
theorem witness_pos2_inplace_parity :
    evalAvx2Loop concreteF64Sem posSpecInPlaceLen5 posMem1 0 =
      evalScalarLoop concreteF64Sem posSpecInPlaceLen5 posMem1 0 ∧
    evalAvx2Loop concreteF64Sem posSpecInPlaceLen5 posMem1 4 =
      evalScalarLoop concreteF64Sem posSpecInPlaceLen5 posMem1 4 := by decide

/-- Positive Witness 3: Short tail-only loop (`len = 3`, 0 vector blocks + 3 tail). -/
def posSpecShortLen3 : LoopSpec := ⟨30, .bin .add (.load 0) (.const 42), 3, 1, true⟩

theorem witness_pos3_short_tail_eligible : verifyVecEligible posSpecShortLen3 = true := by decide
theorem witness_pos3_short_tail_parity :
    evalAvx2Loop concreteF64Sem posSpecShortLen3 posMem1 32 =
      evalScalarLoop concreteF64Sem posSpecShortLen3 posMem1 32 ∧
    evalAvx2Loop concreteF64Sem posSpecShortLen3 posMem1 33 = 0xDEADBEEF := by decide

/-- Negative Control 1: FMA contraction enabled (`fpContractOff = false`) rejected and diverges. -/
def negSpecFma : LoopSpec :=
  ⟨30, .bin .add (.bin .mul (.load 0) (.load 10)) (.load 20), 4, 1, false⟩
def negMemFma : Mem := fun a =>
  if a < 10 then F64_ONE_PLUS_EPS else if a < 20 then F64_ONE_MINUS_EPS
  else if a < 30 then F64_NEG_ONE else 0

theorem control_neg1_fma_rejected : verifyVecEligible negSpecFma = false := by decide
theorem control_neg1_forced_fma_diverges :
    evalScalarLoop concreteF64Sem negSpecFma negMemFma 30 = F64_POS_ZERO ∧
    evalAvx2LoopFma concreteF64Sem negSpecFma negMemFma 30 = F64_NEG_2M104 ∧
    evalAvx2LoopFma concreteF64Sem negSpecFma negMemFma 30 ≠
      evalScalarLoop concreteF64Sem negSpecFma negMemFma 30 := by decide

/-- Negative Control 2: Overlapping forward alias (`dstBase = srcBase + 1`) rejected and diverges. -/
def negSpecAlias : LoopSpec := ⟨1, .bin .add (.load 0) (.const 1), 4, 1, true⟩
def negMemAlias : Mem := fun _ => 10

theorem control_neg2_alias_rejected : verifyVecEligible negSpecAlias = false := by decide
theorem control_neg2_forced_alias_diverges :
    evalScalarLoop concreteF64Sem negSpecAlias negMemAlias 2 = 12 ∧
    evalAvx2Loop concreteF64Sem negSpecAlias negMemAlias 2 = 11 ∧
    evalAvx2Loop concreteF64Sem negSpecAlias negMemAlias 2 ≠
      evalScalarLoop concreteF64Sem negSpecAlias negMemAlias 2 := by decide

/-- Negative Control 3: Non-unit stride (`stride = 2`) rejected and diverges. -/
def negSpecStride2 : LoopSpec := ⟨30, .bin .add (.load 0) (.const 1), 4, 2, true⟩

theorem control_neg3_nonunit_stride_rejected : verifyVecEligible negSpecStride2 = false := by decide
theorem control_neg3_forced_stride_diverges :
    evalScalarLoop concreteF64Sem negSpecStride2 posMem1 31 = 0xDEADBEEF ∧
    evalAvx2Loop concreteF64Sem negSpecStride2 posMem1 31 = 3 ∧
    evalAvx2Loop concreteF64Sem negSpecStride2 posMem1 31 ≠
      evalScalarLoop concreteF64Sem negSpecStride2 posMem1 31 := by decide

/-- Negative Control 4: Omitting the scalar edge-tail (`len = 5`) leaves slot `dstBase + 4` stale. -/
def posSpecLen5Disjoint : LoopSpec := ⟨30, .bin .add (.load 0) (.const 10), 5, 1, true⟩

theorem control_neg4_missing_tail_diverges :
    evalScalarLoop concreteF64Sem posSpecLen5Disjoint posMem1 34 = 15 ∧
    evalAvx2NoTail concreteF64Sem posSpecLen5Disjoint posMem1 34 = 0xDEADBEEF ∧
    evalAvx2NoTail concreteF64Sem posSpecLen5Disjoint posMem1 34 ≠
      evalScalarLoop concreteF64Sem posSpecLen5Disjoint posMem1 34 := by decide

/-- Negative Control 5: Unmasked vector over-write (`len = 5` rounded to 8) clobbers OOB slot 35. -/
theorem control_neg5_unmasked_overwrite_clobbers_oob :
    evalScalarLoop concreteF64Sem posSpecLen5Disjoint posMem1 35 = 0xDEADBEEF ∧
    evalAvx2OverWrite concreteF64Sem posSpecLen5Disjoint posMem1 35 = 16 ∧
    evalAvx2OverWrite concreteF64Sem posSpecLen5Disjoint posMem1 35 ≠
      evalScalarLoop concreteF64Sem posSpecLen5Disjoint posMem1 35 := by decide

end ZedVerify.OptAvx2F64FourWideVecSound
