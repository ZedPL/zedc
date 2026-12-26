/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptAvx2I32EightWideVecSound.lean

  8-Wide AVX2 i32 Lane Vectorization Soundness for Range-Proven Integer Loops:
  Proves bit-exact equivalence between sequential scalar integer loops and
  8-wide AVX2 YMM256 (8 × i32) vectorized loops with scalar tail-loop cleanup,
  plus zero out-of-bounds memory accesses and zero silent i32 overflow:
    1. Signed 32-bit two's-complement model (`fitsI32`, `wrapI32`, `encodeI32`,
       `decodeI32`) with exact encode/decode round-trip and arithmetic homomorphisms
    2. Interval abstract domain (`Interval`) with sound transfer functions for
       `add`, `sub`, `mul` (full 4-corner non-linear bounds), `minOp`, `maxOp`
    3. Bounded flat memory with explicit bounds-checked scalar and 8-wide AVX2
       (`vload8`, `vstore8`, `vmap2_8`) operations returning `Option` (OOB = `none`)
    4. Exact equivalence of 8-wide AVX2 main loop + scalar tail cleanup to
       sequential scalar execution for arbitrary trip counts `n : Nat`, with
       zero OOB faults and exact preservation of untouched memory addresses
    5. Lifting bit-exact `UInt32` lanes to exact mathematical `Int` semantics
       under static range proof (`rangeSafe`)
    6. Concrete positive witnesses (`n = 5, 13`) and 5 negative-control
       counterexample theorems proving every precondition is necessary.

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/OptAvx2I32EightWideVecSound.lean
-/

namespace ZedVerify.OptAvx2I32EightWideVecSound

/-! ## Section 1: Signed 32-bit Bounds, Two's-Complement Encoding & Homomorphisms -/

def I32_MIN : Int := -2147483648
def I32_MAX : Int :=  2147483647
def I32_MOD : Int :=  4294967296

def fitsI32 (v : Int) : Prop := I32_MIN ≤ v ∧ v ≤ I32_MAX

def wrapI32 (v : Int) : Int := ((v - I32_MIN) % I32_MOD) + I32_MIN

theorem wrapI32_eq_self {v : Int} (h : fitsI32 v) : wrapI32 v = v := by
  unfold wrapI32 fitsI32 I32_MIN I32_MAX I32_MOD at *
  have h1 : 0 ≤ v - (-2147483648) := by omega
  have h2 : v - (-2147483648) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt h1 h2]; omega

/-- Canonical 32-bit two's-complement bit pattern of an integer. -/
def encodeI32 (v : Int) : UInt32 :=
  UInt32.ofNat (Int.toNat (v % I32_MOD))

/-- Signed 32-bit interpretation of a 32-bit two's-complement lane word. -/
def decodeI32 (bits : UInt32) : Int :=
  if bits.toNat < 2147483648 then (bits.toNat : Int) else (bits.toNat : Int) - I32_MOD

private theorem emod_i32_nonneg (v : Int) : 0 ≤ v % I32_MOD :=
  Int.emod_nonneg v (by unfold I32_MOD; omega)

private theorem emod_i32_lt (v : Int) : v % I32_MOD < I32_MOD :=
  Int.emod_lt_of_pos v (by unfold I32_MOD; omega)

theorem encodeI32_toNat (v : Int) :
    (encodeI32 v).toNat = Int.toNat (v % I32_MOD) := by
  unfold encodeI32
  have h1 : 0 ≤ v % I32_MOD := emod_i32_nonneg v
  have h2 : v % I32_MOD < I32_MOD := emod_i32_lt v
  unfold I32_MOD at h1 h2 ⊢
  have hlt : Int.toNat (v % 4294967296) < 4294967296 := by omega
  simp [Nat.mod_eq_of_lt hlt]

theorem decodeI32_encodeI32 {v : Int} (h : fitsI32 v) :
    decodeI32 (encodeI32 v) = v := by
  unfold decodeI32
  rw [encodeI32_toNat]
  unfold fitsI32 I32_MIN I32_MAX I32_MOD at *
  by_cases hv : 0 ≤ v
  · have hmod : v % 4294967296 = v := Int.emod_eq_of_lt hv (by omega)
    rw [hmod]
    have hlt : Int.toNat v < 2147483648 := by omega
    simp [hlt]; omega
  · have hmod : v % 4294967296 = v + 4294967296 := by omega
    rw [hmod]
    have hge : ¬ (Int.toNat (v + 4294967296) < 2147483648) := by omega
    simp [hge]; omega

private theorem uint32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      congr
      exact BitVec.eq_of_toNat_eq h

theorem encodeI32_add (x y : Int) :
    encodeI32 x + encodeI32 y = encodeI32 (x + y) := by
  apply uint32_eq_of_toNat_eq
  rw [UInt32.toNat_add, encodeI32_toNat, encodeI32_toNat, encodeI32_toNat]
  have hx0 := emod_i32_nonneg x
  have hy0 := emod_i32_nonneg y
  have hsum : (Int.toNat (x % I32_MOD) + Int.toNat (y % I32_MOD)) % 4294967296 =
      Int.toNat (((x % I32_MOD) + (y % I32_MOD)) % I32_MOD) := by
    unfold I32_MOD at *; omega
  rw [hsum]
  congr 1
  exact (Int.add_emod x y I32_MOD).symm

theorem encodeI32_sub (x y : Int) :
    encodeI32 x - encodeI32 y = encodeI32 (x - y) := by
  apply uint32_eq_of_toNat_eq
  rw [UInt32.toNat_sub, encodeI32_toNat, encodeI32_toNat, encodeI32_toNat]
  have hx0 := emod_i32_nonneg x
  have hx1 := emod_i32_lt x
  have hy0 := emod_i32_nonneg y
  have hy1 := emod_i32_lt y
  have hsub : (2 ^ 32 - Int.toNat (y % I32_MOD) + Int.toNat (x % I32_MOD)) % 2 ^ 32 =
      Int.toNat (((x % I32_MOD) - (y % I32_MOD)) % I32_MOD) := by
    unfold I32_MOD at *; omega
  rw [hsub]
  congr 1
  exact (Int.sub_emod x y I32_MOD).symm

theorem encodeI32_mul (x y : Int) :
    encodeI32 x * encodeI32 y = encodeI32 (x * y) := by
  apply uint32_eq_of_toNat_eq
  rw [UInt32.toNat_mul, encodeI32_toNat, encodeI32_toNat, encodeI32_toNat]
  have hx0 := emod_i32_nonneg x
  have hy0 := emod_i32_nonneg y
  have hcast : ((Int.toNat (x % I32_MOD) * Int.toNat (y % I32_MOD) % 4294967296 : Nat) : Int) =
      ((x % I32_MOD) * (y % I32_MOD)) % I32_MOD := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0]
    rfl
  have hmul : ((x % I32_MOD) * (y % I32_MOD)) % I32_MOD = (x * y) % I32_MOD :=
    (Int.mul_emod x y I32_MOD).symm
  have hfinal : ((Int.toNat (x % I32_MOD) * Int.toNat (y % I32_MOD) % 4294967296 : Nat) : Int) =
      (x * y) % I32_MOD := hcast.trans hmul
  omega

/-! ## Section 2: Interval Abstract Domain & AVX2 i32 Lane Operations -/

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.contains (iv : Interval) (v : Int) : Prop := iv.lo ≤ v ∧ v ≤ iv.hi

def Interval.inI32 (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi) && decide (I32_MIN ≤ iv.lo) && decide (iv.hi ≤ I32_MAX)

theorem Interval.inI32_sound {iv : Interval} {v : Int}
    (hfit : iv.inI32 = true) (hmem : iv.contains v) : fitsI32 v := by
  simp only [Interval.inI32, Bool.and_eq_true, decide_eq_true_eq] at hfit
  unfold Interval.contains at hmem
  unfold fitsI32
  omega

def Interval.add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Interval.sub (a b : Interval) : Interval := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Interval.minIv (a b : Interval) : Interval := ⟨min a.lo b.lo, min a.hi b.hi⟩
def Interval.maxIv (a b : Interval) : Interval := ⟨max a.lo b.lo, max a.hi b.hi⟩
def Interval.mul (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

private theorem mul_between_right {lo hi x c : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (lo * c) (hi * c) ≤ x * c ∧ x * c ≤ max (lo * c) (hi * c) := by
  by_cases hc : 0 ≤ c
  · have h1 := Int.mul_le_mul_of_nonneg_right hlo hc
    have h2 := Int.mul_le_mul_of_nonneg_right hhi hc; omega
  · have hc' : c ≤ 0 := by omega
    have h1 := Int.mul_le_mul_of_nonpos_right hlo hc'
    have h2 := Int.mul_le_mul_of_nonpos_right hhi hc'; omega

private theorem mul_between_left {c lo hi y : Int} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    min (c * lo) (c * hi) ≤ c * y ∧ c * y ≤ max (c * lo) (c * hi) := by
  have h := mul_between_right (c := c) hlo hhi
  rw [Int.mul_comm lo c, Int.mul_comm hi c, Int.mul_comm y c] at h; exact h

theorem Interval.mul_sound {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.mul b).contains (x * y) := by
  simp only [Interval.mul, Interval.contains] at *
  have hxy := mul_between_right hx.1 hx.2 (c := y)
  have hlo := mul_between_left hy.1 hy.2 (c := a.lo)
  have hhi := mul_between_left hy.1 hy.2 (c := a.hi)
  omega

/-- Supported AVX2 8-wide signed 32-bit lane operations (`vpaddd`, `vpsubd`, `vpmulld`, `vpminsd`, `vpmaxsd`). -/
inductive LaneOp where
  | add
  | sub
  | mul
  | minOp
  | maxOp
  deriving DecidableEq, Repr

/-- Exact mathematical integer semantics of a lane operation. -/
def evalIntOp : LaneOp → Int → Int → Int
  | .add,   x, y => x + y
  | .sub,   x, y => x - y
  | .mul,   x, y => x * y
  | .minOp, x, y => min x y
  | .maxOp, x, y => max x y

/-- Hardware AVX2 32-bit lane semantics (`vpaddd`, `vpsubd`, `vpmulld`, `vpminsd`, `vpmaxsd`). -/
def evalI32BitsOp : LaneOp → UInt32 → UInt32 → UInt32
  | .add,   a, b => a + b
  | .sub,   a, b => a - b
  | .mul,   a, b => a * b
  | .minOp, a, b => if decodeI32 a ≤ decodeI32 b then a else b
  | .maxOp, a, b => if decodeI32 a ≤ decodeI32 b then b else a

/-- Abstract interval transfer function for a lane operation. -/
def evalIntervalOp : LaneOp → Interval → Interval → Interval
  | .add,   ia, ib => ia.add ib
  | .sub,   ia, ib => ia.sub ib
  | .mul,   ia, ib => ia.mul ib
  | .minOp, ia, ib => ia.minIv ib
  | .maxOp, ia, ib => ia.maxIv ib

theorem evalIntervalOp_sound (op : LaneOp) {ia ib : Interval} {x y : Int}
    (hx : ia.contains x) (hy : ib.contains y) :
    (evalIntervalOp op ia ib).contains (evalIntOp op x y) := by
  cases op with
  | add   => simp only [evalIntervalOp, evalIntOp, Interval.add, Interval.contains] at *; omega
  | sub   => simp only [evalIntervalOp, evalIntOp, Interval.sub, Interval.contains] at *; omega
  | mul   => exact Interval.mul_sound hx hy
  | minOp => simp only [evalIntervalOp, evalIntOp, Interval.minIv, Interval.contains] at *; omega
  | maxOp => simp only [evalIntervalOp, evalIntOp, Interval.maxIv, Interval.contains] at *; omega

/-- Static range-safety gate certifying both inputs and output fit in signed 32-bit `i32`. -/
def rangeSafe (op : LaneOp) (ia ib : Interval) : Bool :=
  ia.inI32 && ib.inI32 && (evalIntervalOp op ia ib).inI32

/-- Key lane-level bit-exactness theorem: under `rangeSafe`, AVX2 `i32` lane execution
    produces the exact two's-complement encoding of the mathematical `Int` result
    and decodes back to the exact `Int` result with zero wrap-around. -/
theorem lane_op_bit_exact (op : LaneOp) {ia ib : Interval} {x y : Int}
    (hrange : rangeSafe op ia ib = true) (hx : ia.contains x) (hy : ib.contains y) :
    evalI32BitsOp op (encodeI32 x) (encodeI32 y) = encodeI32 (evalIntOp op x y) ∧
    decodeI32 (evalI32BitsOp op (encodeI32 x) (encodeI32 y)) = evalIntOp op x y := by
  simp only [rangeSafe, Bool.and_eq_true] at hrange
  rcases hrange with ⟨⟨haFit, hbFit⟩, hresFit⟩
  have hfx : fitsI32 x := Interval.inI32_sound haFit hx
  have hfy : fitsI32 y := Interval.inI32_sound hbFit hy
  have hfr : fitsI32 (evalIntOp op x y) :=
    Interval.inI32_sound hresFit (evalIntervalOp_sound op hx hy)
  have hbits : evalI32BitsOp op (encodeI32 x) (encodeI32 y) = encodeI32 (evalIntOp op x y) := by
    cases op with
    | add   => exact encodeI32_add x y
    | sub   => exact encodeI32_sub x y
    | mul   => exact encodeI32_mul x y
    | minOp =>
      simp only [evalI32BitsOp, evalIntOp, decodeI32_encodeI32 hfx, decodeI32_encodeI32 hfy]
      split
      · rename_i hle; rw [Int.min_eq_left hle]
      · rename_i hgt; rw [Int.min_eq_right (by omega)]
    | maxOp =>
      simp only [evalI32BitsOp, evalIntOp, decodeI32_encodeI32 hfx, decodeI32_encodeI32 hfy]
      split
      · rename_i hle; rw [Int.max_eq_right hle]
      · rename_i hgt; rw [Int.max_eq_left (by omega)]
  exact ⟨hbits, by rw [hbits]; exact decodeI32_encodeI32 hfr⟩

/-! ## Section 3: Bounded Flat Memory & 8-Wide AVX2 YMM256 Vector Operations -/

abbrev FlatMem (α : Type) := Nat → α

def memWrite {α : Type} (m : FlatMem α) (addr : Nat) (v : α) : FlatMem α :=
  fun a => if a == addr then v else m a

theorem memWrite_self {α : Type} (m : FlatMem α) (addr : Nat) (v : α) :
    memWrite m addr v addr = v := by simp [memWrite]

theorem memWrite_other {α : Type} (m : FlatMem α) (addr a : Nat) (v : α) (h : a ≠ addr) :
    memWrite m addr v a = m a := by
  have hne : (a == addr) = false := beq_eq_false_iff_ne.mpr h
  simp [memWrite, hne]

/-- 256-bit AVX2 YMM register holding 8 × 32-bit lanes (`8 × i32`). -/
structure Vec8 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  l4 : α
  l5 : α
  l6 : α
  l7 : α
  deriving DecidableEq, Repr

def vload8 {α : Type} (m : FlatMem α) (base : Nat) : Vec8 α :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3),
   m (base + 4), m (base + 5), m (base + 6), m (base + 7)⟩

def vstore8 {α : Type} (m : FlatMem α) (base : Nat) (v : Vec8 α) : FlatMem α :=
  let m1 := memWrite m base v.l0
  let m2 := memWrite m1 (base + 1) v.l1
  let m3 := memWrite m2 (base + 2) v.l2
  let m4 := memWrite m3 (base + 3) v.l3
  let m5 := memWrite m4 (base + 4) v.l4
  let m6 := memWrite m5 (base + 5) v.l5
  let m7 := memWrite m6 (base + 6) v.l6
  memWrite m7 (base + 7) v.l7

def vmap2_8 {α : Type} (op : α → α → α) (a b : Vec8 α) : Vec8 α :=
  ⟨op a.l0 b.l0, op a.l1 b.l1, op a.l2 b.l2, op a.l3 b.l3,
   op a.l4 b.l4, op a.l5 b.l5, op a.l6 b.l6, op a.l7 b.l7⟩

/-- Bounds-checked scalar read (returns `none` on out-of-bounds access). -/
def checkedRead {α : Type} (m : FlatMem α) (base len addr : Nat) : Option α :=
  if base ≤ addr ∧ addr < base + len then some (m addr) else none

/-- Bounds-checked scalar write (returns `none` on out-of-bounds access). -/
def checkedWrite {α : Type} (m : FlatMem α) (base len addr : Nat) (v : α) : Option (FlatMem α) :=
  if base ≤ addr ∧ addr < base + len then some (memWrite m addr v) else none

/-- Bounds-checked 8-wide AVX2 load (`vmovdqu`): requires all 8 lanes in `[base, base + len)`. -/
def checkedVLoad8 {α : Type} (m : FlatMem α) (base len addr : Nat) : Option (Vec8 α) :=
  if base ≤ addr ∧ addr + 8 ≤ base + len then some (vload8 m addr) else none

/-- Bounds-checked 8-wide AVX2 store (`vmovdqu`): requires all 8 lanes in `[base, base + len)`. -/
def checkedVStore8 {α : Type} (m : FlatMem α) (base len addr : Nat) (v : Vec8 α) :
    Option (FlatMem α) :=
  if base ≤ addr ∧ addr + 8 ≤ base + len then some (vstore8 m addr v) else none

/-! ## Section 4: Loop Configuration, Disjointness/In-Place, and Execution Models -/

structure LoopCfg where
  srcABase : Nat
  srcALen  : Nat
  srcBBase : Nat
  srcBLen  : Nat
  dstBase  : Nat
  dstLen   : Nat
  n        : Nat
  op       : LaneOp
  deriving DecidableEq, Repr

/-- Half-open address ranges `[b1, b1 + l1)` and `[b2, b2 + l2)` are disjoint. -/
def DisjointRange (b1 l1 b2 l2 : Nat) : Prop :=
  b1 + l1 ≤ b2 ∨ b2 + l2 ≤ b1

/-- No loop-carried partial overlap: either exact in-place (`dst = src`) or disjoint over `n` lanes. -/
def NoCarriedOverlap (dstBase srcBase n : Nat) : Prop :=
  dstBase = srcBase ∨ DisjointRange dstBase n srcBase n

/-- All three buffers cover the full trip count `n`. -/
def BoundsSafe (cfg : LoopCfg) : Prop :=
  cfg.n ≤ cfg.srcALen ∧ cfg.n ≤ cfg.srcBLen ∧ cfg.n ≤ cfg.dstLen

/-- Full memory safety precondition for 8-wide AVX2 vectorization. -/
def MemSafe (cfg : LoopCfg) : Prop :=
  BoundsSafe cfg ∧
  NoCarriedOverlap cfg.dstBase cfg.srcABase cfg.n ∧
  NoCarriedOverlap cfg.dstBase cfg.srcBBase cfg.n

/-- Single bounds-checked scalar step at lane index `idx`. -/
def scalarStep (cfg : LoopCfg) (m : FlatMem UInt32) (idx : Nat) : Option (FlatMem UInt32) := do
  let a ← checkedRead m cfg.srcABase cfg.srcALen (cfg.srcABase + idx)
  let b ← checkedRead m cfg.srcBBase cfg.srcBLen (cfg.srcBBase + idx)
  checkedWrite m cfg.dstBase cfg.dstLen (cfg.dstBase + idx) (evalI32BitsOp cfg.op a b)

/-- Sequential scalar loop over `[start, start + count)`. -/
def runScalarRange (cfg : LoopCfg) (m : FlatMem UInt32) : Nat → Nat → Option (FlatMem UInt32)
  | _, 0 => some m
  | start, k + 1 => do
    let m' ← scalarStep cfg m start
    runScalarRange cfg m' (start + 1) k

/-- Full sequential scalar bit-level reference loop over `[0, cfg.n)`. -/
def runScalarBitsLoop (cfg : LoopCfg) (m : FlatMem UInt32) : Option (FlatMem UInt32) :=
  runScalarRange cfg m 0 cfg.n

/-- Single bounds-checked 8-wide AVX2 step at lane offset `idx` (`[idx, idx + 8)`). -/
def avx2Step8 (cfg : LoopCfg) (m : FlatMem UInt32) (idx : Nat) : Option (FlatMem UInt32) := do
  let va ← checkedVLoad8 m cfg.srcABase cfg.srcALen (cfg.srcABase + idx)
  let vb ← checkedVLoad8 m cfg.srcBBase cfg.srcBLen (cfg.srcBBase + idx)
  let vr := vmap2_8 (evalI32BitsOp cfg.op) va vb
  checkedVStore8 m cfg.dstBase cfg.dstLen (cfg.dstBase + idx) vr

/-- 8-wide AVX2 main loop executing `chunks` vector iterations starting at lane `start`. -/
def runAvx2Main (cfg : LoopCfg) (m : FlatMem UInt32) : Nat → Nat → Option (FlatMem UInt32)
  | _, 0 => some m
  | start, chunks + 1 => do
    let m' ← avx2Step8 cfg m start
    runAvx2Main cfg m' (start + 8) chunks

/-- Complete 8-wide AVX2 vectorized loop (`n / 8` chunks) + scalar tail cleanup (`n % 8` lanes). -/
def runAvx2WithTail (cfg : LoopCfg) (m : FlatMem UInt32) : Option (FlatMem UInt32) := do
  let chunks := cfg.n / 8
  let vecEnd := chunks * 8
  let tailLen := cfg.n % 8
  let mVec ← runAvx2Main cfg m 0 chunks
  runScalarRange cfg mVec vecEnd tailLen

/-! ## Section 5: Core Soundness Theorems — Bit-Exact Equivalence & Zero OOB -/

private theorem noCarriedOverlap_read_stable {α : Type}
    (dstBase srcBase n : Nat) (hNo : NoCarriedOverlap dstBase srcBase n)
    (m : FlatMem α) (i j : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j) (v : α) :
    memWrite m (dstBase + i) v (srcBase + j) = m (srcBase + j) := by
  apply memWrite_other
  rcases hNo with hEq | hDisj
  · subst hEq; omega
  · cases hDisj <;> omega

private theorem scalarStep_in_bounds (cfg : LoopCfg) (m : FlatMem UInt32) {idx : Nat}
    (hB : BoundsSafe cfg) (hi : idx < cfg.n) :
    scalarStep cfg m idx =
      some (memWrite m (cfg.dstBase + idx)
        (evalI32BitsOp cfg.op (m (cfg.srcABase + idx)) (m (cfg.srcBBase + idx)))) := by
  rcases hB with ⟨hA, hB', hD⟩
  unfold scalarStep checkedRead checkedWrite
  have ha : cfg.srcABase ≤ cfg.srcABase + idx ∧ cfg.srcABase + idx < cfg.srcABase + cfg.srcALen := by omega
  have hb : cfg.srcBBase ≤ cfg.srcBBase + idx ∧ cfg.srcBBase + idx < cfg.srcBBase + cfg.srcBLen := by omega
  have hd : cfg.dstBase ≤ cfg.dstBase + idx ∧ cfg.dstBase + idx < cfg.dstBase + cfg.dstLen := by omega
  simp [ha, hb, hd]

/-- Concatenation lemma for `runScalarRange`: splitting `[start, start + k1 + k2)` into two halves. -/
theorem runScalarRange_add (cfg : LoopCfg) (m : FlatMem UInt32) (start k1 k2 : Nat) :
    runScalarRange cfg m start (k1 + k2) =
      (runScalarRange cfg m start k1 >>= fun m1 => runScalarRange cfg m1 (start + k1) k2) := by
  induction k1 generalizing m start with
  | zero => simp [runScalarRange]
  | succ k1 ih =>
    have hEq : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hEq]
    simp only [runScalarRange, bind, Option.bind]
    cases hstep : scalarStep cfg m start with
    | none => rfl
    | some m' =>
      have hsub := ih m' (start + 1)
      have hadd : start + 1 + k1 = start + (k1 + 1) := by omega
      rw [hadd] at hsub
      exact hsub

/-- Closed-form point evaluation of `runScalarRange`: guarantees zero OOB (`some m'`) and
    exact value at every address `a : Nat` (updated inside `[dstBase + start, dstBase + start + k)`,
    preserved everywhere outside). -/
theorem runScalarRange_spec (cfg : LoopCfg) (m : FlatMem UInt32) (start k : Nat)
    (hSafe : MemSafe cfg) (hEnd : start + k ≤ cfg.n) :
    ∃ m', runScalarRange cfg m start k = some m' ∧
      (∀ i, i < k →
        m' (cfg.dstBase + (start + i)) =
          evalI32BitsOp cfg.op (m (cfg.srcABase + (start + i))) (m (cfg.srcBBase + (start + i)))) ∧
      (∀ a, (a < cfg.dstBase + start ∨ cfg.dstBase + start + k ≤ a) → m' a = m a) := by
  induction k generalizing m start with
  | zero =>
    refine ⟨m, rfl, ?_, ?_⟩
    · intro i hi; omega
    · intro a _; rfl
  | succ k ih =>
    rcases hSafe with ⟨hB, hNoA, hNoB⟩
    have hstep := scalarStep_in_bounds cfg m hB (idx := start) (by omega)
    let m1 := memWrite m (cfg.dstBase + start)
      (evalI32BitsOp cfg.op (m (cfg.srcABase + start)) (m (cfg.srcBBase + start)))
    rcases ih m1 (start + 1) (by omega) with ⟨m', hrun, hIn, hOut⟩
    refine ⟨m', ?_, ?_, ?_⟩
    · simp only [runScalarRange, bind, Option.bind, hstep]
      exact hrun
    · intro i hi
      cases i with
      | zero =>
        have hpres := hOut (cfg.dstBase + start) (by omega)
        simp only [Nat.add_zero]
        rw [hpres]
        exact memWrite_self m (cfg.dstBase + start) _
      | succ j =>
        have hidx : start + (j + 1) = (start + 1) + j := by omega
        rw [hidx, hIn j (by omega)]
        have hA : m1 (cfg.srcABase + (start + 1 + j)) = m (cfg.srcABase + (start + 1 + j)) :=
          noCarriedOverlap_read_stable cfg.dstBase cfg.srcABase cfg.n hNoA m
            start (start + 1 + j) (by omega) (by omega) (by omega) _
        have hB' : m1 (cfg.srcBBase + (start + 1 + j)) = m (cfg.srcBBase + (start + 1 + j)) :=
          noCarriedOverlap_read_stable cfg.dstBase cfg.srcBBase cfg.n hNoB m
            start (start + 1 + j) (by omega) (by omega) (by omega) _
        rw [hA, hB']
    · intro a ha
      have hpres := hOut a (by omega)
      rw [hpres]
      exact memWrite_other m (cfg.dstBase + start) a _ (by omega)

/-- One 8-wide AVX2 step (`avx2Step8`) is bit-for-bit identical to 8 sequential scalar steps,
    with zero out-of-bounds memory accesses, whenever `start + 8 ≤ cfg.n`. -/
theorem avx2Step8_eq_scalar8 (cfg : LoopCfg) (m : FlatMem UInt32) {start : Nat}
    (hSafe : MemSafe cfg) (hEnd : start + 8 ≤ cfg.n) :
    avx2Step8 cfg m start = runScalarRange cfg m start 8 := by
  rcases runScalarRange_spec cfg m start 8 hSafe hEnd with ⟨m', hrun, hIn, hOut⟩
  rw [hrun]
  rcases hSafe with ⟨⟨hALen, hBLen, hDLen⟩, _, _⟩
  unfold avx2Step8 checkedVLoad8 checkedVStore8
  have ha8 : cfg.srcABase ≤ cfg.srcABase + start ∧ cfg.srcABase + start + 8 ≤ cfg.srcABase + cfg.srcALen := by omega
  have hb8 : cfg.srcBBase ≤ cfg.srcBBase + start ∧ cfg.srcBBase + start + 8 ≤ cfg.srcBBase + cfg.srcBLen := by omega
  have hd8 : cfg.dstBase ≤ cfg.dstBase + start ∧ cfg.dstBase + start + 8 ≤ cfg.dstBase + cfg.dstLen := by omega
  simp only [ha8, hb8, hd8, and_self, ↓reduceIte, bind, Option.bind]
  congr 1
  funext a
  by_cases hrange : cfg.dstBase + start ≤ a ∧ a < cfg.dstBase + start + 8
  · obtain ⟨hlo, hhi⟩ := hrange
    have hi : a - (cfg.dstBase + start) < 8 := by omega
    have haEq : a = cfg.dstBase + (start + (a - (cfg.dstBase + start))) := by omega
    rw [haEq, hIn (a - (cfg.dstBase + start)) hi]
    rcases (show a - (cfg.dstBase + start) = 0 ∨ a - (cfg.dstBase + start) = 1 ∨
        a - (cfg.dstBase + start) = 2 ∨ a - (cfg.dstBase + start) = 3 ∨
        a - (cfg.dstBase + start) = 4 ∨ a - (cfg.dstBase + start) = 5 ∨
        a - (cfg.dstBase + start) = 6 ∨ a - (cfg.dstBase + start) = 7 by omega) with
      h | h | h | h | h | h | h | h <;>
      simp [h, vstore8, vmap2_8, vload8, memWrite, Nat.add_assoc]
  · have hout : a < cfg.dstBase + start ∨ cfg.dstBase + start + 8 ≤ a := by omega
    rw [hOut a hout]
    have hne0 : (a == cfg.dstBase + start) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hne : ∀ k, 1 ≤ k → k < 8 → (a == cfg.dstBase + start + k) = false := by
      intro k hk1 hk2; exact beq_eq_false_iff_ne.mpr (by omega)
    simp [vstore8, memWrite, hne0, hne 1 (by omega) (by omega), hne 2 (by omega) (by omega),
          hne 3 (by omega) (by omega), hne 4 (by omega) (by omega), hne 5 (by omega) (by omega),
          hne 6 (by omega) (by omega), hne 7 (by omega) (by omega)]

/-- Induction over `chunks` vector iterations: `runAvx2Main` matches `runScalarRange` over `chunks * 8` lanes. -/
theorem runAvx2Main_eq_scalar (cfg : LoopCfg) (m : FlatMem UInt32) (start chunks : Nat)
    (hSafe : MemSafe cfg) (hEnd : start + chunks * 8 ≤ cfg.n) :
    runAvx2Main cfg m start chunks = runScalarRange cfg m start (chunks * 8) := by
  induction chunks generalizing m start with
  | zero => simp [runAvx2Main, runScalarRange]
  | succ chunks ih =>
    have hmul : (chunks + 1) * 8 = 8 + chunks * 8 := by omega
    rw [hmul, runScalarRange_add]
    simp only [runAvx2Main, bind, Option.bind]
    rw [avx2Step8_eq_scalar8 cfg m hSafe (by omega)]
    cases hstep : runScalarRange cfg m start 8 with
    | none => rfl
    | some m' => exact ih m' (start + 8) (by omega)

/-- **Main Theorem 1 (Bit-Exact Equivalence & Zero OOB Accesses):**
    For any trip count `n : Nat`, under `MemSafe cfg`, the 8-wide AVX2 vectorized loop
    with scalar tail cleanup (`runAvx2WithTail`) succeeds with zero out-of-bounds faults
    and produces the exact same memory state as the sequential scalar loop (`runScalarBitsLoop`). -/
theorem avx2_with_tail_bit_exact_and_zero_oob (cfg : LoopCfg) (m : FlatMem UInt32)
    (hSafe : MemSafe cfg) :
    runAvx2WithTail cfg m = runScalarBitsLoop cfg m ∧
    (∃ mOut, runAvx2WithTail cfg m = some mOut ∧
      (∀ i, i < cfg.n →
        mOut (cfg.dstBase + i) =
          evalI32BitsOp cfg.op (m (cfg.srcABase + i)) (m (cfg.srcBBase + i))) ∧
      (∀ a, (a < cfg.dstBase ∨ cfg.dstBase + cfg.n ≤ a) → mOut a = m a)) := by
  have hdiv : cfg.n / 8 * 8 + cfg.n % 8 = cfg.n := by omega
  have heq : runAvx2WithTail cfg m = runScalarBitsLoop cfg m := by
    dsimp only [runAvx2WithTail, runScalarBitsLoop]
    rw [runAvx2Main_eq_scalar cfg m 0 (cfg.n / 8) hSafe (by omega)]
    have hsplit := runScalarRange_add cfg m 0 (cfg.n / 8 * 8) (cfg.n % 8)
    rw [hdiv] at hsplit
    simpa [Nat.zero_add] using hsplit.symm
  rcases runScalarRange_spec cfg m 0 cfg.n hSafe (by omega) with ⟨mOut, hrun, hIn, hOut⟩
  refine ⟨heq, mOut, ?_, ?_, ?_⟩
  · rw [heq]; exact hrun
  · intro i hi; simpa [Nat.zero_add] using hIn i hi
  · intro a ha; simpa [Nat.zero_add] using hOut a (by omega)

/-- **Main Theorem 2 (Exact Mathematical Integer Equivalence for Range-Proven Loops):**
    When static interval analysis certifies `rangeSafe cfg.op ivA ivB = true` and all
    input lanes `i < cfg.n` are two's-complement encodings of integers in `ivA`/`ivB`,
    every output lane of the 8-wide AVX2 vectorized loop + tail cleanup decodes to the
    exact mathematical `Int` result (zero silent `i32` wrap-around) and preserves all
    memory outside `[dstBase, dstBase + n)`. -/
theorem avx2_with_tail_exact_int_sound
    (cfg : LoopCfg) (ivA ivB : Interval) (m : FlatMem UInt32)
    (srcAInt srcBInt : Nat → Int)
    (hSafe : MemSafe cfg)
    (hRange : rangeSafe cfg.op ivA ivB = true)
    (hEncA : ∀ i, i < cfg.n → ivA.contains (srcAInt i) ∧ m (cfg.srcABase + i) = encodeI32 (srcAInt i))
    (hEncB : ∀ i, i < cfg.n → ivB.contains (srcBInt i) ∧ m (cfg.srcBBase + i) = encodeI32 (srcBInt i)) :
    ∃ mOut, runAvx2WithTail cfg m = some mOut ∧
      (∀ i, i < cfg.n →
        mOut (cfg.dstBase + i) = encodeI32 (evalIntOp cfg.op (srcAInt i) (srcBInt i)) ∧
        decodeI32 (mOut (cfg.dstBase + i)) = evalIntOp cfg.op (srcAInt i) (srcBInt i)) ∧
      (∀ a, (a < cfg.dstBase ∨ cfg.dstBase + cfg.n ≤ a) → mOut a = m a) := by
  rcases (avx2_with_tail_bit_exact_and_zero_oob cfg m hSafe).2 with ⟨mOut, hrun, hIn, hOut⟩
  refine ⟨mOut, hrun, ?_, hOut⟩
  intro i hi
  rcases hEncA i hi with ⟨hInA, hMA⟩
  rcases hEncB i hi with ⟨hInB, hMB⟩
  rw [hIn i hi, hMA, hMB]
  exact lane_op_bit_exact cfg.op hRange hInA hInB

/-! ## Section 6: Concrete Positive Witnesses & Negative-Control Counterexamples -/

/-- Positive Witness 1: `n = 13` (1 full 8-wide AVX2 vector chunk + 5-lane scalar tail)
    with `mul` over `[-1000, 1000]` is range-safe and bit-exact across all 13 lanes. -/
def posCfg13 : LoopCfg :=
  { srcABase := 0, srcALen := 13, srcBBase := 20, srcBLen := 13,
    dstBase := 40, dstLen := 13, n := 13, op := .mul }

def posMem13 : FlatMem UInt32 := fun a =>
  if a < 13 then encodeI32 ((a : Int) * 100 - 500)
  else if 20 ≤ a ∧ a < 33 then encodeI32 (((a - 20 : Nat) : Int) * 50 - 300)
  else 0

theorem witness_pos1_range_safe :
    rangeSafe .mul ⟨-1000, 1000⟩ ⟨-1000, 1000⟩ = true := by decide

theorem witness_pos1_n13_vec_and_tail_exact :
    (match runAvx2WithTail posCfg13 posMem13, runScalarBitsLoop posCfg13 posMem13 with
    | some mv, some ms =>
        (List.range 13).all (fun i =>
          mv (40 + i) == ms (40 + i) &&
          decodeI32 (mv (40 + i)) == ((i : Int) * 100 - 500) * ((i : Int) * 50 - 300))
    | _, _ => false) = true := by decide

/-- Positive Witness 2: `n = 5` (in-place `dstBase = srcABase`, 0 vector chunks + 5-lane tail)
    passes with exact parity. -/
def posCfg5 : LoopCfg :=
  { srcABase := 0, srcALen := 5, srcBBase := 20, srcBLen := 5,
    dstBase := 0, dstLen := 5, n := 5, op := .add }

theorem witness_pos2_inplace_n5_exact :
    (match runAvx2WithTail posCfg5 posMem13, runScalarBitsLoop posCfg5 posMem13 with
    | some mv, some ms => (List.range 5).all (fun i => mv i == ms i)
    | _, _ => false) = true := by decide

/-- Negative Control CE1: Signed `i32` addition overflow is rejected by `rangeSafe`,
    and forced 32-bit lane arithmetic wraps (`2147483647 + 1 = -2147483648 ≠ 2147483648`). -/
theorem control_neg1_add_overflow_rejected_and_diverges :
    rangeSafe .add ⟨0, I32_MAX⟩ ⟨1, 1⟩ = false ∧
    decodeI32 (evalI32BitsOp .add (encodeI32 I32_MAX) (encodeI32 1)) = I32_MIN ∧
    decodeI32 (evalI32BitsOp .add (encodeI32 I32_MAX) (encodeI32 1)) ≠ evalIntOp .add I32_MAX 1 := by
  decide

/-- Negative Control CE2: Signed `i32` multiplication overflow is rejected by `rangeSafe`,
    and forced `vpmulld` wraps (`50000 * 50000 = -1794967296 ≠ 2500000000`). -/
theorem control_neg2_mul_overflow_rejected_and_diverges :
    rangeSafe .mul ⟨0, 50000⟩ ⟨0, 50000⟩ = false ∧
    decodeI32 (evalI32BitsOp .mul (encodeI32 50000) (encodeI32 50000)) ≠ evalIntOp .mul 50000 50000 := by
  decide

/-- Negative Control CE3: Omitting scalar tail cleanup and issuing an extra 8-wide vector
    store at offset `8` for `n = 13, dstLen = 13` faults out-of-bounds (`none`), whereas
    `runAvx2WithTail` succeeds (`isSome = true`). -/
theorem control_neg3_missing_tail_causes_oob_fault :
    (avx2Step8 posCfg13 posMem13 8).isNone = true ∧
    (runAvx2WithTail posCfg13 posMem13).isSome = true := by decide

/-- Negative Control CE4: Violating `BoundsSafe` (`n = 9 > srcALen = 8`) faults (`none`)
    during the tail cleanup access at index `8`. -/
def negCfgOobTail : LoopCfg :=
  { srcABase := 0, srcALen := 8, srcBBase := 20, srcBLen := 16,
    dstBase := 40, dstLen := 16, n := 9, op := .add }

theorem control_neg4_short_src_faults_on_tail :
    (runAvx2WithTail negCfgOobTail posMem13).isNone = true := by decide

/-- Negative Control CE5: Violating `NoCarriedOverlap` (`dstBase = srcABase + 1`, shifted
    loop-carried dependency) causes 8-wide AVX2 execution to diverge from sequential scalar
    execution on `n = 8`. -/
def negCfgOverlap : LoopCfg :=
  { srcABase := 0, srcALen := 16, srcBBase := 20, srcBLen := 16,
    dstBase := 1, dstLen := 16, n := 8, op := .add }

def negMemOverlap : FlatMem UInt32 := fun a =>
  if a < 16 then encodeI32 1
  else if 20 ≤ a ∧ a < 36 then encodeI32 1
  else 0

theorem control_neg5_partial_overlap_diverges :
    (match runAvx2WithTail negCfgOverlap negMemOverlap, runScalarBitsLoop negCfgOverlap negMemOverlap with
    | some mv, some ms => mv 2 != ms 2
    | _, _ => false) = true := by decide

end ZedVerify.OptAvx2I32EightWideVecSound
