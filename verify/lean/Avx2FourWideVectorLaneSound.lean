/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4-Wide AVX2 `f64x4`/`i64x4` Inner-Loop Vectorization with Scalar Epilogue,
  Runtime Non-Aliasing (`0 < dst - src < 32`) & Unit-Stride Guards,
  Strict IEEE-754 Bit-Exactness, `@cryptosafe` DOIT & `vzeroupper` Safety
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Avx2FourWideVectorLaneSound.lean
  Mirrors:
    - zed/backend/x64_full/simd_avx2.zed
    - zed/backend/x64_full/simd_avx2_match.zed
    - zed/backend/x64_full/simd_avx2_lower.zed
    - zed/backend/x64_full/x64_fp_lower.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Exact 64-Bit Machine Words, 4-Wide `f64x4`/`i64x4` `Ymm` Lanes & Abstract ALU
      - `Word64` (`BitVec 64`), `ElemTy` (`f64` | `i64`), `Lane` (`l0..l3`), `Ymm`
      - `Avx2Alu`: strict IEEE-754 binary64 ops (no algebraic laws assumed) +
        exact two's-complement 64-bit integer ops (`BitVec.add`, `BitVec.sub`, `BitVec.xor`)
      - 4-wide vector ops: `vaddpd`, `vsubpd`, `vmulpd`, `vdivpd`, `vsqrtpd`,
        `vfmadd231pd`, `vxorpd`, `vpaddq`, `vpsubq`, `vpxor`, `vbroadcastsd`
      - Horizontal reductions: `hredI64` (`HRED_I64_A + HRED_I64_B`) proven bit-exact with
        left-to-right fold; `strictStepF64` (`STRICT_LO + STRICT_HI`) preserving exact
        left-to-right IEEE-754 rounding order; `hredF64Fast` (`HRED_F64`)

    Part 2 — Flat 64-Bit Word Memory, Stride-8 Addressing, `vmovupd`/`vmovdqu` &
             Exact Runtime Non-Aliasing Guard (`alias_chk`: `0 < (dst - src) < 32`)
      - `Mem`, `memLoad`, `memStore`, `vecLoad4`, `vecStore4`
      - Progress & preservation lemmas (`vecLoad4_some_iff`, `vecStore4_some_iff`,
        `vecStore4_preserves_length`, `vecStore4_eq_four_scalar_stores`)
      - Exact runtime forward-overlap guard `NoForwardOverlap4` & byte-level
        `aliasChkBytes` (`aliasChkBytes_iff_noForwardOverlap4`)
      - Cross-lane read-after-write commutation (`memLoad_after_earlier_stores_noForwardOverlap4`):
        proves in-place (`dst = src`), backward overlap (`dst < src`), and disjoint
        (`src + 4 ≤ dst`) are all sound, while `src < dst < src + 4` is rejected!

    Part 3 — CPU Feature Masks (`AVX`/`AVX2`/`FMA`), `@cryptosafe` DOIT Policy,
             `vzeroupper` Transition Guard & Loop-Vectorization Planner (`simd_avx2.zed`)
      - `FeatMask`, `Avx2InstOp`, `avx2OpReqFeatures`, `avx2OpIsDoitSafe`, `avx2OpUsesYmm`
      - `verifyVzeroupperGuard`, `LoopPlanSpec`, `VectorPlan`, `planAvx2VectorLoop`
      - `FmaContractPolicy` (`x64_fp_lower.zed` strict non-contraction & `@cryptosafe` gate)
      - Preservation theorems for feature gating, unit stride, loop-dep rejection,
        trip-count split (`4*q + r = N ∧ r < 4`), DOIT safety, and `vzeroupper` hygiene

    Part 4 — Operational Semantics & Bit-Exact Equivalence for 4-Wide Kernels + Epilogue
      - 2-pointer store kernels (`axpyF64`, `scaleF64`, `mapSqrtF64`) with `alias_chk`
      - 3-pointer store kernels (`mapAddF64`, `mapSubF64`, `mapMulF64`, `mapDivF64`,
        `scaleAddF64`, `mapAddI64`, `mapSubI64`, `mapXorI64`) with dual `alias_chk`
      - `i64x4` sum reduction (`#sumI64`) with 4-lane `vpaddq` + `hredI64` + scalar epilogue
      - Strict-IEEE `f64x4` dot-product & sum-of-squares (`#dotF64`, `#dotAccF64`,
        `#dotOffF64`, `#sumSqF64`) with `STRICT_LO`/`STRICT_HI` + scalar epilogue
      - 4-lane independent outer-accumulator (`#outerAcc4F64`, `x64_fp_lower.zed`)
      - Frame preservation, in-bounds progress, and bit-exact equivalence with scalar execution

    Part 5 — Small-Step Vector-Lane State Machine: Preservation, Progress & Termination
      - `VecPhase`, `VecMachineState`, `stepVecMachine`, `runVecMachine`
      - `vecMachine_invariant_preserved`, `vecMachine_progress`,
        `vecMachine_terminates_clean_and_exact`

    Part 6 — Concrete IEEE-754 Binary64 RNE Evaluator & Negative-Control Counterexamples
      - Exact concrete binary64 RNE ALU (`concreteIeeeAlu`)
      - 10 explicit negative-control theorems proving strict necessity of every guard:
        forward overlap distance 1 & 3, non-unit stride, missing epilogue, non-strict
        `HRED_F64` reassociation, FMA contraction under strict IEEE, missing `vzeroupper`,
        dropping `@cryptosafe` DOIT guard, OOB `vmovupd` on short buffer, and
        `outerAcc4` accumulator aliasing

    Part 7 — Executable Kernel-Checked End-to-End Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Avx2FourWideVectorLaneSound.lean
-/

namespace ZedVerify.Avx2FourWideVectorLaneSound

/-! ============================================================================
    Part 1: Exact 64-Bit Machine Words, 4-Wide `f64x4`/`i64x4` `Ymm` & ALU
    ============================================================================ -/

/-- Exact 64-bit machine word representing either an IEEE-754 binary64 bit pattern
    (preserving `-0.0`, subnormals, `±∞`, and NaN payloads) or a two's-complement `i64`. -/
abbrev Word64 := BitVec 64

/-- Element type supported by 4-wide 256-bit AVX2 lanes (`TY[#f64]` / `TY[#i64]`). -/
inductive ElemTy where
  | f64
  | i64
  deriving DecidableEq, Repr

/-- The 4 independent 64-bit lanes of a 256-bit AVX2 `ymm` register. -/
inductive Lane where
  | l0
  | l1
  | l2
  | l3
  deriving DecidableEq, Repr

/-- Zero-based element index (`0, 1, 2, 3`) of a 64-bit lane. -/
def Lane.toNat : Lane → Nat
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

/-- Byte offset (`0, 8, 16, 24`) of a 64-bit lane inside a 256-bit AVX2 vector. -/
def Lane.byteOffset (k : Lane) : Nat := k.toNat * 8

theorem lane_toNat_lt_four (k : Lane) : k.toNat < 4 := by
  cases k <;> decide

theorem lane_byteOffset_lt_32 (k : Lane) : k.byteOffset < 32 := by
  cases k <;> decide

theorem lane_toNat_injective {k1 k2 : Lane} (h : k1.toNat = k2.toNat) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [Lane.toNat] at h ⊢

theorem lane_byteOffset_injective {k1 k2 : Lane} (h : k1.byteOffset = k2.byteOffset) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [Lane.byteOffset, Lane.toNat] at h ⊢

/-- 256-bit AVX2 vector register (`ymm`) holding four 64-bit lanes (`f64x4` or `i64x4`). -/
structure Ymm where
  w0 : Word64
  w1 : Word64
  w2 : Word64
  w3 : Word64
  deriving DecidableEq, Repr

/-- Extract lane `k` from a 256-bit `Ymm` register. -/
def Ymm.get (y : Ymm) : Lane → Word64
  | .l0 => y.w0
  | .l1 => y.w1
  | .l2 => y.w2
  | .l3 => y.w3

/-- Construct a 256-bit `Ymm` register from a per-lane function. -/
def Ymm.ofFn (f : Lane → Word64) : Ymm :=
  ⟨f .l0, f .l1, f .l2, f .l3⟩

/-- Broadcast a single 64-bit scalar across all 4 lanes (`vbroadcastsd`). -/
def Ymm.broadcast (x : Word64) : Ymm :=
  ⟨x, x, x, x⟩

/-- All-zero 256-bit `Ymm` register (`vpxor ymm, ymm, ymm` / `vxorpd ymm, ymm, ymm`). -/
def Ymm.zero : Ymm :=
  ⟨0#64, 0#64, 0#64, 0#64⟩

/-- Apply a unary 64-bit operation independently to each lane. -/
def Ymm.map (f : Word64 → Word64) (a : Ymm) : Ymm :=
  ⟨f a.w0, f a.w1, f a.w2, f a.w3⟩

/-- Apply a binary 64-bit operation independently to each lane. -/
def Ymm.zipWith (f : Word64 → Word64 → Word64) (a b : Ymm) : Ymm :=
  ⟨f a.w0 b.w0, f a.w1 b.w1, f a.w2 b.w2, f a.w3 b.w3⟩

/-- Apply a ternary 64-bit operation independently to each lane. -/
def Ymm.zipWith3 (f : Word64 → Word64 → Word64 → Word64) (a b c : Ymm) : Ymm :=
  ⟨f a.w0 b.w0 c.w0, f a.w1 b.w1 c.w1, f a.w2 b.w2 c.w2, f a.w3 b.w3 c.w3⟩

@[simp] theorem Ymm.get_ofFn (f : Lane → Word64) (k : Lane) :
    (Ymm.ofFn f).get k = f k := by
  cases k <;> rfl

@[simp] theorem Ymm.get_broadcast (x : Word64) (k : Lane) :
    (Ymm.broadcast x).get k = x := by
  cases k <;> rfl

@[simp] theorem Ymm.get_zero (k : Lane) :
    Ymm.zero.get k = 0#64 := by
  cases k <;> rfl

@[simp] theorem Ymm.get_map (f : Word64 → Word64) (a : Ymm) (k : Lane) :
    (Ymm.map f a).get k = f (a.get k) := by
  cases k <;> rfl

@[simp] theorem Ymm.get_zipWith (f : Word64 → Word64 → Word64) (a b : Ymm) (k : Lane) :
    (Ymm.zipWith f a b).get k = f (a.get k) (b.get k) := by
  cases k <;> rfl

@[simp] theorem Ymm.get_zipWith3 (f : Word64 → Word64 → Word64 → Word64) (a b c : Ymm) (k : Lane) :
    (Ymm.zipWith3 f a b c).get k = f (a.get k) (b.get k) (c.get k) := by
  cases k <;> rfl

theorem Ymm.ext {a b : Ymm} (h : ∀ k : Lane, a.get k = b.get k) : a = b := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      have h0 := h .l0
      have h1 := h .l1
      have h2 := h .l2
      have h3 := h .l3
      simp [Ymm.get] at h0 h1 h2 h3
      subst h0; subst h1; subst h2; subst h3
      rfl

/-- Abstract 64-bit scalar/vector ALU.
    Floating-point operations (`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fma`)
    carry NO algebraic laws (no associativity, commutativity, distributivity, or
    FMA contraction). Integer operations use exact 64-bit two's-complement `BitVec`. -/
structure Avx2Alu where
  fadd  : Word64 → Word64 → Word64
  fsub  : Word64 → Word64 → Word64
  fmul  : Word64 → Word64 → Word64
  fdiv  : Word64 → Word64 → Word64
  fsqrt : Word64 → Word64
  fma   : Word64 → Word64 → Word64 → Word64

/-- Exact 64-bit two's-complement integer addition (`add` / `vpaddq` lane). -/
def i64Add (a b : Word64) : Word64 := a + b

/-- Exact 64-bit two's-complement integer subtraction (`sub` / `vpsubq` lane). -/
def i64Sub (a b : Word64) : Word64 := a - b

/-- Exact 64-bit bitwise XOR (`xor` / `vpxor` / `vxorpd` lane). -/
def i64Xor (a b : Word64) : Word64 := a ^^^ b

theorem i64Add_assoc (a b c : Word64) : i64Add (i64Add a b) c = i64Add a (i64Add b c) :=
  BitVec.add_assoc a b c

theorem i64Add_comm (a b : Word64) : i64Add a b = i64Add b a :=
  BitVec.add_comm a b

theorem i64Add_zero (a : Word64) : i64Add a 0#64 = a :=
  BitVec.add_zero a

theorem zero_i64Add (a : Word64) : i64Add 0#64 a = a :=
  BitVec.zero_add a

theorem i64Xor_self (a : Word64) : i64Xor a a = 0#64 :=
  BitVec.xor_self

/-- 4-wide `f64x4` vector operations (`simd_avx2.zed`). -/
def vaddpd (alu : Avx2Alu) (a b : Ymm) : Ymm := Ymm.zipWith alu.fadd a b
def vsubpd (alu : Avx2Alu) (a b : Ymm) : Ymm := Ymm.zipWith alu.fsub a b
def vmulpd (alu : Avx2Alu) (a b : Ymm) : Ymm := Ymm.zipWith alu.fmul a b
def vdivpd (alu : Avx2Alu) (a b : Ymm) : Ymm := Ymm.zipWith alu.fdiv a b
def vsqrtpd (alu : Avx2Alu) (a : Ymm) : Ymm := Ymm.map alu.fsqrt a
def vfmadd231pd (alu : Avx2Alu) (acc a b : Ymm) : Ymm :=
  Ymm.zipWith3 (fun c x y => alu.fma x y c) acc a b
def vxorpd (a b : Ymm) : Ymm := Ymm.zipWith i64Xor a b

/-- 4-wide `i64x4` vector operations (`simd_avx2.zed`). -/
def vpaddq (a b : Ymm) : Ymm := Ymm.zipWith i64Add a b
def vpsubq (a b : Ymm) : Ymm := Ymm.zipWith i64Sub a b
def vpxor (a b : Ymm) : Ymm := Ymm.zipWith i64Xor a b

@[simp] theorem vaddpd_get (alu : Avx2Alu) (a b : Ymm) (k : Lane) :
    (vaddpd alu a b).get k = alu.fadd (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

@[simp] theorem vsubpd_get (alu : Avx2Alu) (a b : Ymm) (k : Lane) :
    (vsubpd alu a b).get k = alu.fsub (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

@[simp] theorem vmulpd_get (alu : Avx2Alu) (a b : Ymm) (k : Lane) :
    (vmulpd alu a b).get k = alu.fmul (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

@[simp] theorem vdivpd_get (alu : Avx2Alu) (a b : Ymm) (k : Lane) :
    (vdivpd alu a b).get k = alu.fdiv (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

@[simp] theorem vsqrtpd_get (alu : Avx2Alu) (a : Ymm) (k : Lane) :
    (vsqrtpd alu a).get k = alu.fsqrt (a.get k) := Ymm.get_map _ _ _

@[simp] theorem vfmadd231pd_get (alu : Avx2Alu) (acc a b : Ymm) (k : Lane) :
    (vfmadd231pd alu acc a b).get k = alu.fma (a.get k) (b.get k) (acc.get k) :=
  Ymm.get_zipWith3 _ _ _ _ _

@[simp] theorem vpaddq_get (a b : Ymm) (k : Lane) :
    (vpaddq a b).get k = i64Add (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

@[simp] theorem vpsubq_get (a b : Ymm) (k : Lane) :
    (vpsubq a b).get k = i64Sub (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

@[simp] theorem vpxor_get (a b : Ymm) (k : Lane) :
    (vpxor a b).get k = i64Xor (a.get k) (b.get k) := Ymm.get_zipWith _ _ _ _

theorem vpxor_self (a : Ymm) : vpxor a a = Ymm.zero := by
  apply Ymm.ext
  intro k
  simp [vpxor_get, i64Xor_self]

theorem vxorpd_self (a : Ymm) : vxorpd a a = Ymm.zero := by
  apply Ymm.ext
  intro k
  simp [vxorpd, i64Xor_self]

/-- Horizontal `i64x4` sum reduction mirroring `HRED_I64_A + HRED_I64_B` in `simd_avx2_lower.zed`:
    `vextracti128` (`[w2, w3]`) -> `vpaddq` (`[w0+w2, w1+w3]`) -> `vpshufd` + `vpaddq` ->
    `(w0 + w2) + (w1 + w3)`. -/
def hredI64 (y : Ymm) : Word64 :=
  i64Add (i64Add y.w0 y.w2) (i64Add y.w1 y.w3)

/-- Exact two's-complement equivalence between `HRED_I64` tree reduction and
    sequential left-to-right `i64` accumulation. -/
theorem hredI64_eq_left_fold (y : Ymm) :
    hredI64 y = i64Add (i64Add (i64Add y.w0 y.w1) y.w2) y.w3 := by
  unfold hredI64
  rw [i64Add_assoc y.w0 y.w1 y.w2]
  rw [i64Add_comm y.w1 y.w2]
  rw [← i64Add_assoc y.w0 y.w2 y.w1]
  rw [i64Add_assoc (i64Add y.w0 y.w2) y.w1 y.w3]

/-- Combining an accumulator `acc` with `hredI64 (vpaddq v y)` equals stepping
    `acc` sequentially through all 4 lanes of `y` after `hredI64 v`. -/
theorem hredI64_vpaddq_eq_four_steps (v y : Ymm) :
    hredI64 (vpaddq v y) =
      i64Add (i64Add (i64Add (i64Add (hredI64 v) y.w0) y.w1) y.w2) y.w3 := by
  rw [hredI64_eq_left_fold, hredI64_eq_left_fold]
  simp only [vpaddq, Ymm.zipWith]
  -- Both sides are associative-commutative sums of 8 BitVec 64 terms.
  calc
    i64Add (i64Add (i64Add (i64Add v.w0 y.w0) (i64Add v.w1 y.w1)) (i64Add v.w2 y.w2)) (i64Add v.w3 y.w3)
        = i64Add (i64Add (i64Add (i64Add (i64Add v.w0 v.w1) y.w0) y.w1) (i64Add v.w2 y.w2)) (i64Add v.w3 y.w3) := by
          congr 2
          rw [i64Add_assoc v.w0 y.w0 (i64Add v.w1 y.w1)]
          rw [← i64Add_assoc y.w0 v.w1 y.w1]
          rw [i64Add_comm y.w0 v.w1]
          rw [i64Add_assoc v.w1 y.w0 y.w1]
          rw [← i64Add_assoc v.w0 v.w1 (i64Add y.w0 y.w1)]
          rw [← i64Add_assoc (i64Add v.w0 v.w1) y.w0 y.w1]
    _ = i64Add (i64Add (i64Add (i64Add (i64Add (i64Add v.w0 v.w1) v.w2) y.w0) y.w1) y.w2) (i64Add v.w3 y.w3) := by
          congr 1
          rw [← i64Add_assoc (i64Add (i64Add (i64Add v.w0 v.w1) y.w0) y.w1) v.w2 y.w2]
          congr 1
          rw [i64Add_assoc (i64Add (i64Add v.w0 v.w1) y.w0) y.w1 v.w2]
          rw [i64Add_comm y.w1 v.w2]
          rw [← i64Add_assoc (i64Add (i64Add v.w0 v.w1) y.w0) v.w2 y.w1]
          congr 1
          rw [i64Add_assoc (i64Add v.w0 v.w1) y.w0 v.w2]
          rw [i64Add_comm y.w0 v.w2]
          rw [← i64Add_assoc (i64Add v.w0 v.w1) v.w2 y.w0]
    _ = i64Add (i64Add (i64Add (i64Add (i64Add (i64Add (i64Add v.w0 v.w1) v.w2) v.w3) y.w0) y.w1) y.w2) y.w3 := by
          rw [← i64Add_assoc _ v.w3 y.w3]
          congr 1
          rw [i64Add_assoc _ y.w2 v.w3, i64Add_comm y.w2 v.w3, ← i64Add_assoc _ v.w3 y.w2]
          congr 1
          rw [i64Add_assoc _ y.w1 v.w3, i64Add_comm y.w1 v.w3, ← i64Add_assoc _ v.w3 y.w1]
          congr 1
          rw [i64Add_assoc _ y.w0 v.w3, i64Add_comm y.w0 v.w3, ← i64Add_assoc _ v.w3 y.w0]

/-- Strict left-to-right IEEE-754 `f64x4` accumulation step mirroring `STRICT_LO + STRICT_HI`
    in `simd_avx2_lower.zed`:
    `vaddsd acc, y.w0 -> vaddsd acc, y.w1 -> vextractf128 -> vaddsd acc, y.w2 -> vaddsd acc, y.w3`. -/
def strictStepF64 (alu : Avx2Alu) (acc : Word64) (y : Ymm) : Word64 :=
  alu.fadd (alu.fadd (alu.fadd (alu.fadd acc y.w0) y.w1) y.w2) y.w3

/-- Non-strict parallel horizontal `f64x4` reduction mirroring `HRED_F64` in `simd_avx2_lower.zed`:
    `(w0 + w2) + (w1 + w3)` (used only when `strict_ieee = false`). -/
def hredF64Fast (alu : Avx2Alu) (y : Ymm) : Word64 :=
  alu.fadd (alu.fadd y.w0 y.w2) (alu.fadd y.w1 y.w3)

/-! ============================================================================
    Part 2: Flat 64-Bit Word Memory, `vmovupd`/`vmovdqu` & Runtime Non-Aliasing
    ============================================================================ -/

/-- Flat 64-bit word memory (`List Word64`), where element `i` resides at byte offset `8 * i`. -/
abbrev Mem := List Word64

/-- Scalar 64-bit word load at element address `addr`. Returns `none` if out of bounds. -/
def memLoad (m : Mem) (addr : Nat) : Option Word64 :=
  m[addr]?

/-- Scalar 64-bit word store at element address `addr`. Returns `none` if out of bounds. -/
def memStore (m : Mem) (addr : Nat) (v : Word64) : Option Mem :=
  if addr < m.length then some (m.set addr v) else none

theorem memLoad_some_iff (m : Mem) (addr : Nat) :
    (∃ v, memLoad m addr = some v) ↔ addr < m.length := by
  unfold memLoad
  constructor
  · rintro ⟨v, hv⟩
    exact (List.getElem?_eq_some_iff.mp hv).1
  · intro h
    exact ⟨m[addr]'h, List.getElem?_eq_getElem h⟩

theorem memLoad_none_iff (m : Mem) (addr : Nat) :
    memLoad m addr = none ↔ m.length ≤ addr := by
  unfold memLoad
  exact List.getElem?_eq_none_iff

theorem memStore_some_iff (m : Mem) (addr : Nat) (v : Word64) :
    (∃ m', memStore m addr v = some m') ↔ addr < m.length := by
  unfold memStore
  by_cases h : addr < m.length
  · simp [h]
  · simp [h]

theorem memStore_length {m m' : Mem} {addr : Nat} {v : Word64}
    (h : memStore m addr v = some m') : m'.length = m.length := by
  unfold memStore at h
  split at h
  · cases h
    simp
  · cases h

theorem memLoad_memStore_same {m m' : Mem} {addr : Nat} {v : Word64}
    (h : memStore m addr v = some m') : memLoad m' addr = some v := by
  unfold memStore at h
  split at h
  · next hlt =>
    cases h
    unfold memLoad
    simp [hlt]
  · cases h

theorem memLoad_memStore_ne {m m' : Mem} {a1 a2 : Nat} {v : Word64}
    (h : memStore m a1 v = some m') (hne : a1 ≠ a2) :
    memLoad m' a2 = memLoad m a2 := by
  unfold memStore at h
  split at h
  · cases h
    unfold memLoad
    simp [List.getElem?_set_ne hne]
  · cases h

theorem memStore_comm {m m1 m2 : Mem} {a1 a2 : Nat} {v1 v2 : Word64}
    (hne : a1 ≠ a2)
    (h1 : memStore m a1 v1 = some m1)
    (h2 : memStore m1 a2 v2 = some m2) :
    ∃ m1', memStore m a2 v2 = some m1' ∧ memStore m1' a1 v1 = some m2 := by
  unfold memStore at h1 h2
  split at h1
  · next hlt1 =>
    cases h1
    simp only [List.length_set] at h2
    split at h2
    · next hlt2 =>
      cases h2
      refine ⟨m.set a2 v2, ?_, ?_⟩
      · unfold memStore
        simp [hlt2]
      · unfold memStore
        simp only [List.length_set, hlt1, ↓reduceIte, Option.some.injEq]
        exact (List.set_comm v1 v2 hne).symm
    · cases h2
  · cases h1

/-- Contiguous 4-wide unit-stride 256-bit vector load (`vmovupd` / `vmovdqu`) at element `base`.
    Loads `[base, base+1, base+2, base+3]`, failing (`none`) if any lane is out of bounds. -/
def vecLoad4 (m : Mem) (base : Nat) : Option Ymm := do
  let w0 ← memLoad m base
  let w1 ← memLoad m (base + 1)
  let w2 ← memLoad m (base + 2)
  let w3 ← memLoad m (base + 3)
  pure ⟨w0, w1, w2, w3⟩

/-- Contiguous 4-wide unit-stride 256-bit vector store (`vmovupd` / `vmovdqu`) at element `base`.
    Stores lanes 0..3 sequentially to `[base, base+1, base+2, base+3]`. -/
def vecStore4 (m : Mem) (base : Nat) (y : Ymm) : Option Mem := do
  let m1 ← memStore m base y.w0
  let m2 ← memStore m1 (base + 1) y.w1
  let m3 ← memStore m2 (base + 2) y.w2
  memStore m3 (base + 3) y.w3

theorem vecLoad4_some_iff (m : Mem) (base : Nat) :
    (∃ y, vecLoad4 m base = some y) ↔ base + 4 ≤ m.length := by
  unfold vecLoad4
  constructor
  · rintro ⟨y, hy⟩
    cases h0 : memLoad m base with
    | none => simp [h0] at hy
    | some w0 =>
      cases h1 : memLoad m (base + 1) with
      | none => simp [h0, h1] at hy
      | some w1 =>
        cases h2 : memLoad m (base + 2) with
        | none => simp [h0, h1, h2] at hy
        | some w2 =>
          cases h3 : memLoad m (base + 3) with
          | none => simp [h0, h1, h2, h3] at hy
          | some w3 =>
            have hlt3 : base + 3 < m.length := (memLoad_some_iff m (base + 3)).mp ⟨w3, h3⟩
            omega
  · intro hle
    have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    obtain ⟨w0, hw0⟩ := (memLoad_some_iff m base).mpr h0
    obtain ⟨w1, hw1⟩ := (memLoad_some_iff m (base + 1)).mpr h1
    obtain ⟨w2, hw2⟩ := (memLoad_some_iff m (base + 2)).mpr h2
    obtain ⟨w3, hw3⟩ := (memLoad_some_iff m (base + 3)).mpr h3
    exact ⟨⟨w0, w1, w2, w3⟩, by simp [hw0, hw1, hw2, hw3]⟩

theorem vecLoad4_lane_get {m : Mem} {base : Nat} {y : Ymm}
    (h : vecLoad4 m base = some y) (k : Lane) :
    memLoad m (base + k.toNat) = some (y.get k) := by
  unfold vecLoad4 at h
  cases h0 : memLoad m base with
  | none => simp [h0] at h
  | some w0 =>
    cases h1 : memLoad m (base + 1) with
    | none => simp [h0, h1] at h
    | some w1 =>
      cases h2 : memLoad m (base + 2) with
      | none => simp [h0, h1, h2] at h
      | some w2 =>
        cases h3 : memLoad m (base + 3) with
        | none => simp [h0, h1, h2, h3] at h
        | some w3 =>
          simp [h0, h1, h2, h3] at h
          cases h
          cases k <;> simp [Lane.toNat, Ymm.get, h0, h1, h2, h3]

theorem vecStore4_some_iff (m : Mem) (base : Nat) (y : Ymm) :
    (∃ m', vecStore4 m base y = some m') ↔ base + 4 ≤ m.length := by
  unfold vecStore4
  constructor
  · rintro ⟨m', hm'⟩
    cases h0 : memStore m base y.w0 with
    | none => simp [h0] at hm'
    | some m1 =>
      cases h1 : memStore m1 (base + 1) y.w1 with
      | none => simp [h0, h1] at hm'
      | some m2 =>
        cases h2 : memStore m2 (base + 2) y.w2 with
        | none => simp [h0, h1, h2] at hm'
        | some m3 =>
          simp [h0, h1, h2] at hm'
          have hlt3 : base + 3 < m3.length := (memStore_some_iff m3 (base + 3) y.w3).mp ⟨m', hm'⟩
          have hl1 := memStore_length h0
          have hl2 := memStore_length h1
          have hl3 := memStore_length h2
          omega
  · intro hle
    have h0 : base < m.length := by omega
    obtain ⟨m1, hm1⟩ := (memStore_some_iff m base y.w0).mpr h0
    have hl1 := memStore_length hm1
    have h1 : base + 1 < m1.length := by omega
    obtain ⟨m2, hm2⟩ := (memStore_some_iff m1 (base + 1) y.w1).mpr h1
    have hl2 := memStore_length hm2
    have h2 : base + 2 < m2.length := by omega
    obtain ⟨m3, hm3⟩ := (memStore_some_iff m2 (base + 2) y.w2).mpr h2
    have hl3 := memStore_length hm3
    have h3 : base + 3 < m3.length := by omega
    obtain ⟨m4, hm4⟩ := (memStore_some_iff m3 (base + 3) y.w3).mpr h3
    exact ⟨m4, by simp [hm1, hm2, hm3, hm4]⟩

theorem vecStore4_preserves_length {m m' : Mem} {base : Nat} {y : Ymm}
    (h : vecStore4 m base y = some m') : m'.length = m.length := by
  unfold vecStore4 at h
  cases h0 : memStore m base y.w0 with
  | none => simp [h0] at h
  | some m1 =>
    cases h1 : memStore m1 (base + 1) y.w1 with
    | none => simp [h0, h1] at h
    | some m2 =>
      cases h2 : memStore m2 (base + 2) y.w2 with
      | none => simp [h0, h1, h2] at h
      | some m3 =>
        simp [h0, h1, h2] at h
        rw [memStore_length h, memStore_length h2, memStore_length h1, memStore_length h0]

theorem memLoad_vecStore4_outside {m m' : Mem} {base addr : Nat} {y : Ymm}
    (h : vecStore4 m base y = some m')
    (hout : addr < base ∨ base + 4 ≤ addr) :
    memLoad m' addr = memLoad m addr := by
  unfold vecStore4 at h
  cases h0 : memStore m base y.w0 with
  | none => simp [h0] at h
  | some m1 =>
    cases h1 : memStore m1 (base + 1) y.w1 with
    | none => simp [h0, h1] at h
    | some m2 =>
      cases h2 : memStore m2 (base + 2) y.w2 with
      | none => simp [h0, h1, h2] at h
      | some m3 =>
        simp [h0, h1, h2] at h
        rw [memLoad_memStore_ne h (by omega)]
        rw [memLoad_memStore_ne h2 (by omega)]
        rw [memLoad_memStore_ne h1 (by omega)]
        rw [memLoad_memStore_ne h0 (by omega)]

theorem memLoad_vecStore4_lane {m m' : Mem} {base : Nat} {y : Ymm}
    (h : vecStore4 m base y = some m') (k : Lane) :
    memLoad m' (base + k.toNat) = some (y.get k) := by
  unfold vecStore4 at h
  cases h0 : memStore m base y.w0 with
  | none => simp [h0] at h
  | some m1 =>
    cases h1 : memStore m1 (base + 1) y.w1 with
    | none => simp [h0, h1] at h
    | some m2 =>
      cases h2 : memStore m2 (base + 2) y.w2 with
      | none => simp [h0, h1, h2] at h
      | some m3 =>
        simp [h0, h1, h2] at h
        cases k with
        | l0 =>
          simp only [Lane.toNat, Nat.add_zero, Ymm.get]
          rw [memLoad_memStore_ne h (by omega)]
          rw [memLoad_memStore_ne h2 (by omega)]
          rw [memLoad_memStore_ne h1 (by omega)]
          exact memLoad_memStore_same h0
        | l1 =>
          simp only [Lane.toNat, Ymm.get]
          rw [memLoad_memStore_ne h (by omega)]
          rw [memLoad_memStore_ne h2 (by omega)]
          exact memLoad_memStore_same h1
        | l2 =>
          simp only [Lane.toNat, Ymm.get]
          rw [memLoad_memStore_ne h (by omega)]
          exact memLoad_memStore_same h2
        | l3 =>
          simp only [Lane.toNat, Ymm.get]
          exact memLoad_memStore_same h

/-- Exact non-forward-overlap predicate for 4-wide vectorization (`dst`, `src` in 8-byte elements).
    Allows:
      - in-place (`dst = src`),
      - backward overlap (`dst < src`),
      - disjoint (`src + 4 ≤ dst`).
    Forbids ONLY forward RAW loop-carried dependencies of distance 1, 2, or 3 elements:
    `src < dst ∧ dst < src + 4` (equivalently `0 < (dst_byte - src_byte) < 32`). -/
def NoForwardOverlap4 (dst src : Nat) : Prop :=
  ¬ (src < dst ∧ dst < src + 4)

/-- Decidable runtime byte-level alias check mirroring `alias_chk` in `simd_avx2_lower.zed`:
    `0 < (rdi - src) < 32` triggers scalar fallback; otherwise returns `true` (safe to vectorize). -/
def aliasChkBytes (dstByte srcByte : Nat) : Bool :=
  !(decide (srcByte < dstByte) && decide (dstByte - srcByte < 32))

/-- Element-level decidable alias check matching `aliasChkBytes (dst * 8) (src * 8)`. -/
def aliasChkElems (dst src : Nat) : Bool :=
  aliasChkBytes (dst * 8) (src * 8)

theorem aliasChkBytes_eq_true_iff (dstByte srcByte : Nat) :
    aliasChkBytes dstByte srcByte = true ↔ ¬ (srcByte < dstByte ∧ dstByte - srcByte < 32) := by
  unfold aliasChkBytes
  by_cases h1 : srcByte < dstByte <;> by_cases h2 : dstByte - srcByte < 32 <;> simp [h1, h2]

theorem aliasChkElems_eq_true_iff (dst src : Nat) :
    aliasChkElems dst src = true ↔ NoForwardOverlap4 dst src := by
  unfold aliasChkElems NoForwardOverlap4
  rw [aliasChkBytes_eq_true_iff]
  constructor <;> intro h <;> omega

/-- Core mathematical justification for `alias_chk`:
    Under `NoForwardOverlap4 dst src`, for every earlier lane `j` and strictly later lane `k`
    (`0 ≤ j < k < 4`), the store target `dst + j` NEVER collides with the read source `src + k`!
    This holds for in-place (`dst = src`), backward overlap (`dst < src`), AND disjoint buffers. -/
theorem noForwardOverlap4_earlier_store_ne_later_load {dst src j k : Nat}
    (h : NoForwardOverlap4 dst src) (hjk : j < k) (hk : k < 4) :
    dst + j ≠ src + k := by
  unfold NoForwardOverlap4 at h
  omega

/-- Strictly stronger disjointness predicate for two intervals `[a, a + na)` and `[b, b + nb)`. -/
def DisjointRange (a na b nb : Nat) : Prop :=
  a + na ≤ b ∨ b + nb ≤ a

theorem disjointRange_ne {a na b nb i j : Nat}
    (h : DisjointRange a na b nb) (hi : i < na) (hj : j < nb) :
    a + i ≠ b + j := by
  rcases h with h1 | h2 <;> omega

theorem disjointRange_symm {a na b nb : Nat} (h : DisjointRange a na b nb) :
    DisjointRange b nb a na := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem disjointRange_implies_noForwardOverlap4 {dst src n : Nat}
    (h : DisjointRange dst n src n) (hn : 4 ≤ n) :
    NoForwardOverlap4 dst src := by
  unfold NoForwardOverlap4
  rcases h with h1 | h2 <;> omega

/-! ============================================================================
    Part 3: CPU Feature Masks, `@cryptosafe` DOIT, `vzeroupper` & Planner Gate
    ============================================================================ -/

/-- CPUID feature bitmask model mirroring `isa_tiers.zed` (`FEAT[#avx]`, `#avx2`, `#fma`). -/
structure FeatMask where
  avx  : Bool
  avx2 : Bool
  fma  : Bool
  deriving DecidableEq, Repr

/-- Composite feature requirement `AVX2 + FMA` (`AVX2_FMA_MASK` in `simd_avx2.zed`). -/
def hasAvx2Fma (f : FeatMask) : Bool :=
  f.avx && f.avx2 && f.fma

/-- 256-bit AVX2/FMA instruction opcodes mirroring `AVX2_OP` in `simd_avx2.zed`. -/
inductive Avx2InstOp where
  | vmovupdLoad
  | vmovupdStore
  | vmovdquLoad
  | vmovdquStore
  | vbroadcastsdRR
  | vbroadcastsdMem
  | vaddpd
  | vsubpd
  | vmulpd
  | vdivpd
  | vsqrtpd
  | vfmadd231pd
  | vpaddq
  | vpsubq
  | vpxor
  | vzeroupper
  | vxorpdYmm
  deriving DecidableEq, Repr

/-- Required CPUID feature predicate mirroring `avx2_op_req_features` in `simd_avx2.zed`. -/
def avx2OpSupported (f : FeatMask) : Avx2InstOp → Bool
  | .vfmadd231pd => f.avx && f.fma
  | .vbroadcastsdRR | .vpaddq | .vpsubq | .vpxor => f.avx2
  | _ => f.avx

/-- Intel DOIT constant-time safety predicate mirroring `avx2_op_is_doit_safe` in `simd_avx2.zed`.
    Permits fixed-latency loads/stores, broadcasts, `vpaddq`, `vpsubq`, `vpxor`, `vxorpdYmm`,
    and `vzeroupper`; forbids floating-point arithmetic (`vaddpd`, `vsubpd`, `vmulpd`, `vdivpd`,
    `vsqrtpd`, `vfmadd231pd`). -/
def avx2OpIsDoitSafe : Avx2InstOp → Bool
  | .vmovupdLoad | .vmovupdStore | .vmovdquLoad | .vmovdquStore
  | .vbroadcastsdRR | .vbroadcastsdMem
  | .vpaddq | .vpsubq | .vpxor | .vzeroupper | .vxorpdYmm => true
  | .vaddpd | .vsubpd | .vmulpd | .vdivpd | .vsqrtpd | .vfmadd231pd => false

/-- Upper-YMM dirtying predicate mirroring `avx2_op_uses_ymm` in `simd_avx2.zed`. -/
def avx2OpUsesYmm : Avx2InstOp → Bool
  | .vzeroupper => false
  | _ => true

/-- Tracks upper-128-bit YMM dirty state across an instruction stream, mirroring
    `avx2_verify_vzeroupper_guard` in `simd_avx2.zed`. -/
def trackYmmDirty (dirty : Bool) : List Avx2InstOp → Bool
  | [] => dirty
  | op :: rest =>
    let nextDirty :=
      if op == .vzeroupper then false
      else if avx2OpUsesYmm op then true
      else dirty
    trackYmmDirty nextDirty rest

/-- Verifies that any stream using 256-bit YMM ops emits `vzeroupper` before scalar SSE. -/
def verifyVzeroupperGuard (insts : List Avx2InstOp) (transitionsToSse : Bool) : Bool :=
  if !transitionsToSse then true
  else !(trackYmmDirty false insts)

theorem trackYmmDirty_append (d : Bool) (xs ys : List Avx2InstOp) :
    trackYmmDirty d (xs ++ ys) = trackYmmDirty (trackYmmDirty d xs) ys := by
  induction xs generalizing d with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, trackYmmDirty]
    exact ih _

theorem trackYmmDirty_snoc_vzeroupper (d : Bool) (xs : List Avx2InstOp) :
    trackYmmDirty d (xs ++ [.vzeroupper]) = false := by
  rw [trackYmmDirty_append]
  rfl

theorem verifyVzeroupperGuard_snoc_vzeroupper (xs : List Avx2InstOp) (t : Bool) :
    verifyVzeroupperGuard (xs ++ [.vzeroupper]) t = true := by
  unfold verifyVzeroupperGuard
  cases t
  · rfl
  · simp [trackYmmDirty_snoc_vzeroupper]

/-- Low-ZIR body opcodes accepted by `map_ir_op_to_avx2` in `simd_avx2.zed`. -/
inductive IrBodyOp where
  | fadd | fsub | fmul | fdiv | fsqrt | fma
  | iadd | isub | ixor
  | other
  deriving DecidableEq, Repr

/-- Maps one Low-ZIR body opcode to its 256-bit AVX2 compute opcode, mirroring `map_ir_op_to_avx2`. -/
def mapIrOpToAvx2 (op : IrBodyOp) (ty : ElemTy) : Option Avx2InstOp :=
  match ty, op with
  | .f64, .fadd  => some .vaddpd
  | .f64, .fsub  => some .vsubpd
  | .f64, .fmul  => some .vmulpd
  | .f64, .fdiv  => some .vdivpd
  | .f64, .fsqrt => some .vsqrtpd
  | .f64, .fma   => some .vfmadd231pd
  | .i64, .iadd  => some .vpaddq
  | .i64, .isub  => some .vpsubq
  | .i64, .ixor  => some .vpxor
  | _, _         => none

/-- High-level loop pattern class mirroring `Avx2LoopKind` in `simd_avx2.zed`. -/
inductive LoopKind where
  | mapF64 | reduceF64 | fmaReduceF64 | mapI64 | reduceI64
  deriving DecidableEq, Repr

/-- Fail-closed planner status mirroring `Avx2PlanStatus` in `simd_avx2.zed`. -/
inductive PlanStatus where
  | vectorized
  | rejectedFeatures
  | rejectedCryptosafe
  | rejectedTripCount
  | rejectedStride
  | rejectedDependency
  | rejectedUnsupportedOp
  deriving DecidableEq, Repr

/-- Input loop descriptor mirroring `Avx2LoopDesc` in `simd_avx2.zed`. -/
structure LoopPlanSpec where
  kind             : LoopKind
  elemTy           : ElemTy
  irOps            : List IrBodyOp
  tripCount        : Nat
  strideElems      : Nat
  hasLoopDep       : Bool
  hasScalarTailSse : Bool
  hostFeatures     : FeatMask
  cryptosafe       : Bool
  deriving DecidableEq, Repr

/-- Output plan mirroring `Avx2VectorPlan` in `simd_avx2.zed`. -/
structure VectorPlan where
  status          : PlanStatus
  vecWidth        : Nat
  vecIters        : Nat
  scalarTail      : Nat
  usesFma         : Bool
  needsVzeroupper : Bool
  insts           : List Avx2InstOp
  deriving DecidableEq, Repr

def mkRejectedPlan (st : PlanStatus) : VectorPlan :=
  { status := st, vecWidth := 1, vecIters := 0, scalarTail := 0,
    usesFma := false, needsVzeroupper := false, insts := [] }

/-- Translate IR ops into AVX2 ops while enforcing `@cryptosafe` DOIT policy fail-closed. -/
def buildComputeOps (ty : ElemTy) (cryptosafe : Bool) :
    List IrBodyOp → (List Avx2InstOp × Bool × PlanStatus)
  | [] => ([], false, .vectorized)
  | op :: rest =>
    match mapIrOpToAvx2 op ty with
    | none => ([], false, .rejectedUnsupportedOp)
    | some vop =>
      if cryptosafe && !avx2OpIsDoitSafe vop then
        ([], false, .rejectedCryptosafe)
      else
        let (tailOps, tailFma, st) := buildComputeOps ty cryptosafe rest
        if st != .vectorized then
          ([], false, st)
        else
          (vop :: tailOps, (vop == .vfmadd231pd) || tailFma, .vectorized)

/-- 4-wide AVX2+FMA loop vectorization planner mirroring `plan_avx2_vector_loop` (`simd_avx2.zed`). -/
def planAvx2VectorLoop (spec : LoopPlanSpec) : VectorPlan :=
  if !hasAvx2Fma spec.hostFeatures then
    mkRejectedPlan .rejectedFeatures
  else if spec.hasLoopDep then
    mkRejectedPlan .rejectedDependency
  else if spec.strideElems != 1 then
    mkRejectedPlan .rejectedStride
  else if spec.tripCount < 4 then
    mkRejectedPlan .rejectedTripCount
  else if spec.irOps.isEmpty then
    mkRejectedPlan .rejectedUnsupportedOp
  else
    let vecIters := spec.tripCount / 4
    let scalarTail := spec.tripCount % 4
    let needsVz := spec.hasScalarTailSse || (scalarTail != 0)
    let (compOps, usesFma, st) := buildComputeOps spec.elemTy spec.cryptosafe spec.irOps
    if st != .vectorized then
      mkRejectedPlan st
    else
      let ldOp := match spec.elemTy with | .f64 => Avx2InstOp.vmovupdLoad | .i64 => Avx2InstOp.vmovdquLoad
      let stOp := match spec.elemTy with | .f64 => Avx2InstOp.vmovupdStore | .i64 => Avx2InstOp.vmovdquStore
      let isMap := spec.kind == .mapF64 || spec.kind == .mapI64
      let initOps := [ldOp, ldOp]
      let bodyOps := initOps ++ compOps ++ (if isMap then [stOp] else [])
      let finalOps := if needsVz then bodyOps ++ [.vzeroupper] else bodyOps
      { status := .vectorized
      , vecWidth := 4
      , vecIters := vecIters
      , scalarTail := scalarTail
      , usesFma := usesFma
      , needsVzeroupper := needsVz
      , insts := finalOps }

theorem buildComputeOps_doit_safe {ty : ElemTy} {ops : List IrBodyOp}
    {vops : List Avx2InstOp} {fma : Bool}
    (h : buildComputeOps ty true ops = (vops, fma, .vectorized)) :
    ∀ op ∈ vops, avx2OpIsDoitSafe op = true := by
  induction ops generalizing vops fma with
  | nil =>
    simp [buildComputeOps] at h
    rcases h with ⟨rfl, _⟩
    intro op hop
    cases hop
  | cons hd tl ih =>
    simp only [buildComputeOps] at h
    cases hm : mapIrOpToAvx2 hd ty with
    | none => simp [hm] at h
    | some vop =>
      simp only [hm, Bool.true_and] at h
      cases hdSafe : avx2OpIsDoitSafe vop with
      | false => simp [hdSafe] at h
      | true =>
        simp only [hdSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : buildComputeOps ty true tl with
        | mk tailOps rest =>
          cases rest with
          | mk tailFma st =>
            simp only [hrec] at h
            cases hst : st with
            | vectorized =>
              simp only [hst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              intro op hop
              simp only [List.mem_cons] at hop
              rcases hop with rfl | hmem
              · exact hdSafe
              · exact ih (by simpa [hst] using hrec) op hmem
            | rejectedFeatures | rejectedCryptosafe | rejectedTripCount
            | rejectedStride | rejectedDependency | rejectedUnsupportedOp =>
              simp [hst] at h

theorem plan_vectorized_invariants {spec : LoopPlanSpec}
    (h : (planAvx2VectorLoop spec).status = .vectorized) :
    hasAvx2Fma spec.hostFeatures = true ∧
    spec.hasLoopDep = false ∧
    spec.strideElems = 1 ∧
    4 ≤ spec.tripCount ∧
    (planAvx2VectorLoop spec).vecWidth = 4 ∧
    (planAvx2VectorLoop spec).vecIters * 4 + (planAvx2VectorLoop spec).scalarTail = spec.tripCount ∧
    (planAvx2VectorLoop spec).scalarTail < 4 := by
  unfold planAvx2VectorLoop at h ⊢
  by_cases hf : hasAvx2Fma spec.hostFeatures = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hd : spec.hasLoopDep = true
    · simp [hd, mkRejectedPlan] at h
    · have hdf : spec.hasLoopDep = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hs : spec.strideElems = 1
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ht : spec.tripCount < 4
        · simp [ht, mkRejectedPlan] at h
        · simp only [ht, ↓reduceIte] at h ⊢
          by_cases he : spec.irOps.isEmpty = true
          · simp [he, mkRejectedPlan] at h
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hrec : buildComputeOps spec.elemTy spec.cryptosafe spec.irOps with
            | mk compOps rest =>
              cases rest with
              | mk usesFma st =>
                simp only [hrec] at h ⊢
                cases st with
                | vectorized =>
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  refine ⟨trivial, trivial, trivial, by omega, trivial, ?_, Nat.mod_lt _ (by decide)⟩
                  have hdiv := Nat.div_add_mod spec.tripCount 4
                  omega
                | rejectedFeatures | rejectedCryptosafe | rejectedTripCount
                | rejectedStride | rejectedDependency | rejectedUnsupportedOp =>
                  simp [mkRejectedPlan] at h
      · simp [hs, mkRejectedPlan] at h
  · have hff : hasAvx2Fma spec.hostFeatures = false := Bool.eq_false_iff.mpr hf
    simp [hff, mkRejectedPlan] at h

theorem plan_vectorized_vzeroupper_safe {spec : LoopPlanSpec}
    (h : (planAvx2VectorLoop spec).status = .vectorized) :
    verifyVzeroupperGuard (planAvx2VectorLoop spec).insts spec.hasScalarTailSse = true := by
  unfold planAvx2VectorLoop at h ⊢
  by_cases hf : hasAvx2Fma spec.hostFeatures = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hd : spec.hasLoopDep = true
    · simp [hd, mkRejectedPlan] at h
    · have hdf : spec.hasLoopDep = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hs : spec.strideElems = 1
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ht : spec.tripCount < 4
        · simp [ht, mkRejectedPlan] at h
        · simp only [ht, ↓reduceIte] at h ⊢
          by_cases he : spec.irOps.isEmpty = true
          · simp [he, mkRejectedPlan] at h
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hrec : buildComputeOps spec.elemTy spec.cryptosafe spec.irOps with
            | mk compOps rest =>
              cases rest with
              | mk usesFma st =>
                simp only [hrec] at h ⊢
                cases st with
                | vectorized =>
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hts : spec.hasScalarTailSse with
                  | false => rfl
                  | true =>
                    simp only [Bool.true_or, ↓reduceIte]
                    exact verifyVzeroupperGuard_snoc_vzeroupper _ true
                | rejectedFeatures | rejectedCryptosafe | rejectedTripCount
                | rejectedStride | rejectedDependency | rejectedUnsupportedOp =>
                  simp [mkRejectedPlan] at h
      · simp [hs, mkRejectedPlan] at h
  · have hff : hasAvx2Fma spec.hostFeatures = false := Bool.eq_false_iff.mpr hf
    simp [hff, mkRejectedPlan] at h

theorem plan_vectorized_cryptosafe_doit_safe {spec : LoopPlanSpec}
    (hcs : spec.cryptosafe = true)
    (h : (planAvx2VectorLoop spec).status = .vectorized) :
    ∀ op ∈ (planAvx2VectorLoop spec).insts, avx2OpIsDoitSafe op = true := by
  unfold planAvx2VectorLoop at h ⊢
  by_cases hf : hasAvx2Fma spec.hostFeatures = true
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hd : spec.hasLoopDep = true
    · simp [hd, mkRejectedPlan] at h
    · have hdf : spec.hasLoopDep = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hs : spec.strideElems = 1
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ht : spec.tripCount < 4
        · simp [ht, mkRejectedPlan] at h
        · simp only [ht, ↓reduceIte] at h ⊢
          by_cases he : spec.irOps.isEmpty = true
          · simp [he, mkRejectedPlan] at h
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rw [hcs] at h ⊢
            cases hrec : buildComputeOps spec.elemTy true spec.irOps with
            | mk compOps rest =>
              cases rest with
              | mk usesFma st =>
                simp only [hrec] at h ⊢
                cases st with
                | vectorized =>
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  have hcomp := buildComputeOps_doit_safe hrec
                  intro op hop
                  have hld : avx2OpIsDoitSafe (match spec.elemTy with | .f64 => .vmovupdLoad | .i64 => .vmovdquLoad) = true := by
                    cases spec.elemTy <;> rfl
                  have hst : avx2OpIsDoitSafe (match spec.elemTy with | .f64 => .vmovupdStore | .i64 => .vmovdquStore) = true := by
                    cases spec.elemTy <;> rfl
                  split at hop <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
                  · rcases hop with (((rfl | rfl) | hmem) | hstMem) | rfl
                    · exact hld
                    · exact hld
                    · exact hcomp op hmem
                    · split at hstMem
                      · simp only [List.mem_singleton] at hstMem; rw [hstMem]; exact hst
                      · cases hstMem
                    · rfl
                  · rcases hop with ((rfl | rfl) | hmem) | hstMem
                    · exact hld
                    · exact hld
                    · exact hcomp op hmem
                    · split at hstMem
                      · simp only [List.mem_singleton] at hstMem; rw [hstMem]; exact hst
                      · cases hstMem
                | rejectedFeatures | rejectedCryptosafe | rejectedTripCount
                | rejectedStride | rejectedDependency | rejectedUnsupportedOp =>
                  simp [mkRejectedPlan] at h
      · simp [hs, mkRejectedPlan] at h
  · have hff : hasAvx2Fma spec.hostFeatures = false := Bool.eq_false_iff.mpr hf
    simp [hff, mkRejectedPlan] at h

/-- Strict-IEEE vs FMA-contraction lowering policy mirroring `x64_fp_lower.zed` and
    `simd_avx2_lower.zed`. Under `strictIeee = true` or `cryptosafe = true`, `mulAdd` MUST
    lower to separate `vmulpd + vaddpd` (two roundings, bit-exact with scalar `fmul + fadd`). -/
inductive FmaLoweringMode where
  | strictTwoStep   -- `vmulpd` then `vaddpd` (bit-exact with scalar `fmul + fadd`)
  | fusedFma231     -- `vfmadd231pd` (single rounding; permitted only if `!strictIeee && !cryptosafe && hasAvx2Fma`)
  deriving DecidableEq, Repr

def selectFmaLowering (strictIeee cryptosafe : Bool) (feats : FeatMask) : FmaLoweringMode :=
  if !strictIeee && !cryptosafe && hasAvx2Fma feats then .fusedFma231 else .strictTwoStep

theorem strict_ieee_never_contracts_fma (cryptosafe : Bool) (feats : FeatMask) :
    selectFmaLowering true cryptosafe feats = .strictTwoStep := rfl

theorem cryptosafe_never_contracts_fma (strictIeee : Bool) (feats : FeatMask) :
    selectFmaLowering strictIeee true feats = .strictTwoStep := by
  unfold selectFmaLowering
  cases strictIeee <;> rfl

theorem strict_mulAdd_lane_exact (alu : Avx2Alu) (acc a b : Ymm) (k : Lane) :
    (vaddpd alu acc (vmulpd alu a b)).get k = alu.fadd (acc.get k) (alu.fmul (a.get k) (b.get k)) := by
  simp [vaddpd_get, vmulpd_get]


/-! ============================================================================
    Part 4: Operational Semantics & Bit-Exact Equivalence for 4-Wide Kernels
    ============================================================================ -/

/-! ### 4.1 Two-Pointer Store Kernels (`axpyF64`, `scaleF64`, `mapSqrtF64`) -/

/-- Elementwise strict-IEEE AXPY operation: `y' = fadd y (fmul alpha x)`. -/
def axpyStrictF64Op (alu : Avx2Alu) (alpha : Word64) (y x : Word64) : Word64 :=
  alu.fadd y (alu.fmul alpha x)

/-- Elementwise FMA AXPY operation: `y' = fma alpha x y`. -/
def axpyFmaF64Op (alu : Avx2Alu) (alpha : Word64) (y x : Word64) : Word64 :=
  alu.fma alpha x y

/-- Elementwise scale operation: `y' = fmul alpha x`. -/
def scaleF64Op (alu : Avx2Alu) (alpha : Word64) (_y x : Word64) : Word64 :=
  alu.fmul alpha x

/-- Elementwise square-root map operation: `y' = fsqrt x`. -/
def mapSqrtF64Op (alu : Avx2Alu) (_y x : Word64) : Word64 :=
  alu.fsqrt x

theorem axpyStrictF64Op_vec_eq (alu : Avx2Alu) (alpha : Word64) (vy vx : Ymm) :
    Ymm.zipWith (axpyStrictF64Op alu alpha) vy vx =
      vaddpd alu vy (vmulpd alu (Ymm.broadcast alpha) vx) := by
  apply Ymm.ext
  intro k
  simp [axpyStrictF64Op, vaddpd_get, vmulpd_get]

theorem axpyFmaF64Op_vec_eq (alu : Avx2Alu) (alpha : Word64) (vy vx : Ymm) :
    Ymm.zipWith (axpyFmaF64Op alu alpha) vy vx =
      vfmadd231pd alu vy (Ymm.broadcast alpha) vx := by
  apply Ymm.ext
  intro k
  simp [axpyFmaF64Op, vfmadd231pd_get]

theorem scaleF64Op_vec_eq (alu : Avx2Alu) (alpha : Word64) (vy vx : Ymm) :
    Ymm.zipWith (scaleF64Op alu alpha) vy vx =
      vmulpd alu (Ymm.broadcast alpha) vx := by
  apply Ymm.ext
  intro k
  simp [scaleF64Op, vmulpd_get]

theorem mapSqrtF64Op_vec_eq (alu : Avx2Alu) (vy vx : Ymm) :
    Ymm.zipWith (mapSqrtF64Op alu) vy vx = vsqrtpd alu vx := by
  apply Ymm.ext
  intro k
  simp [mapSqrtF64Op, vsqrtpd_get]

/-- Single scalar step of a 2-pointer store kernel: `dst[0] := f(dst[0], src[0])`. -/
def execMap2Step (f : Word64 → Word64 → Word64) (dst src : Nat) (m : Mem) : Option Mem := do
  let y ← memLoad m dst
  let x ← memLoad m src
  memStore m dst (f y x)

/-- Strided scalar loop for a 2-pointer store kernel (unit stride is `stride = 1`). -/
def execMap2ScalarStrided (f : Word64 → Word64 → Word64) (stride : Nat) :
    Nat → Nat → Nat → Mem → Option Mem
  | 0, _, _, m => some m
  | n + 1, dst, src, m => do
    let m' ← execMap2Step f dst src m
    execMap2ScalarStrided f stride n (dst + stride) (src + stride) m'

/-- Unit-stride scalar reference semantics for a 2-pointer store kernel. -/
def execMap2Scalar (f : Word64 → Word64 → Word64) (n dst src : Nat) (m : Mem) : Option Mem :=
  execMap2ScalarStrided f 1 n dst src m

/-- Single 4-wide AVX2 vector step of a 2-pointer store kernel (`vmovupd` load + compute + store). -/
def execMap2Vec4Step (f : Word64 → Word64 → Word64) (dst src : Nat) (m : Mem) : Option Mem := do
  let vy ← vecLoad4 m dst
  let vx ← vecLoad4 m src
  vecStore4 m dst (Ymm.zipWith f vy vx)

/-- Main 4-wide AVX2 vector loop (`q` iterations advancing `dst` and `src` by 4 elements = 32 bytes). -/
def execMap2VecMain (f : Word64 → Word64 → Word64) : Nat → Nat → Nat → Mem → Option Mem
  | 0, _, _, m => some m
  | q + 1, dst, src, m => do
    let m' ← execMap2Vec4Step f dst src m
    execMap2VecMain f q (dst + 4) (src + 4) m'

/-- Complete lowered 2-pointer AVX2 kernel mirroring `emit_2p_store` in `simd_avx2_lower.zed`:
    runtime trip check (`n < 4`) + runtime forward-overlap alias check (`alias_chk`),
    followed by `q = n / 4` vector iterations and `r = n % 4` scalar epilogue iterations. -/
def execMap2VecWithEpilogue (f : Word64 → Word64 → Word64) (n dst src : Nat) (m : Mem) : Option Mem :=
  if n < 4 || !aliasChkElems dst src then
    execMap2Scalar f n dst src m
  else do
    let q := n / 4
    let r := n % 4
    let m1 ← execMap2VecMain f q dst src m
    execMap2Scalar f r (dst + 4 * q) (src + 4 * q) m1

theorem execMap2Step_length {f : Word64 → Word64 → Word64} {dst src : Nat} {m m' : Mem}
    (h : execMap2Step f dst src m = some m') : m'.length = m.length := by
  unfold execMap2Step at h
  cases hy : memLoad m dst with
  | none => simp [hy] at h
  | some y =>
    cases hx : memLoad m src with
    | none => simp [hy, hx] at h
    | some x =>
      simp [hy, hx] at h
      exact memStore_length h

theorem execMap2Scalar_length {f : Word64 → Word64 → Word64} {n dst src : Nat} {m m' : Mem}
    (h : execMap2Scalar f n dst src m = some m') : m'.length = m.length := by
  unfold execMap2Scalar at h
  induction n generalizing dst src m with
  | zero =>
    simp [execMap2ScalarStrided] at h
    cases h; rfl
  | succ k ih =>
    simp only [execMap2ScalarStrided, bind, Option.bind] at h
    cases hs : execMap2Step f dst src m with
    | none => simp [hs] at h
    | some m1 =>
      simp [hs] at h
      rw [ih h, execMap2Step_length hs]

theorem execMap2Scalar_add (f : Word64 → Word64 → Word64) (a b dst src : Nat) (m : Mem) :
    execMap2Scalar f (a + b) dst src m =
      (execMap2Scalar f a dst src m).bind (fun m1 => execMap2Scalar f b (dst + a) (src + a) m1) := by
  unfold execMap2Scalar
  induction a generalizing dst src m with
  | zero =>
    simp [execMap2ScalarStrided]
  | succ k ih =>
    have hsucc : k + 1 + b = (k + b) + 1 := by omega
    rw [hsucc]
    simp only [execMap2ScalarStrided]
    cases hs : execMap2Step f dst src m with
    | none => rfl
    | some m1 =>
      change execMap2ScalarStrided f 1 (k + b) (dst + 1) (src + 1) m1 =
        (execMap2ScalarStrided f 1 k (dst + 1) (src + 1) m1).bind
          (fun m1 => execMap2ScalarStrided f 1 b (dst + (k + 1)) (src + (k + 1)) m1)
      rw [ih (dst + 1) (src + 1) m1]
      have hd : dst + 1 + k = dst + (k + 1) := by omega
      have hsr : src + 1 + k = src + (k + 1) := by omega
      rw [hd, hsr]

theorem execMap2Scalar_progress (f : Word64 → Word64 → Word64) (n dst src : Nat) (m : Mem)
    (hd : dst + n ≤ m.length) (hs : src + n ≤ m.length) :
    ∃ m', execMap2Scalar f n dst src m = some m' ∧ m'.length = m.length := by
  unfold execMap2Scalar
  induction n generalizing dst src m with
  | zero =>
    exact ⟨m, rfl, rfl⟩
  | succ k ih =>
    have hd0 : dst < m.length := by omega
    have hs0 : src < m.length := by omega
    obtain ⟨y, hy⟩ := (memLoad_some_iff m dst).mpr hd0
    obtain ⟨x, hx⟩ := (memLoad_some_iff m src).mpr hs0
    obtain ⟨m1, hm1⟩ := (memStore_some_iff m dst (f y x)).mpr hd0
    have hl1 : m1.length = m.length := memStore_length hm1
    have hstep : execMap2Step f dst src m = some m1 := by
      unfold execMap2Step
      simp [hy, hx, hm1]
    obtain ⟨m', hm', hlen⟩ := ih (dst + 1) (src + 1) m1 (by omega) (by omega)
    refine ⟨m', ?_, by omega⟩
    simp [execMap2ScalarStrided, hstep, hm']

theorem execMap2Scalar_frame {f : Word64 → Word64 → Word64} {n dst src addr : Nat} {m m' : Mem}
    (h : execMap2Scalar f n dst src m = some m')
    (hout : addr < dst ∨ dst + n ≤ addr) :
    memLoad m' addr = memLoad m addr := by
  unfold execMap2Scalar at h
  induction n generalizing dst src m with
  | zero =>
    simp [execMap2ScalarStrided] at h
    cases h; rfl
  | succ k ih =>
    simp only [execMap2ScalarStrided, bind, Option.bind] at h
    cases hst : execMap2Step f dst src m with
    | none => simp [hst] at h
    | some m1 =>
      simp [hst] at h
      have h1 := ih h (by omega)
      rw [h1]
      unfold execMap2Step at hst
      cases hy : memLoad m dst with
      | none => simp [hy] at hst
      | some y =>
        cases hx : memLoad m src with
        | none => simp [hy, hx] at hst
        | some x =>
          simp [hy, hx] at hst
          exact memLoad_memStore_ne hst (by omega)

/-- Fundamental 4-lane lockstep theorem for 2-pointer store kernels:
    Under `NoForwardOverlap4 dst src`, one 4-wide AVX2 vector step (`vecLoad4 + zipWith + vecStore4`)
    is bit-for-bit identical (both on success and on OOB trap) to 4 sequential scalar iterations! -/
theorem map2_vec4_step_eq_four_scalar (f : Word64 → Word64 → Word64) (dst src : Nat) (m : Mem)
    (halias : NoForwardOverlap4 dst src) :
    execMap2Vec4Step f dst src m = execMap2Scalar f 4 dst src m := by
  by_cases hbounds : dst + 4 ≤ m.length ∧ src + 4 ≤ m.length
  · rcases hbounds with ⟨hd, hs⟩
    obtain ⟨y0, hy0⟩ := (memLoad_some_iff m dst).mpr (by omega)
    obtain ⟨y1, hy1⟩ := (memLoad_some_iff m (dst + 1)).mpr (by omega)
    obtain ⟨y2, hy2⟩ := (memLoad_some_iff m (dst + 2)).mpr (by omega)
    obtain ⟨y3, hy3⟩ := (memLoad_some_iff m (dst + 3)).mpr (by omega)
    obtain ⟨x0, hx0⟩ := (memLoad_some_iff m src).mpr (by omega)
    obtain ⟨x1, hx1⟩ := (memLoad_some_iff m (src + 1)).mpr (by omega)
    obtain ⟨x2, hx2⟩ := (memLoad_some_iff m (src + 2)).mpr (by omega)
    obtain ⟨x3, hx3⟩ := (memLoad_some_iff m (src + 3)).mpr (by omega)
    obtain ⟨m1, hm1⟩ := (memStore_some_iff m dst (f y0 x0)).mpr (by omega)
    have hl1 := memStore_length hm1
    obtain ⟨m2, hm2⟩ := (memStore_some_iff m1 (dst + 1) (f y1 x1)).mpr (by omega)
    have hl2 := memStore_length hm2
    obtain ⟨m3, hm3⟩ := (memStore_some_iff m2 (dst + 2) (f y2 x2)).mpr (by omega)
    have hl3 := memStore_length hm3
    obtain ⟨m4, hm4⟩ := (memStore_some_iff m3 (dst + 3) (f y3 x3)).mpr (by omega)
    -- Commutation of earlier dst writes past later dst and src reads using NoForwardOverlap4
    have h_ne01 : dst ≠ src + 1 := by
      have := noForwardOverlap4_earlier_store_ne_later_load halias (j := 0) (k := 1) (by omega) (by omega)
      omega
    have h_ne02 : dst ≠ src + 2 := by
      have := noForwardOverlap4_earlier_store_ne_later_load halias (j := 0) (k := 2) (by omega) (by omega)
      omega
    have h_ne12 : dst + 1 ≠ src + 2 :=
      noForwardOverlap4_earlier_store_ne_later_load halias (j := 1) (k := 2) (by omega) (by omega)
    have h_ne03 : dst ≠ src + 3 := by
      have := noForwardOverlap4_earlier_store_ne_later_load halias (j := 0) (k := 3) (by omega) (by omega)
      omega
    have h_ne13 : dst + 1 ≠ src + 3 :=
      noForwardOverlap4_earlier_store_ne_later_load halias (j := 1) (k := 3) (by omega) (by omega)
    have h_ne23 : dst + 2 ≠ src + 3 :=
      noForwardOverlap4_earlier_store_ne_later_load halias (j := 2) (k := 3) (by omega) (by omega)
    -- Loads in m1, m2, m3 match original m
    have hy1' : memLoad m1 (dst + 1) = some y1 := by rw [memLoad_memStore_ne hm1 (by omega), hy1]
    have hx1' : memLoad m1 (src + 1) = some x1 := by rw [memLoad_memStore_ne hm1 h_ne01, hx1]
    have hy2' : memLoad m2 (dst + 2) = some y2 := by
      rw [memLoad_memStore_ne hm2 (by omega), memLoad_memStore_ne hm1 (by omega), hy2]
    have hx2' : memLoad m2 (src + 2) = some x2 := by
      rw [memLoad_memStore_ne hm2 h_ne12, memLoad_memStore_ne hm1 h_ne02, hx2]
    have hy3' : memLoad m3 (dst + 3) = some y3 := by
      rw [memLoad_memStore_ne hm3 (by omega), memLoad_memStore_ne hm2 (by omega),
          memLoad_memStore_ne hm1 (by omega), hy3]
    have hx3' : memLoad m3 (src + 3) = some x3 := by
      rw [memLoad_memStore_ne hm3 h_ne23, memLoad_memStore_ne hm2 h_ne13,
          memLoad_memStore_ne hm1 h_ne03, hx3]
    -- Both sides evaluate to `some m4`
    have hvec : execMap2Vec4Step f dst src m = some m4 := by
      unfold execMap2Vec4Step vecLoad4 vecStore4
      simp [hy0, hy1, hy2, hy3, hx0, hx1, hx2, hx3, Ymm.zipWith, hm1, hm2, hm3, hm4]
    have hsc : execMap2Scalar f 4 dst src m = some m4 := by
      simp [execMap2Scalar, execMap2ScalarStrided, execMap2Step,
            hy0, hx0, hm1, hy1', hx1', hm2, hy2', hx2', hm3, hy3', hx3', hm4, Nat.add_assoc]
    rw [hvec, hsc]
  · -- Out of bounds: both sides return `none`
    have hvecNone : execMap2Vec4Step f dst src m = none := by
      unfold execMap2Vec4Step
      by_cases hd : dst + 4 ≤ m.length
      · have hs : ¬ (src + 4 ≤ m.length) := fun h => hbounds ⟨hd, h⟩
        cases hvy : vecLoad4 m dst with
        | none => rfl
        | some vy =>
          have hvx : vecLoad4 m src = none := by
            cases h : vecLoad4 m src with
            | none => rfl
            | some vx => exact False.elim (hs ((vecLoad4_some_iff m src).mp ⟨vx, h⟩))
          simp [hvx]
      · have hvy : vecLoad4 m dst = none := by
          cases h : vecLoad4 m dst with
          | none => rfl
          | some vy => exact False.elim (hd ((vecLoad4_some_iff m dst).mp ⟨vy, h⟩))
        simp [hvy]
    have hscNone : execMap2Scalar f 4 dst src m = none := by
      cases h : execMap2Scalar f 4 dst src m with
      | none => rfl
      | some m4 =>
        exfalso
        simp only [execMap2Scalar, execMap2ScalarStrided, bind, Option.bind] at h
        cases s0 : execMap2Step f dst src m with
        | none => simp [s0] at h
        | some m1 =>
          simp only [s0] at h
          cases s1 : execMap2Step f (dst + 1) (src + 1) m1 with
          | none => simp [s1] at h
          | some m2 =>
            simp only [s1] at h
            cases s2 : execMap2Step f (dst + 1 + 1) (src + 1 + 1) m2 with
            | none => simp [s2] at h
            | some m3 =>
              simp only [s2] at h
              cases s3 : execMap2Step f (dst + 1 + 1 + 1) (src + 1 + 1 + 1) m3 with
              | none => simp [s3] at h
              | some m4' =>
                have hl1 := execMap2Step_length s0
                have hl2 := execMap2Step_length s1
                have hl3 := execMap2Step_length s2
                unfold execMap2Step at s3
                cases hy : memLoad m3 (dst + 1 + 1 + 1) with
                | none => simp [hy] at s3
                | some y =>
                  cases hx : memLoad m3 (src + 1 + 1 + 1) with
                  | none => simp [hy, hx] at s3
                  | some x =>
                    have hltD := (memLoad_some_iff m3 (dst + 1 + 1 + 1)).mp ⟨y, hy⟩
                    have hltS := (memLoad_some_iff m3 (src + 1 + 1 + 1)).mp ⟨x, hx⟩
                    exact hbounds ⟨by omega, by omega⟩
    rw [hvecNone, hscNone]

theorem execMap2VecMain_eq_scalar (f : Word64 → Word64 → Word64) (q dst src : Nat) (m : Mem)
    (halias : NoForwardOverlap4 dst src) :
    execMap2VecMain f q dst src m = execMap2Scalar f (4 * q) dst src m := by
  induction q generalizing dst src m with
  | zero =>
    simp [execMap2VecMain, execMap2Scalar, execMap2ScalarStrided]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, execMap2Scalar_add]
    simp only [execMap2VecMain, bind, Option.bind]
    rw [map2_vec4_step_eq_four_scalar f dst src m halias]
    cases hstep : execMap2Scalar f 4 dst src m with
    | none => rfl
    | some m1 =>
      have halias' : NoForwardOverlap4 (dst + 4) (src + 4) := by
        unfold NoForwardOverlap4 at halias ⊢; omega
      exact ih (dst + 4) (src + 4) m1 halias'

/-- MAIN THEOREM (2-Pointer Store Kernels: `axpyF64`, `scaleF64`, `mapSqrtF64`):
    The runtime-guarded 4-wide AVX2 main loop + scalar epilogue (`emit_2p_store`) is
    bit-for-bit semantically equivalent to scalar execution for ALL trip counts `n`,
    ALL pointer configurations `dst, src`, and ALL memory states `m`! -/
theorem map2_vec_with_epilogue_sound (f : Word64 → Word64 → Word64) (n dst src : Nat) (m : Mem) :
    execMap2VecWithEpilogue f n dst src m = execMap2Scalar f n dst src m := by
  unfold execMap2VecWithEpilogue
  by_cases hguard : (n < 4 || !aliasChkElems dst src) = true
  · simp [hguard]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have haliasBool : aliasChkElems dst src = true := by
      cases hc : aliasChkElems dst src with
      | true => rfl
      | false =>
        simp [hc] at hguard
    have halias : NoForwardOverlap4 dst src := (aliasChkElems_eq_true_iff dst src).mp haliasBool
    change (execMap2VecMain f (n / 4) dst src m).bind
      (fun m1 => execMap2Scalar f (n % 4) (dst + 4 * (n / 4)) (src + 4 * (n / 4)) m1) =
      execMap2Scalar f n dst src m
    rw [execMap2VecMain_eq_scalar f (n / 4) dst src m halias]
    rw [← execMap2Scalar_add f (4 * (n / 4)) (n % 4) dst src m]
    have hsplit : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    rw [hsplit]

/-! ### 4.2 Three-Pointer Store Kernels (`mapAdd/Sub/Mul/DivF64`, `scaleAddF64`, `mapAdd/Sub/XorI64`) -/

/-- Elementwise 3-pointer operations (`f64x4` & `i64x4`). -/
def mapAddF64Op (alu : Avx2Alu) (a b : Word64) : Word64 := alu.fadd a b
def mapSubF64Op (alu : Avx2Alu) (a b : Word64) : Word64 := alu.fsub a b
def mapMulF64Op (alu : Avx2Alu) (a b : Word64) : Word64 := alu.fmul a b
def mapDivF64Op (alu : Avx2Alu) (a b : Word64) : Word64 := alu.fdiv a b
def scaleAddStrictF64Op (alu : Avx2Alu) (alpha a b : Word64) : Word64 := alu.fadd a (alu.fmul alpha b)
def mapAddI64Op (a b : Word64) : Word64 := i64Add a b
def mapSubI64Op (a b : Word64) : Word64 := i64Sub a b
def mapXorI64Op (a b : Word64) : Word64 := i64Xor a b

theorem mapAddI64Op_vec_eq (va vb : Ymm) :
    Ymm.zipWith mapAddI64Op va vb = vpaddq va vb := rfl

theorem mapSubI64Op_vec_eq (va vb : Ymm) :
    Ymm.zipWith mapSubI64Op va vb = vpsubq va vb := rfl

theorem mapXorI64Op_vec_eq (va vb : Ymm) :
    Ymm.zipWith mapXorI64Op va vb = vpxor va vb := rfl

theorem scaleAddStrictF64Op_vec_eq (alu : Avx2Alu) (alpha : Word64) (va vb : Ymm) :
    Ymm.zipWith (scaleAddStrictF64Op alu alpha) va vb =
      vaddpd alu va (vmulpd alu (Ymm.broadcast alpha) vb) := by
  apply Ymm.ext
  intro k
  simp [scaleAddStrictF64Op, vaddpd_get, vmulpd_get]

/-- Single scalar step of a 3-pointer store kernel: `dst[0] := g(a[0], b[0])`. -/
def execMap3Step (g : Word64 → Word64 → Word64) (dst a b : Nat) (m : Mem) : Option Mem := do
  let va ← memLoad m a
  let vb ← memLoad m b
  memStore m dst (g va vb)

/-- Strided scalar loop for a 3-pointer store kernel. -/
def execMap3ScalarStrided (g : Word64 → Word64 → Word64) (stride : Nat) :
    Nat → Nat → Nat → Nat → Mem → Option Mem
  | 0, _, _, _, m => some m
  | n + 1, dst, a, b, m => do
    let m' ← execMap3Step g dst a b m
    execMap3ScalarStrided g stride n (dst + stride) (a + stride) (b + stride) m'

/-- Unit-stride scalar reference semantics for a 3-pointer store kernel. -/
def execMap3Scalar (g : Word64 → Word64 → Word64) (n dst a b : Nat) (m : Mem) : Option Mem :=
  execMap3ScalarStrided g 1 n dst a b m

/-- Single 4-wide AVX2 vector step of a 3-pointer store kernel. -/
def execMap3Vec4Step (g : Word64 → Word64 → Word64) (dst a b : Nat) (m : Mem) : Option Mem := do
  let va ← vecLoad4 m a
  let vb ← vecLoad4 m b
  vecStore4 m dst (Ymm.zipWith g va vb)

/-- Main 4-wide AVX2 vector loop for 3-pointer store kernels. -/
def execMap3VecMain (g : Word64 → Word64 → Word64) : Nat → Nat → Nat → Nat → Mem → Option Mem
  | 0, _, _, _, m => some m
  | q + 1, dst, a, b, m => do
    let m' ← execMap3Vec4Step g dst a b m
    execMap3VecMain g q (dst + 4) (a + 4) (b + 4) m'

/-- Complete lowered 3-pointer AVX2 kernel mirroring `emit_3p_store` in `simd_avx2_lower.zed`:
    runtime trip check (`n < 4`) + dual `alias_chk` (`aliasChkElems dst a && aliasChkElems dst b`),
    followed by `q = n / 4` vector iterations and `r = n % 4` scalar epilogue iterations. -/
def execMap3VecWithEpilogue (g : Word64 → Word64 → Word64) (n dst a b : Nat) (m : Mem) : Option Mem :=
  if n < 4 || !aliasChkElems dst a || !aliasChkElems dst b then
    execMap3Scalar g n dst a b m
  else do
    let q := n / 4
    let r := n % 4
    let m1 ← execMap3VecMain g q dst a b m
    execMap3Scalar g r (dst + 4 * q) (a + 4 * q) (b + 4 * q) m1

theorem execMap3Step_length {g : Word64 → Word64 → Word64} {dst a b : Nat} {m m' : Mem}
    (h : execMap3Step g dst a b m = some m') : m'.length = m.length := by
  unfold execMap3Step at h
  cases ha : memLoad m a with
  | none => simp [ha] at h
  | some va =>
    cases hb : memLoad m b with
    | none => simp [ha, hb] at h
    | some vb =>
      simp [ha, hb] at h
      exact memStore_length h

theorem execMap3Scalar_add (g : Word64 → Word64 → Word64) (n1 n2 dst a b : Nat) (m : Mem) :
    execMap3Scalar g (n1 + n2) dst a b m =
      (execMap3Scalar g n1 dst a b m).bind
        (fun m1 => execMap3Scalar g n2 (dst + n1) (a + n1) (b + n1) m1) := by
  unfold execMap3Scalar
  induction n1 generalizing dst a b m with
  | zero =>
    simp [execMap3ScalarStrided]
  | succ k ih =>
    have hsucc : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hsucc]
    simp only [execMap3ScalarStrided]
    cases hs : execMap3Step g dst a b m with
    | none => rfl
    | some m1 =>
      change execMap3ScalarStrided g 1 (k + n2) (dst + 1) (a + 1) (b + 1) m1 =
        (execMap3ScalarStrided g 1 k (dst + 1) (a + 1) (b + 1) m1).bind
          (fun m1 => execMap3ScalarStrided g 1 n2 (dst + (k + 1)) (a + (k + 1)) (b + (k + 1)) m1)
      rw [ih (dst + 1) (a + 1) (b + 1) m1]
      have hd : dst + 1 + k = dst + (k + 1) := by omega
      have ha : a + 1 + k = a + (k + 1) := by omega
      have hb : b + 1 + k = b + (k + 1) := by omega
      rw [hd, ha, hb]

theorem map3_vec4_step_eq_four_scalar (g : Word64 → Word64 → Word64) (dst a b : Nat) (m : Mem)
    (haliasA : NoForwardOverlap4 dst a) (haliasB : NoForwardOverlap4 dst b) :
    execMap3Vec4Step g dst a b m = execMap3Scalar g 4 dst a b m := by
  by_cases hbounds : dst + 4 ≤ m.length ∧ a + 4 ≤ m.length ∧ b + 4 ≤ m.length
  · rcases hbounds with ⟨hd, ha, hb⟩
    obtain ⟨a0, ha0⟩ := (memLoad_some_iff m a).mpr (by omega)
    obtain ⟨a1, ha1⟩ := (memLoad_some_iff m (a + 1)).mpr (by omega)
    obtain ⟨a2, ha2⟩ := (memLoad_some_iff m (a + 2)).mpr (by omega)
    obtain ⟨a3, ha3⟩ := (memLoad_some_iff m (a + 3)).mpr (by omega)
    obtain ⟨b0, hb0⟩ := (memLoad_some_iff m b).mpr (by omega)
    obtain ⟨b1, hb1⟩ := (memLoad_some_iff m (b + 1)).mpr (by omega)
    obtain ⟨b2, hb2⟩ := (memLoad_some_iff m (b + 2)).mpr (by omega)
    obtain ⟨b3, hb3⟩ := (memLoad_some_iff m (b + 3)).mpr (by omega)
    obtain ⟨m1, hm1⟩ := (memStore_some_iff m dst (g a0 b0)).mpr (by omega)
    have hl1 := memStore_length hm1
    obtain ⟨m2, hm2⟩ := (memStore_some_iff m1 (dst + 1) (g a1 b1)).mpr (by omega)
    have hl2 := memStore_length hm2
    obtain ⟨m3, hm3⟩ := (memStore_some_iff m2 (dst + 2) (g a2 b2)).mpr (by omega)
    have hl3 := memStore_length hm3
    obtain ⟨m4, hm4⟩ := (memStore_some_iff m3 (dst + 3) (g a3 b3)).mpr (by omega)
    -- Non-collision for `a`
    have ha01 : dst ≠ a + 1 := by
      have := noForwardOverlap4_earlier_store_ne_later_load haliasA (j := 0) (k := 1) (by omega) (by omega); omega
    have ha02 : dst ≠ a + 2 := by
      have := noForwardOverlap4_earlier_store_ne_later_load haliasA (j := 0) (k := 2) (by omega) (by omega); omega
    have ha12 : dst + 1 ≠ a + 2 :=
      noForwardOverlap4_earlier_store_ne_later_load haliasA (j := 1) (k := 2) (by omega) (by omega)
    have ha03 : dst ≠ a + 3 := by
      have := noForwardOverlap4_earlier_store_ne_later_load haliasA (j := 0) (k := 3) (by omega) (by omega); omega
    have ha13 : dst + 1 ≠ a + 3 :=
      noForwardOverlap4_earlier_store_ne_later_load haliasA (j := 1) (k := 3) (by omega) (by omega)
    have ha23 : dst + 2 ≠ a + 3 :=
      noForwardOverlap4_earlier_store_ne_later_load haliasA (j := 2) (k := 3) (by omega) (by omega)
    -- Non-collision for `b`
    have hb01 : dst ≠ b + 1 := by
      have := noForwardOverlap4_earlier_store_ne_later_load haliasB (j := 0) (k := 1) (by omega) (by omega); omega
    have hb02 : dst ≠ b + 2 := by
      have := noForwardOverlap4_earlier_store_ne_later_load haliasB (j := 0) (k := 2) (by omega) (by omega); omega
    have hb12 : dst + 1 ≠ b + 2 :=
      noForwardOverlap4_earlier_store_ne_later_load haliasB (j := 1) (k := 2) (by omega) (by omega)
    have hb03 : dst ≠ b + 3 := by
      have := noForwardOverlap4_earlier_store_ne_later_load haliasB (j := 0) (k := 3) (by omega) (by omega); omega
    have hb13 : dst + 1 ≠ b + 3 :=
      noForwardOverlap4_earlier_store_ne_later_load haliasB (j := 1) (k := 3) (by omega) (by omega)
    have hb23 : dst + 2 ≠ b + 3 :=
      noForwardOverlap4_earlier_store_ne_later_load haliasB (j := 2) (k := 3) (by omega) (by omega)
    -- Commuted loads
    have ha1' : memLoad m1 (a + 1) = some a1 := by rw [memLoad_memStore_ne hm1 ha01, ha1]
    have hb1' : memLoad m1 (b + 1) = some b1 := by rw [memLoad_memStore_ne hm1 hb01, hb1]
    have ha2' : memLoad m2 (a + 2) = some a2 := by
      rw [memLoad_memStore_ne hm2 ha12, memLoad_memStore_ne hm1 ha02, ha2]
    have hb2' : memLoad m2 (b + 2) = some b2 := by
      rw [memLoad_memStore_ne hm2 hb12, memLoad_memStore_ne hm1 hb02, hb2]
    have ha3' : memLoad m3 (a + 3) = some a3 := by
      rw [memLoad_memStore_ne hm3 ha23, memLoad_memStore_ne hm2 ha13, memLoad_memStore_ne hm1 ha03, ha3]
    have hb3' : memLoad m3 (b + 3) = some b3 := by
      rw [memLoad_memStore_ne hm3 hb23, memLoad_memStore_ne hm2 hb13, memLoad_memStore_ne hm1 hb03, hb3]
    have hvec : execMap3Vec4Step g dst a b m = some m4 := by
      unfold execMap3Vec4Step vecLoad4 vecStore4
      simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, Ymm.zipWith, hm1, hm2, hm3, hm4]
    have hsc : execMap3Scalar g 4 dst a b m = some m4 := by
      simp [execMap3Scalar, execMap3ScalarStrided, execMap3Step,
            ha0, hb0, hm1, ha1', hb1', hm2, ha2', hb2', hm3, ha3', hb3', hm4, Nat.add_assoc]
    rw [hvec, hsc]
  · have hvecNone : execMap3Vec4Step g dst a b m = none := by
      unfold execMap3Vec4Step
      cases hva : vecLoad4 m a with
      | none => rfl
      | some va =>
        cases hvb : vecLoad4 m b with
        | none => rfl
        | some vb =>
          have ha : a + 4 ≤ m.length := (vecLoad4_some_iff m a).mp ⟨va, hva⟩
          have hb : b + 4 ≤ m.length := (vecLoad4_some_iff m b).mp ⟨vb, hvb⟩
          have hd : ¬ (dst + 4 ≤ m.length) := fun h => hbounds ⟨h, ha, hb⟩
          simp only [bind, Option.bind]
          cases hst : vecStore4 m dst (Ymm.zipWith g va vb) with
          | none => rfl
          | some m' => exact False.elim (hd ((vecStore4_some_iff m dst _).mp ⟨m', hst⟩))
    have hscNone : execMap3Scalar g 4 dst a b m = none := by
      cases h : execMap3Scalar g 4 dst a b m with
      | none => rfl
      | some m4 =>
        exfalso
        simp only [execMap3Scalar, execMap3ScalarStrided, bind, Option.bind] at h
        cases s0 : execMap3Step g dst a b m with
        | none => simp [s0] at h
        | some m1 =>
          simp only [s0] at h
          cases s1 : execMap3Step g (dst + 1) (a + 1) (b + 1) m1 with
          | none => simp [s1] at h
          | some m2 =>
            simp only [s1] at h
            cases s2 : execMap3Step g (dst + 1 + 1) (a + 1 + 1) (b + 1 + 1) m2 with
            | none => simp [s2] at h
            | some m3 =>
              simp only [s2] at h
              cases s3 : execMap3Step g (dst + 1 + 1 + 1) (a + 1 + 1 + 1) (b + 1 + 1 + 1) m3 with
              | none => simp [s3] at h
              | some m4' =>
                have hl1 := execMap3Step_length s0
                have hl2 := execMap3Step_length s1
                have hl3 := execMap3Step_length s2
                unfold execMap3Step at s3
                cases ha : memLoad m3 (a + 1 + 1 + 1) with
                | none => simp [ha] at s3
                | some va =>
                  cases hb : memLoad m3 (b + 1 + 1 + 1) with
                  | none => simp [ha, hb] at s3
                  | some vb =>
                    simp only [ha, hb, bind, Option.bind] at s3
                    have hltA := (memLoad_some_iff m3 (a + 1 + 1 + 1)).mp ⟨va, ha⟩
                    have hltB := (memLoad_some_iff m3 (b + 1 + 1 + 1)).mp ⟨vb, hb⟩
                    have hltD := (memStore_some_iff m3 (dst + 1 + 1 + 1) (g va vb)).mp ⟨m4', s3⟩
                    exact hbounds ⟨by omega, by omega, by omega⟩
    rw [hvecNone, hscNone]

theorem execMap3VecMain_eq_scalar (g : Word64 → Word64 → Word64) (q dst a b : Nat) (m : Mem)
    (haliasA : NoForwardOverlap4 dst a) (haliasB : NoForwardOverlap4 dst b) :
    execMap3VecMain g q dst a b m = execMap3Scalar g (4 * q) dst a b m := by
  induction q generalizing dst a b m with
  | zero =>
    simp [execMap3VecMain, execMap3Scalar, execMap3ScalarStrided]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, execMap3Scalar_add]
    simp only [execMap3VecMain, bind, Option.bind]
    rw [map3_vec4_step_eq_four_scalar g dst a b m haliasA haliasB]
    cases hstep : execMap3Scalar g 4 dst a b m with
    | none => rfl
    | some m1 =>
      have hA' : NoForwardOverlap4 (dst + 4) (a + 4) := by
        unfold NoForwardOverlap4 at haliasA ⊢; omega
      have hB' : NoForwardOverlap4 (dst + 4) (b + 4) := by
        unfold NoForwardOverlap4 at haliasB ⊢; omega
      exact ih (dst + 4) (a + 4) (b + 4) m1 hA' hB'

/-- MAIN THEOREM (3-Pointer Store Kernels: `mapAdd/Sub/Mul/DivF64`, `scaleAddF64`,
    `mapAdd/Sub/XorI64`): The dual-alias-guarded 4-wide AVX2 main loop + scalar epilogue
    (`emit_3p_store`) is bit-for-bit semantically equivalent to scalar execution! -/
theorem map3_vec_with_epilogue_sound (g : Word64 → Word64 → Word64) (n dst a b : Nat) (m : Mem) :
    execMap3VecWithEpilogue g n dst a b m = execMap3Scalar g n dst a b m := by
  unfold execMap3VecWithEpilogue
  by_cases hguard : (n < 4 || !aliasChkElems dst a || !aliasChkElems dst b) = true
  · simp [hguard]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hAbool : aliasChkElems dst a = true := by
      cases hc : aliasChkElems dst a with
      | true => rfl
      | false => simp [hc] at hguard
    have hBbool : aliasChkElems dst b = true := by
      cases hc : aliasChkElems dst b with
      | true => rfl
      | false => simp [hc] at hguard
    have hA : NoForwardOverlap4 dst a := (aliasChkElems_eq_true_iff dst a).mp hAbool
    have hB : NoForwardOverlap4 dst b := (aliasChkElems_eq_true_iff dst b).mp hBbool
    change (execMap3VecMain g (n / 4) dst a b m).bind
      (fun m1 => execMap3Scalar g (n % 4) (dst + 4 * (n / 4)) (a + 4 * (n / 4)) (b + 4 * (n / 4)) m1) =
      execMap3Scalar g n dst a b m
    rw [execMap3VecMain_eq_scalar g (n / 4) dst a b m hA hB]
    rw [← execMap3Scalar_add g (4 * (n / 4)) (n % 4) dst a b m]
    have hsplit : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    rw [hsplit]

/-! ### 4.3 `i64x4` Sum Reduction (`#sumI64`: `vmovdqu` + `vpaddq` + `HRED_I64` + Epilogue) -/

/-- Scalar `i64` sum reduction loop (`add rax, [rdi]`, stride 1). -/
def execSumI64Scalar : Nat → Nat → Word64 → Mem → Option Word64
  | 0, _, acc, _ => some acc
  | n + 1, base, acc, m => do
    let v ← memLoad m base
    execSumI64Scalar n (base + 1) (i64Add acc v) m

/-- 4-wide `i64x4` vector accumulation loop (`vmovdqu` + `vpaddq`). -/
def execSumI64VecMain : Nat → Nat → Ymm → Mem → Option Ymm
  | 0, _, vacc, _ => some vacc
  | q + 1, base, vacc, m => do
    let vx ← vecLoad4 m base
    execSumI64VecMain q (base + 4) (vpaddq vacc vx) m

/-- Complete lowered `#sumI64` kernel mirroring `emit_unary_red(is_f := false)` in
    `simd_avx2_lower.zed`: `vpxor ymm0` -> `q = n / 4` `vpaddq` iterations ->
    `HRED_I64_A + HRED_I64_B` -> `r = n % 4` scalar epilogue iterations. -/
def execSumI64VecWithEpilogue (n base : Nat) (init : Word64) (m : Mem) : Option Word64 := do
  let q := n / 4
  let r := n % 4
  let vacc ← execSumI64VecMain q base Ymm.zero m
  let acc1 := i64Add init (hredI64 vacc)
  execSumI64Scalar r (base + 4 * q) acc1 m

theorem execSumI64Scalar_add (n1 n2 base : Nat) (acc : Word64) (m : Mem) :
    execSumI64Scalar (n1 + n2) base acc m =
      (execSumI64Scalar n1 base acc m).bind (fun acc1 => execSumI64Scalar n2 (base + n1) acc1 m) := by
  induction n1 generalizing base acc with
  | zero =>
    simp [execSumI64Scalar]
  | succ k ih =>
    have hsucc : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hsucc]
    simp only [execSumI64Scalar]
    cases hv : memLoad m base with
    | none => rfl
    | some v =>
      change execSumI64Scalar (k + n2) (base + 1) (i64Add acc v) m =
        (execSumI64Scalar k (base + 1) (i64Add acc v) m).bind
          (fun acc1 => execSumI64Scalar n2 (base + (k + 1)) acc1 m)
      rw [ih (base + 1) (i64Add acc v)]
      have hb : base + 1 + k = base + (k + 1) := by omega
      rw [hb]

theorem execSumI64VecMain_hred_eq_scalar (q base : Nat) (vacc : Ymm) (init : Word64) (m : Mem) :
    (execSumI64VecMain q base vacc m).map (fun v => i64Add init (hredI64 v)) =
      execSumI64Scalar (4 * q) base (i64Add init (hredI64 vacc)) m := by
  induction q generalizing base vacc with
  | zero =>
    simp [execSumI64VecMain, execSumI64Scalar]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, execSumI64Scalar_add]
    simp only [execSumI64VecMain, bind, Option.bind, Option.map]
    by_cases hb : base + 4 ≤ m.length
    · obtain ⟨w0, hw0⟩ := (memLoad_some_iff m base).mpr (by omega)
      obtain ⟨w1, hw1⟩ := (memLoad_some_iff m (base + 1)).mpr (by omega)
      obtain ⟨w2, hw2⟩ := (memLoad_some_iff m (base + 2)).mpr (by omega)
      obtain ⟨w3, hw3⟩ := (memLoad_some_iff m (base + 3)).mpr (by omega)
      have hvl : vecLoad4 m base = some ⟨w0, w1, w2, w3⟩ := by
        unfold vecLoad4; simp [hw0, hw1, hw2, hw3]
      have hsc4 : execSumI64Scalar 4 base (i64Add init (hredI64 vacc)) m =
          some (i64Add (i64Add (i64Add (i64Add (i64Add init (hredI64 vacc)) w0) w1) w2) w3) := by
        simp [execSumI64Scalar, hw0, hw1, hw2, hw3, Nat.add_assoc]
      rw [hvl, hsc4]
      simp only []
      have hacc : i64Add init (hredI64 (vpaddq vacc ⟨w0, w1, w2, w3⟩)) =
          i64Add (i64Add (i64Add (i64Add (i64Add init (hredI64 vacc)) w0) w1) w2) w3 := by
        rw [hredI64_vpaddq_eq_four_steps]
        simp only [i64Add_assoc]
      have ih' := ih (base + 4) (vpaddq vacc ⟨w0, w1, w2, w3⟩)
      simp only [Option.map] at ih'
      rw [ih', hacc]
    · have hvl : vecLoad4 m base = none := by
        cases h : vecLoad4 m base with
        | none => rfl
        | some vx => exact False.elim (hb ((vecLoad4_some_iff m base).mp ⟨vx, h⟩))
      have hsc4 : execSumI64Scalar 4 base (i64Add init (hredI64 vacc)) m = none := by
        cases h : execSumI64Scalar 4 base (i64Add init (hredI64 vacc)) m with
        | none => rfl
        | some res =>
          exfalso
          simp only [execSumI64Scalar, bind, Option.bind] at h
          cases h0 : memLoad m base with
          | none => simp [h0] at h
          | some w0 =>
            simp only [h0] at h
            cases h1 : memLoad m (base + 1) with
            | none => simp [h1] at h
            | some w1 =>
              simp only [h1] at h
              cases h2 : memLoad m (base + 1 + 1) with
              | none => simp [h2] at h
              | some w2 =>
                simp only [h2] at h
                cases h3 : memLoad m (base + 1 + 1 + 1) with
                | none => simp [h3] at h
                | some w3 =>
                  have hlt := (memLoad_some_iff m (base + 1 + 1 + 1)).mp ⟨w3, h3⟩
                  exact hb (by omega)
      rw [hvl, hsc4]

/-- MAIN THEOREM (`#sumI64` `i64x4` Reduction):
    4-wide `vpaddq` accumulation + `HRED_I64` tree reduction + scalar epilogue is
    bit-exact with scalar two's-complement `i64` summation for ALL `n`, `base`, `init`, `m`! -/
theorem sumI64_vec_with_epilogue_sound (n base : Nat) (init : Word64) (m : Mem) :
    execSumI64VecWithEpilogue n base init m = execSumI64Scalar n base init m := by
  unfold execSumI64VecWithEpilogue
  have hzero : i64Add init (hredI64 Ymm.zero) = init := by
    simp [hredI64, Ymm.zero, i64Add_zero]
  have hmain := execSumI64VecMain_hred_eq_scalar (n / 4) base Ymm.zero init m
  rw [hzero] at hmain
  have hsc : execSumI64Scalar n base init m =
      (execSumI64Scalar (4 * (n / 4)) base init m).bind
        (fun acc1 => execSumI64Scalar (n % 4) (base + 4 * (n / 4)) acc1 m) := by
    have h1 := execSumI64Scalar_add (4 * (n / 4)) (n % 4) base init m
    rwa [Nat.div_add_mod n 4] at h1
  rw [hsc, ← hmain]
  cases hv : execSumI64VecMain (n / 4) base Ymm.zero m with
  | none => simp [hv]
  | some vacc => simp [hv]

/-! ### 4.4 Strict-IEEE `f64x4` Dot-Product & Sum-of-Squares (`#dotF64`, `#dotAccF64`, `#sumSqF64`) -/

/-- Scalar strict-IEEE dot-product loop: `acc := fadd acc (fmul a[i] b[i])`. -/
def execDotF64Scalar (alu : Avx2Alu) : Nat → Nat → Nat → Word64 → Mem → Option Word64
  | 0, _, _, acc, _ => some acc
  | n + 1, aBase, bBase, acc, m => do
    let va ← memLoad m aBase
    let vb ← memLoad m bBase
    execDotF64Scalar alu n (aBase + 1) (bBase + 1) (alu.fadd acc (alu.fmul va vb)) m

/-- Strict-IEEE 4-wide AVX2 dot-product main loop mirroring `emit_dot_core(st := true)` in
    `simd_avx2_lower.zed`: `vmovupd` loads -> `vmulpd` -> `STRICT_LO + STRICT_HI` (`strictStepF64`). -/
def execDotF64StrictVecMain (alu : Avx2Alu) : Nat → Nat → Nat → Word64 → Mem → Option Word64
  | 0, _, _, acc, _ => some acc
  | q + 1, aBase, bBase, acc, m => do
    let va ← vecLoad4 m aBase
    let vb ← vecLoad4 m bBase
    let prod := vmulpd alu va vb
    let acc' := strictStepF64 alu acc prod
    execDotF64StrictVecMain alu q (aBase + 4) (bBase + 4) acc' m

/-- Complete lowered strict-IEEE `#dotF64` / `#dotAccF64` / `#dotOffF64` kernel with scalar epilogue. -/
def execDotF64StrictVecWithEpilogue (alu : Avx2Alu) (n aBase bBase : Nat) (init : Word64) (m : Mem) :
    Option Word64 := do
  let q := n / 4
  let r := n % 4
  let acc1 ← execDotF64StrictVecMain alu q aBase bBase init m
  execDotF64Scalar alu r (aBase + 4 * q) (bBase + 4 * q) acc1 m

theorem execDotF64Scalar_add (alu : Avx2Alu) (n1 n2 aBase bBase : Nat) (acc : Word64) (m : Mem) :
    execDotF64Scalar alu (n1 + n2) aBase bBase acc m =
      (execDotF64Scalar alu n1 aBase bBase acc m).bind
        (fun acc1 => execDotF64Scalar alu n2 (aBase + n1) (bBase + n1) acc1 m) := by
  induction n1 generalizing aBase bBase acc with
  | zero =>
    simp [execDotF64Scalar]
  | succ k ih =>
    have hsucc : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hsucc]
    simp only [execDotF64Scalar]
    cases ha : memLoad m aBase with
    | none => rfl
    | some va =>
      cases hb : memLoad m bBase with
      | none => rfl
      | some vb =>
        change execDotF64Scalar alu (k + n2) (aBase + 1) (bBase + 1) (alu.fadd acc (alu.fmul va vb)) m =
          (execDotF64Scalar alu k (aBase + 1) (bBase + 1) (alu.fadd acc (alu.fmul va vb)) m).bind
            (fun acc1 => execDotF64Scalar alu n2 (aBase + (k + 1)) (bBase + (k + 1)) acc1 m)
        rw [ih (aBase + 1) (bBase + 1) (alu.fadd acc (alu.fmul va vb))]
        have h1 : aBase + 1 + k = aBase + (k + 1) := by omega
        have h2 : bBase + 1 + k = bBase + (k + 1) := by omega
        rw [h1, h2]

theorem execDotF64StrictVecMain_eq_scalar (alu : Avx2Alu) (q aBase bBase : Nat) (acc : Word64) (m : Mem) :
    execDotF64StrictVecMain alu q aBase bBase acc m = execDotF64Scalar alu (4 * q) aBase bBase acc m := by
  induction q generalizing aBase bBase acc with
  | zero =>
    simp [execDotF64StrictVecMain, execDotF64Scalar]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, execDotF64Scalar_add]
    simp only [execDotF64StrictVecMain, bind, Option.bind]
    by_cases hbounds : aBase + 4 ≤ m.length ∧ bBase + 4 ≤ m.length
    · rcases hbounds with ⟨ha, hb⟩
      obtain ⟨a0, ha0⟩ := (memLoad_some_iff m aBase).mpr (by omega)
      obtain ⟨a1, ha1⟩ := (memLoad_some_iff m (aBase + 1)).mpr (by omega)
      obtain ⟨a2, ha2⟩ := (memLoad_some_iff m (aBase + 2)).mpr (by omega)
      obtain ⟨a3, ha3⟩ := (memLoad_some_iff m (aBase + 3)).mpr (by omega)
      obtain ⟨b0, hb0⟩ := (memLoad_some_iff m bBase).mpr (by omega)
      obtain ⟨b1, hb1⟩ := (memLoad_some_iff m (bBase + 1)).mpr (by omega)
      obtain ⟨b2, hb2⟩ := (memLoad_some_iff m (bBase + 2)).mpr (by omega)
      obtain ⟨b3, hb3⟩ := (memLoad_some_iff m (bBase + 3)).mpr (by omega)
      have hva : vecLoad4 m aBase = some ⟨a0, a1, a2, a3⟩ := by
        unfold vecLoad4; simp [ha0, ha1, ha2, ha3]
      have hvb : vecLoad4 m bBase = some ⟨b0, b1, b2, b3⟩ := by
        unfold vecLoad4; simp [hb0, hb1, hb2, hb3]
      have hsc4 : execDotF64Scalar alu 4 aBase bBase acc m =
          some (strictStepF64 alu acc (vmulpd alu ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩)) := by
        simp [execDotF64Scalar, strictStepF64, vmulpd, Ymm.zipWith,
              ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, Nat.add_assoc]
      rw [hva, hvb, hsc4]
      exact ih (aBase + 4) (bBase + 4) (strictStepF64 alu acc (vmulpd alu ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩))
    · have hvecNone : (do
          let va ← vecLoad4 m aBase
          let vb ← vecLoad4 m bBase
          execDotF64StrictVecMain alu k (aBase + 4) (bBase + 4) (strictStepF64 alu acc (vmulpd alu va vb)) m) = none := by
        cases hva : vecLoad4 m aBase with
        | none => rfl
        | some va =>
          have ha : aBase + 4 ≤ m.length := (vecLoad4_some_iff m aBase).mp ⟨va, hva⟩
          have hb : ¬ (bBase + 4 ≤ m.length) := fun h => hbounds ⟨ha, h⟩
          have hvb : vecLoad4 m bBase = none := by
            cases h : vecLoad4 m bBase with
            | none => rfl
            | some vb => exact False.elim (hb ((vecLoad4_some_iff m bBase).mp ⟨vb, h⟩))
          simp [hvb]
      have hscNone : execDotF64Scalar alu 4 aBase bBase acc m = none := by
        cases h : execDotF64Scalar alu 4 aBase bBase acc m with
        | none => rfl
        | some res =>
          exfalso
          simp only [execDotF64Scalar, bind, Option.bind] at h
          cases ha0 : memLoad m aBase with
          | none => simp [ha0] at h
          | some a0 =>
            simp only [ha0] at h
            cases hb0 : memLoad m bBase with
            | none => simp [hb0] at h
            | some b0 =>
              simp only [hb0] at h
              cases ha1 : memLoad m (aBase + 1) with
              | none => simp [ha1] at h
              | some a1 =>
                simp only [ha1] at h
                cases hb1 : memLoad m (bBase + 1) with
                | none => simp [hb1] at h
                | some b1 =>
                  simp only [hb1] at h
                  cases ha2 : memLoad m (aBase + 1 + 1) with
                  | none => simp [ha2] at h
                  | some a2 =>
                    simp only [ha2] at h
                    cases hb2 : memLoad m (bBase + 1 + 1) with
                    | none => simp [hb2] at h
                    | some b2 =>
                      simp only [hb2] at h
                      cases ha3 : memLoad m (aBase + 1 + 1 + 1) with
                      | none => simp [ha3] at h
                      | some a3 =>
                        simp only [ha3] at h
                        cases hb3 : memLoad m (bBase + 1 + 1 + 1) with
                        | none => simp [hb3] at h
                        | some b3 =>
                          have hltA := (memLoad_some_iff m (aBase + 1 + 1 + 1)).mp ⟨a3, ha3⟩
                          have hltB := (memLoad_some_iff m (bBase + 1 + 1 + 1)).mp ⟨b3, hb3⟩
                          exact hbounds ⟨by omega, by omega⟩
      simp only [bind, Option.bind] at hvecNone
      rw [hvecNone, hscNone]

/-- MAIN THEOREM (Strict-IEEE `#dotF64` / `#dotAccF64` / `#dotOffF64` Reduction):
    With ZERO algebraic assumptions on IEEE-754 `fadd`/`fmul`, 4-wide `vmulpd` +
    `STRICT_LO`/`STRICT_HI` left-to-right accumulation + scalar epilogue is bit-exact
    with scalar execution for ALL `alu`, `n`, `aBase`, `bBase`, `init`, `m`! -/
theorem dotF64_strict_vec_with_epilogue_sound (alu : Avx2Alu) (n aBase bBase : Nat)
    (init : Word64) (m : Mem) :
    execDotF64StrictVecWithEpilogue alu n aBase bBase init m =
      execDotF64Scalar alu n aBase bBase init m := by
  unfold execDotF64StrictVecWithEpilogue
  change (execDotF64StrictVecMain alu (n / 4) aBase bBase init m).bind
    (fun acc1 => execDotF64Scalar alu (n % 4) (aBase + 4 * (n / 4)) (bBase + 4 * (n / 4)) acc1 m) =
    execDotF64Scalar alu n aBase bBase init m
  rw [execDotF64StrictVecMain_eq_scalar]
  rw [← execDotF64Scalar_add]
  have hsplit : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rw [hsplit]

/-- Corollary for `#sumSqF64` (`aBase = bBase`). -/
theorem sumSqF64_strict_vec_with_epilogue_sound (alu : Avx2Alu) (n base : Nat)
    (init : Word64) (m : Mem) :
    execDotF64StrictVecWithEpilogue alu n base base init m =
      execDotF64Scalar alu n base base init m :=
  dotF64_strict_vec_with_epilogue_sound alu n base base init m

/-! ### 4.5 4-Lane Independent Outer-Accumulator Kernel (`#outerAcc4F64`, `x64_fp_lower.zed`) -/

/-- One scalar iteration of `#outerAcc4F64`: updates `out[0..3]` via
    `out[j] := fadd out[j] (fmul a[0] B[j])` for `j = 0, 1, 2, 3`. -/
def execOuterAcc4ScalarStep (alu : Avx2Alu) (outBase aAddr bRow : Nat) (m : Mem) : Option Mem := do
  let sa ← memLoad m aAddr
  let o0 ← memLoad m outBase
  let b0 ← memLoad m bRow
  let m1 ← memStore m outBase (alu.fadd o0 (alu.fmul sa b0))
  let o1 ← memLoad m1 (outBase + 1)
  let b1 ← memLoad m1 (bRow + 1)
  let m2 ← memStore m1 (outBase + 1) (alu.fadd o1 (alu.fmul sa b1))
  let o2 ← memLoad m2 (outBase + 2)
  let b2 ← memLoad m2 (bRow + 2)
  let m3 ← memStore m2 (outBase + 2) (alu.fadd o2 (alu.fmul sa b2))
  let o3 ← memLoad m3 (outBase + 3)
  let b3 ← memLoad m3 (bRow + 3)
  memStore m3 (outBase + 3) (alu.fadd o3 (alu.fmul sa b3))

/-- Scalar loop of `#outerAcc4F64` over `n` rows (`aAddr += 1`, `bRow += bStride`). -/
def execOuterAcc4Scalar (alu : Avx2Alu) (bStride : Nat) :
    Nat → Nat → Nat → Nat → Mem → Option Mem
  | 0, _, _, _, m => some m
  | n + 1, outBase, aAddr, bRow, m => do
    let m' ← execOuterAcc4ScalarStep alu outBase aAddr bRow m
    execOuterAcc4Scalar alu bStride n outBase (aAddr + 1) (bRow + bStride) m'

/-- Register-resident 4-wide AVX2 loop body of `#outerAcc4F64` mirroring `emit_outer_acc4`:
    `vbroadcastsd a[k]` -> `vmulpd` with `B[row..row+3]` -> `vaddpd` into `ymm0`. -/
def execOuterAcc4VecLoop (alu : Avx2Alu) (bStride : Nat) :
    Nat → Nat → Nat → Ymm → Mem → Option Ymm
  | 0, _, _, acc, _ => some acc
  | n + 1, aAddr, bRow, acc, m => do
    let sa ← memLoad m aAddr
    let vb ← vecLoad4 m bRow
    let acc' := vaddpd alu acc (vmulpd alu (Ymm.broadcast sa) vb)
    execOuterAcc4VecLoop alu bStride n (aAddr + 1) (bRow + bStride) acc' m

/-- Complete `#outerAcc4F64` kernel: hoists `vmovupd out[0..3]` before loop and
    stores `vmovupd out[0..3]` once at exit. -/
def execOuterAcc4Vec (alu : Avx2Alu) (bStride n outBase aAddr bRow : Nat) (m : Mem) : Option Mem := do
  let acc0 ← vecLoad4 m outBase
  let accN ← execOuterAcc4VecLoop alu bStride n aAddr bRow acc0 m
  vecStore4 m outBase accN

theorem execOuterAcc4ScalarStep_eq_vecStore (alu : Avx2Alu) (outBase aAddr bRow : Nat) (m : Mem)
    (acc : Ymm) (sa : Word64) (vb : Ymm)
    (hacc : vecLoad4 m outBase = some acc)
    (hsa : memLoad m aAddr = some sa)
    (hvb : vecLoad4 m bRow = some vb)
    (hdisjB : DisjointRange outBase 4 bRow 4) :
    execOuterAcc4ScalarStep alu outBase aAddr bRow m =
      vecStore4 m outBase (vaddpd alu acc (vmulpd alu (Ymm.broadcast sa) vb)) := by
  have hout : outBase + 4 ≤ m.length := (vecLoad4_some_iff m outBase).mp ⟨acc, hacc⟩
  have ho0 := vecLoad4_lane_get hacc .l0
  have ho1 := vecLoad4_lane_get hacc .l1
  have ho2 := vecLoad4_lane_get hacc .l2
  have ho3 := vecLoad4_lane_get hacc .l3
  simp only [Lane.toNat, Nat.add_zero, Ymm.get] at ho0 ho1 ho2 ho3
  have hb0 := vecLoad4_lane_get hvb .l0
  have hb1 := vecLoad4_lane_get hvb .l1
  have hb2 := vecLoad4_lane_get hvb .l2
  have hb3 := vecLoad4_lane_get hvb .l3
  simp only [Lane.toNat, Nat.add_zero, Ymm.get] at hb0 hb1 hb2 hb3
  obtain ⟨m1, hm1⟩ := (memStore_some_iff m outBase (alu.fadd acc.w0 (alu.fmul sa vb.w0))).mpr (by omega)
  have hl1 := memStore_length hm1
  obtain ⟨m2, hm2⟩ := (memStore_some_iff m1 (outBase + 1) (alu.fadd acc.w1 (alu.fmul sa vb.w1))).mpr (by omega)
  have hl2 := memStore_length hm2
  obtain ⟨m3, hm3⟩ := (memStore_some_iff m2 (outBase + 2) (alu.fadd acc.w2 (alu.fmul sa vb.w2))).mpr (by omega)
  have hl3 := memStore_length hm3
  obtain ⟨m4, hm4⟩ := (memStore_some_iff m3 (outBase + 3) (alu.fadd acc.w3 (alu.fmul sa vb.w3))).mpr (by omega)
  have ho1' : memLoad m1 (outBase + 1) = some acc.w1 := by rw [memLoad_memStore_ne hm1 (by omega), ho1]
  have hb1' : memLoad m1 (bRow + 1) = some vb.w1 := by
    rw [memLoad_memStore_ne hm1 (by have := disjointRange_ne hdisjB (i := 0) (j := 1) (by omega) (by omega); omega), hb1]
  have ho2' : memLoad m2 (outBase + 2) = some acc.w2 := by
    rw [memLoad_memStore_ne hm2 (by omega), memLoad_memStore_ne hm1 (by omega), ho2]
  have hb2' : memLoad m2 (bRow + 2) = some vb.w2 := by
    rw [memLoad_memStore_ne hm2 (disjointRange_ne hdisjB (i := 1) (j := 2) (by omega) (by omega)),
        memLoad_memStore_ne hm1 (by have := disjointRange_ne hdisjB (i := 0) (j := 2) (by omega) (by omega); omega), hb2]
  have ho3' : memLoad m3 (outBase + 3) = some acc.w3 := by
    rw [memLoad_memStore_ne hm3 (by omega), memLoad_memStore_ne hm2 (by omega),
        memLoad_memStore_ne hm1 (by omega), ho3]
  have hb3' : memLoad m3 (bRow + 3) = some vb.w3 := by
    rw [memLoad_memStore_ne hm3 (disjointRange_ne hdisjB (i := 2) (j := 3) (by omega) (by omega)),
        memLoad_memStore_ne hm2 (disjointRange_ne hdisjB (i := 1) (j := 3) (by omega) (by omega)),
        memLoad_memStore_ne hm1 (by have := disjointRange_ne hdisjB (i := 0) (j := 3) (by omega) (by omega); omega), hb3]
  unfold execOuterAcc4ScalarStep vecStore4 vaddpd vmulpd Ymm.broadcast Ymm.zipWith
  simp [hsa, ho0, hb0, hm1, ho1', hb1', hm2, ho2', hb2', hm3, ho3', hb3', hm4]

theorem vecLoad4_vecStore4_same {m m' : Mem} {base : Nat} {y : Ymm}
    (h : vecStore4 m base y = some m') : vecLoad4 m' base = some y := by
  unfold vecLoad4
  have h0 := memLoad_vecStore4_lane h .l0
  have h1 := memLoad_vecStore4_lane h .l1
  have h2 := memLoad_vecStore4_lane h .l2
  have h3 := memLoad_vecStore4_lane h .l3
  simp only [Lane.toNat, Nat.add_zero, Ymm.get] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem vecLoad4_vecStore4_disjoint {m m' : Mem} {dst src : Nat} {y : Ymm}
    (h : vecStore4 m dst y = some m') (hdisj : DisjointRange dst 4 src 4) :
    vecLoad4 m' src = vecLoad4 m src := by
  unfold vecLoad4
  have hc0 : src < dst ∨ dst + 4 ≤ src := by rcases hdisj with h1 | h2 <;> omega
  have hc1 : src + 1 < dst ∨ dst + 4 ≤ src + 1 := by rcases hdisj with h1 | h2 <;> omega
  have hc2 : src + 2 < dst ∨ dst + 4 ≤ src + 2 := by rcases hdisj with h1 | h2 <;> omega
  have hc3 : src + 3 < dst ∨ dst + 4 ≤ src + 3 := by rcases hdisj with h1 | h2 <;> omega
  rw [memLoad_vecStore4_outside h hc0, memLoad_vecStore4_outside h hc1,
      memLoad_vecStore4_outside h hc2, memLoad_vecStore4_outside h hc3]

theorem vecStore4_overwrite_same {m m1 : Mem} {base : Nat} {y1 y2 : Ymm}
    (h1 : vecStore4 m base y1 = some m1) :
    vecStore4 m1 base y2 = vecStore4 m base y2 := by
  have hlen := vecStore4_preserves_length h1
  have hbd : base + 4 ≤ m.length := (vecStore4_some_iff m base y1).mp ⟨m1, h1⟩
  obtain ⟨m2a, hm2a⟩ := (vecStore4_some_iff m1 base y2).mpr (by omega)
  obtain ⟨m2b, hm2b⟩ := (vecStore4_some_iff m base y2).mpr hbd
  rw [hm2a, hm2b]
  congr 1
  apply List.ext_getElem
  · rw [vecStore4_preserves_length hm2a, hlen, vecStore4_preserves_length hm2b]
  · intro i hi1 hi2
    have hEq : memLoad m2a i = memLoad m2b i := by
      by_cases hin : base ≤ i ∧ i < base + 4
      · have hdiff : i - base < 4 := by omega
        have hcase : i = base ∨ i = base + 1 ∨ i = base + 2 ∨ i = base + 3 := by omega
        rcases hcase with rfl | rfl | rfl | rfl
        · have ha := memLoad_vecStore4_lane hm2a .l0
          have hb := memLoad_vecStore4_lane hm2b .l0
          simp only [Lane.toNat, Nat.add_zero] at ha hb
          rw [ha, hb]
        · have ha := memLoad_vecStore4_lane hm2a .l1
          have hb := memLoad_vecStore4_lane hm2b .l1
          simp only [Lane.toNat] at ha hb
          rw [ha, hb]
        · have ha := memLoad_vecStore4_lane hm2a .l2
          have hb := memLoad_vecStore4_lane hm2b .l2
          simp only [Lane.toNat] at ha hb
          rw [ha, hb]
        · have ha := memLoad_vecStore4_lane hm2a .l3
          have hb := memLoad_vecStore4_lane hm2b .l3
          simp only [Lane.toNat] at ha hb
          rw [ha, hb]
      · have hout : i < base ∨ base + 4 ≤ i := by omega
        rw [memLoad_vecStore4_outside hm2a hout, memLoad_vecStore4_outside h1 hout,
            memLoad_vecStore4_outside hm2b hout]
    unfold memLoad at hEq
    simp [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hEq
    exact hEq

theorem vecStore4_idempotent_of_vecLoad4 {m : Mem} {base : Nat} {y : Ymm}
    (h : vecLoad4 m base = some y) : vecStore4 m base y = some m := by
  have hbd : base + 4 ≤ m.length := (vecLoad4_some_iff m base).mp ⟨y, h⟩
  obtain ⟨m', hm'⟩ := (vecStore4_some_iff m base y).mpr hbd
  rw [hm']
  congr 1
  apply List.ext_getElem
  · exact vecStore4_preserves_length hm'
  · intro i hi1 hi2
    have hEq : memLoad m' i = memLoad m i := by
      by_cases hin : base ≤ i ∧ i < base + 4
      · have hcase : i = base ∨ i = base + 1 ∨ i = base + 2 ∨ i = base + 3 := by omega
        rcases hcase with rfl | rfl | rfl | rfl
        · have ha := memLoad_vecStore4_lane hm' .l0
          have hb := vecLoad4_lane_get h .l0
          simp only [Lane.toNat, Nat.add_zero] at ha hb
          rw [ha, hb]
        · have ha := memLoad_vecStore4_lane hm' .l1
          have hb := vecLoad4_lane_get h .l1
          simp only [Lane.toNat] at ha hb
          rw [ha, hb]
        · have ha := memLoad_vecStore4_lane hm' .l2
          have hb := vecLoad4_lane_get h .l2
          simp only [Lane.toNat] at ha hb
          rw [ha, hb]
        · have ha := memLoad_vecStore4_lane hm' .l3
          have hb := vecLoad4_lane_get h .l3
          simp only [Lane.toNat] at ha hb
          rw [ha, hb]
      · exact memLoad_vecStore4_outside hm' (by omega)
    unfold memLoad at hEq
    simp [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hEq
    exact hEq

/-- MAIN THEOREM (`#outerAcc4F64` Outer-Accumulator Kernel):
    When `out[0..3]` is in bounds and disjoint from `a[aAddr..aAddr+n)` and every
    `B[bRow + k*bStride .. +3]` row (for `k < n`), hoisting `vmovupd` load/store out of
    the loop is bit-for-bit identical to scalar execution! -/
theorem outerAcc4_vec_sound (alu : Avx2Alu) (bStride n outBase aAddr bRow : Nat) (m : Mem)
    (hout : outBase + 4 ≤ m.length)
    (hdisjA : DisjointRange outBase 4 aAddr n)
    (hdisjB : ∀ k, k < n → DisjointRange outBase 4 (bRow + k * bStride) 4) :
    execOuterAcc4Vec alu bStride n outBase aAddr bRow m =
      execOuterAcc4Scalar alu bStride n outBase aAddr bRow m := by
  induction n generalizing aAddr bRow m with
  | zero =>
    unfold execOuterAcc4Vec execOuterAcc4VecLoop execOuterAcc4Scalar
    obtain ⟨acc0, hacc0⟩ := (vecLoad4_some_iff m outBase).mpr hout
    simp [hacc0, vecStore4_idempotent_of_vecLoad4 hacc0]
  | succ k ih =>
    obtain ⟨acc0, hacc0⟩ := (vecLoad4_some_iff m outBase).mpr hout
    unfold execOuterAcc4Vec execOuterAcc4VecLoop execOuterAcc4Scalar
    simp only [hacc0, bind, Option.bind]
    have hdisjB0 : DisjointRange outBase 4 bRow 4 := by
      have h0 := hdisjB 0 (by omega)
      simpa using h0
    cases hsa : memLoad m aAddr with
    | none =>
      unfold execOuterAcc4ScalarStep
      simp [hsa]
    | some sa =>
      cases hvb : vecLoad4 m bRow with
      | none =>
        have hbn : ¬ (bRow + 4 ≤ m.length) := fun h => by
          obtain ⟨v, hv⟩ := (vecLoad4_some_iff m bRow).mpr h
          rw [hv] at hvb; cases hvb
        have hscNone : execOuterAcc4ScalarStep alu outBase aAddr bRow m = none := by
          cases hst : execOuterAcc4ScalarStep alu outBase aAddr bRow m with
          | none => rfl
          | some m' =>
            exfalso
            unfold execOuterAcc4ScalarStep at hst
            simp only [hsa, bind, Option.bind] at hst
            cases ho0 : memLoad m outBase with
            | none => simp [ho0] at hst
            | some o0 =>
              simp only [ho0] at hst
              cases hb0 : memLoad m bRow with
              | none => simp [hb0] at hst
              | some b0 =>
                simp only [hb0] at hst
                cases hm1 : memStore m outBase (alu.fadd o0 (alu.fmul sa b0)) with
                | none => simp [hm1] at hst
                | some m1 =>
                  simp only [hm1] at hst
                  cases ho1 : memLoad m1 (outBase + 1) with
                  | none => simp [ho1] at hst
                  | some o1 =>
                    simp only [ho1] at hst
                    cases hb1 : memLoad m1 (bRow + 1) with
                    | none => simp [hb1] at hst
                    | some b1 =>
                      simp only [hb1] at hst
                      cases hm2 : memStore m1 (outBase + 1) (alu.fadd o1 (alu.fmul sa b1)) with
                      | none => simp [hm2] at hst
                      | some m2 =>
                        simp only [hm2] at hst
                        cases ho2 : memLoad m2 (outBase + 2) with
                        | none => simp [ho2] at hst
                        | some o2 =>
                          simp only [ho2] at hst
                          cases hb2 : memLoad m2 (bRow + 2) with
                          | none => simp [hb2] at hst
                          | some b2 =>
                            simp only [hb2] at hst
                            cases hm3 : memStore m2 (outBase + 2) (alu.fadd o2 (alu.fmul sa b2)) with
                            | none => simp [hm3] at hst
                            | some m3 =>
                              simp only [hm3] at hst
                              cases ho3 : memLoad m3 (outBase + 3) with
                              | none => simp [ho3] at hst
                              | some o3 =>
                                simp only [ho3] at hst
                                cases hb3 : memLoad m3 (bRow + 3) with
                                | none => simp [hb3] at hst
                                | some b3 =>
                                  have hl1 := memStore_length hm1
                                  have hl2 := memStore_length hm2
                                  have hl3 := memStore_length hm3
                                  have hlt := (memLoad_some_iff m3 (bRow + 3)).mp ⟨b3, hb3⟩
                                  exact hbn (by omega)
        simp [hscNone]
      | some vb =>
        have hstep := execOuterAcc4ScalarStep_eq_vecStore alu outBase aAddr bRow m acc0 sa vb hacc0 hsa hvb hdisjB0
        rw [hstep]
        let acc1 := vaddpd alu acc0 (vmulpd alu (Ymm.broadcast sa) vb)
        obtain ⟨m1, hm1⟩ := (vecStore4_some_iff m outBase acc1).mpr hout
        rw [hm1]
        have hl1 : m1.length = m.length := vecStore4_preserves_length hm1
        have hdisjA' : DisjointRange outBase 4 (aAddr + 1) k := by
          rcases hdisjA with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        have hdisjB' : ∀ j, j < k → DisjointRange outBase 4 (bRow + bStride + j * bStride) 4 := by
          intro j hj
          have h := hdisjB (j + 1) (by omega)
          have hmul : bRow + (j + 1) * bStride = bRow + bStride + j * bStride := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rwa [← hmul]
        have ih' := ih (aAddr + 1) (bRow + bStride) m1 (by omega) hdisjA' hdisjB'
        change (execOuterAcc4VecLoop alu bStride k (aAddr + 1) (bRow + bStride) acc1 m).bind
          (fun accN => vecStore4 m outBase accN) =
          execOuterAcc4Scalar alu bStride k outBase (aAddr + 1) (bRow + bStride) m1
        rw [← ih']
        unfold execOuterAcc4Vec
        have hload1 : vecLoad4 m1 outBase = some acc1 := vecLoad4_vecStore4_same hm1
        rw [hload1]
        simp only [bind, Option.bind]
        -- Show `execOuterAcc4VecLoop` reads the exact same `a` and `B` entries in `m1` as in `m`!
        have hloopEq :
            ∀ (t a0 b0 : Nat) (accInit : Ymm),
              DisjointRange outBase 4 a0 t →
              (∀ j, j < t → DisjointRange outBase 4 (b0 + j * bStride) 4) →
              execOuterAcc4VecLoop alu bStride t a0 b0 accInit m1 =
                execOuterAcc4VecLoop alu bStride t a0 b0 accInit m := by
          intro t
          induction t with
          | zero => intro _ _ _ _ _; rfl
          | succ r ihr =>
            intro a0 b0 accInit hda hdb
            simp only [execOuterAcc4VecLoop, bind, Option.bind]
            have haOut : a0 < outBase ∨ outBase + 4 ≤ a0 := by rcases hda with h1 | h2 <;> omega
            rw [memLoad_vecStore4_outside hm1 haOut]
            cases memLoad m a0 with
            | none => rfl
            | some x =>
              have hdb0 : DisjointRange outBase 4 b0 4 := by simpa using hdb 0 (by omega)
              rw [vecLoad4_vecStore4_disjoint hm1 hdb0]
              cases vecLoad4 m b0 with
              | none => rfl
              | some v =>
                apply ihr
                · rcases hda with h1 | h2
                  · exact Or.inl (by omega)
                  · exact Or.inr (by omega)
                · intro j hj
                  have h := hdb (j + 1) (by omega)
                  have hmul : b0 + (j + 1) * bStride = b0 + bStride + j * bStride := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rwa [← hmul]
        rw [hloopEq k (aAddr + 1) (bRow + bStride) acc1 hdisjA' hdisjB']
        cases execOuterAcc4VecLoop alu bStride k (aAddr + 1) (bRow + bStride) acc1 m with
        | none => rfl
        | some accFinal => exact (vecStore4_overwrite_same hm1).symm


/-! ============================================================================
    Part 5: Small-Step Vector-Lane State Machine (Preservation, Progress & Hygiene)
    ============================================================================ -/

/-- Execution phase of the lowered 2-pointer 4-wide AVX2 + scalar-epilogue machine. -/
inductive VecPhase where
  | guard
  | vecLoop
  | vzeroupper
  | epilogue
  | done
  | fault
  deriving DecidableEq, Repr

/-- Explicit machine state tracking vector/tail counters, pointers, YMM dirty flag, and memory. -/
structure VecMachineState where
  phase    : VecPhase
  vecRem   : Nat
  tailRem  : Nat
  dstPtr   : Nat
  srcPtr   : Nat
  ymmDirty : Bool
  mem      : Mem
  deriving DecidableEq, Repr

/-- Initial machine state entering the runtime trip/alias guard (`emit_2p_store` entry). -/
def initVecMachine (n dst src : Nat) (m : Mem) : VecMachineState :=
  { phase := .guard
  , vecRem := 0
  , tailRem := n
  , dstPtr := dst
  , srcPtr := src
  , ymmDirty := false
  , mem := m }

/-- Single small-step transition of the 4-wide vector-lane + epilogue machine. -/
def stepVecMachine (f : Word64 → Word64 → Word64) (st : VecMachineState) : VecMachineState :=
  match st.phase with
  | .guard =>
    if st.tailRem < 4 || !aliasChkElems st.dstPtr st.srcPtr then
      { st with phase := .epilogue, vecRem := 0 }
    else
      { st with phase := .vecLoop, vecRem := st.tailRem / 4, tailRem := st.tailRem % 4 }
  | .vecLoop =>
    match st.vecRem with
    | 0 => { st with phase := .vzeroupper }
    | q + 1 =>
      match execMap2Vec4Step f st.dstPtr st.srcPtr st.mem with
      | none => { st with phase := .fault }
      | some m' =>
        { st with
          vecRem := q
          dstPtr := st.dstPtr + 4
          srcPtr := st.srcPtr + 4
          ymmDirty := true
          mem := m' }
  | .vzeroupper =>
    { st with phase := .epilogue, ymmDirty := false }
  | .epilogue =>
    match st.tailRem with
    | 0 => { st with phase := .done }
    | r + 1 =>
      match execMap2Step f st.dstPtr st.srcPtr st.mem with
      | none => { st with phase := .fault }
      | some m' =>
        { st with
          tailRem := r
          dstPtr := st.dstPtr + 1
          srcPtr := st.srcPtr + 1
          mem := m' }
  | .done  => st
  | .fault => st

/-- Bounded multi-step execution of the small-step machine. -/
def runVecMachine (f : Word64 → Word64 → Word64) : Nat → VecMachineState → VecMachineState
  | 0, st => st
  | k + 1, st => runVecMachine f k (stepVecMachine f st)

/-- Total remaining element count in a machine state. -/
def VecMachineState.remElems (st : VecMachineState) : Nat :=
  4 * st.vecRem + st.tailRem

/-- Well-formedness invariant of the small-step vector-lane machine:
    1. Memory length is preserved (`st.mem.length = memLen`).
    2. Whenever in `.vecLoop`, `NoForwardOverlap4 st.dstPtr st.srcPtr` holds.
    3. Whenever in `.guard`, `.epilogue`, or `.done`, `st.ymmDirty = false` (no dirty YMM leak).
    4. Whenever in `.guard`, `.epilogue`, or `.done`, `st.vecRem = 0`.
    5. Whenever in `.done`, `st.tailRem = 0`.
    6. Remaining scalar continuation equals the original target result `target`. -/
def VecMachineWf (f : Word64 → Word64 → Word64) (memLen : Nat) (target : Option Mem)
    (st : VecMachineState) : Prop :=
  st.phase ≠ .fault →
  st.mem.length = memLen ∧
  (st.phase = .vecLoop → NoForwardOverlap4 st.dstPtr st.srcPtr) ∧
  ((st.phase = .guard ∨ st.phase = .epilogue ∨ st.phase = .done) →
    st.ymmDirty = false ∧ st.vecRem = 0) ∧
  (st.phase = .vzeroupper → st.vecRem = 0) ∧
  (st.phase = .done → st.tailRem = 0) ∧
  execMap2Scalar f st.remElems st.dstPtr st.srcPtr st.mem = target

theorem initVecMachine_wf (f : Word64 → Word64 → Word64) (n dst src : Nat) (m : Mem) :
    VecMachineWf f m.length (execMap2Scalar f n dst src m) (initVecMachine n dst src m) := by
  intro _
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro _; exact ⟨rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · simp [initVecMachine, VecMachineState.remElems]

/-- PRESERVATION THEOREM: `stepVecMachine` preserves `VecMachineWf` across every transition. -/
theorem vecMachine_wf_preserved (f : Word64 → Word64 → Word64) (memLen : Nat)
    (target : Option Mem) (st : VecMachineState)
    (hwf : VecMachineWf f memLen target st) :
    VecMachineWf f memLen target (stepVecMachine f st) := by
  cases hp : st.phase with
  | fault =>
    intro hne
    simp [stepVecMachine, hp] at hne
  | done =>
    intro _
    simpa [stepVecMachine, hp] using hwf (by simp [hp])
  | guard =>
    obtain ⟨hlen, _, hclean, _, _, hcont⟩ := hwf (by simp [hp])
    obtain ⟨hy, hv0⟩ := hclean (Or.inl hp)
    unfold stepVecMachine
    rw [hp]
    by_cases hg : (st.tailRem < 4 || !aliasChkElems st.dstPtr st.srcPtr) = true
    · simp only [hg, ↓reduceIte]
      intro _
      refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact ⟨hy, rfl⟩
      · intro h; cases h
      · intro h; cases h
      · simpa [VecMachineState.remElems, hv0] using hcont
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      have haliasBool : aliasChkElems st.dstPtr st.srcPtr = true := by
        cases hc : aliasChkElems st.dstPtr st.srcPtr with
        | true => rfl
        | false => simp [hc] at hg
      have halias : NoForwardOverlap4 st.dstPtr st.srcPtr :=
        (aliasChkElems_eq_true_iff _ _).mp haliasBool
      intro _
      refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact halias
      · intro h; rcases h with h | h | h <;> cases h
      · intro h; cases h
      · intro h; cases h
      · simp only [VecMachineState.remElems]
        rw [Nat.div_add_mod st.tailRem 4]
        simpa [VecMachineState.remElems, hv0] using hcont
  | vecLoop =>
    obtain ⟨hlen, haliasFn, _, _, _, hcont⟩ := hwf (by simp [hp])
    have halias := haliasFn hp
    unfold stepVecMachine
    rw [hp]
    cases hv : st.vecRem with
    | zero =>
      intro _
      refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; rcases h with h | h | h <;> cases h
      · intro _; rfl
      · intro h; cases h
      · simpa [VecMachineState.remElems, hv] using hcont
    | succ q =>
      cases hstep : execMap2Vec4Step f st.dstPtr st.srcPtr st.mem with
      | none =>
        intro hne; cases hne rfl
      | some m' =>
        intro _
        have h4eq : execMap2Scalar f 4 st.dstPtr st.srcPtr st.mem = some m' := by
          rw [← map2_vec4_step_eq_four_scalar f st.dstPtr st.srcPtr st.mem halias]
          exact hstep
        have hlen' : m'.length = memLen := by
          rw [execMap2Scalar_length h4eq, hlen]
        have halias' : NoForwardOverlap4 (st.dstPtr + 4) (st.srcPtr + 4) := by
          unfold NoForwardOverlap4 at halias ⊢; omega
        refine ⟨hlen', ?_, ?_, ?_, ?_, ?_⟩
        · intro _; exact halias'
        · intro h; rcases h with h | h | h <;> cases h
        · intro h; cases h
        · intro h; cases h
        · have hrem : st.remElems = 4 + (4 * q + st.tailRem) := by
            simp [VecMachineState.remElems, hv]; omega
          rw [hrem, execMap2Scalar_add, h4eq] at hcont
          simpa [VecMachineState.remElems] using hcont
  | vzeroupper =>
    obtain ⟨hlen, _, _, hvz0, _, hcont⟩ := hwf (by simp [hp])
    have hv0 : st.vecRem = 0 := hvz0 hp
    unfold stepVecMachine
    rw [hp]
    intro _
    refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro _; exact ⟨rfl, hv0⟩
    · intro h; cases h
    · intro h; cases h
    · exact hcont
  | epilogue =>
    obtain ⟨hlen, _, hclean, _, _, hcont⟩ := hwf (by simp [hp])
    obtain ⟨hy, hv0⟩ := hclean (Or.inr (Or.inl hp))
    unfold stepVecMachine
    rw [hp]
    cases hr : st.tailRem with
    | zero =>
      intro _
      refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact ⟨hy, hv0⟩
      · intro h; cases h
      · intro _; rfl
      · simpa [VecMachineState.remElems, hv0, hr] using hcont
    | succ r =>
      cases hstep : execMap2Step f st.dstPtr st.srcPtr st.mem with
      | none =>
        intro hne; cases hne rfl
      | some m' =>
        intro _
        have hlen' : m'.length = memLen := by
          rw [execMap2Step_length hstep, hlen]
        refine ⟨hlen', ?_, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _; exact ⟨hy, hv0⟩
        · intro h; cases h
        · intro h; cases h
        · have hrem : st.remElems = 1 + (4 * 0 + r) := by
            simp [VecMachineState.remElems, hv0, hr]; omega
          rw [hrem, execMap2Scalar_add] at hcont
          have h1 : execMap2Scalar f 1 st.dstPtr st.srcPtr st.mem = some m' := by
            simp [execMap2Scalar, execMap2ScalarStrided, hstep]
          rw [h1] at hcont
          simpa [VecMachineState.remElems, hv0] using hcont

/-- Explicit termination measure strictly decreasing on every non-terminal step. -/
def VecMachineState.measure (st : VecMachineState) : Nat :=
  match st.phase with
  | .guard      => st.tailRem + 4
  | .vecLoop    => st.vecRem + st.tailRem + 3
  | .vzeroupper => st.tailRem + 2
  | .epilogue   => st.tailRem + 1
  | .done       => 0
  | .fault      => 0

/-- PROGRESS THEOREM: Every non-terminal in-bounds state steps without faulting and
    strictly decreases `VecMachineState.measure`. -/
theorem vecMachine_progress (f : Word64 → Word64 → Word64) (st : VecMachineState)
    (hnonterm : st.phase ≠ .done ∧ st.phase ≠ .fault)
    (hbounds : st.dstPtr + st.remElems ≤ st.mem.length ∧ st.srcPtr + st.remElems ≤ st.mem.length) :
    (stepVecMachine f st).phase ≠ .fault ∧
    (stepVecMachine f st).measure < st.measure := by
  rcases hbounds with ⟨hd, hs⟩
  cases hp : st.phase with
  | done => exact False.elim (hnonterm.1 hp)
  | fault => exact False.elim (hnonterm.2 hp)
  | guard =>
    by_cases hg : (st.tailRem < 4 || !aliasChkElems st.dstPtr st.srcPtr) = true
    · simp only [stepVecMachine, VecMachineState.measure, hp, hg, ↓reduceIte]
      exact ⟨by decide, by omega⟩
    · simp only [stepVecMachine, VecMachineState.measure, hp, hg, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, ?_⟩
      have hdiv := Nat.div_add_mod st.tailRem 4
      omega
  | vecLoop =>
    cases hv : st.vecRem with
    | zero =>
      simp only [stepVecMachine, VecMachineState.measure, hp, hv]
      exact ⟨by decide, by omega⟩
    | succ q =>
      have hd4 : st.dstPtr + 4 ≤ st.mem.length := by
        simp [VecMachineState.remElems, hv] at hd; omega
      have hs4 : st.srcPtr + 4 ≤ st.mem.length := by
        simp [VecMachineState.remElems, hv] at hs; omega
      obtain ⟨vy, hvy⟩ := (vecLoad4_some_iff st.mem st.dstPtr).mpr hd4
      obtain ⟨vx, hvx⟩ := (vecLoad4_some_iff st.mem st.srcPtr).mpr hs4
      obtain ⟨m', hm'⟩ := (vecStore4_some_iff st.mem st.dstPtr (Ymm.zipWith f vy vx)).mpr hd4
      have hstep : execMap2Vec4Step f st.dstPtr st.srcPtr st.mem = some m' := by
        unfold execMap2Vec4Step; simp [hvy, hvx, hm']
      simp only [stepVecMachine, VecMachineState.measure, hp, hv, hstep]
      exact ⟨by decide, by omega⟩
  | vzeroupper =>
    simp only [stepVecMachine, VecMachineState.measure, hp]
    exact ⟨by decide, by omega⟩
  | epilogue =>
    cases hr : st.tailRem with
    | zero =>
      simp only [stepVecMachine, VecMachineState.measure, hp, hr]
      exact ⟨by decide, by omega⟩
    | succ r =>
      have hd1 : st.dstPtr < st.mem.length := by
        simp [VecMachineState.remElems, hr] at hd; omega
      have hs1 : st.srcPtr < st.mem.length := by
        simp [VecMachineState.remElems, hr] at hs; omega
      obtain ⟨y, hy⟩ := (memLoad_some_iff st.mem st.dstPtr).mpr hd1
      obtain ⟨x, hx⟩ := (memLoad_some_iff st.mem st.srcPtr).mpr hs1
      obtain ⟨m', hm'⟩ := (memStore_some_iff st.mem st.dstPtr (f y x)).mpr hd1
      have hstep : execMap2Step f st.dstPtr st.srcPtr st.mem = some m' := by
        unfold execMap2Step; simp [hy, hx, hm']
      simp only [stepVecMachine, VecMachineState.measure, hp, hr, hstep]
      exact ⟨by decide, by omega⟩

/-- Multi-step invariant preservation for `runVecMachine`. -/
theorem runVecMachine_wf_preserved (f : Word64 → Word64 → Word64) (memLen : Nat)
    (target : Option Mem) (k : Nat) (st : VecMachineState)
    (hwf : VecMachineWf f memLen target st) :
    VecMachineWf f memLen target (runVecMachine f k st) := by
  induction k generalizing st with
  | zero => exact hwf
  | succ r ih =>
    exact ih (stepVecMachine f st) (vecMachine_wf_preserved f memLen target st hwf)

/-- If the small-step machine reaches `.done` from `initVecMachine`, its YMM state is
    guaranteed clean (`ymmDirty = false`) and its final memory equals `execMap2Scalar`! -/
theorem vecMachine_done_clean_and_exact (f : Word64 → Word64 → Word64)
    (k n dst src : Nat) (m : Mem)
    (hdone : (runVecMachine f k (initVecMachine n dst src m)).phase = .done) :
    (runVecMachine f k (initVecMachine n dst src m)).ymmDirty = false ∧
    some (runVecMachine f k (initVecMachine n dst src m)).mem = execMap2Scalar f n dst src m := by
  have hwf := runVecMachine_wf_preserved f m.length (execMap2Scalar f n dst src m) k
    (initVecMachine n dst src m) (initVecMachine_wf f n dst src m)
  obtain ⟨_, _, hclean, _, htail0, hcont⟩ := hwf (by simp [hdone])
  obtain ⟨hy, hv0⟩ := hclean (Or.inr (Or.inr hdone))
  have ht0 : (runVecMachine f k (initVecMachine n dst src m)).tailRem = 0 := htail0 hdone
  refine ⟨hy, ?_⟩
  rw [← hcont]
  simp [VecMachineState.remElems, hv0, ht0, execMap2Scalar, execMap2ScalarStrided]

/-! ============================================================================
    Part 6: Concrete IEEE-754 Binary64 RNE Evaluator & Negative-Control Proofs
    ============================================================================ -/

/-- Exact IEEE-754 binary64 bit-pattern constants for concrete kernel-checked proofs. -/
def F64_ZERO         : Word64 := 0x0000000000000000#64  --  0.0
def F64_HALF         : Word64 := 0x3fe0000000000000#64  --  0.5
def F64_ONE          : Word64 := 0x3ff0000000000000#64  --  1.0
def F64_ONE_PLUS_EPS : Word64 := 0x3ff0000000000001#64  --  1.0 + 2^-52
def F64_ONE_PLUS_2E  : Word64 := 0x3ff0000000000002#64  --  1.0 + 2^-51
def F64_TWO          : Word64 := 0x4000000000000000#64  --  2.0
def F64_THREE        : Word64 := 0x4008000000000000#64  --  3.0
def F64_FOUR         : Word64 := 0x4010000000000000#64  --  4.0
def F64_TWO52        : Word64 := 0x4330000000000000#64  --  2^52
def F64_TWO52_PLUS1  : Word64 := 0x4330000000000001#64  --  2^52 + 1.0
def F64_NEG_ONE      : Word64 := 0xbff0000000000000#64  -- -1.0
def F64_THREE_ULP52  : Word64 := 0x3cc8000000000000#64  --  3 * 2^-52
def F64_THREE_ULP52P : Word64 := 0x3cc8000000000001#64  --  3 * 2^-52 + 2^-103

/-- Decode finite normal/zero binary64 into `(sign, exactInt * 2^exp)`. -/
def f64Decode (w : Word64) : Bool × Nat × Int :=
  let bits : Nat := w.toNat
  let sign : Bool := bits / (2 ^ 63) == 1
  let expBits : Nat := (bits / (2 ^ 52)) % 2048
  let frac : Nat := bits % (2 ^ 52)
  if expBits == 0 then
    (sign, frac, -1074)
  else
    (sign, 2 ^ 52 + frac, (expBits : Int) - 1075)

/-- Round a positive exact integer `mag * 2^exp` to IEEE-754 binary64 (round-to-nearest-even). -/
def f64RoundRNE (sign : Bool) (mag : Nat) (exp : Int) : Word64 :=
  if mag == 0 then
    0#64
  else
    let bitLen := Nat.log2 mag + 1
    let (sig53, eFinal) :=
      if bitLen > 53 then
        let shift := bitLen - 53
        let half := 2 ^ (shift - 1)
        let q := mag / (2 ^ shift)
        let r := mag % (2 ^ shift)
        let qRounded :=
          if r > half then q + 1
          else if r < half then q
          else if q % 2 == 1 then q + 1 else q
        if qRounded >= 2 ^ 53 then
          (qRounded / 2, exp + (shift : Int) + 1)
        else
          (qRounded, exp + (shift : Int))
      else
        let shift := 53 - bitLen
        (mag * (2 ^ shift), exp - (shift : Int))
    let expField := (eFinal + 1075).toNat
    let frac := sig53 - 2 ^ 52
    let signBit := if sign then 2 ^ 63 else 0
    BitVec.ofNat 64 (signBit + expField * (2 ^ 52) + frac)

/-- Exact signed addition of `(s1, m1 * 2^e1)` and `(s2, m2 * 2^e2)` followed by single RNE rounding. -/
def f64AddExact (s1 : Bool) (m1 : Nat) (e1 : Int) (s2 : Bool) (m2 : Nat) (e2 : Int) : Word64 :=
  if m1 == 0 then f64RoundRNE s2 m2 e2
  else if m2 == 0 then f64RoundRNE s1 m1 e1
  else
    let eMin := if e1 <= e2 then e1 else e2
    let a1 := m1 * (2 ^ (e1 - eMin).toNat)
    let a2 := m2 * (2 ^ (e2 - eMin).toNat)
    if s1 == s2 then
      f64RoundRNE s1 (a1 + a2) eMin
    else if a1 >= a2 then
      f64RoundRNE s1 (a1 - a2) eMin
    else
      f64RoundRNE s2 (a2 - a1) eMin

def concreteFadd (x y : Word64) : Word64 :=
  let (s1, m1, e1) := f64Decode x
  let (s2, m2, e2) := f64Decode y
  f64AddExact s1 m1 e1 s2 m2 e2

def concreteFsub (x y : Word64) : Word64 :=
  let (s1, m1, e1) := f64Decode x
  let (s2, m2, e2) := f64Decode y
  f64AddExact s1 m1 e1 (!s2) m2 e2

def concreteFmul (x y : Word64) : Word64 :=
  let (s1, m1, e1) := f64Decode x
  let (s2, m2, e2) := f64Decode y
  f64RoundRNE (s1 != s2) (m1 * m2) (e1 + e2)

def concreteFma (x y z : Word64) : Word64 :=
  let (s1, m1, e1) := f64Decode x
  let (s2, m2, e2) := f64Decode y
  let (s3, m3, e3) := f64Decode z
  f64AddExact (s1 != s2) (m1 * m2) (e1 + e2) s3 m3 e3

/-- Concrete executable IEEE-754 binary64 RNE ALU for negative controls and end-to-end witnesses. -/
def concreteIeeeAlu : Avx2Alu :=
  { fadd  := concreteFadd
  , fsub  := concreteFsub
  , fmul  := concreteFmul
  , fdiv  := fun x _ => x
  , fsqrt := fun x => x
  , fma   := concreteFma }

/-- Negative Control 1: Omitting `alias_chk` on forward overlap distance 1 (`dst = 1, src = 0`,
    byte delta `8 < 32`) breaks soundness! Scalar propagates `m[0]` across `m[1..4]`, whereas
    unguarded 4-wide `vecLoad4 + vecStore4` reads stale pre-write lanes! -/
theorem neg_ctrl_forward_alias_dist1_diverges :
    let m0 : Mem := [1#64, 10#64, 100#64, 1000#64, 10000#64]
    aliasChkElems 1 0 = false ∧
    execMap2VecMain mapAddI64Op 1 1 0 m0 ≠ execMap2Scalar mapAddI64Op 4 1 0 m0 := by
  decide

/-- Negative Control 2: Omitting `alias_chk` on forward overlap distance 3 (`dst = 3, src = 0`,
    byte delta `24 < 32`) also breaks soundness! Lane 3 reads `src + 3 = 3`, which scalar
    lane 0 already overwrote at `dst + 0 = 3`! -/
theorem neg_ctrl_forward_alias_dist3_diverges :
    let m0 : Mem := [1#64, 2#64, 3#64, 10#64, 20#64, 30#64, 40#64]
    aliasChkElems 3 0 = false ∧
    execMap2VecMain mapAddI64Op 1 3 0 m0 ≠ execMap2Scalar mapAddI64Op 4 3 0 m0 := by
  decide

/-- Negative Control 3: For 3-pointer kernels (`emit_3p_store`), checking only `aliasChkElems dst a`
    and omitting the second `alias_chk` (`aliasChkElems dst b`) breaks soundness when `dst = b + 1`! -/
theorem neg_ctrl_map3_second_src_alias_diverges :
    let m0 : Mem := [1#64, 2#64, 3#64, 4#64, 5#64, 10#64, 10#64, 10#64, 10#64]
    aliasChkElems 1 5 = true ∧
    aliasChkElems 1 0 = false ∧
    execMap3VecMain mapAddI64Op 1 1 5 0 m0 ≠ execMap3Scalar mapAddI64Op 4 1 5 0 m0 := by
  decide

/-- Negative Control 4: Dropping the unit-stride guard (`stride_elems = 1`) and vectorizing a
    `stride = 2` loop with contiguous 4-wide `vmovdqu` diverges from strided scalar execution! -/
theorem neg_ctrl_non_unit_stride_diverges :
    let m0 : Mem := [1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 7#64, 8#64,
                     10#64, 20#64, 30#64, 40#64, 50#64, 60#64, 70#64, 80#64]
    execMap2VecMain mapAddI64Op 1 0 8 m0 ≠ execMap2ScalarStrided mapAddI64Op 2 4 0 8 m0 := by
  decide

/-- Negative Control 5: Omitting the `n % 4` scalar epilogue on `n = 5` leaves index 4
    unprocessed and diverges from scalar execution! -/
theorem neg_ctrl_missing_epilogue_diverges :
    let m0 : Mem := [1#64, 2#64, 3#64, 4#64, 5#64, 10#64, 20#64, 30#64, 40#64, 50#64]
    execMap2VecMain mapAddI64Op (5 / 4) 0 5 m0 ≠ execMap2Scalar mapAddI64Op 5 0 5 m0 := by
  decide

/-- Negative Control 6: Using non-strict parallel `HRED_F64` (`(w0+w2)+(w1+w3)`) instead of
    `STRICT_LO + STRICT_HI` (`strictStepF64`) breaks IEEE-754 bit-exactness on
    `[0.5, 2^52, 0.5, 0.0]`: strict left-to-right yields `2^52`, whereas `HRED_F64` yields `2^52 + 1`! -/
theorem neg_ctrl_non_strict_hred_f64_diverges :
    let v : Ymm := ⟨F64_HALF, F64_TWO52, F64_HALF, F64_ZERO⟩
    strictStepF64 concreteIeeeAlu F64_ZERO v = F64_TWO52 ∧
    hredF64Fast concreteIeeeAlu v = F64_TWO52_PLUS1 ∧
    hredF64Fast concreteIeeeAlu v ≠ strictStepF64 concreteIeeeAlu F64_ZERO v := by
  decide

/-- Negative Control 7: Contracting `fmul + fadd` into `vfmadd231pd` under strict IEEE-754
    diverges from `vmulpd + vaddpd` on `(1 + 2^-52) * (1 + 2^-51) + (-1.0)`:
    strict two-step yields `3 * 2^-52`, whereas single-rounding FMA yields `3 * 2^-52 + 2^-103`! -/
theorem neg_ctrl_fma_contraction_breaks_strict_ieee :
    let va : Ymm := Ymm.broadcast F64_ONE_PLUS_EPS
    let vb : Ymm := Ymm.broadcast F64_ONE_PLUS_2E
    let vc : Ymm := Ymm.broadcast F64_NEG_ONE
    (vaddpd concreteIeeeAlu vc (vmulpd concreteIeeeAlu va vb)).w0 = F64_THREE_ULP52 ∧
    (vfmadd231pd concreteIeeeAlu vc va vb).w0 = F64_THREE_ULP52P ∧
    vfmadd231pd concreteIeeeAlu vc va vb ≠ vaddpd concreteIeeeAlu vc (vmulpd concreteIeeeAlu va vb) := by
  decide

/-- Negative Control 8: Emitting 256-bit YMM instructions without a trailing `vzeroupper`
    before a scalar SSE transition fails `verifyVzeroupperGuard`! -/
theorem neg_ctrl_missing_vzeroupper_fails_guard :
    verifyVzeroupperGuard [.vmovupdLoad, .vaddpd, .vmovupdStore] true = false ∧
    verifyVzeroupperGuard [.vmovupdLoad, .vaddpd, .vmovupdStore, .vzeroupper] true = true := by
  decide

/-- Negative Control 9: Under `@cryptosafe`, `planAvx2VectorLoop` MUST reject floating-point
    `f64` loops (`.rejectedCryptosafe`), while permitting constant-time DOIT `i64` loops (`vpaddq`). -/
theorem neg_ctrl_cryptosafe_rejects_fp_allows_i64 :
    let feats : FeatMask := { avx := true, avx2 := true, fma := true }
    let fpSpec : LoopPlanSpec :=
      { kind := .mapF64, elemTy := .f64, irOps := [.fadd], tripCount := 8,
        strideElems := 1, hasLoopDep := false, hasScalarTailSse := true,
        hostFeatures := feats, cryptosafe := true }
    let i64Spec : LoopPlanSpec :=
      { kind := .mapI64, elemTy := .i64, irOps := [.iadd], tripCount := 8,
        strideElems := 1, hasLoopDep := false, hasScalarTailSse := true,
        hostFeatures := feats, cryptosafe := true }
    (planAvx2VectorLoop fpSpec).status = .rejectedCryptosafe ∧
    (planAvx2VectorLoop i64Spec).status = .vectorized ∧
    avx2OpIsDoitSafe .vaddpd = false ∧
    avx2OpIsDoitSafe .vpaddq = true := by
  decide

/-- Negative Control 10: Attempting 4-wide `vecLoad4` on a 3-element buffer traps (`none`),
    whereas scalar execution on `n = 3` succeeds (`some`) — proving the `n < 4` trip guard is mandatory! -/
theorem neg_ctrl_oob_vec4_traps_on_short_buffer :
    let m3 : Mem := [10#64, 20#64, 30#64]
    vecLoad4 m3 0 = none ∧
    execSumI64Scalar 3 0 0#64 m3 = some 60#64 := by
  decide

/-- Negative Control 11: In `#outerAcc4F64`, if `out[0..3]` overlaps `a[0..n)` (`outBase = 0,
    aAddr = 0`), hoisting `vmovupd` out of the loop diverges from scalar execution! -/
theorem neg_ctrl_outer_acc4_alias_diverges :
    let m0 : Mem := [F64_ONE, F64_TWO, F64_ONE, F64_ONE,
                     F64_ONE, F64_ONE, F64_ONE, F64_ONE,
                     F64_TWO, F64_TWO, F64_TWO, F64_TWO]
    execOuterAcc4Vec concreteIeeeAlu 4 2 0 0 4 m0 ≠
      execOuterAcc4Scalar concreteIeeeAlu 4 2 0 0 4 m0 := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked End-to-End Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 1: All remainder classes `n ∈ {0..11}` for `i64x4` `#sumI64` match scalar bit-for-bit. -/
theorem witness_sumI64_all_remainders :
    let m : Mem := [1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 7#64, 8#64, 9#64, 10#64, 11#64]
    (List.range 12).all (fun n =>
      execSumI64VecWithEpilogue n 0 100#64 m == execSumI64Scalar n 0 100#64 m) = true := by
  decide

/-- Witness 2: Strict-IEEE `f64x4` `#dotF64` across `n ∈ {0..9}` including non-associative
    `[0.5, 2^52, 0.5, 0.0]` matches scalar bit-for-bit. -/
theorem witness_dotF64_strict_all_remainders :
    let m : Mem := [F64_HALF, F64_TWO52, F64_HALF, F64_ZERO, F64_ONE,
                    F64_TWO, F64_THREE, F64_FOUR, F64_HALF,
                    F64_ONE, F64_ONE, F64_ONE, F64_ONE, F64_TWO,
                    F64_ONE, F64_ONE, F64_ONE, F64_TWO]
    (List.range 10).all (fun n =>
      execDotF64StrictVecWithEpilogue concreteIeeeAlu n 0 9 F64_ZERO m ==
      execDotF64Scalar concreteIeeeAlu n 0 9 F64_ZERO m) = true := by
  decide

/-- Witness 3: 2-pointer `axpyStrictF64` matches scalar across in-place (`dst = src`),
    backward overlap (`dst < src`), disjoint (`src + 4 ≤ dst`), AND forward-overlap fallback! -/
theorem witness_map2_all_alias_regimes :
    let m : Mem := [F64_ONE, F64_TWO, F64_THREE, F64_FOUR, F64_ONE,
                    F64_TWO, F64_THREE, F64_FOUR, F64_ONE, F64_TWO]
    let op := axpyStrictF64Op concreteIeeeAlu F64_TWO
    -- In-place (dst = src = 0, n = 5)
    execMap2VecWithEpilogue op 5 0 0 m = execMap2Scalar op 5 0 0 m ∧
    -- Backward overlap (dst = 0, src = 2, n = 5)
    execMap2VecWithEpilogue op 5 0 2 m = execMap2Scalar op 5 0 2 m ∧
    -- Disjoint (dst = 0, src = 5, n = 5)
    execMap2VecWithEpilogue op 5 0 5 m = execMap2Scalar op 5 0 5 m ∧
    -- Forward overlap fallback (dst = 1, src = 0, n = 5)
    execMap2VecWithEpilogue op 5 1 0 m = execMap2Scalar op 5 1 0 m := by
  decide

/-- Witness 4: 3-pointer `i64x4` `mapAddI64`, `mapSubI64`, `mapXorI64` match scalar for `n = 7`. -/
theorem witness_map3_i64x4_kernels :
    let m : Mem := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
                    11#64, 22#64, 33#64, 44#64, 55#64, 66#64, 77#64,
                    7#64, 6#64, 5#64, 4#64, 3#64, 2#64, 1#64]
    execMap3VecWithEpilogue mapAddI64Op 7 0 7 14 m = execMap3Scalar mapAddI64Op 7 0 7 14 m ∧
    execMap3VecWithEpilogue mapSubI64Op 7 0 7 14 m = execMap3Scalar mapSubI64Op 7 0 7 14 m ∧
    execMap3VecWithEpilogue mapXorI64Op 7 0 7 14 m = execMap3Scalar mapXorI64Op 7 0 7 14 m := by
  decide

/-- Witness 5: Small-step `runVecMachine` on `n = 6` (`q = 1, r = 2`) reaches `.done` with
    `ymmDirty = false` and exact scalar memory equality! -/
theorem witness_small_step_machine_clean_done :
    let m : Mem := [1#64, 2#64, 3#64, 4#64, 5#64, 6#64,
                    10#64, 20#64, 30#64, 40#64, 50#64, 60#64]
    let finalSt := runVecMachine mapAddI64Op 10 (initVecMachine 6 0 6 m)
    finalSt.phase = .done ∧
    finalSt.ymmDirty = false ∧
    some finalSt.mem = execMap2Scalar mapAddI64Op 6 0 6 m := by
  decide

end ZedVerify.Avx2FourWideVectorLaneSound

/-! ### Zero-Trust Kernel Audits (Standard Lean Core Only) -/

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.map2_vec_with_epilogue_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.map2_vec_with_epilogue_sound

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.map3_vec_with_epilogue_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.map3_vec_with_epilogue_sound

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.sumI64_vec_with_epilogue_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.sumI64_vec_with_epilogue_sound

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.dotF64_strict_vec_with_epilogue_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.dotF64_strict_vec_with_epilogue_sound

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.outerAcc4_vec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.outerAcc4_vec_sound

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.vecMachine_wf_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.vecMachine_wf_preserved

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.vecMachine_progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.vecMachine_progress

/-- info: 'ZedVerify.Avx2FourWideVectorLaneSound.vecMachine_done_clean_and_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourWideVectorLaneSound.vecMachine_done_clean_and_exact
