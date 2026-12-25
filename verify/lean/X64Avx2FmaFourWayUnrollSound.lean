/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 AVX2+FMA 4-Accumulator Unrolled Inner Loops (`16 f64`/iter + vector/scalar tail)
  (`zed/backend/x64_full/x64_v11_avx2_fma_unroll.zed`,
   `zed/backend/x64_full/x64_v11_avx2_fma_unroll_helpers.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64Avx2FmaFourWayUnrollSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Partition Completeness (`16`-wide Main + `4`-wide Vector Tail + Scalar Remainder)**:
       For every `n : Nat`, the 3-tier partition (`mainCount16 n = 16 * (n / 16)`,
       `vec4TailCount n = 4 * ((n % 16) / 4)`, `scalarRem3 n = (n % 16) % 4`) and the
       2-tier `x64_v11` partition (`mainCount16 n + n % 16`) cover `[0, n)` with exact
       index-stream equality (`threeTierIndices n = List.range n`,
       `twoTierV11Indices n = List.range n`), zero duplicates (`Nodup`), and exact
       disjointness of the 4 `YMM` accumulator congruence classes.
    2. **Exact Semantic Equivalence for Associative Reductions, Element-Wise Maps,
       Canonical 4-Lane Tree Equivalence & `@approx` Bounded Error**:
       - For any commutative monoid `(α, 0, +)`, both the 3-tier (`16`-wide + `4`-wide +
         scalar) and 2-tier `x64_v11` (`16`-wide + `enc_hred4_accum` + scalar) 4-accumulator
         reductions equal the sequential scalar reduction for all `n : Nat` (including
         non-zero initial accumulator `matmulK`).
       - For element-wise map kernels (`#axpyFma`, `#fftButterfly`) under `no_alias`,
         the 4x-unrolled AVX2+FMA loop is bit-exact for ANY non-associative `fma`/`fnma`.
       - Under `canonical_tree_order`, the 4-accumulator `vfmadd231pd` + `enc_hred4_accum`
         (`vaddpd` + `vhaddpd` + `vextractf128` + `vaddsd`) + tail reduction is bit-exact
         for arbitrary non-associative IEEE-754 operations (`FpOps F` with zero algebraic laws).
       - Under `@approx` (`approx_fp = true`) with per-op rounding bounds `ε_fma`, `ε_add`,
         the error vs. exact mathematical dot product is bounded by `n * ε_fma + 15 * ε_add`
         (2-tier) and `n * ε_fma + 19 * ε_add` (3-tier), yielding a direct scalar-vs-AVX2
         divergence bound `2 * n * ε_fma + 15 * ε_add` (2-tier) and `2 * n * ε_fma + 19 * ε_add`
         (3-tier) with strictly `O(1)` horizontal-epilogue overhead.
    3. **Zero Out-of-Bounds Memory Accesses (`n ≤ len`) & `x64_v11` Fail-Closed Guards**:
       For all `n len : Nat` with `n ≤ len`, every 32-byte `vmovupd`/`vfmadd231pd` access
       at `[base + idx*8 + k*32]` (`k ∈ {0,1,2,3}`, `disp8 ∈ {0,32,64,96}`) and every
       8-byte `vmovsd`/`vfmadd231sd` tail access satisfies `offsetBytes + widthBytes ≤ 8 * len`.
       Fail-closed `x64_v11` contract checks reject `@cryptosafe`, missing `AVX2|FMA`,
       non-zero `elem_rc`, aliasing store kernels, and strict FP reductions.
    4. **Negative-Control Counterexamples & End-to-End Composition**:
       Concrete counterexamples proving that omitting the scalar tail, omitting the 4-wide
       vector tail, violating `n ≤ len`, or dropping `@approx`/`canonical_tree_order` on
       non-associative arithmetic breaks soundness.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64Avx2FmaFourWayUnrollSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/X64Avx2FmaFourWayUnrollSound.lean
-/

namespace ZedVerify.X64Avx2FmaFourWayUnrollSound

/-! ============================================================================
    Part 1: Partition Completeness (16-Wide Main + 4-Wide Tail + Scalar Remainder)
    ============================================================================ -/

/-- Number of 16-element (`4` YMM accumulators × `4 f64` lanes) main-loop iterations. -/
def mainIters16 (n : Nat) : Nat := n / 16

/-- Total elements processed by the 16-wide 4-accumulator main loop (`n & ~15`). -/
def mainCount16 (n : Nat) : Nat := 16 * (n / 16)

/-- Number of 4-element single-YMM vector tail iterations (`∈ {0, 1, 2, 3}`). -/
def vec4TailIters (n : Nat) : Nat := (n % 16) / 4

/-- Total elements processed by the 4-wide vector tail (`∈ {0, 4, 8, 12}`). -/
def vec4TailCount (n : Nat) : Nat := 4 * ((n % 16) / 4)

/-- Total elements processed by the scalar remainder after the 4-wide tail (`n % 4`). -/
def scalarRem3 (n : Nat) : Nat := (n % 16) % 4

/-- Total elements processed by the scalar tail directly after the 16-wide main loop (`x64_v11`). -/
def scalarRem2 (n : Nat) : Nat := n % 16

/-- Arithmetic partition completeness for the 3-tier (`16 + 4 + 1`) loop schedule. -/
theorem partition_three_tier_complete (n : Nat) :
    mainCount16 n + vec4TailCount n + scalarRem3 n = n := by
  unfold mainCount16 vec4TailCount scalarRem3
  omega

/-- Exact range and alignment bounds for each tier of the 3-tier partition. -/
theorem partition_three_tier_bounds (n : Nat) :
    vec4TailIters n < 4 ∧
    scalarRem3 n < 4 ∧
    scalarRem3 n = n % 4 ∧
    mainCount16 n % 16 = 0 ∧
    vec4TailCount n % 4 = 0 ∧
    mainCount16 n + vec4TailCount n = 4 * (n / 4) := by
  unfold vec4TailIters scalarRem3 mainCount16 vec4TailCount
  omega

/-- Arithmetic partition completeness for the 2-tier `x64_v11` (`16 + 1`) loop schedule. -/
theorem partition_two_tier_v11_complete (n : Nat) :
    mainCount16 n + scalarRem2 n = n ∧ scalarRem2 n < 16 := by
  unfold mainCount16 scalarRem2
  omega

/-- `mainCount16 n` matches `v11_vec_lim`'s `n - (n % 16)` preheader limit. -/
theorem mainCount16_eq_sub_mod (n : Nat) :
    mainCount16 n = n - n % 16 := by
  unfold mainCount16
  omega

/-- Contiguous index range `[start, start + count)`. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => rangeFrom start k ++ [start + k]

theorem rangeFrom_length (start count : Nat) :
    (rangeFrom start count).length = count := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp [rangeFrom, ih]

theorem rangeFrom_append (start a b : Nat) :
    rangeFrom start a ++ rangeFrom (start + a) b = rangeFrom start (a + b) := by
  induction b with
  | zero =>
    simp [rangeFrom]
  | succ k ih =>
    have hsucc : a + (k + 1) = (a + k) + 1 := by omega
    rw [hsucc]
    simp only [rangeFrom, ← List.append_assoc, ih, Nat.add_assoc]

theorem rangeFrom_zero_eq_range (n : Nat) :
    rangeFrom 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [rangeFrom, List.range_succ, ih]

/-- Indices of one 4-lane `YMM` vector starting at `base`. -/
def ymm4Indices (base : Nat) : List Nat :=
  [base, base + 1, base + 2, base + 3]

theorem ymm4Indices_eq_rangeFrom (base : Nat) :
    ymm4Indices base = rangeFrom base 4 := by
  simp [ymm4Indices, rangeFrom]

/-- Indices of one 4-accumulator (16-element) unrolled iteration starting at `base`:
    `ymm0` (`+0..+3`), `ymm1` (`+4..+7`), `ymm2` (`+8..+11`), `ymm3` (`+12..+15`). -/
def iter16Indices (base : Nat) : List Nat :=
  ymm4Indices base ++ ymm4Indices (base + 4) ++ ymm4Indices (base + 8) ++ ymm4Indices (base + 12)

theorem iter16Indices_eq_rangeFrom (base : Nat) :
    iter16Indices base = rangeFrom base 16 := by
  unfold iter16Indices
  rw [ymm4Indices_eq_rangeFrom, ymm4Indices_eq_rangeFrom,
      ymm4Indices_eq_rangeFrom, ymm4Indices_eq_rangeFrom]
  rw [rangeFrom_append]
  have h1 : base + 8 = base + (4 + 4) := by omega
  rw [h1, rangeFrom_append]
  have h2 : base + 12 = base + (4 + 4 + 4) := by omega
  rw [h2, rangeFrom_append]

/-- All element indices visited by `q` iterations of the 16-wide 4-accumulator main loop. -/
def main16LoopIndices : Nat → List Nat
  | 0 => []
  | q + 1 => main16LoopIndices q ++ iter16Indices (16 * q)

theorem main16LoopIndices_eq_rangeFrom (q : Nat) :
    main16LoopIndices q = rangeFrom 0 (16 * q) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    simp only [main16LoopIndices, ih, iter16Indices_eq_rangeFrom]
    have hstep := rangeFrom_append 0 (16 * k) 16
    simp only [Nat.zero_add] at hstep
    rw [hstep]
    have h1 : 16 * k + 16 = 16 * (k + 1) := by omega
    rw [h1]

/-- All element indices visited by `t` iterations of the 4-wide vector tail starting at `base`. -/
def vec4TailLoopIndices (base : Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => vec4TailLoopIndices base t ++ ymm4Indices (base + 4 * t)

theorem vec4TailLoopIndices_eq_rangeFrom (base t : Nat) :
    vec4TailLoopIndices base t = rangeFrom base (4 * t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [vec4TailLoopIndices, ih, ymm4Indices_eq_rangeFrom]
    rw [rangeFrom_append]
    have h1 : 4 * k + 4 = 4 * (k + 1) := by omega
    rw [h1]

/-- Complete ordered index stream of the 3-tier (`16 + 4 + 1`) schedule for length `n`. -/
def threeTierIndices (n : Nat) : List Nat :=
  main16LoopIndices (mainIters16 n) ++
  vec4TailLoopIndices (mainCount16 n) (vec4TailIters n) ++
  rangeFrom (mainCount16 n + vec4TailCount n) (scalarRem3 n)

/-- Complete ordered index stream of the 2-tier `x64_v11` (`16 + 1`) schedule for length `n`. -/
def twoTierV11Indices (n : Nat) : List Nat :=
  main16LoopIndices (mainIters16 n) ++
  rangeFrom (mainCount16 n) (scalarRem2 n)

/-- Theorem (1a): Exact index-stream partition completeness for the 3-tier (`16 + 4 + 1`) loop. -/
theorem threeTierIndices_eq_range (n : Nat) :
    threeTierIndices n = List.range n := by
  unfold threeTierIndices
  rw [main16LoopIndices_eq_rangeFrom, vec4TailLoopIndices_eq_rangeFrom]
  have h1 : mainCount16 n = 0 + 16 * mainIters16 n := by
    unfold mainCount16 mainIters16; omega
  have h2 : vec4TailCount n = 4 * vec4TailIters n := by rfl
  rw [h1, rangeFrom_append]
  have h3 : 0 + 16 * mainIters16 n + vec4TailCount n = 0 + (16 * mainIters16 n + 4 * vec4TailIters n) := by
    rw [h2]; omega
  rw [h3, rangeFrom_append, rangeFrom_zero_eq_range]
  have htot : 16 * mainIters16 n + 4 * vec4TailIters n + scalarRem3 n = n := by
    simpa [mainCount16, mainIters16, vec4TailCount, vec4TailIters] using partition_three_tier_complete n
  rw [htot]

/-- Theorem (1b): Exact index-stream partition completeness for the 2-tier `x64_v11` (`16 + 1`) loop. -/
theorem twoTierV11Indices_eq_range (n : Nat) :
    twoTierV11Indices n = List.range n := by
  unfold twoTierV11Indices
  rw [main16LoopIndices_eq_rangeFrom]
  have h1 : mainCount16 n = 0 + 16 * mainIters16 n := by
    unfold mainCount16 mainIters16; omega
  rw [h1, rangeFrom_append, rangeFrom_zero_eq_range]
  have htot : 16 * mainIters16 n + scalarRem2 n = n := by
    simpa [mainCount16, mainIters16] using (partition_two_tier_v11_complete n).1
  rw [htot]

/-- Every index `i < n` appears in `threeTierIndices n` and no index `≥ n` ever appears. -/
theorem threeTierIndices_mem_iff (n i : Nat) :
    i ∈ threeTierIndices n ↔ i < n := by
  rw [threeTierIndices_eq_range, List.mem_range]

/-- Every index `i < n` appears with zero duplicates in `threeTierIndices n`. -/
theorem threeTierIndices_nodup (n : Nat) :
    (threeTierIndices n).Nodup := by
  rw [threeTierIndices_eq_range]
  exact List.nodup_range

/-- Every index `i < n` appears in `twoTierV11Indices n` with zero duplicates. -/
theorem twoTierV11Indices_nodup_and_mem (n : Nat) :
    (twoTierV11Indices n).Nodup ∧ ∀ i, i ∈ twoTierV11Indices n ↔ i < n := by
  rw [twoTierV11Indices_eq_range]
  exact ⟨List.nodup_range, fun i => List.mem_range⟩

/-- Accumulator congruence-class disjointness: in the 16-wide main loop, distinct
    accumulators `k1 ≠ k2 ∈ {0,1,2,3}` or distinct lanes `l1 ≠ l2 ∈ {0,1,2,3}` or
    distinct iterations `q1 ≠ q2` never collide on the same element index. -/
theorem main16_index_injective (q1 q2 k1 k2 l1 l2 : Nat)
    (hk1 : k1 < 4) (hk2 : k2 < 4) (hl1 : l1 < 4) (hl2 : l2 < 4)
    (heq : 16 * q1 + 4 * k1 + l1 = 16 * q2 + 4 * k2 + l2) :
    q1 = q2 ∧ k1 = k2 ∧ l1 = l2 := by
  omega

/-! ============================================================================
    Part 2: 256-Bit YMM 4-Lane Vector Model & `enc_hred4_accum` Horizontal Epilogue
    ============================================================================ -/

/-- 256-bit `YMM` register holding 4 × 64-bit lanes (`f64` or abstract scalar `α`). -/
structure Ymm4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr

/-- Broadcast a scalar into all 4 lanes (`vbroadcastsd ymm, xmm`). -/
def Ymm4.broadcast (x : α) : Ymm4 α := ⟨x, x, x, x⟩

/-- Lane-wise binary vector op (`vaddpd`, `vsubpd`, `vmulpd`). -/
def Ymm4.map2 (op : α → α → α) (a b : Ymm4 α) : Ymm4 α :=
  ⟨op a.l0 b.l0, op a.l1 b.l1, op a.l2 b.l2, op a.l3 b.l3⟩

/-- Lane-wise fused multiply-add (`vfmadd231pd acc, a, b` → `acc_l' = fma a_l b_l acc_l`). -/
def Ymm4.vfmadd231 (fma : α → α → α → α) (acc a b : Ymm4 α) : Ymm4 α :=
  ⟨fma a.l0 b.l0 acc.l0, fma a.l1 b.l1 acc.l1, fma a.l2 b.l2 acc.l2, fma a.l3 b.l3 acc.l3⟩

/-- Load 4 contiguous elements starting at `base` (`vmovupd ymm, [ptr + base*8]`). -/
def Ymm4.load4 (arr : Nat → α) (base : Nat) : Ymm4 α :=
  ⟨arr base, arr (base + 1), arr (base + 2), arr (base + 3)⟩

/-- Exact model of `vhaddpd ymm0, ymm0, ymm0` + `vextractf128 xmm1, ymm0, 1` +
    `vaddsd xmm0, xmm0, xmm1` on a single `YMM` register:
    `(l0 + l1) + (l2 + l3)`. -/
def hred1Ymm (add : α → α → α) (v : Ymm4 α) : α :=
  add (add v.l0 v.l1) (add v.l2 v.l3)

/-- Exact model of `enc_hred4_accum` (`x64_v11_avx2_fma_unroll_helpers.zed:179-190`):
    1. `vaddpd ymm0, ymm0, ymm1`
    2. `vaddpd ymm2, ymm2, ymm3`
    3. `vaddpd ymm0, ymm0, ymm2`
    4. `vhaddpd ymm0, ymm0, ymm0`
    5. `vextractf128 xmm1, ymm0, 1`
    6. `vaddsd xmm0, xmm0, xmm1` -/
def hred4Accum (add : α → α → α) (a0 a1 a2 a3 : Ymm4 α) : α :=
  let s01 := Ymm4.map2 add a0 a1
  let s23 := Ymm4.map2 add a2 a3
  let s   := Ymm4.map2 add s01 s23
  hred1Ymm add s

/-- State of the 4 independent `YMM` accumulators (`ymm0..ymm3`). -/
structure FourAcc (α : Type) where
  acc0 : Ymm4 α
  acc1 : Ymm4 α
  acc2 : Ymm4 α
  acc3 : Ymm4 α
  deriving DecidableEq, Repr

def FourAcc.zero (z : α) : FourAcc α :=
  ⟨Ymm4.broadcast z, Ymm4.broadcast z, Ymm4.broadcast z, Ymm4.broadcast z⟩

/-! ============================================================================
    Part 3: Exact Semantic Equivalence for Associative Reductions & Map Kernels
    ============================================================================ -/

/-- Algebraic structure for exact associative/commutative reductions (e.g., exact sums,
    integer/fixed-point/rational/real reductions). -/
structure CommMonoid (α : Type) where
  zero      : α
  add       : α → α → α
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm  : ∀ x y, add x y = add y x
  zero_add  : ∀ x, add zero x = x
  add_zero  : ∀ x, add x zero = x

/-- Sequential scalar reduction over `[start, start + count)` starting from `init`. -/
def scalarReduceRange (M : CommMonoid α) (term : Nat → α) (start : Nat) : Nat → α → α
  | 0, acc => acc
  | k + 1, acc => M.add (scalarReduceRange M term start k acc) (term (start + k))

/-- Sequential scalar reduction over `[0, n)` starting from `M.zero`. -/
def scalarReduce (M : CommMonoid α) (term : Nat → α) (n : Nat) : α :=
  scalarReduceRange M term 0 n M.zero

theorem scalarReduceRange_init (M : CommMonoid α) (term : Nat → α) (start count : Nat) (init : α) :
    scalarReduceRange M term start count init =
    M.add init (scalarReduceRange M term start count M.zero) := by
  induction count with
  | zero =>
    simp [scalarReduceRange, M.add_zero]
  | succ k ih =>
    simp only [scalarReduceRange, ih]
    rw [M.add_assoc]

theorem scalarReduceRange_split (M : CommMonoid α) (term : Nat → α) (start a b : Nat) (init : α) :
    scalarReduceRange M term start (a + b) init =
    scalarReduceRange M term (start + a) b (scalarReduceRange M term start a init) := by
  induction b with
  | zero =>
    simp [scalarReduceRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [scalarReduceRange, ih]
    rw [Nat.add_assoc]

/-- Sum of 4 lanes in a `Ymm4` equals `hred1Ymm`. -/
theorem hred1Ymm_map2 (M : CommMonoid α) (a b : Ymm4 α) :
    hred1Ymm M.add (Ymm4.map2 M.add a b) = M.add (hred1Ymm M.add a) (hred1Ymm M.add b) := by
  unfold hred1Ymm Ymm4.map2
  have hswap : ∀ p q r s : α,
      M.add (M.add p q) (M.add r s) = M.add (M.add p r) (M.add q s) := by
    intro p q r s
    rw [M.add_assoc, ← M.add_assoc q r s, M.add_comm q r, M.add_assoc r q s, ← M.add_assoc]
  rw [hswap a.l0 b.l0 a.l1 b.l1, hswap a.l2 b.l2 a.l3 b.l3]
  exact hswap (M.add a.l0 a.l1) (M.add b.l0 b.l1) (M.add a.l2 a.l3) (M.add b.l2 b.l3)

theorem hred1Ymm_zero (M : CommMonoid α) :
    hred1Ymm M.add (Ymm4.broadcast M.zero) = M.zero := by
  simp [hred1Ymm, Ymm4.broadcast, M.zero_add]

theorem hred1Ymm_load4_eq_scalar (M : CommMonoid α) (term : Nat → α) (base : Nat) :
    hred1Ymm M.add (Ymm4.load4 term base) = scalarReduceRange M term base 4 M.zero := by
  simp only [hred1Ymm, Ymm4.load4, scalarReduceRange, M.zero_add, Nat.add_zero]
  rw [← M.add_assoc]

/-- `enc_hred4_accum` equals the sum of the 4 individual accumulator horizontal reductions. -/
theorem hred4Accum_eq_sum (M : CommMonoid α) (a0 a1 a2 a3 : Ymm4 α) :
    hred4Accum M.add a0 a1 a2 a3 =
    M.add (M.add (hred1Ymm M.add a0) (hred1Ymm M.add a1))
          (M.add (hred1Ymm M.add a2) (hred1Ymm M.add a3)) := by
  unfold hred4Accum
  rw [hred1Ymm_map2, hred1Ymm_map2, hred1Ymm_map2]

/-- One 16-element main-loop step updating the 4 `YMM` accumulators in parallel. -/
def stepMain16 (add : α → α → α) (term : Nat → α) (base : Nat) (st : FourAcc α) : FourAcc α :=
  { acc0 := Ymm4.map2 add st.acc0 (Ymm4.load4 term base)
    acc1 := Ymm4.map2 add st.acc1 (Ymm4.load4 term (base + 4))
    acc2 := Ymm4.map2 add st.acc2 (Ymm4.load4 term (base + 8))
    acc3 := Ymm4.map2 add st.acc3 (Ymm4.load4 term (base + 12)) }

/-- Run `q` iterations of the 16-wide 4-accumulator main loop. -/
def runMain16 (z : α) (add : α → α → α) (term : Nat → α) : Nat → FourAcc α
  | 0 => FourAcc.zero z
  | q + 1 => stepMain16 add term (16 * q) (runMain16 z add term q)

/-- Run `t` iterations of the 4-wide single-YMM vector tail starting at `base`. -/
def runVec4Tail (z : α) (add : α → α → α) (term : Nat → α) (base : Nat) : Nat → Ymm4 α
  | 0 => Ymm4.broadcast z
  | t + 1 => Ymm4.map2 add (runVec4Tail z add term base t) (Ymm4.load4 term (base + 4 * t))

/-- Full 3-tier (`16`-wide 4-acc + `4`-wide vector tail + scalar remainder) reduction. -/
def unroll4ThreeTierReduce (M : CommMonoid α) (term : Nat → α) (n : Nat) : α :=
  let st := runMain16 M.zero M.add term (mainIters16 n)
  let sMain := hred4Accum M.add st.acc0 st.acc1 st.acc2 st.acc3
  let vTail := runVec4Tail M.zero M.add term (mainCount16 n) (vec4TailIters n)
  let sVec := M.add sMain (hred1Ymm M.add vTail)
  scalarReduceRange M term (mainCount16 n + vec4TailCount n) (scalarRem3 n) sVec

/-- Full 2-tier `x64_v11` (`16`-wide 4-acc + `enc_hred4_accum` + `n % 16` scalar tail) reduction. -/
def unroll4TwoTierV11Reduce (M : CommMonoid α) (term : Nat → α) (n : Nat) : α :=
  let st := runMain16 M.zero M.add term (mainIters16 n)
  let sMain := hred4Accum M.add st.acc0 st.acc1 st.acc2 st.acc3
  scalarReduceRange M term (mainCount16 n) (scalarRem2 n) sMain

theorem hred4Accum_runMain16 (M : CommMonoid α) (term : Nat → α) (q : Nat) :
    hred4Accum M.add
      (runMain16 M.zero M.add term q).acc0
      (runMain16 M.zero M.add term q).acc1
      (runMain16 M.zero M.add term q).acc2
      (runMain16 M.zero M.add term q).acc3 =
    scalarReduceRange M term 0 (16 * q) M.zero := by
  induction q with
  | zero =>
    simp [runMain16, FourAcc.zero, hred4Accum_eq_sum, hred1Ymm_zero, scalarReduceRange, M.zero_add]
  | succ k ih =>
    simp only [runMain16, stepMain16]
    rw [hred4Accum_eq_sum]
    rw [hred1Ymm_map2, hred1Ymm_map2, hred1Ymm_map2, hred1Ymm_map2]
    have hswap : ∀ p q' r s : α,
        M.add (M.add p q') (M.add r s) = M.add (M.add p r) (M.add q' s) := by
      intro p q' r s
      rw [M.add_assoc, ← M.add_assoc q' r s, M.add_comm q' r, M.add_assoc r q' s, ← M.add_assoc]
    rw [hswap (hred1Ymm M.add (runMain16 M.zero M.add term k).acc0)
              (hred1Ymm M.add (Ymm4.load4 term (16 * k)))
              (hred1Ymm M.add (runMain16 M.zero M.add term k).acc1)
              (hred1Ymm M.add (Ymm4.load4 term (16 * k + 4)))]
    rw [hswap (hred1Ymm M.add (runMain16 M.zero M.add term k).acc2)
              (hred1Ymm M.add (Ymm4.load4 term (16 * k + 8)))
              (hred1Ymm M.add (runMain16 M.zero M.add term k).acc3)
              (hred1Ymm M.add (Ymm4.load4 term (16 * k + 12)))]
    rw [hswap]
    rw [← hred4Accum_eq_sum, ih]
    rw [hred1Ymm_load4_eq_scalar, hred1Ymm_load4_eq_scalar,
        hred1Ymm_load4_eq_scalar, hred1Ymm_load4_eq_scalar]
    have h16 : 16 * (k + 1) = 16 * k + (4 + (4 + (4 + 4))) := by omega
    rw [h16]
    rw [scalarReduceRange_split, scalarReduceRange_split, scalarReduceRange_split,
        scalarReduceRange_split]
    rw [scalarReduceRange_init M term (0 + 16 * k + 4 + 4 + 4) 4]
    rw [scalarReduceRange_init M term (0 + 16 * k + 4 + 4) 4]
    rw [scalarReduceRange_init M term (0 + 16 * k + 4) 4]
    rw [scalarReduceRange_init M term (0 + 16 * k) 4]
    have ha : 0 + 16 * k = 16 * k := by omega
    have hc : 16 * k + 4 + 4 = 16 * k + 8 := by omega
    have hd : 16 * k + 4 + 4 + 4 = 16 * k + 12 := by omega
    rw [ha, hc, hd]
    simp only [M.add_assoc]

theorem hred1Ymm_runVec4Tail (M : CommMonoid α) (term : Nat → α) (base t : Nat) :
    hred1Ymm M.add (runVec4Tail M.zero M.add term base t) =
    scalarReduceRange M term base (4 * t) M.zero := by
  induction t with
  | zero =>
    simp [runVec4Tail, hred1Ymm_zero, scalarReduceRange]
  | succ k ih =>
    simp only [runVec4Tail]
    rw [hred1Ymm_map2, ih, hred1Ymm_load4_eq_scalar]
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4, scalarReduceRange_split]
    rw [scalarReduceRange_init M term (base + 4 * k) 4 (scalarReduceRange M term base (4 * k) M.zero)]

/-- Theorem (2a): Exact semantic equivalence of the 3-tier (`16 + 4 + 1`) 4-accumulator
    AVX2+FMA reduction against sequential scalar reduction for any commutative monoid
    and all `n : Nat`. -/
theorem unroll4_three_tier_reduce_equiv_scalar (M : CommMonoid α) (term : Nat → α) (n : Nat) :
    unroll4ThreeTierReduce M term n = scalarReduce M term n := by
  unfold unroll4ThreeTierReduce scalarReduce
  dsimp only
  rw [hred4Accum_runMain16, hred1Ymm_runVec4Tail]
  have h1 : mainCount16 n = 0 + 16 * mainIters16 n := by
    unfold mainCount16 mainIters16; omega
  have h2 : vec4TailCount n = 4 * vec4TailIters n := by rfl
  have hmerge1 :
      M.add (scalarReduceRange M term 0 (16 * mainIters16 n) M.zero)
            (scalarReduceRange M term (mainCount16 n) (4 * vec4TailIters n) M.zero) =
      scalarReduceRange M term 0 (16 * mainIters16 n + 4 * vec4TailIters n) M.zero := by
    rw [scalarReduceRange_split, scalarReduceRange_init M term (0 + 16 * mainIters16 n) (4 * vec4TailIters n), ← h1]
  rw [hmerge1]
  have h3 : mainCount16 n + vec4TailCount n = 0 + (16 * mainIters16 n + 4 * vec4TailIters n) := by
    rw [h1, h2]; omega
  rw [h3, ← scalarReduceRange_split]
  have htot : 16 * mainIters16 n + 4 * vec4TailIters n + scalarRem3 n = n := by
    simpa [mainCount16, mainIters16, vec4TailCount, vec4TailIters] using partition_three_tier_complete n
  rw [htot]

/-- Theorem (2b): Exact semantic equivalence of the 2-tier `x64_v11` (`16 + 1`) 4-accumulator
    AVX2+FMA reduction (`emit_unroll4_red`) against sequential scalar reduction for all `n : Nat`. -/
theorem unroll4_two_tier_v11_reduce_equiv_scalar (M : CommMonoid α) (term : Nat → α) (n : Nat) :
    unroll4TwoTierV11Reduce M term n = scalarReduce M term n := by
  unfold unroll4TwoTierV11Reduce scalarReduce
  dsimp only
  rw [hred4Accum_runMain16]
  have h1 : mainCount16 n = 0 + 16 * mainIters16 n := by
    unfold mainCount16 mainIters16; omega
  rw [h1, ← scalarReduceRange_split]
  have htot : 16 * mainIters16 n + scalarRem2 n = n := by
    simpa [mainCount16, mainIters16] using (partition_two_tier_v11_complete n).1
  rw [htot]

/-- Theorem (2c): Exact equivalence for `#matmulK` with arbitrary initial accumulator `init`
    (mirroring `emit_unroll4_red #matmulK`, which saves `init` in `xmm8`, zeroes `ymm0..ymm3`,
    and adds `xmm8` via `vaddsd` after the scalar tail). -/
theorem matmulK_init_reduce_equiv_scalar (M : CommMonoid α) (term : Nat → α) (init : α) (n : Nat) :
    M.add (unroll4TwoTierV11Reduce M term n) init = scalarReduceRange M term 0 n init := by
  rw [unroll4_two_tier_v11_reduce_equiv_scalar, scalarReduce, M.add_comm, ← scalarReduceRange_init]

/-! ### Element-Wise Map Kernels (`#axpyFma` & `#fftButterfly`) — Exact for ANY Non-Associative FMA -/

/-- Functional array update at index `i`. -/
def upd (arr : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else arr j

/-- Apply a point-wise transformation `f` across a list of indices. -/
def mapAtIndices (f : Nat → α) : List Nat → (Nat → α) → (Nat → α)
  | [], arr => arr
  | i :: rest, arr => mapAtIndices f rest (upd arr i (f i))

theorem mapAtIndices_append (f : Nat → α) (xs ys : List Nat) (arr : Nat → α) :
    mapAtIndices f (xs ++ ys) arr = mapAtIndices f ys (mapAtIndices f xs arr) := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x rest ih =>
    simp [mapAtIndices, ih]

/-- Theorem (2d): For non-aliasing element-wise map kernels (`#axpyFma`: `y[i] ← fma alpha x[i] y[i]`,
    `#fftButterfly`: `u[i] ← fma v[i] w[i] u[i]`, `v[i] ← fnma v[i] w[i] u[i]`), the 3-tier and
    2-tier 4×-unrolled AVX2+FMA schedules produce bit-exact identical arrays to the scalar loop
    for ANY arbitrary `f : Nat → α` (zero associativity or commutativity required). -/
theorem unroll4_elementwise_map_exact (f : Nat → α) (arr : Nat → α) (n : Nat) :
    mapAtIndices f (threeTierIndices n) arr = mapAtIndices f (List.range n) arr ∧
    mapAtIndices f (twoTierV11Indices n) arr = mapAtIndices f (List.range n) arr := by
  rw [threeTierIndices_eq_range, twoTierV11Indices_eq_range]
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 4: Canonical 4-Lane Tree Equivalence & `@approx` Bounded Error
    ============================================================================ -/

/-- Parametric floating-point operations with ZERO algebraic laws (no associativity,
    no commutativity, no distributivity, distinct `fma`). Models IEEE-754 `f64` faithfully. -/
structure FpOps (F : Type) where
  zero : F
  add  : F → F → F
  sub  : F → F → F
  mul  : F → F → F
  fma  : F → F → F → F

/-- One 16-element FMA reduction step on 4 `YMM` accumulators (`vfmadd231pd ymm{0..3}, ...`). -/
def stepMain16Fma (ops : FpOps F) (a b : Nat → F) (base : Nat) (st : FourAcc F) : FourAcc F :=
  { acc0 := Ymm4.vfmadd231 ops.fma st.acc0 (Ymm4.load4 a base) (Ymm4.load4 b base)
    acc1 := Ymm4.vfmadd231 ops.fma st.acc1 (Ymm4.load4 a (base + 4)) (Ymm4.load4 b (base + 4))
    acc2 := Ymm4.vfmadd231 ops.fma st.acc2 (Ymm4.load4 a (base + 8)) (Ymm4.load4 b (base + 8))
    acc3 := Ymm4.vfmadd231 ops.fma st.acc3 (Ymm4.load4 a (base + 12)) (Ymm4.load4 b (base + 12)) }

/-- Run `q` iterations of the 4-accumulator FMA main loop. -/
def runMain16Fma (ops : FpOps F) (a b : Nat → F) : Nat → FourAcc F
  | 0 => FourAcc.zero ops.zero
  | q + 1 => stepMain16Fma ops a b (16 * q) (runMain16Fma ops a b q)

/-- Run `t` iterations of the 4-wide single-YMM FMA vector tail. -/
def runVec4TailFma (ops : FpOps F) (a b : Nat → F) (base : Nat) : Nat → Ymm4 F
  | 0 => Ymm4.broadcast ops.zero
  | t + 1 =>
      Ymm4.vfmadd231 ops.fma (runVec4TailFma ops a b base t)
        (Ymm4.load4 a (base + 4 * t)) (Ymm4.load4 b (base + 4 * t))

/-- Sequential scalar FMA tail (`vfmadd231sd xmm0, xmm1, [rsi + rcx*8]`). -/
def scalarFmaRange (ops : FpOps F) (a b : Nat → F) (start : Nat) : Nat → F → F
  | 0, acc => acc
  | k + 1, acc => ops.fma (a (start + k)) (b (start + k)) (scalarFmaRange ops a b start k acc)

/-- Full 2-tier `x64_v11` AVX2+FMA dot-product kernel (`emit_unroll4_red #dotFma`). -/
def unroll4V11Dot (ops : FpOps F) (a b : Nat → F) (n : Nat) : F :=
  let st := runMain16Fma ops a b (mainIters16 n)
  let sMain := hred4Accum ops.add st.acc0 st.acc1 st.acc2 st.acc3
  scalarFmaRange ops a b (mainCount16 n) (scalarRem2 n) sMain

/-- Full 3-tier (`16`-wide + `4`-wide + scalar) AVX2+FMA dot-product kernel. -/
def unroll4ThreeTierDot (ops : FpOps F) (a b : Nat → F) (n : Nat) : F :=
  let st := runMain16Fma ops a b (mainIters16 n)
  let sMain := hred4Accum ops.add st.acc0 st.acc1 st.acc2 st.acc3
  let vTail := runVec4TailFma ops a b (mainCount16 n) (vec4TailIters n)
  let sVec := ops.add sMain (hred1Ymm ops.add vTail)
  scalarFmaRange ops a b (mainCount16 n + vec4TailCount n) (scalarRem3 n) sVec

/-- Reference scalar FMA dot-product (`0 .. n-1`). -/
def scalarDot (ops : FpOps F) (a b : Nat → F) (n : Nat) : F :=
  scalarFmaRange ops a b 0 n ops.zero

/-- Canonical per-lane FMA chain for accumulator `k ∈ {0..3}` and lane `l ∈ {0..3}`
    over `q` iterations of stride 16: the exact deterministic tree specified by
    `Avx2UnrollContract.canonical_tree_order`. -/
def laneChainFma (ops : FpOps F) (a b : Nat → F) (k l : Nat) : Nat → F
  | 0 => ops.zero
  | q + 1 =>
      let idx := 16 * q + 4 * k + l
      ops.fma (a idx) (b idx) (laneChainFma ops a b k l q)

/-- Canonical 4-lane tree horizontal collapse across 4 accumulators × 4 lanes:
    explicitly matches `vaddpd` (0+1, 2+3, (0+1)+(2+3)) followed by `vhaddpd` + `vextractf128` + `vaddsd`. -/
def canonicalFourAccTree (ops : FpOps F) (a b : Nat → F) (n : Nat) : F :=
  let q := mainIters16 n
  let laneSum (l : Nat) : F :=
    ops.add (ops.add (laneChainFma ops a b 0 l q) (laneChainFma ops a b 1 l q))
            (ops.add (laneChainFma ops a b 2 l q) (laneChainFma ops a b 3 l q))
  let hred := ops.add (ops.add (laneSum 0) (laneSum 1)) (ops.add (laneSum 2) (laneSum 3))
  scalarFmaRange ops a b (mainCount16 n) (scalarRem2 n) hred

theorem runMain16Fma_lanes (ops : FpOps F) (a b : Nat → F) (q : Nat) :
    let st := runMain16Fma ops a b q
    st.acc0 = ⟨laneChainFma ops a b 0 0 q, laneChainFma ops a b 0 1 q,
               laneChainFma ops a b 0 2 q, laneChainFma ops a b 0 3 q⟩ ∧
    st.acc1 = ⟨laneChainFma ops a b 1 0 q, laneChainFma ops a b 1 1 q,
               laneChainFma ops a b 1 2 q, laneChainFma ops a b 1 3 q⟩ ∧
    st.acc2 = ⟨laneChainFma ops a b 2 0 q, laneChainFma ops a b 2 1 q,
               laneChainFma ops a b 2 2 q, laneChainFma ops a b 2 3 q⟩ ∧
    st.acc3 = ⟨laneChainFma ops a b 3 0 q, laneChainFma ops a b 3 1 q,
               laneChainFma ops a b 3 2 q, laneChainFma ops a b 3 3 q⟩ := by
  induction q with
  | zero =>
    simp [runMain16Fma, FourAcc.zero, Ymm4.broadcast, laneChainFma]
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    simp only [runMain16Fma, stepMain16Fma, h0, h1, h2, h3,
               Ymm4.vfmadd231, Ymm4.load4, laneChainFma]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Theorem (2e): Exact canonical 4-lane tree equivalence under `canonical_tree_order`.
    Holds for arbitrary non-associative `FpOps F` (zero algebraic laws assumed). -/
theorem unroll4_v11_exact_canonical_tree_equiv (ops : FpOps F) (a b : Nat → F) (n : Nat) :
    unroll4V11Dot ops a b n = canonicalFourAccTree ops a b n := by
  unfold unroll4V11Dot canonicalFourAccTree
  have hl := runMain16Fma_lanes ops a b (mainIters16 n)
  rcases hl with ⟨h0, h1, h2, h3⟩
  simp only [h0, h1, h2, h3, hred4Accum, hred1Ymm, Ymm4.map2]

/-! ### Quantitative `@approx` Rounding Error Bounds -/

/-- Approximate floating-point error model relative to an exact integer-scaled semantics `val`.
    Imposes NO associativity or commutativity; only per-operation rounding bounds `epsAdd`, `epsFma`. -/
structure ApproxErrorModel (F : Type) (ops : FpOps F) where
  val      : F → Int
  epsAdd   : Nat
  epsFma   : Nat
  val_zero : val ops.zero = 0
  add_err  : ∀ x y, Int.natAbs (val (ops.add x y) - (val x + val y)) ≤ epsAdd
  fma_err  : ∀ a b c, Int.natAbs (val (ops.fma a b c) - (val a * val b + val c)) ≤ epsFma

/-- Exact mathematical dot product over `[start, start + count)`. -/
def exactDotRange (val : F → Int) (a b : Nat → F) (start : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => exactDotRange val a b start k + val (a (start + k)) * val (b (start + k))

/-- Exact mathematical dot product over `[0, n)`. -/
def exactDot (val : F → Int) (a b : Nat → F) (n : Nat) : Int :=
  exactDotRange val a b 0 n

theorem exactDotRange_split (val : F → Int) (a b : Nat → F) (start m k : Nat) :
    exactDotRange val a b start (m + k) =
    exactDotRange val a b start m + exactDotRange val a b (start + m) k := by
  induction k with
  | zero => simp [exactDotRange]
  | succ r ih =>
    have h1 : m + (r + 1) = (m + r) + 1 := by omega
    rw [h1]
    simp only [exactDotRange, ih]
    rw [Nat.add_assoc]
    omega

/-- Triangle inequality for `Int.natAbs` on differences. -/
theorem natAbs_sub_triangle (x y z : Int) :
    Int.natAbs (x - z) ≤ Int.natAbs (x - y) + Int.natAbs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by omega
  rw [h]
  exact Int.natAbs_add_le (x - y) (y - z)

/-- Exact error propagation for one `ops.add`. -/
theorem approx_add_bound (M : ApproxErrorModel F ops) (x y : F) (rx ry : Int) (ex ey : Nat)
    (hx : Int.natAbs (M.val x - rx) ≤ ex)
    (hy : Int.natAbs (M.val y - ry) ≤ ey) :
    Int.natAbs (M.val (ops.add x y) - (rx + ry)) ≤ ex + ey + M.epsAdd := by
  have h1 := M.add_err x y
  have htri := natAbs_sub_triangle (M.val (ops.add x y)) (M.val x + M.val y) (rx + ry)
  have h2 : (M.val x + M.val y) - (rx + ry) = (M.val x - rx) + (M.val y - ry) := by omega
  have h3 : Int.natAbs ((M.val x + M.val y) - (rx + ry)) ≤
      Int.natAbs (M.val x - rx) + Int.natAbs (M.val y - ry) := by
    rw [h2]; exact Int.natAbs_add_le _ _
  omega

/-- Exact error propagation for one `ops.fma`. -/
theorem approx_fma_bound (M : ApproxErrorModel F ops) (a b c : F) (rc : Int) (ec : Nat)
    (hc : Int.natAbs (M.val c - rc) ≤ ec) :
    Int.natAbs (M.val (ops.fma a b c) - (rc + M.val a * M.val b)) ≤ ec + M.epsFma := by
  have h1 := M.fma_err a b c
  have htri := natAbs_sub_triangle (M.val (ops.fma a b c)) (M.val a * M.val b + M.val c)
    (rc + M.val a * M.val b)
  have h2 : (M.val a * M.val b + M.val c) - (rc + M.val a * M.val b) = M.val c - rc := by omega
  rw [h2] at htri
  omega

/-- Error bound for `hred1Ymm` (`vhaddpd` + `vextractf128` + `vaddsd` = 3 adds). -/
theorem hred1Ymm_approx_bound (M : ApproxErrorModel F ops) (v : Ymm4 F)
    (r0 r1 r2 r3 : Int) (e0 e1 e2 e3 : Nat)
    (h0 : Int.natAbs (M.val v.l0 - r0) ≤ e0)
    (h1 : Int.natAbs (M.val v.l1 - r1) ≤ e1)
    (h2 : Int.natAbs (M.val v.l2 - r2) ≤ e2)
    (h3 : Int.natAbs (M.val v.l3 - r3) ≤ e3) :
    Int.natAbs (M.val (hred1Ymm ops.add v) - ((r0 + r1) + (r2 + r3))) ≤
      e0 + e1 + e2 + e3 + 3 * M.epsAdd := by
  unfold hred1Ymm
  have h01 := approx_add_bound M v.l0 v.l1 r0 r1 e0 e1 h0 h1
  have h23 := approx_add_bound M v.l2 v.l3 r2 r3 e2 e3 h2 h3
  have hall := approx_add_bound M (ops.add v.l0 v.l1) (ops.add v.l2 v.l3)
    (r0 + r1) (r2 + r3) (e0 + e1 + M.epsAdd) (e2 + e3 + M.epsAdd) h01 h23
  omega

/-- Exact lane-strided dot sum for accumulator `k`, lane `l`, over `q` iterations. -/
def exactLaneSum (val : F → Int) (a b : Nat → F) (k l : Nat) : Nat → Int
  | 0 => 0
  | q + 1 =>
      let idx := 16 * q + 4 * k + l
      exactLaneSum val a b k l q + val (a idx) * val (b idx)

theorem laneChainFma_approx_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (k l q : Nat) :
    Int.natAbs (M.val (laneChainFma ops a b k l q) - exactLaneSum M.val a b k l q) ≤
      q * M.epsFma := by
  induction q with
  | zero =>
    simp [laneChainFma, exactLaneSum, M.val_zero]
  | succ r ih =>
    simp only [laneChainFma, exactLaneSum]
    have h := approx_fma_bound M (a (16 * r + 4 * k + l)) (b (16 * r + 4 * k + l))
      (laneChainFma ops a b k l r) (exactLaneSum M.val a b k l r) (r * M.epsFma) ih
    have hmul : (r + 1) * M.epsFma = r * M.epsFma + M.epsFma := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Sum of all 16 lane-strided exact sums over `q` iterations equals `exactDotRange 0 (16 * q)`. -/
theorem exactLaneSum_total_eq_exactDot (val : F → Int) (a b : Nat → F) (q : Nat) :
    let ls (l : Nat) : Int :=
      (exactLaneSum val a b 0 l q + exactLaneSum val a b 1 l q) +
      (exactLaneSum val a b 2 l q + exactLaneSum val a b 3 l q)
    ((ls 0 + ls 1) + (ls 2 + ls 3)) = exactDotRange val a b 0 (16 * q) := by
  induction q with
  | zero =>
    simp [exactLaneSum, exactDotRange]
  | succ r ih =>
    have h16 : 16 * (r + 1) = 16 * r + 16 := by omega
    rw [h16, exactDotRange_split]
    rw [← ih]
    simp [exactLaneSum, exactDotRange, Nat.add_assoc]
    omega

/-- Error bound for `hred4Accum` applied to `runMain16Fma` (`16 * q` FMAs + `15` horizontal adds). -/
theorem hred4Accum_main16_approx_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (q : Nat) :
    Int.natAbs (M.val (hred4Accum ops.add
      (runMain16Fma ops a b q).acc0 (runMain16Fma ops a b q).acc1
      (runMain16Fma ops a b q).acc2 (runMain16Fma ops a b q).acc3) -
      exactDotRange M.val a b 0 (16 * q)) ≤ 16 * q * M.epsFma + 15 * M.epsAdd := by
  have hl := runMain16Fma_lanes ops a b q
  rcases hl with ⟨h0, h1, h2, h3⟩
  simp only [h0, h1, h2, h3, hred4Accum, Ymm4.map2]
  let laneExpr (l : Nat) : F :=
    ops.add (ops.add (laneChainFma ops a b 0 l q) (laneChainFma ops a b 1 l q))
            (ops.add (laneChainFma ops a b 2 l q) (laneChainFma ops a b 3 l q))
  let laneExact (l : Nat) : Int :=
    (exactLaneSum M.val a b 0 l q + exactLaneSum M.val a b 1 l q) +
    (exactLaneSum M.val a b 2 l q + exactLaneSum M.val a b 3 l q)
  have hlane : ∀ l : Nat,
      Int.natAbs (M.val (laneExpr l) - laneExact l) ≤ 4 * (q * M.epsFma) + 3 * M.epsAdd := by
    intro l
    have hb0 := laneChainFma_approx_bound M a b 0 l q
    have hb1 := laneChainFma_approx_bound M a b 1 l q
    have hb2 := laneChainFma_approx_bound M a b 2 l q
    have hb3 := laneChainFma_approx_bound M a b 3 l q
    have h01 := approx_add_bound M _ _ _ _ _ _ hb0 hb1
    have h23 := approx_add_bound M _ _ _ _ _ _ hb2 hb3
    have hall := approx_add_bound M _ _ _ _ _ _ h01 h23
    dsimp only [laneExpr, laneExact]
    omega
  have hfinal := hred1Ymm_approx_bound M
    ⟨laneExpr 0, laneExpr 1, laneExpr 2, laneExpr 3⟩
    (laneExact 0) (laneExact 1) (laneExact 2) (laneExact 3)
    (4 * (q * M.epsFma) + 3 * M.epsAdd) (4 * (q * M.epsFma) + 3 * M.epsAdd)
    (4 * (q * M.epsFma) + 3 * M.epsAdd) (4 * (q * M.epsFma) + 3 * M.epsAdd)
    (hlane 0) (hlane 1) (hlane 2) (hlane 3)
  have htot := exactLaneSum_total_eq_exactDot M.val a b q
  dsimp only [laneExact] at hfinal
  rw [htot] at hfinal
  have hmul : 16 * q * M.epsFma = 4 * (q * M.epsFma) + 4 * (q * M.epsFma) +
      4 * (q * M.epsFma) + 4 * (q * M.epsFma) := by
    rw [Nat.mul_assoc]; omega
  dsimp only [laneExpr] at hfinal
  omega

/-- Error bound for the 4-wide vector tail `runVec4TailFma` + `hred1Ymm` (`4 * t` FMAs + `3` adds). -/
def exactVec4Lane (val : F → Int) (a b : Nat → F) (base l : Nat) : Nat → Int
  | 0 => 0
  | t + 1 => exactVec4Lane val a b base l t + val (a (base + 4 * t + l)) * val (b (base + 4 * t + l))

theorem runVec4TailFma_approx_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (base t : Nat) :
    let v := runVec4TailFma ops a b base t
    Int.natAbs (M.val v.l0 - exactVec4Lane M.val a b base 0 t) ≤ t * M.epsFma ∧
    Int.natAbs (M.val v.l1 - exactVec4Lane M.val a b base 1 t) ≤ t * M.epsFma ∧
    Int.natAbs (M.val v.l2 - exactVec4Lane M.val a b base 2 t) ≤ t * M.epsFma ∧
    Int.natAbs (M.val v.l3 - exactVec4Lane M.val a b base 3 t) ≤ t * M.epsFma := by
  induction t with
  | zero =>
    simp [runVec4TailFma, Ymm4.broadcast, exactVec4Lane, M.val_zero]
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    simp only [runVec4TailFma, Ymm4.vfmadd231, Ymm4.load4, exactVec4Lane]
    have hmul : (k + 1) * M.epsFma = k * M.epsFma + M.epsFma := by
      rw [Nat.add_mul, Nat.one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := approx_fma_bound M (a (base + 4 * k)) (b (base + 4 * k)) _ _ _ h0
      simpa [Nat.add_zero, hmul] using h
    · have h := approx_fma_bound M (a (base + 4 * k + 1)) (b (base + 4 * k + 1)) _ _ _ h1
      simpa [hmul] using h
    · have h := approx_fma_bound M (a (base + 4 * k + 2)) (b (base + 4 * k + 2)) _ _ _ h2
      simpa [hmul] using h
    · have h := approx_fma_bound M (a (base + 4 * k + 3)) (b (base + 4 * k + 3)) _ _ _ h3
      simpa [hmul] using h

theorem exactVec4Lane_total_eq_exactDot (val : F → Int) (a b : Nat → F) (base t : Nat) :
    ((exactVec4Lane val a b base 0 t + exactVec4Lane val a b base 1 t) +
     (exactVec4Lane val a b base 2 t + exactVec4Lane val a b base 3 t)) =
    exactDotRange val a b base (4 * t) := by
  induction t with
  | zero => simp [exactVec4Lane, exactDotRange]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4, exactDotRange_split, ← ih]
    simp only [exactVec4Lane, exactDotRange, Nat.add_zero]
    omega

theorem hred1Ymm_vec4Tail_approx_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (base t : Nat) :
    Int.natAbs (M.val (hred1Ymm ops.add (runVec4TailFma ops a b base t)) -
      exactDotRange M.val a b base (4 * t)) ≤ 4 * t * M.epsFma + 3 * M.epsAdd := by
  rcases runVec4TailFma_approx_bound M a b base t with ⟨h0, h1, h2, h3⟩
  have hr := hred1Ymm_approx_bound M _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
  rw [exactVec4Lane_total_eq_exactDot] at hr
  have hmul : 4 * t * M.epsFma = t * M.epsFma + t * M.epsFma + t * M.epsFma + t * M.epsFma := by
    rw [Nat.mul_assoc]; omega
  omega

/-- Error bound for sequential scalar FMA tail `scalarFmaRange`. -/
theorem scalarFmaRange_approx_bound (M : ApproxErrorModel F ops) (a b : Nat → F)
    (start count : Nat) (init : F) (rInit : Int) (eInit : Nat)
    (hInit : Int.natAbs (M.val init - rInit) ≤ eInit) :
    Int.natAbs (M.val (scalarFmaRange ops a b start count init) -
      (rInit + exactDotRange M.val a b start count)) ≤ eInit + count * M.epsFma := by
  induction count with
  | zero =>
    simpa [scalarFmaRange, exactDotRange] using hInit
  | succ k ih =>
    simp only [scalarFmaRange, exactDotRange]
    have h := approx_fma_bound M (a (start + k)) (b (start + k))
      (scalarFmaRange ops a b start k init)
      (rInit + exactDotRange M.val a b start k)
      (eInit + k * M.epsFma) ih
    have hmul : (k + 1) * M.epsFma = k * M.epsFma + M.epsFma := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [Int.add_assoc] at h
    omega

/-- Error bound for the scalar reference dot product. -/
theorem scalarDot_approx_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (n : Nat) :
    Int.natAbs (M.val (scalarDot ops a b n) - exactDot M.val a b n) ≤ n * M.epsFma := by
  unfold scalarDot exactDot
  have h0 : Int.natAbs (M.val ops.zero - 0) ≤ 0 := by simp [M.val_zero]
  have h := scalarFmaRange_approx_bound M a b 0 n ops.zero 0 0 h0
  simpa using h

/-- Theorem (2f): Bounded `@approx` error of the 2-tier `x64_v11` 4-accumulator AVX2+FMA
    dot product vs. exact mathematical dot product (`O(1)` horizontal overhead = `15 * epsAdd`). -/
theorem unroll4_v11_approx_error_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (n : Nat) :
    Int.natAbs (M.val (unroll4V11Dot ops a b n) - exactDot M.val a b n) ≤
      n * M.epsFma + 15 * M.epsAdd := by
  unfold unroll4V11Dot exactDot
  dsimp only
  have hm := hred4Accum_main16_approx_bound M a b (mainIters16 n)
  have ht := scalarFmaRange_approx_bound M a b (mainCount16 n) (scalarRem2 n) _ _ _ hm
  have hsplit : exactDotRange M.val a b 0 (16 * mainIters16 n) +
      exactDotRange M.val a b (mainCount16 n) (scalarRem2 n) = exactDotRange M.val a b 0 n := by
    have h1 : mainCount16 n = 0 + 16 * mainIters16 n := by
      unfold mainCount16 mainIters16; omega
    have htot : 16 * mainIters16 n + scalarRem2 n = n := by
      simpa [mainCount16, mainIters16] using (partition_two_tier_v11_complete n).1
    rw [h1, ← exactDotRange_split, htot]
  rw [hsplit] at ht
  have hmul : 16 * mainIters16 n * M.epsFma + scalarRem2 n * M.epsFma = n * M.epsFma := by
    rw [← Nat.add_mul]
    have htot : 16 * mainIters16 n + scalarRem2 n = n := by
      simpa [mainCount16, mainIters16] using (partition_two_tier_v11_complete n).1
    rw [htot]
  omega

/-- Theorem (2g): Bounded `@approx` error of the 3-tier (`16 + 4 + 1`) AVX2+FMA dot product
    vs. exact mathematical dot product (`O(1)` horizontal overhead = `19 * epsAdd`). -/
theorem unroll4_three_tier_approx_error_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (n : Nat) :
    Int.natAbs (M.val (unroll4ThreeTierDot ops a b n) - exactDot M.val a b n) ≤
      n * M.epsFma + 19 * M.epsAdd := by
  unfold unroll4ThreeTierDot exactDot
  dsimp only
  have hm := hred4Accum_main16_approx_bound M a b (mainIters16 n)
  have hv := hred1Ymm_vec4Tail_approx_bound M a b (mainCount16 n) (vec4TailIters n)
  have hmv := approx_add_bound M _ _ _ _ _ _ hm hv
  have ht := scalarFmaRange_approx_bound M a b (mainCount16 n + vec4TailCount n) (scalarRem3 n) _ _ _ hmv
  have h1 : mainCount16 n = 0 + 16 * mainIters16 n := by
    unfold mainCount16 mainIters16; omega
  have h2 : vec4TailCount n = 4 * vec4TailIters n := by rfl
  have htot : 16 * mainIters16 n + 4 * vec4TailIters n + scalarRem3 n = n := by
    simpa [mainCount16, mainIters16, vec4TailCount, vec4TailIters] using partition_three_tier_complete n
  have hsplit : exactDotRange M.val a b 0 (16 * mainIters16 n) +
      exactDotRange M.val a b (mainCount16 n) (4 * vec4TailIters n) +
      exactDotRange M.val a b (mainCount16 n + vec4TailCount n) (scalarRem3 n) =
      exactDotRange M.val a b 0 n := by
    have hsplit1 : exactDotRange M.val a b 0 (16 * mainIters16 n) +
        exactDotRange M.val a b (mainCount16 n) (4 * vec4TailIters n) =
        exactDotRange M.val a b 0 (16 * mainIters16 n + 4 * vec4TailIters n) := by
      rw [h1, ← exactDotRange_split]
    rw [hsplit1]
    have h3 : mainCount16 n + vec4TailCount n = 0 + (16 * mainIters16 n + 4 * vec4TailIters n) := by
      rw [h1, h2]; omega
    rw [h3, ← exactDotRange_split, htot]
  rw [hsplit] at ht
  have hmul : 16 * mainIters16 n * M.epsFma + 4 * vec4TailIters n * M.epsFma +
      scalarRem3 n * M.epsFma = n * M.epsFma := by
    rw [← Nat.add_mul, ← Nat.add_mul, htot]
  omega

/-- Theorem (2h): Direct scalar-vs-AVX2+FMA divergence bound under `@approx` for both
    2-tier (`≤ 2 * n * epsFma + 15 * epsAdd`) and 3-tier (`≤ 2 * n * epsFma + 19 * epsAdd`). -/
theorem unroll4_vs_scalar_approx_divergence_bound (M : ApproxErrorModel F ops) (a b : Nat → F) (n : Nat) :
    Int.natAbs (M.val (unroll4V11Dot ops a b n) - M.val (scalarDot ops a b n)) ≤
      2 * n * M.epsFma + 15 * M.epsAdd ∧
    Int.natAbs (M.val (unroll4ThreeTierDot ops a b n) - M.val (scalarDot ops a b n)) ≤
      2 * n * M.epsFma + 19 * M.epsAdd := by
  have hs := scalarDot_approx_bound M a b n
  have hs' : Int.natAbs (exactDot M.val a b n - M.val (scalarDot ops a b n)) ≤ n * M.epsFma := by
    have hneg : exactDot M.val a b n - M.val (scalarDot ops a b n) =
        -(M.val (scalarDot ops a b n) - exactDot M.val a b n) := by omega
    rw [hneg, Int.natAbs_neg]
    exact hs
  have h2 := unroll4_v11_approx_error_bound M a b n
  have h3 := unroll4_three_tier_approx_error_bound M a b n
  have ht2 := natAbs_sub_triangle (M.val (unroll4V11Dot ops a b n))
    (exactDot M.val a b n) (M.val (scalarDot ops a b n))
  have ht3 := natAbs_sub_triangle (M.val (unroll4ThreeTierDot ops a b n))
    (exactDot M.val a b n) (M.val (scalarDot ops a b n))
  have h2n : 2 * n * M.epsFma = n * M.epsFma + n * M.epsFma := by
    rw [Nat.two_mul, Nat.add_mul]
  omega

/-! ============================================================================
    Part 5: Zero Out-of-Bounds Memory Accesses (`n ≤ len`) & `x64_v11` Guards
    ============================================================================ -/

/-- Byte-level memory access emitted by `x64_v11` (`[base + idx*8 + disp]`, width `32` or `8`). -/
structure MemAccess where
  offsetBytes : Nat
  widthBytes  : Nat
  deriving DecidableEq, Repr

/-- Safety predicate: a memory access of `widthBytes` starting at `offsetBytes` stays
    strictly within a flat `f64` array of `len` elements (`8 * len` bytes). -/
def accessInBounds (len : Nat) (acc : MemAccess) : Prop :=
  acc.offsetBytes + acc.widthBytes ≤ 8 * len

/-- SIB*8 + disp8 address calculation emitted by `emit_unroll4_red` / `emit_unroll4_axpy` /
    `emit_unroll4_butterfly`: `[base + (16*q)*8 + k*32]` for `k ∈ {0, 1, 2, 3}`. -/
def main16AccessesOfIter (q : Nat) : List MemAccess :=
  [ { offsetBytes := (16 * q) * 8 + 0 * 32, widthBytes := 32 },
    { offsetBytes := (16 * q) * 8 + 1 * 32, widthBytes := 32 },
    { offsetBytes := (16 * q) * 8 + 2 * 32, widthBytes := 32 },
    { offsetBytes := (16 * q) * 8 + 3 * 32, widthBytes := 32 } ]

/-- Memory trace of `q` iterations of the 16-wide 4-accumulator main loop. -/
def main16MemTrace : Nat → List MemAccess
  | 0 => []
  | q + 1 => main16MemTrace q ++ main16AccessesOfIter q

/-- Memory trace of `t` iterations of the 4-wide vector tail starting at element `base`. -/
def vec4TailMemTrace (base : Nat) : Nat → List MemAccess
  | 0 => []
  | t + 1 =>
      vec4TailMemTrace base t ++ [{ offsetBytes := (base + 4 * t) * 8, widthBytes := 32 }]

/-- Memory trace of `r` scalar `vmovsd`/`vfmadd231sd` tail iterations starting at element `base`. -/
def scalarTailMemTrace (base : Nat) : Nat → List MemAccess
  | 0 => []
  | r + 1 =>
      scalarTailMemTrace base r ++ [{ offsetBytes := (base + r) * 8, widthBytes := 8 }]

/-- Complete memory-access trace of the 3-tier (`16 + 4 + 1`) loop for length `n`. -/
def threeTierMemTrace (n : Nat) : List MemAccess :=
  main16MemTrace (mainIters16 n) ++
  vec4TailMemTrace (mainCount16 n) (vec4TailIters n) ++
  scalarTailMemTrace (mainCount16 n + vec4TailCount n) (scalarRem3 n)

/-- Complete memory-access trace of the 2-tier `x64_v11` (`16 + 1`) loop for length `n`. -/
def twoTierV11MemTrace (n : Nat) : List MemAccess :=
  main16MemTrace (mainIters16 n) ++
  scalarTailMemTrace (mainCount16 n) (scalarRem2 n)

/-- SIB*8 displacement equivalence & `disp8` encoding bound (`0, 32, 64, 96 < 128`). -/
theorem sib_disp_eq_elem_offset_and_fits_i8 (q k : Nat) (hk : k < 4) :
    (16 * q) * 8 + k * 32 = (16 * q + 4 * k) * 8 ∧ k * 32 < 128 := by
  omega

theorem main16MemTrace_in_bounds (q len : Nat) (hq : 16 * q ≤ len) :
    ∀ a ∈ main16MemTrace q, accessInBounds len a := by
  induction q with
  | zero =>
    intro a ha; cases ha
  | succ k ih =>
    intro a ha
    simp only [main16MemTrace, List.mem_append] at ha
    cases ha with
    | inl hprev =>
      exact ih (by omega) a hprev
    | inr hcur =>
      simp only [main16AccessesOfIter, List.mem_cons, List.not_mem_nil, or_false] at hcur
      rcases hcur with rfl | rfl | rfl | rfl <;> simp only [accessInBounds] <;> omega

theorem vec4TailMemTrace_in_bounds (base t len : Nat) (ht : base + 4 * t ≤ len) :
    ∀ a ∈ vec4TailMemTrace base t, accessInBounds len a := by
  induction t with
  | zero =>
    intro a ha; cases ha
  | succ k ih =>
    intro a ha
    simp only [vec4TailMemTrace, List.mem_append, List.mem_singleton] at ha
    cases ha with
    | inl hprev =>
      exact ih (by omega) a hprev
    | inr hcur =>
      subst hcur
      simp only [accessInBounds]
      omega

theorem scalarTailMemTrace_in_bounds (base r len : Nat) (hr : base + r ≤ len) :
    ∀ a ∈ scalarTailMemTrace base r, accessInBounds len a := by
  induction r with
  | zero =>
    intro a ha; cases ha
  | succ k ih =>
    intro a ha
    simp only [scalarTailMemTrace, List.mem_append, List.mem_singleton] at ha
    cases ha with
    | inl hprev =>
      exact ih (by omega) a hprev
    | inr hcur =>
      subst hcur
      simp only [accessInBounds]
      omega

/-- Theorem (3a): Zero out-of-bounds memory accesses for the 3-tier (`16 + 4 + 1`) loop
    whenever `n ≤ len`. -/
theorem three_tier_zero_oob (n len : Nat) (hle : n ≤ len) :
    ∀ a ∈ threeTierMemTrace n, accessInBounds len a := by
  intro a ha
  unfold threeTierMemTrace at ha
  simp only [List.mem_append] at ha
  rcases ha with (hm | hv) | hs
  · exact main16MemTrace_in_bounds (mainIters16 n) len
      (by unfold mainIters16; omega) a hm
  · exact vec4TailMemTrace_in_bounds (mainCount16 n) (vec4TailIters n) len
      (by unfold mainCount16 vec4TailIters; omega) a hv
  · exact scalarTailMemTrace_in_bounds (mainCount16 n + vec4TailCount n) (scalarRem3 n) len
      (by unfold mainCount16 vec4TailCount scalarRem3; omega) a hs

/-- Theorem (3b): Zero out-of-bounds memory accesses for the 2-tier `x64_v11` (`16 + 1`) loop
    whenever `n ≤ len`. -/
theorem two_tier_v11_zero_oob (n len : Nat) (hle : n ≤ len) :
    ∀ a ∈ twoTierV11MemTrace n, accessInBounds len a := by
  intro a ha
  unfold twoTierV11MemTrace at ha
  simp only [List.mem_append] at ha
  rcases ha with hm | hs
  · exact main16MemTrace_in_bounds (mainIters16 n) len
      (by unfold mainIters16; omega) a hm
  · exact scalarTailMemTrace_in_bounds (mainCount16 n) (scalarRem2 n) len
      (by unfold mainCount16 scalarRem2; omega) a hs

/-- Element-level bounds safety: every index visited by either schedule satisfies `i < len`
    whenever `n ≤ len`. -/
theorem visited_indices_in_bounds (n len : Nat) (hle : n ≤ len) :
    (∀ i ∈ threeTierIndices n, i < len) ∧ (∀ i ∈ twoTierV11Indices n, i < len) := by
  constructor
  · intro i hi
    rw [threeTierIndices_mem_iff] at hi
    omega
  · intro i hi
    rw [(twoTierV11Indices_nodup_and_mem n).2] at hi
    omega

/-! ### `x64_v11_avx2_fma_unroll` Fail-Closed Contract & Eligibility Model -/

/-- Kernel classes mirrored verbatim from `x64_v11_avx2_fma_unroll_helpers.zed`. -/
inductive Avx2UnrollKind where
  | dotFma
  | axpyFma
  | matmulK
  | fftButterfly
  | nbodyForce
  deriving DecidableEq, Repr

def Avx2UnrollKind.isReduction : Avx2UnrollKind → Bool
  | .dotFma | .matmulK | .nbodyForce => true
  | .axpyFma | .fftButterfly => false

/-- Rejection tags mirrored verbatim from `x64_v11_avx2_fma_unroll_helpers.zed`. -/
inductive Avx2UnrollErr where
  | unsupportedFeature
  | cryptosafeViolation
  | rejectedAliasing
  | rejectedElemRc
  | rejectedFpContract
  deriving DecidableEq, Repr

/-- Contract flags mirrored from `Avx2UnrollContract`. -/
structure Avx2UnrollContract where
  elemRcZero         : Bool
  noAlias            : Bool
  approxFp           : Bool
  canonicalTreeOrder : Bool
  deriving DecidableEq, Repr

/-- Fail-closed eligibility gate mirroring `build_plan` / `emit_v11_avx2_fma_unroll_unit`
    in `zed/backend/x64_full/x64_v11_avx2_fma_unroll.zed`. -/
def checkV11Guards (kind : Avx2UnrollKind) (hasAvx2Fma cryptosafe usesFmaContract : Bool)
    (c : Avx2UnrollContract) : Except Avx2UnrollErr Unit :=
  if cryptosafe then .error .cryptosafeViolation
  else if !hasAvx2Fma then .error .unsupportedFeature
  else if !c.elemRcZero then .error .rejectedElemRc
  else if !kind.isReduction && !c.noAlias then .error .rejectedAliasing
  else if (kind.isReduction && !c.approxFp && !c.canonicalTreeOrder) ||
          (usesFmaContract && !c.approxFp) then .error .rejectedFpContract
  else .ok ()

/-- Theorem (3c): Fail-closed soundness of `checkV11Guards`: acceptance strictly implies
    non-cryptosafe, `AVX2+FMA` present, `elemRcZero`, `noAlias` for store kernels,
    and either `approxFp` or `canonicalTreeOrder` for reduction kernels. -/
theorem checkV11Guards_ok_implies_preconditions
    (kind : Avx2UnrollKind) (hasAvx2Fma cryptosafe usesFmaContract : Bool)
    (c : Avx2UnrollContract)
    (hok : checkV11Guards kind hasAvx2Fma cryptosafe usesFmaContract c = .ok ()) :
    cryptosafe = false ∧
    hasAvx2Fma = true ∧
    c.elemRcZero = true ∧
    (kind.isReduction = false → c.noAlias = true) ∧
    (kind.isReduction = true → c.approxFp = true ∨ c.canonicalTreeOrder = true) ∧
    (usesFmaContract = true → c.approxFp = true) := by
  unfold checkV11Guards at hok
  cases cryptosafe <;> cases hasAvx2Fma <;> cases hrc : c.elemRcZero <;>
  cases hal : c.noAlias <;> cases hap : c.approxFp <;> cases hct : c.canonicalTreeOrder <;>
  cases usesFmaContract <;> cases kind <;> simp_all [Avx2UnrollKind.isReduction]

/-- Theorem (End-to-End Composition): For any `n ≤ len`, associative monoid `M`,
    non-associative `FpOps F` with `@approx` model `AM`, and guarded `x64_v11` contract,
    all three soundness pillars hold simultaneously:
    (1) exact 3-tier & 2-tier index partition completeness,
    (2) exact associative reduction equivalence, canonical 4-lane tree equivalence,
        and bounded `@approx` error vs. scalar, and
    (3) zero out-of-bounds memory accesses across all tiers. -/
theorem x64_v11_avx2_fma_unroll_end_to_end_sound
    {α F : Type} (M : CommMonoid α) (term : Nat → α)
    (ops : FpOps F) (AM : ApproxErrorModel F ops) (a b : Nat → F)
    (n len : Nat) (hle : n ≤ len) :
    (threeTierIndices n = List.range n ∧ twoTierV11Indices n = List.range n) ∧
    (unroll4ThreeTierReduce M term n = scalarReduce M term n ∧
     unroll4TwoTierV11Reduce M term n = scalarReduce M term n) ∧
    (unroll4V11Dot ops a b n = canonicalFourAccTree ops a b n ∧
     Int.natAbs (AM.val (unroll4V11Dot ops a b n) - AM.val (scalarDot ops a b n)) ≤
       2 * n * AM.epsFma + 15 * AM.epsAdd ∧
     Int.natAbs (AM.val (unroll4ThreeTierDot ops a b n) - AM.val (scalarDot ops a b n)) ≤
       2 * n * AM.epsFma + 19 * AM.epsAdd) ∧
    ((∀ acc ∈ threeTierMemTrace n, accessInBounds len acc) ∧
     (∀ acc ∈ twoTierV11MemTrace n, accessInBounds len acc)) := by
  refine ⟨⟨threeTierIndices_eq_range n, twoTierV11Indices_eq_range n⟩,
          ⟨unroll4_three_tier_reduce_equiv_scalar M term n,
           unroll4_two_tier_v11_reduce_equiv_scalar M term n⟩,
          ⟨unroll4_v11_exact_canonical_tree_equiv ops a b n,
           (unroll4_vs_scalar_approx_divergence_bound AM a b n).1,
           (unroll4_vs_scalar_approx_divergence_bound AM a b n).2⟩,
          ⟨three_tier_zero_oob n len hle, two_tier_v11_zero_oob n len hle⟩⟩

/-! ============================================================================
    Part 6: Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Omitting the scalar remainder breaks partition completeness (`n = 17`). -/
theorem neg_ctrl_missing_scalar_tail_incomplete :
    ¬ (∀ n : Nat, mainCount16 n + vec4TailCount n = n) := by
  intro h
  have h17 := h 17
  simp [mainCount16, vec4TailCount] at h17

/-- Negative Control 2: Omitting the 4-wide vector tail while keeping only `n % 4` scalar
    remainder breaks partition completeness (`n = 20`). -/
theorem neg_ctrl_missing_vec4_tail_incomplete :
    ¬ (∀ n : Nat, mainCount16 n + scalarRem3 n = n) := by
  intro h
  have h20 := h 20
  simp [mainCount16, scalarRem3] at h20

/-- Negative Control 3: Violating `n ≤ len` (`n = 16, len = 15`) produces an out-of-bounds
    32-byte AVX2 memory access (`offset 96 + width 32 = 128 > 120 = 8 * 15`). -/
theorem neg_ctrl_n_gt_len_causes_oob :
    ∃ a ∈ twoTierV11MemTrace 16, ¬ accessInBounds 15 a := by
  refine ⟨{ offsetBytes := 96, widthBytes := 32 }, ?_, ?_⟩
  · decide
  · simp only [accessInBounds]; omega

/-- Concrete non-associative saturating-integer arithmetic (`clamp [-10, 10]`) witnessing
    why strict IEEE-754 reductions require `approxFp` or `canonicalTreeOrder`. -/
def satClamp (x : Int) : Int :=
  if x > 10 then 10 else if x < -10 then -10 else x

def satOps : FpOps Int :=
  { zero := 0
    add  := fun x y => satClamp (x + y)
    sub  := fun x y => satClamp (x - y)
    mul  := fun x y => satClamp (x * y)
    fma  := fun a b c => satClamp (a * b + c) }

/-- Negative Control 4: Without associativity (`satOps`), 4-accumulator AVX2+FMA reduction
    can differ from left-to-right scalar reduction (`n = 16`), proving why `checkV11Guards`
    must reject strict FP reductions when `approxFp = false ∧ canonicalTreeOrder = false`. -/
theorem neg_ctrl_nonassoc_fp_breaks_exact_scalar_equiv :
    ∃ (a b : Nat → Int), unroll4V11Dot satOps a b 16 ≠ scalarDot satOps a b 16 := by
  -- a[i] = 1 for all i; b[0] = 10, b[1] = 10, b[4] = -10, others = 0.
  -- Scalar left-to-right: ((0 + 10) + 10) clamps to 10, then 10 + (-10) = 0.
  -- 4-acc AVX2: acc0.l0 = 10, acc0.l1 = 10, acc1.l0 = -10;
  -- vaddpd(acc0, acc1) yields lane0 = 10 + (-10) = 0, lane1 = 10 + 0 = 10; total = 10 ≠ 0!
  let a : Nat → Int := fun _ => 1
  let b : Nat → Int := fun i =>
    if i = 0 then 10 else if i = 1 then 10 else if i = 4 then -10 else 0
  refine ⟨a, b, ?_⟩
  decide

/-- Negative Control 5: Strict FP contract (`approxFp = false, canonicalTreeOrder = false`)
    and `@cryptosafe` functions are rejected fail-closed by `checkV11Guards`. -/
theorem neg_ctrl_strict_fp_and_cryptosafe_rejected :
    checkV11Guards .dotFma true false false ⟨true, true, false, false⟩ =
      .error .rejectedFpContract ∧
    checkV11Guards .dotFma true true false ⟨true, true, true, true⟩ =
      .error .cryptosafeViolation :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    Part 7: Zero-Trust Kernel Axiom Audit (`#print axioms` on EVERY Main Theorem)
    ============================================================================ -/

#print axioms partition_three_tier_complete
#print axioms partition_three_tier_bounds
#print axioms partition_two_tier_v11_complete
#print axioms threeTierIndices_eq_range
#print axioms twoTierV11Indices_eq_range
#print axioms main16_index_injective
#print axioms unroll4_three_tier_reduce_equiv_scalar
#print axioms unroll4_two_tier_v11_reduce_equiv_scalar
#print axioms matmulK_init_reduce_equiv_scalar
#print axioms unroll4_elementwise_map_exact
#print axioms unroll4_v11_exact_canonical_tree_equiv
#print axioms unroll4_v11_approx_error_bound
#print axioms unroll4_three_tier_approx_error_bound
#print axioms unroll4_vs_scalar_approx_divergence_bound
#print axioms three_tier_zero_oob
#print axioms two_tier_v11_zero_oob
#print axioms visited_indices_in_bounds
#print axioms checkV11Guards_ok_implies_preconditions
#print axioms x64_v11_avx2_fma_unroll_end_to_end_sound
#print axioms neg_ctrl_missing_scalar_tail_incomplete
#print axioms neg_ctrl_missing_vec4_tail_incomplete
#print axioms neg_ctrl_n_gt_len_causes_oob
#print axioms neg_ctrl_nonassoc_fp_breaks_exact_scalar_equiv
#print axioms neg_ctrl_strict_fp_and_cryptosafe_rejected

end ZedVerify.X64Avx2FmaFourWayUnrollSound
