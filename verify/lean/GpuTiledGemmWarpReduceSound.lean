/-
  Wave 83 (`w83_lean_04_gpu_tiled_gemm`) — Zero-Trust Lean 4.36 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/GpuTiledGemmWarpReduceSound.lean

  GPU PTX / SPIR-V Shared-Memory Tiled GEMM & Warp/Subgroup Barrier Soundness:
    1. **Associative & Commutative Monoids, Indexed Summation & Block-Tiling Algebra**:
       - General `AssocMonoid α` and `CommAssocMonoid α` with `foldRange` and exact
         integer summation `sumRange`.
       - Block-tiling sum decomposition for exact multiples (`K = T * BK`) and arbitrary `K`
         with ceiling tile count `numKTiles K BK = (K + BK - 1) / BK` and zero-padding.
    2. **2D Block-Tiled Shared-Memory GEMM Equivalence & Non-Aliasing Layout**:
       - Reference GEMM (`gemmRef`) and scaled GEMM (`gemmScaledRef`, `alpha * A * B + beta * C`).
       - Cooperative shared-memory tile loads (`loadTileA`, `loadTileB`) into disjoint
         shared-memory regions `[baseA, baseA + BM * BK)` and `[baseB, baseB + BK * BN)`.
       - Exact equivalence `tiledGemm_eq_gemmRef` and `tiledGemmScaled_eq_ref` for all
         dimensions `M, N, K` and tile sizes `BM, BN, BK > 0`, plus unique 2D output ownership
         and injective row-major shared-memory slot indexing.
    3. **Warp / Subgroup Tree-Reduction Soundness**:
       - Balanced binary tree reduction (`treeReduceLevels`) and bottom-up doubling reduction
         (`strideUpReduce`, strides `1, 2, 4, ..., 2^(k-1)`) proved exact for ANY `AssocMonoid α`.
       - Ordered XOR butterfly reduction (`orderedBflyReduce`, modeling PTX `shfl.sync.bfly.b32`
         and SPIR-V `OpGroupNonUniformShuffleXor`) proved exact on ALL `2^k` lanes for ANY
         `AssocMonoid α` (no commutativity required).
       - Top-down halving reduction (`strideDownReduce`, strides `2^(k-1), ..., 2, 1`, modeling
         PTX `shfl.sync.down.b32` / shared-memory halving) proved exact for ANY `CommAssocMonoid α`.
       - Split-K warp-reduced tiled GEMM proved identical to `gemmRef` for arbitrary `M, N, K`
         and power-of-two tile width `BK = 2^logW` (e.g., 32-lane PTX warps `logW = 5`).
    4. **Explicit `bar.sync` / `OpControlBarrier` Lowering & RAW/WAR Hazard Prevention**:
       - Dual-target lowering (`lowerWgBarrier`) for PTX `bar.sync` and SPIR-V
         `OpControlBarrier` with full workgroup execution/memory scope and acquire-release
         workgroup memory semantics.
       - Two-barrier tiled GEMM epoch schedule (`bar_load` between Load(t) and Compute(t),
         `bar_reuse` between Compute(t) and Load(t+1)) proved free of RAW, WAR, and WAW
         shared-memory hazards across all K-tiles, plus order-independent operational
         shared-memory flush (`flushPending_order_independent`).
    5. **Master Soundness Theorem & Constructive Negative Controls (CE1–CE5)**:
       - `gpu_tiled_gemm_warp_reduce_master_sound` unifying all four pillars.
       - CE1–CE5 proving necessity of `bar_load` (RAW), `bar_reuse` (WAR), full workgroup
         barrier scope/thread count, monoid associativity, and boundary zero-padding.

  Pure Lean 4.36 core (`Init` only), zero external imports, constructive.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/GpuTiledGemmWarpReduceSound.lean
-/

namespace ZedVerify.GpuTiledGemmWarpReduceSound

/-! ## Section 1: Associative Monoids, Indexed Summation & Block-Tiling Algebra -/

/-- An associative monoid `(α, op, zero)`. Commutativity is NOT required. -/
structure AssocMonoid (α : Type u) where
  op       : α → α → α
  zero     : α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)
  zero_op  : ∀ a : α, op zero a = a
  op_zero  : ∀ a : α, op a zero = a

/-- A commutative associative monoid `(α, op, zero)`. -/
structure CommAssocMonoid (α : Type u) extends AssocMonoid α where
  op_comm : ∀ a b : α, op a b = op b a

/-- Canonical integer additive commutative monoid. -/
def intAddCommMonoid : CommAssocMonoid Int where
  op       := Int.add
  zero     := 0
  op_assoc := Int.add_assoc
  zero_op  := Int.zero_add
  op_zero  := Int.add_zero
  op_comm  := Int.add_comm

/-- Canonical integer additive associative monoid. -/
def intAddMonoid : AssocMonoid Int := intAddCommMonoid.toAssocMonoid

/-- Canonical natural additive commutative monoid. -/
def natAddCommMonoid : CommAssocMonoid Nat where
  op       := Nat.add
  zero     := 0
  op_assoc := Nat.add_assoc
  zero_op  := Nat.zero_add
  op_zero  := Nat.add_zero
  op_comm  := Nat.add_comm

/-- Left-associated fold of `f 0, f 1, ..., f (n - 1)` in an associative monoid. -/
def foldRange {α : Type u} (M : AssocMonoid α) : Nat → (Nat → α) → α
  | 0, _     => M.zero
  | n + 1, f => M.op (foldRange M n f) (f n)

theorem foldRange_zero {α : Type u} (M : AssocMonoid α) (f : Nat → α) :
    foldRange M 0 f = M.zero := rfl

theorem foldRange_succ {α : Type u} (M : AssocMonoid α) (n : Nat) (f : Nat → α) :
    foldRange M (n + 1) f = M.op (foldRange M n f) (f n) := rfl

theorem foldRange_one {α : Type u} (M : AssocMonoid α) (f : Nat → α) :
    foldRange M 1 f = f 0 := by
  simp [foldRange, M.zero_op]

theorem foldRange_congr {α : Type u} (M : AssocMonoid α) (n : Nat) (f g : Nat → α)
    (h : ∀ k, k < n → f k = g k) :
    foldRange M n f = foldRange M n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [foldRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem foldRange_add {α : Type u} (M : AssocMonoid α) (a b : Nat) (f : Nat → α) :
    foldRange M (a + b) f = M.op (foldRange M a f) (foldRange M b (fun k => f (a + k))) := by
  induction b with
  | zero =>
    simp [foldRange, M.op_zero]
  | succ b ih =>
    rw [Nat.add_succ, foldRange_succ, ih, foldRange_succ, M.op_assoc]

theorem foldRange_zero_fn {α : Type u} (M : AssocMonoid α) (n : Nat) (f : Nat → α)
    (h : ∀ k, k < n → f k = M.zero) :
    foldRange M n f = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [foldRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), M.zero_op]

/-- Pointwise combination in a commutative associative monoid distributes over `foldRange`. -/
theorem foldRange_op_distrib {α : Type u} (M : CommAssocMonoid α) (n : Nat) (f g : Nat → α) :
    foldRange M.toAssocMonoid n (fun i => M.op (f i) (g i)) =
      M.op (foldRange M.toAssocMonoid n f) (foldRange M.toAssocMonoid n g) := by
  induction n with
  | zero =>
    simp [foldRange, M.zero_op]
  | succ n ih =>
    simp only [foldRange]
    rw [ih]
    rw [M.op_assoc, ← M.op_assoc (foldRange M.toAssocMonoid n g) (f n) (g n),
        M.op_comm (foldRange M.toAssocMonoid n g) (f n),
        M.op_assoc (f n) (foldRange M.toAssocMonoid n g) (g n),
        ← M.op_assoc]

/-- Block-tiling decomposition for any associative monoid: folding `numTiles * B` elements
    equals folding `numTiles` tiles, each folding `B` contiguous elements. -/
theorem foldRange_mul_split {α : Type u} (M : AssocMonoid α) (numTiles B : Nat) (f : Nat → α) :
    foldRange M (numTiles * B) f =
      foldRange M numTiles (fun t => foldRange M B (fun k => f (t * B + k))) := by
  induction numTiles with
  | zero =>
    simp [foldRange]
  | succ t ih =>
    rw [Nat.succ_mul, foldRange_add, ih, foldRange_succ]

/-- Exact integer summation over `[0, n)`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  foldRange intAddMonoid n f

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g :=
  foldRange_congr intAddMonoid n f g h

theorem sumRange_add (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun k => f (a + k)) :=
  foldRange_add intAddMonoid a b f

theorem sumRange_zero_fn (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → f k = 0) :
    sumRange n f = 0 :=
  foldRange_zero_fn intAddMonoid n f h

theorem sumRange_mul_split (numTiles B : Nat) (f : Nat → Int) :
    sumRange (numTiles * B) f =
      sumRange numTiles (fun t => sumRange B (fun k => f (t * B + k))) :=
  foldRange_mul_split intAddMonoid numTiles B f

/-- Ceiling number of K-tiles of width `BK` required to cover length `K`. -/
def numKTiles (K BK : Nat) : Nat :=
  (K + BK - 1) / BK

theorem le_numKTiles_mul (K BK : Nat) (hBK : 0 < BK) :
    K ≤ numKTiles K BK * BK := by
  unfold numKTiles
  cases K with
  | zero => exact Nat.zero_le _
  | succ K' =>
    have hmod : (K' + BK) % BK < BK := Nat.mod_lt _ hBK
    have hdiv : BK * ((K' + BK) / BK) + (K' + BK) % BK = K' + BK := Nat.div_add_mod (K' + BK) BK
    have hsub : K' + 1 + BK - 1 = K' + BK := by omega
    rw [hsub, Nat.mul_comm]
    omega

/-- Zero-padded extension of `f` beyond domain `K`. -/
def padZero (K : Nat) (f : Nat → Int) (k : Nat) : Int :=
  if k < K then f k else 0

theorem sumRange_padZero_ge (K N : Nat) (f : Nat → Int) (hKN : K ≤ N) :
    sumRange N (padZero K f) = sumRange K f := by
  have hN : N = K + (N - K) := (Nat.add_sub_of_le hKN).symm
  rw [hN, sumRange_add]
  have h1 : sumRange K (padZero K f) = sumRange K f := by
    apply sumRange_congr
    intro k hk
    simp [padZero, hk]
  have h2 : sumRange (N - K) (fun k => padZero K f (K + k)) = 0 := by
    apply sumRange_zero_fn
    intro k _
    have hge : ¬ (K + k < K) := by omega
    simp [padZero, hge]
  rw [h1, h2, Int.add_zero]

/-- Arbitrary-K padded block-tiling sum decomposition: works even when `BK` does not divide `K`. -/
theorem sumRange_tiled_padded (K BK : Nat) (hBK : 0 < BK) (f : Nat → Int) :
    sumRange (numKTiles K BK) (fun t => sumRange BK (fun k => padZero K f (t * BK + k))) =
      sumRange K f := by
  rw [← sumRange_mul_split (numKTiles K BK) BK (padZero K f)]
  exact sumRange_padZero_ge K (numKTiles K BK * BK) f (le_numKTiles_mul K BK hBK)

/-! ## Section 2: 2D Block-Tiled Shared-Memory GEMM Equivalence & Memory Layout -/

/-- Exact integer matrix indexed by `(row, col)`. -/
abbrev Matrix := Nat → Nat → Int

/-- Shared-memory 2D tile buffer indexed by local `(row, col)`. -/
abbrev SharedTile := Nat → Nat → Int

/-- Reference full GEMM entry `C[i, j] = ∑_{k=0}^{K-1} A[i, k] * B[k, j]`. -/
def gemmRef (A B : Matrix) (K : Nat) (i j : Nat) : Int :=
  sumRange K (fun k => A i k * B k j)

/-- Reference scaled GEMM entry `D[i, j] = alpha * (A * B)[i, j] + beta * C[i, j]`. -/
def gemmScaledRef (alpha beta : Int) (A B C : Matrix) (K : Nat) (i j : Nat) : Int :=
  alpha * gemmRef A B K i j + beta * C i j

/-- Cooperative shared-memory tile load for matrix `A` at block row `by_`, K-tile `t`. -/
def loadTileA (M K BM BK : Nat) (A : Matrix) (by_ t : Nat) : SharedTile :=
  fun ty k =>
    let row := by_ * BM + ty
    let col := t * BK + k
    if row < M ∧ col < K then A row col else 0

/-- Cooperative shared-memory tile load for matrix `B` at K-tile `t`, block col `bx`. -/
def loadTileB (K N BK BN : Nat) (B : Matrix) (t bx : Nat) : SharedTile :=
  fun k tx =>
    let row := t * BK + k
    let col := bx * BN + tx
    if row < K ∧ col < N then B row col else 0

/-- Inner shared-memory tile FMA accumulation for thread `(ty, tx)` over `k ∈ [0, BK)`. -/
def tileDotAccum (As Bs : SharedTile) (BK : Nat) (ty tx : Nat) : Int :=
  sumRange BK (fun k => As ty k * Bs k tx)

/-- Full 2D block-tiled shared-memory GEMM for thread `(by_, bx, ty, tx)`. -/
def tiledGemm (M N K BM BN BK : Nat) (A B : Matrix) (by_ bx ty tx : Nat) : Int :=
  sumRange (numKTiles K BK) (fun t =>
    let As := loadTileA M K BM BK A by_ t
    let Bs := loadTileB K N BK BN B t bx
    tileDotAccum As Bs BK ty tx)

/-- Scaled 2D block-tiled GEMM `alpha * tiledGemm + beta * C`. -/
def tiledGemmScaled (alpha beta : Int) (M N K BM BN BK : Nat)
    (A B C : Matrix) (by_ bx ty tx : Nat) : Int :=
  let row := by_ * BM + ty
  let col := bx * BN + tx
  alpha * tiledGemm M N K BM BN BK A B by_ bx ty tx + beta * C row col

/-- Pointwise shared-tile product equals the zero-padded global product for in-bounds `(row, col)`. -/
theorem tile_prod_eq_padZero (M N K BM BN BK : Nat) (A B : Matrix)
    (by_ bx ty tx t k : Nat)
    (hRow : by_ * BM + ty < M) (hCol : bx * BN + tx < N) :
    loadTileA M K BM BK A by_ t ty k * loadTileB K N BK BN B t bx k tx =
      padZero K (fun idx => A (by_ * BM + ty) idx * B idx (bx * BN + tx)) (t * BK + k) := by
  unfold loadTileA loadTileB padZero
  by_cases hk : t * BK + k < K
  · simp [hRow, hCol, hk]
  · simp [hk]

/-- **Main Tiled GEMM Block Decomposition Theorem (Arbitrary `M, N, K` and `BK > 0`)**:
    For every in-bounds global output coordinate `(by_ * BM + ty, bx * BN + tx)`,
    the 2D block-tiled shared-memory GEMM equals the reference full GEMM identically. -/
theorem tiledGemm_eq_gemmRef (M N K BM BN BK : Nat) (hBK : 0 < BK)
    (A B : Matrix) (by_ bx ty tx : Nat)
    (hRow : by_ * BM + ty < M) (hCol : bx * BN + tx < N) :
    tiledGemm M N K BM BN BK A B by_ bx ty tx =
      gemmRef A B K (by_ * BM + ty) (bx * BN + tx) := by
  unfold tiledGemm tileDotAccum gemmRef
  have hTiles :
      sumRange (numKTiles K BK) (fun t =>
        sumRange BK (fun k =>
          loadTileA M K BM BK A by_ t ty k * loadTileB K N BK BN B t bx k tx)) =
      sumRange (numKTiles K BK) (fun t =>
        sumRange BK (fun k =>
          padZero K (fun idx => A (by_ * BM + ty) idx * B idx (bx * BN + tx)) (t * BK + k))) := by
    apply sumRange_congr
    intro t _
    apply sumRange_congr
    intro k _
    exact tile_prod_eq_padZero M N K BM BN BK A B by_ bx ty tx t k hRow hCol
  rw [hTiles]
  exact sumRange_tiled_padded K BK hBK (fun idx => A (by_ * BM + ty) idx * B idx (bx * BN + tx))

/-- Exact-multiple specialization (`K = T * BK`): `numKTiles (T * BK) BK = T`. -/
theorem numKTiles_exact_mul (T BK : Nat) (hBK : 0 < BK) :
    numKTiles (T * BK) BK = T := by
  unfold numKTiles
  have h1 : T * BK + BK - 1 = (BK - 1) + BK * T := by
    rw [Nat.mul_comm T BK]
    omega
  rw [h1, Nat.add_mul_div_left _ _ hBK]
  have h2 : (BK - 1) / BK = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Scaled tiled GEMM matches reference `alpha * (A * B) + beta * C` identically. -/
theorem tiledGemmScaled_eq_ref (alpha beta : Int) (M N K BM BN BK : Nat) (hBK : 0 < BK)
    (A B C : Matrix) (by_ bx ty tx : Nat)
    (hRow : by_ * BM + ty < M) (hCol : bx * BN + tx < N) :
    tiledGemmScaled alpha beta M N K BM BN BK A B C by_ bx ty tx =
      gemmScaledRef alpha beta A B C K (by_ * BM + ty) (bx * BN + tx) := by
  unfold tiledGemmScaled gemmScaledRef
  rw [tiledGemm_eq_gemmRef M N K BM BN BK hBK A B by_ bx ty tx hRow hCol]

/-- Row-major linear offset inside a shared-memory tile of column stride `stride`. -/
def rowMajorIdx (base stride r c : Nat) : Nat :=
  base + r * stride + c

/-- Row-major indexing is strictly injective within `[0, stride)` columns, ensuring distinct
    `(r, c)` tile slots never alias in shared memory. -/
theorem rowMajorIdx_injective (base stride r1 c1 r2 c2 : Nat)
    (hc1 : c1 < stride) (hc2 : c2 < stride)
    (heq : rowMajorIdx base stride r1 c1 = rowMajorIdx base stride r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold rowMajorIdx at heq
  have hmul : r1 * stride + c1 = r2 * stride + c2 := by omega
  have hr : r1 = r2 := by
    rcases Nat.lt_trichotomy r1 r2 with hlt | heqr | hgt
    · have : (r1 + 1) * stride ≤ r2 * stride := Nat.mul_le_mul_right stride hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · exact heqr
    · have : (r2 + 1) * stride ≤ r1 * stride := Nat.mul_le_mul_right stride hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  subst hr
  exact ⟨rfl, by omega⟩

/-- Shared-memory `As` and `Bs` tile buffers are disjoint when `baseA + BM * BK ≤ baseB`. -/
theorem shared_tiles_A_B_disjoint (baseA baseB BM BN BK rA cA rB cB : Nat)
    (hrA : rA < BM) (hcA : cA < BK)
    (hsep : baseA + BM * BK ≤ baseB) :
    rowMajorIdx baseA BK rA cA ≠ rowMajorIdx baseB BN rB cB := by
  unfold rowMajorIdx
  have h1 : (rA + 1) * BK ≤ BM * BK := Nat.mul_le_mul_right BK hrA
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Unique 2D tile-grid ownership: distinct global thread coordinates `(by_, bx, ty, tx)`
    within `[0, BM) × [0, BN)` map to distinct output cells `(row, col)`. -/
theorem output_cell_owner_unique (BM BN by1 bx1 ty1 tx1 by2 bx2 ty2 tx2 : Nat)
    (hty1 : ty1 < BM) (htx1 : tx1 < BN) (hty2 : ty2 < BM) (htx2 : tx2 < BN)
    (hRow : by1 * BM + ty1 = by2 * BM + ty2)
    (hCol : bx1 * BN + tx1 = bx2 * BN + tx2) :
    by1 = by2 ∧ bx1 = bx2 ∧ ty1 = ty2 ∧ tx1 = tx2 := by
  have hR := rowMajorIdx_injective 0 BM by1 ty1 by2 ty2 hty1 hty2 (by simp [rowMajorIdx, hRow])
  have hC := rowMajorIdx_injective 0 BN bx1 tx1 bx2 tx2 htx1 htx2 (by simp [rowMajorIdx, hCol])
  exact ⟨hR.1, hC.1, hR.2, hC.2⟩

/-! ## Section 3: Warp / Subgroup Tree-Reduction Soundness -/

/-- Recursive balanced binary tree reduction over `2^k` contiguous lanes starting at `base`. -/
def treeReduceLevels {α : Type u} (op : α → α → α) : Nat → (Nat → α) → Nat → α
  | 0, f, base     => f base
  | k + 1, f, base =>
    op (treeReduceLevels op k f base) (treeReduceLevels op k f (base + 2 ^ k))

/-- Exact equivalence between balanced binary tree reduction and `foldRange` for ANY
    associative monoid `M` (no commutativity required). -/
theorem treeReduceLevels_eq_foldRange {α : Type u} (M : AssocMonoid α) :
    ∀ (k base : Nat) (f : Nat → α),
      treeReduceLevels M.op k f base = foldRange M (2 ^ k) (fun i => f (base + i))
  | 0, base, f => by
    simp [treeReduceLevels, foldRange, M.zero_op]
  | k + 1, base, f => by
    simp only [treeReduceLevels]
    rw [treeReduceLevels_eq_foldRange M k base f,
        treeReduceLevels_eq_foldRange M k (base + 2 ^ k) f]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hpow, foldRange_add]
    congr 1
    apply foldRange_congr
    intro i _
    rw [Nat.add_assoc]

/-- One hardware stride-combining step: lane `i` combines `vals i` with `vals (i + stride)`. -/
def strideStep {α : Type u} (op : α → α → α) (stride : Nat) (vals : Nat → α) : Nat → α :=
  fun i => op (vals i) (vals (i + stride))

/-- Bottom-up doubling warp reduction (strides `1, 2, 4, ..., 2^(k-1)`):
    at stage `s`, active lane `i` combines `[i, i + 2^s)` with `[i + 2^s, i + 2^(s+1))`. -/
def strideUpReduce {α : Type u} (op : α → α → α) : Nat → (Nat → α) → Nat → α
  | 0, vals     => vals
  | k + 1, vals => strideStep op (2 ^ k) (strideUpReduce op k vals)

/-- Bottom-up doubling warp reduction equals `treeReduceLevels` at EVERY base lane,
    for ANY binary operation `op` (without even assuming associativity!). -/
theorem strideUpReduce_eq_treeReduceLevels {α : Type u} (op : α → α → α) :
    ∀ (k : Nat) (vals : Nat → α) (base : Nat),
      strideUpReduce op k vals base = treeReduceLevels op k vals base
  | 0, _, _ => rfl
  | k + 1, vals, base => by
    simp only [strideUpReduce, strideStep, treeReduceLevels]
    rw [strideUpReduce_eq_treeReduceLevels op k vals base,
        strideUpReduce_eq_treeReduceLevels op k vals (base + 2 ^ k)]

/-- Bottom-up doubling warp reduction preserves exact `foldRange` for ANY `AssocMonoid M`. -/
theorem strideUpReduce_eq_foldRange {α : Type u} (M : AssocMonoid α)
    (k : Nat) (vals : Nat → α) :
    strideUpReduce M.op k vals 0 = foldRange M (2 ^ k) vals := by
  rw [strideUpReduce_eq_treeReduceLevels, treeReduceLevels_eq_foldRange]
  apply foldRange_congr
  intro i _
  simp

/-- Top-down halving warp/shared-memory reduction (strides `2^(k-1), ..., 2, 1`, modeling
    PTX `shfl.sync.down.b32` with `16, 8, 4, 2, 1` and classic shared-memory tree reduction). -/
def strideDownReduce {α : Type u} (op : α → α → α) : Nat → (Nat → α) → Nat → α
  | 0, vals     => vals
  | k + 1, vals => strideDownReduce op k (strideStep op (2 ^ k) vals)

/-- Top-down halving reduction preserves exact `foldRange` at lane `0` for ANY
    `CommAssocMonoid M` (including integer/exact summation across 32-lane PTX warps
    and 64-lane SPIR-V subgroups). -/
theorem strideDownReduce_eq_foldRange {α : Type u} (M : CommAssocMonoid α) :
    ∀ (k : Nat) (vals : Nat → α) (base : Nat),
      strideDownReduce M.op k vals base =
        foldRange M.toAssocMonoid (2 ^ k) (fun i => vals (base + i))
  | 0, vals, base => by
    simp [strideDownReduce, foldRange, M.zero_op]
  | k + 1, vals, base => by
    simp only [strideDownReduce]
    rw [strideDownReduce_eq_foldRange M k (strideStep M.op (2 ^ k) vals) base]
    unfold strideStep
    rw [foldRange_op_distrib M (2 ^ k) (fun i => vals (base + i)) (fun i => vals (base + i + 2 ^ k))]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hpow, foldRange_add]
    congr 1
    apply foldRange_congr
    intro i _
    congr 1
    omega

/-- Bitwise XOR butterfly partner for lane `i` at stage `s`: `i ^^^ 2^s`. -/
def bflyPartner (i s : Nat) : Nat :=
  i ^^^ (2 ^ s)

/-- Ordered XOR butterfly step (`shfl.sync.bfly.b32` / `OpGroupNonUniformShuffleXor`):
    always places the lower lane index on the left of `op`, preserving non-commutative order. -/
def orderedBflyStep {α : Type u} (op : α → α → α) (s : Nat) (vals : Nat → α) : Nat → α :=
  fun i =>
    let p := bflyPartner i s
    if i < p then op (vals i) (vals p) else op (vals p) (vals i)

/-- Full `k`-stage ordered XOR butterfly reduction across `2^k` lanes (stages `0, 1, ..., k-1`). -/
def orderedBflyReduce {α : Type u} (op : α → α → α) : Nat → (Nat → α) → Nat → α
  | 0, vals     => vals
  | k + 1, vals => orderedBflyStep op k (orderedBflyReduce op k vals)

/-- Block-aligned lower bit-mask: clears the lowest `k` bits of `i` (`(i / 2^k) * 2^k`). -/
def blockBase (k i : Nat) : Nat :=
  (i / 2 ^ k) * 2 ^ k

/-- Bitwise XOR with `2^k` flips bit `k`: adds `2^k` when bit `k` is `0`, subtracts `2^k` when `1`. -/
private theorem xor_pow2_eq : ∀ (k i : Nat),
    (i ^^^ 2 ^ k) = if (i / 2 ^ k) % 2 = 0 then i + 2 ^ k else i - 2 ^ k
  | 0, i => by
    have hdiv : (i ^^^ 1) / 2 = i / 2 := by
      rw [Nat.xor_div_two]
      simp
    have hmod := @Nat.xor_mod_two_eq_one i 1
    have hre1 : i ^^^ 1 = 2 * ((i ^^^ 1) / 2) + (i ^^^ 1) % 2 := (Nat.div_add_mod _ 2).symm
    have hre2 : i = 2 * (i / 2) + i % 2 := (Nat.div_add_mod i 2).symm
    have hlt1 : (i ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt2 : i % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [Nat.pow_zero, Nat.div_one]
    by_cases h0 : i % 2 = 0
    · simp only [h0, ↓reduceIte]
      have h1 : (i ^^^ 1) % 2 = 1 := hmod.mpr (by omega)
      omega
    · simp only [h0, ↓reduceIte]
      have hnot1 : (i ^^^ 1) % 2 ≠ 1 := fun h => hmod.mp h (by omega)
      omega
  | k + 1, i => by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdiv_pow : (2 ^ (k + 1)) / 2 = 2 ^ k := by
      rw [hpow, Nat.mul_div_cancel _ (by decide)]
    have hmod_pow : (2 ^ (k + 1)) % 2 = 0 := by
      rw [hpow, Nat.mul_mod_left]
    have hdiv : (i ^^^ 2 ^ (k + 1)) / 2 = (i / 2) ^^^ 2 ^ k := by
      rw [Nat.xor_div_two, hdiv_pow]
    have hmod_eq : (i ^^^ 2 ^ (k + 1)) % 2 = i % 2 := by
      have hmod := @Nat.xor_mod_two_eq_one i (2 ^ (k + 1))
      have hlt1 : (i ^^^ 2 ^ (k + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hlt2 : i % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hi : i % 2 = 1
      · have h1 : (i ^^^ 2 ^ (k + 1)) % 2 = 1 := hmod.mpr (by omega)
        omega
      · have hnot1 : (i ^^^ 2 ^ (k + 1)) % 2 ≠ 1 := fun h => hmod.mp h (by omega)
        omega
    have ih := xor_pow2_eq k (i / 2)
    have hdiv_idx : i / 2 ^ (k + 1) = (i / 2) / 2 ^ k := by
      rw [hpow, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have hre1 : i ^^^ 2 ^ (k + 1) = 2 * ((i ^^^ 2 ^ (k + 1)) / 2) + (i ^^^ 2 ^ (k + 1)) % 2 :=
      (Nat.div_add_mod _ 2).symm
    have hre2 : i = 2 * (i / 2) + i % 2 := (Nat.div_add_mod i 2).symm
    rw [hdiv_idx]
    by_cases h0 : (i / 2 / 2 ^ k) % 2 = 0
    · simp only [h0, ↓reduceIte] at ih ⊢
      omega
    · simp only [h0, ↓reduceIte] at ih ⊢
      have hge : 2 ^ k ≤ i / 2 := by
        have hpos : 0 < (i / 2) / 2 ^ k := by
          cases hx : (i / 2) / 2 ^ k with
          | zero => simp [hx] at h0
          | succ m => exact Nat.succ_pos m
        have hmul := Nat.mul_le_mul_left (2 ^ k) hpos
        have hle := Nat.div_mul_le_self (i / 2) (2 ^ k)
        rw [Nat.mul_comm] at hle
        omega
      omega

private theorem blockBase_pair_even (i k : Nat) (h0 : (i / 2 ^ k) % 2 = 0) :
    blockBase k i = blockBase (k + 1) i ∧
    blockBase k (i + 2 ^ k) = blockBase (k + 1) i + 2 ^ k := by
  unfold blockBase
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdiv2 : i / 2 ^ (k + 1) = (i / 2 ^ k) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hmul2 : (i / 2 ^ k / 2) * 2 = i / 2 ^ k := by omega
  have h1 : (i / 2 ^ k) * 2 ^ k = (i / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
    rw [hdiv2, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, hmul2]
  have hadd_div : (i + 2 ^ k) / 2 ^ k = i / 2 ^ k + 1 := by
    rw [Nat.add_div_right _ hpow]
  refine ⟨h1, ?_⟩
  rw [hadd_div, Nat.add_mul, Nat.one_mul, h1]

private theorem blockBase_pair_odd (i k : Nat) (h1 : (i / 2 ^ k) % 2 = 1) :
    blockBase k (i - 2 ^ k) = blockBase (k + 1) i ∧
    blockBase k i = blockBase (k + 1) i + 2 ^ k := by
  unfold blockBase
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdiv2 : i / 2 ^ (k + 1) = (i / 2 ^ k) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hrem : i % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow
  have hdiv_eq : i = 2 ^ k * (i / 2 ^ k) + i % 2 ^ k := (Nat.div_add_mod i (2 ^ k)).symm
  have hge1 : 1 ≤ i / 2 ^ k := by
    cases hx : i / 2 ^ k with
    | zero => simp [hx] at h1
    | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
  have hsub_div : (i - 2 ^ k) / 2 ^ k = i / 2 ^ k - 1 := by
    have hsplit : i / 2 ^ k = (i / 2 ^ k - 1) + 1 := by omega
    have h2 : i - 2 ^ k = 2 ^ k * (i / 2 ^ k - 1) + i % 2 ^ k := by
      have hmul : 2 ^ k * (i / 2 ^ k) = 2 ^ k * (i / 2 ^ k - 1) + 2 ^ k := by
        conv => lhs; rw [hsplit]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h2, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hodd : (i / 2 ^ k - 1) = (i / 2 ^ k / 2) * 2 := by omega
  have hbase : (i / 2 ^ k - 1) * 2 ^ k = (i / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
    rw [hdiv2, hodd, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]
  refine ⟨by rw [hsub_div, hbase], ?_⟩
  have hsplit : i / 2 ^ k = (i / 2 ^ k - 1) + 1 := by omega
  conv => lhs; rw [hsplit]
  rw [Nat.add_mul, Nat.one_mul, hbase]

/-- Exact block-tree invariant for ordered XOR butterfly reduction:
    after `k` stages, EVERY lane `i` holds the exact balanced binary tree reduction of
    its aligned `2^k`-lane block `[blockBase k i, blockBase k i + 2^k)`, for ANY op. -/
theorem orderedBflyReduce_eq_treeReduceLevels {α : Type u} (op : α → α → α) :
    ∀ (k : Nat) (vals : Nat → α) (i : Nat),
      orderedBflyReduce op k vals i = treeReduceLevels op k vals (blockBase k i)
  | 0, vals, i => by
    simp [orderedBflyReduce, treeReduceLevels, blockBase]
  | k + 1, vals, i => by
    simp only [orderedBflyReduce, orderedBflyStep, bflyPartner]
    have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hxor := xor_pow2_eq k i
    by_cases h0 : (i / 2 ^ k) % 2 = 0
    · simp only [h0, ↓reduceIte] at hxor
      have hlt : i < i + 2 ^ k := by omega
      simp only [hxor, hlt, ↓reduceIte]
      rw [orderedBflyReduce_eq_treeReduceLevels op k vals i,
          orderedBflyReduce_eq_treeReduceLevels op k vals (i + 2 ^ k)]
      have ⟨hb0, hb1⟩ := blockBase_pair_even i k h0
      rw [hb0, hb1]
      rfl
    · have h1 : (i / 2 ^ k) % 2 = 1 := by omega
      simp only [h0, ↓reduceIte] at hxor
      have hnotlt : ¬ (i < i - 2 ^ k) := by omega
      simp only [hxor, hnotlt, ↓reduceIte]
      rw [orderedBflyReduce_eq_treeReduceLevels op k vals (i - 2 ^ k),
          orderedBflyReduce_eq_treeReduceLevels op k vals i]
      have ⟨hb0, hb1⟩ := blockBase_pair_odd i k h1
      rw [hb0, hb1]
      rfl

/-- **All-Lane Ordered Warp Butterfly Soundness Theorem**:
    For ANY associative monoid `M` (no commutativity needed), after `k` butterfly stages,
    EVERY lane `i < 2^k` holds the exact associative reduction `foldRange M (2^k) vals`. -/
theorem orderedBflyReduce_eq_foldRange {α : Type u} (M : AssocMonoid α)
    (k : Nat) (vals : Nat → α) (i : Nat) (hi : i < 2 ^ k) :
    orderedBflyReduce M.op k vals i = foldRange M (2 ^ k) vals := by
  rw [orderedBflyReduce_eq_treeReduceLevels, treeReduceLevels_eq_foldRange]
  have hbase : blockBase k i = 0 := by
    unfold blockBase
    rw [Nat.div_eq_of_lt hi, Nat.zero_mul]
  rw [hbase]
  apply foldRange_congr
  intro j _
  simp

/-- Split-K Warp-Reduced Tiled GEMM: each K-tile of power-of-two width `2^logW` (e.g., 32 for
    PTX warp `logW = 5`) computes its tile dot-product via hardware warp tree-reduction
    (`orderedBflyReduce`) across the `2^logW` lanes. -/
def warpReducedTiledGemm (M N K BM BN logW : Nat) (A B : Matrix)
    (by_ bx ty tx lane : Nat) : Int :=
  let BK := 2 ^ logW
  sumRange (numKTiles K BK) (fun t =>
    let As := loadTileA M K BM BK A by_ t
    let Bs := loadTileB K N BK BN B t bx
    orderedBflyReduce Int.add logW (fun k => As ty k * Bs k tx) lane)

/-- Split-K warp-reduced tiled GEMM using top-down `shfl.sync.down` reduction on lane `0`. -/
def warpDownTiledGemm (M N K BM BN logW : Nat) (A B : Matrix)
    (by_ bx ty tx : Nat) : Int :=
  let BK := 2 ^ logW
  sumRange (numKTiles K BK) (fun t =>
    let As := loadTileA M K BM BK A by_ t
    let Bs := loadTileB K N BK BN B t bx
    strideDownReduce Int.add logW (fun k => As ty k * Bs k tx) 0)

/-- **Split-K Warp-Reduced Tiled GEMM Soundness (Ordered Butterfly, All Lanes)**:
    Every lane `lane < 2^logW` computes the exact reference GEMM entry `gemmRef A B K row col`. -/
theorem warpReducedTiledGemm_eq_gemmRef (M N K BM BN logW : Nat)
    (A B : Matrix) (by_ bx ty tx lane : Nat)
    (hRow : by_ * BM + ty < M) (hCol : bx * BN + tx < N)
    (hLane : lane < 2 ^ logW) :
    warpReducedTiledGemm M N K BM BN logW A B by_ bx ty tx lane =
      gemmRef A B K (by_ * BM + ty) (bx * BN + tx) := by
  have hBK : 0 < 2 ^ logW := Nat.pow_pos (by decide)
  rw [← tiledGemm_eq_gemmRef M N K BM BN (2 ^ logW) hBK A B by_ bx ty tx hRow hCol]
  unfold warpReducedTiledGemm tiledGemm tileDotAccum sumRange
  apply foldRange_congr
  intro t _
  dsimp only
  exact orderedBflyReduce_eq_foldRange intAddMonoid logW
    (fun k => loadTileA M K BM (2 ^ logW) A by_ t ty k * loadTileB K N (2 ^ logW) BN B t bx k tx)
    lane hLane

/-- **Split-K Warp-Reduced Tiled GEMM Soundness (Top-Down Halving `shfl.sync.down`, Lane 0)**:
    Lane 0 computes the exact reference GEMM entry `gemmRef A B K row col`. -/
theorem warpDownTiledGemm_eq_gemmRef (M N K BM BN logW : Nat)
    (A B : Matrix) (by_ bx ty tx : Nat)
    (hRow : by_ * BM + ty < M) (hCol : bx * BN + tx < N) :
    warpDownTiledGemm M N K BM BN logW A B by_ bx ty tx =
      gemmRef A B K (by_ * BM + ty) (bx * BN + tx) := by
  have hBK : 0 < 2 ^ logW := Nat.pow_pos (by decide)
  rw [← tiledGemm_eq_gemmRef M N K BM BN (2 ^ logW) hBK A B by_ bx ty tx hRow hCol]
  unfold warpDownTiledGemm tiledGemm tileDotAccum sumRange
  apply foldRange_congr
  intro t _
  dsimp only
  have h := strideDownReduce_eq_foldRange intAddCommMonoid logW
    (fun k => loadTileA M K BM (2 ^ logW) A by_ t ty k * loadTileB K N (2 ^ logW) BN B t bx k tx) 0
  change strideDownReduce intAddCommMonoid.op logW _ 0 = _
  rw [h]
  apply foldRange_congr
  intro k _
  simp

/-! ## Section 4: Explicit `bar.sync` / `OpControlBarrier` Lowering & RAW/WAR Hazard Freedom -/

/-- GPU compilation target backend. -/
inductive GpuTarget where
  | ptx
  | spirv
  deriving DecidableEq, Repr

/-- SPIR-V execution and memory synchronization scopes. -/
inductive SpirvScope where
  | device
  | workgroup
  | subgroup
  | invocation
  deriving DecidableEq, Repr

/-- SPIR-V memory semantics bitflags for `OpControlBarrier`. -/
structure SpirvMemSem where
  acquire      : Bool
  release      : Bool
  workgroupMem : Bool
  deriving DecidableEq, Repr

/-- Lowered GPU synchronization instruction. -/
inductive LowBarrier where
  | ptxBarSync (barrierId : Nat) (threadCount : Nat)
  | spirvControlBarrier (execScope : SpirvScope) (memScope : SpirvScope) (sem : SpirvMemSem)
  | nop
  deriving DecidableEq, Repr

/-- Decidable check that a lowered barrier enforces full workgroup execution synchronization
    and acquire-release visibility over shared (`__shared__` / `Workgroup`) memory. -/
def LowBarrier.isValidWorkgroupBarrier (wgSize : Nat) : LowBarrier → Bool
  | .ptxBarSync bid cnt =>
    decide (bid < 16) && decide (cnt = wgSize) && decide (0 < wgSize)
  | .spirvControlBarrier execScope memScope sem =>
    decide (execScope = .workgroup) &&
    (decide (memScope = .workgroup) || decide (memScope = .device)) &&
    sem.acquire && sem.release && sem.workgroupMem
  | .nop => false

/-- Canonical compiler lowering of a workgroup shared-memory barrier for PTX or SPIR-V. -/
def lowerWgBarrier (target : GpuTarget) (wgSize : Nat) : LowBarrier :=
  match target with
  | .ptx   => .ptxBarSync 0 wgSize
  | .spirv => .spirvControlBarrier .workgroup .workgroup
                { acquire := true, release := true, workgroupMem := true }

/-- Both PTX `bar.sync 0, wgSize` and SPIR-V `OpControlBarrier Workgroup Workgroup AcqRel|WorkgroupMem`
    satisfy `isValidWorkgroupBarrier wgSize` for every non-empty workgroup (`wgSize > 0`). -/
theorem lowerWgBarrier_valid (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize) :
    (lowerWgBarrier target wgSize).isValidWorkgroupBarrier wgSize = true := by
  cases target with
  | ptx =>
    simp [lowerWgBarrier, LowBarrier.isValidWorkgroupBarrier, hWg]
  | spirv =>
    simp [lowerWgBarrier, LowBarrier.isValidWorkgroupBarrier]

/-- Shared-memory access kind. -/
inductive AccessKind where
  | read
  | write
  deriving DecidableEq, Repr

/-- Tiled GEMM K-loop phase within a single K-tile iteration `t`. -/
inductive TilePhase where
  | load    -- Cooperative global -> shared-memory tile write (epoch `2 * t`)
  | compute -- Shared-memory tile read & register FMA accumulation (epoch `2 * t + 1`)
  deriving DecidableEq, Repr

/-- Canonical barrier epoch assigned to `(tile, phase)` in the two-barrier tiled GEMM loop. -/
def phaseEpoch (tile : Nat) (phase : TilePhase) : Nat :=
  match phase with
  | .load    => 2 * tile
  | .compute => 2 * tile + 1

/-- A shared-memory access event executed by thread `tid` during `(tile, phase)`. -/
structure MemEvent where
  tid   : Nat
  tile  : Nat
  phase : TilePhase
  seq   : Nat
  addr  : Nat
  kind  : AccessKind
  deriving DecidableEq, Repr

/-- Epoch of a tiled GEMM memory event. -/
def MemEvent.epoch (e : MemEvent) : Nat :=
  phaseEpoch e.tile e.phase

/-- Barrier schedule assigning a lowered barrier instruction to each epoch boundary `b`.
    Boundary `b` separates epoch `b` from epoch `b + 1`:
    - Even `b = 2 * t`: `bar_load` separating `Load(t)` (writes) from `Compute(t)` (reads) -> prevents RAW.
    - Odd `b = 2 * t + 1`: `bar_reuse` separating `Compute(t)` (reads) from `Load(t+1)` (writes) -> prevents WAR. -/
abbrev BarrierSchedule := Nat → LowBarrier

/-- Standard two-barrier tiled GEMM schedule lowered for `target` and `wgSize`. -/
def tiledGemmBarrierSched (target : GpuTarget) (wgSize : Nat) : BarrierSchedule :=
  fun _ => lowerWgBarrier target wgSize

/-- Barrier-induced happens-before relation between two shared-memory events:
    either same-thread program order (`e1.tid = e2.tid ∧ e1.epoch ≤ e2.epoch ∧ ...`),
    or cross-epoch separation where EVERY barrier boundary `b` with `e1.epoch ≤ b < e2.epoch`
    is a valid workgroup shared-memory barrier. -/
def HappensBefore (sched : BarrierSchedule) (wgSize : Nat) (e1 e2 : MemEvent) : Prop :=
  (e1.tid = e2.tid ∧ (e1.epoch < e2.epoch ∨ (e1.epoch = e2.epoch ∧ e1.seq < e2.seq))) ∨
  (e1.epoch < e2.epoch ∧
    ∀ b : Nat, e1.epoch ≤ b → b < e2.epoch → (sched b).isValidWorkgroupBarrier wgSize = true)

/-- Explicit Read-After-Write (RAW) shared-memory hazard: distinct threads access the same
    shared-memory address with a write `eW` and read `eR` lacking happens-before ordering. -/
def HasRAWHazard (sched : BarrierSchedule) (wgSize : Nat) (eW eR : MemEvent) : Prop :=
  eW.kind = .write ∧ eR.kind = .read ∧ eW.addr = eR.addr ∧ eW.tid ≠ eR.tid ∧
  ¬ HappensBefore sched wgSize eW eR ∧ ¬ HappensBefore sched wgSize eR eW

/-- Explicit Write-After-Read (WAR) shared-memory hazard: distinct threads access the same
    shared-memory address with a read `eR` and write `eW` lacking happens-before ordering. -/
def HasWARHazard (sched : BarrierSchedule) (wgSize : Nat) (eR eW : MemEvent) : Prop :=
  eR.kind = .read ∧ eW.kind = .write ∧ eR.addr = eW.addr ∧ eR.tid ≠ eW.tid ∧
  ¬ HappensBefore sched wgSize eR eW ∧ ¬ HappensBefore sched wgSize eW eR

/-- Explicit Write-After-Write (WAW) shared-memory hazard: distinct threads write the same
    shared-memory address without happens-before ordering. -/
def HasWAWHazard (sched : BarrierSchedule) (wgSize : Nat) (eW1 eW2 : MemEvent) : Prop :=
  eW1.kind = .write ∧ eW2.kind = .write ∧ eW1.addr = eW2.addr ∧ eW1.tid ≠ eW2.tid ∧
  ¬ HappensBefore sched wgSize eW1 eW2 ∧ ¬ HappensBefore sched wgSize eW2 eW1

/-- Combined shared-memory data hazard predicate (RAW ∨ WAR ∨ WAW). -/
def HasSharedMemHazard (sched : BarrierSchedule) (wgSize : Nat) (e1 e2 : MemEvent) : Prop :=
  HasRAWHazard sched wgSize e1 e2 ∨
  HasWARHazard sched wgSize e1 e2 ∨
  HasWAWHazard sched wgSize e1 e2

/-- Phase discipline invariant of a tiled GEMM kernel:
    - Load phase performs only `.write` to shared memory.
    - Compute phase performs only `.read` from shared memory. -/
def TiledGemmPhaseValid (e : MemEvent) : Prop :=
  match e.phase with
  | .load    => e.kind = .write
  | .compute => e.kind = .read

/-- Intra-load write-disjointness invariant: two distinct threads in the same K-tile load phase
    write to distinct shared-memory addresses (guaranteed by injective `rowMajorIdx` ownership
    and disjoint `As`/`Bs` buffers). -/
def IntraLoadWriteDisjoint (e1 e2 : MemEvent) : Prop :=
  e1.phase = .load → e2.phase = .load → e1.tile = e2.tile → e1.tid ≠ e2.tid →
    e1.addr ≠ e2.addr

/-- Under `tiledGemmBarrierSched`, ANY event in an earlier epoch strictly happens-before
    ANY event in a later epoch. -/
theorem tiledGemm_epoch_lt_hb (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize)
    (e1 e2 : MemEvent) (hlt : e1.epoch < e2.epoch) :
    HappensBefore (tiledGemmBarrierSched target wgSize) wgSize e1 e2 := by
  right
  refine ⟨hlt, ?_⟩
  intro b _ _
  exact lowerWgBarrier_valid target wgSize hWg

/-- **RAW Ordering Theorem (`bar_load`)**: Every Load(t) write happens-before every Compute(t) read. -/
theorem tiledGemm_raw_ordered (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize)
    (eW eR : MemEvent) (hTile : eW.tile = eR.tile)
    (hLoad : eW.phase = .load) (hComp : eR.phase = .compute) :
    HappensBefore (tiledGemmBarrierSched target wgSize) wgSize eW eR := by
  apply tiledGemm_epoch_lt_hb target wgSize hWg
  simp [MemEvent.epoch, phaseEpoch, hTile, hLoad, hComp]

/-- **WAR Ordering Theorem (`bar_reuse`)**: Every Compute(t) read happens-before every Load(t+1) write. -/
theorem tiledGemm_war_ordered (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize)
    (eR eW : MemEvent) (hNext : eR.tile < eW.tile)
    (hComp : eR.phase = .compute) (hLoad : eW.phase = .load) :
    HappensBefore (tiledGemmBarrierSched target wgSize) wgSize eR eW := by
  apply tiledGemm_epoch_lt_hb target wgSize hWg
  simp only [MemEvent.epoch, phaseEpoch, hComp, hLoad]
  omega

/-- **Two-Barrier Tiled GEMM Full Shared-Memory Hazard Freedom Theorem**:
    With explicit `bar.sync` (PTX) or `OpControlBarrier` (SPIR-V) placed after every Load(t)
    and after every Compute(t), ANY two valid tiled-GEMM shared-memory events with disjoint
    intra-load write ownership are completely free of RAW, WAR, and WAW hazards! -/
theorem tiled_gemm_two_barrier_hazard_free (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize)
    (e1 e2 : MemEvent)
    (hv1 : TiledGemmPhaseValid e1) (hv2 : TiledGemmPhaseValid e2)
    (hDisj : IntraLoadWriteDisjoint e1 e2) :
    ¬ HasSharedMemHazard (tiledGemmBarrierSched target wgSize) wgSize e1 e2 := by
  intro hHaz
  have hEpochCases : e1.epoch < e2.epoch ∨ e2.epoch < e1.epoch ∨ e1.epoch = e2.epoch := by omega
  rcases hEpochCases with hlt | hgt | heq
  · have hb := tiledGemm_epoch_lt_hb target wgSize hWg e1 e2 hlt
    rcases hHaz with hraw | hwar | hwaw
    · exact hraw.2.2.2.2.1 hb
    · exact hwar.2.2.2.2.1 hb
    · exact hwaw.2.2.2.2.1 hb
  · have hb := tiledGemm_epoch_lt_hb target wgSize hWg e2 e1 hgt
    rcases hHaz with hraw | hwar | hwaw
    · exact hraw.2.2.2.2.2 hb
    · exact hwar.2.2.2.2.2 hb
    · exact hwaw.2.2.2.2.2 hb
  · -- Same epoch: must have same tile AND same phase
    have hSamePhaseTile : e1.tile = e2.tile ∧ e1.phase = e2.phase := by
      cases hp1 : e1.phase <;> cases hp2 : e2.phase
      · simp [MemEvent.epoch, phaseEpoch, hp1, hp2] at heq
        exact ⟨by omega, rfl⟩
      · simp [MemEvent.epoch, phaseEpoch, hp1, hp2] at heq
        omega
      · simp [MemEvent.epoch, phaseEpoch, hp1, hp2] at heq
        omega
      · simp [MemEvent.epoch, phaseEpoch, hp1, hp2] at heq
        exact ⟨by omega, rfl⟩
    rcases hSamePhaseTile with ⟨hTile, hPhase⟩
    cases hp1 : e1.phase
    · -- Both in `.load`: both are `.write`, so RAW/WAR impossible, and WAW impossible by `hDisj`
      have hp2 : e2.phase = .load := by rw [← hPhase, hp1]
      have hk1 : e1.kind = .write := by simpa [TiledGemmPhaseValid, hp1] using hv1
      have hk2 : e2.kind = .write := by simpa [TiledGemmPhaseValid, hp2] using hv2
      rcases hHaz with hraw | hwar | hwaw
      · have hbad := hraw.2.1; rw [hk2] at hbad; exact absurd hbad (by decide)
      · have hbad := hwar.1; rw [hk1] at hbad; exact absurd hbad (by decide)
      · exact hDisj hp1 hp2 hTile hwaw.2.2.2.1 hwaw.2.2.1
    · -- Both in `.compute`: both are `.read`, so RAW/WAR/WAW are all impossible
      have hp2 : e2.phase = .compute := by rw [← hPhase, hp1]
      have hk1 : e1.kind = .read := by simpa [TiledGemmPhaseValid, hp1] using hv1
      have hk2 : e2.kind = .read := by simpa [TiledGemmPhaseValid, hp2] using hv2
      rcases hHaz with hraw | hwar | hwaw
      · have hbad := hraw.1; rw [hk1] at hbad; exact absurd hbad (by decide)
      · have hbad := hwar.2.1; rw [hk2] at hbad; exact absurd hbad (by decide)
      · have hbad := hwaw.1; rw [hk1] at hbad; exact absurd hbad (by decide)

/-! ### Operational Shared-Memory Machine & Order-Independent Barrier Flush -/

/-- Shared-memory array mapping linear slot addresses to `Int` values. -/
abbrev SharedMem := Nat → Int

/-- Point-update a single shared-memory slot. -/
def writeMem (mem : SharedMem) (addr : Nat) (val : Int) : SharedMem :=
  fun a => if a = addr then val else mem a

/-- A buffered shared-memory write pending visibility until the next valid workgroup barrier. -/
structure PendingWrite where
  addr : Nat
  val  : Int
  deriving DecidableEq, Repr

/-- Operational workgroup shared-memory state with buffered intra-epoch writes. -/
structure SharedState where
  mem     : SharedMem
  epoch   : Nat
  pending : List PendingWrite

/-- Record a thread's shared-memory write into the pending epoch buffer (not yet globally visible). -/
def execSharedWrite (st : SharedState) (addr : Nat) (val : Int) : SharedState :=
  { st with pending := st.pending ++ [⟨addr, val⟩] }

/-- Flush a list of pending writes into shared memory in list order. -/
def flushPending (mem : SharedMem) : List PendingWrite → SharedMem
  | []      => mem
  | w :: ws => flushPending (writeMem mem w.addr w.val) ws

/-- Execute a lowered barrier on `SharedState`: a valid workgroup barrier flushes all pending
    writes into `mem` and advances `epoch`; an invalid barrier (`.nop`, incomplete PTX thread count, or
    weak SPIR-V scope/semantics) fails to flush pending writes! -/
def execBarrierStep (st : SharedState) (b : LowBarrier) (wgSize : Nat) : SharedState :=
  if b.isValidWorkgroupBarrier wgSize then
    { mem := flushPending st.mem st.pending, epoch := st.epoch + 1, pending := [] }
  else
    st

/-- Predicate stating that no pending write in `ws` targets address `a`. -/
def addrNotIn (a : Nat) : List PendingWrite → Prop
  | []      => True
  | w :: ws => w.addr ≠ a ∧ addrNotIn a ws

/-- Predicate stating that all pending writes in `ws` target pairwise distinct addresses. -/
def distinctAddrs : List PendingWrite → Prop
  | []      => True
  | w :: ws => addrNotIn w.addr ws ∧ distinctAddrs ws

theorem flushPending_untouched (mem : SharedMem) (ws : List PendingWrite) (a : Nat)
    (h : addrNotIn a ws) :
    flushPending mem ws a = mem a := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [flushPending]
    rw [ih (writeMem mem w.addr w.val) h.2]
    have hne : a ≠ w.addr := Ne.symm h.1
    simp [writeMem, hne]

/-- Post-barrier visibility theorem: if pending writes have distinct addresses and `⟨a, v⟩ ∈ ws`,
    then after flushing, `flushPending mem ws a = v` regardless of other threads' writes. -/
theorem flushPending_lookup_of_distinct (mem : SharedMem) (ws : List PendingWrite)
    (hDist : distinctAddrs ws) (w : PendingWrite) (hMem : w ∈ ws) :
    flushPending mem ws w.addr = w.val := by
  induction ws generalizing mem with
  | nil => cases hMem
  | cons u us ih =>
    rcases List.mem_cons.mp hMem with rfl | hInTail
    · simp only [flushPending]
      rw [flushPending_untouched (writeMem mem w.addr w.val) us w.addr hDist.1]
      simp [writeMem]
    · simp only [flushPending]
      exact ih (writeMem mem u.addr u.val) hDist.2 hInTail

/-- **Order-Independent Barrier Flush Theorem**:
    If two thread-interleaving schedules `ws1, ws2` contain the same set of distinct-address
    pending writes, flushing `ws1` and flushing `ws2` produce identical shared memory! -/
theorem flushPending_order_independent (mem : SharedMem) (ws1 ws2 : List PendingWrite)
    (hDist1 : distinctAddrs ws1) (hDist2 : distinctAddrs ws2)
    (hSame : ∀ w, w ∈ ws1 ↔ w ∈ ws2) :
    ∀ a : Nat, flushPending mem ws1 a = flushPending mem ws2 a := by
  intro a
  by_cases hEx : ∃ v, ⟨a, v⟩ ∈ ws1
  · rcases hEx with ⟨v, hv1⟩
    have hv2 : ⟨a, v⟩ ∈ ws2 := (hSame ⟨a, v⟩).mp hv1
    rw [flushPending_lookup_of_distinct mem ws1 hDist1 ⟨a, v⟩ hv1,
        flushPending_lookup_of_distinct mem ws2 hDist2 ⟨a, v⟩ hv2]
  · have hNot1 : addrNotIn a ws1 := by
      have aux : ∀ (l : List PendingWrite), (¬ ∃ v, ⟨a, v⟩ ∈ l) → addrNotIn a l := by
        intro l hl
        induction l with
        | nil => trivial
        | cons u us ih =>
          refine ⟨?_, ih (fun ⟨v, hv⟩ => hl ⟨v, List.mem_cons_of_mem u hv⟩)⟩
          intro heq
          apply hl
          refine ⟨u.val, List.mem_cons.mpr (Or.inl ?_)⟩
          cases u; simp_all
      exact aux ws1 hEx
    have hNot2 : addrNotIn a ws2 := by
      have hEx2 : ¬ ∃ v, ⟨a, v⟩ ∈ ws2 := fun ⟨v, hv2⟩ => hEx ⟨v, (hSame ⟨a, v⟩).mpr hv2⟩
      have aux : ∀ (l : List PendingWrite), (¬ ∃ v, ⟨a, v⟩ ∈ l) → addrNotIn a l := by
        intro l hl
        induction l with
        | nil => trivial
        | cons u us ih =>
          refine ⟨?_, ih (fun ⟨v, hv⟩ => hl ⟨v, List.mem_cons_of_mem u hv⟩)⟩
          intro heq
          apply hl
          refine ⟨u.val, List.mem_cons.mpr (Or.inl ?_)⟩
          cases u; simp_all
      exact aux ws2 hEx2
    rw [flushPending_untouched mem ws1 a hNot1, flushPending_untouched mem ws2 a hNot2]

/-- Valid lowered barrier makes every buffered tile-load write visible to all threads in the workgroup. -/
theorem execBarrierStep_publishes_writes (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize)
    (st : SharedState) (hDist : distinctAddrs st.pending) (w : PendingWrite) (hMem : w ∈ st.pending) :
    let st' := execBarrierStep st (lowerWgBarrier target wgSize) wgSize
    st'.mem w.addr = w.val ∧ st'.epoch = st.epoch + 1 ∧ st'.pending = [] := by
  have hVal := lowerWgBarrier_valid target wgSize hWg
  simp [execBarrierStep, hVal, flushPending_lookup_of_distinct st.mem st.pending hDist w hMem]

/-! ## Section 5: Master Soundness Theorem & Constructive Negative Controls (CE1–CE5) -/

/-- **Master End-to-End Soundness Theorem (`w83_lean_04_gpu_tiled_gemm`)**:
    Unifies all four pillars of GPU PTX/SPIR-V shared-memory tiled GEMM & warp/subgroup
    barrier soundness:
      1. Arbitrary-dimension 2D block-tiled shared-memory GEMM (and scaled GEMM) matches
         reference full GEMM identically for all `M, N, K` and `BK > 0`.
      2. Both balanced ordered XOR butterfly (`shfl.sync.bfly` / `OpGroupNonUniformShuffleXor`)
         and top-down halving (`shfl.sync.down`) warp reductions preserve exact associative sums
         and compute exact split-K tiled GEMM across all `2^logW` lanes.
      3. Dual PTX (`bar.sync`) and SPIR-V (`OpControlBarrier`) lowering produces valid workgroup
         barriers that guarantee zero RAW, WAR, and WAW shared-memory hazards across all K-tiles.
      4. Operational shared-memory barrier flush is deterministic and order-independent across
         all thread interleavings when intra-load tile ownership is disjoint. -/
theorem gpu_tiled_gemm_warp_reduce_master_sound
    (target : GpuTarget) (wgSize : Nat) (hWg : 0 < wgSize)
    (M N K BM BN logW : Nat)
    (alpha beta : Int) (A B C : Matrix)
    (by_ bx ty tx lane : Nat)
    (hRow : by_ * BM + ty < M) (hCol : bx * BN + tx < N)
    (hLane : lane < 2 ^ logW) :
    -- (1) 2D block-tiled GEMM & scaled GEMM match reference full GEMM
    tiledGemm M N K BM BN (2 ^ logW) A B by_ bx ty tx =
      gemmRef A B K (by_ * BM + ty) (bx * BN + tx) ∧
    tiledGemmScaled alpha beta M N K BM BN (2 ^ logW) A B C by_ bx ty tx =
      gemmScaledRef alpha beta A B C K (by_ * BM + ty) (bx * BN + tx) ∧
    -- (2) Warp butterfly & halving split-K tiled GEMM match reference full GEMM
    warpReducedTiledGemm M N K BM BN logW A B by_ bx ty tx lane =
      gemmRef A B K (by_ * BM + ty) (bx * BN + tx) ∧
    warpDownTiledGemm M N K BM BN logW A B by_ bx ty tx =
      gemmRef A B K (by_ * BM + ty) (bx * BN + tx) ∧
    -- (3) Dual PTX / SPIR-V barrier validity & full RAW/WAR/WAW hazard freedom
    (lowerWgBarrier target wgSize).isValidWorkgroupBarrier wgSize = true ∧
    (∀ e1 e2 : MemEvent, TiledGemmPhaseValid e1 → TiledGemmPhaseValid e2 →
      IntraLoadWriteDisjoint e1 e2 →
      ¬ HasSharedMemHazard (tiledGemmBarrierSched target wgSize) wgSize e1 e2) ∧
    -- (4) Order-independent barrier flush
    (∀ (mem : SharedMem) (ws1 ws2 : List PendingWrite),
      distinctAddrs ws1 → distinctAddrs ws2 → (∀ w, w ∈ ws1 ↔ w ∈ ws2) →
      ∀ a, flushPending mem ws1 a = flushPending mem ws2 a) := by
  have hBK : 0 < 2 ^ logW := Nat.pow_pos (by decide)
  exact ⟨ tiledGemm_eq_gemmRef M N K BM BN (2 ^ logW) hBK A B by_ bx ty tx hRow hCol
        , tiledGemmScaled_eq_ref alpha beta M N K BM BN (2 ^ logW) hBK A B C by_ bx ty tx hRow hCol
        , warpReducedTiledGemm_eq_gemmRef M N K BM BN logW A B by_ bx ty tx lane hRow hCol hLane
        , warpDownTiledGemm_eq_gemmRef M N K BM BN logW A B by_ bx ty tx hRow hCol
        , lowerWgBarrier_valid target wgSize hWg
        , fun e1 e2 hv1 hv2 hDisj =>
            tiled_gemm_two_barrier_hazard_free target wgSize hWg e1 e2 hv1 hv2 hDisj
        , fun mem ws1 ws2 hd1 hd2 hsame =>
            flushPending_order_independent mem ws1 ws2 hd1 hd2 hsame ⟩

/-! ### Constructive Negative-Control Counterexamples (CE1–CE5) -/

/-- **CE1 (Missing Load Barrier -> RAW Hazard & Stale Shared-Memory Read)**:
    Omitting `bar_load` (`.nop` at epoch boundary `0`) causes a RAW hazard between
    thread `0`'s Load(0) write and thread `1`'s Compute(0) read at shared slot `4`,
    and the operational machine leaves shared memory stale (`0 ≠ 42`). -/
theorem ce1_missing_load_barrier_causes_raw_hazard :
    let badSched : BarrierSchedule := fun b => if b = 0 then .nop else lowerWgBarrier .ptx 32
    let eW : MemEvent := ⟨0, 0, .load, 0, 4, .write⟩
    let eR : MemEvent := ⟨1, 0, .compute, 0, 4, .read⟩
    let st0 : SharedState := ⟨fun _ => 0, 0, []⟩
    let st1 := execSharedWrite st0 4 42
    let stBad := execBarrierStep st1 (badSched 0) 32
    HasRAWHazard badSched 32 eW eR ∧ stBad.mem 4 = 0 ∧ stBad.mem 4 ≠ 42 := by
  refine ⟨⟨rfl, rfl, rfl, by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨_, hbar⟩
    · exact absurd ht (by decide)
    · have h0 := hbar 0 (Nat.le_refl 0) (by decide)
      simp [LowBarrier.isValidWorkgroupBarrier] at h0
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨hlt, _⟩
    · exact absurd ht (by decide)
    · exact absurd hlt (by decide)
  · simp [execSharedWrite, execBarrierStep, LowBarrier.isValidWorkgroupBarrier]
  · simp [execSharedWrite, execBarrierStep, LowBarrier.isValidWorkgroupBarrier]

/-- **CE2 (Missing Reuse Barrier -> WAR Hazard Across Consecutive K-Tiles)**:
    Keeping `bar_load` (even boundaries `0, 2`) but omitting `bar_reuse` (`.nop` at odd boundary `1`)
    creates a WAR hazard between thread `0`'s Compute(0) read (epoch `1`) and thread `1`'s
    Load(1) overwrite (epoch `2`) of the same shared-memory slot `4`. -/
theorem ce2_missing_reuse_barrier_causes_war_hazard :
    let badSched : BarrierSchedule := fun b => if b = 1 then .nop else lowerWgBarrier .spirv 32
    let eR : MemEvent := ⟨0, 0, .compute, 0, 4, .read⟩
    let eW : MemEvent := ⟨1, 1, .load, 0, 4, .write⟩
    HasWARHazard badSched 32 eR eW := by
  refine ⟨rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨_, hbar⟩
    · exact absurd ht (by decide)
    · have h1 := hbar 1 (Nat.le_refl 1) (by decide)
      simp [LowBarrier.isValidWorkgroupBarrier] at h1
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨hlt, _⟩
    · exact absurd ht (by decide)
    · exact absurd hlt (by decide)

/-- **CE3 (Weak SPIR-V Subgroup-Only Barrier & Partial PTX `bar.sync` Rejected)**:
    A SPIR-V `OpControlBarrier` with `.subgroup` execution scope (or missing `workgroupMem`)
    and a incomplete PTX `bar.sync 0, 16` in a 32-thread CTA both fail `isValidWorkgroupBarrier 32`
    and fail to publish buffered shared-memory writes. -/
theorem ce3_weak_spirv_and_sub_cta_ptx_barriers_fail :
    let weakSpirv := LowBarrier.spirvControlBarrier .subgroup .workgroup
      { acquire := true, release := true, workgroupMem := true }
    let subCtaPtx := LowBarrier.ptxBarSync 0 16
    let st0 : SharedState := ⟨fun _ => 0, 0, []⟩
    let st1 := execSharedWrite st0 7 99
    weakSpirv.isValidWorkgroupBarrier 32 = false ∧
    subCtaPtx.isValidWorkgroupBarrier 32 = false ∧
    (execBarrierStep st1 weakSpirv 32).mem 7 = 0 ∧
    (execBarrierStep st1 subCtaPtx 32).mem 7 = 0 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [execSharedWrite, execBarrierStep, LowBarrier.isValidWorkgroupBarrier]
  · simp [execSharedWrite, execBarrierStep, LowBarrier.isValidWorkgroupBarrier]

/-- **CE4 (Non-Associative Operation Breaks Tree Reduction)**:
    For non-associative integer subtraction on 4 lanes `[10, 3, 2, 1]`,
    balanced binary tree reduction computes `(10 - 3) - (2 - 1) = 6`,
    whereas left-associated linear fold computes `((10 - 3) - 2) - 1 = 4 ≠ 6`. -/
theorem ce4_non_associative_op_breaks_tree_reduction :
    let vals : Nat → Int := fun i =>
      match i with
      | 0 => 10
      | 1 => 3
      | 2 => 2
      | 3 => 1
      | _ => 0
    let treeVal := treeReduceLevels Int.sub 2 vals 0
    let linearVal := Int.sub (Int.sub (Int.sub (vals 0) (vals 1)) (vals 2)) (vals 3)
    treeVal = 6 ∧ linearVal = 4 ∧ treeVal ≠ linearVal := by
  decide

/-- **CE5 (Omitting Boundary Zero-Padding Corrupts Arbitrary-K Tiled GEMM)**:
    For `K = 3, BK = 2` (`numKTiles 3 2 = 2`, total padded width `4`), if out-of-bounds lane
    `k = 3` is NOT zero-padded (reading stale value `99` from `A` and `1` from `B`), the
    unpadded tiled sum equals `102` whereas `gemmRef` equals `3 ≠ 102`. -/
theorem ce5_missing_zero_padding_corrupts_arbitrary_K_gemm :
    let A : Matrix := fun _ k => if k < 3 then 1 else 99
    let B : Matrix := fun _ _ => 1
    let unpaddedTiled :=
      sumRange (numKTiles 3 2) (fun t =>
        sumRange 2 (fun k => A 0 (t * 2 + k) * B (t * 2 + k) 0))
    let refVal := gemmRef A B 3 0 0
    let paddedVal := tiledGemm 1 1 3 1 1 2 A B 0 0 0 0
    refVal = 3 ∧ paddedVal = 3 ∧ unpaddedTiled = 102 ∧ unpaddedTiled ≠ refVal := by
  decide

end ZedVerify.GpuTiledGemmWarpReduceSound

#print axioms ZedVerify.GpuTiledGemmWarpReduceSound.gpu_tiled_gemm_warp_reduce_master_sound
