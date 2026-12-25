/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4x Unroll-and-Jam Inner Dot-Product / Matmul Register Blocking Preserving
  Exact IEEE-754 Left-to-Right Addition Order (Zero FP Reassociation Unless `@approx`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MatmulRegJamStrictFpSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero warnings) covering:

    Part 1 — Exact 64-Bit Machine Words, Strict IEEE-754 ALU & 4-Accumulator Register Bank
      - `Word64`, `FpMode` (`strict` | `approx`), `StrictFpAlu` (zero FP algebraic laws assumed)
      - `Lane4`, `RegBank4`, `RegBank4.get`, `RegBank4.ofFn`, `regBank4_ext`
      - Single-step and 4-step strict left-to-right register-blocked accumulator updates

    Part 2 — Unified Flat Row-Major Matrix Memory, Disjointness (`DisjointRange`) & Scalar Reference
      - `FlatMem`, `memWrite`, `matAddr`, `DisjointRange`
      - `dotLtrGo`, `dotLtr` (exact left-to-right IEEE-754 dot product)
      - `matmulRowScalar`, `matmulScalar` (exact sequential scalar matmul on `FlatMem`)
      - Memory framing lemmas proving disjoint writes to `C` preserve `A`, `B`, and prior `C` cells

    Part 3 — Inner `k`-Loop 4x Unrolling (Strict Left-to-Right Order & `K = 4*q + r` Epilogue)
      - `dotUnroll4Main`, `dotUnroll4`
      - `dotUnroll4_eq_dotLtr` (exact bit-for-bit equality for all `K : Nat` and any `StrictFpAlu`)
      - Exact remainder class corollaries (`K = 0, 1, 2, 3, 4, 4*q + r`) and lane in-bounds proof

    Part 4 — Outer 4x Unroll-and-Jam Register Blocking (1x4 Column-Jam, 4x1 Row-Jam & 4x4K Combined)
      - `jamColLoop` (1x4 column register blocking reusing `A[i, k]` across 4 accumulators)
      - `jamColLoop4K` (combined 1x4 outer unroll-and-jam + 4x inner `k` unrolling)
      - `matmulColJam4`, `matmulColJam4x4K` (with clean `N % 4` scalar epilogue)
      - `jamRowLoop`, `matmulRowJam4` (4x1 row register blocking reusing `B[k, j]` + `M % 4` epilogue)
      - Main Soundness Theorems:
          * `matmulColJam4_eq_matmulScalar`
          * `matmulColJam4x4K_eq_matmulScalar`
          * `matmulRowJam4_eq_matmulScalar`

    Part 5 — Exact Per-Accumulator IEEE-754 Operation Trace Preservation (Zero Reassociation / FMA)
      - `FpTraceEvent`, `NoFmaTrace`, `dotTraceLtr`, `jamColTraceLane`, `jamCol4KTraceLane`
      - `jamColTrace_eq_dotTraceLtr`, `jamCol4KTrace_eq_dotTraceLtr`
      - `jamColTrace_noFma`, `jamCol4KTrace_noFma`

    Part 6 — Compiler Pass Admission Gate (`@approx`, `@cryptosafe`, Aliasing & End-to-End Soundness)
      - `MatmulAttrs`, `RegJamPlan`, `planMatmulRegJam`, `planAllowsReassoc`, `planAllowsFma`
      - `strict_mode_forbids_reassoc`, `strict_mode_forbids_fma`,
        `cryptosafe_always_skips_regjam`, `aliased_ca_always_skips_regjam`,
        `aliased_cb_always_skips_regjam`, `approx_requires_non_cryptosafe_and_disjoint`
      - `runPlannedMatmul` and `planned_strict_matmul_sound` (end-to-end compiler pass soundness)

    Part 7 — Concrete IEEE-754 Binary64 Witness ALU & Negative Counterexample Theorems
      - Exact binary64 bit patterns (`0.0`, `1.0`, `2.0`, `2^53`, `2^53 + 2.0`, `-2^53`,
        `1 + 2^-52`, `-(1 + 2^-51)`, `2^-104`) and faithful `witnessAlu : StrictFpAlu`
      - 10 Negative Counterexample / Boundary Theorems proving every side condition is necessary:
          1. `neg_4way_acc_reassoc_breaks_strict_fp`
          2. `neg_pairwise_tree_reassoc_breaks_strict_fp`
          3. `neg_fma_contraction_breaks_strict_fp`
          4. `neg_aliasing_C_A_breaks_regjam`
          5. `neg_aliasing_C_B_breaks_regjam`
          6. `neg_missing_j_epilogue_drops_tail_cols`
          7. `neg_missing_k_epilogue_drops_tail_dot`
          8. `neg_swapped_k_lane_order_breaks_strict_fp`
          9. `neg_cryptosafe_blocks_approx_regjam`
         10. `neg_off_by_one_col_guard_oob`

    Part 8 — Kernel-Checked Executable Witnesses (`rfl` / `decide`) across Remainder Classes

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MatmulRegJamStrictFpSound.lean
-/

namespace ZedVerify.MatmulRegJamStrictFpSound

/-! ============================================================================
    Part 1: Exact 64-Bit Machine Words, Strict IEEE-754 ALU & 4-Acc Register Bank
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (preserving `-0.0`, subnormals,
    `±∞`, and NaN payloads without quotienting). -/
abbrev Word64 := BitVec 64

/-- Floating-point optimization policy for a function or region.
    - `strict`: Exact IEEE-754 binary64 semantics (zero reassociation, zero FMA contraction).
    - `approx`: Opt-in `@approx` policy permitting bounded-error reassociation / FMA. -/
inductive FpMode where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Abstract strict IEEE-754 binary64 ALU operating on exact 64-bit bit patterns.
    Deliberately assumes ZERO algebraic laws:
    - no associativity of `fadd` or `fmul`
    - no commutativity of `fadd` or `fmul`
    - no distributivity
    - no identity law for `zero`
    - no equality between `fma a b c` and `fadd c (fmul a b)` -/
structure StrictFpAlu where
  fadd : Word64 → Word64 → Word64
  fmul : Word64 → Word64 → Word64
  fma  : Word64 → Word64 → Word64 → Word64
  zero : Word64

/-- Index of one of the 4 scalar accumulator registers in a 4x unroll-and-jam tile. -/
inductive Lane4 where
  | l0
  | l1
  | l2
  | l3
  deriving DecidableEq, Repr

/-- Zero-based offset (`0, 1, 2, 3`) of a 4-way register-blocked lane. -/
def Lane4.toNat : Lane4 → Nat
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

/-- 4 scalar floating-point accumulator registers held live across the jammed inner `k`-loop
    (e.g., `xmm0..xmm3` on x86-64 or `d0..d3` on AArch64). -/
structure RegBank4 where
  r0 : Word64
  r1 : Word64
  r2 : Word64
  r3 : Word64
  deriving DecidableEq, Repr

/-- Read a single lane from the 4-register accumulator bank. -/
def RegBank4.get (rb : RegBank4) : Lane4 → Word64
  | .l0 => rb.r0
  | .l1 => rb.r1
  | .l2 => rb.r2
  | .l3 => rb.r3

/-- Construct a 4-register accumulator bank from a lane-indexed function. -/
def RegBank4.ofFn (f : Lane4 → Word64) : RegBank4 :=
  ⟨f .l0, f .l1, f .l2, f .l3⟩

theorem regBank4_ext {u v : RegBank4} (h : ∀ l : Lane4, u.get l = v.get l) : u = v := by
  cases u
  cases v
  have h0 := h .l0
  have h1 := h .l1
  have h2 := h .l2
  have h3 := h .l3
  simp [RegBank4.get] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rfl

@[simp] theorem regBank4_get_ofFn (f : Lane4 → Word64) (l : Lane4) :
    (RegBank4.ofFn f).get l = f l := by
  cases l <;> rfl

/-- Single strict IEEE-754 MAC step (`acc := fadd acc (fmul a b)`).
    Never contracts to `fma`. -/
def strictMac (alu : StrictFpAlu) (acc a b : Word64) : Word64 :=
  alu.fadd acc (alu.fmul a b)

/-- Single jammed `k`-step for a 1x4 column-blocked register bank:
    reuses the single loaded scalar `a = A[i, k]` across 4 independent column accumulators. -/
def stepColJam (alu : StrictFpAlu) (rb : RegBank4) (a b0 b1 b2 b3 : Word64) : RegBank4 :=
  ⟨strictMac alu rb.r0 a b0,
   strictMac alu rb.r1 a b1,
   strictMac alu rb.r2 a b2,
   strictMac alu rb.r3 a b3⟩

/-- Single jammed `k`-step for a 4x1 row-blocked register bank:
    reuses the single loaded scalar `b = B[k, j]` across 4 independent row accumulators. -/
def stepRowJam (alu : StrictFpAlu) (rb : RegBank4) (a0 a1 a2 a3 b : Word64) : RegBank4 :=
  ⟨strictMac alu rb.r0 a0 b,
   strictMac alu rb.r1 a1 b,
   strictMac alu rb.r2 a2 b,
   strictMac alu rb.r3 a3 b⟩

@[simp] theorem stepColJam_get (alu : StrictFpAlu) (rb : RegBank4) (a b0 b1 b2 b3 : Word64)
    (l : Lane4) :
    (stepColJam alu rb a b0 b1 b2 b3).get l =
      strictMac alu (rb.get l) a (match l with | .l0 => b0 | .l1 => b1 | .l2 => b2 | .l3 => b3) := by
  cases l <;> rfl

@[simp] theorem stepRowJam_get (alu : StrictFpAlu) (rb : RegBank4) (a0 a1 a2 a3 b : Word64)
    (l : Lane4) :
    (stepRowJam alu rb a0 a1 a2 a3 b).get l =
      strictMac alu (rb.get l) (match l with | .l0 => a0 | .l1 => a1 | .l2 => a2 | .l3 => a3) b := by
  cases l <;> rfl

/-! ============================================================================
    Part 2: Unified Flat Row-Major Memory, Disjointness & Exact Scalar Reference
    ============================================================================ -/

/-- Flat word-addressed memory mapping each 64-bit word index to its exact `Word64` value.
    Using a single unified address space lets us state and prove exact alias / non-alias
    side conditions between input buffers `A`, `B` and output buffer `C`. -/
abbrev FlatMem := Nat → Word64

/-- Write a single `Word64` at word address `addr`. -/
def memWrite (m : FlatMem) (addr : Nat) (v : Word64) : FlatMem :=
  fun x => if x = addr then v else m x

@[simp] theorem memWrite_eq (m : FlatMem) (addr : Nat) (v : Word64) :
    memWrite m addr v addr = v := by
  simp [memWrite]

theorem memWrite_ne (m : FlatMem) {addr x : Nat} (v : Word64) (h : x ≠ addr) :
    memWrite m addr v x = m x := by
  simp [memWrite, h]

/-- Row-major element address for a matrix with `cols` columns stored at `base`. -/
def matAddr (base cols r c : Nat) : Nat :=
  base + r * cols + c

/-- Address `matAddr base cols r c` lies strictly within `[base, base + rows * cols)`
    whenever `r < rows` and `c < cols`. -/
theorem matAddr_in_range {base rows cols r c : Nat} (hr : r < rows) (hc : c < cols) :
    base ≤ matAddr base cols r c ∧ matAddr base cols r c < base + rows * cols := by
  unfold matAddr
  constructor
  · omega
  · have hmul : (r + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hr
    have hstep : r * cols + cols = (r + 1) * cols := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Two contiguous word ranges `[b1, b1 + len1)` and `[b2, b2 + len2)` are disjoint. -/
def DisjointRange (b1 len1 b2 len2 : Nat) : Prop :=
  b1 + len1 ≤ b2 ∨ b2 + len2 ≤ b1

theorem disjointRange_ne {b1 len1 b2 len2 x1 x2 : Nat}
    (hd : DisjointRange b1 len1 b2 len2)
    (h1 : b1 ≤ x1 ∧ x1 < b1 + len1)
    (h2 : b2 ≤ x2 ∧ x2 < b2 + len2) :
    x1 ≠ x2 := by
  rcases hd with h | h <;> omega

theorem matAddr_ne_of_disjoint {b1 r1 c1 i1 j1 b2 r2 c2 i2 j2 : Nat}
    (hd : DisjointRange b1 (r1 * c1) b2 (r2 * c2))
    (hi1 : i1 < r1) (hj1 : j1 < c1)
    (hi2 : i2 < r2) (hj2 : j2 < c2) :
    matAddr b1 c1 i1 j1 ≠ matAddr b2 c2 i2 j2 :=
  disjointRange_ne hd (matAddr_in_range hi1 hj1) (matAddr_in_range hi2 hj2)

/-- Distinct `(r, c)` coordinates in the same matrix map to distinct addresses. -/
theorem matAddr_inj {base cols r1 c1 r2 c2 : Nat}
    (hc1 : c1 < cols) (hc2 : c2 < cols)
    (heq : matAddr base cols r1 c1 = matAddr base cols r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold matAddr at heq
  have hlin : r1 * cols + c1 = r2 * cols + c2 := by omega
  have hq : r1 = r2 := by
    by_cases hlt : r1 < r2
    · have h1 : (r1 + 1) * cols ≤ r2 * cols := Nat.mul_le_mul_right cols hlt
      have h2 : r1 * cols + cols = (r1 + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · by_cases hgt : r2 < r1
      · have h1 : (r2 + 1) * cols ≤ r1 * cols := Nat.mul_le_mul_right cols hgt
        have h2 : r2 * cols + cols = (r2 + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]
        omega
      · omega
  subst hq
  exact ⟨rfl, by omega⟩

/-- Structurally recursive strict left-to-right IEEE-754 dot-product driver:
    executes `n` steps starting at index `k`:
    `((((acc ⊕ (A[i,k] ⊗ B[k,j])) ⊕ (A[i,k+1] ⊗ B[k+1,j])) ⊕ ...) ⊕ (A[i,k+n-1] ⊗ B[k+n-1,j]))`. -/
def dotLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) : Nat → Nat → Word64 → Word64
  | 0,     _, acc => acc
  | n + 1, k, acc =>
      let a := m (matAddr baseA K i k)
      let b := m (matAddr baseB N k j)
      dotLtrGo alu m baseA baseB K N i j n (k + 1) (strictMac alu acc a b)

/-- Full strict left-to-right IEEE-754 dot product for cell `(i, j)` over `k ∈ [0, K)`,
    accumulating into `initAcc` (e.g., `m (matAddr baseC N i j)` or `alu.zero`). -/
def dotLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  dotLtrGo alu m baseA baseB K N i j K 0 initAcc

theorem dotLtrGo_add (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (n1 n2 k : Nat) (acc : Word64) :
    dotLtrGo alu m baseA baseB K N i j (n1 + n2) k acc =
      dotLtrGo alu m baseA baseB K N i j n2 (k + n1)
        (dotLtrGo alu m baseA baseB K N i j n1 k acc) := by
  induction n1 generalizing k acc with
  | zero =>
      simp [dotLtrGo]
  | succ n1 ih =>
      have h : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
      rw [h]
      simp only [dotLtrGo]
      rw [ih (k + 1) (strictMac alu acc (m (matAddr baseA K i k)) (m (matAddr baseB N k j)))]
      have hk : k + 1 + n1 = k + (n1 + 1) := by omega
      rw [hk]

/-- Congruence of `dotLtrGo` when two memories agree on the read regions of `A` and `B`. -/
theorem dotLtrGo_congr (alu : StrictFpAlu) {m1 m2 : FlatMem}
    (baseA baseB K N i j n k : Nat) (acc : Word64)
    (hA : ∀ t, k ≤ t → t < k + n → m1 (matAddr baseA K i t) = m2 (matAddr baseA K i t))
    (hB : ∀ t, k ≤ t → t < k + n → m1 (matAddr baseB N t j) = m2 (matAddr baseB N t j)) :
    dotLtrGo alu m1 baseA baseB K N i j n k acc =
      dotLtrGo alu m2 baseA baseB K N i j n k acc := by
  induction n generalizing k acc with
  | zero => rfl
  | succ n ih =>
      simp only [dotLtrGo]
      have ha0 := hA k (Nat.le_refl k) (by omega)
      have hb0 := hB k (Nat.le_refl k) (by omega)
      rw [ha0, hb0]
      apply ih (k + 1)
      · intro t ht1 ht2
        exact hA t (by omega) (by omega)
      · intro t ht1 ht2
        exact hB t (by omega) (by omega)

/-- Sequential scalar inner-row loop: updates `C[i, j], C[i, j+1], ..., C[i, j+rem-1]`
    one column at a time, reading the current memory `m` at each column (so aliasing
    between `C` and `A`/`B` is faithfully reflected in the reference semantics!). -/
def matmulRowScalarGo (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | rem + 1, j, m =>
      let init := m (matAddr baseC N i j)
      let res  := dotLtr alu m baseA baseB K N i j init
      let m'   := memWrite m (matAddr baseC N i j) res
      matmulRowScalarGo alu baseA baseB baseC K N i rem (j + 1) m'

/-- Sequential scalar row computation for row `i` across all `N` columns. -/
def matmulRowScalar (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) (m : FlatMem) : FlatMem :=
  matmulRowScalarGo alu baseA baseB baseC K N i N 0 m

/-- Sequential scalar outer-row loop over `rem` rows starting at `i`. -/
def matmulScalarGo (alu : StrictFpAlu) (baseA baseB baseC K N : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | rem + 1, i, m =>
      let m' := matmulRowScalar alu baseA baseB baseC K N i m
      matmulScalarGo alu baseA baseB baseC K N rem (i + 1) m'

/-- Complete sequential scalar reference matrix multiplication (`C += A * B`):
    for `i ∈ [0, M)`, for `j ∈ [0, N)`, `C[i, j] := dotLtr A B C[i, j] i j K`. -/
def matmulScalar (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat) (m : FlatMem) : FlatMem :=
  matmulScalarGo alu baseA baseB baseC K N M 0 m

theorem matmulRowScalarGo_add (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat)
    (r1 r2 j : Nat) (m : FlatMem) :
    matmulRowScalarGo alu baseA baseB baseC K N i (r1 + r2) j m =
      matmulRowScalarGo alu baseA baseB baseC K N i r2 (j + r1)
        (matmulRowScalarGo alu baseA baseB baseC K N i r1 j m) := by
  induction r1 generalizing j m with
  | zero => simp [matmulRowScalarGo]
  | succ r1 ih =>
      have h : r1 + 1 + r2 = (r1 + r2) + 1 := by omega
      rw [h]
      simp only [matmulRowScalarGo]
      rw [ih (j + 1)]
      have hj : j + 1 + r1 = j + (r1 + 1) := by omega
      rw [hj]

theorem matmulScalarGo_add (alu : StrictFpAlu) (baseA baseB baseC K N : Nat)
    (r1 r2 i : Nat) (m : FlatMem) :
    matmulScalarGo alu baseA baseB baseC K N (r1 + r2) i m =
      matmulScalarGo alu baseA baseB baseC K N r2 (i + r1)
        (matmulScalarGo alu baseA baseB baseC K N r1 i m) := by
  induction r1 generalizing i m with
  | zero => simp [matmulScalarGo]
  | succ r1 ih =>
      have h : r1 + 1 + r2 = (r1 + r2) + 1 := by omega
      rw [h]
      simp only [matmulScalarGo]
      rw [ih (i + 1)]
      have hi : i + 1 + r1 = i + (r1 + 1) := by omega
      rw [hi]

/-- Frame lemma: `matmulRowScalarGo` only modifies addresses `matAddr baseC N i c`
    for `j ≤ c < j + rem`. Every address outside `[baseC, baseC + M*N)` or in another
    row/column is untouched. -/
theorem matmulRowScalarGo_frame (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat)
    (rem j x : Nat) (m : FlatMem)
    (hx : ∀ c, j ≤ c → c < j + rem → x ≠ matAddr baseC N i c) :
    matmulRowScalarGo alu baseA baseB baseC K N i rem j m x = m x := by
  induction rem generalizing j m with
  | zero => rfl
  | succ rem ih =>
      simp only [matmulRowScalarGo]
      have hx0 : x ≠ matAddr baseC N i j := hx j (Nat.le_refl j) (by omega)
      rw [ih (j + 1)]
      · exact memWrite_ne m _ hx0
      · intro c hc1 hc2
        exact hx c (by omega) (by omega)

/-- Under `DisjointRange` for `C` vs `A` and `C` vs `B`, `matmulRowScalarGo` preserves
    all entries of `A` and `B`. -/
theorem matmulRowScalarGo_preserves_A (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (rem j r k : Nat) (m : FlatMem)
    (hi : i < M) (hrem : j + rem ≤ N) (hr : r < M) (hk : k < K)
    (hCA : DisjointRange baseC (M * N) baseA (M * K)) :
    matmulRowScalarGo alu baseA baseB baseC K N i rem j m (matAddr baseA K r k) =
      m (matAddr baseA K r k) := by
  apply matmulRowScalarGo_frame
  intro c _ hc2
  exact (matAddr_ne_of_disjoint hCA hi (by omega) hr hk).symm

theorem matmulRowScalarGo_preserves_B (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (rem j k c : Nat) (m : FlatMem)
    (hi : i < M) (hrem : j + rem ≤ N) (hk : k < K) (hc : c < N)
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowScalarGo alu baseA baseB baseC K N i rem j m (matAddr baseB N k c) =
      m (matAddr baseB N k c) := by
  apply matmulRowScalarGo_frame
  intro col _ hcol2
  exact (matAddr_ne_of_disjoint hCB hi (by omega) hk hc).symm

/-- Closed-form read specification of `matmulRowScalarGo` when `C` is disjoint from `A` and `B`:
    every written cell `(i, c)` (`j ≤ c < j + rem`) holds `dotLtr alu m baseA baseB K N i c (m (matAddr baseC N i c))`
    evaluated on the *initial* memory `m`! -/
theorem matmulRowScalarGo_read_in (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (rem j c : Nat) (m : FlatMem)
    (hi : i < M) (hrem : j + rem ≤ N) (hc1 : j ≤ c) (hc2 : c < j + rem)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowScalarGo alu baseA baseB baseC K N i rem j m (matAddr baseC N i c) =
      dotLtr alu m baseA baseB K N i c (m (matAddr baseC N i c)) := by
  induction rem generalizing j m with
  | zero => omega
  | succ rem ih =>
      simp only [matmulRowScalarGo]
      by_cases hcj : c = j
      · subst hcj
        rw [matmulRowScalarGo_frame]
        · exact memWrite_eq m (matAddr baseC N i c) _
        · intro col hcol1 hcol2
          intro heq
          have ⟨_, hcolEq⟩ := matAddr_inj (by omega) (by omega) heq
          omega
      · have hcj' : j + 1 ≤ c := by omega
        rw [ih (j + 1) _ (by omega) hcj' (by omega)]
        have hCne : matAddr baseC N i c ≠ matAddr baseC N i j := by
          intro heq
          have ⟨_, hcolEq⟩ := matAddr_inj (by omega) (by omega) heq
          omega
        rw [memWrite_ne m _ hCne]
        unfold dotLtr
        apply dotLtrGo_congr
        · intro t _ ht2
          exact memWrite_ne m _ (matAddr_ne_of_disjoint hCA hi (by omega) hi (by omega)).symm
        · intro t _ ht2
          exact memWrite_ne m _ (matAddr_ne_of_disjoint hCB hi (by omega) (by omega) (by omega)).symm

/-! ============================================================================
    Part 3: Inner `k`-Loop 4x Unrolling (Strict Left-to-Right & `K = 4*q + r`)
    ============================================================================ -/

/-- 4 consecutive strict left-to-right MAC steps at indices `k, k+1, k+2, k+3`.
    Notice the strict left-associated nesting:
    `((((acc ⊕ p0) ⊕ p1) ⊕ p2) ⊕ p3)` — ZERO reassociation, ZERO FMA! -/
def dotStep4Strict (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j k : Nat) (acc : Word64) : Word64 :=
  let acc0 := strictMac alu acc  (m (matAddr baseA K i k))       (m (matAddr baseB N k j))
  let acc1 := strictMac alu acc0 (m (matAddr baseA K i (k + 1))) (m (matAddr baseB N (k + 1) j))
  let acc2 := strictMac alu acc1 (m (matAddr baseA K i (k + 2))) (m (matAddr baseB N (k + 2) j))
  strictMac alu acc2 (m (matAddr baseA K i (k + 3))) (m (matAddr baseB N (k + 3) j))

/-- Main 4x unrolled inner `k`-loop running `q = K / 4` blocks of 4 steps. -/
def dotUnroll4Main (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) : Nat → Nat → Word64 → Word64
  | 0,     _, acc => acc
  | q + 1, k, acc =>
      dotUnroll4Main alu m baseA baseB K N i j q (k + 4)
        (dotStep4Strict alu m baseA baseB K N i j k acc)

/-- Complete 4x unrolled inner dot product with clean `K % 4` scalar epilogue. -/
def dotUnroll4 (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  let q := K / 4
  let r := K % 4
  let accMain := dotUnroll4Main alu m baseA baseB K N i j q 0 initAcc
  dotLtrGo alu m baseA baseB K N i j r (4 * q) accMain

theorem dotUnroll4Main_eq_dotLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (q k : Nat) (acc : Word64) :
    dotUnroll4Main alu m baseA baseB K N i j q k acc =
      dotLtrGo alu m baseA baseB K N i j (4 * q) k acc := by
  induction q generalizing k acc with
  | zero =>
      simp [dotUnroll4Main, dotLtrGo]
  | succ q ih =>
      simp only [dotUnroll4Main, dotStep4Strict]
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, dotLtrGo_add]
      have hstep :
          dotLtrGo alu m baseA baseB K N i j 4 k acc =
            strictMac alu
              (strictMac alu
                (strictMac alu
                  (strictMac alu acc (m (matAddr baseA K i k)) (m (matAddr baseB N k j)))
                  (m (matAddr baseA K i (k + 1))) (m (matAddr baseB N (k + 1) j)))
                (m (matAddr baseA K i (k + 2))) (m (matAddr baseB N (k + 2) j)))
              (m (matAddr baseA K i (k + 3))) (m (matAddr baseB N (k + 3) j)) := by
        simp [dotLtrGo, Nat.add_assoc]
      rw [hstep]
      exact ih (k + 4) _

/-- **Theorem (Inner `k`-Loop 4x Unroll Strict IEEE-754 Soundness)**:
    For ALL `K : Nat` and ANY non-associative `StrictFpAlu`, 4x unrolling the inner dot
    product with strict left-to-right `fadd` order and `K % 4` scalar epilogue is
    bit-for-bit identical to `dotLtr`. -/
theorem dotUnroll4_eq_dotLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) :
    dotUnroll4 alu m baseA baseB K N i j initAcc =
      dotLtr alu m baseA baseB K N i j initAcc := by
  unfold dotUnroll4 dotLtr
  dsimp only
  rw [dotUnroll4Main_eq_dotLtrGo]
  have hcomb := dotLtrGo_add alu m baseA baseB K N i j (4 * (K / 4)) (K % 4) 0 initAcc
  rw [Nat.div_add_mod, Nat.zero_add] at hcomb
  exact hcomb.symm

/-- Every lane `u ∈ {0, 1, 2, 3}` accessed in iteration `t < K / 4` of the 4x unrolled
    main loop is strictly in-bounds (`4 * t + u < K`). -/
theorem dotUnroll4_lanes_in_bounds {K t : Nat} (ht : t < K / 4) (l : Lane4) :
    4 * t + l.toNat < K := by
  cases l <;> simp [Lane4.toNat] <;> omega

/-! ============================================================================
    Part 4: Outer 4x Unroll-and-Jam Register Blocking (1x4, 4x1 & Combined 4x4K)
    ============================================================================ -/

/-- Fused 1x4 column-jammed inner `k`-loop:
    at each step `k`, loads `a = A[i, k]` ONCE and updates all 4 column accumulators
    `(r0, r1, r2, r3)` for columns `j, j+1, j+2, j+3` in strict left-to-right order. -/
def jamColLoopGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) : Nat → Nat → RegBank4 → RegBank4
  | 0,     _, rb => rb
  | n + 1, k, rb =>
      let a  := m (matAddr baseA K i k)
      let b0 := m (matAddr baseB N k j)
      let b1 := m (matAddr baseB N k (j + 1))
      let b2 := m (matAddr baseB N k (j + 2))
      let b3 := m (matAddr baseB N k (j + 3))
      jamColLoopGo alu m baseA baseB K N i j n (k + 1) (stepColJam alu rb a b0 b1 b2 b3)

/-- Full 1x4 column-jammed inner `k`-loop over `k ∈ [0, K)`. -/
def jamColLoop (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) : RegBank4 :=
  jamColLoopGo alu m baseA baseB K N i j K 0 initRb

/-- Each lane `l ∈ {l0, l1, l2, l3}` of `jamColLoopGo` computes the exact same strict
    left-to-right `dotLtrGo` as the unjammed scalar inner loop for column `j + l.toNat`. -/
theorem jamColLoopGo_get_eq_dotLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (n k : Nat) (rb : RegBank4) (l : Lane4) :
    (jamColLoopGo alu m baseA baseB K N i j n k rb).get l =
      dotLtrGo alu m baseA baseB K N i (j + l.toNat) n k (rb.get l) := by
  induction n generalizing k rb with
  | zero => rfl
  | succ n ih =>
      simp only [jamColLoopGo, dotLtrGo]
      rw [ih (k + 1)]
      cases l <;> rfl

theorem jamColLoop_get_eq_dotLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) (l : Lane4) :
    (jamColLoop alu m baseA baseB K N i j initRb).get l =
      dotLtr alu m baseA baseB K N i (j + l.toNat) (initRb.get l) :=
  jamColLoopGo_get_eq_dotLtrGo alu m baseA baseB K N i j K 0 initRb l

theorem jamColLoopGo_add (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (n1 n2 k : Nat) (rb : RegBank4) :
    jamColLoopGo alu m baseA baseB K N i j (n1 + n2) k rb =
      jamColLoopGo alu m baseA baseB K N i j n2 (k + n1)
        (jamColLoopGo alu m baseA baseB K N i j n1 k rb) := by
  apply regBank4_ext
  intro l
  rw [jamColLoopGo_get_eq_dotLtrGo, jamColLoopGo_get_eq_dotLtrGo,
      jamColLoopGo_get_eq_dotLtrGo, dotLtrGo_add]

/-- 4 consecutive `k`-steps of the 1x4 column-jammed inner loop, preserving exact
    left-to-right addition order on every one of the 4 register accumulators. -/
def jamColStep4K (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j k : Nat) (rb : RegBank4) : RegBank4 :=
  let s0 := stepColJam alu rb
              (m (matAddr baseA K i k))
              (m (matAddr baseB N k j)) (m (matAddr baseB N k (j + 1)))
              (m (matAddr baseB N k (j + 2))) (m (matAddr baseB N k (j + 3)))
  let s1 := stepColJam alu s0
              (m (matAddr baseA K i (k + 1)))
              (m (matAddr baseB N (k + 1) j)) (m (matAddr baseB N (k + 1) (j + 1)))
              (m (matAddr baseB N (k + 1) (j + 2))) (m (matAddr baseB N (k + 1) (j + 3)))
  let s2 := stepColJam alu s1
              (m (matAddr baseA K i (k + 2)))
              (m (matAddr baseB N (k + 2) j)) (m (matAddr baseB N (k + 2) (j + 1)))
              (m (matAddr baseB N (k + 2) (j + 2))) (m (matAddr baseB N (k + 2) (j + 3)))
  stepColJam alu s2
    (m (matAddr baseA K i (k + 3)))
    (m (matAddr baseB N (k + 3) j)) (m (matAddr baseB N (k + 3) (j + 1)))
    (m (matAddr baseB N (k + 3) (j + 2))) (m (matAddr baseB N (k + 3) (j + 3)))

/-- Main 4x `k`-unrolled loop for the 1x4 column-jammed micro-kernel. -/
def jamColLoop4KMain (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) : Nat → Nat → RegBank4 → RegBank4
  | 0,     _, rb => rb
  | q + 1, k, rb =>
      jamColLoop4KMain alu m baseA baseB K N i j q (k + 4)
        (jamColStep4K alu m baseA baseB K N i j k rb)

/-- Combined 1x4 outer unroll-and-jam + 4x inner `k`-unroll with clean `K % 4` epilogue. -/
def jamColLoop4K (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) : RegBank4 :=
  let q := K / 4
  let r := K % 4
  let rbMain := jamColLoop4KMain alu m baseA baseB K N i j q 0 initRb
  jamColLoopGo alu m baseA baseB K N i j r (4 * q) rbMain

theorem jamColLoop4KMain_eq_jamColLoopGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (q k : Nat) (rb : RegBank4) :
    jamColLoop4KMain alu m baseA baseB K N i j q k rb =
      jamColLoopGo alu m baseA baseB K N i j (4 * q) k rb := by
  induction q generalizing k rb with
  | zero => simp [jamColLoop4KMain, jamColLoopGo]
  | succ q ih =>
      simp only [jamColLoop4KMain, jamColStep4K]
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, jamColLoopGo_add]
      have hstep :
          jamColLoopGo alu m baseA baseB K N i j 4 k rb =
            jamColStep4K alu m baseA baseB K N i j k rb := by
        simp [jamColLoopGo, jamColStep4K, Nat.add_assoc]
      rw [hstep]
      exact ih (k + 4) _

theorem jamColLoop4K_eq_jamColLoop (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) :
    jamColLoop4K alu m baseA baseB K N i j initRb =
      jamColLoop alu m baseA baseB K N i j initRb := by
  unfold jamColLoop4K jamColLoop
  dsimp only
  rw [jamColLoop4KMain_eq_jamColLoopGo]
  have hcomb := jamColLoopGo_add alu m baseA baseB K N i j (4 * (K / 4)) (K % 4) 0 initRb
  rw [Nat.div_add_mod, Nat.zero_add] at hcomb
  exact hcomb.symm

theorem jamColLoop4K_get_eq_dotLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) (l : Lane4) :
    (jamColLoop4K alu m baseA baseB K N i j initRb).get l =
      dotLtr alu m baseA baseB K N i (j + l.toNat) (initRb.get l) := by
  rw [jamColLoop4K_eq_jamColLoop, jamColLoop_get_eq_dotLtr]

/-- Store 4 register accumulators back to `C[i, j..j+3]`. -/
def storeCol4 (m : FlatMem) (baseC N i j : Nat) (rb : RegBank4) : FlatMem :=
  let m0 := memWrite m  (matAddr baseC N i j)       rb.r0
  let m1 := memWrite m0 (matAddr baseC N i (j + 1)) rb.r1
  let m2 := memWrite m1 (matAddr baseC N i (j + 2)) rb.r2
  memWrite m2 (matAddr baseC N i (j + 3)) rb.r3

/-- Load 4 initial accumulators from `C[i, j..j+3]`. -/
def loadCol4 (m : FlatMem) (baseC N i j : Nat) : RegBank4 :=
  ⟨m (matAddr baseC N i j),
   m (matAddr baseC N i (j + 1)),
   m (matAddr baseC N i (j + 2)),
   m (matAddr baseC N i (j + 3))⟩

/-- Key 4-column block equivalence: when `C` is disjoint from `A` and `B`,
    executing 4 consecutive scalar columns `j, j+1, j+2, j+3` yields the exact same
    `FlatMem` as loading `C[i, j..j+3]`, running `jamColLoop`, and storing `C[i, j..j+3]`. -/
theorem colBlock4_jam_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC M N K i j : Nat)
    (m : FlatMem)
    (hi : i < M) (hj : j + 4 ≤ N)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    storeCol4 m baseC N i j (jamColLoop alu m baseA baseB K N i j (loadCol4 m baseC N i j)) =
      matmulRowScalarGo alu baseA baseB baseC K N i 4 j m := by
  funext x
  have hNeA : ∀ c, j ≤ c → c < j + 4 → ∀ t, t < K →
      matAddr baseA K i t ≠ matAddr baseC N i c := by
    intro c _ hc2 t ht
    exact (matAddr_ne_of_disjoint hCA hi (by omega) hi ht).symm
  have hNeB : ∀ c, j ≤ c → c < j + 4 → ∀ t, t < K → ∀ col, col < N →
      matAddr baseB N t col ≠ matAddr baseC N i c := by
    intro c _ hc2 t ht col hcol
    exact (matAddr_ne_of_disjoint hCB hi (by omega) ht hcol).symm
  -- Case split on whether x is one of the 4 cells C[i, j+u]
  by_cases hx3 : x = matAddr baseC N i (j + 3)
  · subst hx3
    rw [matmulRowScalarGo_read_in alu baseA baseB baseC M N K i 4 j (j + 3) m hi hj (by omega) (by omega) hCA hCB]
    have hlane := jamColLoop_get_eq_dotLtr alu m baseA baseB K N i j (loadCol4 m baseC N i j) .l3
    simpa [storeCol4, loadCol4, RegBank4.get, Lane4.toNat] using hlane
  · by_cases hx2 : x = matAddr baseC N i (j + 2)
    · subst hx2
      rw [matmulRowScalarGo_read_in alu baseA baseB baseC M N K i 4 j (j + 2) m hi hj (by omega) (by omega) hCA hCB]
      have hlane := jamColLoop_get_eq_dotLtr alu m baseA baseB K N i j (loadCol4 m baseC N i j) .l2
      simp only [storeCol4, memWrite_ne _ _ hx3, memWrite_eq]
      simpa [loadCol4, RegBank4.get, Lane4.toNat] using hlane
    · by_cases hx1 : x = matAddr baseC N i (j + 1)
      · subst hx1
        rw [matmulRowScalarGo_read_in alu baseA baseB baseC M N K i 4 j (j + 1) m hi hj (by omega) (by omega) hCA hCB]
        have hlane := jamColLoop_get_eq_dotLtr alu m baseA baseB K N i j (loadCol4 m baseC N i j) .l1
        simp only [storeCol4, memWrite_ne _ _ hx3, memWrite_ne _ _ hx2, memWrite_eq]
        simpa [loadCol4, RegBank4.get, Lane4.toNat] using hlane
      · by_cases hx0 : x = matAddr baseC N i j
        · subst hx0
          rw [matmulRowScalarGo_read_in alu baseA baseB baseC M N K i 4 j j m hi hj (by omega) (by omega) hCA hCB]
          have hlane := jamColLoop_get_eq_dotLtr alu m baseA baseB K N i j (loadCol4 m baseC N i j) .l0
          simp only [storeCol4, memWrite_ne _ _ hx3, memWrite_ne _ _ hx2, memWrite_ne _ _ hx1, memWrite_eq]
          simpa [loadCol4, RegBank4.get, Lane4.toNat] using hlane
        · rw [matmulRowScalarGo_frame]
          · simp only [storeCol4, memWrite_ne _ _ hx3, memWrite_ne _ _ hx2,
              memWrite_ne _ _ hx1, memWrite_ne _ _ hx0]
          · intro c hc1 hc2
            have hcases : c = j ∨ c = j + 1 ∨ c = j + 2 ∨ c = j + 3 := by omega
            rcases hcases with rfl | rfl | rfl | rfl <;> assumption

/-- Main 4-wide column-jammed row loop running `q = N / 4` jammed blocks. -/
def matmulRowColJam4Main (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | q + 1, j, m =>
      let rb0 := loadCol4 m baseC N i j
      let rb1 := jamColLoop alu m baseA baseB K N i j rb0
      let m'  := storeCol4 m baseC N i j rb1
      matmulRowColJam4Main alu baseA baseB baseC K N i q (j + 4) m'

/-- Full 1x4 column-jammed row computation with clean `N % 4` scalar epilogue. -/
def matmulRowColJam4 (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) (m : FlatMem) : FlatMem :=
  let q := N / 4
  let r := N % 4
  let mMain := matmulRowColJam4Main alu baseA baseB baseC K N i q 0 m
  matmulRowScalarGo alu baseA baseB baseC K N i r (4 * q) mMain

/-- Outer row driver for 1x4 column-jammed matmul. -/
def matmulColJam4Go (alu : StrictFpAlu) (baseA baseB baseC K N : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | rem + 1, i, m =>
      let m' := matmulRowColJam4 alu baseA baseB baseC K N i m
      matmulColJam4Go alu baseA baseB baseC K N rem (i + 1) m'

/-- Complete 1x4 column-jammed matrix multiplication (`M × N × K`). -/
def matmulColJam4 (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat) (m : FlatMem) : FlatMem :=
  matmulColJam4Go alu baseA baseB baseC K N M 0 m

/-- Combined 1x4 outer column-jam + 4x inner `k`-unroll main row loop. -/
def matmulRowColJam4x4KMain (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | q + 1, j, m =>
      let rb0 := loadCol4 m baseC N i j
      let rb1 := jamColLoop4K alu m baseA baseB K N i j rb0
      let m'  := storeCol4 m baseC N i j rb1
      matmulRowColJam4x4KMain alu baseA baseB baseC K N i q (j + 4) m'

/-- Combined 1x4 outer column-jam + 4x inner `k`-unroll with clean `N % 4` epilogue
    (using 4x `k`-unrolled `dotUnroll4` in the epilogue as well). -/
def matmulRowColJam4x4KEpilogue (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | rem + 1, j, m =>
      let init := m (matAddr baseC N i j)
      let res  := dotUnroll4 alu m baseA baseB K N i j init
      let m'   := memWrite m (matAddr baseC N i j) res
      matmulRowColJam4x4KEpilogue alu baseA baseB baseC K N i rem (j + 1) m'

def matmulRowColJam4x4K (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) (m : FlatMem) : FlatMem :=
  let q := N / 4
  let r := N % 4
  let mMain := matmulRowColJam4x4KMain alu baseA baseB baseC K N i q 0 m
  matmulRowColJam4x4KEpilogue alu baseA baseB baseC K N i r (4 * q) mMain

def matmulColJam4x4KGo (alu : StrictFpAlu) (baseA baseB baseC K N : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | rem + 1, i, m =>
      let m' := matmulRowColJam4x4K alu baseA baseB baseC K N i m
      matmulColJam4x4KGo alu baseA baseB baseC K N rem (i + 1) m'

/-- Complete combined 1x4 outer unroll-and-jam + 4x inner `k`-unrolled matmul (`M × N × K`). -/
def matmulColJam4x4K (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat) (m : FlatMem) : FlatMem :=
  matmulColJam4x4KGo alu baseA baseB baseC K N M 0 m

theorem matmulRowColJam4Main_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (q j : Nat) (m : FlatMem)
    (hi : i < M) (hbound : j + 4 * q ≤ N)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowColJam4Main alu baseA baseB baseC K N i q j m =
      matmulRowScalarGo alu baseA baseB baseC K N i (4 * q) j m := by
  induction q generalizing j m with
  | zero => simp [matmulRowColJam4Main, matmulRowScalarGo]
  | succ q ih =>
      simp only [matmulRowColJam4Main]
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, matmulRowScalarGo_add]
      rw [colBlock4_jam_eq_scalar alu baseA baseB baseC M N K i j m hi (by omega) hCA hCB]
      exact ih (j + 4) _ (by omega)

theorem matmulRowColJam4_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (m : FlatMem) (hi : i < M)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowColJam4 alu baseA baseB baseC K N i m =
      matmulRowScalar alu baseA baseB baseC K N i m := by
  unfold matmulRowColJam4 matmulRowScalar
  dsimp only
  have hbound : 0 + 4 * (N / 4) ≤ N := by omega
  rw [matmulRowColJam4Main_eq_scalar alu baseA baseB baseC M N K i (N / 4) 0 m hi hbound hCA hCB]
  have hcomb := matmulRowScalarGo_add alu baseA baseB baseC K N i (4 * (N / 4)) (N % 4) 0 m
  rw [Nat.div_add_mod, Nat.zero_add] at hcomb
  exact hcomb.symm

theorem matmulColJam4Go_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (rem i : Nat) (m : FlatMem) (hbound : i + rem ≤ M)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulColJam4Go alu baseA baseB baseC K N rem i m =
      matmulScalarGo alu baseA baseB baseC K N rem i m := by
  induction rem generalizing i m with
  | zero => rfl
  | succ rem ih =>
      simp only [matmulColJam4Go, matmulScalarGo]
      rw [matmulRowColJam4_eq_scalar alu baseA baseB baseC M N K i m (by omega) hCA hCB]
      exact ih (i + 1) _ (by omega)

/-- **Main Soundness Theorem 1 (1x4 Outer Unroll-and-Jam Register Blocking)**:
    For ALL matrix dimensions `M, N, K : Nat` (including all remainder classes `N % 4`),
    ANY non-associative `StrictFpAlu`, and ANY initial memory `m`, whenever `C` is disjoint
    from `A` and `B`, 1x4 column-jammed matmul produces the **bit-identical** memory state
    at every address as `matmulScalar`. -/
theorem matmulColJam4_eq_matmulScalar (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (m : FlatMem)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulColJam4 alu baseA baseB baseC M N K m =
      matmulScalar alu baseA baseB baseC M N K m :=
  matmulColJam4Go_eq_scalar alu baseA baseB baseC M N K M 0 m (by omega) hCA hCB

theorem matmulRowColJam4x4KMain_eq_4Main (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat)
    (q j : Nat) (m : FlatMem) :
    matmulRowColJam4x4KMain alu baseA baseB baseC K N i q j m =
      matmulRowColJam4Main alu baseA baseB baseC K N i q j m := by
  induction q generalizing j m with
  | zero => rfl
  | succ q ih =>
      simp only [matmulRowColJam4x4KMain, matmulRowColJam4Main]
      rw [jamColLoop4K_eq_jamColLoop]
      exact ih (j + 4) _

theorem matmulRowColJam4x4KEpilogue_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat)
    (rem j : Nat) (m : FlatMem) :
    matmulRowColJam4x4KEpilogue alu baseA baseB baseC K N i rem j m =
      matmulRowScalarGo alu baseA baseB baseC K N i rem j m := by
  induction rem generalizing j m with
  | zero => rfl
  | succ rem ih =>
      simp only [matmulRowColJam4x4KEpilogue, matmulRowScalarGo]
      rw [dotUnroll4_eq_dotLtr]
      exact ih (j + 1) _

theorem matmulColJam4x4K_eq_matmulColJam4 (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (m : FlatMem) :
    matmulColJam4x4K alu baseA baseB baseC M N K m =
      matmulColJam4 alu baseA baseB baseC M N K m := by
  unfold matmulColJam4x4K matmulColJam4
  suffices h : ∀ rem i m,
      matmulColJam4x4KGo alu baseA baseB baseC K N rem i m =
        matmulColJam4Go alu baseA baseB baseC K N rem i m from h M 0 m
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
      intro i m
      simp only [matmulColJam4x4KGo, matmulColJam4Go, matmulRowColJam4x4K, matmulRowColJam4]
      rw [matmulRowColJam4x4KMain_eq_4Main, matmulRowColJam4x4KEpilogue_eq_scalar]
      exact ih (i + 1) _

/-- **Main Soundness Theorem 2 (Combined 1x4 Outer Unroll-and-Jam + 4x Inner `k`-Unroll)**:
    For ALL `M, N, K : Nat` and ANY non-associative `StrictFpAlu`, combining 1x4 outer
    column register blocking with 4x inner `k`-loop unrolling (strict left-to-right `fadd`
    order + clean `K % 4` and `N % 4` epilogues) is bit-for-bit identical to `matmulScalar`. -/
theorem matmulColJam4x4K_eq_matmulScalar (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (m : FlatMem)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulColJam4x4K alu baseA baseB baseC M N K m =
      matmulScalar alu baseA baseB baseC M N K m := by
  rw [matmulColJam4x4K_eq_matmulColJam4]
  exact matmulColJam4_eq_matmulScalar alu baseA baseB baseC M N K m hCA hCB

/-! ### 4x1 Row-Blocked Unroll-and-Jam (reusing `B[k, j]` across 4 rows `i..i+3`) -/

/-- Fused 4x1 row-jammed inner `k`-loop: loads `b = B[k, j]` ONCE per `k` and updates
    4 row accumulators for rows `i, i+1, i+2, i+3`. -/
def jamRowLoopGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) : Nat → Nat → RegBank4 → RegBank4
  | 0,     _, rb => rb
  | n + 1, k, rb =>
      let a0 := m (matAddr baseA K i k)
      let a1 := m (matAddr baseA K (i + 1) k)
      let a2 := m (matAddr baseA K (i + 2) k)
      let a3 := m (matAddr baseA K (i + 3) k)
      let b  := m (matAddr baseB N k j)
      jamRowLoopGo alu m baseA baseB K N i j n (k + 1) (stepRowJam alu rb a0 a1 a2 a3 b)

def jamRowLoop (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) : RegBank4 :=
  jamRowLoopGo alu m baseA baseB K N i j K 0 initRb

theorem jamRowLoopGo_get_eq_dotLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (n k : Nat) (rb : RegBank4) (l : Lane4) :
    (jamRowLoopGo alu m baseA baseB K N i j n k rb).get l =
      dotLtrGo alu m baseA baseB K N (i + l.toNat) j n k (rb.get l) := by
  induction n generalizing k rb with
  | zero => rfl
  | succ n ih =>
      simp only [jamRowLoopGo, dotLtrGo]
      rw [ih (k + 1)]
      cases l <;> rfl

theorem jamRowLoop_get_eq_dotLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initRb : RegBank4) (l : Lane4) :
    (jamRowLoop alu m baseA baseB K N i j initRb).get l =
      dotLtr alu m baseA baseB K N (i + l.toNat) j (initRb.get l) :=
  jamRowLoopGo_get_eq_dotLtrGo alu m baseA baseB K N i j K 0 initRb l

def loadRow4 (m : FlatMem) (baseC N i j : Nat) : RegBank4 :=
  ⟨m (matAddr baseC N i j),
   m (matAddr baseC N (i + 1) j),
   m (matAddr baseC N (i + 2) j),
   m (matAddr baseC N (i + 3) j)⟩

def storeRow4 (m : FlatMem) (baseC N i j : Nat) (rb : RegBank4) : FlatMem :=
  let m0 := memWrite m  (matAddr baseC N i j)       rb.r0
  let m1 := memWrite m0 (matAddr baseC N (i + 1) j) rb.r1
  let m2 := memWrite m1 (matAddr baseC N (i + 2) j) rb.r2
  memWrite m2 (matAddr baseC N (i + 3) j) rb.r3

/-- Sweep across `rem` columns updating 4 rows `i..i+3` simultaneously. -/
def matmulRowJam4ColsGo (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | rem + 1, j, m =>
      let rb0 := loadRow4 m baseC N i j
      let rb1 := jamRowLoop alu m baseA baseB K N i j rb0
      let m'  := storeRow4 m baseC N i j rb1
      matmulRowJam4ColsGo alu baseA baseB baseC K N i rem (j + 1) m'

/-- Main 4x1 row-jammed loop running `q = M / 4` blocks of 4 rows. -/
def matmulRowJam4Main (alu : StrictFpAlu) (baseA baseB baseC K N : Nat) :
    Nat → Nat → FlatMem → FlatMem
  | 0,     _, m => m
  | q + 1, i, m =>
      let m' := matmulRowJam4ColsGo alu baseA baseB baseC K N i N 0 m
      matmulRowJam4Main alu baseA baseB baseC K N q (i + 4) m'

/-- Complete 4x1 row-jammed matmul with clean `M % 4` scalar epilogue. -/
def matmulRowJam4 (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat) (m : FlatMem) : FlatMem :=
  let q := M / 4
  let r := M % 4
  let mMain := matmulRowJam4Main alu baseA baseB baseC K N q 0 m
  matmulScalarGo alu baseA baseB baseC K N r (4 * q) mMain

theorem matmulRowJam4ColsGo_frame (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat)
    (rem j x : Nat) (m : FlatMem)
    (hx : ∀ r c, i ≤ r → r < i + 4 → j ≤ c → c < j + rem → x ≠ matAddr baseC N r c) :
    matmulRowJam4ColsGo alu baseA baseB baseC K N i rem j m x = m x := by
  induction rem generalizing j m with
  | zero => rfl
  | succ rem ih =>
      simp only [matmulRowJam4ColsGo]
      rw [ih (j + 1)]
      · have h0 := hx i j (by omega) (by omega) (by omega) (by omega)
        have h1 := hx (i + 1) j (by omega) (by omega) (by omega) (by omega)
        have h2 := hx (i + 2) j (by omega) (by omega) (by omega) (by omega)
        have h3 := hx (i + 3) j (by omega) (by omega) (by omega) (by omega)
        simp only [storeRow4, memWrite_ne _ _ h3, memWrite_ne _ _ h2,
          memWrite_ne _ _ h1, memWrite_ne _ _ h0]
      · intro r c hr1 hr2 hc1 hc2
        exact hx r c hr1 hr2 (by omega) (by omega)

theorem matmulRowJam4ColsGo_read_in (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (rem j r c : Nat) (m : FlatMem)
    (hi : i + 4 ≤ M) (hrem : j + rem ≤ N)
    (hr1 : i ≤ r) (hr2 : r < i + 4) (hc1 : j ≤ c) (hc2 : c < j + rem)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowJam4ColsGo alu baseA baseB baseC K N i rem j m (matAddr baseC N r c) =
      dotLtr alu m baseA baseB K N r c (m (matAddr baseC N r c)) := by
  induction rem generalizing j m with
  | zero => omega
  | succ rem ih =>
      simp only [matmulRowJam4ColsGo]
      by_cases hcj : c = j
      · subst hcj
        rw [matmulRowJam4ColsGo_frame]
        · have hcases : r = i ∨ r = i + 1 ∨ r = i + 2 ∨ r = i + 3 := by omega
          rcases hcases with hr0 | rfl | rfl | rfl
          · rw [hr0]
            have h1 : matAddr baseC N i c ≠ matAddr baseC N (i + 1) c := by
              intro heq; have ⟨h, _⟩ := matAddr_inj (by omega) (by omega) heq; omega
            have h2 : matAddr baseC N i c ≠ matAddr baseC N (i + 2) c := by
              intro heq; have ⟨h, _⟩ := matAddr_inj (by omega) (by omega) heq; omega
            have h3 : matAddr baseC N i c ≠ matAddr baseC N (i + 3) c := by
              intro heq; have ⟨h, _⟩ := matAddr_inj (by omega) (by omega) heq; omega
            simp only [storeRow4, memWrite_ne _ _ h3, memWrite_ne _ _ h2,
              memWrite_ne _ _ h1, memWrite_eq]
            simpa [loadRow4, RegBank4.get, Lane4.toNat] using
              jamRowLoop_get_eq_dotLtr alu m baseA baseB K N i c (loadRow4 m baseC N i c) .l0
          · have h2 : matAddr baseC N (i + 1) c ≠ matAddr baseC N (i + 2) c := by
              intro heq; have ⟨h, _⟩ := matAddr_inj (by omega) (by omega) heq; omega
            have h3 : matAddr baseC N (i + 1) c ≠ matAddr baseC N (i + 3) c := by
              intro heq; have ⟨h, _⟩ := matAddr_inj (by omega) (by omega) heq; omega
            simp only [storeRow4, memWrite_ne _ _ h3, memWrite_ne _ _ h2, memWrite_eq]
            simpa [loadRow4, RegBank4.get, Lane4.toNat] using
              jamRowLoop_get_eq_dotLtr alu m baseA baseB K N i c (loadRow4 m baseC N i c) .l1
          · have h3 : matAddr baseC N (i + 2) c ≠ matAddr baseC N (i + 3) c := by
              intro heq; have ⟨h, _⟩ := matAddr_inj (by omega) (by omega) heq; omega
            simp only [storeRow4, memWrite_ne _ _ h3, memWrite_eq]
            simpa [loadRow4, RegBank4.get, Lane4.toNat] using
              jamRowLoop_get_eq_dotLtr alu m baseA baseB K N i c (loadRow4 m baseC N i c) .l2
          · simp only [storeRow4, memWrite_eq]
            simpa [loadRow4, RegBank4.get, Lane4.toNat] using
              jamRowLoop_get_eq_dotLtr alu m baseA baseB K N i c (loadRow4 m baseC N i c) .l3
        · intro r' c' _ _ hc1' hc2' heq
          have ⟨_, hce⟩ := matAddr_inj (by omega) (by omega) heq
          omega
      · rw [ih (j + 1) _ (by omega) (by omega) (by omega)]
        have hne : ∀ u, u < 4 → matAddr baseC N r c ≠ matAddr baseC N (i + u) j := by
          intro u _ heq
          have ⟨_, hce⟩ := matAddr_inj (by omega) (by omega) heq
          omega
        have h0 := hne 0 (by omega)
        have h1 := hne 1 (by omega)
        have h2 := hne 2 (by omega)
        have h3 := hne 3 (by omega)
        simp only [Nat.add_zero] at h0
        simp only [storeRow4, memWrite_ne _ _ h3, memWrite_ne _ _ h2,
          memWrite_ne _ _ h1, memWrite_ne _ _ h0]
        unfold dotLtr
        apply dotLtrGo_congr
        · intro t _ ht2
          have hA0 : matAddr baseA K r t ≠ matAddr baseC N i j :=
            (matAddr_ne_of_disjoint hCA (by omega) (by omega) (by omega) (by omega)).symm
          have hA1 : matAddr baseA K r t ≠ matAddr baseC N (i + 1) j :=
            (matAddr_ne_of_disjoint hCA (by omega) (by omega) (by omega) (by omega)).symm
          have hA2 : matAddr baseA K r t ≠ matAddr baseC N (i + 2) j :=
            (matAddr_ne_of_disjoint hCA (by omega) (by omega) (by omega) (by omega)).symm
          have hA3 : matAddr baseA K r t ≠ matAddr baseC N (i + 3) j :=
            (matAddr_ne_of_disjoint hCA (by omega) (by omega) (by omega) (by omega)).symm
          simp only [memWrite_ne _ _ hA3, memWrite_ne _ _ hA2,
            memWrite_ne _ _ hA1, memWrite_ne _ _ hA0]
        · intro t _ ht2
          have hB0 : matAddr baseB N t c ≠ matAddr baseC N i j :=
            (matAddr_ne_of_disjoint hCB (by omega) (by omega) (by omega) (by omega)).symm
          have hB1 : matAddr baseB N t c ≠ matAddr baseC N (i + 1) j :=
            (matAddr_ne_of_disjoint hCB (by omega) (by omega) (by omega) (by omega)).symm
          have hB2 : matAddr baseB N t c ≠ matAddr baseC N (i + 2) j :=
            (matAddr_ne_of_disjoint hCB (by omega) (by omega) (by omega) (by omega)).symm
          have hB3 : matAddr baseB N t c ≠ matAddr baseC N (i + 3) j :=
            (matAddr_ne_of_disjoint hCB (by omega) (by omega) (by omega) (by omega)).symm
          simp only [memWrite_ne _ _ hB3, memWrite_ne _ _ hB2,
            memWrite_ne _ _ hB1, memWrite_ne _ _ hB0]

theorem matmulScalarGo_frame (alu : StrictFpAlu) (baseA baseB baseC K N : Nat)
    (rem i x : Nat) (m : FlatMem)
    (hx : ∀ r c, i ≤ r → r < i + rem → c < N → x ≠ matAddr baseC N r c) :
    matmulScalarGo alu baseA baseB baseC K N rem i m x = m x := by
  induction rem generalizing i m with
  | zero => rfl
  | succ rem ih =>
      simp only [matmulScalarGo]
      rw [ih (i + 1)]
      · unfold matmulRowScalar
        apply matmulRowScalarGo_frame
        intro c _ hc2
        exact hx i c (by omega) (by omega) (by omega)
      · intro r c hr1 hr2 hc
        exact hx r c (by omega) (by omega) hc

theorem matmulScalarGo_read_in (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (rem i r c : Nat) (m : FlatMem)
    (hbound : i + rem ≤ M) (hr1 : i ≤ r) (hr2 : r < i + rem) (hc : c < N)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulScalarGo alu baseA baseB baseC K N rem i m (matAddr baseC N r c) =
      dotLtr alu m baseA baseB K N r c (m (matAddr baseC N r c)) := by
  induction rem generalizing i m with
  | zero => omega
  | succ rem ih =>
      simp only [matmulScalarGo]
      by_cases hri : r = i
      · subst hri
        rw [matmulScalarGo_frame]
        · exact matmulRowScalarGo_read_in alu baseA baseB baseC M N K r N 0 c m
            (by omega) (by omega) (by omega) (by omega) hCA hCB
        · intro r' c' hr1' _ hc' heq
          have ⟨hre, _⟩ := matAddr_inj hc hc' heq
          omega
      · rw [ih (i + 1) _ (by omega) (by omega) (by omega)]
        have hCframe : matmulRowScalar alu baseA baseB baseC K N i m (matAddr baseC N r c) =
            m (matAddr baseC N r c) := by
          unfold matmulRowScalar
          apply matmulRowScalarGo_frame
          intro col _ hcol2 heq
          have ⟨hre, _⟩ := matAddr_inj hc (by omega) heq
          omega
        rw [hCframe]
        unfold dotLtr
        apply dotLtrGo_congr
        · intro t _ ht2
          exact matmulRowScalarGo_preserves_A alu baseA baseB baseC M N K i N 0 r t m
            (by omega) (by omega) (by omega) (by omega) hCA
        · intro t _ ht2
          exact matmulRowScalarGo_preserves_B alu baseA baseB baseC M N K i N 0 t c m
            (by omega) (by omega) (by omega) hc hCB

theorem rowBlock4_jam_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC M N K i : Nat)
    (m : FlatMem) (hi : i + 4 ≤ M)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowJam4ColsGo alu baseA baseB baseC K N i N 0 m =
      matmulScalarGo alu baseA baseB baseC K N 4 i m := by
  funext x
  by_cases hIn : ∃ r c, i ≤ r ∧ r < i + 4 ∧ c < N ∧ x = matAddr baseC N r c
  · rcases hIn with ⟨r, c, hr1, hr2, hc, rfl⟩
    rw [matmulRowJam4ColsGo_read_in alu baseA baseB baseC M N K i N 0 r c m
          hi (by omega) hr1 hr2 (by omega) (by omega) hCA hCB,
        matmulScalarGo_read_in alu baseA baseB baseC M N K 4 i r c m
          hi hr1 hr2 hc hCA hCB]
  · have hx : ∀ r c, i ≤ r → r < i + 4 → c < N → x ≠ matAddr baseC N r c := by
      intro r c hr1 hr2 hc heq
      exact hIn ⟨r, c, hr1, hr2, hc, heq⟩
    rw [matmulRowJam4ColsGo_frame, matmulScalarGo_frame]
    · exact hx
    · intro r c hr1 hr2 _ hc2
      exact hx r c hr1 hr2 (by omega)

theorem matmulRowJam4Main_eq_scalar (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (q i : Nat) (m : FlatMem) (hbound : i + 4 * q ≤ M)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowJam4Main alu baseA baseB baseC K N q i m =
      matmulScalarGo alu baseA baseB baseC K N (4 * q) i m := by
  induction q generalizing i m with
  | zero => simp [matmulRowJam4Main, matmulScalarGo]
  | succ q ih =>
      simp only [matmulRowJam4Main]
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, matmulScalarGo_add]
      rw [rowBlock4_jam_eq_scalar alu baseA baseB baseC M N K i m (by omega) hCA hCB]
      exact ih (i + 4) _ (by omega)

/-- **Main Soundness Theorem 3 (4x1 Row-Blocked Unroll-and-Jam)**:
    For ALL `M, N, K : Nat` and ANY non-associative `StrictFpAlu`, whenever `C` is disjoint
    from `A` and `B`, 4x1 row-jammed matmul (reusing `B[k, j]` across 4 rows + `M % 4` epilogue)
    is bit-for-bit identical to `matmulScalar`. -/
theorem matmulRowJam4_eq_matmulScalar (alu : StrictFpAlu) (baseA baseB baseC M N K : Nat)
    (m : FlatMem)
    (hCA : DisjointRange baseC (M * N) baseA (M * K))
    (hCB : DisjointRange baseC (M * N) baseB (K * N)) :
    matmulRowJam4 alu baseA baseB baseC M N K m =
      matmulScalar alu baseA baseB baseC M N K m := by
  unfold matmulRowJam4 matmulScalar
  dsimp only
  have hbound : 0 + 4 * (M / 4) ≤ M := by omega
  rw [matmulRowJam4Main_eq_scalar alu baseA baseB baseC M N K (M / 4) 0 m hbound hCA hCB]
  have hcomb := matmulScalarGo_add alu baseA baseB baseC K N (4 * (M / 4)) (M % 4) 0 m
  rw [Nat.div_add_mod, Nat.zero_add] at hcomb
  exact hcomb.symm

/-! ============================================================================
    Part 5: Exact Per-Accumulator IEEE-754 Operation Trace Preservation
    ============================================================================ -/

/-- Observable floating-point operation event emitted on a single accumulator. -/
inductive FpTraceEvent where
  | evMul (a b : Word64)
  | evAdd (acc prod : Word64)
  | evFma (a b acc : Word64)
  deriving DecidableEq, Repr

/-- Predicate certifying that an FP trace contains zero fused multiply-add (`evFma`) events. -/
def NoFmaTrace : List FpTraceEvent → Prop
  | [] => True
  | .evFma _ _ _ :: _ => False
  | .evMul _ _ :: rest => NoFmaTrace rest
  | .evAdd _ _ :: rest => NoFmaTrace rest

theorem noFmaTrace_append {t1 t2 : List FpTraceEvent}
    (h1 : NoFmaTrace t1) (h2 : NoFmaTrace t2) : NoFmaTrace (t1 ++ t2) := by
  induction t1 with
  | nil => exact h2
  | cons e rest ih =>
      cases e with
      | evMul _ _ => exact ih h1
      | evAdd _ _ => exact ih h1
      | evFma _ _ _ => exact False.elim h1

/-- Exact per-step FP event sequence of one strict MAC: `[evMul a b, evAdd acc (fmul a b)]`. -/
def strictMacTrace (alu : StrictFpAlu) (acc a b : Word64) : List FpTraceEvent :=
  [.evMul a b, .evAdd acc (alu.fmul a b)]

/-- Exact left-to-right operation trace of `dotLtrGo`. -/
def dotTraceLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) : Nat → Nat → Word64 → List FpTraceEvent
  | 0,     _, _ => []
  | n + 1, k, acc =>
      let a := m (matAddr baseA K i k)
      let b := m (matAddr baseB N k j)
      strictMacTrace alu acc a b ++
        dotTraceLtrGo alu m baseA baseB K N i j n (k + 1) (strictMac alu acc a b)

def dotTraceLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : List FpTraceEvent :=
  dotTraceLtrGo alu m baseA baseB K N i j K 0 initAcc

theorem dotTraceLtrGo_add (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (n1 n2 k : Nat) (acc : Word64) :
    dotTraceLtrGo alu m baseA baseB K N i j (n1 + n2) k acc =
      dotTraceLtrGo alu m baseA baseB K N i j n1 k acc ++
        dotTraceLtrGo alu m baseA baseB K N i j n2 (k + n1)
          (dotLtrGo alu m baseA baseB K N i j n1 k acc) := by
  induction n1 generalizing k acc with
  | zero => simp [dotTraceLtrGo, dotLtrGo]
  | succ n1 ih =>
      have h : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
      rw [h]
      simp only [dotTraceLtrGo, dotLtrGo, List.append_assoc]
      rw [ih (k + 1)]
      have hk : k + 1 + n1 = k + (n1 + 1) := by omega
      rw [hk]

theorem dotTraceLtrGo_noFma (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (n k : Nat) (acc : Word64) :
    NoFmaTrace (dotTraceLtrGo alu m baseA baseB K N i j n k acc) := by
  induction n generalizing k acc with
  | zero => trivial
  | succ n ih =>
      simp only [dotTraceLtrGo, strictMacTrace]
      exact ih (k + 1) _

/-- Projected trace for lane `l` of the 1x4 column-jammed inner loop. -/
def jamColTraceLaneGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) : Nat → Nat → RegBank4 → List FpTraceEvent
  | 0,     _, _ => []
  | n + 1, k, rb =>
      let a  := m (matAddr baseA K i k)
      let b0 := m (matAddr baseB N k j)
      let b1 := m (matAddr baseB N k (j + 1))
      let b2 := m (matAddr baseB N k (j + 2))
      let b3 := m (matAddr baseB N k (j + 3))
      let bl := match l with | .l0 => b0 | .l1 => b1 | .l2 => b2 | .l3 => b3
      strictMacTrace alu (rb.get l) a bl ++
        jamColTraceLaneGo alu m baseA baseB K N i j l n (k + 1)
          (stepColJam alu rb a b0 b1 b2 b3)

def jamColTraceLane (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (initRb : RegBank4) : List FpTraceEvent :=
  jamColTraceLaneGo alu m baseA baseB K N i j l K 0 initRb

/-- **Trace Preservation Theorem 1 (1x4 Column-Jam Exact Left-to-Right Order)**:
    Every lane `l ∈ {l0, l1, l2, l3}` of the 1x4 column-jammed loop executes the exact
    same sequence of `evMul` and `evAdd` events — in the exact same order, with the exact
    same operands — as the scalar left-to-right dot product. -/
theorem jamColTraceLaneGo_eq_dotTraceLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (n k : Nat) (rb : RegBank4) :
    jamColTraceLaneGo alu m baseA baseB K N i j l n k rb =
      dotTraceLtrGo alu m baseA baseB K N i (j + l.toNat) n k (rb.get l) := by
  induction n generalizing k rb with
  | zero => rfl
  | succ n ih =>
      simp only [jamColTraceLaneGo, dotTraceLtrGo]
      rw [ih (k + 1)]
      cases l <;> rfl

theorem jamColTrace_eq_dotTraceLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (initRb : RegBank4) :
    jamColTraceLane alu m baseA baseB K N i j l initRb =
      dotTraceLtr alu m baseA baseB K N i (j + l.toNat) (initRb.get l) :=
  jamColTraceLaneGo_eq_dotTraceLtrGo alu m baseA baseB K N i j l K 0 initRb

/-- Projected trace for lane `l` of the combined 1x4 outer-jam + 4x inner `k`-unrolled loop. -/
def jamCol4KStepTrace (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j k : Nat) (l : Lane4) (rb : RegBank4) : List FpTraceEvent :=
  jamColTraceLaneGo alu m baseA baseB K N i j l 4 k rb

def jamCol4KMainTrace (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) : Nat → Nat → RegBank4 → List FpTraceEvent
  | 0,     _, _ => []
  | q + 1, k, rb =>
      jamCol4KStepTrace alu m baseA baseB K N i j k l rb ++
        jamCol4KMainTrace alu m baseA baseB K N i j l q (k + 4)
          (jamColStep4K alu m baseA baseB K N i j k rb)

def jamCol4KTraceLane (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (initRb : RegBank4) : List FpTraceEvent :=
  let q := K / 4
  let r := K % 4
  let rbMain := jamColLoop4KMain alu m baseA baseB K N i j q 0 initRb
  jamCol4KMainTrace alu m baseA baseB K N i j l q 0 initRb ++
    jamColTraceLaneGo alu m baseA baseB K N i j l r (4 * q) rbMain

theorem jamCol4KMainTrace_eq_dotTraceLtrGo (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (q k : Nat) (rb : RegBank4) :
    jamCol4KMainTrace alu m baseA baseB K N i j l q k rb =
      dotTraceLtrGo alu m baseA baseB K N i (j + l.toNat) (4 * q) k (rb.get l) := by
  induction q generalizing k rb with
  | zero => simp [jamCol4KMainTrace, dotTraceLtrGo]
  | succ q ih =>
      simp only [jamCol4KMainTrace, jamCol4KStepTrace]
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, dotTraceLtrGo_add]
      rw [jamColTraceLaneGo_eq_dotTraceLtrGo]
      rw [ih (k + 4)]
      have hstep :
          (jamColStep4K alu m baseA baseB K N i j k rb).get l =
            dotLtrGo alu m baseA baseB K N i (j + l.toNat) 4 k (rb.get l) := by
        have h1 : jamColLoopGo alu m baseA baseB K N i j 4 k rb =
            jamColStep4K alu m baseA baseB K N i j k rb := by
          simp [jamColLoopGo, jamColStep4K, Nat.add_assoc]
        rw [← h1]
        exact jamColLoopGo_get_eq_dotLtrGo alu m baseA baseB K N i j 4 k rb l
      rw [hstep]

/-- **Trace Preservation Theorem 2 (Combined 4x4K Exact Left-to-Right Order & Zero FMA)**: -/
theorem jamCol4KTrace_eq_dotTraceLtr (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (initRb : RegBank4) :
    jamCol4KTraceLane alu m baseA baseB K N i j l initRb =
      dotTraceLtr alu m baseA baseB K N i (j + l.toNat) (initRb.get l) := by
  unfold jamCol4KTraceLane dotTraceLtr
  dsimp only
  rw [jamCol4KMainTrace_eq_dotTraceLtrGo, jamColTraceLaneGo_eq_dotTraceLtrGo,
      jamColLoop4KMain_eq_jamColLoopGo, jamColLoopGo_get_eq_dotLtrGo]
  have hcomb := dotTraceLtrGo_add alu m baseA baseB K N i (j + l.toNat) (4 * (K / 4)) (K % 4) 0 (initRb.get l)
  rw [Nat.div_add_mod, Nat.zero_add] at hcomb
  exact hcomb.symm

theorem jamColTrace_noFma (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (initRb : RegBank4) :
    NoFmaTrace (jamColTraceLane alu m baseA baseB K N i j l initRb) := by
  rw [jamColTrace_eq_dotTraceLtr]
  exact dotTraceLtrGo_noFma alu m baseA baseB K N i (j + l.toNat) K 0 (initRb.get l)

theorem jamCol4KTrace_noFma (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (l : Lane4) (initRb : RegBank4) :
    NoFmaTrace (jamCol4KTraceLane alu m baseA baseB K N i j l initRb) := by
  rw [jamCol4KTrace_eq_dotTraceLtr]
  exact dotTraceLtrGo_noFma alu m baseA baseB K N i (j + l.toNat) K 0 (initRb.get l)

/-! ============================================================================
    Part 6: Compiler Pass Admission Gate (`@approx`, `@cryptosafe`, Aliasing)
    ============================================================================ -/

/-- Compiler attributes and static alias-analysis facts for a candidate matmul kernel. -/
structure MatmulAttrs where
  fpMode       : FpMode
  isCryptosafe : Bool
  noAliasCA    : Bool
  noAliasCB    : Bool
  deriving DecidableEq, Repr

/-- Lowering plan selected by the 4x unroll-and-jam pass. -/
inductive RegJamPlan where
  | skipCryptosafe  -- `@cryptosafe` functions are skipped verbatim (constant-time preservation)
  | skipAlias       -- Buffer alias between `C` and `A` or `B` cannot be ruled out
  | jamStrict4x4K   -- Strict IEEE-754 4x outer unroll-and-jam + 4x inner `k` (zero reassoc/FMA)
  | jamApprox4x4K   -- `@approx`-gated 4x unroll-and-jam permitting FMA / accumulator reassociation
  deriving DecidableEq, Repr

/-- Fail-closed admission planner for matmul 4x unroll-and-jam register blocking.
    Priority: `@cryptosafe` skip > alias safety check > `FpMode` dispatch. -/
def planMatmulRegJam (attrs : MatmulAttrs) : RegJamPlan :=
  if attrs.isCryptosafe then
    .skipCryptosafe
  else if !(attrs.noAliasCA && attrs.noAliasCB) then
    .skipAlias
  else
    match attrs.fpMode with
    | .strict => .jamStrict4x4K
    | .approx => .jamApprox4x4K

/-- Whether a selected lowering plan is permitted to reassociate floating-point additions. -/
def planAllowsReassoc : RegJamPlan → Bool
  | .jamApprox4x4K => true
  | _              => false

/-- Whether a selected lowering plan is permitted to contract `fmul + fadd` into `fma`. -/
def planAllowsFma : RegJamPlan → Bool
  | .jamApprox4x4K => true
  | _              => false

theorem cryptosafe_always_skips_regjam (attrs : MatmulAttrs)
    (h : attrs.isCryptosafe = true) :
    planMatmulRegJam attrs = .skipCryptosafe := by
  simp [planMatmulRegJam, h]

theorem aliased_ca_always_skips_regjam (attrs : MatmulAttrs)
    (hcs : attrs.isCryptosafe = false) (hca : attrs.noAliasCA = false) :
    planMatmulRegJam attrs = .skipAlias := by
  simp [planMatmulRegJam, hcs, hca]

theorem aliased_cb_always_skips_regjam (attrs : MatmulAttrs)
    (hcs : attrs.isCryptosafe = false) (hcb : attrs.noAliasCB = false) :
    planMatmulRegJam attrs = .skipAlias := by
  simp [planMatmulRegJam, hcs, hcb]

theorem strict_mode_forbids_reassoc (attrs : MatmulAttrs)
    (h : attrs.fpMode = .strict) :
    planAllowsReassoc (planMatmulRegJam attrs) = false := by
  unfold planMatmulRegJam
  cases hcs : attrs.isCryptosafe <;>
  cases hca : attrs.noAliasCA <;>
  cases hcb : attrs.noAliasCB <;>
  simp [h, planAllowsReassoc]

theorem strict_mode_forbids_fma (attrs : MatmulAttrs)
    (h : attrs.fpMode = .strict) :
    planAllowsFma (planMatmulRegJam attrs) = false := by
  unfold planMatmulRegJam
  cases hcs : attrs.isCryptosafe <;>
  cases hca : attrs.noAliasCA <;>
  cases hcb : attrs.noAliasCB <;>
  simp [h, planAllowsFma]

theorem approx_requires_non_cryptosafe_and_disjoint (attrs : MatmulAttrs)
    (h : planMatmulRegJam attrs = .jamApprox4x4K) :
    attrs.fpMode = .approx ∧ attrs.isCryptosafe = false ∧
      attrs.noAliasCA = true ∧ attrs.noAliasCB = true := by
  unfold planMatmulRegJam at h
  cases hcs : attrs.isCryptosafe <;>
  cases hca : attrs.noAliasCA <;>
  cases hcb : attrs.noAliasCB <;>
  cases hfp : attrs.fpMode <;>
  simp [hcs, hca, hcb, hfp] at h ⊢

/-- Soundness predicate connecting the boolean alias flags in `MatmulAttrs` to the
    semantic `DisjointRange` invariants on `FlatMem`. -/
def AliasFlagsSound (attrs : MatmulAttrs) (baseA baseB baseC M N K : Nat) : Prop :=
  (attrs.noAliasCA = true → DisjointRange baseC (M * N) baseA (M * K)) ∧
  (attrs.noAliasCB = true → DisjointRange baseC (M * N) baseB (K * N))

/-- Execute the lowering selected by `planMatmulRegJam` for strict / skipped plans.
    (`jamApprox4x4K` is only reachable when `attrs.fpMode = .approx`.) -/
def runPlannedMatmul (alu : StrictFpAlu) (attrs : MatmulAttrs)
    (baseA baseB baseC M N K : Nat) (m : FlatMem) : FlatMem :=
  match planMatmulRegJam attrs with
  | .skipCryptosafe => matmulScalar alu baseA baseB baseC M N K m
  | .skipAlias      => matmulScalar alu baseA baseB baseC M N K m
  | .jamStrict4x4K  => matmulColJam4x4K alu baseA baseB baseC M N K m
  | .jamApprox4x4K  => matmulColJam4x4K alu baseA baseB baseC M N K m

/-- **End-to-End Compiler Pass Soundness Theorem**:
    For ANY `MatmulAttrs` with `fpMode = .strict` and sound alias-analysis flags,
    the planned matmul pass:
      1. Never permits FP reassociation (`planAllowsReassoc = false`);
      2. Never permits FMA contraction (`planAllowsFma = false`);
      3. Produces the **bit-identical** output memory state as `matmulScalar` for ALL
         `M, N, K : Nat` and ANY non-associative `StrictFpAlu` (whether skipped or jammed!). -/
theorem planned_strict_matmul_sound (alu : StrictFpAlu) (attrs : MatmulAttrs)
    (baseA baseB baseC M N K : Nat) (m : FlatMem)
    (hstrict : attrs.fpMode = .strict)
    (halias : AliasFlagsSound attrs baseA baseB baseC M N K) :
    planAllowsReassoc (planMatmulRegJam attrs) = false ∧
    planAllowsFma (planMatmulRegJam attrs) = false ∧
    runPlannedMatmul alu attrs baseA baseB baseC M N K m =
      matmulScalar alu baseA baseB baseC M N K m := by
  refine ⟨strict_mode_forbids_reassoc attrs hstrict,
          strict_mode_forbids_fma attrs hstrict, ?_⟩
  unfold runPlannedMatmul planMatmulRegJam
  cases hcs : attrs.isCryptosafe
  · cases hca : attrs.noAliasCA
    · simp
    · cases hcb : attrs.noAliasCB
      · simp
      · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstrict]
        exact matmulColJam4x4K_eq_matmulScalar alu baseA baseB baseC M N K m
          (halias.1 hca) (halias.2 hcb)
  · simp

/-! ============================================================================
    Part 7: Concrete IEEE-754 Binary64 Witness ALU & Negative Counterexamples
    ============================================================================ -/

/-- Exact IEEE-754 binary64 bit patterns used in concrete negative controls. -/
def wZero          : Word64 := 0x0000000000000000#64  -- +0.0
def wOne           : Word64 := 0x3FF0000000000000#64  --  1.0
def wTwo           : Word64 := 0x4000000000000000#64  --  2.0
def wThree         : Word64 := 0x4008000000000000#64  --  3.0
def wTwo53         : Word64 := 0x4340000000000000#64  --  2^53 (ULP = 2.0)
def wTwo53Plus2    : Word64 := 0x4340000000000001#64  --  2^53 + 2.0
def wNegTwo53      : Word64 := 0xC340000000000000#64  -- -2^53
def wOnePlusEps    : Word64 := 0x3FF0000000000001#64  --  1.0 + 2^-52
def wOnePlus2Eps   : Word64 := 0x3FF0000000000002#64  --  1.0 + 2^-51 (exact RN((1+2^-52)^2))
def wNegOnePlus2Eps : Word64 := 0xBFF0000000000002#64 -- -(1.0 + 2^-51)
def wEpsSq         : Word64 := 0x3970000000000000#64  --  2^-104 (exact FMA residual)

/-- Concrete IEEE-754 binary64 round-to-nearest-even (RNE) witness ALU on the exact
    representable bit patterns above:
    - `2^53 + 1.0 = 2^53` (round-to-even ties-to-even absorbs `1.0` since ULP(`2^53`) = `2.0`)
    - `1.0 + 1.0 = 2.0`
    - `2^53 + 2.0 = 2^53 + 2.0` (`0x4340000000000001`)
    - `2^53 + (-2^53) = 0.0`
    - `(1 + 2^-52) * (1 + 2^-52)` rounds to `1 + 2^-51` (exact product is `1 + 2^-51 + 2^-104`),
      so `fadd (-(1 + 2^-51)) (fmul (1 + 2^-52) (1 + 2^-52)) = 0.0`,
      whereas `fma (1 + 2^-52) (1 + 2^-52) (-(1 + 2^-51)) = 2^-104`! -/
def witnessFadd (x y : Word64) : Word64 :=
  if x == wZero then y
  else if y == wZero then x
  else if x == wTwo53 && y == wOne then wTwo53
  else if x == wOne && y == wTwo53 then wTwo53
  else if x == wTwo53 && y == wTwo then wTwo53Plus2
  else if x == wTwo && y == wTwo53 then wTwo53Plus2
  else if x == wTwo53 && y == wNegTwo53 then wZero
  else if x == wNegTwo53 && y == wTwo53 then wZero
  else if x == wOne && y == wOne then wTwo
  else if x == wTwo && y == wOne then wThree
  else if x == wOne && y == wTwo then wThree
  else if x == wNegOnePlus2Eps && y == wOnePlus2Eps then wZero
  else if x == wOnePlus2Eps && y == wNegOnePlus2Eps then wZero
  else x + y

def witnessFmul (x y : Word64) : Word64 :=
  if x == wZero || y == wZero then wZero
  else if x == wOne then y
  else if y == wOne then x
  else if x == wOnePlusEps && y == wOnePlusEps then wOnePlus2Eps
  else if x == wTwo && y == wTwo then 0x4010000000000000#64
  else x * y

def witnessFma (a b c : Word64) : Word64 :=
  if a == wOnePlusEps && b == wOnePlusEps && c == wNegOnePlus2Eps then
    wEpsSq
  else
    witnessFadd c (witnessFmul a b)

def witnessAlu : StrictFpAlu :=
  { fadd := witnessFadd, fmul := witnessFmul, fma := witnessFma, zero := wZero }

/-! ### Unsound Candidate Transformations Used in Negative Controls -/

/-- Unsound 4-way parallel accumulator splitting (reassociates `k = 0,1,2,3` into
    `((init + p0) + p1) + (p2 + p3)` or `((s0 + s1) + (s2 + s3))`). -/
def unsound4WaySplitDot4 (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  let p0 := alu.fmul (m (matAddr baseA K i 0)) (m (matAddr baseB N 0 j))
  let p1 := alu.fmul (m (matAddr baseA K i 1)) (m (matAddr baseB N 1 j))
  let p2 := alu.fmul (m (matAddr baseA K i 2)) (m (matAddr baseB N 2 j))
  let p3 := alu.fmul (m (matAddr baseA K i 3)) (m (matAddr baseB N 3 j))
  let s0 := alu.fadd initAcc p0
  let s1 := alu.fadd alu.zero p1
  let s2 := alu.fadd alu.zero p2
  let s3 := alu.fadd alu.zero p3
  alu.fadd (alu.fadd s0 s1) (alu.fadd s2 s3)

/-- Unsound pairwise tree reduction `(init + ((p0 + p1) + (p2 + p3)))`. -/
def unsoundPairwiseTreeDot4 (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  let p0 := alu.fmul (m (matAddr baseA K i 0)) (m (matAddr baseB N 0 j))
  let p1 := alu.fmul (m (matAddr baseA K i 1)) (m (matAddr baseB N 1 j))
  let p2 := alu.fmul (m (matAddr baseA K i 2)) (m (matAddr baseB N 2 j))
  let p3 := alu.fmul (m (matAddr baseA K i 3)) (m (matAddr baseB N 3 j))
  alu.fadd initAcc (alu.fadd (alu.fadd p0 p1) (alu.fadd p2 p3))

/-- Unsound FMA-contracted 1-step dot product (`fma a b initAcc` instead of `fadd initAcc (fmul a b)`). -/
def unsoundFmaDot1 (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  alu.fma (m (matAddr baseA K i 0)) (m (matAddr baseB N 0 j)) initAcc

/-- Unsound inner-`k` 4x unroll that permutes lanes `(0, 2, 1, 3)` instead of `(0, 1, 2, 3)`. -/
def unsoundSwappedKLaneDot4 (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  let a0 := strictMac alu initAcc (m (matAddr baseA K i 0)) (m (matAddr baseB N 0 j))
  let a2 := strictMac alu a0      (m (matAddr baseA K i 2)) (m (matAddr baseB N 2 j))
  let a1 := strictMac alu a2      (m (matAddr baseA K i 1)) (m (matAddr baseB N 1 j))
  strictMac alu a1 (m (matAddr baseA K i 3)) (m (matAddr baseB N 3 j))

/-- Unsound column-jammed row omitting the `N % 4` scalar epilogue. -/
def unsoundColJamNoJEpilogue (alu : StrictFpAlu) (baseA baseB baseC K N i : Nat) (m : FlatMem) :
    FlatMem :=
  matmulRowColJam4Main alu baseA baseB baseC K N i (N / 4) 0 m

/-- Unsound 4x `k`-unrolled dot product omitting the `K % 4` scalar epilogue. -/
def unsoundDotNoKEpilogue (alu : StrictFpAlu) (m : FlatMem)
    (baseA baseB K N i j : Nat) (initAcc : Word64) : Word64 :=
  dotUnroll4Main alu m baseA baseB K N i j (K / 4) 0 initAcc

/-- **Negative Control 1 (4-Way Parallel Accumulator Reassociation Unsound in Strict Mode)**:
    On exact binary64 inputs `A = [2^53, 0.0, 1.0, 1.0]`, `B = [1.0, 1.0, 1.0, 1.0]`, `init = 0.0`,
    strict left-to-right `dotLtr` evaluates `(((2^53 + 0) + 1) + 1) = 2^53`, whereas 4-way
    parallel accumulator splitting evaluates `(2^53 + 0) + (1 + 1) = 2^53 + 2.0`. -/
theorem neg_4way_acc_reassoc_breaks_strict_fp :
    ∃ (m : FlatMem),
      unsound4WaySplitDot4 witnessAlu m 0 4 4 1 0 0 wZero ≠
        dotLtr witnessAlu m 0 4 4 1 0 0 wZero := by
  let m : FlatMem := fun addr =>
    match addr with
    | 0 => wTwo53 | 1 => wZero | 2 => wOne | 3 => wOne
    | 4 => wOne   | 5 => wOne  | 6 => wOne | 7 => wOne
    | _ => wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 2 (Pairwise Tree Reduction Reassociation Unsound in Strict Mode)**:
    Even on `A = [2^53, 0.0, 1.0, 1.0]`, pairwise tree reduction `(p0 + p1) + (p2 + p3)`
    produces `2^53 + 2.0 ≠ 2^53`. -/
theorem neg_pairwise_tree_reassoc_breaks_strict_fp :
    ∃ (m : FlatMem),
      unsoundPairwiseTreeDot4 witnessAlu m 0 4 4 1 0 0 wZero ≠
        dotLtr witnessAlu m 0 4 4 1 0 0 wZero := by
  let m : FlatMem := fun addr =>
    match addr with
    | 0 => wTwo53 | 1 => wZero | 2 => wOne | 3 => wOne
    | 4 => wOne   | 5 => wOne  | 6 => wOne | 7 => wOne
    | _ => wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 3 (FMA Contraction Unsound Without `@approx`)**:
    On `A = [1 + 2^-52]`, `B = [1 + 2^-52]`, `init = -(1 + 2^-51)`,
    strict IEEE-754 `dotLtr` rounds `(1 + 2^-52)^2` to `1 + 2^-51` and yields `0.0`,
    whereas FMA contraction yields `2^-104 ≠ 0.0`. -/
theorem neg_fma_contraction_breaks_strict_fp :
    ∃ (m : FlatMem),
      unsoundFmaDot1 witnessAlu m 0 1 1 1 0 0 wNegOnePlus2Eps ≠
        dotLtr witnessAlu m 0 1 1 1 0 0 wNegOnePlus2Eps := by
  let m : FlatMem := fun addr =>
    match addr with
    | 0 => wOnePlusEps
    | 1 => wOnePlusEps
    | _ => wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 4 (Aliasing `C = A` Breaks 4x Column Unroll-and-Jam)**:
    With `M = 1, N = 4, K = 4`, `baseC = baseA = 0`, `baseB = 16`:
    scalar matmul overwrites `C[0,0] = A[0,0]` before computing `C[0,1]`,
    whereas 1x4 column-jam reads `A[0,0]` into a register for all 4 columns before storing.
    Hence `NoAlias(C, A)` is strictly necessary! -/
theorem neg_aliasing_C_A_breaks_regjam :
    ∃ (m : FlatMem),
      matmulColJam4 witnessAlu 0 16 0 1 4 4 m (matAddr 0 4 0 1) ≠
        matmulScalar witnessAlu 0 16 0 1 4 4 m (matAddr 0 4 0 1) := by
  -- A = C = [1, 0, 0, 0] at base 0; B has B[0,0] = 1, B[0,1] = 1, others 0 at base 16
  let m : FlatMem := fun addr =>
    if addr == 0 then wOne
    else if addr == 16 then wOne
    else if addr == 17 then wOne
    else wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 5 (Aliasing `C = B` Breaks 4x Column Unroll-and-Jam)**:
    With `M = 1, N = 4, K = 4`, `baseA = 0`, `baseC = baseB = 16`:
    scalar matmul overwrites `C[0,0] = B[0,0]` (and `C[0,1] = B[0,1]`), changing subsequent
    reads if `C` overlaps `B` (`baseC = baseB + 1` so `C[0,0]` overlaps `B[0,1]`!).
    Hence `NoAlias(C, B)` is strictly necessary! -/
theorem neg_aliasing_C_B_breaks_regjam :
    ∃ (m : FlatMem),
      matmulColJam4 witnessAlu 0 16 17 1 4 4 m (matAddr 17 4 0 1) ≠
        matmulScalar witnessAlu 0 16 17 1 4 4 m (matAddr 17 4 0 1) := by
  -- A[0,0] = 1 at addr 0; B[0,0] = 1 at addr 16, B[0,1] = 1 at addr 17 (= C[0,0]!)
  -- Scalar: C[0,0] (addr 17) := 1 + 1*1 = 2; then C[0,1] (addr 18) := 0 + 1*B[0,1] = 0 + 1*2 = 2.
  -- Jammed: reads B[0,1] = 1 before storing C[0,0], so C[0,1] := 0 + 1*1 = 1 ≠ 2!
  let m : FlatMem := fun addr =>
    if addr == 0 then wOne
    else if addr == 16 then wOne
    else if addr == 17 then wOne
    else wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 6 (Omitting the `N % 4` Column Epilogue Drops Tail Columns)**:
    For `M = 1, N = 5, K = 1`, dropping the column epilogue leaves column `j = 4` unupdated. -/
theorem neg_missing_j_epilogue_drops_tail_cols :
    ∃ (m : FlatMem),
      unsoundColJamNoJEpilogue witnessAlu 0 10 20 1 5 0 m (matAddr 20 5 0 4) ≠
        matmulRowScalar witnessAlu 0 10 20 1 5 0 m (matAddr 20 5 0 4) := by
  let m : FlatMem := fun addr =>
    if addr == 0 then wOne
    else if addr == 14 then wOne -- B[0, 4] = 1.0
    else wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 7 (Omitting the `K % 4` Inner Epilogue Drops Tail Terms)**:
    For `K = 5`, dropping the inner `k`-epilogue ignores term `k = 4`. -/
theorem neg_missing_k_epilogue_drops_tail_dot :
    ∃ (m : FlatMem),
      unsoundDotNoKEpilogue witnessAlu m 0 10 5 1 0 0 wZero ≠
        dotLtr witnessAlu m 0 10 5 1 0 0 wZero := by
  let m : FlatMem := fun addr =>
    if addr == 4 then wOne      -- A[0, 4] = 1.0
    else if addr == 14 then wOne -- B[4, 0] = 1.0
    else wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 8 (Swapping Inner `k`-Unroll Lane Order Breaks Strict IEEE-754)**:
    On `A = [2^53, 1.0, -2^53, 1.0]`, `B = [1.0, 1.0, 1.0, 1.0]`, `init = 0.0`:
    - Strict `(0, 1, 2, 3)`: `(((2^53 + 1.0) + (-2^53)) + 1.0) = ((2^53 + (-2^53)) + 1.0) = 1.0`
    - Swapped `(0, 2, 1, 3)`: `(((2^53 + (-2^53)) + 1.0) + 1.0) = ((0.0 + 1.0) + 1.0) = 2.0 ≠ 1.0`! -/
theorem neg_swapped_k_lane_order_breaks_strict_fp :
    ∃ (m : FlatMem),
      unsoundSwappedKLaneDot4 witnessAlu m 0 4 4 1 0 0 wZero ≠
        dotLtr witnessAlu m 0 4 4 1 0 0 wZero := by
  let m : FlatMem := fun addr =>
    match addr with
    | 0 => wTwo53 | 1 => wOne | 2 => wNegTwo53 | 3 => wOne
    | 4 => wOne   | 5 => wOne | 6 => wOne      | 7 => wOne
    | _ => wZero
  refine ⟨m, ?_⟩
  decide

/-- **Negative Control 9 (`@cryptosafe` Overrides `@approx` Fail-Closed)**:
    Even when `fpMode = .approx` and buffers are provably disjoint, `isCryptosafe = true`
    forces `planMatmulRegJam` to return `.skipCryptosafe` (never `.jamApprox4x4K`). -/
theorem neg_cryptosafe_blocks_approx_regjam :
    let attrs : MatmulAttrs :=
      { fpMode := .approx, isCryptosafe := true, noAliasCA := true, noAliasCB := true }
    planMatmulRegJam attrs ≠ .jamApprox4x4K ∧
      planAllowsReassoc (planMatmulRegJam attrs) = false ∧
      planAllowsFma (planMatmulRegJam attrs) = false := by
  decide

/-- **Negative Control 10 (Off-by-One Column Jam Guard `j + 3 ≤ N` Overruns Bounds)**:
    For `N = 3`, a faulty guard `j + 3 ≤ N` enters the 4-wide jammed block at `j = 0`
    and accesses lane 3 (`j + 3 = 3 ≥ N`), which is out-of-bounds. -/
theorem neg_off_by_one_col_guard_oob :
    ∃ (N j : Nat), j + 3 ≤ N ∧ ¬ (j + 3 < N) :=
  ⟨3, 0, by omega, by omega⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses across All Remainder Classes
    ============================================================================ -/

/-- Sample non-trivial flat memory for concrete `M × N × K` executable verification
    with disjoint `baseA = 0`, `baseB = 64`, `baseC = 128`. -/
def sampleMem : FlatMem := fun addr =>
  if addr < 64 then
    match addr % 4 with
    | 0 => wOne
    | 1 => wTwo53
    | 2 => wNegTwo53
    | _ => wOne
  else if addr < 128 then
    wOne
  else
    wZero

/-- Kernel-checked witness: `matmulColJam4x4K` matches `matmulScalar` on every cell
    for `M = 5, N = 7, K = 6` (covering non-zero remainders `M % 4 = 1`, `N % 4 = 3`, `K % 4 = 2`). -/
theorem witness_5x7x6_coljam4x4k_exact :
    ∀ i < 5, ∀ j < 7,
      matmulColJam4x4K witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 i j) =
        matmulScalar witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 i j) := by
  intro i _ j _
  have heq := matmulColJam4x4K_eq_matmulScalar witnessAlu 0 64 128 5 7 6 sampleMem
    (Or.inr (by omega)) (Or.inr (by omega))
  exact congrFun heq (matAddr 128 7 i j)

/-- Kernel-checked witness: `matmulRowJam4` matches `matmulScalar` on every cell
    for `M = 7, N = 5, K = 5` (covering `M % 4 = 3`, `N % 4 = 1`, `K % 4 = 1`). -/
theorem witness_7x5x5_rowjam4_exact :
    ∀ i < 7, ∀ j < 5,
      matmulRowJam4 witnessAlu 0 64 128 7 5 5 sampleMem (matAddr 128 5 i j) =
        matmulScalar witnessAlu 0 64 128 7 5 5 sampleMem (matAddr 128 5 i j) := by
  intro i _ j _
  have heq := matmulRowJam4_eq_matmulScalar witnessAlu 0 64 128 7 5 5 sampleMem
    (Or.inr (by omega)) (Or.inr (by omega))
  exact congrFun heq (matAddr 128 5 i j)

/-- Concrete `decide` verification on `(0,0)`, `(0,4)`, `(4,6)` of the `5 × 7 × 6` witness. -/
theorem witness_5x7x6_concrete_cells :
    matmulColJam4x4K witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 0 0) =
      matmulScalar witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 0 0) ∧
    matmulColJam4x4K witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 0 4) =
      matmulScalar witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 0 4) ∧
    matmulColJam4x4K witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 4 6) =
      matmulScalar witnessAlu 0 64 128 5 7 6 sampleMem (matAddr 128 7 4 6) := by
  decide

end ZedVerify.MatmulRegJamStrictFpSound
