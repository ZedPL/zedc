/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Single Scrutinee Tag Load Hoisting & Unsigned `(x - lo) <= (hi - lo)`
  Range-Check Equivalence Across Match Arms (Unsigned, Half-Open,
  Two's-Complement Signed, Disjunctive Patterns, Guard Disjointness,
  Range Normalization / Coalescing / Dead-Arm Pruning, and x86-64 DOIT
  Branchless `MOV; SUB; CMP; SETBE/SETA` Lowering)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PatternTagLoadOnceRangeSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/lower_match.zed`
        (match arm dispatch chains, single-load scrutinee tag hoisting)
    - `zed/selfhost/codegen/match_plan.zed` & `zed/selfhost/codegen/match_gen.zed`
        (exact, inclusive range, half-open range patterns, boxed runtime tags,
         first-arm-wins precedence, range span validation)
    - `zed/backend/x64_full/superopt.zed`
        (`x64_lower_range_check_u64`, `x64_lower_range_outside_u64`:
         DOIT-safe `[MOV dst, x; SUB dst, lo; CMP dst, hi - lo; SETBE/SETA dst]`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — General Modular Unsigned & Two's-Complement Signed Range-Check
             Algebra + Concrete `UInt64` / `UInt32` / `UInt8` Bridge Theorems
    Part 2 — Tagged Boxed-Value Heap Model, Scrutinee Representation &
             Load-Count Instrumented Execution Metrics
    Part 3 — Source Match AST, Pattern Language, Guard Disjointness Discipline,
             and Declarative First-Arm-Wins Specification
    Part 4 — Naive Per-Arm Tag-Reloading & Two-Compare Semantics vs. Hoisted
             Single-Tag-Load & Unsigned-Range Lowering + Exact Cost Bounds
    Part 5 — Low-Level Match IR (`MatchIR`) Compilation, Register-File Execution,
             and Single-Load / Single-Compare Simulation Soundness
    Part 6 — x86-64 DOIT Branchless Machine Semantics (`MOV; SUB; CMP; SETBE/SETA`),
             Flag-Algebra Soundness, and End-to-End Machine Dispatch Equivalence
    Part 7 — Range-Arm Normalization, Adjacent Coalescing, Dead-Arm Pruning,
             Disjoint Reordering, and Master Pipeline Soundness
    Part 8 — Constructive Negative-Control Counterexamples (10 Theorems),
             Kernel-Checked Positive Witnesses (`decide`), & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PatternTagLoadOnceRangeSound.lean
-/

namespace ZedVerify.PatternTagLoadOnceRangeSound

/-! ============================================================================
    Part 1: General Modular Unsigned & Two's-Complement Signed Range-Check
            Algebra + Concrete `UInt64` / `UInt32` / `UInt8` Bridge Theorems
    ============================================================================ -/

/-- Modular unsigned subtraction `(x - lo) mod M` on `Nat` values in `[0, M)`. -/
def subMod (M x lo : Nat) : Nat :=
  (M - lo + x) % M

/-- Modular unsigned addition `(a + b) mod M` on `Nat` values. -/
def addMod (M a b : Nat) : Nat :=
  (a + b) % M

/-- Two's-complement signed decoding of an unsigned `M`-bit value where `M = 2 * half`. -/
def toSigned (M half x : Nat) : Int :=
  if x < half then (x : Int) else (x : Int) - (M : Int)

/-- 64-bit modulus `2^64`. -/
abbrev M64 : Nat := 2 ^ 64

/-- 64-bit signed half-modulus `2^63`. -/
abbrev HALF64 : Nat := 2 ^ 63

/-- 32-bit modulus `2^32`. -/
abbrev M32 : Nat := 2 ^ 32

/-- 32-bit signed half-modulus `2^31`. -/
abbrev HALF32 : Nat := 2 ^ 31

/-- 8-bit modulus `2^8`. -/
abbrev M8 : Nat := 2 ^ 8

/-- 8-bit signed half-modulus `2^7`. -/
abbrev HALF8 : Nat := 2 ^ 7

/-- Two's-complement signed 64-bit decoding of a `UInt64`. -/
def toSigned64 (x : UInt64) : Int :=
  toSigned M64 HALF64 x.toNat

/-- Two's-complement signed 32-bit decoding of a `UInt32`. -/
def toSigned32 (x : UInt32) : Int :=
  toSigned M32 HALF32 x.toNat

/-- Two's-complement signed 8-bit decoding of a `UInt8`. -/
def toSigned8 (x : UInt8) : Int :=
  toSigned M8 HALF8 x.toNat

/-- Exact non-wrapping branch of `subMod` when `lo ≤ x < M`. -/
theorem subMod_of_le {M x lo : Nat} (hx : x < M) (hlo : lo ≤ x) :
    subMod M x lo = x - lo := by
  unfold subMod
  have h1 : M - lo + x = M + (x - lo) := by omega
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact wrapping branch of `subMod` when `x < lo < M`. -/
theorem subMod_of_lt {M x lo : Nat} (hloM : lo < M) (hlt : x < lo) :
    subMod M x lo = M - (lo - x) := by
  unfold subMod
  have h1 : M - lo + x = M - (lo - x) := by omega
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- `subMod` always yields a canonical representative `< M` when `M > 0`. -/
theorem subMod_lt {M x lo : Nat} (hM : 0 < M) : subMod M x lo < M := by
  unfold subMod
  exact Nat.mod_lt _ hM

/-- `subMod M x x = 0` for any `x < M`. -/
theorem subMod_self {M x : Nat} (hx : x < M) : subMod M x x = 0 := by
  rw [subMod_of_le hx (Nat.le_refl x)]
  omega

/-- `subMod M x 0 = x` for any `x < M`. -/
theorem subMod_zero {M x : Nat} (hx : x < M) : subMod M x 0 = x := by
  rw [subMod_of_le hx (Nat.zero_le x)]
  omega

/-- `subMod M x lo = 0 ↔ x = lo` for canonical `x, lo < M`. -/
theorem subMod_eq_zero_iff {M x lo : Nat} (hx : x < M) (hlo : lo < M) :
    subMod M x lo = 0 ↔ x = lo := by
  by_cases h : lo ≤ x
  · rw [subMod_of_le hx h]
    omega
  · have hlt : x < lo := by omega
    rw [subMod_of_lt hlo hlt]
    omega

/-- Monotonicity of `subMod` on the non-wrapping interval `lo ≤ x ≤ y < M`. -/
theorem subMod_mono_ge {M x y lo : Nat} (hy : y < M) (hlo : lo ≤ x) (hxy : x ≤ y) :
    subMod M x lo ≤ subMod M y lo := by
  rw [subMod_of_le (by omega) hlo, subMod_of_le hy (by omega)]
  omega

/-- Wrap-around values (`x < lo`) strictly exceed any non-wrapping difference `hi - lo`. -/
theorem subMod_wrap_gt_nonwrap {M x lo hi : Nat}
    (hhi : hi < M) (hle : lo ≤ hi) (hxlt : x < lo) :
    subMod M hi lo < subMod M x lo := by
  have hlo : lo < M := by omega
  rw [subMod_of_le hhi hle, subMod_of_lt hlo hxlt]
  omega

/-- **Master Unsigned Inclusive Range-Check Equivalence Theorem (General Modulus `M`)**:
    For `x, lo, hi < M` with `lo ≤ hi`,
    `((x - lo) mod M) ≤ ((hi - lo) mod M) ↔ lo ≤ x ∧ x ≤ hi`. -/
theorem unsigned_range_check_iff {M x lo hi : Nat}
    (hx : x < M) (hhi : hi < M) (hle : lo ≤ hi) :
    subMod M x lo ≤ subMod M hi lo ↔ lo ≤ x ∧ x ≤ hi := by
  have hloM : lo < M := by omega
  rw [subMod_of_le hhi hle]
  by_cases h : lo ≤ x
  · rw [subMod_of_le hx h]
    omega
  · have hlt : x < lo := by omega
    rw [subMod_of_lt hloM hlt]
    omega

/-- **Master Unsigned Outside-Range Equivalence Theorem (General Modulus `M`)**:
    For `x, lo, hi < M` with `lo ≤ hi`,
    `((hi - lo) mod M) < ((x - lo) mod M) ↔ x < lo ∨ hi < x`. -/
theorem unsigned_outside_range_iff {M x lo hi : Nat}
    (hx : x < M) (hhi : hi < M) (hle : lo ≤ hi) :
    subMod M hi lo < subMod M x lo ↔ x < lo ∨ hi < x := by
  have h := unsigned_range_check_iff hx hhi hle
  omega

/-- **Master Unsigned Half-Open Range-Check Equivalence Theorem (General Modulus `M`)**:
    For `x, lo, hi < M` with `lo < hi`,
    `((x - lo) mod M) < ((hi - lo) mod M) ↔ lo ≤ x ∧ x < hi`. -/
theorem unsigned_half_open_iff {M x lo hi : Nat}
    (hx : x < M) (hhi : hi < M) (hlt : lo < hi) :
    subMod M x lo < subMod M hi lo ↔ lo ≤ x ∧ x < hi := by
  have hloM : lo < M := by omega
  rw [subMod_of_le hhi (by omega)]
  by_cases h : lo ≤ x
  · rw [subMod_of_le hx h]
    omega
  · have hxlt : x < lo := by omega
    rw [subMod_of_lt hloM hxlt]
    omega

/-- **Half-Open to Inclusive Normalization Theorem**:
    For `lo < hi < M`, reducing `[lo, hi)` to `[lo, hi - 1]` gives the exact same
    unsigned range check `subMod M x lo ≤ subMod M (hi - 1) lo ↔ lo ≤ x ∧ x < hi`. -/
theorem half_open_norm_to_incl_iff {M x lo hi : Nat}
    (hx : x < M) (hhi : hi < M) (hlt : lo < hi) :
    subMod M x lo ≤ subMod M (hi - 1) lo ↔ lo ≤ x ∧ x < hi := by
  have h := unsigned_range_check_iff (M := M) (x := x) (lo := lo) (hi := hi - 1)
    hx (by omega) (by omega)
  omega

/-- **Half-Open Upper-Bound `hi = M` Edge Case**:
    When a half-open range has `hi = M` (`[lo, M)`), `lo ≤ x < M` is equivalent to `lo ≤ x`. -/
theorem unsigned_half_open_top_iff {M x lo : Nat} (hx : x < M) :
    lo ≤ x ∧ x < M ↔ lo ≤ x := by
  omega

/-- Singleton range corollary: when `lo = hi < M`, `(x - lo) mod M ≤ 0 ↔ x = lo`. -/
theorem unsigned_singleton_range_iff {M x lo : Nat} (hx : x < M) (hlo : lo < M) :
    subMod M x lo ≤ subMod M lo lo ↔ x = lo := by
  rw [unsigned_range_check_iff hx hlo (Nat.le_refl lo)]
  omega

/-- Full-range corollary: when `lo = 0` and `hi = M - 1` (`M > 0`), the range check is tautological. -/
theorem unsigned_full_range_true {M x : Nat} (hM : 0 < M) (hx : x < M) :
    subMod M x 0 ≤ subMod M (M - 1) 0 := by
  rw [unsigned_range_check_iff hx (by omega) (Nat.zero_le _)]
  omega

/-- **Two's-Complement Signed Characterization Helper**:
    When `M = 2 * half`, `toSigned M half x` lies in `[-half, half)`. -/
theorem toSigned_bounds {M half x : Nat} (hM : M = 2 * half) (hx : x < M) :
    -(half : Int) ≤ toSigned M half x ∧ toSigned M half x < (half : Int) := by
  unfold toSigned
  split <;> omega

/-- **Two's-Complement Order Decomposition**:
    For `M = 2 * half` and `a, b < M`, `toSigned M half a ≤ toSigned M half b` decomposes into
    three disjoint quadrant cases: both non-negative (`a ≤ b < half`), both negative
    (`half ≤ a ≤ b`), or cross-zero (`half ≤ a` and `b < half`). -/
theorem toSigned_le_iff {M half a b : Nat} (hM : M = 2 * half) (ha : a < M) (hb : b < M) :
    toSigned M half a ≤ toSigned M half b ↔
      (a < half ∧ b < half ∧ a ≤ b) ∨
      (half ≤ a ∧ half ≤ b ∧ a ≤ b) ∨
      (half ≤ a ∧ b < half) := by
  unfold toSigned
  by_cases ha' : a < half <;> by_cases hb' : b < half <;> simp [ha', hb'] <;> omega

/-- **Exact Signed Distance Formula**:
    For `M = 2 * half` and `lo, hi < M` with `toSigned M half lo ≤ toSigned M half hi`,
    `subMod M hi lo` equals the exact non-negative signed distance
    `Int.toNat (toSigned M half hi - toSigned M half lo)`. -/
theorem subMod_eq_signed_dist {M half lo hi : Nat}
    (hM : M = 2 * half) (hlo : lo < M) (hhi : hi < M)
    (hle : toSigned M half lo ≤ toSigned M half hi) :
    (subMod M hi lo : Int) = toSigned M half hi - toSigned M half lo := by
  rw [toSigned_le_iff hM hlo hhi] at hle
  unfold toSigned
  rcases hle with ⟨hlo1, hhi1, hle1⟩ | ⟨hlo2, hhi2, hle2⟩ | ⟨hlo3, hhi3⟩
  · rw [subMod_of_le hhi hle1]
    simp [hlo1, hhi1]
    omega
  · rw [subMod_of_le hhi hle2]
    have hnlo : ¬ lo < half := by omega
    have hnhi : ¬ hi < half := by omega
    simp [hnlo, hnhi]
    omega
  · have hlt : hi < lo := by omega
    rw [subMod_of_lt hlo hlt]
    have hnlo : ¬ lo < half := by omega
    simp [hnlo, hhi3]
    omega

/-- **Master Two's-Complement Signed Inclusive Range-Check Equivalence Theorem**:
    For ANY bitwidth modulus `M = 2 * half` and ANY `x, lo, hi < M` with
    `toSigned M half lo ≤ toSigned M half hi` (including intervals straddling zero,
    such as `lo = -100, hi = 100`, or the full signed range `[-half, half - 1]`):
    the SINGLE UNSIGNED comparison `subMod M x lo ≤ subMod M hi lo` is equivalent to
    `toSigned M half lo ≤ toSigned M half x ∧ toSigned M half x ≤ toSigned M half hi`! -/
theorem signed_range_check_iff {M half x lo hi : Nat}
    (hM : M = 2 * half) (hx : x < M) (hlo : lo < M) (hhi : hi < M)
    (hle : toSigned M half lo ≤ toSigned M half hi) :
    subMod M x lo ≤ subMod M hi lo ↔
      toSigned M half lo ≤ toSigned M half x ∧ toSigned M half x ≤ toSigned M half hi := by
  have hdist_hi := subMod_eq_signed_dist hM hlo hhi hle
  constructor
  · intro hsub
    by_cases h1 : toSigned M half lo ≤ toSigned M half x
    · have hdist_x := subMod_eq_signed_dist hM hlo hx h1
      omega
    · have hxlt : toSigned M half x < toSigned M half lo := by omega
      have hle_xl : toSigned M half x ≤ toSigned M half lo := by omega
      -- Compute `subMod M x lo` directly in the three sub-cases of `x <s lo`
      rw [toSigned_le_iff hM hx hlo] at hle_xl
      unfold toSigned at hxlt hdist_hi hle ⊢
      rcases hle_xl with ⟨hx1, hlo1, hxle1⟩ | ⟨hx2, hlo2, hxle2⟩ | ⟨hx3, hlo3⟩
      · have hxlt_nat : x < lo := by omega
        rw [subMod_of_lt hlo hxlt_nat] at hsub
        have hlt_M : subMod M hi lo < M - (lo - x) := by
          by_cases hhi1 : hi < half <;> simp [hlo1, hhi1] at hdist_hi hle <;> omega
        omega
      · have hxlt_nat : x < lo := by omega
        rw [subMod_of_lt hlo hxlt_nat] at hsub
        have hnlo : ¬ lo < half := by omega
        have hlt_M : subMod M hi lo < M - (lo - x) := by
          by_cases hhi1 : hi < half <;> simp [hnlo, hhi1] at hdist_hi hle <;> omega
        omega
      · have hle_nat : lo ≤ x := by omega
        rw [subMod_of_le hx hle_nat] at hsub
        have hnx : ¬ x < half := by omega
        have hlt_M : subMod M hi lo < x - lo := by
          by_cases hhi1 : hi < half <;> simp [hlo3, hhi1] at hdist_hi hle <;> omega
        omega
  · rintro ⟨h1, h2⟩
    have hdist_x := subMod_eq_signed_dist hM hlo hx h1
    omega

/-- **Master Two's-Complement Signed Outside-Range Equivalence Theorem**:
    For `M = 2 * half` and `toSigned M half lo ≤ toSigned M half hi`,
    `subMod M hi lo < subMod M x lo ↔ toSigned M half x < toSigned M half lo ∨ toSigned M half hi < toSigned M half x`. -/
theorem signed_outside_range_iff {M half x lo hi : Nat}
    (hM : M = 2 * half) (hx : x < M) (hlo : lo < M) (hhi : hi < M)
    (hle : toSigned M half lo ≤ toSigned M half hi) :
    subMod M hi lo < subMod M x lo ↔
      toSigned M half x < toSigned M half lo ∨ toSigned M half hi < toSigned M half x := by
  have h := signed_range_check_iff hM hx hlo hhi hle
  omega

/-- **Master Two's-Complement Signed Half-Open Range-Check Equivalence Theorem**:
    For `M = 2 * half` and `toSigned M half lo < toSigned M half hi`,
    `subMod M x lo < subMod M hi lo ↔ toSigned M half lo ≤ toSigned M half x ∧ toSigned M half x < toSigned M half hi`. -/
theorem signed_half_open_iff {M half x lo hi : Nat}
    (hM : M = 2 * half) (hx : x < M) (hlo : lo < M) (hhi : hi < M)
    (hlt : toSigned M half lo < toSigned M half hi) :
    subMod M x lo < subMod M hi lo ↔
      toSigned M half lo ≤ toSigned M half x ∧ toSigned M half x < toSigned M half hi := by
  have hle : toSigned M half lo ≤ toSigned M half hi := by omega
  have h1 := signed_range_check_iff hM hx hlo hhi hle
  have hdist_hi := subMod_eq_signed_dist hM hlo hhi hle
  constructor
  · intro hsub
    have hmem : toSigned M half lo ≤ toSigned M half x ∧ toSigned M half x ≤ toSigned M half hi :=
      h1.mp (Nat.le_of_lt hsub)
    have hdist_x := subMod_eq_signed_dist hM hlo hx hmem.1
    omega
  · rintro ⟨hlo_x, hx_hi⟩
    have hdist_x := subMod_eq_signed_dist hM hlo hx hlo_x
    omega

/-! ### Concrete `UInt64`, `UInt32`, and `UInt8` Bridge Theorems -/

/-- `UInt64.sub` coincides identically with `subMod M64` on `.toNat`. -/
theorem uint64_toNat_sub_eq_subMod (a b : UInt64) :
    (a - b).toNat = subMod M64 a.toNat b.toNat := by
  rw [UInt64.toNat_sub]
  rfl

/-- `UInt64.toNat` is strictly bounded by `M64 = 2^64`. -/
theorem uint64_toNat_lt_M64 (a : UInt64) : a.toNat < M64 :=
  UInt64.toNat_lt_size a

/-- **Concrete `UInt64` Unsigned Inclusive Range-Check Equivalence**:
    For `lo ≤ hi`, `(x - lo ≤ hi - lo) ↔ (lo ≤ x ∧ x ≤ hi)`. -/
theorem uint64_range_check_iff (x lo hi : UInt64) (hle : lo ≤ hi) :
    x - lo ≤ hi - lo ↔ lo ≤ x ∧ x ≤ hi := by
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  rw [uint64_toNat_sub_eq_subMod, uint64_toNat_sub_eq_subMod]
  exact unsigned_range_check_iff (uint64_toNat_lt_M64 x) (uint64_toNat_lt_M64 hi)
    (UInt64.le_iff_toNat_le.mp hle)

/-- **Concrete `UInt64` Unsigned Outside-Range Equivalence**:
    For `lo ≤ hi`, `(hi - lo < x - lo) ↔ (x < lo ∨ hi < x)`. -/
theorem uint64_outside_range_iff (x lo hi : UInt64) (hle : lo ≤ hi) :
    hi - lo < x - lo ↔ x < lo ∨ hi < x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]
  rw [uint64_toNat_sub_eq_subMod, uint64_toNat_sub_eq_subMod]
  exact unsigned_outside_range_iff (uint64_toNat_lt_M64 x) (uint64_toNat_lt_M64 hi)
    (UInt64.le_iff_toNat_le.mp hle)

/-- **Concrete `UInt64` Unsigned Half-Open Range-Check Equivalence**:
    For `lo < hi`, `(x - lo < hi - lo) ↔ (lo ≤ x ∧ x < hi)`. -/
theorem uint64_half_open_iff (x lo hi : UInt64) (hlt : lo < hi) :
    x - lo < hi - lo ↔ lo ≤ x ∧ x < hi := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  rw [uint64_toNat_sub_eq_subMod, uint64_toNat_sub_eq_subMod]
  exact unsigned_half_open_iff (uint64_toNat_lt_M64 x) (uint64_toNat_lt_M64 hi)
    (UInt64.lt_iff_toNat_lt.mp hlt)

/-- **Concrete `UInt64` Half-Open to Inclusive Normalization**:
    For `lo < hi`, `(x - lo ≤ (hi - 1) - lo) ↔ (lo ≤ x ∧ x < hi)`. -/
theorem uint64_half_open_norm_iff (x lo hi : UInt64) (hlt : lo < hi) :
    x - lo ≤ (hi - 1) - lo ↔ lo ≤ x ∧ x < hi := by
  have h1 : (1 : UInt64) ≤ hi := by
    rw [UInt64.le_iff_toNat_le]
    have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
    have h1n : (1 : UInt64).toNat = 1 := rfl
    omega
  have hle : lo ≤ hi - 1 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le hi 1 h1]
    have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
    have h1n : (1 : UInt64).toNat = 1 := rfl
    omega
  rw [uint64_range_check_iff x lo (hi - 1) hle]
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  rw [UInt64.toNat_sub_of_le hi 1 h1]
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
  omega

/-- **Concrete `UInt64` Two's-Complement Signed Inclusive Range-Check Equivalence**:
    For `toSigned64 lo ≤ toSigned64 hi`,
    `(x - lo ≤ hi - lo) ↔ (toSigned64 lo ≤ toSigned64 x ∧ toSigned64 x ≤ toSigned64 hi)`. -/
theorem uint64_signed_range_check_iff (x lo hi : UInt64)
    (hle : toSigned64 lo ≤ toSigned64 hi) :
    x - lo ≤ hi - lo ↔ toSigned64 lo ≤ toSigned64 x ∧ toSigned64 x ≤ toSigned64 hi := by
  rw [UInt64.le_iff_toNat_le, uint64_toNat_sub_eq_subMod, uint64_toNat_sub_eq_subMod]
  exact signed_range_check_iff (M := M64) (half := HALF64) (by decide)
    (uint64_toNat_lt_M64 x) (uint64_toNat_lt_M64 lo) (uint64_toNat_lt_M64 hi) hle

/-- **Concrete `UInt64` Two's-Complement Signed Outside-Range Equivalence**. -/
theorem uint64_signed_outside_range_iff (x lo hi : UInt64)
    (hle : toSigned64 lo ≤ toSigned64 hi) :
    hi - lo < x - lo ↔ toSigned64 x < toSigned64 lo ∨ toSigned64 hi < toSigned64 x := by
  rw [UInt64.lt_iff_toNat_lt, uint64_toNat_sub_eq_subMod, uint64_toNat_sub_eq_subMod]
  exact signed_outside_range_iff (M := M64) (half := HALF64) (by decide)
    (uint64_toNat_lt_M64 x) (uint64_toNat_lt_M64 lo) (uint64_toNat_lt_M64 hi) hle

/-- **Concrete `UInt64` Two's-Complement Signed Half-Open Range-Check Equivalence**. -/
theorem uint64_signed_half_open_iff (x lo hi : UInt64)
    (hlt : toSigned64 lo < toSigned64 hi) :
    x - lo < hi - lo ↔ toSigned64 lo ≤ toSigned64 x ∧ toSigned64 x < toSigned64 hi := by
  rw [UInt64.lt_iff_toNat_lt, uint64_toNat_sub_eq_subMod, uint64_toNat_sub_eq_subMod]
  exact signed_half_open_iff (M := M64) (half := HALF64) (by decide)
    (uint64_toNat_lt_M64 x) (uint64_toNat_lt_M64 lo) (uint64_toNat_lt_M64 hi) hlt

/-- **Concrete `UInt32` Unsigned Inclusive Range-Check Equivalence**. -/
theorem uint32_range_check_iff (x lo hi : UInt32) (hle : lo ≤ hi) :
    x - lo ≤ hi - lo ↔ lo ≤ x ∧ x ≤ hi := by
  rw [UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  rw [UInt32.toNat_sub, UInt32.toNat_sub]
  exact unsigned_range_check_iff (M := M32) (UInt32.toNat_lt_size x)
    (UInt32.toNat_lt_size hi) (UInt32.le_iff_toNat_le.mp hle)

/-- **Concrete `UInt8` Unsigned Inclusive Range-Check Equivalence** (e.g., ASCII/UTF-8 byte matches). -/
theorem uint8_range_check_iff (x lo hi : UInt8) (hle : lo ≤ hi) :
    x - lo ≤ hi - lo ↔ lo ≤ x ∧ x ≤ hi := by
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le]
  rw [UInt8.toNat_sub, UInt8.toNat_sub]
  exact unsigned_range_check_iff (M := M8) (UInt8.toNat_lt_size x)
    (UInt8.toNat_lt_size hi) (UInt8.le_iff_toNat_le.mp hle)

/-- Boolean executable single-compare unsigned inclusive range test: `(x - lo) <= (hi - lo)`. -/
def fastRangeInclU64 (x lo hi : UInt64) : Bool :=
  decide (x - lo ≤ hi - lo)

/-- Boolean executable naive two-compare unsigned inclusive range test: `lo <= x && x <= hi`. -/
def naiveRangeInclU64 (x lo hi : UInt64) : Bool :=
  decide (lo ≤ x) && decide (x ≤ hi)

/-- Boolean executable single-compare unsigned half-open range test: `(x - lo) < (hi - lo)`. -/
def fastRangeHalfOpenU64 (x lo hi : UInt64) : Bool :=
  decide (x - lo < hi - lo)

/-- Boolean executable naive two-compare unsigned half-open range test: `lo <= x && x < hi`. -/
def naiveRangeHalfOpenU64 (x lo hi : UInt64) : Bool :=
  decide (lo ≤ x) && decide (x < hi)

/-- Boolean executable single-compare signed inclusive range test (uses the SAME unsigned op!). -/
def fastRangeSignedInclU64 (x lo hi : UInt64) : Bool :=
  decide (x - lo ≤ hi - lo)

/-- Boolean executable naive two-compare signed inclusive range test. -/
def naiveRangeSignedInclU64 (x lo hi : UInt64) : Bool :=
  decide (toSigned64 lo ≤ toSigned64 x) && decide (toSigned64 x ≤ toSigned64 hi)

/-- Boolean equality: `fastRangeInclU64 = naiveRangeInclU64` whenever `lo ≤ hi`. -/
theorem fastRangeInclU64_eq_naive (x lo hi : UInt64) (hle : lo ≤ hi) :
    fastRangeInclU64 x lo hi = naiveRangeInclU64 x lo hi := by
  unfold fastRangeInclU64 naiveRangeInclU64
  apply Bool.eq_iff_iff.mpr
  simp [uint64_range_check_iff x lo hi hle]

/-- Boolean equality: `fastRangeHalfOpenU64 = naiveRangeHalfOpenU64` whenever `lo < hi`. -/
theorem fastRangeHalfOpenU64_eq_naive (x lo hi : UInt64) (hlt : lo < hi) :
    fastRangeHalfOpenU64 x lo hi = naiveRangeHalfOpenU64 x lo hi := by
  unfold fastRangeHalfOpenU64 naiveRangeHalfOpenU64
  apply Bool.eq_iff_iff.mpr
  simp [uint64_half_open_iff x lo hi hlt]

/-- Boolean equality: `fastRangeSignedInclU64 = naiveRangeSignedInclU64` whenever `lo ≤s hi`. -/
theorem fastRangeSignedInclU64_eq_naive (x lo hi : UInt64)
    (hle : toSigned64 lo ≤ toSigned64 hi) :
    fastRangeSignedInclU64 x lo hi = naiveRangeSignedInclU64 x lo hi := by
  unfold fastRangeSignedInclU64 naiveRangeSignedInclU64
  apply Bool.eq_iff_iff.mpr
  simp [uint64_signed_range_check_iff x lo hi hle]

/-! ============================================================================
    Part 2: Tagged Boxed-Value Heap Model, Scrutinee Representation &
            Load-Count Instrumented Execution Metrics
    ============================================================================ -/

/-- Runtime boxed discriminant tag (matches `zed/selfhost/codegen/match_plan.zed`). -/
abbrev TagId := UInt64

/-- Runtime tag constant for `Unit`. -/
abbrev tagUnit : TagId := 0

/-- Runtime tag constant for `Bool`. -/
abbrev tagBool : TagId := 1

/-- Runtime tag constant for `Int`. -/
abbrev tagInt : TagId := 2

/-- Runtime tag constant for `F64`. -/
abbrev tagF64 : TagId := 3

/-- Runtime tag constant for `Atom`. -/
abbrev tagAtom : TagId := 4

/-- Heap address (zero-based slot index into `Heap`). -/
abbrev Addr := Nat

/-- Virtual SSA register index. -/
abbrev VReg := Nat

/-- Match arm identifier. -/
abbrev ArmId := Nat

/-- A heap-allocated boxed runtime object carrying a 64-bit discriminant tag,
    a 64-bit scalar payload, and a Perceus reference count. -/
structure BoxedObj where
  tag     : TagId
  payload : UInt64
  rc      : Nat
  deriving DecidableEq, Repr

/-- Linear heap modeled as an indexed list of `BoxedObj` cells. -/
abbrev Heap := List BoxedObj

/-- Safe heap lookup by address. -/
def Heap.get? (h : Heap) (a : Addr) : Option BoxedObj :=
  h[a]?

/-- Functional heap update at address `a` (no-op if `a` is out of bounds). -/
def Heap.set (h : Heap) (a : Addr) (obj : BoxedObj) : Heap :=
  List.set h a obj

/-- Read only the discriminant tag word at address `a`. -/
def Heap.tagAt (h : Heap) (a : Addr) : Option TagId :=
  (h.get? a).map BoxedObj.tag

/-- Read only the payload word at address `a`. -/
def Heap.payloadAt (h : Heap) (a : Addr) : Option UInt64 :=
  (h.get? a).map BoxedObj.payload

/-- Predicate asserting address `a` points to a live cell in heap `h`. -/
def Heap.validAddr (h : Heap) (a : Addr) : Prop :=
  a < h.length

/-- Update only the tag word at address `a` (used for negative-control mutation tests). -/
def Heap.writeTag (h : Heap) (a : Addr) (newTag : TagId) : Heap :=
  match h.get? a with
  | none => h
  | some obj => h.set a { obj with tag := newTag }

/-- Update only the payload word at address `a`. -/
def Heap.writePayload (h : Heap) (a : Addr) (newPay : UInt64) : Heap :=
  match h.get? a with
  | none => h
  | some obj => h.set a { obj with payload := newPay }

/-- Frame lemma: reading address `a` after writing at `b ≠ a` is unchanged. -/
theorem Heap.get?_set_ne (h : Heap) {a b : Addr} (hne : a ≠ b) (obj : BoxedObj) :
    (h.set b obj).get? a = h.get? a := by
  unfold Heap.get? Heap.set
  exact List.getElem?_set_ne (Ne.symm hne)

/-- Reading address `a` after writing at `a` (in bounds) yields `some obj`. -/
theorem Heap.get?_set_eq (h : Heap) {a : Addr} (ha : a < h.length) (obj : BoxedObj) :
    (h.set a obj).get? a = some obj := by
  unfold Heap.get? Heap.set
  exact List.getElem?_set_self ha

/-- Writing to a heap preserves heap length. -/
theorem Heap.length_set (h : Heap) (a : Addr) (obj : BoxedObj) :
    (h.set a obj).length = h.length := by
  unfold Heap.set
  exact List.length_set

/-- Writing a payload at `b ≠ a` preserves `get? a`. -/
theorem Heap.get?_writePayload_ne (h : Heap) {a b : Addr} (hne : a ≠ b) (p : UInt64) :
    (h.writePayload b p).get? a = h.get? a := by
  unfold Heap.writePayload
  cases h.get? b with
  | none => rfl
  | some obj => exact Heap.get?_set_ne h hne _

/-- Writing a tag at `b ≠ a` preserves `get? a`. -/
theorem Heap.get?_writeTag_ne (h : Heap) {a b : Addr} (hne : a ≠ b) (t : TagId) :
    (h.writeTag b t).get? a = h.get? a := by
  unfold Heap.writeTag
  cases h.get? b with
  | none => rfl
  | some obj => exact Heap.get?_set_ne h hne _

/-- Writing a payload at `a` still preserves the tag word at `a`. -/
theorem Heap.tagAt_writePayload_self (h : Heap) (a : Addr) (p : UInt64) :
    (h.writePayload a p).tagAt a = h.tagAt a := by
  unfold Heap.tagAt Heap.writePayload Heap.get? Heap.set
  cases hget : h[a]? with
  | none => simp [hget]
  | some obj =>
    have ha : a < h.length := by
      cases Nat.lt_or_ge a h.length with
      | inl hlt => exact hlt
      | inr hge =>
        have hnone : h[a]? = none := List.getElem?_eq_none hge
        rw [hnone] at hget
        cases hget
    rw [List.getElem?_set_self ha]
    rfl

/-- Scrutinee representation: either a boxed heap pointer requiring memory loads
    for its tag/payload, or an already-unboxed register pair `(tag, payload)`. -/
inductive Scrutinee where
  | boxed   (addr : Addr)
  | unboxed (tag : TagId) (payload : UInt64)
  deriving DecidableEq, Repr

/-- Extract the `(tag, payload)` pair of a scrutinee from heap `h`, if valid. -/
def Scrutinee.readPair (h : Heap) : Scrutinee → Option (TagId × UInt64)
  | .boxed addr => (h.get? addr).map (fun o => (o.tag, o.payload))
  | .unboxed t p => some (t, p)

/-- Validity predicate for a scrutinee in heap `h`. -/
def Scrutinee.valid (h : Heap) : Scrutinee → Prop
  | .boxed addr => addr < h.length
  | .unboxed _ _ => True

/-- Every valid scrutinee yields a concrete `(tag, payload)` pair. -/
theorem Scrutinee.readPair_isSome_of_valid {h : Heap} {s : Scrutinee} (hv : s.valid h) :
    ∃ t p, s.readPair h = some (t, p) := by
  cases s with
  | boxed addr =>
    simp only [Scrutinee.valid] at hv
    refine ⟨h[addr].tag, h[addr].payload, ?_⟩
    simp [Scrutinee.readPair, Heap.get?, List.getElem?_eq_getElem hv]
  | unboxed t p =>
    exact ⟨t, p, rfl⟩

/-- Execution cost metrics tracking memory loads and comparison operations. -/
structure ExecMetrics where
  tagLoads     : Nat := 0
  payloadLoads : Nat := 0
  cmps         : Nat := 0
  subs         : Nat := 0
  writes       : Nat := 0
  deriving DecidableEq, Repr

/-- Component-wise addition of execution metrics. -/
def ExecMetrics.add (m1 m2 : ExecMetrics) : ExecMetrics :=
  { tagLoads     := m1.tagLoads + m2.tagLoads
    payloadLoads := m1.payloadLoads + m2.payloadLoads
    cmps         := m1.cmps + m2.cmps
    subs         := m1.subs + m2.subs
    writes       := m1.writes + m2.writes }

/-- Zero metric element. -/
def ExecMetrics.zero : ExecMetrics := {}

/-- Single tag-load metric. -/
def ExecMetrics.oneTagLoad : ExecMetrics := { tagLoads := 1 }

/-- Single payload-load metric. -/
def ExecMetrics.onePayLoad : ExecMetrics := { payloadLoads := 1 }

/-- Single comparison metric. -/
def ExecMetrics.oneCmp : ExecMetrics := { cmps := 1 }

/-- Single sub+cmp (unsigned range check) metric. -/
def ExecMetrics.oneSubCmp : ExecMetrics := { cmps := 1, subs := 1 }

/-- Two-comparison naive range-check metric. -/
def ExecMetrics.twoCmps : ExecMetrics := { cmps := 2 }

/-- Single heap write metric. -/
def ExecMetrics.oneWrite : ExecMetrics := { writes := 1 }

theorem ExecMetrics.add_zero_left (m : ExecMetrics) :
    ExecMetrics.add ExecMetrics.zero m = m := by
  cases m; simp [ExecMetrics.add, ExecMetrics.zero]

theorem ExecMetrics.add_zero_right (m : ExecMetrics) :
    ExecMetrics.add m ExecMetrics.zero = m := by
  cases m; simp [ExecMetrics.add, ExecMetrics.zero]

theorem ExecMetrics.add_assoc (a b c : ExecMetrics) :
    ExecMetrics.add (ExecMetrics.add a b) c = ExecMetrics.add a (ExecMetrics.add b c) := by
  cases a; cases b; cases c
  simp [ExecMetrics.add, Nat.add_assoc]

theorem ExecMetrics.tagLoads_add (a b : ExecMetrics) :
    (ExecMetrics.add a b).tagLoads = a.tagLoads + b.tagLoads := rfl


/-! ============================================================================
    Part 3: Source Match AST, Pattern Language, Guard Disjointness Discipline,
            and Declarative First-Arm-Wins Specification
    ============================================================================ -/

/-- Pattern AST covering tags, tag ranges, exact ints, unsigned inclusive &
    half-open ranges, two's-complement signed inclusive ranges, tagged payload
    ranges, disjunctive `or`-patterns, and irrefutable wildcards. -/
inductive Pat where
  | wild
  | tagEq            (t : TagId)
  | tagRange         (lo hi : TagId)
  | intExact         (k : UInt64)
  | intRangeIncl     (lo hi : UInt64)
  | intRangeHalfOpen (lo hi : UInt64)
  | sintRangeIncl    (lo hi : UInt64)
  | tagAndRange      (t : TagId) (lo hi : UInt64)
  | patOr            (p1 p2 : Pat)
  deriving DecidableEq, Repr

/-- Decidable well-formedness predicate for patterns:
    all inclusive ranges satisfy `lo ≤ hi` (unsigned or two's-complement signed),
    and all half-open ranges satisfy `lo < hi`. -/
def Pat.wf : Pat → Prop
  | .wild                  => True
  | .tagEq _               => True
  | .tagRange lo hi        => lo ≤ hi
  | .intExact _            => True
  | .intRangeIncl lo hi    => lo ≤ hi
  | .intRangeHalfOpen lo hi => lo < hi
  | .sintRangeIncl lo hi   => toSigned64 lo ≤ toSigned64 hi
  | .tagAndRange _ lo hi   => lo ≤ hi
  | .patOr p1 p2           => p1.wf ∧ p2.wf

/-- Decidable boolean checker for `Pat.wf`. -/
def Pat.wfBool : Pat → Bool
  | .wild                   => true
  | .tagEq _                => true
  | .tagRange lo hi         => decide (lo ≤ hi)
  | .intExact _             => true
  | .intRangeIncl lo hi     => decide (lo ≤ hi)
  | .intRangeHalfOpen lo hi => decide (lo < hi)
  | .sintRangeIncl lo hi    => decide (toSigned64 lo ≤ toSigned64 hi)
  | .tagAndRange _ lo hi    => decide (lo ≤ hi)
  | .patOr p1 p2            => p1.wfBool && p2.wfBool

theorem Pat.wfBool_eq_true_iff (p : Pat) : p.wfBool = true ↔ p.wf := by
  induction p with
  | wild => simp [Pat.wfBool, Pat.wf]
  | tagEq _ => simp [Pat.wfBool, Pat.wf]
  | tagRange lo hi => simp [Pat.wfBool, Pat.wf]
  | intExact _ => simp [Pat.wfBool, Pat.wf]
  | intRangeIncl lo hi => simp [Pat.wfBool, Pat.wf]
  | intRangeHalfOpen lo hi => simp [Pat.wfBool, Pat.wf]
  | sintRangeIncl lo hi => simp [Pat.wfBool, Pat.wf]
  | tagAndRange _ lo hi => simp [Pat.wfBool, Pat.wf]
  | patOr p1 p2 ih1 ih2 =>
    simp [Pat.wfBool, Pat.wf, Bool.and_eq_true, ih1, ih2]

/-- Whether a pattern inspects the scrutinee's discriminant tag. -/
def Pat.needsTag : Pat → Bool
  | .wild => false
  | .patOr p1 p2 => p1.needsTag || p2.needsTag
  | _ => true

/-- Whether a pattern inspects the scrutinee's payload word. -/
def Pat.needsPayload : Pat → Bool
  | .wild => false
  | .tagEq _ => false
  | .tagRange _ _ => false
  | .patOr p1 p2 => p1.needsPayload || p2.needsPayload
  | _ => true

/-- Whether a pattern is statically irrefutable (matches every `(tag, payload)`). -/
def Pat.isIrrefutable : Pat → Bool
  | .wild => true
  | .patOr p1 p2 => p1.isIrrefutable || p2.isIrrefutable
  | _ => false

/-- Match arm guard language: supports pure predicates on the payload/heap
    as well as effectful heap writes (for both frame-preservation proofs and
    negative-control aliasing counterexamples). -/
inductive Guard where
  | alwaysTrue
  | alwaysFalse
  | payloadEven
  | payloadGe (k : UInt64)
  | heapTagEq (addr : Addr) (t : TagId)
  | writePayAndRet (addr : Addr) (newPay : UInt64) (ret : Bool)
  | writeTagAndRet (addr : Addr) (newTag : TagId) (ret : Bool)
  deriving DecidableEq, Repr

/-- Disjointness predicate: guard `g` never mutates the cell at `scrutAddr`
    (so hoisting a tag/payload load from `scrutAddr` across `g` is sound). -/
def Guard.disjointFrom (scrutAddr : Addr) : Guard → Prop
  | .alwaysTrue => True
  | .alwaysFalse => True
  | .payloadEven => True
  | .payloadGe _ => True
  | .heapTagEq _ _ => True
  | .writePayAndRet a _ _ => a ≠ scrutAddr
  | .writeTagAndRet a _ _ => a ≠ scrutAddr

/-- Boolean checker for `Guard.disjointFrom`. -/
def Guard.disjointFromBool (scrutAddr : Addr) : Guard → Bool
  | .writePayAndRet a _ _ => decide (a ≠ scrutAddr)
  | .writeTagAndRet a _ _ => decide (a ≠ scrutAddr)
  | _ => true

theorem Guard.disjointFromBool_iff (a : Addr) (g : Guard) :
    g.disjointFromBool a = true ↔ g.disjointFrom a := by
  cases g <;> simp [Guard.disjointFromBool, Guard.disjointFrom]

/-- Evaluate a guard against the current heap and scrutinee payload,
    returning `(passed, nextHeap, metrics)`. -/
def Guard.eval (g : Guard) (h : Heap) (pay : UInt64) : Bool × Heap × ExecMetrics :=
  match g with
  | .alwaysTrue => (true, h, ExecMetrics.zero)
  | .alwaysFalse => (false, h, ExecMetrics.zero)
  | .payloadEven => (decide (pay.toNat % 2 = 0), h, ExecMetrics.oneCmp)
  | .payloadGe k => (decide (k ≤ pay), h, ExecMetrics.oneCmp)
  | .heapTagEq addr t =>
    match h.tagAt addr with
    | some t' => (decide (t' = t), h, ExecMetrics.oneCmp)
    | none => (false, h, ExecMetrics.zero)
  | .writePayAndRet addr newPay ret =>
    (ret, h.writePayload addr newPay, ExecMetrics.oneWrite)
  | .writeTagAndRet addr newTag ret =>
    (ret, h.writeTag addr newTag, ExecMetrics.oneWrite)

/-- Evaluating any guard preserves heap length. -/
theorem Guard.eval_preserves_length (g : Guard) (h : Heap) (pay : UInt64) :
    (g.eval h pay).2.1.length = h.length := by
  cases g with
  | alwaysTrue | alwaysFalse | payloadEven | payloadGe _ => rfl
  | heapTagEq addr t =>
    simp only [Guard.eval]
    cases h.tagAt addr <;> rfl
  | writePayAndRet addr newPay ret =>
    simp only [Guard.eval, Heap.writePayload]
    cases h.get? addr with
    | none => rfl
    | some obj => exact Heap.length_set h addr _
  | writeTagAndRet addr newTag ret =>
    simp only [Guard.eval, Heap.writeTag]
    cases h.get? addr with
    | none => rfl
    | some obj => exact Heap.length_set h addr _

/-- Evaluating a guard disjoint from `scrutAddr` preserves `h.get? scrutAddr`
    (both tag and payload of the scrutinee remain bit-identical). -/
theorem Guard.eval_preserves_scrut {g : Guard} {h : Heap} {pay : UInt64} {scrutAddr : Addr}
    (hdisj : g.disjointFrom scrutAddr) :
    (g.eval h pay).2.1.get? scrutAddr = h.get? scrutAddr := by
  cases g with
  | alwaysTrue | alwaysFalse | payloadEven | payloadGe _ => rfl
  | heapTagEq addr t =>
    simp only [Guard.eval]
    cases h.tagAt addr <;> rfl
  | writePayAndRet addr newPay ret =>
    simp only [Guard.disjointFrom] at hdisj
    exact Heap.get?_writePayload_ne h (Ne.symm hdisj) newPay
  | writeTagAndRet addr newTag ret =>
    simp only [Guard.disjointFrom] at hdisj
    exact Heap.get?_writeTag_ne h (Ne.symm hdisj) newTag

/-- Evaluating a guard never incurs any scrutinee tag loads. -/
theorem Guard.eval_tagLoads_zero (g : Guard) (h : Heap) (pay : UInt64) :
    (g.eval h pay).2.2.tagLoads = 0 := by
  cases g with
  | alwaysTrue | alwaysFalse | payloadEven | payloadGe _
  | writePayAndRet _ _ _ | writeTagAndRet _ _ _ => rfl
  | heapTagEq addr t =>
    simp only [Guard.eval]
    cases h.tagAt addr <;> rfl

/-- A single match arm pairing a pattern, an optional guard, and target `armId`. -/
structure MatchArm where
  pat   : Pat
  guard : Option Guard := none
  armId : ArmId
  deriving DecidableEq, Repr

/-- Complete match expression with ordered arms (first-arm-wins) and fallback default arm. -/
structure MatchExpr where
  arms       : List MatchArm
  defaultArm : ArmId
  deriving DecidableEq, Repr

/-- Well-formedness of a match arm. -/
def MatchArm.wf (a : MatchArm) : Prop := a.pat.wf

/-- Well-formedness of a match expression: all arms have well-formed patterns. -/
def MatchExpr.wf (m : MatchExpr) : Prop :=
  ∀ a ∈ m.arms, a.wf

/-- Boolean checker for `MatchExpr.wf`. -/
def MatchExpr.wfBool (m : MatchExpr) : Bool :=
  m.arms.all (fun a => a.pat.wfBool)

theorem MatchExpr.wfBool_iff (m : MatchExpr) : m.wfBool = true ↔ m.wf := by
  unfold MatchExpr.wfBool MatchExpr.wf MatchArm.wf
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact (Pat.wfBool_eq_true_iff a.pat).mp (h a ha)
  · intro h a ha
    exact (Pat.wfBool_eq_true_iff a.pat).mpr (h a ha)

/-- Disjointness of a guard option with respect to a scrutinee. -/
def OptionGuard.disjointFromScrut (s : Scrutinee) (og : Option Guard) : Prop :=
  match s, og with
  | .boxed addr, some g => g.disjointFrom addr
  | _, _ => True

/-- All guards across all arms of `m` are disjoint from the scrutinee cell. -/
def MatchExpr.allGuardsDisjoint (s : Scrutinee) (m : MatchExpr) : Prop :=
  ∀ a ∈ m.arms, OptionGuard.disjointFromScrut s a.guard

/-- Whether any arm in `arms` inspects the scrutinee tag. -/
def armsNeedTag (arms : List MatchArm) : Bool :=
  arms.any (fun a => a.pat.needsTag)

/-- Whether any arm in `arms` inspects the scrutinee payload (via pattern or guard). -/
def Guard.needsPayload : Guard → Bool
  | .payloadEven => true
  | .payloadGe _ => true
  | _ => false

def armsNeedPayload (arms : List MatchArm) : Bool :=
  arms.any (fun a => a.pat.needsPayload || (match a.guard with | some g => g.needsPayload | none => false))

/-- Declarative mathematical specification of pattern matching on `(tag, pay)`. -/
def evalPatSpec (t : TagId) (pay : UInt64) : Pat → Bool
  | .wild => true
  | .tagEq t0 => decide (t = t0)
  | .tagRange lo hi => decide (lo ≤ t) && decide (t ≤ hi)
  | .intExact k => decide (t = tagInt) && decide (pay = k)
  | .intRangeIncl lo hi => decide (t = tagInt) && (decide (lo ≤ pay) && decide (pay ≤ hi))
  | .intRangeHalfOpen lo hi => decide (t = tagInt) && (decide (lo ≤ pay) && decide (pay < hi))
  | .sintRangeIncl lo hi =>
    decide (t = tagInt) && (decide (toSigned64 lo ≤ toSigned64 pay) && decide (toSigned64 pay ≤ toSigned64 hi))
  | .tagAndRange t0 lo hi => decide (t = t0) && (decide (lo ≤ pay) && decide (pay ≤ hi))
  | .patOr p1 p2 => evalPatSpec t pay p1 || evalPatSpec t pay p2

/-- Irrefutable patterns always match every `(tag, payload)`. -/
theorem evalPatSpec_irrefutable {p : Pat} (hirr : p.isIrrefutable = true) (t : TagId) (pay : UInt64) :
    evalPatSpec t pay p = true := by
  induction p with
  | wild => rfl
  | patOr p1 p2 ih1 ih2 =>
    simp only [Pat.isIrrefutable, Bool.or_eq_true] at hirr
    simp only [evalPatSpec, Bool.or_eq_true]
    rcases hirr with h1 | h2
    · exact Or.inl (ih1 h1)
    · exact Or.inr (ih2 h2)
  | tagEq _ | tagRange _ _ | intExact _ | intRangeIncl _ _
  | intRangeHalfOpen _ _ | sintRangeIncl _ _ | tagAndRange _ _ _ =>
    simp [Pat.isIrrefutable] at hirr

/-- Declarative first-arm-wins match specification on a valid scrutinee `(t, pay)` and heap `h`. -/
def evalArmsSpec (t : TagId) (pay : UInt64) (defaultArm : ArmId) :
    List MatchArm → Heap → ArmId × Heap
  | [], h => (defaultArm, h)
  | arm :: rest, h =>
    if evalPatSpec t pay arm.pat then
      match arm.guard with
      | none => (arm.armId, h)
      | some g =>
        let (ok, h', _) := g.eval h pay
        if ok then (arm.armId, h')
        else evalArmsSpec t pay defaultArm rest h'
    else
      evalArmsSpec t pay defaultArm rest h

/-- Top-level declarative match specification. -/
def evalMatchSpec (m : MatchExpr) (s : Scrutinee) (h : Heap) : Option (ArmId × Heap) :=
  match s.readPair h with
  | none => none
  | some (t, pay) => some (evalArmsSpec t pay m.defaultArm m.arms h)

/-! ============================================================================
    Part 4: Naive Per-Arm Tag-Reloading & Two-Compare Semantics vs. Hoisted
            Single-Tag-Load & Unsigned-Range Lowering + Exact Cost Bounds
    ============================================================================ -/

/-- Helper: load scrutinee tag from heap (costing 1 `tagLoad` iff boxed). -/
def loadScrutTag (s : Scrutinee) (h : Heap) : Option (TagId × ExecMetrics) :=
  match s with
  | .boxed addr =>
    match h.tagAt addr with
    | none => none
    | some t => some (t, ExecMetrics.oneTagLoad)
  | .unboxed t _ => some (t, ExecMetrics.zero)

/-- Helper: load scrutinee payload from heap (costing 1 `payloadLoad` iff boxed). -/
def loadScrutPay (s : Scrutinee) (h : Heap) : Option (UInt64 × ExecMetrics) :=
  match s with
  | .boxed addr =>
    match h.payloadAt addr with
    | none => none
    | some p => some (p, ExecMetrics.onePayLoad)
  | .unboxed _ p => some (p, ExecMetrics.zero)

/-- Naive per-arm pattern evaluator:
    reloads the scrutinee tag on EVERY arm that inspects the tag, reloads the payload
    on EVERY payload check, and evaluates range patterns using TWO separate comparisons. -/
def evalPatNaive (s : Scrutinee) (h : Heap) : Pat → Option (Bool × ExecMetrics)
  | .wild => some (true, ExecMetrics.zero)
  | .tagEq t0 =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) => some (decide (t = t0), ExecMetrics.add mt ExecMetrics.oneCmp)
  | .tagRange lo hi =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) =>
      some (decide (lo ≤ t) && decide (t ≤ hi), ExecMetrics.add mt ExecMetrics.twoCmps)
  | .intExact k =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) =>
      if decide (t = tagInt) then
        match loadScrutPay s h with
        | none => none
        | some (pay, mp) =>
          some (decide (pay = k),
            ExecMetrics.add (ExecMetrics.add mt ExecMetrics.oneCmp)
              (ExecMetrics.add mp ExecMetrics.oneCmp))
      else
        some (false, ExecMetrics.add mt ExecMetrics.oneCmp)
  | .intRangeIncl lo hi =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) =>
      if decide (t = tagInt) then
        match loadScrutPay s h with
        | none => none
        | some (pay, mp) =>
          some (naiveRangeInclU64 pay lo hi,
            ExecMetrics.add (ExecMetrics.add mt ExecMetrics.oneCmp)
              (ExecMetrics.add mp ExecMetrics.twoCmps))
      else
        some (false, ExecMetrics.add mt ExecMetrics.oneCmp)
  | .intRangeHalfOpen lo hi =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) =>
      if decide (t = tagInt) then
        match loadScrutPay s h with
        | none => none
        | some (pay, mp) =>
          some (naiveRangeHalfOpenU64 pay lo hi,
            ExecMetrics.add (ExecMetrics.add mt ExecMetrics.oneCmp)
              (ExecMetrics.add mp ExecMetrics.twoCmps))
      else
        some (false, ExecMetrics.add mt ExecMetrics.oneCmp)
  | .sintRangeIncl lo hi =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) =>
      if decide (t = tagInt) then
        match loadScrutPay s h with
        | none => none
        | some (pay, mp) =>
          some (naiveRangeSignedInclU64 pay lo hi,
            ExecMetrics.add (ExecMetrics.add mt ExecMetrics.oneCmp)
              (ExecMetrics.add mp ExecMetrics.twoCmps))
      else
        some (false, ExecMetrics.add mt ExecMetrics.oneCmp)
  | .tagAndRange t0 lo hi =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) =>
      if decide (t = t0) then
        match loadScrutPay s h with
        | none => none
        | some (pay, mp) =>
          some (naiveRangeInclU64 pay lo hi,
            ExecMetrics.add (ExecMetrics.add mt ExecMetrics.oneCmp)
              (ExecMetrics.add mp ExecMetrics.twoCmps))
      else
        some (false, ExecMetrics.add mt ExecMetrics.oneCmp)
  | .patOr p1 p2 =>
    match evalPatNaive s h p1 with
    | none => none
    | some (true, m1) => some (true, m1)
    | some (false, m1) =>
      match evalPatNaive s h p2 with
      | none => none
      | some (b2, m2) => some (b2, ExecMetrics.add m1 m2)

/-- Naive arm-chain evaluator (reloading tag on each arm). -/
def evalArmsNaive (s : Scrutinee) (defaultArm : ArmId) :
    List MatchArm → Heap → Option (ArmId × Heap × ExecMetrics)
  | [], h => some (defaultArm, h, ExecMetrics.zero)
  | arm :: rest, h =>
    match evalPatNaive s h arm.pat with
    | none => none
    | some (true, mp) =>
      match arm.guard with
      | none => some (arm.armId, h, mp)
      | some g =>
        match loadScrutPay s h with
        | none => none
        | some (pay, mpay) =>
          let (ok, h', mg) := g.eval h pay
          let m0 := ExecMetrics.add (ExecMetrics.add mp mpay) mg
          if ok then
            some (arm.armId, h', m0)
          else
            match evalArmsNaive s defaultArm rest h' with
            | none => none
            | some (aid, hf, mr) => some (aid, hf, ExecMetrics.add m0 mr)
    | some (false, mp) =>
      match evalArmsNaive s defaultArm rest h with
      | none => none
      | some (aid, hf, mr) => some (aid, hf, ExecMetrics.add mp mr)

/-- Top-level naive match evaluator. -/
def evalMatchNaive (m : MatchExpr) (s : Scrutinee) (h : Heap) :
    Option (ArmId × Heap × ExecMetrics) :=
  evalArmsNaive s m.defaultArm m.arms h

/-- Optimized pattern evaluator operating on ALREADY-HOISTED `(t, pay)` registers:
    ZERO tag loads, ZERO payload loads, and SINGLE unsigned `(x - lo) <= (hi - lo)`
    (or `<`) comparison for every range check (unsigned, half-open, and signed)! -/
def evalPatHoisted (t : TagId) (pay : UInt64) : Pat → Bool × ExecMetrics
  | .wild => (true, ExecMetrics.zero)
  | .tagEq t0 => (decide (t = t0), ExecMetrics.oneCmp)
  | .tagRange lo hi => (fastRangeInclU64 t lo hi, ExecMetrics.oneSubCmp)
  | .intExact k =>
    if decide (t = tagInt) then
      (decide (pay = k), ExecMetrics.add ExecMetrics.oneCmp ExecMetrics.oneCmp)
    else
      (false, ExecMetrics.oneCmp)
  | .intRangeIncl lo hi =>
    if decide (t = tagInt) then
      (fastRangeInclU64 pay lo hi, ExecMetrics.add ExecMetrics.oneCmp ExecMetrics.oneSubCmp)
    else
      (false, ExecMetrics.oneCmp)
  | .intRangeHalfOpen lo hi =>
    if decide (t = tagInt) then
      (fastRangeHalfOpenU64 pay lo hi, ExecMetrics.add ExecMetrics.oneCmp ExecMetrics.oneSubCmp)
    else
      (false, ExecMetrics.oneCmp)
  | .sintRangeIncl lo hi =>
    if decide (t = tagInt) then
      (fastRangeSignedInclU64 pay lo hi, ExecMetrics.add ExecMetrics.oneCmp ExecMetrics.oneSubCmp)
    else
      (false, ExecMetrics.oneCmp)
  | .tagAndRange t0 lo hi =>
    if decide (t = t0) then
      (fastRangeInclU64 pay lo hi, ExecMetrics.add ExecMetrics.oneCmp ExecMetrics.oneSubCmp)
    else
      (false, ExecMetrics.oneCmp)
  | .patOr p1 p2 =>
    let (b1, m1) := evalPatHoisted t pay p1
    if b1 then (true, m1)
    else
      let (b2, m2) := evalPatHoisted t pay p2
      (b2, ExecMetrics.add m1 m2)

/-- Optimized arm-chain evaluator using single hoisted `(t, pay)` registers. -/
def evalArmsHoisted (t : TagId) (pay : UInt64) (defaultArm : ArmId) :
    List MatchArm → Heap → ArmId × Heap × ExecMetrics
  | [], h => (defaultArm, h, ExecMetrics.zero)
  | arm :: rest, h =>
    let (matched, mp) := evalPatHoisted t pay arm.pat
    if matched then
      match arm.guard with
      | none => (arm.armId, h, mp)
      | some g =>
        let (ok, h', mg) := g.eval h pay
        let m0 := ExecMetrics.add mp mg
        if ok then (arm.armId, h', m0)
        else
          let (aid, hf, mr) := evalArmsHoisted t pay defaultArm rest h'
          (aid, hf, ExecMetrics.add m0 mr)
    else
      let (aid, hf, mr) := evalArmsHoisted t pay defaultArm rest h
      (aid, hf, ExecMetrics.add mp mr)

/-- Top-level optimized single-tag-load & unsigned-range match evaluator.
    Loads the scrutinee tag AT MOST ONCE (0 times if no arm inspects the tag or
    if the scrutinee is already unboxed; 1 time if boxed and any arm inspects it),
    and loads the payload AT MOST ONCE. -/
def evalMatchOpt (m : MatchExpr) (s : Scrutinee) (h : Heap) :
    Option (ArmId × Heap × ExecMetrics) :=
  let needT := armsNeedTag m.arms
  let needP := armsNeedPayload m.arms
  match (if needT then loadScrutTag s h else some (0, ExecMetrics.zero)) with
  | none => none
  | some (t, mt) =>
    match (if needP then loadScrutPay s h else some (0, ExecMetrics.zero)) with
    | none => none
    | some (pay, mp) =>
      let (aid, hf, ma) := evalArmsHoisted t pay m.defaultArm m.arms h
      some (aid, hf, ExecMetrics.add (ExecMetrics.add mt mp) ma)

/-! ### Key Lemmas & Master Soundness Theorems for Part 4 -/

/-- `evalPatHoisted` incurs ZERO tag loads on any pattern. -/
theorem evalPatHoisted_tagLoads_zero (t : TagId) (pay : UInt64) (p : Pat) :
    (evalPatHoisted t pay p).2.tagLoads = 0 := by
  induction p with
  | wild | tagEq _ | tagRange _ _ => rfl
  | intExact _ | intRangeIncl _ _ | intRangeHalfOpen _ _
  | sintRangeIncl _ _ | tagAndRange _ _ _ =>
    unfold evalPatHoisted
    split <;> rfl
  | patOr p1 p2 ih1 ih2 =>
    unfold evalPatHoisted
    dsimp only
    split
    · exact ih1
    · simp [ExecMetrics.tagLoads_add, ih1, ih2]

/-- `evalArmsHoisted` incurs ZERO tag loads across arbitrarily many match arms. -/
theorem evalArmsHoisted_tagLoads_zero (t : TagId) (pay : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap) :
    (evalArmsHoisted t pay defArm arms h).2.2.tagLoads = 0 := by
  induction arms generalizing h with
  | nil => rfl
  | cons arm rest ih =>
    unfold evalArmsHoisted
    dsimp only
    have hp := evalPatHoisted_tagLoads_zero t pay arm.pat
    split
    · cases arm.guard with
      | none => exact hp
      | some g =>
        dsimp only
        have hg := Guard.eval_tagLoads_zero g h pay
        split
        · simp [ExecMetrics.tagLoads_add, hp, hg]
        · simp [ExecMetrics.tagLoads_add, hp, hg, ih]
    · simp [ExecMetrics.tagLoads_add, hp, ih]

/-- `loadScrutTag` incurs at most 1 tag load (1 for boxed, 0 for unboxed). -/
theorem loadScrutTag_le_one {s : Scrutinee} {h : Heap} {t : TagId} {m : ExecMetrics}
    (hload : loadScrutTag s h = some (t, m)) :
    m.tagLoads ≤ 1 := by
  cases s with
  | boxed addr =>
    simp only [loadScrutTag] at hload
    cases hget : h.tagAt addr with
    | none => rw [hget] at hload; cases hload
    | some t' =>
      rw [hget] at hload
      cases hload
      decide
  | unboxed _ _ =>
    unfold loadScrutTag at hload
    cases hload
    decide

/-- `loadScrutPay` incurs ZERO tag loads. -/
theorem loadScrutPay_tagLoads_zero {s : Scrutinee} {h : Heap} {pay : UInt64} {m : ExecMetrics}
    (hload : loadScrutPay s h = some (pay, m)) :
    m.tagLoads = 0 := by
  cases s with
  | boxed addr =>
    simp only [loadScrutPay] at hload
    cases hget : h.payloadAt addr with
    | none => rw [hget] at hload; cases hload
    | some p' =>
      rw [hget] at hload
      cases hload
      rfl
  | unboxed _ _ =>
    unfold loadScrutPay at hload
    cases hload
    rfl

/-- **Master Tag-Load-Once Cost Guarantee Theorem**:
    For ANY match expression `m` with arbitrarily many arms (10, 100, 1000+),
    `evalMatchOpt` executes AT MOST ONE scrutinee tag load (`metrics.tagLoads ≤ 1`)! -/
theorem evalMatchOpt_tagLoads_le_one {m : MatchExpr} {s : Scrutinee} {h : Heap}
    {aid : ArmId} {hf : Heap} {met : ExecMetrics}
    (heval : evalMatchOpt m s h = some (aid, hf, met)) :
    met.tagLoads ≤ 1 := by
  unfold evalMatchOpt at heval
  dsimp only at heval
  split at heval
  · cases heval
  · rename_i t mt ht_eq
    have hmt : mt.tagLoads ≤ 1 := by
      by_cases hnt : armsNeedTag m.arms = true
      · simp [hnt] at ht_eq
        exact loadScrutTag_le_one ht_eq
      · simp [hnt] at ht_eq
        rcases ht_eq with ⟨_, rfl⟩
        decide
    split at heval
    · cases heval
    · rename_i pay mp hp_eq
      have hmp : mp.tagLoads = 0 := by
        by_cases hnp : armsNeedPayload m.arms = true
        · simp [hnp] at hp_eq
          exact loadScrutPay_tagLoads_zero hp_eq
        · simp [hnp] at hp_eq
          rcases hp_eq with ⟨_, rfl⟩
          rfl
      cases heval
      have ha := evalArmsHoisted_tagLoads_zero t pay m.defaultArm m.arms h
      simp [ExecMetrics.tagLoads_add, hmp, ha]
      exact hmt

/-- Exact single-compare cost for range patterns in `evalPatHoisted`:
    every single range pattern uses at most 1 comparison for the range itself
    (`cmps = 1` for `tagRange`, `cmps ≤ 2` total including the 1 tag equality check
    for boxed int ranges, vs `cmps = 3` in naive lowering). -/
theorem evalPatHoisted_tagRange_single_cmp (t pay lo hi : UInt64) :
    (evalPatHoisted t pay (.tagRange lo hi)).2.cmps = 1 ∧
    (evalPatHoisted t pay (.tagRange lo hi)).2.subs = 1 := by
  exact ⟨rfl, rfl⟩

/-- **Pattern Equivalence Theorem (`evalPatHoisted` = `evalPatSpec`)**:
    Under pattern well-formedness `p.wf`, the optimized single-unsigned-compare
    evaluator `evalPatHoisted` agrees identically with `evalPatSpec`. -/
theorem evalPatHoisted_eq_spec (t : TagId) (pay : UInt64) {p : Pat} (hwf : p.wf) :
    (evalPatHoisted t pay p).1 = evalPatSpec t pay p := by
  induction p with
  | wild => rfl
  | tagEq t0 => rfl
  | tagRange lo hi =>
    simp only [Pat.wf] at hwf
    simp only [evalPatHoisted, evalPatSpec]
    exact fastRangeInclU64_eq_naive t lo hi hwf
  | intExact k =>
    unfold evalPatHoisted evalPatSpec
    by_cases ht : t = tagInt <;> simp [ht]
  | intRangeIncl lo hi =>
    simp only [Pat.wf] at hwf
    unfold evalPatHoisted evalPatSpec
    by_cases ht : t = tagInt
    · simp only [ht, decide_true, ↓reduceIte, Bool.true_and]
      exact fastRangeInclU64_eq_naive pay lo hi hwf
    · simp [ht]
  | intRangeHalfOpen lo hi =>
    simp only [Pat.wf] at hwf
    unfold evalPatHoisted evalPatSpec
    by_cases ht : t = tagInt
    · simp only [ht, decide_true, ↓reduceIte, Bool.true_and]
      exact fastRangeHalfOpenU64_eq_naive pay lo hi hwf
    · simp [ht]
  | sintRangeIncl lo hi =>
    simp only [Pat.wf] at hwf
    unfold evalPatHoisted evalPatSpec
    by_cases ht : t = tagInt
    · simp only [ht, decide_true, ↓reduceIte, Bool.true_and]
      exact fastRangeSignedInclU64_eq_naive pay lo hi hwf
    · simp [ht]
  | tagAndRange t0 lo hi =>
    simp only [Pat.wf] at hwf
    unfold evalPatHoisted evalPatSpec
    by_cases ht : t = t0
    · simp only [ht, decide_true, ↓reduceIte, Bool.true_and]
      exact fastRangeInclU64_eq_naive pay lo hi hwf
    · simp [ht]
  | patOr p1 p2 ih1 ih2 =>
    rcases hwf with ⟨hwf1, hwf2⟩
    unfold evalPatHoisted evalPatSpec
    dsimp only
    rw [ih1 hwf1, ih2 hwf2]
    cases evalPatSpec t pay p1 <;> rfl

/-- Helper: if `s.readPair h = some (t, pay)`, then `loadScrutTag` succeeds with `t`. -/
theorem loadScrutTag_of_readPair {s : Scrutinee} {h : Heap} {t : TagId} {pay : UInt64}
    (hr : s.readPair h = some (t, pay)) :
    ∃ mt, loadScrutTag s h = some (t, mt) := by
  cases s with
  | boxed addr =>
    simp only [Scrutinee.readPair] at hr
    simp only [loadScrutTag, Heap.tagAt]
    cases hget : h.get? addr with
    | none => rw [hget] at hr; cases hr
    | some obj =>
      rw [hget] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact ⟨ExecMetrics.oneTagLoad, rfl⟩
  | unboxed t' p' =>
    unfold Scrutinee.readPair at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨ExecMetrics.zero, rfl⟩

/-- Helper: if `s.readPair h = some (t, pay)`, then `loadScrutPay` succeeds with `pay`. -/
theorem loadScrutPay_of_readPair {s : Scrutinee} {h : Heap} {t : TagId} {pay : UInt64}
    (hr : s.readPair h = some (t, pay)) :
    ∃ mp, loadScrutPay s h = some (pay, mp) := by
  cases s with
  | boxed addr =>
    simp only [Scrutinee.readPair] at hr
    simp only [loadScrutPay, Heap.payloadAt]
    cases hget : h.get? addr with
    | none => rw [hget] at hr; cases hr
    | some obj =>
      rw [hget] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact ⟨ExecMetrics.onePayLoad, rfl⟩
  | unboxed t' p' =>
    unfold Scrutinee.readPair at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨ExecMetrics.zero, rfl⟩

/-- Naive pattern evaluation agrees identically with `evalPatSpec` on any valid scrutinee. -/
theorem evalPatNaive_eq_spec {s : Scrutinee} {h : Heap} {t : TagId} {pay : UInt64}
    (hr : s.readPair h = some (t, pay)) (p : Pat) :
    ∃ m, evalPatNaive s h p = some (evalPatSpec t pay p, m) := by
  have ⟨mt, hmt⟩ := loadScrutTag_of_readPair hr
  have ⟨mp, hmp⟩ := loadScrutPay_of_readPair hr
  induction p with
  | wild => exact ⟨ExecMetrics.zero, rfl⟩
  | tagEq t0 =>
    exact ⟨ExecMetrics.add mt ExecMetrics.oneCmp, by simp [evalPatNaive, evalPatSpec, hmt]⟩
  | tagRange lo hi =>
    exact ⟨ExecMetrics.add mt ExecMetrics.twoCmps, by simp [evalPatNaive, evalPatSpec, hmt]⟩
  | intExact k =>
    unfold evalPatNaive evalPatSpec
    rw [hmt]
    by_cases ht : t = tagInt
    · simp [ht, hmp]
    · simp [ht]
  | intRangeIncl lo hi =>
    unfold evalPatNaive evalPatSpec
    rw [hmt]
    by_cases ht : t = tagInt
    · simp [ht, hmp, naiveRangeInclU64]
    · simp [ht]
  | intRangeHalfOpen lo hi =>
    unfold evalPatNaive evalPatSpec
    rw [hmt]
    by_cases ht : t = tagInt
    · simp [ht, hmp, naiveRangeHalfOpenU64]
    · simp [ht]
  | sintRangeIncl lo hi =>
    unfold evalPatNaive evalPatSpec
    rw [hmt]
    by_cases ht : t = tagInt
    · simp [ht, hmp, naiveRangeSignedInclU64]
    · simp [ht]
  | tagAndRange t0 lo hi =>
    unfold evalPatNaive evalPatSpec
    rw [hmt]
    by_cases ht : t = t0
    · simp [ht, hmp, naiveRangeInclU64]
    · simp [ht]
  | patOr p1 p2 ih1 ih2 =>
    rcases ih1 with ⟨m1, hm1⟩
    rcases ih2 with ⟨m2, hm2⟩
    unfold evalPatNaive evalPatSpec
    rw [hm1]
    cases evalPatSpec t pay p1 with
    | true => exact ⟨m1, rfl⟩
    | false =>
      rw [hm2]
      exact ⟨ExecMetrics.add m1 m2, rfl⟩

/-- `evalPatSpec` is independent of `t` when `p.needsTag = false`. -/
theorem evalPatSpec_indep_tag {p : Pat} (hnt : p.needsTag = false) (t1 t2 : TagId) (pay : UInt64) :
    evalPatSpec t1 pay p = evalPatSpec t2 pay p := by
  induction p with
  | wild => rfl
  | patOr p1 p2 ih1 ih2 =>
    simp only [Pat.needsTag, Bool.or_eq_false_iff] at hnt
    simp [evalPatSpec, ih1 hnt.1, ih2 hnt.2]
  | tagEq _ | tagRange _ _ | intExact _ | intRangeIncl _ _
  | intRangeHalfOpen _ _ | sintRangeIncl _ _ | tagAndRange _ _ _ =>
    simp [Pat.needsTag] at hnt

/-- `evalPatSpec` is independent of `pay` when `p.needsPayload = false`. -/
theorem evalPatSpec_indep_pay {p : Pat} (hnp : p.needsPayload = false) (t : TagId) (p1 p2 : UInt64) :
    evalPatSpec t p1 p = evalPatSpec t p2 p := by
  induction p with
  | wild | tagEq _ | tagRange _ _ => rfl
  | patOr q1 q2 ih1 ih2 =>
    simp only [Pat.needsPayload, Bool.or_eq_false_iff] at hnp
    simp [evalPatSpec, ih1 hnp.1, ih2 hnp.2]
  | intExact _ | intRangeIncl _ _ | intRangeHalfOpen _ _
  | sintRangeIncl _ _ | tagAndRange _ _ _ =>
    simp [Pat.needsPayload] at hnp

/-- `Guard.eval` is independent of `pay` when `g.needsPayload = false`. -/
theorem Guard.eval_indep_pay {g : Guard} (hnp : g.needsPayload = false) (h : Heap) (p1 p2 : UInt64) :
    g.eval h p1 = g.eval h p2 := by
  cases g with
  | alwaysTrue | alwaysFalse | heapTagEq _ _
  | writePayAndRet _ _ _ | writeTagAndRet _ _ _ => rfl
  | payloadEven | payloadGe _ => simp [Guard.needsPayload] at hnp

/-- `evalArmsHoisted` agrees identically with `evalArmsSpec` on `(armId, finalHeap)`. -/
theorem evalArmsHoisted_eq_spec (t : TagId) (pay : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap)
    (hwf : ∀ a ∈ arms, a.wf) :
    let r := evalArmsHoisted t pay defArm arms h
    (r.1, r.2.1) = evalArmsSpec t pay defArm arms h := by
  induction arms generalizing h with
  | nil => rfl
  | cons arm rest ih =>
    have hwf_arm : arm.pat.wf := hwf arm (List.mem_cons_self ..)
    have hwf_rest : ∀ a ∈ rest, a.wf := fun a ha => hwf a (List.mem_cons_of_mem _ ha)
    unfold evalArmsHoisted evalArmsSpec
    dsimp only
    rw [evalPatHoisted_eq_spec t pay hwf_arm]
    cases evalPatSpec t pay arm.pat with
    | false =>
      exact ih h hwf_rest
    | true =>
      cases arm.guard with
      | none => rfl
      | some g =>
        dsimp only
        cases hok : (g.eval h pay).1 with
        | true => rfl
        | false =>
          exact ih (g.eval h pay).2.1 hwf_rest

/-- `evalArmsSpec` is independent of `t` when `armsNeedTag arms = false`. -/
theorem evalArmsSpec_indep_tag (t1 t2 : TagId) (pay : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap)
    (hnt : armsNeedTag arms = false) :
    evalArmsSpec t1 pay defArm arms h = evalArmsSpec t2 pay defArm arms h := by
  induction arms generalizing h with
  | nil => rfl
  | cons arm rest ih =>
    simp only [armsNeedTag, List.any_cons, Bool.or_eq_false_iff] at hnt
    unfold evalArmsSpec
    rw [evalPatSpec_indep_tag hnt.1 t1 t2 pay]
    cases evalPatSpec t2 pay arm.pat with
    | false => exact ih h hnt.2
    | true =>
      cases arm.guard with
      | none => rfl
      | some g =>
        dsimp only
        cases (g.eval h pay).1 with
        | true => rfl
        | false => exact ih (g.eval h pay).2.1 hnt.2

/-- `evalArmsSpec` is independent of `pay` when `armsNeedPayload arms = false`. -/
theorem evalArmsSpec_indep_pay (t : TagId) (p1 p2 : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap)
    (hnp : armsNeedPayload arms = false) :
    evalArmsSpec t p1 defArm arms h = evalArmsSpec t p2 defArm arms h := by
  induction arms generalizing h with
  | nil => rfl
  | cons arm rest ih =>
    simp only [armsNeedPayload, List.any_cons, Bool.or_eq_false_iff] at hnp
    rcases hnp with ⟨⟨hp, hg⟩, hrest⟩
    unfold evalArmsSpec
    rw [evalPatSpec_indep_pay hp t p1 p2]
    cases evalPatSpec t p2 arm.pat with
    | false => exact ih h hrest
    | true =>
      cases hguard : arm.guard with
      | none => rfl
      | some g =>
        rw [hguard] at hg
        dsimp only
        rw [Guard.eval_indep_pay hg h p1 p2]
        cases (g.eval h p2).1 with
        | true => rfl
        | false => exact ih (g.eval h p2).2.1 hrest

/-- Guard disjointness preserves `s.readPair h`. -/
theorem readPair_preserved_by_guard {s : Scrutinee} {h : Heap} {g : Guard} {pay : UInt64}
    (hdisj : OptionGuard.disjointFromScrut s (some g)) :
    s.readPair (g.eval h pay).2.1 = s.readPair h := by
  cases s with
  | boxed addr =>
    simp only [OptionGuard.disjointFromScrut] at hdisj
    simp only [Scrutinee.readPair]
    rw [Guard.eval_preserves_scrut hdisj]
  | unboxed _ _ => rfl

/-- Naive arm-chain evaluation agrees identically with `evalArmsSpec` whenever
    all guards are disjoint from the scrutinee cell. -/
theorem evalArmsNaive_eq_spec {s : Scrutinee} {h : Heap} {t : TagId} {pay : UInt64}
    (hr : s.readPair h = some (t, pay)) (defArm : ArmId)
    (arms : List MatchArm)
    (hdisj : ∀ a ∈ arms, OptionGuard.disjointFromScrut s a.guard) :
    ∃ met, evalArmsNaive s defArm arms h =
      let res := evalArmsSpec t pay defArm arms h
      some (res.1, res.2, met) := by
  induction arms generalizing h with
  | nil =>
    exact ⟨ExecMetrics.zero, rfl⟩
  | cons arm rest ih =>
    have hdisj_arm := hdisj arm (List.mem_cons_self ..)
    have hdisj_rest : ∀ a ∈ rest, OptionGuard.disjointFromScrut s a.guard :=
      fun a ha => hdisj a (List.mem_cons_of_mem _ ha)
    have ⟨mp, hmp⟩ := evalPatNaive_eq_spec hr arm.pat
    unfold evalArmsNaive evalArmsSpec
    rw [hmp]
    cases evalPatSpec t pay arm.pat with
    | false =>
      rcases ih hr hdisj_rest with ⟨mr, hmr⟩
      rw [hmr]
      exact ⟨ExecMetrics.add mp mr, rfl⟩
    | true =>
      cases hg : arm.guard with
      | none =>
        exact ⟨mp, rfl⟩
      | some g =>
        rw [hg] at hdisj_arm
        have ⟨mpay, hmpay⟩ := loadScrutPay_of_readPair hr
        rw [hmpay]
        dsimp only
        cases hok : (g.eval h pay).1 with
        | true =>
          exact ⟨_, rfl⟩
        | false =>
          have hr' : s.readPair (g.eval h pay).2.1 = some (t, pay) := by
            rw [readPair_preserved_by_guard hdisj_arm, hr]
          rcases ih hr' hdisj_rest with ⟨mr, hmr⟩
          rw [hmr]
          exact ⟨_, rfl⟩

/-- **Master Optimized-to-Spec Equivalence Theorem**:
    For any valid scrutinee and well-formed `MatchExpr`, `evalMatchOpt` succeeds
    and returns the EXACT same `(armId, finalHeap)` as `evalMatchSpec`, with
    `metrics.tagLoads ≤ 1`. -/
theorem evalMatchOpt_eq_spec {m : MatchExpr} {s : Scrutinee} {h : Heap}
    {t : TagId} {pay : UInt64}
    (hr : s.readPair h = some (t, pay))
    (hwf : m.wf) :
    ∃ met, (evalMatchOpt m s h =
      let res := evalArmsSpec t pay m.defaultArm m.arms h
      some (res.1, res.2, met)) ∧ met.tagLoads ≤ 1 := by
  have ⟨mt, hmt⟩ := loadScrutTag_of_readPair hr
  have ⟨mp, hmp⟩ := loadScrutPay_of_readPair hr
  unfold evalMatchOpt
  by_cases hnt : armsNeedTag m.arms = true
  · by_cases hnp : armsNeedPayload m.arms = true
    · simp only [hnt, ↓reduceIte, hmt, hnp, hmp]
      have hspec := evalArmsHoisted_eq_spec t pay m.defaultArm m.arms h hwf
      dsimp only at hspec
      have htl_mt := loadScrutTag_le_one hmt
      have htl_mp := loadScrutPay_tagLoads_zero hmp
      have htl_a := evalArmsHoisted_tagLoads_zero t pay m.defaultArm m.arms h
      refine ⟨ExecMetrics.add (ExecMetrics.add mt mp) (evalArmsHoisted t pay m.defaultArm m.arms h).2.2, ?_, ?_⟩
      · have h1 : (evalArmsHoisted t pay m.defaultArm m.arms h).1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).1 := congrArg Prod.fst hspec
        have h2 : (evalArmsHoisted t pay m.defaultArm m.arms h).2.1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).2 := congrArg Prod.snd hspec
        simp [h1, h2]
      · simp [ExecMetrics.tagLoads_add, htl_mp, htl_a]
        exact htl_mt
    · have hnpf : armsNeedPayload m.arms = false := Bool.eq_false_iff.mpr hnp
      simp only [hnt, ↓reduceIte, hmt, hnpf, Bool.false_eq_true]
      have hspec := evalArmsHoisted_eq_spec t 0 m.defaultArm m.arms h hwf
      dsimp only at hspec
      rw [evalArmsSpec_indep_pay t 0 pay m.defaultArm m.arms h hnpf] at hspec
      have htl_mt := loadScrutTag_le_one hmt
      have htl_a := evalArmsHoisted_tagLoads_zero t 0 m.defaultArm m.arms h
      refine ⟨ExecMetrics.add (ExecMetrics.add mt ExecMetrics.zero) (evalArmsHoisted t 0 m.defaultArm m.arms h).2.2, ?_, ?_⟩
      · have h1 : (evalArmsHoisted t 0 m.defaultArm m.arms h).1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).1 := congrArg Prod.fst hspec
        have h2 : (evalArmsHoisted t 0 m.defaultArm m.arms h).2.1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).2 := congrArg Prod.snd hspec
        simp [h1, h2]
      · simp [ExecMetrics.tagLoads_add, ExecMetrics.zero, htl_a]
        exact htl_mt
  · have hntf : armsNeedTag m.arms = false := Bool.eq_false_iff.mpr hnt
    by_cases hnp : armsNeedPayload m.arms = true
    · simp only [hntf, Bool.false_eq_true, ↓reduceIte, hnp, hmp]
      have hspec := evalArmsHoisted_eq_spec 0 pay m.defaultArm m.arms h hwf
      dsimp only at hspec
      rw [evalArmsSpec_indep_tag 0 t pay m.defaultArm m.arms h hntf] at hspec
      have htl_mp := loadScrutPay_tagLoads_zero hmp
      have htl_a := evalArmsHoisted_tagLoads_zero 0 pay m.defaultArm m.arms h
      refine ⟨ExecMetrics.add (ExecMetrics.add ExecMetrics.zero mp) (evalArmsHoisted 0 pay m.defaultArm m.arms h).2.2, ?_, ?_⟩
      · have h1 : (evalArmsHoisted 0 pay m.defaultArm m.arms h).1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).1 := congrArg Prod.fst hspec
        have h2 : (evalArmsHoisted 0 pay m.defaultArm m.arms h).2.1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).2 := congrArg Prod.snd hspec
        simp [h1, h2]
      · simp [ExecMetrics.tagLoads_add, ExecMetrics.zero, htl_mp, htl_a]
    · have hnpf : armsNeedPayload m.arms = false := Bool.eq_false_iff.mpr hnp
      simp only [hntf, Bool.false_eq_true, ↓reduceIte, hnpf]
      have hspec := evalArmsHoisted_eq_spec 0 0 m.defaultArm m.arms h hwf
      dsimp only at hspec
      rw [evalArmsSpec_indep_tag 0 t 0 m.defaultArm m.arms h hntf,
          evalArmsSpec_indep_pay t 0 pay m.defaultArm m.arms h hnpf] at hspec
      have htl_a := evalArmsHoisted_tagLoads_zero 0 0 m.defaultArm m.arms h
      refine ⟨ExecMetrics.add (ExecMetrics.add ExecMetrics.zero ExecMetrics.zero) (evalArmsHoisted 0 0 m.defaultArm m.arms h).2.2, ?_, ?_⟩
      · have h1 : (evalArmsHoisted 0 0 m.defaultArm m.arms h).1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).1 := congrArg Prod.fst hspec
        have h2 : (evalArmsHoisted 0 0 m.defaultArm m.arms h).2.1 =
            (evalArmsSpec t pay m.defaultArm m.arms h).2 := congrArg Prod.snd hspec
        simp [h1, h2]
      · simp [ExecMetrics.tagLoads_add, ExecMetrics.zero, htl_a]

/-- **Master Single-Tag-Load & Unsigned-Range Soundness Theorem (`evalMatchOpt` ≡ `evalMatchNaive`)**:
    For ANY well-formed `MatchExpr`, valid scrutinee `s` in heap `h`, and
    scrutinee-disjoint guards, the optimized single-tag-load + unsigned-range evaluator
    returns the EXACT SAME winning arm and EXACT SAME final heap as the naive
    per-arm tag-reloading & two-compare evaluator — while guaranteeing `metOpt.tagLoads ≤ 1`! -/
theorem evalMatchOpt_sound_vs_naive {m : MatchExpr} {s : Scrutinee} {h : Heap}
    (hv : s.valid h) (hwf : m.wf) (hdisj : m.allGuardsDisjoint s) :
    ∃ aid hf metOpt metNaive,
      evalMatchOpt m s h = some (aid, hf, metOpt) ∧
      evalMatchNaive m s h = some (aid, hf, metNaive) ∧
      metOpt.tagLoads ≤ 1 := by
  rcases Scrutinee.readPair_isSome_of_valid hv with ⟨t, pay, hr⟩
  rcases evalMatchOpt_eq_spec hr hwf with ⟨metOpt, hopt, hle1⟩
  rcases evalArmsNaive_eq_spec hr m.defaultArm m.arms hdisj with ⟨metNaive, hnaive⟩
  let res := evalArmsSpec t pay m.defaultArm m.arms h
  exact ⟨res.1, res.2, metOpt, metNaive, hopt, hnaive, hle1⟩


/-! ============================================================================
    Part 5: Low-Level Match IR (`MatchIR`) Compilation, Register-File Execution,
            and Single-Load / Single-Compare Simulation Soundness
    ============================================================================ -/

/-- Dedicated SSA register slots for compiled match lowering:
    - `rTag = 0`: hoisted scrutinee tag register
    - `rPay = 1`: hoisted scrutinee payload register
    - `rTmp = 2`: scratch arithmetic register (`x - lo`)
    - `rPred = 3`: current pattern predicate result (`0` or `1`)
    - `rSub1 = 4`, `rSub2 = 5`: sub-predicate registers for `patOr` / compound checks. -/
abbrev rTag  : Nat := 0
abbrev rPay  : Nat := 1
abbrev rTmp  : Nat := 2
abbrev rPred : Nat := 3

/-- Register file mapping SSA virtual registers to 64-bit machine words. -/
abbrev RegFile := VReg → UInt64

/-- Functional register update. -/
def RegFile.write (rf : RegFile) (r : VReg) (v : UInt64) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem RegFile.write_eq (rf : RegFile) (r : VReg) (v : UInt64) :
    (rf.write r v) r = v := by
  simp [RegFile.write]

theorem RegFile.write_ne (rf : RegFile) {r r' : Nat} (hne : r' ≠ r) (v : UInt64) :
    (rf.write r v) r' = rf r' := by
  simp [RegFile.write, hne]

/-- Low-level SSA IR instructions emitted by match lowering. -/
inductive IRInst where
  | loadTag   (dst : VReg)
  | loadPay   (dst : VReg)
  | constImm  (dst : VReg) (imm : UInt64)
  | subImm    (dst src : VReg) (imm : UInt64)
  | cmpEqImm  (dst src : VReg) (imm : UInt64)
  | cmpLeUImm (dst src : VReg) (imm : UInt64)
  | cmpLtUImm (dst src : VReg) (imm : UInt64)
  | andBool   (dst a b : VReg)
  | orBool    (dst a b : VReg)
  deriving DecidableEq, Repr

/-- Compiled arm in `MatchIR`: a straight-line predicate block computing `rPred`,
    an optional guard, and target `armId`. -/
structure IRArm where
  testCode : List IRInst
  guard    : Option Guard
  armId    : ArmId
  deriving DecidableEq, Repr

/-- Complete compiled `MatchIR` program:
    a single hoisted prologue (`prologue`), followed by per-arm test blocks
    that NEVER emit `IRInst.loadTag`! -/
structure CompiledMatchIR where
  prologue   : List IRInst
  arms       : List IRArm
  defaultArm : ArmId
  deriving DecidableEq, Repr

/-- Static count of `loadTag` instructions in an instruction list. -/
def countIRTagLoads (code : List IRInst) : Nat :=
  code.foldl (fun acc inst => match inst with | .loadTag _ => acc + 1 | _ => acc) 0

/-- Total static `loadTag` count across an entire `CompiledMatchIR` (prologue + all arms). -/
def CompiledMatchIR.totalTagLoads (cm : CompiledMatchIR) : Nat :=
  countIRTagLoads cm.prologue +
    cm.arms.foldl (fun acc a => acc + countIRTagLoads a.testCode) 0

theorem countIRTagLoads_append (c1 c2 : List IRInst) :
    countIRTagLoads (c1 ++ c2) = countIRTagLoads c1 + countIRTagLoads c2 := by
  unfold countIRTagLoads
  rw [List.foldl_append]
  suffices ∀ init,
      List.foldl (fun acc inst => match inst with | .loadTag _ => acc + 1 | _ => acc) init c2 =
      init + List.foldl (fun acc inst => match inst with | .loadTag _ => acc + 1 | _ => acc) 0 c2 by
    exact this _
  induction c2 with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    cases x <;> simp only [List.foldl_cons]
    · rw [ih (init + 1), ih 1]; omega
    all_goals exact ih init

/-- Convert a `Bool` to a canonical 0/1 `UInt64`. -/
def boolToU64 (b : Bool) : UInt64 := if b then 1 else 0

/-- Compile a `Pat` into straight-line `IRInst` computing the boolean result into `dst`
    using scratch registers `≥ nextReg` (with `rTag = 0`, `rPay = 1` read-only).
    Notice: ZERO `loadTag` and ZERO `loadPay` instructions are emitted! -/
def compilePatIR (dst nextReg : VReg) : Pat → List IRInst
  | .wild => [.constImm dst 1]
  | .tagEq t0 => [.cmpEqImm dst rTag t0]
  | .tagRange lo hi =>
    [.subImm nextReg rTag lo, .cmpLeUImm dst nextReg (hi - lo)]
  | .intExact k =>
    let rT := nextReg
    let rP := nextReg + 1
    [.cmpEqImm rT rTag tagInt, .cmpEqImm rP rPay k, .andBool dst rT rP]
  | .intRangeIncl lo hi =>
    let rT := nextReg
    let rSub := nextReg + 1
    let rRng := nextReg + 2
    [.cmpEqImm rT rTag tagInt,
     .subImm rSub rPay lo,
     .cmpLeUImm rRng rSub (hi - lo),
     .andBool dst rT rRng]
  | .intRangeHalfOpen lo hi =>
    let rT := nextReg
    let rSub := nextReg + 1
    let rRng := nextReg + 2
    [.cmpEqImm rT rTag tagInt,
     .subImm rSub rPay lo,
     .cmpLtUImm rRng rSub (hi - lo),
     .andBool dst rT rRng]
  | .sintRangeIncl lo hi =>
    let rT := nextReg
    let rSub := nextReg + 1
    let rRng := nextReg + 2
    [.cmpEqImm rT rTag tagInt,
     .subImm rSub rPay lo,
     .cmpLeUImm rRng rSub (hi - lo),
     .andBool dst rT rRng]
  | .tagAndRange t0 lo hi =>
    let rT := nextReg
    let rSub := nextReg + 1
    let rRng := nextReg + 2
    [.cmpEqImm rT rTag t0,
     .subImm rSub rPay lo,
     .cmpLeUImm rRng rSub (hi - lo),
     .andBool dst rT rRng]
  | .patOr p1 p2 =>
    let r1 := nextReg
    let r2 := nextReg + 1
    compilePatIR r1 (nextReg + 2) p1 ++
    compilePatIR r2 (nextReg + 2) p2 ++
    [.orBool dst r1 r2]

/-- Static guarantee: `compilePatIR` NEVER emits any `loadTag` instruction! -/
theorem compilePatIR_zero_tagLoads (dst nextReg : VReg) (p : Pat) :
    countIRTagLoads (compilePatIR dst nextReg p) = 0 := by
  induction p generalizing dst nextReg with
  | wild | tagEq _ | tagRange _ _ | intExact _
  | intRangeIncl _ _ | intRangeHalfOpen _ _ | sintRangeIncl _ _
  | tagAndRange _ _ _ => rfl
  | patOr p1 p2 ih1 ih2 =>
    unfold compilePatIR
    rw [countIRTagLoads_append, countIRTagLoads_append, ih1, ih2]
    rfl

/-- Compile an entire `MatchExpr` into `CompiledMatchIR` with AT MOST ONE hoisted `loadTag`
    in the prologue and ZERO `loadTag` instructions in any arm! -/
def compileMatchIR (m : MatchExpr) : CompiledMatchIR :=
  let pTag := if armsNeedTag m.arms then [.loadTag rTag] else []
  let pPay := if armsNeedPayload m.arms then [.loadPay rPay] else []
  { prologue   := pTag ++ pPay
    arms       := m.arms.map (fun a =>
      { testCode := compilePatIR rPred 4 a.pat
        guard    := a.guard
        armId    := a.armId })
    defaultArm := m.defaultArm }

/-- **Static Zero-Trust IR Guarantee**:
    For ANY `MatchExpr`, the compiled `MatchIR` contains AT MOST ONE `loadTag` instruction
    across the entire program (prologue + all arms)! -/
theorem compileMatchIR_totalTagLoads_le_one (m : MatchExpr) :
    (compileMatchIR m).totalTagLoads ≤ 1 := by
  unfold CompiledMatchIR.totalTagLoads compileMatchIR
  dsimp only
  have hpro : countIRTagLoads
      ((if armsNeedTag m.arms then [IRInst.loadTag rTag] else []) ++
       (if armsNeedPayload m.arms then [IRInst.loadPay rPay] else [])) ≤ 1 := by
    rw [countIRTagLoads_append]
    cases armsNeedTag m.arms <;> cases armsNeedPayload m.arms <;> decide
  have harms : ∀ (xs : List MatchArm) (init : Nat),
      List.foldl (fun acc (a : IRArm) => acc + countIRTagLoads a.testCode) init
        (xs.map (fun a => { testCode := compilePatIR rPred 4 a.pat, guard := a.guard, armId := a.armId })) =
      init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons a rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, compilePatIR_zero_tagLoads, Nat.add_zero]
      exact ih init
  rw [harms m.arms 0]
  omega

/-- Execute a single `IRInst` on `(rf, s, h, met)`. -/
def execIRInst (s : Scrutinee) (h : Heap) (rf : RegFile) (met : ExecMetrics) :
    IRInst → Option (RegFile × ExecMetrics)
  | .loadTag dst =>
    match loadScrutTag s h with
    | none => none
    | some (t, mt) => some (rf.write dst t, ExecMetrics.add met mt)
  | .loadPay dst =>
    match loadScrutPay s h with
    | none => none
    | some (p, mp) => some (rf.write dst p, ExecMetrics.add met mp)
  | .constImm dst imm =>
    some (rf.write dst imm, met)
  | .subImm dst src imm =>
    some (rf.write dst (rf src - imm), ExecMetrics.add met { subs := 1 })
  | .cmpEqImm dst src imm =>
    some (rf.write dst (boolToU64 (decide (rf src = imm))), ExecMetrics.add met ExecMetrics.oneCmp)
  | .cmpLeUImm dst src imm =>
    some (rf.write dst (boolToU64 (decide (rf src ≤ imm))), ExecMetrics.add met ExecMetrics.oneCmp)
  | .cmpLtUImm dst src imm =>
    some (rf.write dst (boolToU64 (decide (rf src < imm))), ExecMetrics.add met ExecMetrics.oneCmp)
  | .andBool dst a b =>
    some (rf.write dst (boolToU64 (decide (rf a ≠ 0) && decide (rf b ≠ 0))), met)
  | .orBool dst a b =>
    some (rf.write dst (boolToU64 (decide (rf a ≠ 0) || decide (rf b ≠ 0))), met)

/-- Execute a list of `IRInst` sequentially. -/
def execIRCode (s : Scrutinee) (h : Heap) :
    List IRInst → RegFile → ExecMetrics → Option (RegFile × ExecMetrics)
  | [], rf, met => some (rf, met)
  | inst :: rest, rf, met =>
    match execIRInst s h rf met inst with
    | none => none
    | some (rf', met') => execIRCode s h rest rf' met'

theorem execIRCode_append (s : Scrutinee) (h : Heap) (c1 c2 : List IRInst)
    (rf : RegFile) (met : ExecMetrics) :
    execIRCode s h (c1 ++ c2) rf met =
      match execIRCode s h c1 rf met with
      | none => none
      | some (rf', met') => execIRCode s h c2 rf' met' := by
  induction c1 generalizing rf met with
  | nil => rfl
  | cons inst rest ih =>
    simp only [List.cons_append, execIRCode]
    cases execIRInst s h rf met inst with
    | none => rfl
    | some p => exact ih p.1 p.2

/-- Execute compiled IR arms in order using the hoisted `rf`. -/
def execIRArms (s : Scrutinee) (defArm : ArmId) :
    List IRArm → RegFile → Heap → ExecMetrics → Option (ArmId × Heap × ExecMetrics)
  | [], _, h, met => some (defArm, h, met)
  | arm :: rest, rf, h, met =>
    match execIRCode s h arm.testCode rf met with
    | none => none
    | some (rf', met') =>
      if rf' rPred ≠ 0 then
        match arm.guard with
        | none => some (arm.armId, h, met')
        | some g =>
          let (ok, h', mg) := g.eval h (rf' rPay)
          let met'' := ExecMetrics.add met' mg
          if ok then some (arm.armId, h', met'')
          else execIRArms s defArm rest rf' h' met''
      else
        execIRArms s defArm rest rf' h met'

/-- Top-level `CompiledMatchIR` execution starting from a zeroed register file. -/
def evalCompiledMatchIR (cm : CompiledMatchIR) (s : Scrutinee) (h : Heap) :
    Option (ArmId × Heap × ExecMetrics) :=
  match execIRCode s h cm.prologue (fun _ => 0) ExecMetrics.zero with
  | none => none
  | some (rf0, met0) => execIRArms s cm.defaultArm cm.arms rf0 h met0

/-- Helper: `boolToU64 b ≠ 0 ↔ b = true`. -/
theorem boolToU64_ne_zero_iff (b : Bool) : boolToU64 b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- **Compiled Pattern IR Correctness Lemma**:
    Executing `compilePatIR dst nextReg p` (with `2 ≤ dst`, `dst < nextReg`)
    always succeeds, writes `boolToU64 (evalPatSpec (rf rTag) (rf rPay) p)` into `dst`,
    preserves ALL registers `< nextReg` except `dst` (in particular `rTag = 0` and `rPay = 1`),
    and incurs ZERO tag loads! -/
theorem execIRCode_compilePatIR (s : Scrutinee) (h : Heap) (p : Pat) (hwf : p.wf)
    (dst nextReg : Nat) (hdst : 2 ≤ dst) (hnext : dst < nextReg)
    (rf : RegFile) (met : ExecMetrics) :
    ∃ rf' met',
      execIRCode s h (compilePatIR dst nextReg p) rf met = some (rf', met') ∧
      rf' dst = boolToU64 (evalPatSpec (rf rTag) (rf rPay) p) ∧
      (∀ r : Nat, r < nextReg → r ≠ dst → rf' r = rf r) ∧
      met'.tagLoads = met.tagLoads := by
  induction p generalizing dst nextReg rf met with
  | wild =>
    refine ⟨rf.write dst 1, met, rfl, RegFile.write_eq rf dst 1, ?_, rfl⟩
    intro r _ hne
    exact RegFile.write_ne rf hne 1
  | tagEq t0 =>
    refine ⟨rf.write dst (boolToU64 (decide (rf rTag = t0))), ExecMetrics.add met ExecMetrics.oneCmp,
      rfl, RegFile.write_eq _ _ _, ?_, rfl⟩
    intro r _ hne
    exact RegFile.write_ne rf hne _
  | tagRange lo hi =>
    simp only [Pat.wf] at hwf
    refine ⟨(rf.write nextReg (rf rTag - lo)).write dst
              (boolToU64 (decide ((rf.write nextReg (rf rTag - lo)) nextReg ≤ hi - lo))),
            ExecMetrics.add (ExecMetrics.add met { subs := 1 }) ExecMetrics.oneCmp,
            rfl, ?_, ?_, rfl⟩
    · rw [RegFile.write_eq, RegFile.write_eq]
      have heq := fastRangeInclU64_eq_naive (rf rTag) lo hi hwf
      unfold fastRangeInclU64 naiveRangeInclU64 at heq
      simp only [evalPatSpec, ← heq]
    · intro r hr hne
      rw [RegFile.write_ne _ hne, RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
  | intExact k =>
    let rf1 := rf.write nextReg (boolToU64 (decide (rf rTag = tagInt)))
    let rf2 := rf1.write (nextReg + 1) (boolToU64 (decide (rf1 rPay = k)))
    let rf3 := rf2.write dst (boolToU64 (decide (rf2 nextReg ≠ 0) && decide (rf2 (nextReg + 1) ≠ 0)))
    refine ⟨rf3, ExecMetrics.add (ExecMetrics.add met ExecMetrics.oneCmp) ExecMetrics.oneCmp,
      rfl, ?_, ?_, rfl⟩
    · have h1 : rf1 rPay = rf rPay := RegFile.write_ne rf (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) _
      have h2 : rf2 nextReg = boolToU64 (decide (rf rTag = tagInt)) := by
        dsimp only [rf2, rf1]; rw [RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_eq]
      have h3 : rf2 (nextReg + 1) = boolToU64 (decide (rf rPay = k)) := by
        dsimp only [rf2]; rw [RegFile.write_eq, h1]
      dsimp only [rf3]
      rw [RegFile.write_eq, h2, h3]
      congr 1
      cases hEqT : decide (rf rTag = tagInt) <;> cases hEqP : decide (rf rPay = k) <;>
        simp [evalPatSpec, boolToU64, hEqT, hEqP]
    · intro r hr hne
      dsimp only [rf3, rf2, rf1]
      rw [RegFile.write_ne _ hne, RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
  | intRangeIncl lo hi =>
    simp only [Pat.wf] at hwf
    let rf1 := rf.write nextReg (boolToU64 (decide (rf rTag = tagInt)))
    let rf2 := rf1.write (nextReg + 1) (rf1 rPay - lo)
    let rf3 := rf2.write (nextReg + 2) (boolToU64 (decide (rf2 (nextReg + 1) ≤ hi - lo)))
    let rf4 := rf3.write dst (boolToU64 (decide (rf3 nextReg ≠ 0) && decide (rf3 (nextReg + 2) ≠ 0)))
    refine ⟨rf4,
      ExecMetrics.add (ExecMetrics.add (ExecMetrics.add met ExecMetrics.oneCmp) { subs := 1 }) ExecMetrics.oneCmp,
      rfl, ?_, ?_, rfl⟩
    · have hpay : rf1 rPay = rf rPay := RegFile.write_ne rf (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) _
      have hsub : rf2 (nextReg + 1) = rf rPay - lo := by
        dsimp only [rf2]; rw [RegFile.write_eq, hpay]
      have ht : rf3 nextReg = boolToU64 (decide (rf rTag = tagInt)) := by
        dsimp only [rf3, rf2, rf1]
        rw [RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_eq]
      have hrng : rf3 (nextReg + 2) = boolToU64 (decide (rf rPay - lo ≤ hi - lo)) := by
        dsimp only [rf3]; rw [RegFile.write_eq, hsub]
      dsimp only [rf4]
      rw [RegFile.write_eq, ht, hrng]
      have heq := fastRangeInclU64_eq_naive (rf rPay) lo hi hwf
      unfold fastRangeInclU64 naiveRangeInclU64 at heq
      rw [heq]
      congr 1
      cases hT : decide (rf rTag = tagInt) <;>
        cases hR : (decide (lo ≤ rf rPay) && decide (rf rPay ≤ hi)) <;>
        simp [evalPatSpec, boolToU64, hT, hR]
    · intro r hr hne
      dsimp only [rf4, rf3, rf2, rf1]
      rw [RegFile.write_ne _ hne, RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega),
          RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
  | intRangeHalfOpen lo hi =>
    simp only [Pat.wf] at hwf
    let rf1 := rf.write nextReg (boolToU64 (decide (rf rTag = tagInt)))
    let rf2 := rf1.write (nextReg + 1) (rf1 rPay - lo)
    let rf3 := rf2.write (nextReg + 2) (boolToU64 (decide (rf2 (nextReg + 1) < hi - lo)))
    let rf4 := rf3.write dst (boolToU64 (decide (rf3 nextReg ≠ 0) && decide (rf3 (nextReg + 2) ≠ 0)))
    refine ⟨rf4,
      ExecMetrics.add (ExecMetrics.add (ExecMetrics.add met ExecMetrics.oneCmp) { subs := 1 }) ExecMetrics.oneCmp,
      rfl, ?_, ?_, rfl⟩
    · have hpay : rf1 rPay = rf rPay := RegFile.write_ne rf (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) _
      have hsub : rf2 (nextReg + 1) = rf rPay - lo := by
        dsimp only [rf2]; rw [RegFile.write_eq, hpay]
      have ht : rf3 nextReg = boolToU64 (decide (rf rTag = tagInt)) := by
        dsimp only [rf3, rf2, rf1]
        rw [RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_eq]
      have hrng : rf3 (nextReg + 2) = boolToU64 (decide (rf rPay - lo < hi - lo)) := by
        dsimp only [rf3]; rw [RegFile.write_eq, hsub]
      dsimp only [rf4]
      rw [RegFile.write_eq, ht, hrng]
      have heq := fastRangeHalfOpenU64_eq_naive (rf rPay) lo hi hwf
      unfold fastRangeHalfOpenU64 naiveRangeHalfOpenU64 at heq
      rw [heq]
      congr 1
      cases hT : decide (rf rTag = tagInt) <;>
        cases hR : (decide (lo ≤ rf rPay) && decide (rf rPay < hi)) <;>
        simp [evalPatSpec, boolToU64, hT, hR]
    · intro r hr hne
      dsimp only [rf4, rf3, rf2, rf1]
      rw [RegFile.write_ne _ hne, RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega),
          RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
  | sintRangeIncl lo hi =>
    simp only [Pat.wf] at hwf
    let rf1 := rf.write nextReg (boolToU64 (decide (rf rTag = tagInt)))
    let rf2 := rf1.write (nextReg + 1) (rf1 rPay - lo)
    let rf3 := rf2.write (nextReg + 2) (boolToU64 (decide (rf2 (nextReg + 1) ≤ hi - lo)))
    let rf4 := rf3.write dst (boolToU64 (decide (rf3 nextReg ≠ 0) && decide (rf3 (nextReg + 2) ≠ 0)))
    refine ⟨rf4,
      ExecMetrics.add (ExecMetrics.add (ExecMetrics.add met ExecMetrics.oneCmp) { subs := 1 }) ExecMetrics.oneCmp,
      rfl, ?_, ?_, rfl⟩
    · have hpay : rf1 rPay = rf rPay := RegFile.write_ne rf (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) _
      have hsub : rf2 (nextReg + 1) = rf rPay - lo := by
        dsimp only [rf2]; rw [RegFile.write_eq, hpay]
      have ht : rf3 nextReg = boolToU64 (decide (rf rTag = tagInt)) := by
        dsimp only [rf3, rf2, rf1]
        rw [RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_eq]
      have hrng : rf3 (nextReg + 2) = boolToU64 (decide (rf rPay - lo ≤ hi - lo)) := by
        dsimp only [rf3]; rw [RegFile.write_eq, hsub]
      dsimp only [rf4]
      rw [RegFile.write_eq, ht, hrng]
      have heq := fastRangeSignedInclU64_eq_naive (rf rPay) lo hi hwf
      unfold fastRangeSignedInclU64 naiveRangeSignedInclU64 at heq
      rw [heq]
      congr 1
      cases hT : decide (rf rTag = tagInt) <;>
        cases hR : (decide (toSigned64 lo ≤ toSigned64 (rf rPay)) &&
                    decide (toSigned64 (rf rPay) ≤ toSigned64 hi)) <;>
        simp [evalPatSpec, boolToU64, hT, hR]
    · intro r hr hne
      dsimp only [rf4, rf3, rf2, rf1]
      rw [RegFile.write_ne _ hne, RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega),
          RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
  | tagAndRange t0 lo hi =>
    simp only [Pat.wf] at hwf
    let rf1 := rf.write nextReg (boolToU64 (decide (rf rTag = t0)))
    let rf2 := rf1.write (nextReg + 1) (rf1 rPay - lo)
    let rf3 := rf2.write (nextReg + 2) (boolToU64 (decide (rf2 (nextReg + 1) ≤ hi - lo)))
    let rf4 := rf3.write dst (boolToU64 (decide (rf3 nextReg ≠ 0) && decide (rf3 (nextReg + 2) ≠ 0)))
    refine ⟨rf4,
      ExecMetrics.add (ExecMetrics.add (ExecMetrics.add met ExecMetrics.oneCmp) { subs := 1 }) ExecMetrics.oneCmp,
      rfl, ?_, ?_, rfl⟩
    · have hpay : rf1 rPay = rf rPay := RegFile.write_ne rf (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) _
      have hsub : rf2 (nextReg + 1) = rf rPay - lo := by
        dsimp only [rf2]; rw [RegFile.write_eq, hpay]
      have ht : rf3 nextReg = boolToU64 (decide (rf rTag = t0)) := by
        dsimp only [rf3, rf2, rf1]
        rw [RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_eq]
      have hrng : rf3 (nextReg + 2) = boolToU64 (decide (rf rPay - lo ≤ hi - lo)) := by
        dsimp only [rf3]; rw [RegFile.write_eq, hsub]
      dsimp only [rf4]
      rw [RegFile.write_eq, ht, hrng]
      have heq := fastRangeInclU64_eq_naive (rf rPay) lo hi hwf
      unfold fastRangeInclU64 naiveRangeInclU64 at heq
      rw [heq]
      congr 1
      cases hT : decide (rf rTag = t0) <;>
        cases hR : (decide (lo ≤ rf rPay) && decide (rf rPay ≤ hi)) <;>
        simp [evalPatSpec, boolToU64, hT, hR]
    · intro r hr hne
      dsimp only [rf4, rf3, rf2, rf1]
      rw [RegFile.write_ne _ hne, RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega),
          RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), RegFile.write_ne _ (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
  | patOr p1 p2 ih1 ih2 =>
    rcases hwf with ⟨hwf1, hwf2⟩
    rcases ih1 hwf1 nextReg (nextReg + 2) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) rf met with
      ⟨rf1, met1, hexec1, hres1, hpres1, htl1⟩
    rcases ih2 hwf2 (nextReg + 1) (nextReg + 2) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) rf1 met1 with
      ⟨rf2, met2, hexec2, hres2, hpres2, htl2⟩
    have ht1 : rf1 rTag = rf rTag := hpres1 rTag (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)
    have hp1 : rf1 rPay = rf rPay := hpres1 rPay (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)
    have hr1_pres : rf2 nextReg = rf1 nextReg := hpres2 nextReg (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)
    let rf3 := rf2.write dst (boolToU64 (decide (rf2 nextReg ≠ 0) || decide (rf2 (nextReg + 1) ≠ 0)))
    refine ⟨rf3, met2, ?_, ?_, ?_, ?_⟩
    · unfold compilePatIR
      rw [execIRCode_append, execIRCode_append, hexec1]
      dsimp only
      rw [hexec2]
      rfl
    · dsimp only [rf3]
      rw [RegFile.write_eq, hr1_pres, hres1, hres2, ht1, hp1]
      congr 1
      cases h1 : evalPatSpec (rf rTag) (rf rPay) p1 <;>
        cases h2 : evalPatSpec (rf rTag) (rf rPay) p2 <;>
        simp [evalPatSpec, boolToU64, h1, h2]
    · intro r hr hne
      dsimp only [rf3]
      rw [RegFile.write_ne _ hne]
      rw [hpres2 r (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega), hpres1 r (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)]
    · rw [htl2, htl1]

/-- Helper: executing compiled IR arms preserves `evalArmsSpec` and adds ZERO tag loads. -/
theorem execIRArms_compile_sound (s : Scrutinee) (defArm : ArmId) (arms : List MatchArm)
    (hwf : ∀ a ∈ arms, a.wf) (rf : RegFile) (h : Heap) (met : ExecMetrics) :
    ∃ met',
      execIRArms s defArm
        (arms.map (fun a => { testCode := compilePatIR rPred 4 a.pat, guard := a.guard, armId := a.armId }))
        rf h met =
      (let res := evalArmsSpec (rf rTag) (rf rPay) defArm arms h
       some (res.1, res.2, met')) ∧
      met'.tagLoads = met.tagLoads := by
  induction arms generalizing rf h met with
  | nil =>
    exact ⟨met, rfl, rfl⟩
  | cons arm rest ih =>
    have hwf_arm : arm.pat.wf := hwf arm (List.mem_cons_self ..)
    have hwf_rest : ∀ a ∈ rest, a.wf := fun a ha => hwf a (List.mem_cons_of_mem _ ha)
    rcases execIRCode_compilePatIR s h arm.pat hwf_arm rPred 4 (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) rf met with
      ⟨rf', met', hexec, hres, hpres, htl⟩
    have ht_eq : rf' rTag = rf rTag := hpres rTag (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)
    have hp_eq : rf' rPay = rf rPay := hpres rPay (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega) (by (try unfold rTag); (try unfold rPay); (try unfold rPred); omega)
    simp only [List.map_cons, execIRArms, hexec, hres, evalArmsSpec]
    cases hb : evalPatSpec (rf rTag) (rf rPay) arm.pat with
    | false =>
      simp only [boolToU64, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      rcases ih hwf_rest rf' h met' with ⟨met'', hrec, htl''⟩
      rw [ht_eq, hp_eq] at hrec
      exact ⟨met'', hrec, by rw [htl'', htl]⟩
    | true =>
      simp only [boolToU64, ↓reduceIte, hp_eq]
      cases arm.guard with
      | none =>
        exact ⟨met', rfl, htl⟩
      | some g =>
        dsimp only
        cases hok : (g.eval h (rf rPay)).1 with
        | true =>
          exact ⟨ExecMetrics.add met' (g.eval h (rf rPay)).2.2, rfl, by
            simp [ExecMetrics.tagLoads_add, Guard.eval_tagLoads_zero, htl]⟩
        | false =>
          rcases ih hwf_rest rf' (g.eval h (rf rPay)).2.1
            (ExecMetrics.add met' (g.eval h (rf rPay)).2.2) with ⟨met'', hrec, htl''⟩
          rw [ht_eq, hp_eq] at hrec
          refine ⟨met'', hrec, ?_⟩
          rw [htl'', ExecMetrics.tagLoads_add, Guard.eval_tagLoads_zero, Nat.add_zero, htl]

/-- **Master Compiled `MatchIR` End-to-End Soundness Theorem**:
    For ANY well-formed `MatchExpr` and valid scrutinee `s`, compiling `m` via `compileMatchIR`
    and executing on the low-level SSA register machine:
    1. Yields the EXACT same `(armId, finalHeap)` as `evalMatchSpec`,
    2. Executes AT MOST ONE runtime tag load (`met.tagLoads ≤ 1`), AND
    3. Contains AT MOST ONE static `IRInst.loadTag` instruction in the entire compiled program! -/
theorem evalCompiledMatchIR_sound {m : MatchExpr} {s : Scrutinee} {h : Heap}
    {t : TagId} {pay : UInt64}
    (hr : s.readPair h = some (t, pay)) (hwf : m.wf) :
    ∃ met,
      evalCompiledMatchIR (compileMatchIR m) s h =
        (let res := evalArmsSpec t pay m.defaultArm m.arms h
         some (res.1, res.2, met)) ∧
      met.tagLoads ≤ 1 ∧
      (compileMatchIR m).totalTagLoads ≤ 1 := by
  have ⟨mt, hmt⟩ := loadScrutTag_of_readPair hr
  have ⟨mp, hmp⟩ := loadScrutPay_of_readPair hr
  suffices ∃ met,
      evalCompiledMatchIR (compileMatchIR m) s h =
        (let res := evalArmsSpec t pay m.defaultArm m.arms h
         some (res.1, res.2, met)) ∧
      met.tagLoads ≤ 1 by
    rcases this with ⟨met, h1, h2⟩
    exact ⟨met, h1, h2, compileMatchIR_totalTagLoads_le_one m⟩
  unfold evalCompiledMatchIR compileMatchIR
  dsimp only
  rw [execIRCode_append]
  by_cases hnt : armsNeedTag m.arms = true
  · by_cases hnp : armsNeedPayload m.arms = true
    · simp only [hnt, ↓reduceIte, hnp, execIRCode, execIRInst, hmt, hmp]
      let rf0 := RegFile.write (RegFile.write (fun _ => (0 : UInt64)) rTag t) rPay pay
      let met0 := ExecMetrics.add (ExecMetrics.add ExecMetrics.zero mt) mp
      rcases execIRArms_compile_sound s m.defaultArm m.arms hwf rf0 h met0 with ⟨met', hrec, htl'⟩
      have hrt : rf0 rTag = t := by
        dsimp only [rf0]; rw [RegFile.write_ne _ (by decide), RegFile.write_eq]
      have hrp : rf0 rPay = pay := by
        dsimp only [rf0]; rw [RegFile.write_eq]
      rw [hrt, hrp] at hrec
      refine ⟨met', hrec, ?_⟩
      rw [htl']
      have h1 := loadScrutTag_le_one hmt
      have h2 := loadScrutPay_tagLoads_zero hmp
      simp [met0, ExecMetrics.tagLoads_add, ExecMetrics.zero, h2]
      exact h1
    · have hnpf : armsNeedPayload m.arms = false := Bool.eq_false_iff.mpr hnp
      simp only [hnt, ↓reduceIte, hnpf, Bool.false_eq_true, execIRCode, execIRInst, hmt]
      let rf0 := RegFile.write (fun _ => (0 : UInt64)) rTag t
      let met0 := ExecMetrics.add ExecMetrics.zero mt
      rcases execIRArms_compile_sound s m.defaultArm m.arms hwf rf0 h met0 with ⟨met', hrec, htl'⟩
      have hrt : rf0 rTag = t := RegFile.write_eq _ _ _
      have hrp : rf0 rPay = 0 := RegFile.write_ne _ (by decide) _
      rw [hrt, hrp, evalArmsSpec_indep_pay t 0 pay m.defaultArm m.arms h hnpf] at hrec
      refine ⟨met', hrec, ?_⟩
      rw [htl']
      have h1 := loadScrutTag_le_one hmt
      simp [met0, ExecMetrics.tagLoads_add, ExecMetrics.zero]
      exact h1
  · have hntf : armsNeedTag m.arms = false := Bool.eq_false_iff.mpr hnt
    by_cases hnp : armsNeedPayload m.arms = true
    · simp only [hntf, Bool.false_eq_true, ↓reduceIte, hnp, execIRCode, execIRInst, hmp]
      let rf0 := RegFile.write (fun _ => (0 : UInt64)) rPay pay
      let met0 := ExecMetrics.add ExecMetrics.zero mp
      rcases execIRArms_compile_sound s m.defaultArm m.arms hwf rf0 h met0 with ⟨met', hrec, htl'⟩
      have hrt : rf0 rTag = 0 := RegFile.write_ne _ (by decide) _
      have hrp : rf0 rPay = pay := RegFile.write_eq _ _ _
      rw [hrt, hrp, evalArmsSpec_indep_tag 0 t pay m.defaultArm m.arms h hntf] at hrec
      refine ⟨met', hrec, ?_⟩
      rw [htl']
      have h2 := loadScrutPay_tagLoads_zero hmp
      simp [met0, ExecMetrics.tagLoads_add, ExecMetrics.zero, h2]
    · have hnpf : armsNeedPayload m.arms = false := Bool.eq_false_iff.mpr hnp
      simp only [hntf, Bool.false_eq_true, ↓reduceIte, hnpf, execIRCode]
      let rf0 : RegFile := fun _ => 0
      rcases execIRArms_compile_sound s m.defaultArm m.arms hwf rf0 h ExecMetrics.zero with ⟨met', hrec, htl'⟩
      change execIRArms s m.defaultArm _ rf0 h ExecMetrics.zero =
        (let res := evalArmsSpec 0 0 m.defaultArm m.arms h; some (res.1, res.2, met')) at hrec
      rw [evalArmsSpec_indep_tag 0 t 0 m.defaultArm m.arms h hntf,
          evalArmsSpec_indep_pay t 0 pay m.defaultArm m.arms h hnpf] at hrec
      refine ⟨met', hrec, ?_⟩
      rw [htl']; decide

/-! ============================================================================
    Part 6: x86-64 DOIT Branchless Machine Semantics (`MOV; SUB; CMP; SETBE/SETA`),
            Flag-Algebra Soundness, and End-to-End Machine Dispatch Equivalence
    ============================================================================ -/

/-- x86-64 64-bit general-purpose register identifier (`0..=15`). -/
abbrev X64Reg := Nat

/-- Architectural x86-64 condition flags relevant to unsigned & signed comparisons. -/
structure X64Flags where
  cf : Bool := false  -- Carry Flag (unsigned borrow: `a <u b`)
  zf : Bool := false  -- Zero Flag (`a == b`)
  sf : Bool := false  -- Sign Flag (MSB of `a - b`)
  of : Bool := false  -- Overflow Flag (signed subtraction overflow)
  deriving DecidableEq, Repr

/-- Exact x86-64 architectural flags set by `SUB a, b` or `CMP a, b`. -/
def x64SubFlags (a b : UInt64) : X64Flags :=
  let diff := a - b
  let sf' := decide (HALF64 ≤ diff.toNat)
  let aNeg := decide (HALF64 ≤ a.toNat)
  let bNeg := decide (HALF64 ≤ b.toNat)
  -- Signed overflow in `a - b` occurs iff `sign(a) ≠ sign(b)` and `sign(diff) ≠ sign(a)`.
  let of' := (aNeg != bNeg) && (sf' != aNeg)
  { cf := decide (a < b)
    zf := decide (a = b)
    sf := sf'
    of := of' }

/-- x86-64 condition codes (`BE` = below or equal, `A` = above, `E` = equal, `LE` = signed ≤). -/
inductive X64CC where
  | be  -- `CF = 1 ∨ ZF = 1` (unsigned `≤`)
  | a   -- `CF = 0 ∧ ZF = 0` (unsigned `>`)
  | b   -- `CF = 1` (unsigned `<`)
  | e   -- `ZF = 1` (equal)
  | le  -- `ZF = 1 ∨ (SF ≠ OF)` (signed `≤`, used for negative control!)
  deriving DecidableEq, Repr

/-- Evaluate an x86-64 condition code against `X64Flags`. -/
def X64CC.eval (cc : X64CC) (fl : X64Flags) : Bool :=
  match cc with
  | .be => fl.cf || fl.zf
  | .a  => !fl.cf && !fl.zf
  | .b  => fl.cf
  | .e  => fl.zf
  | .le => fl.zf || (fl.sf != fl.of)

/-- Architectural flag theorem: `BE` after `CMP a, b` holds iff `a ≤ b` (unsigned). -/
theorem x64_be_iff_le (a b : UInt64) :
    X64CC.be.eval (x64SubFlags a b) = true ↔ a ≤ b := by
  unfold X64CC.eval x64SubFlags
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  omega

/-- Architectural flag theorem: `A` after `CMP a, b` holds iff `b < a` (unsigned). -/
theorem x64_a_iff_gt (a b : UInt64) :
    X64CC.a.eval (x64SubFlags a b) = true ↔ b < a := by
  unfold X64CC.eval x64SubFlags
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  omega

/-- Architectural flag theorem: `B` after `CMP a, b` holds iff `a < b` (unsigned). -/
theorem x64_b_iff_lt (a b : UInt64) :
    X64CC.b.eval (x64SubFlags a b) = true ↔ a < b := by
  unfold X64CC.eval x64SubFlags
  simp only [decide_eq_true_eq]

/-- Architectural flag theorem: `E` after `CMP a, b` holds iff `a = b`. -/
theorem x64_e_iff_eq (a b : UInt64) :
    X64CC.e.eval (x64SubFlags a b) = true ↔ a = b := by
  unfold X64CC.eval x64SubFlags
  simp only [decide_eq_true_eq]

/-- x86-64 machine state for DOIT branchless range-check and tag-load verification. -/
structure X64State where
  regs         : X64Reg → UInt64
  flags        : X64Flags := {}
  mem          : Heap
  tagLoadCount : Nat := 0

/-- Subset of x86-64 instructions used by `x64_lower_range_check_u64`,
    `x64_lower_range_outside_u64`, and single-tag-load dispatch. -/
inductive X64Inst where
  | movRR       (dst src : X64Reg)
  | movLoadTag  (dst : X64Reg) (addr : Addr)
  | movLoadPay  (dst : X64Reg) (addr : Addr)
  | subRI       (dst : X64Reg) (imm : UInt64)
  | cmpRI       (src : X64Reg) (imm : UInt64)
  | setcc       (dst : X64Reg) (cc : X64CC)
  | movzx8      (dst src : X64Reg)
  deriving DecidableEq, Repr

/-- Update one x86-64 register. -/
def X64State.writeReg (st : X64State) (r : X64Reg) (v : UInt64) : X64State :=
  { st with regs := fun r' => if r' = r then v else st.regs r' }

/-- Single-step x86-64 operational semantics. -/
def stepX64 (st : X64State) : X64Inst → Option X64State
  | .movRR dst src =>
    some (st.writeReg dst (st.regs src))
  | .movLoadTag dst addr =>
    match st.mem.tagAt addr with
    | none => none
    | some t =>
      some { st.writeReg dst t with tagLoadCount := st.tagLoadCount + 1 }
  | .movLoadPay dst addr =>
    match st.mem.payloadAt addr with
    | none => none
    | some p => some (st.writeReg dst p)
  | .subRI dst imm =>
    let a := st.regs dst
    some { st.writeReg dst (a - imm) with flags := x64SubFlags a imm }
  | .cmpRI src imm =>
    some { st with flags := x64SubFlags (st.regs src) imm }
  | .setcc dst cc =>
    -- SETcc writes the low byte (`0x00` or `0x01`) preserving upper bytes until `MOVZX`.
    let low : UInt64 := if cc.eval st.flags then 1 else 0
    let masked := (st.regs dst &&& (0xFFFFFFFFFFFFFF00 : UInt64)) ||| low
    some (st.writeReg dst masked)
  | .movzx8 dst src =>
    some (st.writeReg dst (st.regs src &&& (0xFF : UInt64)))

/-- Multi-step x86-64 sequential execution. -/
def runX64 (st : X64State) : List X64Inst → Option X64State
  | [] => some st
  | i :: rest =>
    match stepX64 st i with
    | none => none
    | some st' => runX64 st' rest

/-- Exact lowering sequence mirroring `zed/backend/x64_full/superopt.zed` (`x64_lower_range_check_u64`):
    `[MOV dst, x; SUB dst, lo; CMP dst, hi - lo; SETBE dst; MOVZX dst, dst]`. -/
def x64LowerRangeCheckU64 (dst x : X64Reg) (lo hi : UInt64) : List X64Inst :=
  [.movRR dst x,
   .subRI dst lo,
   .cmpRI dst (hi - lo),
   .setcc dst .be,
   .movzx8 dst dst]

/-- Exact lowering sequence mirroring `zed/backend/x64_full/superopt.zed` (`x64_lower_range_outside_u64`):
    `[MOV dst, x; SUB dst, lo; CMP dst, hi - lo; SETA dst; MOVZX dst, dst]`. -/
def x64LowerRangeOutsideU64 (dst x : X64Reg) (lo hi : UInt64) : List X64Inst :=
  [.movRR dst x,
   .subRI dst lo,
   .cmpRI dst (hi - lo),
   .setcc dst .a,
   .movzx8 dst dst]

/-- Exact lowering sequence for half-open range `[lo, hi)`:
    `[MOV dst, x; SUB dst, lo; CMP dst, hi - lo; SETB dst; MOVZX dst, dst]`. -/
def x64LowerRangeHalfOpenU64 (dst x : X64Reg) (lo hi : UInt64) : List X64Inst :=
  [.movRR dst x,
   .subRI dst lo,
   .cmpRI dst (hi - lo),
   .setcc dst .b,
   .movzx8 dst dst]

/-- Helper: masking `((v &&& 0xFFFFFFFFFFFFFF00) ||| b) &&& 0xFF = b` for `b ∈ {0, 1}`. -/
theorem mask_setcc_movzx_zero (v : UInt64) :
    ((v &&& (0xFFFFFFFFFFFFFF00 : UInt64)) ||| (0 : UInt64)) &&& (0xFF : UInt64) = 0 := by
  rw [← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_or]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hm1 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 0xFFFFFFFFFFFFFF00 := rfl
  have hm2 : (0xFF : UInt64).toNat = 0xFF := rfl
  rw [h0, hm1, hm2, Nat.or_zero, Nat.and_assoc]
  have hdisj : (0xFFFFFFFFFFFFFF00 &&& 0xFF) = 0 := by decide
  rw [hdisj, Nat.and_zero]

theorem mask_setcc_movzx_one (v : UInt64) :
    ((v &&& (0xFFFFFFFFFFFFFF00 : UInt64)) ||| (1 : UInt64)) &&& (0xFF : UInt64) = 1 := by
  rw [← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_or]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hm1 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 0xFFFFFFFFFFFFFF00 := rfl
  have hm2 : (0xFF : UInt64).toNat = 0xFF := rfl
  rw [h1, hm1, hm2]
  have hdist : ((v.toNat &&& 0xFFFFFFFFFFFFFF00) ||| 1) &&& 0xFF =
      ((v.toNat &&& 0xFFFFFFFFFFFFFF00) &&& 0xFF) ||| (1 &&& 0xFF) := by
    exact Nat.and_or_distrib_right _ _ _
  rw [hdist, Nat.and_assoc]
  have hdisj : (0xFFFFFFFFFFFFFF00 &&& 0xFF) = 0 := by decide
  have hone : (1 &&& 0xFF) = 1 := by decide
  rw [hdisj, Nat.and_zero, hone, Nat.zero_or]

/-- **Master x86-64 Unsigned Inclusive Range-Check Soundness Theorem**:
    Executing `x64LowerRangeCheckU64 dst x lo hi` (`[MOV; SUB; CMP; SETBE; MOVZX]`)
    when `lo ≤ hi` ALWAYS succeeds, writes `1` to `dst` iff `lo ≤ st.regs x ∧ st.regs x ≤ hi`
    (else `0`), preserves every other register `r ≠ dst`, preserves `mem`, and performs
    ZERO memory/tag loads! -/
theorem x64_range_check_u64_sound (st : X64State) (dst x : X64Reg) (lo hi : UInt64)
    (hle : lo ≤ hi) :
    ∃ st',
      runX64 st (x64LowerRangeCheckU64 dst x lo hi) = some st' ∧
      st'.regs dst = boolToU64 (decide (lo ≤ st.regs x ∧ st.regs x ≤ hi)) ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.tagLoadCount = st.tagLoadCount := by
  refine ⟨_, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [X64State.writeReg, ↓reduceIte]
    have hbe := x64_be_iff_le (st.regs x - lo) (hi - lo)
    have hrng := uint64_range_check_iff (st.regs x) lo hi hle
    cases hcc : X64CC.be.eval (x64SubFlags (st.regs x - lo) (hi - lo)) with
    | true =>
      have hin : lo ≤ st.regs x ∧ st.regs x ≤ hi := hrng.mp (hbe.mp hcc)
      simp only [hin, boolToU64, ↓reduceIte]
      exact mask_setcc_movzx_one (st.regs x - lo)
    | false =>
      have hout : ¬ (lo ≤ st.regs x ∧ st.regs x ≤ hi) := by
        intro hin
        have htrue : X64CC.be.eval (x64SubFlags (st.regs x - lo) (hi - lo)) = true :=
          hbe.mpr (hrng.mpr hin)
        rw [hcc] at htrue; cases htrue
      simp only [hout, decide_false, boolToU64, Bool.false_eq_true, ↓reduceIte]
      exact mask_setcc_movzx_zero (st.regs x - lo)
  · intro r hne
    simp [X64State.writeReg, hne]

/-- **Master x86-64 Unsigned Outside-Range Soundness Theorem**:
    Executing `x64LowerRangeOutsideU64 dst x lo hi` (`[MOV; SUB; CMP; SETA; MOVZX]`)
    when `lo ≤ hi` writes `1` iff `st.regs x < lo ∨ hi < st.regs x` (else `0`). -/
theorem x64_range_outside_u64_sound (st : X64State) (dst x : X64Reg) (lo hi : UInt64)
    (hle : lo ≤ hi) :
    ∃ st',
      runX64 st (x64LowerRangeOutsideU64 dst x lo hi) = some st' ∧
      st'.regs dst = boolToU64 (decide (st.regs x < lo ∨ hi < st.regs x)) ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.tagLoadCount = st.tagLoadCount := by
  refine ⟨_, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [X64State.writeReg, ↓reduceIte]
    have ha := x64_a_iff_gt (st.regs x - lo) (hi - lo)
    have hrng := uint64_outside_range_iff (st.regs x) lo hi hle
    cases hcc : X64CC.a.eval (x64SubFlags (st.regs x - lo) (hi - lo)) with
    | true =>
      have hout : st.regs x < lo ∨ hi < st.regs x := hrng.mp (ha.mp hcc)
      simp only [hout, decide_true, boolToU64, ↓reduceIte]
      exact mask_setcc_movzx_one (st.regs x - lo)
    | false =>
      have hin : ¬ (st.regs x < lo ∨ hi < st.regs x) := by
        intro hout
        have htrue : X64CC.a.eval (x64SubFlags (st.regs x - lo) (hi - lo)) = true :=
          ha.mpr (hrng.mpr hout)
        rw [hcc] at htrue; cases htrue
      simp only [hin, decide_false, boolToU64, Bool.false_eq_true, ↓reduceIte]
      exact mask_setcc_movzx_zero (st.regs x - lo)
  · intro r hne
    simp [X64State.writeReg, hne]

/-- **Master x86-64 Unsigned Half-Open Range-Check Soundness Theorem**:
    Executing `x64LowerRangeHalfOpenU64 dst x lo hi` (`[MOV; SUB; CMP; SETB; MOVZX]`)
    when `lo < hi` writes `1` iff `lo ≤ st.regs x ∧ st.regs x < hi` (else `0`). -/
theorem x64_range_half_open_u64_sound (st : X64State) (dst x : X64Reg) (lo hi : UInt64)
    (hlt : lo < hi) :
    ∃ st',
      runX64 st (x64LowerRangeHalfOpenU64 dst x lo hi) = some st' ∧
      st'.regs dst = boolToU64 (decide (lo ≤ st.regs x ∧ st.regs x < hi)) ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.tagLoadCount = st.tagLoadCount := by
  refine ⟨_, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [X64State.writeReg, ↓reduceIte]
    have hb := x64_b_iff_lt (st.regs x - lo) (hi - lo)
    have hrng := uint64_half_open_iff (st.regs x) lo hi hlt
    cases hcc : X64CC.b.eval (x64SubFlags (st.regs x - lo) (hi - lo)) with
    | true =>
      have hin : lo ≤ st.regs x ∧ st.regs x < hi := hrng.mp (hb.mp hcc)
      simp only [hin, boolToU64, ↓reduceIte]
      exact mask_setcc_movzx_one (st.regs x - lo)
    | false =>
      have hout : ¬ (lo ≤ st.regs x ∧ st.regs x < hi) := by
        intro hin
        have htrue : X64CC.b.eval (x64SubFlags (st.regs x - lo) (hi - lo)) = true :=
          hb.mpr (hrng.mpr hin)
        rw [hcc] at htrue; cases htrue
      simp only [hout, decide_false, boolToU64, Bool.false_eq_true, ↓reduceIte]
      exact mask_setcc_movzx_zero (st.regs x - lo)
  · intro r hne
    simp [X64State.writeReg, hne]

/-- **Master x86-64 Two's-Complement Signed Range-Check Soundness Theorem**:
    The EXACT SAME 5-instruction unsigned DOIT sequence `x64LowerRangeCheckU64`
    (`[MOV; SUB; CMP; SETBE; MOVZX]`) checks signed two's-complement membership
    `toSigned64 lo ≤ toSigned64 (st.regs x) ∧ toSigned64 (st.regs x) ≤ toSigned64 hi`
    whenever `toSigned64 lo ≤ toSigned64 hi` (including across the sign boundary)! -/
theorem x64_signed_range_check_u64_sound (st : X64State) (dst x : X64Reg) (lo hi : UInt64)
    (hle : toSigned64 lo ≤ toSigned64 hi) :
    ∃ st',
      runX64 st (x64LowerRangeCheckU64 dst x lo hi) = some st' ∧
      st'.regs dst = boolToU64 (decide (toSigned64 lo ≤ toSigned64 (st.regs x) ∧
                                        toSigned64 (st.regs x) ≤ toSigned64 hi)) ∧
      (∀ r, r ≠ dst → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧
      st'.tagLoadCount = st.tagLoadCount := by
  refine ⟨_, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [X64State.writeReg, ↓reduceIte]
    have hbe := x64_be_iff_le (st.regs x - lo) (hi - lo)
    have hrng := uint64_signed_range_check_iff (st.regs x) lo hi hle
    cases hcc : X64CC.be.eval (x64SubFlags (st.regs x - lo) (hi - lo)) with
    | true =>
      have hin := hrng.mp (hbe.mp hcc)
      simp only [hin, boolToU64, ↓reduceIte]
      exact mask_setcc_movzx_one (st.regs x - lo)
    | false =>
      have hout : ¬ (toSigned64 lo ≤ toSigned64 (st.regs x) ∧
                     toSigned64 (st.regs x) ≤ toSigned64 hi) := by
        intro hin
        have htrue : X64CC.be.eval (x64SubFlags (st.regs x - lo) (hi - lo)) = true :=
          hbe.mpr (hrng.mpr hin)
        rw [hcc] at htrue; cases htrue
      simp only [hout, decide_false, boolToU64, Bool.false_eq_true, ↓reduceIte]
      exact mask_setcc_movzx_zero (st.regs x - lo)
  · intro r hne
    simp [X64State.writeReg, hne]

/-- Hoisted x86-64 single-tag-load + range-check chain over tag-range arms. -/
def x64DispatchTagRangeArms (rTagReg rDstReg : X64Reg) (defArm : ArmId) :
    List (UInt64 × UInt64 × ArmId) → X64State → Option (ArmId × X64State)
  | [], st => some (defArm, st)
  | (lo, hi, aid) :: rest, st =>
    match runX64 st (x64LowerRangeCheckU64 rDstReg rTagReg lo hi) with
    | none => none
    | some st' =>
      if st'.regs rDstReg ≠ 0 then some (aid, st')
      else x64DispatchTagRangeArms rTagReg rDstReg defArm rest st'

/-- Top-level x86-64 tag-load-once dispatch for a boxed scrutinee at `addr`:
    issues ONE `movLoadTag rTagReg addr`, then dispatches all tag-range arms
    using DOIT branchless `x64LowerRangeCheckU64`! -/
def x64MatchBoxedTagRanges (addr : Addr) (defArm : ArmId)
    (arms : List (UInt64 × UInt64 × ArmId)) (h : Heap) : Option (ArmId × X64State) :=
  let st0 : X64State := { regs := fun _ => 0, mem := h, tagLoadCount := 0 }
  match stepX64 st0 (.movLoadTag 0 addr) with
  | none => none
  | some st1 => x64DispatchTagRangeArms 0 1 defArm arms st1

/-- Helper: `x64DispatchTagRangeArms` preserves `tagLoadCount` and matches `evalArmsSpec`. -/
theorem x64DispatchTagRangeArms_sound (defArm : ArmId)
    (arms : List (UInt64 × UInt64 × ArmId))
    (hwf : ∀ e ∈ arms, e.1 ≤ e.2.1)
    (st : X64State) :
    ∃ st',
      x64DispatchTagRangeArms 0 1 defArm arms st =
        some ((evalArmsSpec (st.regs 0) 0 defArm
                (arms.map (fun e => { pat := .tagRange e.1 e.2.1, guard := none, armId := e.2.2 }))
                st.mem).1, st') ∧
      st'.tagLoadCount = st.tagLoadCount := by
  induction arms generalizing st with
  | nil =>
    exact ⟨st, rfl, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨lo, hi, aid⟩
    have hle : lo ≤ hi := hwf (lo, hi, aid) (List.mem_cons_self ..)
    have hwf_rest : ∀ x ∈ rest, x.1 ≤ x.2.1 := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    rcases x64_range_check_u64_sound st 1 0 lo hi hle with
      ⟨st1, hrun, hdst, hframe, hmem, htl⟩
    have hr0 : st1.regs 0 = st.regs 0 := hframe 0 (by decide)
    simp only [x64DispatchTagRangeArms, hrun, hdst, List.map_cons, evalArmsSpec]
    by_cases hin : lo ≤ st.regs 0 ∧ st.regs 0 ≤ hi
    · have h1 : evalPatSpec (st.regs 0) 0 (.tagRange lo hi) = true := by
        simp [evalPatSpec, hin.1, hin.2]
      exact ⟨st1, by simp [hin.1, hin.2, boolToU64, h1], htl⟩
    · have h0 : evalPatSpec (st.regs 0) 0 (.tagRange lo hi) = false := by
        unfold evalPatSpec
        rw [Bool.and_eq_false_iff]
        by_cases hlo : lo ≤ st.regs 0
        · right; simp [show ¬ st.regs 0 ≤ hi from fun hhi => hin ⟨hlo, hhi⟩]
        · left; simp [hlo]
      have heq : boolToU64 (decide (lo ≤ st.regs 0 ∧ st.regs 0 ≤ hi)) = 0 := by
        simp [hin, boolToU64]
      simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, h0, Bool.false_eq_true]
      rcases ih hwf_rest st1 with ⟨st', hrec, htl'⟩
      rw [hr0, hmem] at hrec
      exact ⟨st', hrec, by rw [htl', htl]⟩

/-- **Master End-to-End x86-64 Tag-Load-Once + Range-Check Theorem**:
    For ANY valid boxed scrutinee at `addr` in `h` and well-formed tag-range arms,
    `x64MatchBoxedTagRanges` executes STRICTLY ONE `movLoadTag` (`st'.tagLoadCount = 1`)
    and selects the EXACT same arm as the high-level `evalMatchSpec`! -/
theorem x64MatchBoxedTagRanges_sound {addr : Addr} {h : Heap} {obj : BoxedObj}
    (hget : h.get? addr = some obj) (defArm : ArmId)
    (arms : List (UInt64 × UInt64 × ArmId))
    (hwf : ∀ e ∈ arms, e.1 ≤ e.2.1) :
    ∃ st',
      x64MatchBoxedTagRanges addr defArm arms h =
        some ((evalArmsSpec obj.tag 0 defArm
                (arms.map (fun e => { pat := .tagRange e.1 e.2.1, guard := none, armId := e.2.2 }))
                h).1, st') ∧
      st'.tagLoadCount = 1 := by
  simp only [x64MatchBoxedTagRanges, stepX64]
  have htag : h.tagAt addr = some obj.tag := by
    unfold Heap.tagAt; rw [hget]; rfl
  rw [htag]
  dsimp only
  let st1 : X64State :=
    { regs := fun r' => if r' = 0 then obj.tag else 0
      flags := {}
      mem := h
      tagLoadCount := 1 }
  rcases x64DispatchTagRangeArms_sound defArm arms hwf st1 with ⟨st', hrec, htl⟩
  exact ⟨st', hrec, htl⟩


/-! ============================================================================
    Part 7: Range-Arm Normalization, Adjacent Coalescing, Dead-Arm Pruning,
            Disjoint Reordering, and Master End-to-End Pipeline Soundness
    ============================================================================ -/

/-- Maximum 64-bit unsigned word `2^64 - 1`. -/
abbrev U64_MAX : UInt64 := UInt64.ofNat (M64 - 1)

/-- Normalize half-open ranges `[lo, hi)` (when `lo < hi`) into inclusive ranges
    `[lo, hi - 1]` so all unsigned ranges lower uniformly to `(x - lo) ≤ (hi' - lo)`. -/
def normalizePat : Pat → Pat
  | .intRangeHalfOpen lo hi =>
    if lo < hi then .intRangeIncl lo (hi - 1) else .intRangeHalfOpen lo hi
  | .patOr p1 p2 => .patOr (normalizePat p1) (normalizePat p2)
  | p => p

/-- `normalizePat` preserves pattern well-formedness. -/
theorem normalizePat_wf {p : Pat} (hwf : p.wf) : (normalizePat p).wf := by
  induction p with
  | intRangeHalfOpen lo hi =>
    simp only [Pat.wf] at hwf
    simp only [normalizePat, hwf, ↓reduceIte, Pat.wf]
    have hlt := UInt64.lt_iff_toNat_lt.mp hwf
    have h1 : (1 : UInt64) ≤ hi := by
      rw [UInt64.le_iff_toNat_le]; have h1n : (1 : UInt64).toNat = 1 := rfl; omega
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le hi 1 h1]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    omega
  | patOr p1 p2 ih1 ih2 =>
    exact ⟨ih1 hwf.1, ih2 hwf.2⟩
  | wild | tagEq _ | tagRange _ _ | intExact _ | intRangeIncl _ _
  | sintRangeIncl _ _ | tagAndRange _ _ _ =>
    exact hwf

/-- `normalizePat` preserves `evalPatSpec` bit-identically on all `(t, pay)`. -/
theorem evalPatSpec_normalizePat (t : TagId) (pay : UInt64) {p : Pat} (hwf : p.wf) :
    evalPatSpec t pay (normalizePat p) = evalPatSpec t pay p := by
  induction p with
  | intRangeHalfOpen lo hi =>
    simp only [Pat.wf] at hwf
    simp only [normalizePat, hwf, ↓reduceIte, evalPatSpec]
    have h1 : (1 : UInt64) ≤ hi := by
      rw [UInt64.le_iff_toNat_le]
      have hlt := UInt64.lt_iff_toNat_lt.mp hwf
      have h1n : (1 : UInt64).toNat = 1 := rfl
      omega
    have hle : lo ≤ hi - 1 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le hi 1 h1]
      have hlt := UInt64.lt_iff_toNat_lt.mp hwf
      have h1n : (1 : UInt64).toNat = 1 := rfl
      omega
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
        UInt64.toNat_sub_of_le hi 1 h1]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hlt := UInt64.lt_iff_toNat_lt.mp hwf
    omega
  | patOr p1 p2 ih1 ih2 =>
    simp only [normalizePat, evalPatSpec, ih1 hwf.1, ih2 hwf.2]
  | wild | tagEq _ | tagRange _ _ | intExact _ | intRangeIncl _ _
  | sintRangeIncl _ _ | tagAndRange _ _ _ =>
    rfl

/-- Normalize all arms of a `MatchExpr`. -/
def normalizeMatchExpr (m : MatchExpr) : MatchExpr :=
  { m with arms := m.arms.map (fun a => { a with pat := normalizePat a.pat }) }

theorem normalizeMatchExpr_wf {m : MatchExpr} (hwf : m.wf) : (normalizeMatchExpr m).wf := by
  intro a ha
  simp only [normalizeMatchExpr, List.mem_map] at ha
  rcases ha with ⟨a0, ha0, rfl⟩
  exact normalizePat_wf (hwf a0 ha0)

theorem evalArmsSpec_normalize (t : TagId) (pay : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap) (hwf : ∀ a ∈ arms, a.wf) :
    evalArmsSpec t pay defArm (arms.map (fun a => { a with pat := normalizePat a.pat })) h =
      evalArmsSpec t pay defArm arms h := by
  induction arms generalizing h with
  | nil => rfl
  | cons arm rest ih =>
    have hwf_a : arm.pat.wf := hwf arm (List.mem_cons_self ..)
    have hwf_r : ∀ a ∈ rest, a.wf := fun a ha => hwf a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, evalArmsSpec, evalPatSpec_normalizePat t pay hwf_a]
    cases evalPatSpec t pay arm.pat with
    | false => exact ih h hwf_r
    | true =>
      cases arm.guard with
      | none => rfl
      | some g =>
        dsimp only
        cases (g.eval h pay).1 with
        | true => rfl
        | false => exact ih (g.eval h pay).2.1 hwf_r

/-- Overflow-safe adjacency check between `[lo1, hi1]` and `[lo2, hi2]` on `UInt64`:
    requires `hi1 < U64_MAX` so `hi1 + 1` cannot wrap around to `0`! -/
def rangeAdjacentU64 (lo1 hi1 lo2 hi2 : UInt64) : Bool :=
  decide (lo1 ≤ hi1) && decide (hi1 < U64_MAX) && decide (hi1 + 1 = lo2) && decide (lo2 ≤ hi2)

/-- Interval coverage predicate: `[lo1, hi1]` completely covers `[lo2, hi2]`. -/
def rangeCoversU64 (lo1 hi1 lo2 hi2 : UInt64) : Bool :=
  decide (lo1 ≤ lo2) && decide (hi2 ≤ hi1)

/-- Interval disjointness predicate: `[lo1, hi1]` and `[lo2, hi2]` have empty intersection. -/
def rangeDisjointU64 (lo1 hi1 lo2 hi2 : UInt64) : Bool :=
  decide (hi1 < lo2) || decide (hi2 < lo1)

/-- Exact union equivalence for overflow-safe adjacent ranges:
    `(lo1 ≤ x ≤ hi1) ∨ (lo2 ≤ x ≤ hi2) ↔ (lo1 ≤ x ≤ hi2)`. -/
theorem rangeAdjacentU64_union_iff {lo1 hi1 lo2 hi2 : UInt64}
    (hadj : rangeAdjacentU64 lo1 hi1 lo2 hi2 = true) (x : UInt64) :
    ((lo1 ≤ x ∧ x ≤ hi1) ∨ (lo2 ≤ x ∧ x ≤ hi2)) ↔ (lo1 ≤ x ∧ x ≤ hi2) := by
  unfold rangeAdjacentU64 at hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
  rcases hadj with ⟨⟨⟨hle1, hltMax⟩, hadd⟩, hle2⟩
  have hmax : U64_MAX.toNat = 2 ^ 64 - 1 := by decide
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have hltMax' := UInt64.lt_iff_toNat_lt.mp hltMax
  have hadd' : (hi1 + 1).toNat = lo2.toNat := congrArg UInt64.toNat hadd
  rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)] at hadd'
  simp only [UInt64.le_iff_toNat_le]
  have hle1' := UInt64.le_iff_toNat_le.mp hle1
  have hle2' := UInt64.le_iff_toNat_le.mp hle2
  omega

/-- Coalesce adjacent unguarded inclusive `intRangeIncl` arms targeting the SAME `armId`
    into a single wider `intRangeIncl lo1 hi2` arm (halving range checks!). -/
def coalesceAdjacentArms : List MatchArm → List MatchArm
  | [] => []
  | [a] => [a]
  | a1 :: a2 :: rest =>
    match a1.pat, a1.guard, a2.pat, a2.guard with
    | .intRangeIncl lo1 hi1, none, .intRangeIncl lo2 hi2, none =>
      if a1.armId = a2.armId && rangeAdjacentU64 lo1 hi1 lo2 hi2 then
        { pat := .intRangeIncl lo1 hi2, guard := none, armId := a1.armId } ::
          coalesceAdjacentArms rest
      else
        a1 :: coalesceAdjacentArms (a2 :: rest)
    | _, _, _, _ =>
      a1 :: coalesceAdjacentArms (a2 :: rest)

theorem coalesceAdjacentArms_wf (arms : List MatchArm) (hwf : ∀ a ∈ arms, a.wf) :
    ∀ a ∈ coalesceAdjacentArms arms, a.wf := by
  induction arms using coalesceAdjacentArms.induct with
  | case1 => intro a ha; cases ha
  | case2 a => exact hwf
  | case3 a1 a2 rest lo1 hi1 lo2 hi2 hp1 hg1 hp2 hg2 hcond ih =>
    simp only [coalesceAdjacentArms, hp1, hg1, hp2, hg2, hcond, ↓reduceIte]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      unfold rangeAdjacentU64 at hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond.2 with ⟨⟨⟨hle1, hltMax⟩, hadd⟩, hle2⟩
      have hmax : U64_MAX.toNat = 2 ^ 64 - 1 := by decide
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hltMax' := UInt64.lt_iff_toNat_lt.mp hltMax
      have hadd' : (hi1 + 1).toNat = lo2.toNat := congrArg UInt64.toNat hadd
      rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)] at hadd'
      have hle1' := UInt64.le_iff_toNat_le.mp hle1
      have hle2' := UInt64.le_iff_toNat_le.mp hle2
      exact UInt64.le_iff_toNat_le.mpr (by omega)
    · exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) a hmem
  | case4 a1 a2 rest lo1 hi1 lo2 hi2 hp1 hg1 hp2 hg2 hcond ih =>
    simp only [coalesceAdjacentArms, hp1, hg1, hp2, hg2, hcond, Bool.false_eq_true, ↓reduceIte]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hwf _ (List.mem_cons_self ..)
    · exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) a hmem
  | case5 a1 a2 rest hnot ih =>
    unfold coalesceAdjacentArms
    split
    · rename_i lo1 hi1 lo2 hi2 h1 h2 h3 h4
      exact False.elim (hnot lo1 hi1 lo2 hi2 h1 h2 h3 h4)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hwf _ (List.mem_cons_self ..)
      · exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) a hmem

/-- **Adjacent Range Coalescing Soundness Theorem**:
    `coalesceAdjacentArms` preserves `evalArmsSpec` bit-identically on every `(t, pay, h)`! -/
theorem evalArmsSpec_coalesceAdjacent (t : TagId) (pay : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap) :
    evalArmsSpec t pay defArm (coalesceAdjacentArms arms) h =
      evalArmsSpec t pay defArm arms h := by
  induction arms using coalesceAdjacentArms.induct generalizing h with
  | case1 => rfl
  | case2 a => rfl
  | case3 a1 a2 rest lo1 hi1 lo2 hi2 hp1 hg1 hp2 hg2 hcond ih =>
    simp only [coalesceAdjacentArms, hp1, hg1, hp2, hg2, hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨haid, hadj⟩
    have hunion := rangeAdjacentU64_union_iff hadj pay
    simp only [evalArmsSpec, hp1, hg1, hp2, hg2, evalPatSpec]
    by_cases ht : t = tagInt
    · simp only [ht, decide_true, Bool.true_and]
      by_cases h1 : lo1 ≤ pay ∧ pay ≤ hi1
      · have h12 : lo1 ≤ pay ∧ pay ≤ hi2 := hunion.mp (Or.inl h1)
        simp [h1.1, h1.2, h12.2]
      · by_cases h2 : lo2 ≤ pay ∧ pay ≤ hi2
        · have h12 : lo1 ≤ pay ∧ pay ≤ hi2 := hunion.mp (Or.inr h2)
          simp [h2.1, h2.2, h12.1, haid]
        · have h12n : ¬ (lo1 ≤ pay ∧ pay ≤ hi2) := by
            intro hin; rcases hunion.mpr hin with hl | hr
            · exact h1 hl
            · exact h2 hr
          have h1f : (decide (lo1 ≤ pay) && decide (pay ≤ hi1)) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases hlo : lo1 ≤ pay
            · right; simp [show ¬ pay ≤ hi1 from fun hhi => h1 ⟨hlo, hhi⟩]
            · left; simp [hlo]
          have h2f : (decide (lo2 ≤ pay) && decide (pay ≤ hi2)) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases hlo : lo2 ≤ pay
            · right; simp [show ¬ pay ≤ hi2 from fun hhi => h2 ⟨hlo, hhi⟩]
            · left; simp [hlo]
          have h12f : (decide (lo1 ≤ pay) && decide (pay ≤ hi2)) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases hlo : lo1 ≤ pay
            · right; simp [show ¬ pay ≤ hi2 from fun hhi => h12n ⟨hlo, hhi⟩]
            · left; simp [hlo]
          simp only [h1f, h2f, h12f, Bool.false_eq_true, ↓reduceIte]
          rw [← ht]
          exact ih h
    · simp [ht, ih h]
  | case4 a1 a2 rest lo1 hi1 lo2 hi2 hp1 hg1 hp2 hg2 hcond ih =>
    simp only [coalesceAdjacentArms, hp1, hg1, hp2, hg2, hcond, Bool.false_eq_true, ↓reduceIte]
    unfold evalArmsSpec
    cases evalPatSpec t pay a1.pat with
    | false => exact ih h
    | true =>
      cases a1.guard with
      | none => rfl
      | some g =>
        dsimp only
        cases (g.eval h pay).1 with
        | true => rfl
        | false => exact ih (g.eval h pay).2.1
  | case5 a1 a2 rest hnot ih =>
    unfold coalesceAdjacentArms
    split
    · rename_i lo1 hi1 lo2 hi2 h1 h2 h3 h4
      exact False.elim (hnot lo1 hi1 lo2 hi2 h1 h2 h3 h4)
    · simp only [evalArmsSpec]
      cases evalPatSpec t pay a1.pat with
      | false => exact ih h
      | true =>
        cases a1.guard with
        | none => rfl
        | some g =>
          dsimp only
          cases (g.eval h pay).1 with
          | true => rfl
          | false => exact ih (g.eval h pay).2.1

/-- Dead-arm pruning: drops unreachable arms following an unguarded irrefutable arm. -/
def pruneAfterIrrefutable : List MatchArm → List MatchArm
  | [] => []
  | a :: rest =>
    if a.pat.isIrrefutable && a.guard.isNone then
      [a]
    else
      a :: pruneAfterIrrefutable rest

theorem pruneAfterIrrefutable_wf (arms : List MatchArm) (hwf : ∀ a ∈ arms, a.wf) :
    ∀ a ∈ pruneAfterIrrefutable arms, a.wf := by
  induction arms with
  | nil => intro a ha; cases ha
  | cons arm rest ih =>
    unfold pruneAfterIrrefutable
    split
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact hwf _ (List.mem_cons_self ..)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hwf _ (List.mem_cons_self ..)
      · exact ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) a hmem

/-- **Dead-Arm Pruning Soundness Theorem**:
    Truncating arms after an unguarded irrefutable arm preserves `evalArmsSpec` identically. -/
theorem evalArmsSpec_pruneAfterIrrefutable (t : TagId) (pay : UInt64) (defArm : ArmId)
    (arms : List MatchArm) (h : Heap) :
    evalArmsSpec t pay defArm (pruneAfterIrrefutable arms) h =
      evalArmsSpec t pay defArm arms h := by
  induction arms generalizing h with
  | nil => rfl
  | cons arm rest ih =>
    unfold pruneAfterIrrefutable
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨hirr, hnone⟩
      simp only [evalArmsSpec, evalPatSpec_irrefutable hirr t pay, ↓reduceIte, hnone]
    · simp only [evalArmsSpec]
      cases evalPatSpec t pay arm.pat with
      | false => exact ih h
      | true =>
        cases arm.guard with
        | none => rfl
        | some g =>
          dsimp only
          cases (g.eval h pay).1 with
          | true => rfl
          | false => exact ih (g.eval h pay).2.1

/-- **Subsumed Range-Arm Pruning Soundness Theorem**:
    If an earlier unguarded `intRangeIncl lo1 hi1` arm covers a later `intRangeIncl lo2 hi2`
    arm (`rangeCoversU64 lo1 hi1 lo2 hi2 = true`), dropping the later arm preserves `evalArmsSpec`. -/
theorem evalArmsSpec_drop_subsumed_range (t : TagId) (pay : UInt64) (defArm : ArmId)
    (lo1 hi1 lo2 hi2 : UInt64) (aid1 aid2 : ArmId) (g2 : Option Guard)
    (rest : List MatchArm) (h : Heap)
    (hcov : rangeCoversU64 lo1 hi1 lo2 hi2 = true) :
    evalArmsSpec t pay defArm
      ({ pat := .intRangeIncl lo1 hi1, guard := none, armId := aid1 } ::
       { pat := .intRangeIncl lo2 hi2, guard := g2, armId := aid2 } :: rest) h =
    evalArmsSpec t pay defArm
      ({ pat := .intRangeIncl lo1 hi1, guard := none, armId := aid1 } :: rest) h := by
  unfold rangeCoversU64 at hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with ⟨hlo, hhi⟩
  simp only [evalArmsSpec, evalPatSpec]
  by_cases ht : t = tagInt
  · simp only [ht, decide_true, Bool.true_and]
    by_cases h1 : lo1 ≤ pay ∧ pay ≤ hi1
    · simp [h1.1, h1.2]
    · have h1f : (decide (lo1 ≤ pay) && decide (pay ≤ hi1)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hlo1 : lo1 ≤ pay
        · right; simp [show ¬ pay ≤ hi1 from fun hhi1 => h1 ⟨hlo1, hhi1⟩]
        · left; simp [hlo1]
      have h2f : (decide (lo2 ≤ pay) && decide (pay ≤ hi2)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hlo2 : lo2 ≤ pay
        · right
          have hlo1 : lo1 ≤ pay := UInt64.le_iff_toNat_le.mpr
            (Nat.le_trans (UInt64.le_iff_toNat_le.mp hlo) (UInt64.le_iff_toNat_le.mp hlo2))
          have hnhi2 : ¬ pay ≤ hi2 := by
            intro hhi2
            have hhi1 : pay ≤ hi1 := UInt64.le_iff_toNat_le.mpr
              (Nat.le_trans (UInt64.le_iff_toNat_le.mp hhi2) (UInt64.le_iff_toNat_le.mp hhi))
            exact h1 ⟨hlo1, hhi1⟩
          simp [hnhi2]
        · left; simp [hlo2]
      simp [h1f, h2f]
  · simp [ht]

/-- **Disjoint Unguarded Range-Arm Reordering Soundness Theorem**:
    Two adjacent unguarded `intRangeIncl` arms with disjoint ranges (`hi1 < lo2 ∨ hi2 < lo1`)
    can be freely swapped (e.g., for profile-guided hot-arm hoisting) without changing `evalArmsSpec`. -/
theorem evalArmsSpec_swap_disjoint_ranges (t : TagId) (pay : UInt64) (defArm : ArmId)
    (lo1 hi1 lo2 hi2 : UInt64) (aid1 aid2 : ArmId) (rest : List MatchArm) (h : Heap)
    (hdisj : rangeDisjointU64 lo1 hi1 lo2 hi2 = true) :
    evalArmsSpec t pay defArm
      ({ pat := .intRangeIncl lo1 hi1, guard := none, armId := aid1 } ::
       { pat := .intRangeIncl lo2 hi2, guard := none, armId := aid2 } :: rest) h =
    evalArmsSpec t pay defArm
      ({ pat := .intRangeIncl lo2 hi2, guard := none, armId := aid2 } ::
       { pat := .intRangeIncl lo1 hi1, guard := none, armId := aid1 } :: rest) h := by
  unfold rangeDisjointU64 at hdisj
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
  simp only [evalArmsSpec, evalPatSpec]
  by_cases ht : t = tagInt
  · simp only [ht, decide_true, Bool.true_and]
    by_cases h1 : lo1 ≤ pay ∧ pay ≤ hi1
    · have h2f : (decide (lo2 ≤ pay) && decide (pay ≤ hi2)) = false := by
        rw [Bool.and_eq_false_iff]
        rcases hdisj with h12 | h21
        · left
          have hlt := UInt64.lt_iff_toNat_lt.mp h12
          have hhi1 := UInt64.le_iff_toNat_le.mp h1.2
          simp [UInt64.le_iff_toNat_le, show ¬ lo2.toNat ≤ pay.toNat by omega]
        · right
          have hlt := UInt64.lt_iff_toNat_lt.mp h21
          have hlo1 := UInt64.le_iff_toNat_le.mp h1.1
          simp [UInt64.le_iff_toNat_le, show ¬ pay.toNat ≤ hi2.toNat by omega]
      simp [h1.1, h1.2, h2f]
    · have h1f : (decide (lo1 ≤ pay) && decide (pay ≤ hi1)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hlo1 : lo1 ≤ pay
        · right; simp [show ¬ pay ≤ hi1 from fun hhi1 => h1 ⟨hlo1, hhi1⟩]
        · left; simp [hlo1]
      simp [h1f]
  · simp [ht]

/-- Full optimization pipeline:
    1. Half-open range normalization (`[lo, hi)` → `[lo, hi - 1]`),
    2. Adjacent same-arm range coalescing (`[lo1, hi1] ∪ [hi1 + 1, hi2]` → `[lo1, hi2]`),
    3. Dead-arm pruning after unguarded irrefutable arms,
    4. Compilation to single-tag-load + unsigned-range `CompiledMatchIR`! -/
def optimizeMatchPipeline (m : MatchExpr) : MatchExpr :=
  let m1 := normalizeMatchExpr m
  let m2 : MatchExpr := { m1 with arms := coalesceAdjacentArms m1.arms }
  { m2 with arms := pruneAfterIrrefutable m2.arms }

/-- **Master End-to-End Pipeline Soundness Theorem (`pattern_tag_load_once_range_pipeline_sound`)**:
    For ANY well-formed `MatchExpr`, valid scrutinee `s`, and scrutinee-disjoint guards:
    optimizing via `optimizeMatchPipeline` and compiling via `compileMatchIR` yields:
    1. EXACT semantic equivalence with `evalMatchNaive` (same `armId` and `finalHeap`),
    2. AT MOST ONE runtime scrutinee tag load (`metIR.tagLoads ≤ 1`), AND
    3. AT MOST ONE static `IRInst.loadTag` instruction in the entire compiled program! -/
theorem pattern_tag_load_once_range_pipeline_sound
    {m : MatchExpr} {s : Scrutinee} {h : Heap}
    (hv : s.valid h) (hwf : m.wf) (hdisj : m.allGuardsDisjoint s) :
    let cm := compileMatchIR (optimizeMatchPipeline m)
    ∃ aid hf metIR metNaive,
      evalCompiledMatchIR cm s h = some (aid, hf, metIR) ∧
      evalMatchNaive m s h = some (aid, hf, metNaive) ∧
      metIR.tagLoads ≤ 1 ∧
      cm.totalTagLoads ≤ 1 := by
  rcases Scrutinee.readPair_isSome_of_valid hv with ⟨t, pay, hr⟩
  have hwf1 : (normalizeMatchExpr m).wf := normalizeMatchExpr_wf hwf
  have hwf2 : ∀ a ∈ coalesceAdjacentArms (normalizeMatchExpr m).arms, a.wf :=
    coalesceAdjacentArms_wf _ hwf1
  have hwf3 : (optimizeMatchPipeline m).wf :=
    pruneAfterIrrefutable_wf _ hwf2
  rcases evalCompiledMatchIR_sound hr hwf3 with ⟨metIR, hir, htl_rt, htl_st⟩
  rcases evalArmsNaive_eq_spec hr m.defaultArm m.arms hdisj with ⟨metNaive, hnaive⟩
  have hspec_eq :
      evalArmsSpec t pay (optimizeMatchPipeline m).defaultArm (optimizeMatchPipeline m).arms h =
      evalArmsSpec t pay m.defaultArm m.arms h := by
    unfold optimizeMatchPipeline
    dsimp only
    rw [evalArmsSpec_pruneAfterIrrefutable, evalArmsSpec_coalesceAdjacent]
    exact evalArmsSpec_normalize t pay m.defaultArm m.arms h hwf
  rw [hspec_eq] at hir
  let res := evalArmsSpec t pay m.defaultArm m.arms h
  exact ⟨res.1, res.2, metIR, metNaive, hir, hnaive, htl_rt, htl_st⟩

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexamples (10 Theorems),
            Kernel-Checked Positive Witnesses (`decide`), & Zero-Trust Audit
    ============================================================================ -/

/-- **Negative Control 1**: Dropping `lo ≤ hi` (`lo = 10, hi = 5`) breaks unsigned
    `(x - lo) ≤ (hi - lo)`: for `x = 12`, `12 - 10 = 2 ≤ 5 - 10 = 2^64 - 5`,
    falsely accepting `12` even though `10 ≤ 12 ∧ 12 ≤ 5` is `False`! -/
theorem neg_ctrl_1_inverted_range_unsound :
    ∃ x lo hi : UInt64, fastRangeInclU64 x lo hi ≠ naiveRangeInclU64 x lo hi := by
  exact ⟨12, 10, 5, by decide⟩

/-- **Negative Control 2**: Unsigned underflow wraparound without `lo ≤ hi`:
    for `lo = 100, hi = 50, x = 0`, `(0 - 100) ≤ (50 - 100)` is `true` while
    `100 ≤ 0 ∧ 0 ≤ 50` is `false`. -/
theorem neg_ctrl_2_unsigned_wrap_without_lo_le_hi :
    fastRangeInclU64 0 100 50 = true ∧ naiveRangeInclU64 0 100 50 = false := by
  decide

/-- **Negative Control 3**: Using SIGNED comparison `(x - lo) ≤s (hi - lo)` instead of
    UNSIGNED comparison breaks on large spans (`hi - lo ≥ 2^63`):
    for `lo = 0, hi = 2^63, x = 1`, `toSigned64 (hi - lo) = -2^63 < 1 = toSigned64 (x - lo)`. -/
theorem neg_ctrl_3_signed_cmp_of_unsigned_diff_unsound :
    let lo : UInt64 := 0
    let hi : UInt64 := UInt64.ofNat HALF64
    let x  : UInt64 := 1
    (lo ≤ x ∧ x ≤ hi) ∧ ¬ (toSigned64 (x - lo) ≤ toSigned64 (hi - lo)) := by
  decide

/-- **Negative Control 4**: Normalizing an empty half-open range `[10, 10)` (`lo = hi`)
    to `[10, 10 - 1]` produces inverted `[10, 9]`, falsely matching `x = 15`. -/
theorem neg_ctrl_4_half_open_empty_lo_eq_hi_unsound :
    fastRangeInclU64 15 10 (10 - 1) = true ∧ naiveRangeHalfOpenU64 15 10 10 = false := by
  decide

/-- **Negative Control 5**: Dropping `allGuardsDisjoint` breaks single-tag-load hoisting!
    When arm 0 has a guard `writeTagAndRet 0 tagAtom false` that mutates the scrutinee's
    heap tag from `tagInt` to `tagAtom`, `evalMatchNaive` reloads the mutated tag `tagAtom`
    in arm 1 and selects arm 1 (`armId = 1`), whereas `evalMatchOpt` uses the hoisted
    stale tag `tagInt` and falls through to `defaultArm = 99`! -/
theorem neg_ctrl_5_mutating_guard_breaks_tag_hoist :
    let h0 : Heap := [{ tag := tagInt, payload := 42, rc := 1 }]
    let m : MatchExpr :=
      { arms :=
          [ { pat := .tagEq tagInt, guard := some (.writeTagAndRet 0 tagAtom false), armId := 0 },
            { pat := .tagEq tagAtom, guard := none, armId := 1 } ]
        defaultArm := 99 }
    (evalMatchNaive m (.boxed 0) h0).map Prod.fst = some 1 ∧
    (evalMatchOpt m (.boxed 0) h0).map Prod.fst = some 99 := by
  decide

/-- **Negative Control 6**: Dropping `Scrutinee.valid` breaks eager hoisting when arm 0
    is irrefutable (`.wild`) and arm 1 inspects the tag: naive evaluation matches `.wild`
    without dereferencing the invalid address `0` on an empty heap `[]`, whereas eager
    hoisting faults (`none`)! -/
theorem neg_ctrl_6_invalid_addr_wildcard_first_breaks_eager_hoist :
    let m : MatchExpr :=
      { arms :=
          [ { pat := .wild, guard := none, armId := 0 },
            { pat := .tagEq tagInt, guard := none, armId := 1 } ]
        defaultArm := 99 }
    (evalMatchNaive m (.boxed 0) []).map Prod.fst = some 0 ∧
    evalMatchOpt m (.boxed 0) [] = none := by
  decide

/-- **Negative Control 7**: Swapping two overlapping ranges `[0, 5] -> 0` and `[3, 8] -> 1`
    violates first-arm-wins precedence at `x = 4`. -/
theorem neg_ctrl_7_overlapping_range_reorder_breaks_precedence :
    let a0 : MatchArm := { pat := .intRangeIncl 0 5, guard := none, armId := 0 }
    let a1 : MatchArm := { pat := .intRangeIncl 3 8, guard := none, armId := 1 }
    (evalArmsSpec tagInt 4 99 [a0, a1] []).1 = 0 ∧
    (evalArmsSpec tagInt 4 99 [a1, a0] []).1 = 1 := by
  decide

/-- **Negative Control 8**: Pruning a covered range arm `[3, 5]` behind a GUARDED
    covering range `[0, 10]` is UNSOUND when the guard evaluates to `false`! -/
theorem neg_ctrl_8_guarded_subsumption_prune_unsound :
    let a0 : MatchArm := { pat := .intRangeIncl 0 10, guard := some .alwaysFalse, armId := 0 }
    let a1 : MatchArm := { pat := .intRangeIncl 3 5, guard := none, armId := 1 }
    (evalArmsSpec tagInt 4 99 [a0, a1] []).1 = 1 ∧
    (evalArmsSpec tagInt 4 99 [a0] []).1 = 99 := by
  decide

/-- **Negative Control 9**: Dropping `hi1 < U64_MAX` in adjacent range coalescing allows
    `U64_MAX + 1 = 0` wraparound, falsely marking `[10, U64_MAX]` and `[0, 5]` adjacent
    when `x = 7` lies in the gap! -/
theorem neg_ctrl_9_adjacent_merge_overflow_unsound :
    U64_MAX + 1 = (0 : UInt64) ∧
    rangeAdjacentU64 10 U64_MAX 0 5 = false := by
  decide

/-- **Negative Control 10**: Using x86-64 signed `X64CC.le` (`SETLE`) instead of unsigned
    `X64CC.be` (`SETBE`) after `SUB dst, lo; CMP dst, hi - lo` produces the WRONG result
    when `hi - lo ≥ 2^63` (`lo = 0, hi = 2^63, x = 1`). -/
theorem neg_ctrl_10_x64_wrong_cc_setle_signed_fails :
    let hi : UInt64 := UInt64.ofNat HALF64
    X64CC.be.eval (x64SubFlags (1 - 0) (hi - 0)) = true ∧
    X64CC.le.eval (x64SubFlags (1 - 0) (hi - 0)) = false := by
  decide

/-! ### Kernel-Checked Executable Positive Witnesses (Pure `decide`) -/

/-- Witness 1: Unsigned 64-bit inclusive boundary checks (`0`, `lo - 1`, `lo`, `mid`, `hi`, `hi + 1`, `U64_MAX`). -/
theorem witness_1_u64_unsigned_boundaries :
    fastRangeInclU64 0 10 20 = false ∧
    fastRangeInclU64 9 10 20 = false ∧
    fastRangeInclU64 10 10 20 = true ∧
    fastRangeInclU64 15 10 20 = true ∧
    fastRangeInclU64 20 10 20 = true ∧
    fastRangeInclU64 21 10 20 = false ∧
    fastRangeInclU64 U64_MAX 10 20 = false := by
  decide

/-- Witness 2: Unsigned 64-bit upper-extreme interval `[U64_MAX - 5, U64_MAX]`. -/
theorem witness_2_u64_top_extreme_interval :
    fastRangeInclU64 (U64_MAX - 6) (U64_MAX - 5) U64_MAX = false ∧
    fastRangeInclU64 (U64_MAX - 5) (U64_MAX - 5) U64_MAX = true ∧
    fastRangeInclU64 U64_MAX (U64_MAX - 5) U64_MAX = true ∧
    fastRangeInclU64 0 (U64_MAX - 5) U64_MAX = false := by
  decide

/-- Witness 3: Two's-complement signed interval straddling zero `[-100, +100]` checked
    by the EXACT SAME unsigned `(x - lo) ≤ (hi - lo)` operation! -/
theorem witness_3_signed_cross_zero_range :
    let lo : UInt64 := 0 - 100   -- `-100` in two's complement
    let hi : UInt64 := 100       -- `+100`
    fastRangeSignedInclU64 (0 - 101) lo hi = false ∧
    fastRangeSignedInclU64 (0 - 100) lo hi = true ∧
    fastRangeSignedInclU64 (0 - 1) lo hi = true ∧
    fastRangeSignedInclU64 0 lo hi = true ∧
    fastRangeSignedInclU64 100 lo hi = true ∧
    fastRangeSignedInclU64 101 lo hi = false := by
  decide

/-- Witness 4: Two's-complement full signed range `[INT64_MIN, INT64_MAX]` matches all values. -/
theorem witness_4_signed_full_i64_range :
    let lo : UInt64 := UInt64.ofNat HALF64       -- `-2^63`
    let hi : UInt64 := UInt64.ofNat (HALF64 - 1) -- `+2^63 - 1`
    fastRangeSignedInclU64 lo lo hi = true ∧
    fastRangeSignedInclU64 0 lo hi = true ∧
    fastRangeSignedInclU64 hi lo hi = true ∧
    fastRangeSignedInclU64 U64_MAX lo hi = true := by
  decide

/-- Witness 5: Half-open range `[10, 15)` exact boundary equivalence. -/
theorem witness_5_half_open_boundaries :
    fastRangeHalfOpenU64 9 10 15 = false ∧
    fastRangeHalfOpenU64 10 10 15 = true ∧
    fastRangeHalfOpenU64 14 10 15 = true ∧
    fastRangeHalfOpenU64 15 10 15 = false := by
  decide

/-- Witness 6: 6-arm boxed scrutinee match — naive reloads tag 6 times (`tagLoads = 6`),
    while `evalMatchOpt` loads the tag STRICTLY ONCE (`tagLoads = 1`) and returns the
    identical arm! -/
theorem witness_6_six_arm_tag_load_once_vs_naive :
    let h0 : Heap := [{ tag := tagInt, payload := 55, rc := 1 }]
    let m : MatchExpr :=
      { arms :=
          [ { pat := .tagEq tagUnit, armId := 0 },
            { pat := .tagEq tagBool, armId := 1 },
            { pat := .intRangeIncl 0 9, armId := 2 },
            { pat := .intRangeHalfOpen 10 30, armId := 3 },
            { pat := .intRangeIncl 30 50, armId := 4 },
            { pat := .intRangeIncl 51 60, armId := 5 } ]
        defaultArm := 99 }
    (evalMatchNaive m (.boxed 0) h0).map (fun r => (r.1, r.2.2.tagLoads)) = some (5, 6) ∧
    (evalMatchOpt m (.boxed 0) h0).map (fun r => (r.1, r.2.2.tagLoads)) = some (5, 1) := by
  decide

/-- Witness 7: Boxed scrutinee with overlapping ranges, `patOr`, and disjoint pure guard:
    naive, optimized, and compiled `MatchIR` all select arm `2` with `tagLoads = 1`! -/
theorem witness_7_overlap_or_guard_ir_parity :
    let h0 : Heap := [{ tag := tagInt, payload := 15, rc := 1 }]
    let m : MatchExpr :=
      { arms :=
          [ { pat := .intRangeIncl 0 20, guard := some .payloadEven, armId := 0 },
            { pat := .patOr (.intRangeIncl 0 10) (.intRangeIncl 12 14), armId := 1 },
            { pat := .intRangeIncl 10 25, guard := some (.payloadGe 15), armId := 2 } ]
        defaultArm := 99 }
    (evalMatchNaive m (.boxed 0) h0).map Prod.fst = some 2 ∧
    (evalMatchOpt m (.boxed 0) h0).map (fun r => (r.1, r.2.2.tagLoads)) = some (2, 1) ∧
    (evalCompiledMatchIR (compileMatchIR m) (.boxed 0) h0).map (fun r => (r.1, r.2.2.tagLoads)) = some (2, 1) ∧
    (compileMatchIR m).totalTagLoads = 1 := by
  decide

/-- Witness 8: x86-64 DOIT branchless `x64LowerRangeCheckU64` (`MOV; SUB; CMP; SETBE; MOVZX`)
    returns `1` inside `[10, 20]` and `0` outside, with `tagLoadCount = 0`. -/
theorem witness_8_x64_doit_range_check_exec :
    let mkSt (v : UInt64) : X64State := { regs := fun r => if r = 1 then v else 0xDEADBEEF, mem := [] }
    ((runX64 (mkSt 15) (x64LowerRangeCheckU64 0 1 10 20)).map (fun s => (s.regs 0, s.tagLoadCount))) = some (1, 0) ∧
    ((runX64 (mkSt 9)  (x64LowerRangeCheckU64 0 1 10 20)).map (fun s => (s.regs 0, s.tagLoadCount))) = some (0, 0) ∧
    ((runX64 (mkSt 21) (x64LowerRangeCheckU64 0 1 10 20)).map (fun s => (s.regs 0, s.tagLoadCount))) = some (0, 0) := by
  decide

/-- Witness 9: x86-64 DOIT branchless `x64LowerRangeOutsideU64` (`SETBE` dual `SETA`). -/
theorem witness_9_x64_doit_range_outside_exec :
    let mkSt (v : UInt64) : X64State := { regs := fun r => if r = 1 then v else 0, mem := [] }
    ((runX64 (mkSt 15) (x64LowerRangeOutsideU64 0 1 10 20)).map (fun s => s.regs 0)) = some 0 ∧
    ((runX64 (mkSt 9)  (x64LowerRangeOutsideU64 0 1 10 20)).map (fun s => s.regs 0)) = some 1 ∧
    ((runX64 (mkSt 21) (x64LowerRangeOutsideU64 0 1 10 20)).map (fun s => s.regs 0)) = some 1 := by
  decide

/-- Witness 10: x86-64 `x64MatchBoxedTagRanges` over 4 enum-tag range arms loads the
    tag from memory STRICTLY ONCE (`tagLoadCount = 1`) and selects arm `3`. -/
theorem witness_10_x64_boxed_tag_load_once_dispatch :
    let h0 : Heap := [{ tag := 18, payload := 0, rc := 1 }]
    let arms : List (UInt64 × UInt64 × ArmId) :=
      [(0, 4, 0), (5, 9, 1), (10, 15, 2), (16, 25, 3)]
    (x64MatchBoxedTagRanges 0 99 arms h0).map (fun r => (r.1, r.2.tagLoadCount)) = some (3, 1) := by
  decide

/-- Witness 11: Full `optimizeMatchPipeline` normalizes `[0, 10)` → `[0, 9]`, coalesces
    adjacent `[0, 9]` + `[10, 20]` (same `armId = 1`) → `[0, 20]`, prunes dead arm after
    `.wild`, and compiles to `CompiledMatchIR` with `totalTagLoads = 1`! -/
theorem witness_11_full_pipeline_normalize_coalesce_prune :
    let h0 : Heap := [{ tag := tagInt, payload := 14, rc := 1 }]
    let m : MatchExpr :=
      { arms :=
          [ { pat := .intRangeHalfOpen 0 10, armId := 1 },
            { pat := .intRangeIncl 10 20, armId := 1 },
            { pat := .wild, armId := 2 },
            { pat := .intRangeIncl 30 40, armId := 3 } ]
        defaultArm := 99 }
    let opt := optimizeMatchPipeline m
    let cm := compileMatchIR opt
    opt.arms.length = 2 ∧
    cm.totalTagLoads = 1 ∧
    (evalCompiledMatchIR cm (.boxed 0) h0).map (fun r => (r.1, r.2.2.tagLoads)) = some (1, 1) ∧
    (evalMatchNaive m (.boxed 0) h0).map Prod.fst = some 1 := by
  decide

/-- Witness 12: Unboxed scrutinee incurs ZERO heap tag loads (`tagLoads = 0`) even across
    multiple range arms. -/
theorem witness_12_unboxed_scrutinee_zero_tag_loads :
    let m : MatchExpr :=
      { arms :=
          [ { pat := .tagRange 0 3, armId := 0 },
            { pat := .tagRange 4 10, armId := 1 } ]
        defaultArm := 99 }
    (evalMatchOpt m (.unboxed 7 0) []).map (fun r => (r.1, r.2.2.tagLoads)) = some (1, 0) := by
  decide

end ZedVerify.PatternTagLoadOnceRangeSound

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.unsigned_range_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.unsigned_range_check_iff

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.signed_range_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.signed_range_check_iff

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.uint64_range_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.uint64_range_check_iff

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.uint64_signed_range_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.uint64_signed_range_check_iff

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.evalMatchOpt_tagLoads_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.evalMatchOpt_tagLoads_le_one

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.evalMatchOpt_sound_vs_naive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.evalMatchOpt_sound_vs_naive

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.compileMatchIR_totalTagLoads_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.compileMatchIR_totalTagLoads_le_one

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.evalCompiledMatchIR_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.evalCompiledMatchIR_sound

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.x64_range_check_u64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.x64_range_check_u64_sound

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.x64_signed_range_check_u64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.x64_signed_range_check_u64_sound

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.x64MatchBoxedTagRanges_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.x64MatchBoxedTagRanges_sound

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.pattern_tag_load_once_range_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.pattern_tag_load_once_range_pipeline_sound

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.neg_ctrl_5_mutating_guard_breaks_tag_hoist' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.neg_ctrl_5_mutating_guard_breaks_tag_hoist

/-- info: 'ZedVerify.PatternTagLoadOnceRangeSound.witness_11_full_pipeline_normalize_coalesce_prune' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PatternTagLoadOnceRangeSound.witness_11_full_pipeline_normalize_coalesce_prune
