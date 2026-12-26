/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  GPU Shared-Memory GF(2) XOR Bank-Swizzle Bijection & Zero 32-Bank Conflict Soundness
  (`zed/backend/gpu_full/tensor_tile_swizzle.zed`,
   `zed/backend/gpu_full/tensor_tile_emit.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptGpuXorBankSwizzleBijectionSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) establishing:

    Part 1 — GF(2) Bitwise Algebra & Power-of-2 Arithmetic Foundations
      - `and_two_pow_sub_one`, `and_seven_eq_mod_eight`, `and_31_eq_mod_32`
      - `xor_cancel_right`, `xor_cancel_left`, `xor_inj_right`, `xor_inj_left`
      - `xor_lt_two_pow`, `xor_mod_two_pow`, `xor_div_two_pow`
      - `add_mul_two_pow_xor_low`, `xor_preserves_div_two_pow`, `eq_of_add_mod_eq`

    Part 2 — Parameterized GF(2) XOR Tile Swizzle (`swizzleColB`, `swizzle2DB`, `swizzleLinB`)
      - Exact involution (`swizzleColB_invol`, `swizzle2DB_invol`)
      - Unconditional injectivity (`swizzleColB_inj`, `swizzle2DB_inj`)
      - In-bounds closure & full tile bijection on `rows × 2^k` whenever `B ≤ k`
      - Linear address bijection on `rows * 2^k` (`swizzleLinB_lt`, `swizzleLinB_inj`, `swizzleLinB_surj`)
      - Consecutive-row & consecutive-column modular bijectivity

    Part 3 — Concrete 8x8 & 32x32 Tile Swizzle Bijections (`(row, col) -> (row, col ^^^ (row &&& 7))`)
      - `swizzle8`, `swizzle32`, and `Fin`-indexed bijections on `Fin 8 × Fin 8` and `Fin 32 × Fin 32`
      - Involutive inverse, injectivity, surjectivity, and linear address bijections on `Fin 64` & `Fin 1024`

    Part 4 — 32-Bank Shared-Memory Model & Zero Bank Conflicts Along Row & Column Strides
      - 8x8 tile with `swizzle8` (`col ^^^ (row &&& 7)`) under 16-byte (`float4` / 4-bank-per-lane)
        32-bank layout: zero 32-bank conflicts along BOTH row strides and column strides
      - 32x32 tile with `swizzle8` (`col ^^^ (row &&& 7)`): zero 32-bank conflicts along full 32-element
        scalar row strides, 8-column `float4` row phases, and any 8 consecutive rows of `float4` column
        phases (covering all 32 banks)
      - 32x32 tile with `swizzle32` (`col ^^^ (row &&& 31)`): zero 32-bank conflicts along full 32-lane
        scalar row strides AND full 32-lane scalar column strides

    Part 5 — 1D CuTe `Swizzle<B, M, S>` Hardware Address Equivalence
      - `cuteSwizzle1D_invol` (disjoint bit-field guard `B ≤ S`)
      - `cuteSwizzle1D_eq_swizzleLinB` unifying 1D shift-mask-XOR with 2D tile coordinate XOR
      - Specializations for `Swizzle<3, 0, 3>` (8x8), `Swizzle<3, 0, 5>` (32x32 mask-7),
        `Swizzle<5, 0, 5>` (32x32 mask-31), and `Swizzle<3, 2, 3>` (32-col `float4` 128B rows)

    Part 6 — Concrete Decidable Validator Model & Master Composition Theorem
      - Concrete decidable configuration guard `SwizzleConfig.isValid` and executable conflict/bijection
        checkers matching `tensor_tile_swizzle.zed`
      - `master_gpu_xor_swizzle_sound` unifying all 8x8 and 32x32 bijection, involution, 32-bank
        conflict-freedom, and 1D CuTe equivalence guarantees

    Part 7 — Constructive Negative-Control Counterexample Theorems (7 counterexamples)
      - Proving that dropping XOR swizzle, weakening the 5-bit mask to 3 bits on 32-row scalar columns,
        relaxing power-of-2 tile width, exceeding column width with the mask, violating `B ≤ S`
        bit-field disjointness, or replacing GF(2) XOR with modular addition breaks soundness

    Part 8 — Kernel-Checked Executable Witnesses (`decide`)
      - Exhaustive finite checks for 8x8 (`swizzle8`) and 32x32 (`swizzle8` and `swizzle32`) tiles

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptGpuXorBankSwizzleBijectionSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptGpuXorBankSwizzleBijectionSound.lean
-/

namespace ZedVerify.OptGpuXorBankSwizzleBijectionSound

/-! ============================================================================
    Part 1: GF(2) Bitwise Algebra & Power-of-2 Arithmetic Foundations
    ============================================================================ -/

theorem and_two_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem and_seven_eq_mod_eight (x : Nat) : x &&& 7 = x % 8 := by
  simpa using and_two_pow_sub_one x 3

theorem and_31_eq_mod_32 (x : Nat) : x &&& 31 = x % 32 := by
  simpa using and_two_pow_sub_one x 5

theorem xor_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem xor_inj_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 : (a ^^^ c) ^^^ c = (b ^^^ c) ^^^ c := congrArg (· ^^^ c) h
  rwa [xor_cancel_right, xor_cancel_right] at h1

theorem xor_inj_left {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  have h1 : c ^^^ (c ^^^ a) = c ^^^ (c ^^^ b) := congrArg (c ^^^ ·) h
  rwa [xor_cancel_left, xor_cancel_left] at h1

theorem testBit_eq_false_of_lt {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

theorem xor_lt_two_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k := by
  have hlt : ∀ n x, (∀ i, n ≤ i → x.testBit i = false) → x < 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hxz : x = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [hx i (Nat.zero_le i), Nat.zero_testBit]
      omega
    | succ n ih =>
      intro x hx
      have hdiv : x / 2 < 2 ^ n := by
        apply ih
        intro i hi
        have hbit := hx (i + 1) (by omega)
        rwa [Nat.testBit_succ] at hbit
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
  apply hlt k (a ^^^ b)
  intro i hi
  rw [Nat.testBit_xor, testBit_eq_false_of_lt ha hi, testBit_eq_false_of_lt hb hi]
  rfl

theorem xor_mod_two_pow (a b k : Nat) :
    (a ^^^ b) % 2 ^ k = (a % 2 ^ k) ^^^ (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi]

theorem xor_div_two_pow (a b k : Nat) :
    (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_xor]

theorem xor_preserves_div_two_pow {a m k : Nat} (hm : m < 2 ^ k) :
    (a ^^^ m) / 2 ^ k = a / 2 ^ k := by
  rw [xor_div_two_pow, Nat.div_eq_of_lt hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.zero_testBit, Bool.xor_false]

theorem add_mul_two_pow_xor_low {q r m k : Nat} (hr : r < 2 ^ k) (hm : m < 2 ^ k) :
    (q * 2 ^ k + r) ^^^ m = q * 2 ^ k + (r ^^^ m) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : ((q * 2 ^ k + r) ^^^ m) / 2 ^ k = q := by
    rw [xor_preserves_div_two_pow hm, Nat.mul_comm q (2 ^ k), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : ((q * 2 ^ k + r) ^^^ m) % 2 ^ k = r ^^^ m := by
    rw [xor_mod_two_pow, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hm]
  have hrecomp := Nat.div_add_mod ((q * 2 ^ k + r) ^^^ m) (2 ^ k)
  rw [hdiv, hmod, Nat.mul_comm (2 ^ k) q] at hrecomp
  exact hrecomp.symm

theorem xor_shiftLeft_distrib (a b s : Nat) :
    (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hs : s ≤ i
  · simp [hs]
  · simp [hs]

/-- Two offsets `k1, k2 < m` shifted by the same base `r0` that agree modulo `m` must be equal. -/
theorem eq_of_add_mod_eq {m r0 k1 k2 : Nat} (hk1 : k1 < m) (hk2 : k2 < m)
    (h : (r0 + k1) % m = (r0 + k2) % m) : k1 = k2 := by
  have h1 := Nat.div_add_mod (r0 + k1) m
  have h2 := Nat.div_add_mod (r0 + k2) m
  have hq : (r0 + k1) / m = (r0 + k2) / m := by
    rcases Nat.lt_trichotomy ((r0 + k1) / m) ((r0 + k2) / m) with hlt | heq | hgt
    · have hle : m * ((r0 + k1) / m + 1) ≤ m * ((r0 + k2) / m) :=
        Nat.mul_le_mul_left m hlt
      rw [Nat.mul_succ] at hle
      omega
    · exact heq
    · have hle : m * ((r0 + k2) / m + 1) ≤ m * ((r0 + k1) / m) :=
        Nat.mul_le_mul_left m hgt
      rw [Nat.mul_succ] at hle
      omega
  rw [hq, h] at h1
  omega

/-! ============================================================================
    Part 2: Parameterized GF(2) XOR Tile Swizzle & General Bijection / Involution
    ============================================================================ -/

/-- Parameterized GF(2) XOR column swizzle: `col ^^^ (row &&& (2^B - 1))`. -/
def swizzleColB (B row col : Nat) : Nat :=
  col ^^^ (row &&& (2 ^ B - 1))

/-- Parameterized 2D tile coordinate swizzle: `(row, col) -> (row, col ^^^ (row &&& (2^B - 1)))`. -/
def swizzle2DB (B : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.1, swizzleColB B p.1 p.2)

/-- Row-major linear element address inside a tile with `cols` columns per row. -/
def linAddr (cols row col : Nat) : Nat :=
  row * cols + col

/-- Swizzled linear element address for `(row, col)` under `B`-bit row-XOR swizzle. -/
def swizzleLinB (B cols row col : Nat) : Nat :=
  linAddr cols row (swizzleColB B row col)

theorem swizzleColB_eq_mod (B row col : Nat) :
    swizzleColB B row col = col ^^^ (row % 2 ^ B) := by
  unfold swizzleColB
  rw [and_two_pow_sub_one]

/-- Column swizzle is an exact GF(2) involution for every `B`, `row`, `col`. -/
theorem swizzleColB_invol (B row col : Nat) :
    swizzleColB B row (swizzleColB B row col) = col := by
  unfold swizzleColB
  exact xor_cancel_right col (row &&& (2 ^ B - 1))

/-- 2D tile swizzle is an exact GF(2) involution on `Nat × Nat`. -/
theorem swizzle2DB_invol (B : Nat) (p : Nat × Nat) :
    swizzle2DB B (swizzle2DB B p) = p := by
  cases p with
  | mk r c =>
    unfold swizzle2DB
    simp [swizzleColB_invol]

/-- Column swizzle is unconditionally injective in `col` for any fixed `row`. -/
theorem swizzleColB_inj {B row c1 c2 : Nat}
    (h : swizzleColB B row c1 = swizzleColB B row c2) : c1 = c2 :=
  xor_inj_right h

/-- 2D tile swizzle is unconditionally injective on `Nat × Nat`. -/
theorem swizzle2DB_inj {B : Nat} {p1 p2 : Nat × Nat}
    (h : swizzle2DB B p1 = swizzle2DB B p2) : p1 = p2 := by
  have h1 := congrArg (swizzle2DB B) h
  rwa [swizzle2DB_invol, swizzle2DB_invol] at h1

/-- In-bounds closure: when `B ≤ k` and `col < 2^k`, `swizzleColB B row col < 2^k`. -/
theorem swizzleColB_lt {B k row col : Nat} (hBk : B ≤ k) (hc : col < 2 ^ k) :
    swizzleColB B row col < 2 ^ k := by
  rw [swizzleColB_eq_mod]
  have hrm : row % 2 ^ B < 2 ^ B := Nat.mod_lt row (Nat.two_pow_pos B)
  have hrmk : row % 2 ^ B < 2 ^ k :=
    Nat.lt_of_lt_of_le hrm (Nat.pow_le_pow_right (by omega) hBk)
  exact xor_lt_two_pow hc hrmk

/-- In-bounds closure for 2D tile coordinates on `rows × 2^k` whenever `B ≤ k`. -/
theorem swizzle2DB_in_bounds {B k rows : Nat} (hBk : B ≤ k) {p : Nat × Nat}
    (hr : p.1 < rows) (hc : p.2 < 2 ^ k) :
    (swizzle2DB B p).1 < rows ∧ (swizzle2DB B p).2 < 2 ^ k :=
  ⟨hr, swizzleColB_lt hBk hc⟩

/-- Surjectivity onto `rows × 2^k` with explicit involutive preimage `swizzle2DB B`. -/
theorem swizzle2DB_surj {B k rows : Nat} (hBk : B ≤ k) {q : Nat × Nat}
    (hr : q.1 < rows) (hc : q.2 < 2 ^ k) :
    ∃ p : Nat × Nat, p.1 < rows ∧ p.2 < 2 ^ k ∧ swizzle2DB B p = q :=
  ⟨swizzle2DB B q, hr, swizzleColB_lt hBk hc, swizzle2DB_invol B q⟩

/-- Swizzled linear address stays strictly within `rows * 2^k` whenever `B ≤ k`. -/
theorem swizzleLinB_lt {B k rows row col : Nat} (hBk : B ≤ k)
    (hr : row < rows) (hc : col < 2 ^ k) :
    swizzleLinB B (2 ^ k) row col < rows * 2 ^ k := by
  unfold swizzleLinB linAddr
  have hsc : swizzleColB B row col < 2 ^ k := swizzleColB_lt hBk hc
  have h1 : (row + 1) * 2 ^ k ≤ rows * 2 ^ k :=
    Nat.mul_le_mul_right (2 ^ k) hr
  have h2 : row * 2 ^ k + swizzleColB B row col < (row + 1) * 2 ^ k := by
    rw [Nat.succ_mul]
    omega
  exact Nat.lt_of_lt_of_le h2 h1

/-- Swizzled linear address is injective on `Nat × Fin (2^k)` whenever `B ≤ k`. -/
theorem swizzleLinB_inj {B k r1 c1 r2 c2 : Nat} (hBk : B ≤ k)
    (hc1 : c1 < 2 ^ k) (hc2 : c2 < 2 ^ k)
    (h : swizzleLinB B (2 ^ k) r1 c1 = swizzleLinB B (2 ^ k) r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold swizzleLinB linAddr at h
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsc1 : swizzleColB B r1 c1 < 2 ^ k := swizzleColB_lt hBk hc1
  have hsc2 : swizzleColB B r2 c2 < 2 ^ k := swizzleColB_lt hBk hc2
  have hr : r1 = r2 := by
    have hdiv := congrArg (· / 2 ^ k) h
    rw [Nat.mul_comm r1 (2 ^ k), Nat.mul_comm r2 (2 ^ k),
        Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hsc1, Nat.div_eq_of_lt hsc2,
        Nat.add_zero, Nat.add_zero] at hdiv
    exact hdiv
  subst hr
  have hsc : swizzleColB B r1 c1 = swizzleColB B r1 c2 := by omega
  exact ⟨rfl, swizzleColB_inj hsc⟩

/-- Swizzled linear address is surjective onto `[0, rows * 2^k)` whenever `B ≤ k`. -/
theorem swizzleLinB_surj {B k rows addr : Nat} (hBk : B ≤ k)
    (ha : addr < rows * 2 ^ k) :
    ∃ r c, r < rows ∧ c < 2 ^ k ∧ swizzleLinB B (2 ^ k) r c = addr := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let r := addr / 2 ^ k
  let c' := addr % 2 ^ k
  have hr : r < rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc' : c' < 2 ^ k := Nat.mod_lt addr hpos
  let c := swizzleColB B r c'
  have hc : c < 2 ^ k := swizzleColB_lt hBk hc'
  refine ⟨r, c, hr, hc, ?_⟩
  unfold swizzleLinB linAddr
  change r * 2 ^ k + swizzleColB B r (swizzleColB B r c') = addr
  rw [swizzleColB_invol]
  have hdm := Nat.div_add_mod addr (2 ^ k)
  rw [Nat.mul_comm] at hdm
  exact hdm

/-- Modular column-stride injectivity: if two rows produce the same `mod 2^B` swizzled column
    for a fixed `col`, then the two rows are congruent modulo `2^B`. -/
theorem swizzleColB_row_inj_mod {B r1 r2 col : Nat}
    (h : swizzleColB B r1 col % 2 ^ B = swizzleColB B r2 col % 2 ^ B) :
    r1 % 2 ^ B = r2 % 2 ^ B := by
  rw [swizzleColB_eq_mod, swizzleColB_eq_mod, xor_mod_two_pow, xor_mod_two_pow] at h
  simp only [Nat.mod_mod] at h
  exact xor_inj_left h

/-- Any `2^B` consecutive rows `r0 + k` (`k < 2^B`) at a fixed column map to pairwise distinct
    residues modulo `2^B` (works for both aligned and unaligned row windows). -/
theorem swizzleColB_consecutive_rows_distinct {B r0 k1 k2 col : Nat}
    (hk1 : k1 < 2 ^ B) (hk2 : k2 < 2 ^ B) (hne : k1 ≠ k2) :
    swizzleColB B (r0 + k1) col % 2 ^ B ≠ swizzleColB B (r0 + k2) col % 2 ^ B := by
  intro heq
  exact hne (eq_of_add_mod_eq hk1 hk2 (swizzleColB_row_inj_mod heq))

/-- Column-stride distinctness on `[0, 2^B)`: distinct rows `< 2^B` at a fixed column map to
    distinct residues modulo `2^B`. -/
theorem swizzleColB_rows_lt_distinct {B r1 r2 col : Nat}
    (hr1 : r1 < 2 ^ B) (hr2 : r2 < 2 ^ B) (hne : r1 ≠ r2) :
    swizzleColB B r1 col % 2 ^ B ≠ swizzleColB B r2 col % 2 ^ B := by
  have h := swizzleColB_consecutive_rows_distinct (B := B) (r0 := 0) (col := col) hr1 hr2 hne
  simpa using h

/-- Row-stride modular injectivity: if two columns produce the same `mod 2^B` swizzled column
    for a fixed `row`, then the two columns are congruent modulo `2^B`. -/
theorem swizzleColB_col_inj_mod {B row c1 c2 : Nat}
    (h : swizzleColB B row c1 % 2 ^ B = swizzleColB B row c2 % 2 ^ B) :
    c1 % 2 ^ B = c2 % 2 ^ B := by
  rw [swizzleColB_eq_mod, swizzleColB_eq_mod, xor_mod_two_pow, xor_mod_two_pow] at h
  simp only [Nat.mod_mod] at h
  exact xor_inj_right h

/-- Any `2^B` consecutive columns `c0 + k` (`k < 2^B`) in a fixed row map to pairwise distinct
    residues modulo `2^B`. -/
theorem swizzleColB_consecutive_cols_distinct {B row c0 k1 k2 : Nat}
    (hk1 : k1 < 2 ^ B) (hk2 : k2 < 2 ^ B) (hne : k1 ≠ k2) :
    swizzleColB B row (c0 + k1) % 2 ^ B ≠ swizzleColB B row (c0 + k2) % 2 ^ B := by
  intro heq
  exact hne (eq_of_add_mod_eq hk1 hk2 (swizzleColB_col_inj_mod heq))

/-! ============================================================================
    Part 3: Concrete 8x8 & 32x32 XOR Swizzle Bijections
            `(row, col) -> (row, col ^^^ (row &&& 7))` and `mask = 31`
    ============================================================================ -/

/-- Exact GF(2) 3-bit shared-memory XOR column swizzle: `col ^^^ (row &&& 7)`. -/
def swizzle8Col (row col : Nat) : Nat :=
  col ^^^ (row &&& 7)

/-- Exact GF(2) 3-bit shared-memory XOR 2D tile swizzle: `(row, col) -> (row, col ^^^ (row &&& 7))`. -/
def swizzle8 (p : Nat × Nat) : Nat × Nat :=
  (p.1, swizzle8Col p.1 p.2)

/-- Exact GF(2) 5-bit shared-memory XOR column swizzle: `col ^^^ (row &&& 31)` (full 32-row scalar). -/
def swizzle32Col (row col : Nat) : Nat :=
  col ^^^ (row &&& 31)

/-- Exact GF(2) 5-bit shared-memory XOR 2D tile swizzle: `(row, col) -> (row, col ^^^ (row &&& 31))`. -/
def swizzle32 (p : Nat × Nat) : Nat × Nat :=
  (p.1, swizzle32Col p.1 p.2)

theorem swizzle8Col_eq_swizzleColB (row col : Nat) :
    swizzle8Col row col = swizzleColB 3 row col := rfl

theorem swizzle8_eq_swizzle2DB (p : Nat × Nat) :
    swizzle8 p = swizzle2DB 3 p := rfl

theorem swizzle32Col_eq_swizzleColB (row col : Nat) :
    swizzle32Col row col = swizzleColB 5 row col := rfl

theorem swizzle32_eq_swizzle2DB (p : Nat × Nat) :
    swizzle32 p = swizzle2DB 5 p := rfl

/-- `swizzle8` is an exact involution on `Nat × Nat`. -/
theorem swizzle8_invol (p : Nat × Nat) : swizzle8 (swizzle8 p) = p :=
  swizzle2DB_invol 3 p

/-- `swizzle32` is an exact involution on `Nat × Nat`. -/
theorem swizzle32_invol (p : Nat × Nat) : swizzle32 (swizzle32 p) = p :=
  swizzle2DB_invol 5 p

/-- `Fin 8 × Fin 8` typed bijection for `(row, col) -> (row, col ^^^ (row &&& 7))`. -/
def swizzle8Tile8 (p : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  (p.1, ⟨swizzle8Col p.1.val p.2.val, swizzleColB_lt (B := 3) (k := 3) (by omega) p.2.isLt⟩)

theorem swizzle8Tile8_invol (p : Fin 8 × Fin 8) :
    swizzle8Tile8 (swizzle8Tile8 p) = p := by
  cases p with
  | mk r c =>
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact swizzleColB_invol 3 r.val c.val

theorem swizzle8Tile8_inj {p1 p2 : Fin 8 × Fin 8}
    (h : swizzle8Tile8 p1 = swizzle8Tile8 p2) : p1 = p2 := by
  have h1 := congrArg swizzle8Tile8 h
  rwa [swizzle8Tile8_invol, swizzle8Tile8_invol] at h1

theorem swizzle8Tile8_surj (q : Fin 8 × Fin 8) :
    ∃ p : Fin 8 × Fin 8, swizzle8Tile8 p = q :=
  ⟨swizzle8Tile8 q, swizzle8Tile8_invol q⟩

/-- `Fin 32 × Fin 32` typed bijection for `(row, col) -> (row, col ^^^ (row &&& 7))`. -/
def swizzle8Tile32 (p : Fin 32 × Fin 32) : Fin 32 × Fin 32 :=
  (p.1, ⟨swizzle8Col p.1.val p.2.val, swizzleColB_lt (B := 3) (k := 5) (by omega) p.2.isLt⟩)

theorem swizzle8Tile32_invol (p : Fin 32 × Fin 32) :
    swizzle8Tile32 (swizzle8Tile32 p) = p := by
  cases p with
  | mk r c =>
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact swizzleColB_invol 3 r.val c.val

theorem swizzle8Tile32_inj {p1 p2 : Fin 32 × Fin 32}
    (h : swizzle8Tile32 p1 = swizzle8Tile32 p2) : p1 = p2 := by
  have h1 := congrArg swizzle8Tile32 h
  rwa [swizzle8Tile32_invol, swizzle8Tile32_invol] at h1

theorem swizzle8Tile32_surj (q : Fin 32 × Fin 32) :
    ∃ p : Fin 32 × Fin 32, swizzle8Tile32 p = q :=
  ⟨swizzle8Tile32 q, swizzle8Tile32_invol q⟩

/-- `Fin 32 × Fin 32` typed bijection for `(row, col) -> (row, col ^^^ (row &&& 31))`. -/
def swizzle32Tile32 (p : Fin 32 × Fin 32) : Fin 32 × Fin 32 :=
  (p.1, ⟨swizzle32Col p.1.val p.2.val, swizzleColB_lt (B := 5) (k := 5) (by omega) p.2.isLt⟩)

theorem swizzle32Tile32_invol (p : Fin 32 × Fin 32) :
    swizzle32Tile32 (swizzle32Tile32 p) = p := by
  cases p with
  | mk r c =>
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact swizzleColB_invol 5 r.val c.val

theorem swizzle32Tile32_inj {p1 p2 : Fin 32 × Fin 32}
    (h : swizzle32Tile32 p1 = swizzle32Tile32 p2) : p1 = p2 := by
  have h1 := congrArg swizzle32Tile32 h
  rwa [swizzle32Tile32_invol, swizzle32Tile32_invol] at h1

theorem swizzle32Tile32_surj (q : Fin 32 × Fin 32) :
    ∃ p : Fin 32 × Fin 32, swizzle32Tile32 p = q :=
  ⟨swizzle32Tile32 q, swizzle32Tile32_invol q⟩

/-- Linear bijection of `swizzle8` on 8x8 tile (`Fin 64`). -/
theorem swizzle8_lin_8x8_bijective :
    (∀ r c, r < 8 → c < 8 → swizzleLinB 3 8 r c < 64) ∧
    (∀ r1 c1 r2 c2, c1 < 8 → c2 < 8 →
      swizzleLinB 3 8 r1 c1 = swizzleLinB 3 8 r2 c2 → r1 = r2 ∧ c1 = c2) ∧
    (∀ addr, addr < 64 → ∃ r c, r < 8 ∧ c < 8 ∧ swizzleLinB 3 8 r c = addr) :=
  ⟨fun _ _ hr hc => swizzleLinB_lt (B := 3) (k := 3) (rows := 8) (by omega) hr hc,
   fun _ _ _ _ hc1 hc2 h => swizzleLinB_inj (B := 3) (k := 3) (by omega) hc1 hc2 h,
   fun _ ha => swizzleLinB_surj (B := 3) (k := 3) (rows := 8) (by omega) ha⟩

/-- Linear bijection of `swizzle8` on 32x32 tile (`Fin 1024`). -/
theorem swizzle8_lin_32x32_bijective :
    (∀ r c, r < 32 → c < 32 → swizzleLinB 3 32 r c < 1024) ∧
    (∀ r1 c1 r2 c2, c1 < 32 → c2 < 32 →
      swizzleLinB 3 32 r1 c1 = swizzleLinB 3 32 r2 c2 → r1 = r2 ∧ c1 = c2) ∧
    (∀ addr, addr < 1024 → ∃ r c, r < 32 ∧ c < 32 ∧ swizzleLinB 3 32 r c = addr) :=
  ⟨fun _ _ hr hc => swizzleLinB_lt (B := 3) (k := 5) (rows := 32) (by omega) hr hc,
   fun _ _ _ _ hc1 hc2 h => swizzleLinB_inj (B := 3) (k := 5) (by omega) hc1 hc2 h,
   fun _ ha => swizzleLinB_surj (B := 3) (k := 5) (rows := 32) (by omega) ha⟩

/-- Linear bijection of `swizzle32` on 32x32 tile (`Fin 1024`). -/
theorem swizzle32_lin_32x32_bijective :
    (∀ r c, r < 32 → c < 32 → swizzleLinB 5 32 r c < 1024) ∧
    (∀ r1 c1 r2 c2, c1 < 32 → c2 < 32 →
      swizzleLinB 5 32 r1 c1 = swizzleLinB 5 32 r2 c2 → r1 = r2 ∧ c1 = c2) ∧
    (∀ addr, addr < 1024 → ∃ r c, r < 32 ∧ c < 32 ∧ swizzleLinB 5 32 r c = addr) :=
  ⟨fun _ _ hr hc => swizzleLinB_lt (B := 5) (k := 5) (rows := 32) (by omega) hr hc,
   fun _ _ _ _ hc1 hc2 h => swizzleLinB_inj (B := 5) (k := 5) (by omega) hc1 hc2 h,
   fun _ ha => swizzleLinB_surj (B := 5) (k := 5) (rows := 32) (by omega) ha⟩

/-! ============================================================================
    Part 4: 32-Bank Shared-Memory Hardware Model & Zero-Conflict Proofs
            Along Both Row and Column Strides
    ============================================================================ -/

/-- Hardware 32-bank shared memory bank index (4-byte word address modulo 32 banks). -/
def smemBank32 (wordAddr : Nat) : Nat :=
  wordAddr % 32

/-- 32-bank hardware bank index for a 16-byte (`float4` / 4-bank) vectorized element at
    `(row, col)` and sub-word bank lane `lane ∈ {0, 1, 2, 3}` under `swizzle8`. -/
def smemBank32Vec4 (cols row col lane : Nat) : Nat :=
  smemBank32 (swizzleLinB 3 cols row col * 4 + lane)

/-- 32-bank hardware bank index for a 4-byte (`f32`) scalar element under `swizzleColB B`. -/
def smemBank32Scalar (B cols row col : Nat) : Nat :=
  smemBank32 (swizzleLinB B cols row col)

/-- On an 8-column tile of 16-byte (`float4`, 4-bank) elements, each row occupies exactly
    `8 * 4 = 32` banks (128 bytes), so `row * 8 * 4 ≡ 0 (mod 32)`. -/
theorem smemBank32Vec4_eq_8cols (row col lane : Nat) (hl : lane < 4) :
    smemBank32Vec4 8 row col lane = (swizzle8Col row col % 8) * 4 + lane := by
  unfold smemBank32Vec4 smemBank32 swizzleLinB linAddr swizzle8Col swizzleColB
  have h1 : (row * 8 + (col ^^^ (row &&& 7))) * 4 + lane =
      row * 32 + ((col ^^^ (row &&& 7)) * 4 + lane) := by omega
  rw [h1, Nat.mul_add_mod_self_right]
  have h2 : (col ^^^ (row &&& 7)) * 4 + lane =
      ((col ^^^ (row &&& 7)) / 8) * 32 + ((col ^^^ (row &&& 7)) % 8 * 4 + lane) := by
    have hdm := Nat.div_add_mod (col ^^^ (row &&& 7)) 8
    omega
  rw [h2, Nat.mul_add_mod_self_right]
  have hmod8 : (col ^^^ (row &&& 7)) % 8 < 8 := Nat.mod_lt _ (by omega)
  exact Nat.mod_eq_of_lt (by omega)

/-- On a 32-column tile of 16-byte (`float4`, 4-bank) elements, each row occupies `32 * 4 = 128`
    banks (`4 * 32`), so `row * 32 * 4 ≡ 0 (mod 32)` as well. -/
theorem smemBank32Vec4_eq_32cols (row col lane : Nat) (hl : lane < 4) :
    smemBank32Vec4 32 row col lane = (swizzle8Col row col % 8) * 4 + lane := by
  unfold smemBank32Vec4 smemBank32 swizzleLinB linAddr swizzle8Col swizzleColB
  have h1 : (row * 32 + (col ^^^ (row &&& 7))) * 4 + lane =
      (row * 4) * 32 + ((col ^^^ (row &&& 7)) * 4 + lane) := by omega
  rw [h1, Nat.mul_add_mod_self_right]
  have h2 : (col ^^^ (row &&& 7)) * 4 + lane =
      ((col ^^^ (row &&& 7)) / 8) * 32 + ((col ^^^ (row &&& 7)) % 8 * 4 + lane) := by
    have hdm := Nat.div_add_mod (col ^^^ (row &&& 7)) 8
    omega
  rw [h2, Nat.mul_add_mod_self_right]
  have hmod8 : (col ^^^ (row &&& 7)) % 8 < 8 := Nat.mod_lt _ (by omega)
  exact Nat.mod_eq_of_lt (by omega)

/-- On a 32-column scalar `f32` tile, `row * 32 ≡ 0 (mod 32)`, so the 32-bank index depends
    strictly on `swizzleColB B row col % 32`. -/
theorem smemBank32Scalar_eq_32cols (B row col : Nat) :
    smemBank32Scalar B 32 row col = swizzleColB B row col % 32 := by
  unfold smemBank32Scalar smemBank32 swizzleLinB linAddr
  exact Nat.mul_add_mod_self_right row 32 (swizzleColB B row col)

/-- **8x8 Tile Row-Stride Zero 32-Bank Conflicts (`swizzle8`)**:
    Along any fixed row, all 8 `float4` columns × 4 sub-word lanes = 32 banks are pairwise distinct. -/
theorem swizzle8_8x8_row_zero_bank_conflicts (row c1 c2 l1 l2 : Nat)
    (hc1 : c1 < 8) (hc2 : c2 < 8) (hl1 : l1 < 4) (hl2 : l2 < 4)
    (hne : (c1, l1) ≠ (c2, l2)) :
    smemBank32Vec4 8 row c1 l1 ≠ smemBank32Vec4 8 row c2 l2 := by
  rw [smemBank32Vec4_eq_8cols row c1 l1 hl1, smemBank32Vec4_eq_8cols row c2 l2 hl2]
  intro heq
  have hl : l1 = l2 := by omega
  have hgrp : swizzle8Col row c1 % 8 = swizzle8Col row c2 % 8 := by omega
  have hcmod : c1 % 8 = c2 % 8 := swizzleColB_col_inj_mod (B := 3) hgrp
  rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hcmod
  exact hne (Prod.ext hcmod hl)

/-- **8x8 Tile Column-Stride Zero 32-Bank Conflicts (`swizzle8`)**:
    Along any fixed column, all 8 `float4` rows × 4 sub-word lanes = 32 banks are pairwise distinct. -/
theorem swizzle8_8x8_col_zero_bank_conflicts (col r1 r2 l1 l2 : Nat)
    (hr1 : r1 < 8) (hr2 : r2 < 8) (hl1 : l1 < 4) (hl2 : l2 < 4)
    (hne : (r1, l1) ≠ (r2, l2)) :
    smemBank32Vec4 8 r1 col l1 ≠ smemBank32Vec4 8 r2 col l2 := by
  rw [smemBank32Vec4_eq_8cols r1 col l1 hl1, smemBank32Vec4_eq_8cols r2 col l2 hl2]
  intro heq
  have hl : l1 = l2 := by omega
  have hgrp : swizzle8Col r1 col % 8 = swizzle8Col r2 col % 8 := by omega
  have hrmod : r1 % 8 = r2 % 8 := swizzleColB_row_inj_mod (B := 3) hgrp
  rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hrmod
  exact hne (Prod.ext hrmod hl)

/-- **32x32 Tile Scalar Row-Stride Zero 32-Bank Conflicts (`swizzle8`)**:
    Along any fixed row, all 32 scalar `f32` columns map to pairwise distinct banks in `0..31`. -/
theorem swizzle8_32x32_scalar_row_zero_bank_conflicts (row c1 c2 : Nat)
    (hc1 : c1 < 32) (hc2 : c2 < 32) (hne : c1 ≠ c2) :
    smemBank32Scalar 3 32 row c1 ≠ smemBank32Scalar 3 32 row c2 := by
  rw [smemBank32Scalar_eq_32cols, smemBank32Scalar_eq_32cols]
  have hlt1 : swizzleColB 3 row c1 < 32 := swizzleColB_lt (B := 3) (k := 5) (by omega) hc1
  have hlt2 : swizzleColB 3 row c2 < 32 := swizzleColB_lt (B := 3) (k := 5) (by omega) hc2
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  intro heq
  exact hne (swizzleColB_inj heq)

/-- **32x32 Tile `float4` Row-Phase Zero 32-Bank Conflicts (`swizzle8`)**:
    Along any fixed row and any 8 consecutive `float4` columns `c0 + k` (`k < 8`, `l < 4`),
    all 32 banks are pairwise distinct. -/
theorem swizzle8_32x32_vec4_row_phase_zero_bank_conflicts (row c0 k1 k2 l1 l2 : Nat)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hl1 : l1 < 4) (hl2 : l2 < 4)
    (hne : (k1, l1) ≠ (k2, l2)) :
    smemBank32Vec4 32 row (c0 + k1) l1 ≠ smemBank32Vec4 32 row (c0 + k2) l2 := by
  rw [smemBank32Vec4_eq_32cols row (c0 + k1) l1 hl1,
      smemBank32Vec4_eq_32cols row (c0 + k2) l2 hl2]
  intro heq
  have hl : l1 = l2 := by omega
  have hgrp : swizzle8Col row (c0 + k1) % 8 = swizzle8Col row (c0 + k2) % 8 := by omega
  by_cases hk : k1 = k2
  · exact hne (Prod.ext hk hl)
  · exact swizzleColB_consecutive_cols_distinct (B := 3) (row := row) (c0 := c0) hk1 hk2 hk hgrp

/-- **32x32 Tile `float4` Column-Phase Zero 32-Bank Conflicts (`swizzle8`)**:
    Along any fixed column and any 8 consecutive rows `r0 + k` (`k < 8`, `l < 4`),
    all 32 banks in the 128-byte `float4` column phase are pairwise distinct. -/
theorem swizzle8_32x32_vec4_col_phase_zero_bank_conflicts (col r0 k1 k2 l1 l2 : Nat)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hl1 : l1 < 4) (hl2 : l2 < 4)
    (hne : (k1, l1) ≠ (k2, l2)) :
    smemBank32Vec4 32 (r0 + k1) col l1 ≠ smemBank32Vec4 32 (r0 + k2) col l2 := by
  rw [smemBank32Vec4_eq_32cols (r0 + k1) col l1 hl1,
      smemBank32Vec4_eq_32cols (r0 + k2) col l2 hl2]
  intro heq
  have hl : l1 = l2 := by omega
  have hgrp : swizzle8Col (r0 + k1) col % 8 = swizzle8Col (r0 + k2) col % 8 := by omega
  by_cases hk : k1 = k2
  · exact hne (Prod.ext hk hl)
  · exact swizzleColB_consecutive_rows_distinct (B := 3) (r0 := r0) (col := col) hk1 hk2 hk hgrp

/-- **32x32 Tile Scalar 8-Row Column-Window Zero 32-Bank Conflicts (`swizzle8`)**:
    Along any fixed column and any 8 consecutive rows `r0 + k` (`k < 8`), `swizzle8` maps all
    8 scalar `f32` loads to pairwise distinct banks in `0..31`. -/
theorem swizzle8_32x32_scalar_col_8row_zero_bank_conflicts (col r0 k1 k2 : Nat)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hne : k1 ≠ k2) :
    smemBank32Scalar 3 32 (r0 + k1) col ≠ smemBank32Scalar 3 32 (r0 + k2) col := by
  rw [smemBank32Scalar_eq_32cols, smemBank32Scalar_eq_32cols]
  intro heq
  have hmod8 : swizzleColB 3 (r0 + k1) col % 8 = swizzleColB 3 (r0 + k2) col % 8 := by
    have h1 := congrArg (· % 8) heq
    have h32 : ∀ x, (x % 32) % 8 = x % 8 := fun x => Nat.mod_mod_of_dvd x (by decide : 8 ∣ 32)
    rwa [h32, h32] at h1
  exact swizzleColB_consecutive_rows_distinct (B := 3) (r0 := r0) (col := col) hk1 hk2 hne hmod8

/-- **32x32 Tile Full-Warp (32-Lane) Scalar Row-Stride Zero 32-Bank Conflicts (`swizzle32`)**:
    Along any fixed row, all 32 scalar `f32` columns map to pairwise distinct banks in `0..31`. -/
theorem swizzle32_32x32_row_zero_bank_conflicts (row c1 c2 : Nat)
    (hc1 : c1 < 32) (hc2 : c2 < 32) (hne : c1 ≠ c2) :
    smemBank32Scalar 5 32 row c1 ≠ smemBank32Scalar 5 32 row c2 := by
  rw [smemBank32Scalar_eq_32cols, smemBank32Scalar_eq_32cols]
  have hlt1 : swizzleColB 5 row c1 < 32 := swizzleColB_lt (B := 5) (k := 5) (by omega) hc1
  have hlt2 : swizzleColB 5 row c2 < 32 := swizzleColB_lt (B := 5) (k := 5) (by omega) hc2
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  intro heq
  exact hne (swizzleColB_inj heq)

/-- **32x32 Tile Full-Warp (32-Lane) Scalar Column-Stride Zero 32-Bank Conflicts (`swizzle32`)**:
    Along any fixed column, all 32 scalar `f32` rows map to pairwise distinct banks in `0..31`. -/
theorem swizzle32_32x32_col_zero_bank_conflicts (col r1 r2 : Nat)
    (hr1 : r1 < 32) (hr2 : r2 < 32) (hne : r1 ≠ r2) :
    smemBank32Scalar 5 32 r1 col ≠ smemBank32Scalar 5 32 r2 col := by
  rw [smemBank32Scalar_eq_32cols, smemBank32Scalar_eq_32cols]
  exact swizzleColB_rows_lt_distinct (B := 5) (col := col) hr1 hr2 hne

/-! ============================================================================
    Part 5: 1D CuTe `Swizzle<B, M, S>` Hardware Address Equivalence
    ============================================================================ -/

/-- 1D CuTe `Swizzle<B, M, S>` hardware formula:
    `addr ^^^ ((addr >>> S) &&& ((2^B - 1) <<< M))`. -/
def cuteSwizzle1D (B M S addr : Nat) : Nat :=
  addr ^^^ ((addr >>> S) &&& ((2 ^ B - 1) <<< M))

/-- The shifted mask bit-field `((addr >>> S) &&& ((2^B - 1) <<< M))` is zero at every bit
    `i ≥ M + B`. -/
theorem cuteSwizzleMask_testBit_ge (B M S addr i : Nat) (hi : M + B ≤ i) :
    ((addr >>> S) &&& ((2 ^ B - 1) <<< M)).testBit i = false := by
  rw [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hm : M ≤ i
  · have hge : B ≤ i - M := by omega
    have hlt : 2 ^ B - 1 < 2 ^ B := Nat.sub_lt (Nat.two_pow_pos B) (by omega)
    simp [hm, testBit_eq_false_of_lt hlt hge]
  · simp [hm]

/-- Under the disjoint bit-field guard `B ≤ S`, the source bits `[M+S, M+S+B)` are strictly
    above the modified destination bits `[M, M+B)`, so `cuteSwizzle1D B M S` is an involution. -/
theorem cuteSwizzle1D_invol {B M S : Nat} (hBS : B ≤ S) (addr : Nat) :
    cuteSwizzle1D B M S (cuteSwizzle1D B M S addr) = addr := by
  unfold cuteSwizzle1D
  have hsrc : ((addr ^^^ ((addr >>> S) &&& ((2 ^ B - 1) <<< M))) >>> S) &&&
      ((2 ^ B - 1) <<< M) = (addr >>> S) &&& ((2 ^ B - 1) <<< M) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_xor]
    by_cases hm : ((2 ^ B - 1) <<< M).testBit i = true
    · have hiM : M ≤ i := by
        rw [Nat.testBit_shiftLeft] at hm
        by_cases hle : M ≤ i
        · exact hle
        · simp [hle] at hm
      have hge : M + B ≤ S + i := by omega
      rw [cuteSwizzleMask_testBit_ge B M S addr (S + i) hge, Bool.xor_false]
    · have hmf : ((2 ^ B - 1) <<< M).testBit i = false := by
        cases h : ((2 ^ B - 1) <<< M).testBit i
        · rfl
        · exact absurd h hm
      simp [hmf]
  rw [hsrc, xor_cancel_right]

/-- Unification of 1D CuTe `Swizzle<B, 0, k>` with 2D tile linear swizzle `swizzleLinB B (2^k)`:
    for any `B ≤ k` and `col < 2^k`, the 1D hardware instruction computes the exact same address. -/
theorem cuteSwizzle1D_eq_swizzleLinB {B k row col : Nat} (hBk : B ≤ k) (hc : col < 2 ^ k) :
    cuteSwizzle1D B 0 k (linAddr (2 ^ k) row col) = swizzleLinB B (2 ^ k) row col := by
  unfold cuteSwizzle1D swizzleLinB linAddr swizzleColB
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hshr : (row * 2 ^ k + col) >>> k = row := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm row (2 ^ k), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hc, Nat.add_zero]
  rw [hshr, Nat.shiftLeft_zero]
  have hm : row &&& (2 ^ B - 1) < 2 ^ k := by
    rw [and_two_pow_sub_one]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt row (Nat.two_pow_pos B))
      (Nat.pow_le_pow_right (by omega) hBk)
  exact add_mul_two_pow_xor_low hc hm

/-- Concrete 1D CuTe specialization for 8x8 tile (`Swizzle<3, 0, 3>`). -/
theorem cuteSwizzle1D_8x8_eq (row col : Nat) (hc : col < 8) :
    cuteSwizzle1D 3 0 3 (linAddr 8 row col) = swizzleLinB 3 8 row col :=
  cuteSwizzle1D_eq_swizzleLinB (B := 3) (k := 3) (by omega) hc

/-- Concrete 1D CuTe specialization for 32x32 tile with `mask = 7` (`Swizzle<3, 0, 5>`). -/
theorem cuteSwizzle1D_32x32_mask7_eq (row col : Nat) (hc : col < 32) :
    cuteSwizzle1D 3 0 5 (linAddr 32 row col) = swizzleLinB 3 32 row col :=
  cuteSwizzle1D_eq_swizzleLinB (B := 3) (k := 5) (by omega) hc

/-- Concrete 1D CuTe specialization for 32x32 tile with `mask = 31` (`Swizzle<5, 0, 5>`). -/
theorem cuteSwizzle1D_32x32_mask31_eq (row col : Nat) (hc : col < 32) :
    cuteSwizzle1D 5 0 5 (linAddr 32 row col) = swizzleLinB 5 32 row col :=
  cuteSwizzle1D_eq_swizzleLinB (B := 5) (k := 5) (by omega) hc

/-- Concrete 1D CuTe `Swizzle<3, 2, 3>` (Hopper/Ampere 128-byte `float4` swizzle) is an exact
    involution on all 4-byte word addresses. -/
theorem cuteSwizzle1D_float4_128B_invol (addr : Nat) :
    cuteSwizzle1D 3 2 3 (cuteSwizzle1D 3 2 3 addr) = addr :=
  cuteSwizzle1D_invol (B := 3) (M := 2) (S := 3) (by omega) addr

/-! ============================================================================
    Part 6: Concrete Decidable Validator Model & Master Composition Theorem
    ============================================================================ -/

/-- Decidable tile swizzle configuration mirroring `TtsSwizzleSpec` in `tensor_tile_swizzle.zed`. -/
structure SwizzleConfig where
  rows      : Nat
  log2Cols  : Nat
  swizzleB  : Nat
  vecElems  : Nat
  deriving DecidableEq, Repr

/-- Number of columns `2 ^ log2Cols` in a `SwizzleConfig`. -/
def SwizzleConfig.cols (cfg : SwizzleConfig) : Nat :=
  2 ^ cfg.log2Cols

/-- Safety guard for a well-formed, in-bounds, involutive GF(2) XOR tile swizzle configuration. -/
def SwizzleConfig.isValid (cfg : SwizzleConfig) : Bool :=
  (cfg.rows > 0) &&
  (cfg.swizzleB > 0) &&
  (cfg.swizzleB ≤ cfg.log2Cols) &&
  (cfg.vecElems == 1 || cfg.vecElems == 4)

/-- Soundness of the decidable safety guard: every valid `SwizzleConfig` guarantees an
    in-bounds, involutive, bijective 2D & linear GF(2) XOR swizzle. -/
theorem SwizzleConfig.valid_implies_bijective (cfg : SwizzleConfig)
    (h : cfg.isValid = true) :
    (∀ p, swizzle2DB cfg.swizzleB (swizzle2DB cfg.swizzleB p) = p) ∧
    (∀ r c, r < cfg.rows → c < cfg.cols → swizzleLinB cfg.swizzleB cfg.cols r c < cfg.rows * cfg.cols) ∧
    (∀ r1 c1 r2 c2, c1 < cfg.cols → c2 < cfg.cols →
      swizzleLinB cfg.swizzleB cfg.cols r1 c1 = swizzleLinB cfg.swizzleB cfg.cols r2 c2 →
      r1 = r2 ∧ c1 = c2) ∧
    (∀ addr, addr < cfg.rows * cfg.cols →
      ∃ r c, r < cfg.rows ∧ c < cfg.cols ∧ swizzleLinB cfg.swizzleB cfg.cols r c = addr) := by
  unfold SwizzleConfig.isValid at h
  have hBk : cfg.swizzleB ≤ cfg.log2Cols := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  exact ⟨swizzle2DB_invol cfg.swizzleB,
         fun _ _ hr hc => swizzleLinB_lt hBk hr hc,
         fun _ _ _ _ hc1 hc2 heq => swizzleLinB_inj hBk hc1 hc2 heq,
         fun _ ha => swizzleLinB_surj hBk ha⟩

/-- Decidable pairwise-distinctness checker over `0 .. n - 1` for a function `f : Nat → Nat`. -/
def allDistinctOn (n : Nat) (f : Nat → Nat) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      if i == j then true else f i != f j

/-- Decidable check that `swizzle2DB B` is involutive on every `(r, c)` in `rows × cols`. -/
def checkTileInvolutive (B rows cols : Nat) : Bool :=
  (List.range rows).all fun r =>
    (List.range cols).all fun c =>
      swizzle2DB B (swizzle2DB B (r, c)) == (r, c)

/-- Decidable check that `swizzleLinB B cols` is in-bounds and injective on `rows × cols`. -/
def checkTileBijective (B rows cols : Nat) : Bool :=
  let total := rows * cols
  ((List.range rows).all fun r =>
    (List.range cols).all fun c =>
      swizzleLinB B cols r c < total) &&
  allDistinctOn total (fun idx => swizzleLinB B cols (idx / cols) (idx % cols))

/-- Decidable check of zero 32-bank conflicts along all `float4` (4-bank-per-lane) rows of an
    8-column tile under `swizzle8`. -/
def checkVec4RowsConflictFree (rows : Nat) : Bool :=
  (List.range rows).all fun r =>
    allDistinctOn 32 (fun tid => smemBank32Vec4 8 r (tid / 4) (tid % 4))

/-- Decidable check of zero 32-bank conflicts along all `float4` (4-bank-per-lane) columns of an
    8x8 tile under `swizzle8`. -/
def checkVec4ColsConflictFree8x8 : Bool :=
  (List.range 8).all fun c =>
    allDistinctOn 32 (fun tid => smemBank32Vec4 8 (tid / 4) c (tid % 4))

/-- Decidable check of zero 32-bank conflicts along all 32 scalar rows of a 32x32 tile. -/
def checkScalarRowsConflictFree32 (B : Nat) : Bool :=
  (List.range 32).all fun r =>
    allDistinctOn 32 (fun c => smemBank32Scalar B 32 r c)

/-- Decidable check of zero 32-bank conflicts along all 32 scalar columns of a 32x32 tile. -/
def checkScalarColsConflictFree32 (B : Nat) : Bool :=
  (List.range 32).all fun c =>
    allDistinctOn 32 (fun r => smemBank32Scalar B 32 r c)

/-- Decidable check of zero 32-bank conflicts along all 8-row `float4` column phases of a 32x32
    tile under `swizzle8`. -/
def checkVec4ColPhasesConflictFree32 : Bool :=
  (List.range 32).all fun c =>
    (List.range 4).all fun phase =>
      allDistinctOn 32 (fun tid => smemBank32Vec4 32 (phase * 8 + tid / 4) c (tid % 4))

/-- **Master Composition Theorem (`master_gpu_xor_swizzle_sound`)**:
    Unites the full GF(2) XOR shared-memory swizzle contract for both 8x8 and 32x32 tiles:
      1. `swizzle8` `(row, col) -> (row, col ^^^ (row &&& 7))` is an involutive bijection on
         `Fin 8 × Fin 8` with zero 32-bank conflicts along both `float4` row and column strides;
      2. `swizzle8` is an involutive bijection on `Fin 32 × Fin 32` with zero 32-bank conflicts
         along full 32-element scalar row strides and every 8-row `float4` column phase;
      3. `swizzle32` `(row, col) -> (row, col ^^^ (row &&& 31))` is an involutive bijection on
         `Fin 32 × Fin 32` with zero 32-bank conflicts along full 32-lane scalar row & column strides;
      4. 1D CuTe `Swizzle<B, 0, k>` matches the 2D tile linear swizzle identically. -/
theorem master_gpu_xor_swizzle_sound :
    -- (1) 8x8 tile: swizzle8 involution, bijection, zero 32-bank row & col conflicts
    ((∀ p : Fin 8 × Fin 8, swizzle8Tile8 (swizzle8Tile8 p) = p) ∧
     (∀ row c1 c2 l1 l2, c1 < 8 → c2 < 8 → l1 < 4 → l2 < 4 → (c1, l1) ≠ (c2, l2) →
       smemBank32Vec4 8 row c1 l1 ≠ smemBank32Vec4 8 row c2 l2) ∧
     (∀ col r1 r2 l1 l2, r1 < 8 → r2 < 8 → l1 < 4 → l2 < 4 → (r1, l1) ≠ (r2, l2) →
       smemBank32Vec4 8 r1 col l1 ≠ smemBank32Vec4 8 r2 col l2)) ∧
    -- (2) 32x32 tile: swizzle8 involution, bijection, zero 32-bank row & 8-row float4 col conflicts
    ((∀ p : Fin 32 × Fin 32, swizzle8Tile32 (swizzle8Tile32 p) = p) ∧
     (∀ row c1 c2, c1 < 32 → c2 < 32 → c1 ≠ c2 →
       smemBank32Scalar 3 32 row c1 ≠ smemBank32Scalar 3 32 row c2) ∧
     (∀ col r0 k1 k2 l1 l2, k1 < 8 → k2 < 8 → l1 < 4 → l2 < 4 → (k1, l1) ≠ (k2, l2) →
       smemBank32Vec4 32 (r0 + k1) col l1 ≠ smemBank32Vec4 32 (r0 + k2) col l2)) ∧
    -- (3) 32x32 tile: swizzle32 involution, bijection, zero 32-bank full-warp row & col conflicts
    ((∀ p : Fin 32 × Fin 32, swizzle32Tile32 (swizzle32Tile32 p) = p) ∧
     (∀ row c1 c2, c1 < 32 → c2 < 32 → c1 ≠ c2 →
       smemBank32Scalar 5 32 row c1 ≠ smemBank32Scalar 5 32 row c2) ∧
     (∀ col r1 r2, r1 < 32 → r2 < 32 → r1 ≠ r2 →
       smemBank32Scalar 5 32 r1 col ≠ smemBank32Scalar 5 32 r2 col)) ∧
    -- (4) 1D CuTe hardware address equivalence
    ((∀ row col, col < 8 → cuteSwizzle1D 3 0 3 (linAddr 8 row col) = swizzleLinB 3 8 row col) ∧
     (∀ row col, col < 32 → cuteSwizzle1D 3 0 5 (linAddr 32 row col) = swizzleLinB 3 32 row col) ∧
     (∀ row col, col < 32 → cuteSwizzle1D 5 0 5 (linAddr 32 row col) = swizzleLinB 5 32 row col)) :=
  ⟨⟨swizzle8Tile8_invol,
    swizzle8_8x8_row_zero_bank_conflicts,
    swizzle8_8x8_col_zero_bank_conflicts⟩,
   ⟨swizzle8Tile32_invol,
    swizzle8_32x32_scalar_row_zero_bank_conflicts,
    swizzle8_32x32_vec4_col_phase_zero_bank_conflicts⟩,
   ⟨swizzle32Tile32_invol,
    swizzle32_32x32_row_zero_bank_conflicts,
    swizzle32_32x32_col_zero_bank_conflicts⟩,
   ⟨cuteSwizzle1D_8x8_eq,
    cuteSwizzle1D_32x32_mask7_eq,
    cuteSwizzle1D_32x32_mask31_eq⟩⟩

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexample Theorems
            Proving Every Safety Guard Is Load-Bearing
    ============================================================================ -/

/-- **Negative Control 1 — Unswizzled 8x8 Column Stride Suffers Maximal Bank Conflict**:
    Without the XOR swizzle, every row `r < 8` in column `0` of an 8x8 `float4` tile maps
    to the exact same 4 banks (`0, 1, 2, 3`), causing an 8-way bank conflict. -/
theorem neg_unswizzled_8x8_col_bank_conflict :
    ∃ r1 r2 : Nat, r1 < 8 ∧ r2 < 8 ∧ r1 ≠ r2 ∧
      smemBank32 (linAddr 8 r1 0 * 4) = smemBank32 (linAddr 8 r2 0 * 4) :=
  ⟨0, 1, by omega, by omega, by omega, by decide⟩

/-- **Negative Control 2 — Unswizzled 32x32 Scalar Column Stride Suffers 32-Way Conflict**:
    Without the XOR swizzle, all 32 rows of column `col` on a 32x32 `f32` tile hit the exact
    same bank `col % 32`. -/
theorem neg_unswizzled_32x32_col_32way_conflict (col : Nat) :
    ∀ r : Nat, smemBank32 (linAddr 32 r col) = col % 32 := by
  intro r
  unfold smemBank32 linAddr
  exact Nat.mul_add_mod_self_right r 32 col

/-- **Negative Control 3 — Weakening 32x32 Scalar Column Mask from 31 (`B=5`) to 7 (`B=3`) Collides**:
    On a full 32-row scalar `f32` column stride, using `row &&& 7` (`B = 3`) instead of
    `row &&& 31` (`B = 5`) causes rows `0` and `8` (and `16`, `24`) to collide on bank `0`
    (4-way bank conflict). -/
theorem neg_mask7_32x32_scalar_full_col_conflict :
    ∃ r1 r2 : Nat, r1 < 32 ∧ r2 < 32 ∧ r1 ≠ r2 ∧
      smemBank32Scalar 3 32 r1 0 = smemBank32Scalar 3 32 r2 0 :=
  ⟨0, 8, by omega, by omega, by omega, by decide⟩

/-- **Negative Control 4 — Non-Power-of-2 Tile Width Breaks In-Bounds Closure**:
    On a 6-column tile (not a power of 2 / multiple of 8), `swizzle8Col 2 5 = 5 ^^^ 2 = 7 ≥ 6`,
    escaping the tile column bounds and corrupting adjacent rows. -/
theorem neg_non_pow2_tile_width_escapes_bounds :
    ∃ r c : Nat, r < 8 ∧ c < 6 ∧ ¬ (swizzle8Col r c < 6) :=
  ⟨2, 5, by omega, by omega, by decide⟩

/-- **Negative Control 5 — Violating `B ≤ log2Cols` Escapes Tile Column Bounds**:
    If `B = 3` (`mask = 7`) is applied to a 4-column tile (`log2Cols = 2`, violating `B ≤ log2Cols`),
    `(row = 4, col = 0)` maps to `swizzle8Col 4 0 = 4 ≥ 4`, escaping the tile. -/
theorem neg_mask_exceeds_col_width_escapes_bounds :
    ∃ r c : Nat, r < 8 ∧ c < 4 ∧ ¬ (swizzle8Col r c < 4) :=
  ⟨4, 0, by omega, by omega, by decide⟩

/-- **Negative Control 6 — Violating CuTe Disjoint Bit-Field Guard `B ≤ S` Breaks Involution**:
    When `B = 3, M = 0, S = 2` (`B > S`), the source and destination bit-fields overlap,
    and `cuteSwizzle1D 3 0 2` is NOT involutive at `addr = 16`. -/
theorem neg_cuteSwizzle1D_overlap_not_involutive :
    ∃ addr : Nat, cuteSwizzle1D 3 0 2 (cuteSwizzle1D 3 0 2 addr) ≠ addr :=
  ⟨16, by decide⟩

/-- **Negative Control 7 — Modular Addition Instead of GF(2) XOR Is Not Involutive**:
    Replacing `col ^^^ (row &&& 7)` with `(col + (row &&& 7)) % 8` destroys the self-inverse
    property at `(row = 1, col = 0)`, requiring separate encode/decode address arithmetic. -/
theorem neg_modular_add_swizzle_not_involutive :
    let addSwiz (r c : Nat) : Nat := (c + (r &&& 7)) % 8
    ∃ r c : Nat, r < 8 ∧ c < 8 ∧ addSwiz r (addSwiz r c) ≠ c :=
  ⟨1, 0, by omega, by omega, by decide⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses (`decide`)
    ============================================================================ -/

/-- Exhaustive kernel-checked witness: `swizzle8` on 8x8 tile is involutive, bijective,
    and 32-bank conflict-free on all rows and columns (`float4` 4-bank-per-lane). -/
theorem witness_8x8_swizzle8_all_checks :
    checkTileInvolutive 3 8 8 = true ∧
    checkTileBijective 3 8 8 = true ∧
    checkVec4RowsConflictFree 8 = true ∧
    checkVec4ColsConflictFree8x8 = true := by
  decide

/-- Exhaustive kernel-checked witness: `swizzle8` on 32x32 tile is involutive, has zero
    32-bank conflicts across all 32 scalar rows and all 32×4 `float4` 8-row column phases. -/
theorem witness_32x32_swizzle8_row_and_phase_checks :
    checkTileInvolutive 3 32 32 = true ∧
    checkScalarRowsConflictFree32 3 = true ∧
    checkVec4ColPhasesConflictFree32 = true := by
  decide

/-- Exhaustive kernel-checked witness: `swizzle32` on 32x32 tile is involutive and has zero
    32-bank conflicts across all 32 scalar rows and all 32 scalar columns. -/
theorem witness_32x32_swizzle32_full_warp_checks :
    checkTileInvolutive 5 32 32 = true ∧
    checkScalarRowsConflictFree32 5 = true ∧
    checkScalarColsConflictFree32 5 = true := by
  decide

/-- Negative-control executable witness: `checkScalarColsConflictFree32 3` is `false`
    (confirming 3-bit mask cannot eliminate 32-row scalar column conflicts on 32x32). -/
theorem witness_neg_32x32_mask7_scalar_col_fails :
    checkScalarColsConflictFree32 3 = false := by
  decide

end ZedVerify.OptGpuXorBankSwizzleBijectionSound
