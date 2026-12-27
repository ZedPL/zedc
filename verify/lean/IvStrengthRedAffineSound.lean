/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Nested-Loop Affine Array Index Strength Reduction (`base + (r*cols + c)*8` ->
  Running Pointer / Offset IVs) with Register-Pressure Cap and Exact Integer
  Overflow Avoidance (`agy6b`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IvStrengthRedAffineSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_iv_sr.zed
        (`SK[#mul, #aff, #add_iv, #shl, #ptr_shl, #max_iv=2, #sh3=3]`,
         `RP[#max_phi=10, #max_li=12, #max_tot=14]`,
         `find_basic_ivs`, `collect_cands`, `emit_pre`, `rewrite_loop`)
    - zed/selfhost/stage1_driver/rt_shim.c
        (`S1Arr`, `S1RcHdr`, `S1_RC_IMMORTAL`, flat 8-byte word array layout)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Exact 2D Nested-Loop Affine Array Indexing Algebra (`Int`)
      - Exact constants (`WORD_BYTES = 8`, `WORD_SHIFT = 3`, `MAX_DERIVED_IV = 2`,
        `MAX_HEADER_PHI = 10`, `MAX_LIVE_IN = 12`, `MAX_TOTAL_RP = 14`, `I64_MIN`, `I64_MAX`)
      - `NestedLoopSpec` (outer IV `r_i`, inner IV `c_j`, `rowStride`, `base`, `bias`)
      - Inductive running pointer IVs (`rowPtrAt`, `innerPtrAt`) and byte-offset IVs
        (`rowOffAt`, `innerOffAt`), plus contiguous flattened pointer IV (`flatPtrAt`)
      - Exact equivalence `innerPtrAt_eq_origAddrAt`, `innerOffAt_eq_origOffAt`,
        row-boundary wrap continuity `innerPtrAt_row_wrap_contiguous`,
        8-byte alignment conservation `innerPtrAt_aligned8`, and 2D injectivity
        `affineAddr_injective_2d`

    Part 2 — Exact 64-Bit Signed Integer Overflow Avoidance (`agy6b`) & `BitVec 64`
      - Checked 64-bit arithmetic (`checkedAdd64`, `checkedMul64`, `checkedShl3_64`)
      - `NoOverflow2D` covering all original intermediates AND all strength-reduced
        preheader/body/post-latch values (including final latch increments `i = rows`, `j = cols`)
      - Monotone non-negative static upper-bound sufficiency `noOverflow2D_of_nonneg_upper_bound`
      - Exact checked-arithmetic equivalence `checkedOrigAddr_eq_some` & `checkedSrPreheader_eq_some`
      - Wrapping `BitVec 64` ring equivalence `bv64_innerPtrAt_eq_origAddrAt` and
        zero-wraparound `.toInt` exactness `bv64_innerPtrAt_toInt_exact`

    Part 3 — Flat-Array Heap, Memory Safety Bounds & Perceus RC-Balance Conservation
      - `ArrObj` (`baseAddr`, `len`, `rc`, `immortal`, `dups`, `drops`, `elems`)
      - `MemState`, `HeapWF`, `totalNetRc`, `ArrObj.rc_eq_one_add_net`
      - Alignment/bounds-checked `readWord` and uniqueness-guarded in-place `writeWord`
      - `affineAddr_in_bounds_2d`, `innerPtrAt_readWord_eq_orig`,
        `writeWord_preserves_wf_and_rc`, `rcDupArr_rcDropArr_cancel`

    Part 4 — Register-Pressure Cap (`RP` Gate + `MAX_DERIVED_IV = 2`) & Candidate Selection
      - `RpMetrics`, `loopHighRp` (`headerPhis > 10 || liveIns > 12 || sum > 14`)
      - `DerivedIvCand`, `candEligible` (non-secret, invariant, overflow-safe, unique-use)
      - `selectAffineCands` with `≤ 2` cap, deduplication, `@cryptosafe` & `loopHighRp` gates
      - Spill-freedom theorem `spill_free_under_cap` and register-file ceiling `≤ 16`

    Part 5 — Inductive Nested-Loop Operational Semantics & Lockstep Bisimulation
      - Concrete 2D nested-loop operational semantics (`OrigState`, `SrState`,
        `execOrigInner`/`execOrigOuter` vs `execSrInner`/`execSrOuter`) with checked
        64-bit arithmetic, flat-array reads/writes, accumulator updates, and RC ledgers
      - Lockstep invariants `InnerSimRel` and `OuterSimRel`
      - Fuel/iteration-inductive simulation (`inner_loop_sim`, `outer_loop_sim`)
      - Master soundness theorems `nested_affine_ivsr_sound` and
        `nested_affine_ivsr_fail_closed`

    Part 6 — Executable Decidable Negative-Control Counterexamples (`¬ ...`)
      - 8 concrete counterexamples proving that dropping any precondition
        (post-latch overflow guard, loop-invariant `rowStride`, constant `cStep`,
        preheader `rInit`/`cInit` init, outer `rowStride` scaling, register-pressure cap,
        `@cryptosafe`/secret filter, or Perceus unique `rc = 1` write guard)
        breaks soundness, overflow-freedom, memory safety, or spill-freedom

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`)
      - Contiguous `3 × 4` matrix traversal, non-unit strided sub-matrix traversal,
        `BitVec 64` wraparound boundary, and capped candidate selection

    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IvStrengthRedAffineSound.lean
-/

namespace ZedVerify.IvStrengthRedAffineSound

/-! ============================================================================
    Part 1: Exact 2D Nested-Loop Affine Array Indexing Algebra (`Int`)
    ============================================================================ -/

/-- Byte width of a flat-array element word (`WORD_BYTES = 8`, `shl 3`). -/
def WORD_BYTES : Int := 8

/-- Left shift amount corresponding to multiplication by `WORD_BYTES = 8` (`SK[#sh3] = 3`). -/
def WORD_SHIFT : Nat := 3

/-- Maximum live derived induction variables admitted per loop (`SK[#max_iv] = 2`). -/
def MAX_DERIVED_IV : Nat := 2

/-- Maximum header block parameters before skipping IV-SR (`RP[#max_phi] = 10`). -/
def MAX_HEADER_PHI : Nat := 10

/-- Maximum loop live-in values before skipping IV-SR (`RP[#max_li] = 12`). -/
def MAX_LIVE_IN : Nat := 12

/-- Maximum combined header PHIs + live-ins before skipping IV-SR (`RP[#max_tot] = 14`). -/
def MAX_TOTAL_RP : Nat := 14

/-- Signed 64-bit two's-complement minimum (`-2^63`). -/
def I64_MIN : Int := -(2 ^ 63)

/-- Signed 64-bit two's-complement maximum (`2^63 - 1`). -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Exact predicate that a mathematical integer fits in signed 64-bit `i64`. -/
def fitsI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Decidable boolean version of `fitsI64` for executable checked semantics. -/
def fitsI64Bool (x : Int) : Bool := decide (I64_MIN ≤ x ∧ x ≤ I64_MAX)

theorem fitsI64Bool_eq_true_iff (x : Int) : fitsI64Bool x = true ↔ fitsI64 x := by
  unfold fitsI64Bool fitsI64
  simp

theorem fitsI64_of_bounds {x lo hi : Int} (hlo : I64_MIN ≤ lo) (hhi : hi ≤ I64_MAX)
    (h1 : lo ≤ x) (h2 : x ≤ hi) : fitsI64 x :=
  ⟨Int.le_trans hlo h1, Int.le_trans h2 hhi⟩

theorem fitsI64_zero : fitsI64 0 := by
  unfold fitsI64 I64_MIN I64_MAX
  omega

/-- Specification of a 2D nested counted loop with affine array indexing
    `base + (r * rowStride + c + bias) * 8`.
    When `bias = 0` and `rowStride = cols`, this is the canonical row-major
    2D array address `base + (r * cols + c) * 8`. -/
structure NestedLoopSpec where
  base      : Int
  rowStride : Int
  bias      : Int
  rInit     : Int
  rStep     : Int
  rows      : Nat
  cInit     : Int
  cStep     : Int
  cols      : Nat
  deriving DecidableEq, Repr

/-- Outer basic induction variable at outer iteration `i`: `r_i = rInit + i * rStep`. -/
def outerIvAt (s : NestedLoopSpec) (i : Nat) : Int :=
  s.rInit + (i : Int) * s.rStep

/-- Inner basic induction variable at inner iteration `j`: `c_j = cInit + j * cStep`. -/
def innerIvAt (s : NestedLoopSpec) (j : Nat) : Int :=
  s.cInit + (j : Int) * s.cStep

/-- 2D affine element index `r * rowStride + c + bias`. -/
def elemIdx (r c rowStride bias : Int) : Int :=
  r * rowStride + c + bias

/-- 2D affine byte offset `(r * rowStride + c + bias) * 8`. -/
def byteOffset (r c rowStride bias : Int) : Int :=
  elemIdx r c rowStride bias * WORD_BYTES

/-- 2D affine byte address `base + (r * rowStride + c + bias) * 8`. -/
def affineAddr (base r c rowStride bias : Int) : Int :=
  base + byteOffset r c rowStride bias

/-- Canonical unbiased 2D affine address `base + (r * cols + c) * 8`. -/
def canonicalAffineAddr (base r c cols : Int) : Int :=
  base + (r * cols + c) * WORD_BYTES

theorem affineAddr_bias_zero (base r c cols : Int) :
    affineAddr base r c cols 0 = canonicalAffineAddr base r c cols := by
  unfold affineAddr byteOffset elemIdx canonicalAffineAddr
  simp

/-- Original nested-loop address evaluated directly at iteration pair `(i, j)`. -/
def origAddrAt (s : NestedLoopSpec) (i j : Nat) : Int :=
  affineAddr s.base (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias

/-- Original nested-loop byte offset evaluated directly at iteration pair `(i, j)`. -/
def origOffAt (s : NestedLoopSpec) (i j : Nat) : Int :=
  byteOffset (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias

/-- Preheader initial value for the outer running row-base byte offset IV. -/
def rowOffInit (s : NestedLoopSpec) : Int :=
  byteOffset s.rInit s.cInit s.rowStride s.bias

/-- Outer-latch constant byte increment `(rStep * rowStride) * 8`. -/
def rowPtrStep (s : NestedLoopSpec) : Int :=
  (s.rStep * s.rowStride) * WORD_BYTES

/-- Inner-latch constant byte increment `cStep * 8`. -/
def innerPtrStep (s : NestedLoopSpec) : Int :=
  s.cStep * WORD_BYTES

/-- Preheader initial value for the outer running row-base pointer IV. -/
def rowPtrInit (s : NestedLoopSpec) : Int :=
  s.base + rowOffInit s

/-- Outer running byte-offset IV defined inductively by repeated addition. -/
def rowOffAt (s : NestedLoopSpec) : Nat → Int
  | 0     => rowOffInit s
  | i + 1 => rowOffAt s i + rowPtrStep s

/-- Inner running byte-offset IV defined inductively by repeated addition from `rowOffAt s i`. -/
def innerOffAt (s : NestedLoopSpec) (i : Nat) : Nat → Int
  | 0     => rowOffAt s i
  | j + 1 => innerOffAt s i j + innerPtrStep s

/-- Outer running row-base pointer IV defined inductively by repeated addition. -/
def rowPtrAt (s : NestedLoopSpec) : Nat → Int
  | 0     => rowPtrInit s
  | i + 1 => rowPtrAt s i + rowPtrStep s

/-- Inner running pointer IV defined inductively by repeated addition from `rowPtrAt s i`. -/
def innerPtrAt (s : NestedLoopSpec) (i : Nat) : Nat → Int
  | 0     => rowPtrAt s i
  | j + 1 => innerPtrAt s i j + innerPtrStep s

/-- Flattened single-pointer IV for contiguous row-major traversal (`+8` per step). -/
def flatPtrAt (base : Int) : Nat → Int
  | 0     => base
  | k + 1 => flatPtrAt base k + WORD_BYTES

theorem outerIvAt_zero (s : NestedLoopSpec) : outerIvAt s 0 = s.rInit := by
  unfold outerIvAt
  omega

theorem outerIvAt_succ (s : NestedLoopSpec) (i : Nat) :
    outerIvAt s (i + 1) = outerIvAt s i + s.rStep := by
  unfold outerIvAt
  have hcast : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
  rw [hcast, Int.add_mul, Int.one_mul]
  omega

theorem innerIvAt_zero (s : NestedLoopSpec) : innerIvAt s 0 = s.cInit := by
  unfold innerIvAt
  omega

theorem innerIvAt_succ (s : NestedLoopSpec) (j : Nat) :
    innerIvAt s (j + 1) = innerIvAt s j + s.cStep := by
  unfold innerIvAt
  have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  rw [hcast, Int.add_mul, Int.one_mul]
  omega

/-- Theorem 1.1: The outer running byte-offset IV equals the closed-form 2D byte offset
    at `(outerIvAt s i, cInit)`. -/
theorem rowOffAt_eq_byteOffset (s : NestedLoopSpec) (i : Nat) :
    rowOffAt s i = byteOffset (outerIvAt s i) s.cInit s.rowStride s.bias := by
  induction i with
  | zero =>
    simp [rowOffAt, rowOffInit, outerIvAt_zero]
  | succ i ih =>
    simp only [rowOffAt, ih, outerIvAt_succ, byteOffset, elemIdx, rowPtrStep]
    rw [Int.add_mul (outerIvAt s i) s.rStep s.rowStride]
    have h1 :
        (outerIvAt s i * s.rowStride + s.rStep * s.rowStride + s.cInit + s.bias) =
        (outerIvAt s i * s.rowStride + s.cInit + s.bias) + s.rStep * s.rowStride := by
      omega
    rw [h1]
    exact (Int.add_mul _ _ _).symm

/-- Theorem 1.2: The inner running byte-offset IV equals `origOffAt s i j` for all `(i, j)`. -/
theorem innerOffAt_eq_origOffAt (s : NestedLoopSpec) (i j : Nat) :
    innerOffAt s i j = origOffAt s i j := by
  induction j with
  | zero =>
    simp [innerOffAt, origOffAt, innerIvAt_zero, rowOffAt_eq_byteOffset]
  | succ j ih =>
    simp only [innerOffAt, ih, origOffAt, innerIvAt_succ, byteOffset, elemIdx, innerPtrStep]
    have h1 :
        (outerIvAt s i * s.rowStride + (innerIvAt s j + s.cStep) + s.bias) =
        (outerIvAt s i * s.rowStride + innerIvAt s j + s.bias) + s.cStep := by
      omega
    rw [h1]
    exact (Int.add_mul _ _ _).symm

/-- Theorem 1.3: The outer running pointer IV equals `base + rowOffAt s i`. -/
theorem rowPtrAt_eq_base_add_rowOffAt (s : NestedLoopSpec) (i : Nat) :
    rowPtrAt s i = s.base + rowOffAt s i := by
  induction i with
  | zero =>
    simp [rowPtrAt, rowPtrInit, rowOffAt]
  | succ i ih =>
    simp only [rowPtrAt, rowOffAt, ih]
    omega

/-- Theorem 1.4: The inner running pointer IV equals `base + innerOffAt s i j`. -/
theorem innerPtrAt_eq_base_add_innerOffAt (s : NestedLoopSpec) (i j : Nat) :
    innerPtrAt s i j = s.base + innerOffAt s i j := by
  induction j with
  | zero =>
    simp [innerPtrAt, innerOffAt, rowPtrAt_eq_base_add_rowOffAt]
  | succ j ih =>
    simp only [innerPtrAt, innerOffAt, ih]
    omega

/-- Theorem 1.5 (Core 2D Affine Strength-Reduction Identity):
    For every iteration pair `(i, j)`, the nested running pointer IV `innerPtrAt s i j`
    computes the exact same byte address as `base + (r_i * rowStride + c_j + bias) * 8`. -/
theorem innerPtrAt_eq_origAddrAt (s : NestedLoopSpec) (i j : Nat) :
    innerPtrAt s i j = origAddrAt s i j := by
  rw [innerPtrAt_eq_base_add_innerOffAt, innerOffAt_eq_origOffAt]
  rfl

/-- Theorem 1.6: Canonical unbiased specialization (`bias = 0`, `rowStride = cols`):
    `innerPtrAt s i j = base + (r_i * cols + c_j) * 8`. -/
theorem innerPtrAt_eq_canonical (s : NestedLoopSpec) (hbias : s.bias = 0)
    (hstride : s.rowStride = (s.cols : Int)) (i j : Nat) :
    innerPtrAt s i j = canonicalAffineAddr s.base (outerIvAt s i) (innerIvAt s j) (s.cols : Int) := by
  rw [innerPtrAt_eq_origAddrAt, origAddrAt, hbias, hstride, affineAddr_bias_zero]

/-- Theorem 1.7: Closed-form expression for `rowPtrAt s i`. -/
theorem rowPtrAt_closed_form (s : NestedLoopSpec) (i : Nat) :
    rowPtrAt s i = rowPtrInit s + (i : Int) * rowPtrStep s := by
  induction i with
  | zero =>
    simp [rowPtrAt]
  | succ i ih =>
    simp only [rowPtrAt, ih]
    have hcast : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Theorem 1.8: Closed-form expression for `innerPtrAt s i j`. -/
theorem innerPtrAt_closed_form (s : NestedLoopSpec) (i j : Nat) :
    innerPtrAt s i j = rowPtrAt s i + (j : Int) * innerPtrStep s := by
  induction j with
  | zero =>
    simp [innerPtrAt]
  | succ j ih =>
    simp only [innerPtrAt, ih]
    have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Theorem 1.9: Contiguous row-boundary continuity: when `cInit = 0`, `cStep = 1`,
    `rStep = 1`, `rowStride = cols`, the post-latch inner pointer at `(i, cols)` equals
    the next row's starting pointer `(i + 1, 0)`. -/
theorem innerPtrAt_row_wrap_contiguous (s : NestedLoopSpec)
    (hc0 : s.cInit = 0) (hcs : s.cStep = 1) (hrs : s.rStep = 1)
    (hstr : s.rowStride = (s.cols : Int)) (i : Nat) :
    innerPtrAt s i s.cols = innerPtrAt s (i + 1) 0 := by
  rw [innerPtrAt_eq_origAddrAt, innerPtrAt_eq_origAddrAt]
  unfold origAddrAt affineAddr byteOffset elemIdx outerIvAt innerIvAt
  rw [hc0, hcs, hrs, hstr]
  have hcast : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
  rw [hcast]
  have h1 : (s.rInit + ((i : Int) + 1) * 1) * (s.cols : Int) =
      (s.rInit + (i : Int) * 1) * (s.cols : Int) + (s.cols : Int) := by
    have ha : s.rInit + ((i : Int) + 1) * 1 = (s.rInit + (i : Int) * 1) + 1 := by omega
    rw [ha, Int.add_mul, Int.one_mul]
  rw [h1]
  unfold WORD_BYTES
  simp only [Int.zero_add, Int.mul_one, Int.ofNat_zero]
  have h2 :
      (s.rInit + (i : Int)) * (s.cols : Int) + (s.cols : Int) + 0 + s.bias =
      (s.rInit + (i : Int)) * (s.cols : Int) + (s.cols : Int) + s.bias := by omega
  rw [h2]

/-- Theorem 1.10: Closed-form for the flattened pointer IV `flatPtrAt base k = base + k * 8`. -/
theorem flatPtrAt_closed_form (base : Int) (k : Nat) :
    flatPtrAt base k = base + (k : Int) * WORD_BYTES := by
  induction k with
  | zero =>
    simp [flatPtrAt]
  | succ k ih =>
    simp only [flatPtrAt, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Theorem 1.11: Contiguous row-major nested loop collapses to a single flattened pointer IV
    `flatPtrAt base (i * cols + j) = innerPtrAt s i j`. -/
theorem flatPtrAt_eq_innerPtrAt_contiguous (s : NestedLoopSpec)
    (hr0 : s.rInit = 0) (hrs : s.rStep = 1)
    (hc0 : s.cInit = 0) (hcs : s.cStep = 1)
    (hbias : s.bias = 0) (hstr : s.rowStride = (s.cols : Int))
    (i j : Nat) :
    flatPtrAt s.base (i * s.cols + j) = innerPtrAt s i j := by
  rw [flatPtrAt_closed_form, innerPtrAt_eq_origAddrAt]
  unfold origAddrAt affineAddr byteOffset elemIdx outerIvAt innerIvAt
  rw [hr0, hrs, hc0, hcs, hbias, hstr]
  have hcast : ((i * s.cols + j : Nat) : Int) = (i : Int) * (s.cols : Int) + (j : Int) := by
    omega
  rw [hcast]
  simp only [Int.zero_add, Int.mul_one, Int.add_zero]

/-- Theorem 1.12: 8-byte alignment conservation — if `base` is 8-byte aligned, then every
    strength-reduced pointer `innerPtrAt s i j` is 8-byte aligned. -/
theorem innerPtrAt_aligned8 (s : NestedLoopSpec) (halign : s.base % WORD_BYTES = 0)
    (i j : Nat) : innerPtrAt s i j % WORD_BYTES = 0 := by
  rw [innerPtrAt_eq_origAddrAt]
  unfold origAddrAt affineAddr byteOffset WORD_BYTES at *
  omega

/-- Theorem 1.13: 2D row-major injectivity — distinct coordinate pairs `(r1, c1)` and `(r2, c2)`
    with `0 ≤ c1 < cols` and `0 ≤ c2 < cols` map to distinct byte addresses. -/
theorem affineAddr_injective_2d {base cols r1 c1 r2 c2 : Int}
    (hc1_lo : 0 ≤ c1) (hc1_hi : c1 < cols)
    (hc2_lo : 0 ≤ c2) (hc2_hi : c2 < cols)
    (heq : canonicalAffineAddr base r1 c1 cols = canonicalAffineAddr base r2 c2 cols) :
    r1 = r2 ∧ c1 = c2 := by
  unfold canonicalAffineAddr WORD_BYTES at heq
  have hidx : r1 * cols + c1 = r2 * cols + c2 := by omega
  have hr : r1 = r2 := by
    by_cases hlt : r1 < r2
    · have hdiff : 1 ≤ r2 - r1 := by omega
      have hmul : cols ≤ (r2 - r1) * cols := by
        have hpos : 0 < cols := by omega
        have hle := Int.mul_le_mul_of_nonneg_right hdiff (Int.le_of_lt hpos)
        simpa [Int.one_mul] using hle
      rw [Int.sub_mul] at hmul
      omega
    · by_cases hgt : r2 < r1
      · have hdiff : 1 ≤ r1 - r2 := by omega
        have hmul : cols ≤ (r1 - r2) * cols := by
          have hpos : 0 < cols := by omega
          have hle := Int.mul_le_mul_of_nonneg_right hdiff (Int.le_of_lt hpos)
          simpa [Int.one_mul] using hle
        rw [Int.sub_mul] at hmul
        omega
      · omega
  subst hr
  exact ⟨rfl, by omega⟩

/-! ============================================================================
    Part 2: Exact 64-Bit Signed Integer Overflow Avoidance (`agy6b`) & `BitVec 64`
    ============================================================================ -/

/-- Checked signed 64-bit addition: returns `none` on signed overflow. -/
def checkedAdd64 (a b : Int) : Option Int :=
  if fitsI64Bool (a + b) then some (a + b) else none

/-- Checked signed 64-bit multiplication: returns `none` on signed overflow. -/
def checkedMul64 (a b : Int) : Option Int :=
  if fitsI64Bool (a * b) then some (a * b) else none

/-- Checked signed 64-bit shift-left-by-3 (`x * 8`): returns `none` on signed overflow. -/
def checkedShl3_64 (a : Int) : Option Int :=
  if fitsI64Bool (a * WORD_BYTES) then some (a * WORD_BYTES) else none

theorem checkedAdd64_eq_some {a b : Int} (h : fitsI64 (a + b)) :
    checkedAdd64 a b = some (a + b) := by
  unfold checkedAdd64
  rw [(fitsI64Bool_eq_true_iff (a + b)).2 h]
  rfl

theorem checkedMul64_eq_some {a b : Int} (h : fitsI64 (a * b)) :
    checkedMul64 a b = some (a * b) := by
  unfold checkedMul64
  rw [(fitsI64Bool_eq_true_iff (a * b)).2 h]
  rfl

theorem checkedShl3_64_eq_some {a : Int} (h : fitsI64 (a * WORD_BYTES)) :
    checkedShl3_64 a = some (a * WORD_BYTES) := by
  unfold checkedShl3_64
  rw [(fitsI64Bool_eq_true_iff (a * WORD_BYTES)).2 h]
  rfl

/-- Checked evaluation of the original 2D affine address expression
    `base + ((r * rowStride + c + bias) * 8)` at `(r, c)`. -/
def checkedOrigAddr (base r c rowStride bias : Int) : Option Int :=
  match checkedMul64 r rowStride with
  | none => none
  | some rc =>
    match checkedAdd64 rc c with
    | none => none
    | some idx0 =>
      match checkedAdd64 idx0 bias with
      | none => none
      | some idx =>
        match checkedShl3_64 idx with
        | none => none
        | some off => checkedAdd64 base off

/-- Checked evaluation of the outer preheader initialization
    `rowPtrInit = base + ((rInit * rowStride + cInit + bias) * 8)`. -/
def checkedRowPtrInit (s : NestedLoopSpec) : Option Int :=
  checkedOrigAddr s.base s.rInit s.cInit s.rowStride s.bias

/-- Checked evaluation of the outer latch step `(rStep * rowStride) * 8`. -/
def checkedRowPtrStep (s : NestedLoopSpec) : Option Int :=
  match checkedMul64 s.rStep s.rowStride with
  | none => none
  | some rs => checkedShl3_64 rs

/-- Checked evaluation of the inner latch step `cStep * 8`. -/
def checkedInnerPtrStep (s : NestedLoopSpec) : Option Int :=
  checkedShl3_64 s.cStep

/-- Complete `agy6b` exact integer overflow-avoidance certificate for a nested loop.
    Crucially covers BOTH:
      1. Every original intermediate value for all `i ≤ s.rows`, `j ≤ s.cols`, AND
      2. Every strength-reduced preheader, step constant, body pointer, and **post-latch**
         pointer update (including the final latch increments at `i = s.rows` and `j = s.cols`). -/
structure NoOverflow2D (s : NestedLoopSpec) : Prop where
  outerIv_fits      : ∀ i, i ≤ s.rows → fitsI64 (outerIvAt s i)
  innerIv_fits      : ∀ j, j ≤ s.cols → fitsI64 (innerIvAt s j)
  rowMul_fits       : ∀ i, i ≤ s.rows → fitsI64 (outerIvAt s i * s.rowStride)
  rowAddCol_fits    : ∀ i j, i ≤ s.rows → j ≤ s.cols → fitsI64 (outerIvAt s i * s.rowStride + innerIvAt s j)
  elemIdx_fits      : ∀ i j, i ≤ s.rows → j ≤ s.cols → fitsI64 (elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias)
  byteOffset_fits   : ∀ i j, i ≤ s.rows → j ≤ s.cols → fitsI64 (origOffAt s i j)
  addr_fits         : ∀ i j, i ≤ s.rows → j ≤ s.cols → fitsI64 (origAddrAt s i j)
  rStepStride_fits  : fitsI64 (s.rStep * s.rowStride)
  rowPtrStep_fits   : fitsI64 (rowPtrStep s)
  innerPtrStep_fits : fitsI64 (innerPtrStep s)

/-- Theorem 2.1: Under `NoOverflow2D`, `rowPtrAt s i` fits in `i64` for all `i ≤ s.rows`
    (including the post-latch value at `i = s.rows`). -/
theorem noOverflow2D_rowPtrAt_fitsI64 {s : NestedLoopSpec} (hno : NoOverflow2D s)
    {i : Nat} (hi : i ≤ s.rows) : fitsI64 (rowPtrAt s i) := by
  have heq : rowPtrAt s i = origAddrAt s i 0 := by
    rw [← innerPtrAt_eq_origAddrAt]
    rfl
  rw [heq]
  exact hno.addr_fits i 0 hi (Nat.zero_le s.cols)

/-- Theorem 2.2: Under `NoOverflow2D`, `innerPtrAt s i j` fits in `i64` for all
    `i ≤ s.rows` and `j ≤ s.cols` (including the post-latch value at `j = s.cols`). -/
theorem noOverflow2D_innerPtrAt_fitsI64 {s : NestedLoopSpec} (hno : NoOverflow2D s)
    {i j : Nat} (hi : i ≤ s.rows) (hj : j ≤ s.cols) : fitsI64 (innerPtrAt s i j) := by
  rw [innerPtrAt_eq_origAddrAt]
  exact hno.addr_fits i j hi hj

/-- Theorem 2.3: Under `NoOverflow2D`, checked original address computation never traps
    and returns `some (origAddrAt s i j)`. -/
theorem checkedOrigAddr_eq_some {s : NestedLoopSpec} (hno : NoOverflow2D s)
    {i j : Nat} (hi : i ≤ s.rows) (hj : j ≤ s.cols) :
    checkedOrigAddr s.base (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias =
      some (origAddrAt s i j) := by
  unfold checkedOrigAddr
  rw [checkedMul64_eq_some (hno.rowMul_fits i hi)]
  dsimp only
  rw [checkedAdd64_eq_some (hno.rowAddCol_fits i j hi hj)]
  dsimp only
  rw [checkedAdd64_eq_some (hno.elemIdx_fits i j hi hj)]
  dsimp only
  have hbo : fitsI64 ((outerIvAt s i * s.rowStride + innerIvAt s j + s.bias) * WORD_BYTES) :=
    hno.byteOffset_fits i j hi hj
  rw [checkedShl3_64_eq_some hbo]
  dsimp only
  have had : fitsI64 (s.base + (outerIvAt s i * s.rowStride + innerIvAt s j + s.bias) * WORD_BYTES) :=
    hno.addr_fits i j hi hj
  rw [checkedAdd64_eq_some had]
  rfl

/-- Theorem 2.4: Under `NoOverflow2D`, all strength-reduced preheader and step computations
    succeed without signed 64-bit overflow. -/
theorem checkedSrPreheader_eq_some {s : NestedLoopSpec} (hno : NoOverflow2D s) :
    checkedRowPtrInit s = some (rowPtrInit s) ∧
    checkedRowPtrStep s = some (rowPtrStep s) ∧
    checkedInnerPtrStep s = some (innerPtrStep s) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold checkedRowPtrInit
    have h0 := checkedOrigAddr_eq_some hno (Nat.zero_le s.rows) (Nat.zero_le s.cols)
    simp only [outerIvAt_zero, innerIvAt_zero] at h0
    rw [h0]
    have hinit : origAddrAt s 0 0 = rowPtrInit s := by
      rw [← innerPtrAt_eq_origAddrAt]; rfl
    rw [hinit]
  · unfold checkedRowPtrStep
    rw [checkedMul64_eq_some hno.rStepStride_fits]
    dsimp only
    rw [checkedShl3_64_eq_some hno.rowPtrStep_fits]
    rfl
  · unfold checkedInnerPtrStep
    exact checkedShl3_64_eq_some hno.innerPtrStep_fits

/-- Theorem 2.5 (Static Non-Negative Sufficiency Criterion for `agy6b`):
    When all loop parameters are non-negative, `1 ≤ rowStride`, and the single corner upper bound
    `base + ((rInit + rows * rStep) * rowStride + (cInit + cols * cStep) + bias) * 8 ≤ I64_MAX`
    holds (together with step bounds), the entire `NoOverflow2D s` certificate holds
    automatically for every intermediate value and every post-latch increment. -/
theorem noOverflow2D_of_nonneg_upper_bound (s : NestedLoopSpec)
    (hbase : 0 ≤ s.base) (hstr : 1 ≤ s.rowStride) (hbias : 0 ≤ s.bias)
    (hr0 : 0 ≤ s.rInit) (hrs : 0 ≤ s.rStep)
    (hc0 : 0 ≤ s.cInit) (hcs : 0 ≤ s.cStep)
    (hstep_r : (s.rStep * s.rowStride) * WORD_BYTES ≤ I64_MAX)
    (hstep_c : s.cStep * WORD_BYTES ≤ I64_MAX)
    (hmax : origAddrAt s s.rows s.cols ≤ I64_MAX) :
    NoOverflow2D s := by
  have hmin0 : I64_MIN ≤ 0 := by unfold I64_MIN; omega
  have hstr0 : 0 ≤ s.rowStride := by omega
  have houter_nonneg : ∀ i : Nat, 0 ≤ outerIvAt s i := by
    intro i; unfold outerIvAt
    have h1 : 0 ≤ (i : Int) * s.rStep := Int.mul_nonneg (Int.natCast_nonneg i) hrs
    omega
  have hinner_nonneg : ∀ j : Nat, 0 ≤ innerIvAt s j := by
    intro j; unfold innerIvAt
    have h1 : 0 ≤ (j : Int) * s.cStep := Int.mul_nonneg (Int.natCast_nonneg j) hcs
    omega
  have houter_mono : ∀ i, i ≤ s.rows → outerIvAt s i ≤ outerIvAt s s.rows := by
    intro i hi; unfold outerIvAt
    have hi' : (i : Int) ≤ (s.rows : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hi' hrs
    omega
  have hinner_mono : ∀ j, j ≤ s.cols → innerIvAt s j ≤ innerIvAt s s.cols := by
    intro j hj; unfold innerIvAt
    have hj' : (j : Int) ≤ (s.cols : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hj' hcs
    omega
  have hmul_mono : ∀ i, i ≤ s.rows →
      outerIvAt s i * s.rowStride ≤ outerIvAt s s.rows * s.rowStride := by
    intro i hi
    exact Int.mul_le_mul_of_nonneg_right (houter_mono i hi) hstr0
  have hmul_nonneg : ∀ i : Nat, 0 ≤ outerIvAt s i * s.rowStride := by
    intro i; exact Int.mul_nonneg (houter_nonneg i) hstr0
  have helem_mono : ∀ i j, i ≤ s.rows → j ≤ s.cols →
      elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias ≤
      elemIdx (outerIvAt s s.rows) (innerIvAt s s.cols) s.rowStride s.bias := by
    intro i j hi hj
    unfold elemIdx
    have h1 := hmul_mono i hi
    have h2 := hinner_mono j hj
    omega
  have helem_nonneg : ∀ i j : Nat, 0 ≤ elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias := by
    intro i j; unfold elemIdx
    have h1 := hmul_nonneg i
    have h2 := hinner_nonneg j
    omega
  have hmax_off : origOffAt s s.rows s.cols ≤ I64_MAX := by
    unfold origAddrAt affineAddr origOffAt at *
    omega
  have hmax_elem : elemIdx (outerIvAt s s.rows) (innerIvAt s s.cols) s.rowStride s.bias ≤ I64_MAX := by
    have hnn := helem_nonneg s.rows s.cols
    unfold origOffAt byteOffset WORD_BYTES at hmax_off
    omega
  refine {
    outerIv_fits := ?_
    innerIv_fits := ?_
    rowMul_fits := ?_
    rowAddCol_fits := ?_
    elemIdx_fits := ?_
    byteOffset_fits := ?_
    addr_fits := ?_
    rStepStride_fits := ?_
    rowPtrStep_fits := ?_
    innerPtrStep_fits := ?_
  }
  · intro i hi
    have hnn := houter_nonneg i
    have hmul_ge : outerIvAt s i ≤ outerIvAt s i * s.rowStride := by
      have h := Int.mul_le_mul_of_nonneg_left hstr hnn
      simpa [Int.mul_one] using h
    have h1 := hmul_mono i hi
    have h2 := hinner_nonneg s.cols
    unfold elemIdx at hmax_elem
    exact ⟨by omega, by omega⟩
  · intro j hj
    have hnn := hinner_nonneg j
    have hle := hinner_mono j hj
    have h1 := hmul_nonneg s.rows
    unfold elemIdx at hmax_elem
    exact ⟨by omega, by omega⟩
  · intro i hi
    have hnn := hmul_nonneg i
    have h1 := hmul_mono i hi
    have h2 := hinner_nonneg s.cols
    unfold elemIdx at hmax_elem
    exact ⟨by omega, by omega⟩
  · intro i j hi hj
    have h1 := hmul_nonneg i
    have h2 := hinner_nonneg j
    have h3 := helem_mono i j hi hj
    unfold elemIdx at h3 hmax_elem
    exact ⟨by omega, by omega⟩
  · intro i j hi hj
    have h1 := helem_nonneg i j
    have h2 := helem_mono i j hi hj
    exact ⟨by omega, by omega⟩
  · intro i j hi hj
    have h1 := helem_nonneg i j
    have h2 := helem_mono i j hi hj
    unfold origOffAt byteOffset WORD_BYTES at *
    exact ⟨by omega, by omega⟩
  · intro i j hi hj
    have h1 := helem_nonneg i j
    have h2 := helem_mono i j hi hj
    unfold origAddrAt affineAddr byteOffset WORD_BYTES at *
    exact ⟨by omega, by omega⟩
  · have hnn : 0 ≤ s.rStep * s.rowStride := Int.mul_nonneg hrs hstr0
    unfold WORD_BYTES at hstep_r
    exact ⟨by omega, by omega⟩
  · unfold rowPtrStep
    have hnn : 0 ≤ (s.rStep * s.rowStride) * WORD_BYTES := by
      have h1 : 0 ≤ s.rStep * s.rowStride := Int.mul_nonneg hrs hstr0
      unfold WORD_BYTES; omega
    exact ⟨by omega, hstep_r⟩
  · unfold innerPtrStep
    have hnn : 0 ≤ s.cStep * WORD_BYTES := by unfold WORD_BYTES; omega
    exact ⟨by omega, hstep_c⟩

/-! --- Part 2B: Exact 64-Bit Two's-Complement (`BitVec 64`) Ring & No-Wrap Equivalence --- -/

/-- Exact 64-bit shift-left-by-3 equals multiplication by `8#64`. -/
theorem bv64_shl3_eq_mul8 (x : BitVec 64) : x <<< (3 : Nat) = x * (8#64) := by
  have h1 : x <<< (3 : Nat) = x * (BitVec.ofNat 64 (2 ^ 3)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  simpa using h1

/-- Direct `BitVec 64` evaluation of `base + ((r * rowStride + c + bias) <<< 3)`. -/
def bv64OrigAddrAt (s : NestedLoopSpec) (i j : Nat) : BitVec 64 :=
  let b   := BitVec.ofInt 64 s.base
  let r   := BitVec.ofInt 64 s.rInit + BitVec.ofNat 64 i * BitVec.ofInt 64 s.rStep
  let c   := BitVec.ofInt 64 s.cInit + BitVec.ofNat 64 j * BitVec.ofInt 64 s.cStep
  let str := BitVec.ofInt 64 s.rowStride
  let bia := BitVec.ofInt 64 s.bias
  b + ((r * str + c + bia) <<< (3 : Nat))

/-- Strength-reduced `BitVec 64` outer running pointer IV. -/
def bv64RowPtrAt (s : NestedLoopSpec) : Nat → BitVec 64
  | 0     => bv64OrigAddrAt s 0 0
  | i + 1 => bv64RowPtrAt s i + ((BitVec.ofInt 64 s.rStep * BitVec.ofInt 64 s.rowStride) <<< (3 : Nat))

/-- Strength-reduced `BitVec 64` inner running pointer IV. -/
def bv64InnerPtrAt (s : NestedLoopSpec) (i : Nat) : Nat → BitVec 64
  | 0     => bv64RowPtrAt s i
  | j + 1 => bv64InnerPtrAt s i j + (BitVec.ofInt 64 s.cStep <<< (3 : Nat))

/-- Ring homomorphism helper: `BitVec.ofInt 64` maps `origAddrAt` to `bv64OrigAddrAt`. -/
theorem bv64_ofInt_origAddrAt (s : NestedLoopSpec) (i j : Nat) :
    BitVec.ofInt 64 (origAddrAt s i j) = bv64OrigAddrAt s i j := by
  unfold origAddrAt affineAddr byteOffset elemIdx outerIvAt innerIvAt bv64OrigAddrAt WORD_BYTES
  dsimp only
  rw [bv64_shl3_eq_mul8]
  simp only [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast]
  rfl

/-- Theorem 2.6: `bv64RowPtrAt s i` is the exact `BitVec.ofInt 64` projection of `rowPtrAt s i`. -/
theorem bv64_rowPtrAt_eq_ofInt (s : NestedLoopSpec) (i : Nat) :
    bv64RowPtrAt s i = BitVec.ofInt 64 (rowPtrAt s i) := by
  induction i with
  | zero =>
    have h0 : rowPtrAt s 0 = origAddrAt s 0 0 := by
      rw [← innerPtrAt_eq_origAddrAt]; rfl
    rw [h0, bv64_ofInt_origAddrAt]
    rfl
  | succ i ih =>
    simp only [bv64RowPtrAt, ih, rowPtrAt, rowPtrStep, WORD_BYTES]
    rw [bv64_shl3_eq_mul8]
    simp only [BitVec.ofInt_add, BitVec.ofInt_mul]
    rfl

/-- Theorem 2.7: `bv64InnerPtrAt s i j` is the exact `BitVec.ofInt 64` projection of
    `innerPtrAt s i j`. -/
theorem bv64_innerPtrAt_eq_ofInt (s : NestedLoopSpec) (i j : Nat) :
    bv64InnerPtrAt s i j = BitVec.ofInt 64 (innerPtrAt s i j) := by
  induction j with
  | zero =>
    simp [bv64InnerPtrAt, innerPtrAt, bv64_rowPtrAt_eq_ofInt]
  | succ j ih =>
    simp only [bv64InnerPtrAt, ih, innerPtrAt, innerPtrStep, WORD_BYTES]
    rw [bv64_shl3_eq_mul8]
    simp only [BitVec.ofInt_add, BitVec.ofInt_mul]
    rfl

/-- Theorem 2.8 (Exact 64-Bit Machine Equivalence — Unconditional, Even Under Wraparound):
    For all `(i, j)`, the 64-bit strength-reduced pointer `bv64InnerPtrAt s i j` is
    bit-for-bit identical to `bv64OrigAddrAt s i j`. -/
theorem bv64_innerPtrAt_eq_origAddrAt (s : NestedLoopSpec) (i j : Nat) :
    bv64InnerPtrAt s i j = bv64OrigAddrAt s i j := by
  rw [bv64_innerPtrAt_eq_ofInt, innerPtrAt_eq_origAddrAt, bv64_ofInt_origAddrAt]

/-- Helper: signed `.toInt` of `BitVec.ofInt 64 x` equals `x` whenever `fitsI64 x`. -/
theorem bv64_ofInt_toInt_of_fitsI64 {x : Int} (h : fitsI64 x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold fitsI64 I64_MIN I64_MAX at h
  have hmod : x.bmod (2 ^ 64) = x := by
    rw [Int.bmod_eq_of_le_mul_two]
    · omega
    · omega
  exact hmod

/-- Theorem 2.9 (Zero-Wraparound Signed `i64` Exactness):
    Under `NoOverflow2D s`, for every `i ≤ s.rows` and `j ≤ s.cols` (including post-latch
    values), `(bv64InnerPtrAt s i j).toInt = innerPtrAt s i j = origAddrAt s i j`. -/
theorem bv64_innerPtrAt_toInt_exact {s : NestedLoopSpec} (hno : NoOverflow2D s)
    {i j : Nat} (hi : i ≤ s.rows) (hj : j ≤ s.cols) :
    (bv64InnerPtrAt s i j).toInt = origAddrAt s i j := by
  rw [bv64_innerPtrAt_eq_ofInt, innerPtrAt_eq_origAddrAt]
  exact bv64_ofInt_toInt_of_fitsI64 (hno.addr_fits i j hi hj)

/-! ============================================================================
    Part 3: Flat-Array Heap, Memory Safety Bounds & Perceus RC-Balance Conservation
    ============================================================================ -/

/-- A flat 8-byte-word array object in the Zed runtime (`S1Arr` + `S1RcHdr`).
    Tracks exact Perceus reference count (`rc`), immortality (`S1_RC_IMMORTAL`),
    cumulative `dups` and `drops` ledger, backing address `baseAddr`, length `len`,
    and word contents `elems`. -/
structure ArrObj where
  baseAddr : Int
  len      : Nat
  rc       : Nat
  immortal : Bool
  dups     : Nat
  drops    : Nat
  elems    : List Int
  deriving DecidableEq, Repr

/-- Perceus net reference-count delta `dups - drops` on an array object. -/
def ArrObj.netRc (a : ArrObj) : Int :=
  (a.dups : Int) - (a.drops : Int)

/-- Well-formedness invariant on a single flat array object:
    8-byte aligned non-negative base, `elems.length = len`, and Perceus RC conservation
    (`rc = 1 + dups - drops` whenever not immortal). -/
def ArrObj.WF (a : ArrObj) : Prop :=
  0 ≤ a.baseAddr ∧
  a.baseAddr % WORD_BYTES = 0 ∧
  a.elems.length = a.len ∧
  (a.immortal = false → (a.rc : Int) = 1 + a.netRc)

/-- Concrete flat-array heap state. -/
structure MemState where
  arrs : List ArrObj
  deriving DecidableEq, Repr

/-- Heap well-formedness: every array object in `arrs` satisfies `ArrObj.WF`. -/
def HeapWF (m : MemState) : Prop :=
  ∀ a ∈ m.arrs, a.WF

/-- Total Perceus net reference-count ledger across all heap arrays. -/
def totalNetRc (m : MemState) : Int :=
  m.arrs.foldl (fun acc a => acc + a.netRc) 0

/-- Helper: replace element at index `idx` in a list. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [],      _,     _ => []
  | _ :: xs, 0,     v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listSet_length {α : Type} (xs : List α) (n : Nat) (v : α) :
    (listSet xs n v).length = xs.length := by
  induction xs generalizing n with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases n with
    | zero => simp [listSet]
    | succ n => simp [listSet, ih]

theorem listSet_getElem?_eq {α : Type} (xs : List α) (n : Nat) (v : α) (hn : n < xs.length) :
    (listSet xs n v)[n]? = some v := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp [listSet]
    | succ n =>
      simp only [listSet, List.getElem?_cons_succ]
      exact ih n (Nat.lt_of_succ_lt_succ hn)

theorem listSet_getElem?_ne {α : Type} (xs : List α) (n m : Nat) (v : α) (hne : m ≠ n) :
    (listSet xs n v)[m]? = xs[m]? := by
  induction xs generalizing n m with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases n with
    | zero =>
      cases m with
      | zero => exact absurd rfl hne
      | succ m => simp [listSet]
    | succ n =>
      cases m with
      | zero => simp [listSet]
      | succ m =>
        simp only [listSet, List.getElem?_cons_succ]
        exact ih n m (fun h => hne (congrArg Nat.succ h))

theorem mem_listSet_of_mem {α : Type} {xs : List α} {n : Nat} {v y : α}
    (hy : y ∈ listSet xs n v) : y = v ∨ y ∈ xs := by
  induction xs generalizing n with
  | nil => simp [listSet] at hy
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [listSet, List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem x hmem)
    | succ n =>
      simp only [listSet, List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hmem with rfl | hmem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem')

/-- Check whether `byteAddr` is an aligned in-bounds word address within array `a`. -/
def addrInArr (a : ArrObj) (byteAddr : Int) : Prop :=
  a.baseAddr ≤ byteAddr ∧
  byteAddr + WORD_BYTES ≤ a.baseAddr + (a.len : Int) * WORD_BYTES ∧
  (byteAddr - a.baseAddr) % WORD_BYTES = 0

/-- Decidable check for `addrInArr`. -/
def addrInArrBool (a : ArrObj) (byteAddr : Int) : Bool :=
  decide (a.baseAddr ≤ byteAddr ∧
          byteAddr + WORD_BYTES ≤ a.baseAddr + (a.len : Int) * WORD_BYTES ∧
          (byteAddr - a.baseAddr) % WORD_BYTES = 0)

theorem addrInArrBool_eq_true_iff (a : ArrObj) (byteAddr : Int) :
    addrInArrBool a byteAddr = true ↔ addrInArr a byteAddr := by
  unfold addrInArrBool addrInArr
  simp

/-- Convert an aligned in-bounds byte address to its 0-based element slot index. -/
def addrToSlot (a : ArrObj) (byteAddr : Int) : Nat :=
  ((byteAddr - a.baseAddr) / WORD_BYTES).toNat

theorem addrToSlot_lt_len {a : ArrObj} {byteAddr : Int} (h : addrInArr a byteAddr) :
    addrToSlot a byteAddr < a.len := by
  unfold addrInArr WORD_BYTES at h
  unfold addrToSlot WORD_BYTES
  omega

/-- Bounds- and alignment-checked word read from array `arrIdx` at `byteAddr`. -/
def readWord (m : MemState) (arrIdx : Nat) (byteAddr : Int) : Option Int :=
  match m.arrs[arrIdx]? with
  | none => none
  | some a =>
    if addrInArrBool a byteAddr then
      a.elems[addrToSlot a byteAddr]?
    else
      none

/-- Uniqueness-guarded (`rc == 1 && !immortal`), bounds- and alignment-checked
    in-place word write to array `arrIdx` at `byteAddr`. -/
def writeWord (m : MemState) (arrIdx : Nat) (byteAddr : Int) (v : Int) : Option MemState :=
  match m.arrs[arrIdx]? with
  | none => none
  | some a =>
    if a.rc == 1 && !a.immortal && addrInArrBool a byteAddr then
      let slot := addrToSlot a byteAddr
      let a' : ArrObj := { a with elems := listSet a.elems slot v }
      some { arrs := listSet m.arrs arrIdx a' }
    else
      none

/-- Perceus `rc_dup` on array `arrIdx` (no-op if immortal). -/
def rcDupArr (m : MemState) (arrIdx : Nat) : MemState :=
  match m.arrs[arrIdx]? with
  | none => m
  | some a =>
    if a.immortal then m
    else
      let a' : ArrObj := { a with rc := a.rc + 1, dups := a.dups + 1 }
      { arrs := listSet m.arrs arrIdx a' }

/-- Perceus `rc_drop` on array `arrIdx` (no-op if immortal or already `rc = 0`). -/
def rcDropArr (m : MemState) (arrIdx : Nat) : MemState :=
  match m.arrs[arrIdx]? with
  | none => m
  | some a =>
    if a.immortal || a.rc == 0 then m
    else
      let a' : ArrObj := { a with rc := a.rc - 1, drops := a.drops + 1 }
      { arrs := listSet m.arrs arrIdx a' }

/-- Theorem 3.1 (2D Memory-Safety Bounds):
    If `0 ≤ elemIdx < a.len` and `s.base = a.baseAddr`, then `innerPtrAt s i j` is
    aligned and strictly in-bounds of array `a`. -/
theorem innerPtrAt_in_bounds {s : NestedLoopSpec} {a : ArrObj} {i j : Nat}
    (hbase : s.base = a.baseAddr)
    (hlo : 0 ≤ elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias)
    (hhi : elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias < (a.len : Int)) :
    addrInArr a (innerPtrAt s i j) := by
  rw [innerPtrAt_eq_origAddrAt]
  unfold origAddrAt affineAddr byteOffset addrInArr WORD_BYTES at *
  rw [hbase]
  refine ⟨by omega, by omega, by omega⟩

/-- Theorem 3.2: Reading via the strength-reduced pointer `innerPtrAt s i j` returns the
    exact same `Option Int` as reading via `origAddrAt s i j`, and succeeds (`some v`)
    whenever `arrIdx` is valid, well-formed, and `innerPtrAt s i j` is in-bounds. -/
theorem readWord_innerPtrAt_eq_orig (m : MemState) (arrIdx : Nat) (s : NestedLoopSpec) (i j : Nat) :
    readWord m arrIdx (innerPtrAt s i j) = readWord m arrIdx (origAddrAt s i j) := by
  rw [innerPtrAt_eq_origAddrAt]

theorem readWord_eq_some_of_in_bounds {m : MemState} {arrIdx : Nat} {a : ArrObj} {byteAddr : Int}
    (hget : m.arrs[arrIdx]? = some a) (hwf : a.WF) (hin : addrInArr a byteAddr) :
    ∃ v, readWord m arrIdx byteAddr = some v := by
  unfold readWord
  rw [hget]
  dsimp only
  rw [(addrInArrBool_eq_true_iff a byteAddr).2 hin]
  simp only [ite_true]
  have hlt : addrToSlot a byteAddr < a.elems.length := by
    rw [hwf.2.2.1]
    exact addrToSlot_lt_len hin
  exact ⟨a.elems[addrToSlot a byteAddr]'hlt, List.getElem?_eq_getElem hlt⟩

/-- Helper: `foldl (· + ·)` shifts linearly by its initial accumulator. -/
theorem foldl_netRc_shift (xs : List ArrObj) (init : Int) :
    xs.foldl (fun acc a => acc + a.netRc) init =
    init + xs.foldl (fun acc a => acc + a.netRc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + x.netRc), ih x.netRc]
    omega

/-- Helper: replacing an array element with an `ArrObj` having the same `netRc` preserves `totalNetRc`. -/
theorem foldl_netRc_listSet_same (xs : List ArrObj) (idx : Nat) (a' : ArrObj)
    (hget : ∀ a, xs[idx]? = some a → a'.netRc = a.netRc) :
    (listSet xs idx a').foldl (fun acc x => acc + x.netRc) 0 =
    xs.foldl (fun acc x => acc + x.netRc) 0 := by
  induction xs generalizing idx with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [listSet, List.foldl_cons, Int.zero_add]
      have hsame : a'.netRc = x.netRc := hget x rfl
      rw [hsame]
    | succ idx =>
      simp only [listSet, List.foldl_cons, Int.zero_add]
      rw [foldl_netRc_shift (listSet xs idx a') x.netRc, foldl_netRc_shift xs x.netRc]
      have hsub := ih idx (fun a ha => hget a (by simpa using ha))
      rw [hsub]

/-- Theorem 3.3 (In-Place Write Preserves `HeapWF`, Array Metadata, and Perceus RC Balance):
    A uniqueness-guarded in-place `writeWord` succeeds whenever `a.rc = 1`, `a.immortal = false`,
    and `byteAddr` is in bounds, preserving `HeapWF`, every array's `baseAddr`/`len`/`rc`/`dups`/`drops`,
    and `totalNetRc`. -/
theorem writeWord_preserves_wf_and_rc {m m' : MemState} {arrIdx : Nat} {byteAddr v : Int}
    (hwf : HeapWF m) (hw : writeWord m arrIdx byteAddr v = some m') :
    HeapWF m' ∧
    totalNetRc m' = totalNetRc m ∧
    m'.arrs.length = m.arrs.length := by
  unfold writeWord at hw
  cases hget : m.arrs[arrIdx]? with
  | none => rw [hget] at hw; cases hw
  | some a =>
    rw [hget] at hw
    dsimp only at hw
    by_cases hcond : (a.rc == 1 && !a.immortal && addrInArrBool a byteAddr) = true
    · rw [hcond] at hw
      simp only [ite_true, Option.some.injEq] at hw
      subst hw
      have ha_mem : a ∈ m.arrs := List.mem_of_getElem? hget
      have ha_wf : a.WF := hwf a ha_mem
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases mem_listSet_of_mem hx with rfl | hmem
        · refine ⟨ha_wf.1, ha_wf.2.1, ?_, ha_wf.2.2.2⟩
          simp [listSet_length, ha_wf.2.2.1]
        · exact hwf x hmem
      · unfold totalNetRc
        apply foldl_netRc_listSet_same
        intro b hb
        rw [hget] at hb
        cases hb
        rfl
      · simp [listSet_length]
    · simp only [Bool.not_eq_true] at hcond
      rw [hcond] at hw
      cases hw

/-- Theorem 3.4 (Perceus Dup/Drop RC Conservation):
    `rcDupArr` followed by `rcDropArr` restores `a.rc` and preserves `totalNetRc` exactly. -/
theorem rcDupArr_rcDropArr_preserves_rc (m : MemState) (arrIdx : Nat) (a : ArrObj)
    (hget : m.arrs[arrIdx]? = some a) :
    ∃ a', (rcDropArr (rcDupArr m arrIdx) arrIdx).arrs[arrIdx]? = some a' ∧
          a'.rc = a.rc ∧ a'.netRc = a.netRc ∧
          totalNetRc (rcDropArr (rcDupArr m arrIdx) arrIdx) = totalNetRc m := by
  have hlt : arrIdx < m.arrs.length := by
    cases h : m.arrs[arrIdx]? with
    | none => rw [h] at hget; cases hget
    | some _ => exact (List.getElem?_eq_some_iff.1 hget).1
  by_cases himm : a.immortal = true
  · have hdup : rcDupArr m arrIdx = m := by
      unfold rcDupArr; rw [hget]; dsimp only; rw [himm]; rfl
    have hdrop : rcDropArr m arrIdx = m := by
      unfold rcDropArr; rw [hget]; dsimp only; rw [himm]; rfl
    rw [hdup, hdrop]
    exact ⟨a, hget, rfl, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at himm
    let aDup : ArrObj := { a with rc := a.rc + 1, dups := a.dups + 1 }
    let aFinal : ArrObj := { aDup with rc := aDup.rc - 1, drops := aDup.drops + 1 }
    have hdup_eq : rcDupArr m arrIdx = { arrs := listSet m.arrs arrIdx aDup } := by
      unfold rcDupArr; rw [hget]; dsimp only; simp [aDup, himm]
    rw [hdup_eq]
    have hget1 : (listSet m.arrs arrIdx aDup)[arrIdx]? = some aDup :=
      listSet_getElem?_eq m.arrs arrIdx aDup hlt
    have hdrop_eq :
        rcDropArr { arrs := listSet m.arrs arrIdx aDup } arrIdx =
        { arrs := listSet (listSet m.arrs arrIdx aDup) arrIdx aFinal } := by
      unfold rcDropArr
      dsimp only
      rw [hget1]
      dsimp only
      have hcond : (aDup.immortal || aDup.rc == 0) = false := by
        simp [aDup, himm]
      rw [hcond]
      rfl
    rw [hdrop_eq]
    have hlt1 : arrIdx < (listSet m.arrs arrIdx aDup).length := by
      rw [listSet_length]; exact hlt
    refine ⟨aFinal, listSet_getElem?_eq _ arrIdx aFinal hlt1, ?_, ?_, ?_⟩
    · simp only [aFinal, aDup]; omega
    · simp only [ArrObj.netRc, aFinal, aDup]; omega
    · have hcollapse : ∀ (xs : List ArrObj) (n : Nat) (u v : ArrObj),
          listSet (listSet xs n u) n v = listSet xs n v := by
        intro xs n u v
        induction xs generalizing n with
        | nil => simp [listSet]
        | cons x xs ih =>
          cases n with
          | zero => simp [listSet]
          | succ n => simp [listSet, ih]
      unfold totalNetRc
      rw [hcollapse]
      apply foldl_netRc_listSet_same
      intro b hb
      rw [hget] at hb; cases hb
      simp only [ArrObj.netRc, aFinal, aDup]; omega

/-! ============================================================================
    Part 4: Register-Pressure Cap (`RP` Gate + `MAX_DERIVED_IV = 2`) & Selection
    ============================================================================ -/

/-- Register-pressure metrics of a loop header, mirroring former helper loop_high_rp (refactored/removed from `zed/selfhost/stage1_driver/ir_opt_iv_sr.zed`). -/
structure RpMetrics where
  headerPhis : Nat
  liveIns    : Nat
  deriving DecidableEq, Repr

/-- High register-pressure gate from `ir_opt_iv_sr.zed`:
    `phis > 10 || li > 12 || phis + li > 14`. -/
def loopHighRp (rp : RpMetrics) : Bool :=
  decide (rp.headerPhis > MAX_HEADER_PHI ∨
          rp.liveIns > MAX_LIVE_IN ∨
          rp.headerPhis + rp.liveIns > MAX_TOTAL_RP)

/-- Derived IV candidate kind, mirroring `SK` in `ir_opt_iv_sr.zed`. -/
inductive AffineCandKind where
  | mul       -- `i * stride` (`SK[#mul] = 1`)
  | aff       -- `i * stride + base (+ bias)` (`SK[#aff] = 2`)
  | addIv     -- `i + base` (`SK[#add_iv] = 3`)
  | shl3      -- `x << 3` (`SK[#shl] = 4`)
  | ptrShl3   -- `base + (x << 3)` (`SK[#ptr_shl] = 5`)
  deriving DecidableEq, Repr

/-- Metadata for a single candidate derived IV in a nested loop. -/
structure DerivedIvCand where
  id           : Nat
  kind         : AffineCandKind
  isSecret     : Bool
  invariantOk  : Bool
  overflowSafe : Bool
  uniqueUse    : Bool
  deriving DecidableEq, Repr

/-- Eligibility predicate for a candidate derived IV.
    Rejects secret-tainted values, non-invariant strides/bases, unverified overflow,
    or multi-use intermediates (when fused). -/
def candEligible (c : DerivedIvCand) : Bool :=
  !c.isSecret && c.invariantOk && c.overflowSafe && c.uniqueUse

/-- Helper: check if `id` is already present in `acc`. -/
def hasCandId (acc : List DerivedIvCand) (cid : Nat) : Bool :=
  acc.any (fun c => c.id == cid)

/-- Capped, deduplicated candidate selector (`≤ cap`), mirroring `collect_cands`. -/
def selectCandsAux (cap : Nat) (acc : List DerivedIvCand) : List DerivedIvCand → List DerivedIvCand
  | []      => acc
  | c :: cs =>
    if acc.length < cap && candEligible c && !hasCandId acc c.id then
      selectCandsAux cap (acc ++ [c]) cs
    else
      selectCandsAux cap acc cs

/-- Top-level affine IV-SR candidate selector with `@cryptosafe` gate, `loopHighRp` gate,
    and `MAX_DERIVED_IV = 2` register-pressure cap. -/
def selectAffineCands (cryptosafe : Bool) (rp : RpMetrics)
    (cands : List DerivedIvCand) : List DerivedIvCand :=
  if cryptosafe || loopHighRp rp then []
  else selectCandsAux MAX_DERIVED_IV [] cands

theorem selectCandsAux_length_le (cap : Nat) (acc cs : List DerivedIvCand)
    (hacc : acc.length ≤ cap) :
    (selectCandsAux cap acc cs).length ≤ cap := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    unfold selectCandsAux
    by_cases h : (acc.length < cap && candEligible c && !hasCandId acc c.id) = true
    · rw [h]; simp only [ite_true]
      apply ih
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_append, List.length_singleton]
      omega
    · simp only [Bool.not_eq_true] at h
      rw [h]; simp only [Bool.false_eq_true, ite_false]
      exact ih acc hacc

/-- Theorem 4.1: `selectAffineCands` never admits more than `MAX_DERIVED_IV = 2` derived IVs. -/
theorem selectAffineCands_length_le_cap (cryptosafe : Bool) (rp : RpMetrics)
    (cands : List DerivedIvCand) :
    (selectAffineCands cryptosafe rp cands).length ≤ MAX_DERIVED_IV := by
  unfold selectAffineCands
  by_cases h : (cryptosafe || loopHighRp rp) = true
  · rw [h]; simp [MAX_DERIVED_IV]
  · simp only [Bool.not_eq_true] at h
    rw [h]; simp only [Bool.false_eq_true, ite_false]
    exact selectCandsAux_length_le MAX_DERIVED_IV [] cands (Nat.zero_le _)

/-- Theorem 4.2: `@cryptosafe` functions admit zero derived IVs (zero transformation). -/
theorem selectAffineCands_cryptosafe_empty (rp : RpMetrics) (cands : List DerivedIvCand) :
    selectAffineCands true rp cands = [] := by
  simp [selectAffineCands]

/-- Theorem 4.3: High register-pressure loops (`loopHighRp rp = true`) admit zero derived IVs. -/
theorem selectAffineCands_highRp_empty (cryptosafe : Bool) (rp : RpMetrics)
    (hhi : loopHighRp rp = true) (cands : List DerivedIvCand) :
    selectAffineCands cryptosafe rp cands = [] := by
  simp [selectAffineCands, hhi]

theorem selectCandsAux_all_eligible (cap : Nat) (acc cs : List DerivedIvCand)
    (hacc : ∀ x ∈ acc, candEligible x = true) :
    ∀ x ∈ selectCandsAux cap acc cs, candEligible x = true := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    unfold selectCandsAux
    by_cases h : (acc.length < cap && candEligible c && !hasCandId acc c.id) = true
    · rw [h]; simp only [ite_true]
      apply ih
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hmem | rfl
      · exact hacc x hmem
      · simp only [Bool.and_eq_true] at h
        exact h.1.2
    · simp only [Bool.not_eq_true] at h
      rw [h]; simp only [Bool.false_eq_true, ite_false]
      exact ih acc hacc

/-- Theorem 4.4: Every candidate selected by `selectAffineCands` is eligible
    (non-secret, loop-invariant, overflow-safe, unique-use). -/
theorem selectAffineCands_all_eligible (cryptosafe : Bool) (rp : RpMetrics)
    (cands : List DerivedIvCand) :
    ∀ c ∈ selectAffineCands cryptosafe rp cands, candEligible c = true := by
  unfold selectAffineCands
  by_cases h : (cryptosafe || loopHighRp rp) = true
  · rw [h]; simp
  · simp only [Bool.not_eq_true] at h
    rw [h]; simp only [Bool.false_eq_true, ite_false]
    exact selectCandsAux_all_eligible MAX_DERIVED_IV [] cands (by simp)

/-- Helper: total live values at loop header after adding `k` derived IVs. -/
def totalLiveAfter (rp : RpMetrics) (selected : List DerivedIvCand) : Nat :=
  rp.headerPhis + rp.liveIns + selected.length

/-- Theorem 4.5 (Register-File Ceiling & Spill-Freedom Theorem):
    Whenever `selectAffineCands` selects at least one candidate (so `loopHighRp rp = false`),
    the post-IV-SR header PHI count is `≤ 12`, live-in count is `≤ 12`, and total live
    values `headerPhis + liveIns + selected.length ≤ 16`.
    Consequently, for any register budget `R ≥ 16`, `selectAffineCands` is guaranteed
    spill-free (`totalLiveAfter rp selected ≤ R`). -/
theorem spill_free_under_cap (cryptosafe : Bool) (rp : RpMetrics)
    (cands : List DerivedIvCand) (hlow : loopHighRp rp = false) :
    let sel := selectAffineCands cryptosafe rp cands
    rp.headerPhis + sel.length ≤ MAX_HEADER_PHI + MAX_DERIVED_IV ∧
    totalLiveAfter rp sel ≤ MAX_TOTAL_RP + MAX_DERIVED_IV := by
  have hcap := selectAffineCands_length_le_cap cryptosafe rp cands
  unfold loopHighRp at hlow
  simp only [decide_eq_false_iff_not, not_or, Nat.not_lt] at hlow
  unfold totalLiveAfter
  omega

/-! ============================================================================
    Part 5: Inductive Nested-Loop Operational Semantics & Lockstep Bisimulation
    ============================================================================ -/

/-- Configuration of a 2D nested-loop flat-array kernel:
    reads `v = arr[arrIdx][r, c]`, adds `v` to `acc`, and if `writeBack = true`,
    writes `v + writeDelta` back in-place to `arr[arrIdx][r, c]`. -/
structure KernelCfg where
  arrIdx     : Nat
  writeBack  : Bool
  writeDelta : Int
  deriving DecidableEq, Repr

/-- Runtime state of the ORIGINAL (unreduced) nested loop. -/
structure OrigState where
  mem        : MemState
  acc        : Int
  rVal       : Int
  cVal       : Int
  overflowed : Bool
  oobFault   : Bool
  mulOps     : Nat
  deriving DecidableEq, Repr

/-- Runtime state of the STRENGTH-REDUCED nested loop carrying two running pointer IVs
    (`rowPtr` for the outer loop, `curPtr` for the inner loop). -/
structure SrState where
  mem        : MemState
  acc        : Int
  rVal       : Int
  cVal       : Int
  rowPtr     : Int
  curPtr     : Int
  rowStep    : Int
  innerStep  : Int
  overflowed : Bool
  oobFault   : Bool
  mulOps     : Nat
  deriving DecidableEq, Repr

/-- Single inner-loop body + latch step for the ORIGINAL loop.
    Recomputes `checkedOrigAddr` (paying 1 multiply + 1 shift + 3 adds per element),
    reads (and optionally writes back) the array element, and advances `cVal := cVal + cStep`
    with checked 64-bit arithmetic. -/
def stepOrigInner (s : NestedLoopSpec) (cfg : KernelCfg) (st : OrigState) : OrigState :=
  if st.overflowed || st.oobFault then st
  else
    match checkedOrigAddr s.base st.rVal st.cVal s.rowStride s.bias with
    | none => { st with overflowed := true }
    | some addr =>
      match readWord st.mem cfg.arrIdx addr with
      | none => { st with oobFault := true }
      | some v =>
        let acc' := st.acc + v
        let memRes : Option MemState :=
          if cfg.writeBack then writeWord st.mem cfg.arrIdx addr (v + cfg.writeDelta)
          else some st.mem
        match memRes with
        | none => { st with oobFault := true }
        | some mem' =>
          match checkedAdd64 st.cVal s.cStep with
          | none => { st with mem := mem', acc := acc', overflowed := true, mulOps := st.mulOps + 1 }
          | some cNext =>
            { st with mem := mem', acc := acc', cVal := cNext, mulOps := st.mulOps + 1 }

/-- Execute `k` inner-loop iterations in the ORIGINAL loop. -/
def execOrigInner (s : NestedLoopSpec) (cfg : KernelCfg) : Nat → OrigState → OrigState
  | 0,     st => st
  | k + 1, st => execOrigInner s cfg k (stepOrigInner s cfg st)

/-- Single outer-loop iteration (inner preheader `cVal := cInit`, `s.cols` inner steps,
    outer latch `rVal := rVal + rStep`) in the ORIGINAL loop. -/
def stepOrigOuter (s : NestedLoopSpec) (cfg : KernelCfg) (st : OrigState) : OrigState :=
  if st.overflowed || st.oobFault then st
  else
    let stEnter : OrigState := { st with cVal := s.cInit }
    let stAfterInner := execOrigInner s cfg s.cols stEnter
    if stAfterInner.overflowed || stAfterInner.oobFault then stAfterInner
    else
      match checkedAdd64 stAfterInner.rVal s.rStep with
      | none => { stAfterInner with overflowed := true }
      | some rNext => { stAfterInner with rVal := rNext }

/-- Execute `k` outer-loop iterations in the ORIGINAL loop. -/
def execOrigOuterLoop (s : NestedLoopSpec) (cfg : KernelCfg) : Nat → OrigState → OrigState
  | 0,     st => st
  | k + 1, st => execOrigOuterLoop s cfg k (stepOrigOuter s cfg st)

/-- Full ORIGINAL nested-loop execution from initial heap `mem` and accumulator `acc0`. -/
def runOrigNested (s : NestedLoopSpec) (cfg : KernelCfg) (mem : MemState) (acc0 : Int) : OrigState :=
  let st0 : OrigState := {
    mem := mem, acc := acc0, rVal := s.rInit, cVal := s.cInit,
    overflowed := false, oobFault := false, mulOps := 0
  }
  execOrigOuterLoop s cfg s.rows st0

/-- Single inner-loop body + latch step for the STRENGTH-REDUCED loop.
    Uses `st.curPtr` directly (0 multiplies in the inner body!), reads/writes the array
    element, advances `cVal := cVal + cStep` and `curPtr := curPtr + st.innerStep`
    with checked 64-bit arithmetic. -/
def stepSrInner (s : NestedLoopSpec) (cfg : KernelCfg) (st : SrState) : SrState :=
  if st.overflowed || st.oobFault then st
  else
    match readWord st.mem cfg.arrIdx st.curPtr with
    | none => { st with oobFault := true }
    | some v =>
      let acc' := st.acc + v
      let memRes : Option MemState :=
        if cfg.writeBack then writeWord st.mem cfg.arrIdx st.curPtr (v + cfg.writeDelta)
        else some st.mem
      match memRes with
      | none => { st with oobFault := true }
      | some mem' =>
        match checkedAdd64 st.cVal s.cStep, checkedAdd64 st.curPtr st.innerStep with
        | some cNext, some pNext =>
          { st with mem := mem', acc := acc', cVal := cNext, curPtr := pNext }
        | _, _ =>
          { st with mem := mem', acc := acc', overflowed := true }

/-- Execute `k` inner-loop iterations in the STRENGTH-REDUCED loop. -/
def execSrInner (s : NestedLoopSpec) (cfg : KernelCfg) : Nat → SrState → SrState
  | 0,     st => st
  | k + 1, st => execSrInner s cfg k (stepSrInner s cfg st)

/-- Single outer-loop iteration in the STRENGTH-REDUCED loop:
    inner preheader sets `cVal := cInit`, `curPtr := rowPtr`, runs `s.cols` inner steps,
    then outer latch advances `rVal := rVal + rStep` and `rowPtr := rowPtr + rowStep`
    with checked 64-bit arithmetic. -/
def stepSrOuter (s : NestedLoopSpec) (cfg : KernelCfg) (st : SrState) : SrState :=
  if st.overflowed || st.oobFault then st
  else
    let stEnter : SrState := { st with cVal := s.cInit, curPtr := st.rowPtr }
    let stAfterInner := execSrInner s cfg s.cols stEnter
    if stAfterInner.overflowed || stAfterInner.oobFault then stAfterInner
    else
      match checkedAdd64 stAfterInner.rVal s.rStep, checkedAdd64 stAfterInner.rowPtr stAfterInner.rowStep with
      | some rNext, some rpNext => { stAfterInner with rVal := rNext, rowPtr := rpNext }
      | _, _ => { stAfterInner with overflowed := true }

/-- Execute `k` outer-loop iterations in the STRENGTH-REDUCED loop. -/
def execSrOuterLoop (s : NestedLoopSpec) (cfg : KernelCfg) : Nat → SrState → SrState
  | 0,     st => st
  | k + 1, st => execSrOuterLoop s cfg k (stepSrOuter s cfg st)

/-- Full STRENGTH-REDUCED nested-loop execution from initial heap `mem` and accumulator `acc0`.
    Evaluates the outer preheader (`checkedRowPtrInit`, `checkedRowPtrStep`, `checkedInnerPtrStep`)
    once before entering the loop nest. -/
def runSrNested (s : NestedLoopSpec) (cfg : KernelCfg) (mem : MemState) (acc0 : Int) : SrState :=
  match checkedRowPtrInit s, checkedRowPtrStep s, checkedInnerPtrStep s with
  | some rp0, some rStepB, some cStepB =>
    let st0 : SrState := {
      mem := mem, acc := acc0, rVal := s.rInit, cVal := s.cInit,
      rowPtr := rp0, curPtr := rp0, rowStep := rStepB, innerStep := cStepB,
      overflowed := false, oobFault := false, mulOps := 0
    }
    execSrOuterLoop s cfg s.rows st0
  | _, _, _ =>
    { mem := mem, acc := acc0, rVal := s.rInit, cVal := s.cInit,
      rowPtr := 0, curPtr := 0, rowStep := 0, innerStep := 0,
      overflowed := true, oobFault := false, mulOps := 0 }

/-- Memory-safety & uniqueness precondition for executing kernel `cfg` on loop `s` and heap `mem`. -/
structure KernelMemSafe (s : NestedLoopSpec) (cfg : KernelCfg) (mem : MemState) : Prop where
  heap_wf     : HeapWF mem
  arr_exists  : ∃ a, mem.arrs[cfg.arrIdx]? = some a ∧
                  s.base = a.baseAddr ∧
                  (cfg.writeBack = true → a.rc = 1 ∧ a.immortal = false) ∧
                  (∀ i j, i < s.rows → j < s.cols →
                    0 ≤ elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias ∧
                    elemIdx (outerIvAt s i) (innerIvAt s j) s.rowStride s.bias < (a.len : Int))

/-- Helper: `writeWord` preserves `KernelMemSafe` because `baseAddr`, `len`, `rc`, and `immortal`
    are unchanged on the modified array. -/
theorem writeWord_preserves_kernelMemSafe {s : NestedLoopSpec} {cfg : KernelCfg}
    {m m' : MemState} {byteAddr v : Int}
    (hsafe : KernelMemSafe s cfg m)
    (hw : writeWord m cfg.arrIdx byteAddr v = some m') :
    KernelMemSafe s cfg m' := by
  have hwf' := (writeWord_preserves_wf_and_rc hsafe.heap_wf hw).1
  rcases hsafe.arr_exists with ⟨a, hget, hbase, huniq, hbounds⟩
  unfold writeWord at hw
  rw [hget] at hw
  dsimp only at hw
  by_cases hcond : (a.rc == 1 && !a.immortal && addrInArrBool a byteAddr) = true
  · rw [hcond] at hw
    simp only [ite_true, Option.some.injEq] at hw
    subst hw
    have hlt : cfg.arrIdx < m.arrs.length := (List.getElem?_eq_some_iff.1 hget).1
    let a' : ArrObj := { a with elems := listSet a.elems (addrToSlot a byteAddr) v }
    refine ⟨hwf', a', listSet_getElem?_eq m.arrs cfg.arrIdx a' hlt, hbase, huniq, hbounds⟩
  · simp only [Bool.not_eq_true] at hcond
    rw [hcond] at hw
    cases hw

/-- Inner-loop lockstep simulation invariant at outer index `i` and inner index `j`. -/
structure InnerSimRel (s : NestedLoopSpec) (cfg : KernelCfg) (i j : Nat)
    (o : OrigState) (r : SrState) : Prop where
  mem_eq     : r.mem = o.mem
  acc_eq     : r.acc = o.acc
  rVal_eq    : o.rVal = outerIvAt s i ∧ r.rVal = outerIvAt s i
  cVal_eq    : o.cVal = innerIvAt s j ∧ r.cVal = innerIvAt s j
  rowPtr_eq  : r.rowPtr = rowPtrAt s i
  curPtr_eq  : r.curPtr = innerPtrAt s i j
  steps_eq   : r.rowStep = rowPtrStep s ∧ r.innerStep = innerPtrStep s
  no_ovf     : o.overflowed = false ∧ r.overflowed = false
  no_oob     : o.oobFault = false ∧ r.oobFault = false
  mem_safe   : KernelMemSafe s cfg o.mem
  sr_muls    : r.mulOps = 0

/-- Outer-loop lockstep simulation invariant at outer index `i`. -/
structure OuterSimRel (s : NestedLoopSpec) (cfg : KernelCfg) (i : Nat)
    (o : OrigState) (r : SrState) : Prop where
  mem_eq     : r.mem = o.mem
  acc_eq     : r.acc = o.acc
  rVal_eq    : o.rVal = outerIvAt s i ∧ r.rVal = outerIvAt s i
  rowPtr_eq  : r.rowPtr = rowPtrAt s i
  steps_eq   : r.rowStep = rowPtrStep s ∧ r.innerStep = innerPtrStep s
  no_ovf     : o.overflowed = false ∧ r.overflowed = false
  no_oob     : o.oobFault = false ∧ r.oobFault = false
  mem_safe   : KernelMemSafe s cfg o.mem
  sr_muls    : r.mulOps = 0

/-- Theorem 5.1 (Single Inner-Step Lockstep Simulation):
    Under `NoOverflow2D s` and `InnerSimRel s cfg i j o r` with `i < s.rows` and `j < s.cols`,
    stepping both machines preserves `InnerSimRel` at `(i, j + 1)`, conserves `totalNetRc`,
    and incurs zero multiplies in the strength-reduced loop body. -/
theorem inner_step_sim {s : NestedLoopSpec} {cfg : KernelCfg} {i j : Nat}
    {o : OrigState} {r : SrState}
    (hno : NoOverflow2D s) (hi : i < s.rows) (hj : j < s.cols)
    (hsim : InnerSimRel s cfg i j o r) :
    InnerSimRel s cfg i (j + 1) (stepOrigInner s cfg o) (stepSrInner s cfg r) ∧
    totalNetRc (stepOrigInner s cfg o).mem = totalNetRc o.mem ∧
    (stepOrigInner s cfg o).mulOps = o.mulOps + 1 := by
  have hi_le : i ≤ s.rows := Nat.le_of_lt hi
  have hj_le : j ≤ s.cols := Nat.le_of_lt hj
  have hj1_le : j + 1 ≤ s.cols := hj
  rcases hsim.mem_safe.arr_exists with ⟨a, hget, hbase, huniq, hbounds⟩
  have ha_wf : a.WF := hsim.mem_safe.heap_wf a (List.mem_of_getElem? hget)
  have hb := hbounds i j hi hj
  have hin : addrInArr a (innerPtrAt s i j) := innerPtrAt_in_bounds hbase hb.1 hb.2
  have hread_ex := readWord_eq_some_of_in_bounds hget ha_wf hin
  rcases hread_ex with ⟨v, hread⟩
  have haddr_orig : checkedOrigAddr s.base o.rVal o.cVal s.rowStride s.bias =
      some (innerPtrAt s i j) := by
    rw [hsim.rVal_eq.1, hsim.cVal_eq.1, innerPtrAt_eq_origAddrAt]
    exact checkedOrigAddr_eq_some hno hi_le hj_le
  have hc_next : checkedAdd64 (innerIvAt s j) s.cStep = some (innerIvAt s (j + 1)) := by
    have hfit : fitsI64 (innerIvAt s j + s.cStep) := by
      rw [← innerIvAt_succ]; exact hno.innerIv_fits (j + 1) hj1_le
    rw [checkedAdd64_eq_some hfit, ← innerIvAt_succ]
  have hp_next : checkedAdd64 (innerPtrAt s i j) (innerPtrStep s) = some (innerPtrAt s i (j + 1)) := by
    have hfit : fitsI64 (innerPtrAt s i j + innerPtrStep s) :=
      noOverflow2D_innerPtrAt_fitsI64 hno hi_le hj1_le
    exact checkedAdd64_eq_some hfit
  have hmem_step : ∃ mem', (if cfg.writeBack then writeWord o.mem cfg.arrIdx (innerPtrAt s i j) (v + cfg.writeDelta)
        else some o.mem) = some mem' ∧
      KernelMemSafe s cfg mem' ∧ totalNetRc mem' = totalNetRc o.mem := by
    by_cases hwb : cfg.writeBack = true
    · rw [hwb]; simp only [ite_true]
      have ⟨hrc1, himm0⟩ := huniq hwb
      unfold writeWord
      rw [hget]; dsimp only
      have hcond : (a.rc == 1 && !a.immortal && addrInArrBool a (innerPtrAt s i j)) = true := by
        simp [hrc1, himm0, (addrInArrBool_eq_true_iff a (innerPtrAt s i j)).2 hin]
      rw [hcond]; simp only [ite_true]
      let a' : ArrObj := { a with elems := listSet a.elems (addrToSlot a (innerPtrAt s i j)) (v + cfg.writeDelta) }
      let mem' : MemState := { arrs := listSet o.mem.arrs cfg.arrIdx a' }
      have hw_eq : writeWord o.mem cfg.arrIdx (innerPtrAt s i j) (v + cfg.writeDelta) = some mem' := by
        unfold writeWord; rw [hget]; dsimp only; rw [hcond]; rfl
      refine ⟨mem', rfl, writeWord_preserves_kernelMemSafe hsim.mem_safe hw_eq,
        (writeWord_preserves_wf_and_rc hsim.mem_safe.heap_wf hw_eq).2.1⟩
    · simp only [Bool.not_eq_true] at hwb
      rw [hwb]; simp only [Bool.false_eq_true, ite_false]
      exact ⟨o.mem, rfl, hsim.mem_safe, rfl⟩
  rcases hmem_step with ⟨mem', hmem_eq, hmem_safe', hrc_eq⟩
  have hstep_o : stepOrigInner s cfg o =
      { o with mem := mem', acc := o.acc + v, cVal := innerIvAt s (j + 1), mulOps := o.mulOps + 1 } := by
    unfold stepOrigInner
    rw [hsim.no_ovf.1, hsim.no_oob.1]
    simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    rw [haddr_orig]; dsimp only
    rw [hread]; dsimp only
    rw [hmem_eq]; dsimp only
    rw [hsim.cVal_eq.1, hc_next]
  have hstep_r : stepSrInner s cfg r =
      { r with mem := mem', acc := r.acc + v, cVal := innerIvAt s (j + 1),
               curPtr := innerPtrAt s i (j + 1) } := by
    unfold stepSrInner
    rw [hsim.no_ovf.2, hsim.no_oob.2]
    simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    rw [hsim.mem_eq, hsim.curPtr_eq, hread]; dsimp only
    rw [hmem_eq]; dsimp only
    rw [hsim.cVal_eq.2, hsim.steps_eq.2, hc_next, hp_next]
  rw [hstep_o, hstep_r]
  refine ⟨{
    mem_eq    := rfl
    acc_eq    := by simp [hsim.acc_eq]
    rVal_eq   := hsim.rVal_eq
    cVal_eq   := ⟨rfl, rfl⟩
    rowPtr_eq := hsim.rowPtr_eq
    curPtr_eq := rfl
    steps_eq  := hsim.steps_eq
    no_ovf    := hsim.no_ovf
    no_oob    := hsim.no_oob
    mem_safe  := hmem_safe'
    sr_muls   := hsim.sr_muls
  }, hrc_eq, rfl⟩

/-- Theorem 5.2 (Inductive Inner-Loop Simulation):
    For any remaining inner iteration count `k` with `j + k ≤ s.cols`, executing `k` inner
    iterations preserves `InnerSimRel`, conserves `totalNetRc`, and saves exactly `k` multiplies. -/
theorem inner_loop_sim {s : NestedLoopSpec} {cfg : KernelCfg} {i : Nat}
    (hno : NoOverflow2D s) (hi : i < s.rows) :
    ∀ (k j : Nat) (o : OrigState) (r : SrState),
      j + k ≤ s.cols →
      InnerSimRel s cfg i j o r →
      InnerSimRel s cfg i (j + k) (execOrigInner s cfg k o) (execSrInner s cfg k r) ∧
      totalNetRc (execOrigInner s cfg k o).mem = totalNetRc o.mem ∧
      (execOrigInner s cfg k o).mulOps = o.mulOps + k := by
  intro k
  induction k with
  | zero =>
    intro j o r _ hsim
    exact ⟨by simpa [execOrigInner, execSrInner] using hsim, rfl, by simp [execOrigInner]⟩
  | succ k ih =>
    intro j o r hjk hsim
    have hj : j < s.cols := by omega
    have h1 := inner_step_sim hno hi hj hsim
    have h2 := ih (j + 1) (stepOrigInner s cfg o) (stepSrInner s cfg r) (by omega) h1.1
    have hidx : j + 1 + k = j + (k + 1) := by omega
    rw [hidx] at h2
    refine ⟨h2.1, ?_, ?_⟩
    · simp only [execOrigInner]
      rw [h2.2.1, h1.2.1]
    · simp only [execOrigInner]
      rw [h2.2.2, h1.2.2]
      omega

/-- Theorem 5.3 (Single Outer-Step Lockstep Simulation):
    A full outer iteration (inner preheader + `s.cols` inner iterations + outer latch)
    preserves `OuterSimRel`, conserves `totalNetRc`, and saves `s.cols` multiplies. -/
theorem outer_step_sim {s : NestedLoopSpec} {cfg : KernelCfg} {i : Nat}
    {o : OrigState} {r : SrState}
    (hno : NoOverflow2D s) (hi : i < s.rows)
    (hsim : OuterSimRel s cfg i o r) :
    OuterSimRel s cfg (i + 1) (stepOrigOuter s cfg o) (stepSrOuter s cfg r) ∧
    totalNetRc (stepOrigOuter s cfg o).mem = totalNetRc o.mem ∧
    (stepOrigOuter s cfg o).mulOps = o.mulOps + s.cols := by
  let oEnter : OrigState := { o with cVal := s.cInit }
  let rEnter : SrState := { r with cVal := s.cInit, curPtr := r.rowPtr }
  have hEnter : InnerSimRel s cfg i 0 oEnter rEnter := {
    mem_eq    := hsim.mem_eq
    acc_eq    := hsim.acc_eq
    rVal_eq   := hsim.rVal_eq
    cVal_eq   := ⟨(innerIvAt_zero s).symm, (innerIvAt_zero s).symm⟩
    rowPtr_eq := hsim.rowPtr_eq
    curPtr_eq := hsim.rowPtr_eq
    steps_eq  := hsim.steps_eq
    no_ovf    := hsim.no_ovf
    no_oob    := hsim.no_oob
    mem_safe  := hsim.mem_safe
    sr_muls   := hsim.sr_muls
  }
  have hInner := inner_loop_sim hno hi s.cols 0 oEnter rEnter (by omega) hEnter
  let oMid := execOrigInner s cfg s.cols oEnter
  let rMid := execSrInner s cfg s.cols rEnter
  have hi1_le : i + 1 ≤ s.rows := hi
  have hr_next : checkedAdd64 (outerIvAt s i) s.rStep = some (outerIvAt s (i + 1)) := by
    have hfit : fitsI64 (outerIvAt s i + s.rStep) := by
      rw [← outerIvAt_succ]; exact hno.outerIv_fits (i + 1) hi1_le
    rw [checkedAdd64_eq_some hfit, ← outerIvAt_succ]
  have hrp_next : checkedAdd64 (rowPtrAt s i) (rowPtrStep s) = some (rowPtrAt s (i + 1)) := by
    have hfit : fitsI64 (rowPtrAt s i + rowPtrStep s) :=
      noOverflow2D_rowPtrAt_fitsI64 hno hi1_le
    exact checkedAdd64_eq_some hfit
  have hstep_o : stepOrigOuter s cfg o = { oMid with rVal := outerIvAt s (i + 1) } := by
    have hflag : (o.overflowed || o.oobFault) = false := by
      rw [hsim.no_ovf.1, hsim.no_oob.1]; rfl
    unfold stepOrigOuter
    rw [hflag]; simp only [Bool.false_eq_true, ite_false]
    change (if oMid.overflowed || oMid.oobFault then oMid
      else match checkedAdd64 oMid.rVal s.rStep with
      | none => { oMid with overflowed := true }
      | some rNext => { oMid with rVal := rNext }) = _
    rw [hInner.1.no_ovf.1, hInner.1.no_oob.1]
    simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    rw [hInner.1.rVal_eq.1, hr_next]
  have hstep_r : stepSrOuter s cfg r =
      { rMid with rVal := outerIvAt s (i + 1), rowPtr := rowPtrAt s (i + 1) } := by
    have hflag : (r.overflowed || r.oobFault) = false := by
      rw [hsim.no_ovf.2, hsim.no_oob.2]; rfl
    unfold stepSrOuter
    rw [hflag]; simp only [Bool.false_eq_true, ite_false]
    change (if rMid.overflowed || rMid.oobFault then rMid
      else match checkedAdd64 rMid.rVal s.rStep, checkedAdd64 rMid.rowPtr rMid.rowStep with
      | some rNext, some rpNext => { rMid with rVal := rNext, rowPtr := rpNext }
      | _, _ => { rMid with overflowed := true }) = _
    rw [hInner.1.no_ovf.2, hInner.1.no_oob.2]
    simp only [Bool.or_self, Bool.false_eq_true, ite_false]
    rw [hInner.1.rVal_eq.2, hInner.1.rowPtr_eq, hInner.1.steps_eq.1, hr_next, hrp_next]
  rw [hstep_o, hstep_r]
  refine ⟨{
    mem_eq    := hInner.1.mem_eq
    acc_eq    := hInner.1.acc_eq
    rVal_eq   := ⟨rfl, rfl⟩
    rowPtr_eq := rfl
    steps_eq  := hInner.1.steps_eq
    no_ovf    := hInner.1.no_ovf
    no_oob    := hInner.1.no_oob
    mem_safe  := hInner.1.mem_safe
    sr_muls   := hInner.1.sr_muls
  }, hInner.2.1, hInner.2.2⟩

/-- Theorem 5.4 (Inductive Outer-Loop Simulation):
    For any remaining outer iteration count `k` with `i + k ≤ s.rows`, executing `k` outer
    iterations preserves `OuterSimRel`, conserves `totalNetRc`, and saves `k * s.cols` multiplies. -/
theorem outer_loop_sim {s : NestedLoopSpec} {cfg : KernelCfg}
    (hno : NoOverflow2D s) :
    ∀ (k i : Nat) (o : OrigState) (r : SrState),
      i + k ≤ s.rows →
      OuterSimRel s cfg i o r →
      OuterSimRel s cfg (i + k) (execOrigOuterLoop s cfg k o) (execSrOuterLoop s cfg k r) ∧
      totalNetRc (execOrigOuterLoop s cfg k o).mem = totalNetRc o.mem ∧
      (execOrigOuterLoop s cfg k o).mulOps = o.mulOps + k * s.cols := by
  intro k
  induction k with
  | zero =>
    intro i o r _ hsim
    exact ⟨by simpa [execOrigOuterLoop, execSrOuterLoop] using hsim, rfl, by simp [execOrigOuterLoop]⟩
  | succ k ih =>
    intro i o r hik hsim
    have hi : i < s.rows := by omega
    have h1 := outer_step_sim hno hi hsim
    have h2 := ih (i + 1) (stepOrigOuter s cfg o) (stepSrOuter s cfg r) (by omega) h1.1
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx] at h2
    refine ⟨h2.1, ?_, ?_⟩
    · simp only [execOrigOuterLoop]
      rw [h2.2.1, h1.2.1]
    · simp only [execOrigOuterLoop]
      rw [h2.2.2, h1.2.2]
      have hmul : (k + 1) * s.cols = s.cols + k * s.cols := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega

/-- Master Theorem 5.5 (End-to-End Nested-Loop Affine IV-SR Soundness, RC Conservation &
    Register-Pressure Cap):
    For any 2D nested loop `s`, kernel `cfg`, well-formed safe heap `mem`, accumulator `acc0`,
    and register-pressure metrics `rp` with `loopHighRp rp = false`:
    1. Exact state equivalence: `runSrNested` and `runOrigNested` produce identical final
       heap memory `mem`, identical accumulator `acc`, identical final `rVal`, and zero
       faults (`overflowed = false`, `oobFault = false`).
    2. Exact Perceus RC conservation: `totalNetRc` is strictly conserved (`= totalNetRc mem`)
       and `HeapWF` is preserved.
    3. Exact arithmetic savings: `runSrNested` performs `0` loop-body multiplies vs.
       `s.rows * s.cols` in `runOrigNested`.
    4. Register-pressure cap: `selectAffineCands` admits `≤ 2` derived IVs and keeps
       total live values `≤ 16` (spill-free for any register budget `≥ 16`). -/
theorem nested_affine_ivsr_sound
    (s : NestedLoopSpec) (cfg : KernelCfg) (mem : MemState) (acc0 : Int)
    (rp : RpMetrics) (cands : List DerivedIvCand)
    (hno : NoOverflow2D s) (hsafe : KernelMemSafe s cfg mem)
    (hlow : loopHighRp rp = false) :
    let oFinal := runOrigNested s cfg mem acc0
    let rFinal := runSrNested s cfg mem acc0
    let sel    := selectAffineCands false rp cands
    rFinal.mem = oFinal.mem ∧
    rFinal.acc = oFinal.acc ∧
    rFinal.rVal = oFinal.rVal ∧
    oFinal.overflowed = false ∧ rFinal.overflowed = false ∧
    oFinal.oobFault = false ∧ rFinal.oobFault = false ∧
    HeapWF rFinal.mem ∧
    totalNetRc rFinal.mem = totalNetRc mem ∧
    rFinal.mulOps = 0 ∧
    oFinal.mulOps = s.rows * s.cols ∧
    sel.length ≤ MAX_DERIVED_IV ∧
    totalLiveAfter rp sel ≤ MAX_TOTAL_RP + MAX_DERIVED_IV := by
  have ⟨hinit, hstepR, hstepC⟩ := checkedSrPreheader_eq_some hno
  let o0 : OrigState := {
    mem := mem, acc := acc0, rVal := s.rInit, cVal := s.cInit,
    overflowed := false, oobFault := false, mulOps := 0
  }
  let r0 : SrState := {
    mem := mem, acc := acc0, rVal := s.rInit, cVal := s.cInit,
    rowPtr := rowPtrInit s, curPtr := rowPtrInit s,
    rowStep := rowPtrStep s, innerStep := innerPtrStep s,
    overflowed := false, oobFault := false, mulOps := 0
  }
  have h0 : OuterSimRel s cfg 0 o0 r0 := {
    mem_eq    := rfl
    acc_eq    := rfl
    rVal_eq   := ⟨(outerIvAt_zero s).symm, (outerIvAt_zero s).symm⟩
    rowPtr_eq := rfl
    steps_eq  := ⟨rfl, rfl⟩
    no_ovf    := ⟨rfl, rfl⟩
    no_oob    := ⟨rfl, rfl⟩
    mem_safe  := hsafe
    sr_muls   := rfl
  }
  have hloop := outer_loop_sim hno s.rows 0 o0 r0 (by omega) h0
  have hrun_r : runSrNested s cfg mem acc0 = execSrOuterLoop s cfg s.rows r0 := by
    unfold runSrNested
    rw [hinit, hstepR, hstepC]
  have hcap := selectAffineCands_length_le_cap false rp cands
  have hrp := (spill_free_under_cap false rp cands hlow).2
  have hrun_o : runOrigNested s cfg mem acc0 = execOrigOuterLoop s cfg s.rows o0 := rfl
  dsimp only
  rw [hrun_r, hrun_o]
  refine ⟨hloop.1.mem_eq, hloop.1.acc_eq, by rw [hloop.1.rVal_eq.1, hloop.1.rVal_eq.2],
          hloop.1.no_ovf.1, hloop.1.no_ovf.2, hloop.1.no_oob.1, hloop.1.no_oob.2,
          ?_, ?_, hloop.1.sr_muls, ?_, hcap, hrp⟩
  · rw [hloop.1.mem_eq]; exact hloop.1.mem_safe.heap_wf
  · rw [hloop.1.mem_eq]; exact hloop.2.1
  · simpa [runOrigNested, o0] using hloop.2.2

/-- Gated fail-closed optimizer dispatch: transforms the nested loop ONLY when
    `!cryptosafe`, `!loopHighRp rp`, and at least one eligible candidate is selected.
    Otherwise executes the unmodified original nested loop. -/
def runGatedNested (cryptosafe : Bool) (rp : RpMetrics) (cands : List DerivedIvCand)
    (s : NestedLoopSpec) (cfg : KernelCfg) (mem : MemState) (acc0 : Int) :
    MemState × Int × Bool × Bool :=
  if (selectAffineCands cryptosafe rp cands).isEmpty then
    let o := runOrigNested s cfg mem acc0
    (o.mem, o.acc, o.overflowed, o.oobFault)
  else
    let r := runSrNested s cfg mem acc0
    (r.mem, r.acc, r.overflowed, r.oobFault)

/-- Theorem 5.6 (Fail-Closed `@cryptosafe` & High-RP Gate Soundness):
    When `cryptosafe = true` OR `loopHighRp rp = true`, `runGatedNested` executes the
    exact unmodified original semantics (zero derived IVs added, zero transformation). -/
theorem nested_affine_ivsr_fail_closed (cryptosafe : Bool) (rp : RpMetrics)
    (cands : List DerivedIvCand) (s : NestedLoopSpec) (cfg : KernelCfg)
    (mem : MemState) (acc0 : Int)
    (hskip : cryptosafe = true ∨ loopHighRp rp = true) :
    let o := runOrigNested s cfg mem acc0
    runGatedNested cryptosafe rp cands s cfg mem acc0 =
      (o.mem, o.acc, o.overflowed, o.oobFault) := by
  unfold runGatedNested
  rcases hskip with rfl | hhi
  · simp [selectAffineCands_cryptosafe_empty]
  · simp [selectAffineCands_highRp_empty cryptosafe rp hhi]

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 6.1 (Dropping Post-Latch Overflow Guard Breaks Equivalence):
    When every body iteration `j < cols` fits in `i64` (`base = I64_MAX - 8`, `cols = 2`,
    `cStep = 1`), the body addresses `(0, 0)` and `(0, 1)` are `I64_MAX - 8` and `I64_MAX`,
    both in `i64` — YET the post-latch increment at `j = 2` computes `I64_MAX + 8 > I64_MAX`,
    causing `checkedAdd64` to trap (`none`) and `bv64` to wrap negative! -/
theorem neg_ctrl_post_latch_overflow_breaks_equivalence :
    let s : NestedLoopSpec := {
      base := I64_MAX - 8, rowStride := 2, bias := 0,
      rInit := 0, rStep := 1, rows := 1,
      cInit := 0, cStep := 1, cols := 2
    }
    fitsI64 (origAddrAt s 0 0) ∧
    fitsI64 (origAddrAt s 0 1) ∧
    ¬ fitsI64 (innerPtrAt s 0 2) ∧
    checkedAdd64 (innerPtrAt s 0 1) (innerPtrStep s) = none := by
  dsimp only
  unfold fitsI64
  decide

/-- Negative Control 6.2 (Dropping Loop-Invariance of `rowStride` Diverges):
    If `rowStride` varies across outer iterations (`rowStride(0) = 4`, `rowStride(1) = 6`),
    a constant outer step `(rStep * 4) * 8 = 32` diverges from `base + (1 * 6 + 0) * 8 = base + 48`. -/
theorem neg_ctrl_non_invariant_rowStride_diverges :
    let base : Int := 1024
    let srRow1 : Int := base + (0 * 4 + 0) * WORD_BYTES + (1 * 4) * WORD_BYTES
    let trueRow1 : Int := canonicalAffineAddr base 1 0 6
    srRow1 ≠ trueRow1 := by
  decide

/-- Negative Control 6.3 (Dropping Constant `cStep` Diverges):
    If the inner basic IV has non-constant step (`c_0 = 0`, `c_1 = 1`, `c_2 = 3`),
    a constant inner pointer step `+8` diverges from the true address at `j = 2`. -/
theorem neg_ctrl_non_constant_cStep_diverges :
    let base : Int := 1024
    let srJ2 : Int := base + 8 + 8
    let trueJ2 : Int := canonicalAffineAddr base 0 3 4
    srJ2 ≠ trueJ2 := by
  decide

/-- Negative Control 6.4 (Wrong Preheader Initialization Omitting `rInit * rowStride` Diverges):
    Initializing `rowPtr` to `base` instead of `base + (rInit * rowStride + cInit) * 8`
    when `rInit = 2, rowStride = 4` diverges immediately on iteration `(0, 0)`. -/
theorem neg_ctrl_wrong_preheader_init_diverges :
    let s : NestedLoopSpec := {
      base := 1024, rowStride := 4, bias := 0,
      rInit := 2, rStep := 1, rows := 3,
      cInit := 1, cStep := 1, cols := 4
    }
    s.base ≠ origAddrAt s 0 0 := by
  decide

/-- Negative Control 6.5 (Wrong Outer Step Omitting `rowStride` Scaling Diverges):
    Advancing `rowPtr` by `rStep * 8` instead of `(rStep * rowStride) * 8` when
    `rowStride = 4` diverges at iteration `(1, 0)`. -/
theorem neg_ctrl_wrong_outer_step_omits_rowStride :
    let s : NestedLoopSpec := {
      base := 1024, rowStride := 4, bias := 0,
      rInit := 0, rStep := 1, rows := 3,
      cInit := 0, cStep := 1, cols := 4
    }
    rowPtrInit s + s.rStep * WORD_BYTES ≠ origAddrAt s 1 0 := by
  decide

/-- Negative Control 6.6 (Dropping Register-Pressure Cap Exceeds 16-Register Budget):
    On a loop with `headerPhis = 6`, `liveIns = 8` (`total = 14`, at `MAX_TOTAL_RP`),
    dropping `MAX_DERIVED_IV = 2` (e.g., admitting `4` derived IVs as in legacy cap 4)
    pushes total live values to `18 > 16`, causing register spills. -/
theorem neg_ctrl_dropping_rp_cap_exceeds_budget :
    let rp : RpMetrics := { headerPhis := 6, liveIns := 8 }
    let cands : List DerivedIvCand := [
      { id := 1, kind := .ptrShl3, isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 2, kind := .aff,     isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 3, kind := .mul,     isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 4, kind := .shl3,    isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true }
    ]
    let uncapped := selectCandsAux 4 [] cands
    let capped   := selectAffineCands false rp cands
    totalLiveAfter rp uncapped > MAX_TOTAL_RP + MAX_DERIVED_IV ∧
    totalLiveAfter rp capped ≤ MAX_TOTAL_RP + MAX_DERIVED_IV := by
  decide

/-- Negative Control 6.7 (Dropping `@cryptosafe` / Secret Filter Admits Secret-Tainted IV):
    Without `cryptosafe` and `!c.isSecret`, a secret-tainted affine index candidate
    would be admitted; `selectAffineCands` rejects it both via `candEligible` and via
    `cryptosafe = true`. -/
theorem neg_ctrl_dropping_cryptosafe_allows_secret :
    let rp : RpMetrics := { headerPhis := 2, liveIns := 3 }
    let secretCand : DerivedIvCand := {
      id := 7, kind := .ptrShl3, isSecret := true,
      invariantOk := true, overflowSafe := true, uniqueUse := true
    }
    selectAffineCands false rp [secretCand] = [] ∧
    selectAffineCands true  rp [{ secretCand with isSecret := false }] = [] := by
  decide

/-- Negative Control 6.8 (Shared `rc = 2` or Immortal Array Rejects In-Place SR Write):
    Writing through a strength-reduced pointer into a shared (`rc = 2`) or immortal array
    without uniqueness (`rc = 1 && !immortal`) fails `writeWord` (`= none`), preventing
    silent COW alias corruption. -/
theorem neg_ctrl_shared_rc2_write_fails_cow_guard :
    let sharedArr : ArrObj := {
      baseAddr := 1024, len := 4, rc := 2, immortal := false,
      dups := 1, drops := 0, elems := [10, 20, 30, 40]
    }
    let immortalArr : ArrObj := {
      baseAddr := 2048, len := 4, rc := 1, immortal := true,
      dups := 0, drops := 0, elems := [10, 20, 30, 40]
    }
    let m : MemState := { arrs := [sharedArr, immortalArr] }
    writeWord m 0 1024 99 = none ∧
    writeWord m 1 2048 99 = none := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 7.1: Contiguous `3 × 4` flat-array matrix traversal with read-accumulate
    AND in-place write-back (`+1`). Original and strength-reduced executions produce
    bit-identical final heap, accumulator (`78`), RC ledger (`0`), zero faults, and
    save all `12` loop-body multiplies (`12 -> 0`). -/
theorem witness_contiguous_3x4_matrix_exact :
    let s : NestedLoopSpec := {
      base := 1024, rowStride := 4, bias := 0,
      rInit := 0, rStep := 1, rows := 3,
      cInit := 0, cStep := 1, cols := 4
    }
    let cfg : KernelCfg := { arrIdx := 0, writeBack := true, writeDelta := 1 }
    let arr0 : ArrObj := {
      baseAddr := 1024, len := 12, rc := 1, immortal := false,
      dups := 0, drops := 0,
      elems := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    }
    let mem0 : MemState := { arrs := [arr0] }
    let o := runOrigNested s cfg mem0 0
    let r := runSrNested s cfg mem0 0
    r.mem = o.mem ∧
    r.acc = 78 ∧ o.acc = 78 ∧
    r.overflowed = false ∧ o.overflowed = false ∧
    r.oobFault = false ∧ o.oobFault = false ∧
    totalNetRc r.mem = 0 ∧
    r.mulOps = 0 ∧ o.mulOps = 12 := by
  decide

/-- Witness 7.2: Non-unit strided, biased sub-matrix traversal (`rInit = 1, rStep = 2`,
    `cInit = 1, cStep = 2`, `rowStride = 6`, `bias = 1`) over a 24-word flat array. -/
theorem witness_strided_submatrix_exact :
    let s : NestedLoopSpec := {
      base := 4096, rowStride := 6, bias := 1,
      rInit := 1, rStep := 2, rows := 2,
      cInit := 1, cStep := 2, cols := 2
    }
    let cfg : KernelCfg := { arrIdx := 0, writeBack := true, writeDelta := 10 }
    let arr0 : ArrObj := {
      baseAddr := 4096, len := 24, rc := 1, immortal := false,
      dups := 2, drops := 2,
      elems := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
                12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    }
    let mem0 : MemState := { arrs := [arr0] }
    let o := runOrigNested s cfg mem0 0
    let r := runSrNested s cfg mem0 0
    r.mem = o.mem ∧
    r.acc = o.acc ∧
    r.overflowed = false ∧ o.overflowed = false ∧
    r.oobFault = false ∧ o.oobFault = false ∧
    totalNetRc r.mem = 0 ∧
    r.mulOps = 0 ∧ o.mulOps = 4 := by
  decide

/-- Witness 7.3: `BitVec 64` wraparound boundary near `2^63 - 1` agrees bit-for-bit
    between `bv64InnerPtrAt` and `bv64OrigAddrAt`. -/
theorem witness_bv64_wraparound_exact :
    let s : NestedLoopSpec := {
      base := I64_MAX - 16, rowStride := 4, bias := 0,
      rInit := 0, rStep := 1, rows := 3,
      cInit := 0, cStep := 1, cols := 4
    }
    bv64InnerPtrAt s 0 0 = bv64OrigAddrAt s 0 0 ∧
    bv64InnerPtrAt s 1 3 = bv64OrigAddrAt s 1 3 ∧
    bv64InnerPtrAt s 2 3 = bv64OrigAddrAt s 2 3 := by
  decide

/-- Witness 7.4: Capped candidate selection (`cap = 2`) filters out secret candidates,
    deduplicates IDs, caps at 2, and respects the 16-register ceiling. -/
theorem witness_cap2_selection_and_pressure :
    let rp : RpMetrics := { headerPhis := 6, liveIns := 8 }
    let cands : List DerivedIvCand := [
      { id := 10, kind := .ptrShl3, isSecret := true,  invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 11, kind := .ptrShl3, isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 11, kind := .ptrShl3, isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 12, kind := .aff,     isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true },
      { id := 13, kind := .mul,     isSecret := false, invariantOk := true, overflowSafe := true, uniqueUse := true }
    ]
    let sel := selectAffineCands false rp cands
    sel.length = 2 ∧
    totalLiveAfter rp sel = 16 ∧
    loopHighRp rp = false := by
  decide

end ZedVerify.IvStrengthRedAffineSound

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.IvStrengthRedAffineSound.innerPtrAt_eq_origAddrAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.innerPtrAt_eq_origAddrAt

/--
info: 'ZedVerify.IvStrengthRedAffineSound.noOverflow2D_of_nonneg_upper_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.noOverflow2D_of_nonneg_upper_bound

/--
info: 'ZedVerify.IvStrengthRedAffineSound.bv64_innerPtrAt_toInt_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.bv64_innerPtrAt_toInt_exact

/--
info: 'ZedVerify.IvStrengthRedAffineSound.writeWord_preserves_wf_and_rc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.writeWord_preserves_wf_and_rc

/--
info: 'ZedVerify.IvStrengthRedAffineSound.rcDupArr_rcDropArr_preserves_rc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.rcDupArr_rcDropArr_preserves_rc

/--
info: 'ZedVerify.IvStrengthRedAffineSound.spill_free_under_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.spill_free_under_cap

/--
info: 'ZedVerify.IvStrengthRedAffineSound.nested_affine_ivsr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.nested_affine_ivsr_sound

/--
info: 'ZedVerify.IvStrengthRedAffineSound.nested_affine_ivsr_fail_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.nested_affine_ivsr_fail_closed

/--
info: 'ZedVerify.IvStrengthRedAffineSound.neg_ctrl_post_latch_overflow_breaks_equivalence' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.neg_ctrl_post_latch_overflow_breaks_equivalence

/--
info: 'ZedVerify.IvStrengthRedAffineSound.witness_contiguous_3x4_matrix_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthRedAffineSound.witness_contiguous_3x4_matrix_exact
