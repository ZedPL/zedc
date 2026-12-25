/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Wasm SIMD128 (`f64x2` / `i64x2`) Loop Vectorization & Dense `br_table` Switch Lowering
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WasmSimd128BrTableSound.lean
  Mirrors:
    zed/backend/wasm_full/simd128_opt.zed
    zed/backend/wasm_full/wasm_simd128_opt.zed
    zed/backend/wasm/switch_br_table.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing exact semantic soundness of:

    Part 1 — WebAssembly SIMD128 `v128` 2-Lane (`f64x2` / `i64x2`) Model & Linear Memory
      - `V128`, `v128Load`, `v128Store`, `v128Splat`, `v128BinOp`, `v128ExtractLane`
      - `v128Store_eq_two_scalar_stores`, `v128Load_v128Store_same`,
        `v128Load_v128Store_disjoint`, `v128ExtractLane_oob_none`

    Part 2 — Contiguous `f64x2` / `i64x2` Map & AXPY Loop Vectorization + Scalar Tail
      - `NoShiftedOverlap`, `scalarMapLoop`, `vec2MapLoop`, `scalarAxpyLoop`, `vec2AxpyLoop`
      - `vec2MapLoop_eq_scalarMapLoop` (exact for arbitrary binary op & any `n : Nat`)
      - `vec2AxpyLoop_eq_scalarAxpyLoop` (exact in-place `y[i] := fadd (fmul alpha x[i]) y[i]`)

    Part 3 — Strict Left-to-Right `f64x2` Dot-Product, `i64x2` Sum Reduction & `@cryptosafe`
      - `scalarDotLoop`, `vec2DotLoop`, `vec2DotLoop_eq_scalarDotLoop`
        (strict left-to-right IEEE-754 order for arbitrary non-associative `fadd`, `fmul`)
      - `scalarSumI64`, `vec2SumI64`, `vec2SumI64_eq_scalarSumI64`
        (exact 2-lane `i64x2.add` accumulator + horizontal extract + scalar tail on `BitVec 64`)
      - `emitSimd128Kernel_rejects_cryptosafe`, `emitSimd128Kernel_fallback_non_simd`

    Part 4 — Dense Wasm32 `br_table` (`0x0e`) Switch Lowering & Structured Label-Depth Safety
      - `ArmEntry64`, `evalLinearSwitch64`, `evalGuardedSwitch64`
      - `WasmBrTableSpec`, `wasmBrTableTargets`, `evalWasmBrTableOp`, `evalWasmBrTableSwitch`
      - `i32_wrap_i64_exact_of_lt_span` (`i32.wrap_i64` exactness under `delta <_u span ≤ 2^32`)
      - `wasmBrTable_targets_depth_valid` (structured `br_table` depth `≤ mArms`)
      - `buildDenseJtArms`, `evalWasmBrTableSwitch_eq_evalGuardedSwitch64`
        (exact equivalence covering hits, `-1` holes, below-`lo`, above-span, and tag mismatch)

    Part 5 — Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
      - `neg_f64x2_reassoc_reduction_unsound`
      - `neg_shifted_overlap_alias_unsound`
      - `neg_missing_scalar_tail_odd_n_unsound`
      - `neg_br_table_missing_u64_range_guard_unsound`
      - `neg_br_table_signed_range_check_unsound`
      - `neg_br_table_oob_depth_rejected`
      - `decide`-checked executable witnesses

    Part 6 — Zero-Trust `#guard_msgs in #print axioms` Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WasmSimd128BrTableSound.lean
-/

namespace ZedVerify.WasmSimd128BrTableSound

/-! ============================================================================
    Part 1: WebAssembly SIMD128 `v128` 2-Lane (`f64x2` / `i64x2`) Model & Memory
    ============================================================================ -/

/-- A 128-bit WebAssembly SIMD128 vector interpreted as two 64-bit lanes
    (`f64x2` or `i64x2`). -/
structure V128 (α : Type) where
  lane0 : α
  lane1 : α
  deriving DecidableEq, Repr

/-- Scalar 64-bit linear-memory store at element index `idx`. -/
def scalarStore {α : Type} (mem : Nat → α) (idx : Nat) (val : α) : Nat → α :=
  fun i => if i = idx then val else mem i

/-- Contiguous 128-bit vector load (`v128.load`): reads elements `base` and `base + 1`. -/
def v128Load {α : Type} (mem : Nat → α) (base : Nat) : V128 α :=
  ⟨mem base, mem (base + 1)⟩

/-- Contiguous 128-bit vector store (`v128.store`): writes `lane0` to `base` and `lane1` to `base + 1`. -/
def v128Store {α : Type} (mem : Nat → α) (base : Nat) (v : V128 α) : Nat → α :=
  fun i => if i = base then v.lane0 else if i = base + 1 then v.lane1 else mem i

/-- Broadcast scalar into both 64-bit lanes (`f64x2.splat` / `i64x2.splat`). -/
def v128Splat {α : Type} (x : α) : V128 α :=
  ⟨x, x⟩

/-- Lane-wise binary SIMD128 operation (`f64x2.add`, `f64x2.mul`, `i64x2.add`). -/
def v128BinOp {α : Type} (op : α → α → α) (a b : V128 α) : V128 α :=
  ⟨op a.lane0 b.lane0, op a.lane1 b.lane1⟩

/-- Checked lane extraction (`f64x2.extract_lane` / `i64x2.extract_lane`), failing closed
    with `none` when `lane ≥ 2` (mirroring `emit_f64x2_extract_lane` / `emit_i64x2_extract_lane`). -/
def v128ExtractLane {α : Type} (v : V128 α) (lane : Nat) : Option α :=
  match lane with
  | 0 => some v.lane0
  | 1 => some v.lane1
  | _ => none

/-- **Theorem 1a (`v128Store_eq_two_scalar_stores`)**:
    A contiguous `v128.store` at `base` is extensionally identical to two consecutive
    64-bit scalar stores at `base` and `base + 1`. -/
theorem v128Store_eq_two_scalar_stores {α : Type} (mem : Nat → α) (base : Nat) (v : V128 α) :
    v128Store mem base v = scalarStore (scalarStore mem base v.lane0) (base + 1) v.lane1 := by
  funext i
  simp only [v128Store, scalarStore]
  by_cases h0 : i = base
  · subst h0
    simp
  · by_cases h1 : i = base + 1
    · subst h1
      simp
    · simp [h0, h1]

/-- **Theorem 1b (`v128Load_v128Store_same`)**:
    Loading a `v128` immediately after storing it at the same `base` returns the stored vector. -/
theorem v128Load_v128Store_same {α : Type} (mem : Nat → α) (base : Nat) (v : V128 α) :
    v128Load (v128Store mem base v) base = v := by
  cases v with
  | mk l0 l1 =>
    simp [v128Load, v128Store]

/-- **Theorem 1c (`v128Load_v128Store_disjoint`)**:
    A `v128.store` at `dst` does not alter a `v128.load` at `src` when `[dst, dst+2)` and
    `[src, src+2)` are disjoint (`dst + 2 ≤ src ∨ src + 2 ≤ dst`). -/
theorem v128Load_v128Store_disjoint {α : Type} (mem : Nat → α) (dst src : Nat) (v : V128 α)
    (hDisj : dst + 2 ≤ src ∨ src + 2 ≤ dst) :
    v128Load (v128Store mem dst v) src = v128Load mem src := by
  simp only [v128Load, v128Store]
  have h00 : src ≠ dst := by omega
  have h01 : src ≠ dst + 1 := by omega
  have h10 : src + 1 ≠ dst := by omega
  simp [h00, h01, h10]

/-- **Theorem 1d (`v128ExtractLane_oob_none`)**:
    Any lane index `≥ 2` fails closed with `none`. -/
theorem v128ExtractLane_oob_none {α : Type} (v : V128 α) (lane : Nat) (h : 2 ≤ lane) :
    v128ExtractLane v lane = none := by
  cases lane with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ _ => rfl

/-! ============================================================================
    Part 2: Contiguous `f64x2` / `i64x2` Map & AXPY Loop Vectorization + Tail
    ============================================================================ -/

/-- Non-shifted-overlap memory alias discipline for element-wise loops of length `n`:
    either the destination slice `[dst, dst + n)` is completely disjoint from `[src, src + n)`,
    or `dst = src` (exact in-place element-wise update with zero loop-carried RAW dependence). -/
def NoShiftedOverlap (dst src n : Nat) : Prop :=
  dst + n ≤ src ∨ src + n ≤ dst ∨ dst = src

/-- Scalar reference loop for element-wise binary map (`map_add_f64` / `map_mul_f64`),
    updating indices `dst + idx .. dst + idx + rem - 1`. -/
def scalarMapLoopFrom {α : Type} (op : α → α → α) (dst a b : Nat) :
    Nat → Nat → (Nat → α) → (Nat → α)
  | _, 0, mem => mem
  | idx, rem + 1, mem =>
      let val := op (mem (a + idx)) (mem (b + idx))
      scalarMapLoopFrom op dst a b (idx + 1) rem (scalarStore mem (dst + idx) val)

/-- Top-level scalar binary map loop over `0 .. n - 1`. -/
def scalarMapLoop {α : Type} (op : α → α → α) (dst a b n : Nat) (mem : Nat → α) : Nat → α :=
  scalarMapLoopFrom op dst a b 0 n mem

/-- Vectorized 2-wide SIMD128 main loop running `pairs` iterations (`2 * pairs` elements)
    starting at element offset `idx`. -/
def vec2MapPairs {α : Type} (op : α → α → α) (dst a b : Nat) :
    Nat → Nat → (Nat → α) → (Nat → α)
  | _, 0, mem => mem
  | idx, pairs + 1, mem =>
      let va := v128Load mem (a + idx)
      let vb := v128Load mem (b + idx)
      let vr := v128BinOp op va vb
      vec2MapPairs op dst a b (idx + 2) pairs (v128Store mem (dst + idx) vr)

/-- Full vectorized 2-wide SIMD128 map loop (`vec2MapPairs` for `n / 2` pairs +
    scalar tail for `n % 2` remaining element). -/
def vec2MapLoop {α : Type} (op : α → α → α) (dst a b n : Nat) (mem : Nat → α) : Nat → α :=
  let pairs := n / 2
  let afterVec := vec2MapPairs op dst a b 0 pairs mem
  scalarMapLoopFrom op dst a b (2 * pairs) (n % 2) afterVec

/-- Helper: when `NoShiftedOverlap dst src n` holds and `idx + 2 ≤ n`, storing at `dst + idx`
    does not alter reading at `src + idx + 1`. -/
private theorem read_next_after_store_of_noShiftedOverlap {α : Type}
    (mem : Nat → α) (dst src n idx : Nat) (v : α)
    (hAlias : NoShiftedOverlap dst src n) (hBound : idx + 2 ≤ n) :
    scalarStore mem (dst + idx) v (src + (idx + 1)) = mem (src + (idx + 1)) := by
  simp only [scalarStore]
  have hne : src + (idx + 1) ≠ dst + idx := by
    rcases hAlias with h1 | h2 | h3 <;> omega
  simp [hne]

/-- Helper: one 2-wide SIMD128 `v128Load`/`v128BinOp`/`v128Store` step equals two
    consecutive scalar map steps under `NoShiftedOverlap`. -/
private theorem vec2_step_eq_two_scalar_steps {α : Type}
    (op : α → α → α) (dst a b n idx : Nat) (mem : Nat → α)
    (ha : NoShiftedOverlap dst a n) (hb : NoShiftedOverlap dst b n)
    (hBound : idx + 2 ≤ n) :
    let va := v128Load mem (a + idx)
    let vb := v128Load mem (b + idx)
    v128Store mem (dst + idx) (v128BinOp op va vb) =
    let m1 := scalarStore mem (dst + idx) (op (mem (a + idx)) (mem (b + idx)))
    scalarStore m1 (dst + (idx + 1)) (op (m1 (a + (idx + 1))) (m1 (b + (idx + 1)))) := by
  dsimp only
  have ha1 := read_next_after_store_of_noShiftedOverlap mem dst a n idx
    (op (mem (a + idx)) (mem (b + idx))) ha hBound
  have hb1 := read_next_after_store_of_noShiftedOverlap mem dst b n idx
    (op (mem (a + idx)) (mem (b + idx))) hb hBound
  rw [ha1, hb1]
  have hstep := v128Store_eq_two_scalar_stores mem (dst + idx)
    (v128BinOp op (v128Load mem (a + idx)) (v128Load mem (b + idx)))
  simp only [v128BinOp, v128Load, Nat.add_assoc] at hstep ⊢
  exact hstep

/-- Helper: splitting `scalarMapLoopFrom` at `k + rem`. -/
private theorem scalarMapLoopFrom_add {α : Type}
    (op : α → α → α) (dst a b : Nat) :
    ∀ (idx k rem : Nat) (mem : Nat → α),
      scalarMapLoopFrom op dst a b idx (k + rem) mem =
      scalarMapLoopFrom op dst a b (idx + k) rem (scalarMapLoopFrom op dst a b idx k mem)
  | idx, 0, rem, mem => by
      simp [scalarMapLoopFrom]
  | idx, k + 1, rem, mem => by
      have h1 : k + 1 + rem = (k + rem) + 1 := by omega
      rw [h1]
      simp only [scalarMapLoopFrom]
      rw [scalarMapLoopFrom_add op dst a b (idx + 1) k rem]
      have h2 : idx + 1 + k = idx + (k + 1) := by omega
      rw [h2]

/-- Helper: `vec2MapPairs` for `pairs` equals `scalarMapLoopFrom` for `2 * pairs`. -/
private theorem vec2MapPairs_eq_scalarMapLoopFrom {α : Type}
    (op : α → α → α) (dst a b n : Nat)
    (ha : NoShiftedOverlap dst a n) (hb : NoShiftedOverlap dst b n) :
    ∀ (pairs idx : Nat) (mem : Nat → α),
      idx + 2 * pairs ≤ n →
      vec2MapPairs op dst a b idx pairs mem =
      scalarMapLoopFrom op dst a b idx (2 * pairs) mem
  | 0, idx, mem, _ => by
      simp [vec2MapPairs, scalarMapLoopFrom]
  | pairs + 1, idx, mem, hBound => by
      have hTwo : idx + 2 ≤ n := by omega
      have hNext : (idx + 2) + 2 * pairs ≤ n := by omega
      have hArith : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
      rw [hArith]
      simp only [vec2MapPairs, scalarMapLoopFrom]
      rw [vec2_step_eq_two_scalar_steps op dst a b n idx mem ha hb hTwo]
      have hStep := vec2MapPairs_eq_scalarMapLoopFrom op dst a b n ha hb pairs (idx + 2)
        (scalarStore (scalarStore mem (dst + idx) (op (mem (a + idx)) (mem (b + idx))))
          (dst + (idx + 1))
          (op (scalarStore mem (dst + idx) (op (mem (a + idx)) (mem (b + idx))) (a + (idx + 1)))
              (scalarStore mem (dst + idx) (op (mem (a + idx)) (mem (b + idx))) (b + (idx + 1)))))
        hNext
      exact hStep

/-- **Theorem 2a (`vec2MapLoop_eq_scalarMapLoop`)**:
    For ANY binary operation `op` (including non-associative IEEE-754 `f64.add`/`f64.mul`
    and wrapping `i64.add`), ANY length `n : Nat` (even or odd), and any non-shifted-overlapping
    slices `dst`, `a`, `b`, the 2-wide Wasm SIMD128 map loop with scalar tail produces
    the EXACT same linear memory state as the scalar reference loop. -/
theorem vec2MapLoop_eq_scalarMapLoop {α : Type}
    (op : α → α → α) (dst a b n : Nat) (mem : Nat → α)
    (ha : NoShiftedOverlap dst a n) (hb : NoShiftedOverlap dst b n) :
    vec2MapLoop op dst a b n mem = scalarMapLoop op dst a b n mem := by
  unfold vec2MapLoop scalarMapLoop
  dsimp only
  have hBound : 0 + 2 * (n / 2) ≤ n := by omega
  rw [vec2MapPairs_eq_scalarMapLoopFrom op dst a b n ha hb (n / 2) 0 mem hBound]
  have hSplit := scalarMapLoopFrom_add op dst a b 0 (2 * (n / 2)) (n % 2) mem
  have hEq : 2 * (n / 2) + n % 2 = n := by omega
  rw [hEq] at hSplit
  simp only [Nat.zero_add] at hSplit
  exact hSplit.symm

/-- Scalar AXPY reference loop (`axpy_f64`: `y[i] := fadd (fmul alpha x[i]) y[i]`). -/
def scalarAxpyLoop {α : Type} (fadd fmul : α → α → α) (alpha : α)
    (y x n : Nat) (mem : Nat → α) : Nat → α :=
  scalarMapLoop (fun xi yi => fadd (fmul alpha xi) yi) y x y n mem

/-- Vectorized 2-wide SIMD128 AXPY main loop (`f64x2.splat`, `f64x2.mul`, `f64x2.add`, `v128.store`). -/
def vec2AxpyPairs {α : Type} (fadd fmul : α → α → α) (vAlpha : V128 α) (y x : Nat) :
    Nat → Nat → (Nat → α) → (Nat → α)
  | _, 0, mem => mem
  | idx, pairs + 1, mem =>
      let vx := v128Load mem (x + idx)
      let vy := v128Load mem (y + idx)
      let vProd := v128BinOp fmul vAlpha vx
      let vRes := v128BinOp fadd vProd vy
      vec2AxpyPairs fadd fmul vAlpha y x (idx + 2) pairs (v128Store mem (y + idx) vRes)

/-- Full vectorized 2-wide SIMD128 AXPY kernel (`axpy_f64`) with `f64x2.splat alpha` + scalar tail. -/
def vec2AxpyLoop {α : Type} (fadd fmul : α → α → α) (alpha : α)
    (y x n : Nat) (mem : Nat → α) : Nat → α :=
  let pairs := n / 2
  let afterVec := vec2AxpyPairs fadd fmul (v128Splat alpha) y x 0 pairs mem
  scalarMapLoopFrom (fun xi yi => fadd (fmul alpha xi) yi) y x y (2 * pairs) (n % 2) afterVec

private theorem vec2AxpyPairs_eq_vec2MapPairs {α : Type}
    (fadd fmul : α → α → α) (alpha : α) (y x : Nat) :
    ∀ (pairs idx : Nat) (mem : Nat → α),
      vec2AxpyPairs fadd fmul (v128Splat alpha) y x idx pairs mem =
      vec2MapPairs (fun xi yi => fadd (fmul alpha xi) yi) y x y idx pairs mem
  | 0, _, _ => rfl
  | pairs + 1, idx, mem => by
      simp only [vec2AxpyPairs, vec2MapPairs, v128Splat, v128BinOp]
      exact vec2AxpyPairs_eq_vec2MapPairs fadd fmul alpha y x pairs (idx + 2) _

/-- **Theorem 2b (`vec2AxpyLoop_eq_scalarAxpyLoop`)**:
    In-place 2-wide `f64x2` AXPY (`f64x2.splat` + `f64x2.mul` + `f64x2.add` + `v128.store`
    + scalar tail) is bit-for-bit identical to scalar AXPY for arbitrary `fadd`/`fmul`
    whenever `NoShiftedOverlap y x n` holds. -/
theorem vec2AxpyLoop_eq_scalarAxpyLoop {α : Type}
    (fadd fmul : α → α → α) (alpha : α) (y x n : Nat) (mem : Nat → α)
    (hyx : NoShiftedOverlap y x n) :
    vec2AxpyLoop fadd fmul alpha y x n mem = scalarAxpyLoop fadd fmul alpha y x n mem := by
  unfold vec2AxpyLoop scalarAxpyLoop
  dsimp only
  rw [vec2AxpyPairs_eq_vec2MapPairs]
  have hyy : NoShiftedOverlap y y n := Or.inr (Or.inr rfl)
  exact vec2MapLoop_eq_scalarMapLoop (fun xi yi => fadd (fmul alpha xi) yi) y x y n mem hyx hyy

/-! ============================================================================
    Part 3: Strict Left-to-Right `f64x2` Dot-Product, `i64x2` Sum & `@cryptosafe`
    ============================================================================ -/

/-- Scalar reference dot product accumulating strictly left-to-right:
    `acc' = fadd acc (fmul mem[a+i] mem[b+i])` (zero FMA, zero reassociation). -/
def scalarDotLoopFrom {α : Type} (fadd fmul : α → α → α) (a b : Nat) :
    Nat → Nat → α → (Nat → α) → α
  | _, 0, acc, _ => acc
  | idx, rem + 1, acc, mem =>
      let prod := fmul (mem (a + idx)) (mem (b + idx))
      scalarDotLoopFrom fadd fmul a b (idx + 1) rem (fadd acc prod) mem

/-- Top-level scalar dot product over `0 .. n - 1`. -/
def scalarDotLoop {α : Type} (fadd fmul : α → α → α) (a b n : Nat) (acc0 : α) (mem : Nat → α) : α :=
  scalarDotLoopFrom fadd fmul a b 0 n acc0 mem

/-- Vectorized 2-wide SIMD128 dot-product loop (`#dotF64` in `simd128_opt.zed`):
    computes `prod = f64x2.mul(v128.load(a+i), v128.load(b+i))` and accumulates strictly
    left-to-right `((acc + prod.lane0) + prod.lane1)` using `f64x2.extract_lane 0/1`. -/
def vec2DotPairs {α : Type} (fadd fmul : α → α → α) (a b : Nat) :
    Nat → Nat → α → (Nat → α) → α
  | _, 0, acc, _ => acc
  | idx, pairs + 1, acc, mem =>
      let va := v128Load mem (a + idx)
      let vb := v128Load mem (b + idx)
      let prod := v128BinOp fmul va vb
      let acc' := fadd (fadd acc prod.lane0) prod.lane1
      vec2DotPairs fadd fmul a b (idx + 2) pairs acc' mem

/-- Full vectorized `#dotF64` kernel (`vec2DotPairs` + scalar tail for odd `n`). -/
def vec2DotLoop {α : Type} (fadd fmul : α → α → α) (a b n : Nat) (acc0 : α) (mem : Nat → α) : α :=
  let pairs := n / 2
  let afterVec := vec2DotPairs fadd fmul a b 0 pairs acc0 mem
  scalarDotLoopFrom fadd fmul a b (2 * pairs) (n % 2) afterVec mem

private theorem scalarDotLoopFrom_add {α : Type} (fadd fmul : α → α → α) (a b : Nat) :
    ∀ (idx k rem : Nat) (acc : α) (mem : Nat → α),
      scalarDotLoopFrom fadd fmul a b idx (k + rem) acc mem =
      scalarDotLoopFrom fadd fmul a b (idx + k) rem
        (scalarDotLoopFrom fadd fmul a b idx k acc mem) mem
  | idx, 0, rem, acc, mem => by simp [scalarDotLoopFrom]
  | idx, k + 1, rem, acc, mem => by
      have h1 : k + 1 + rem = (k + rem) + 1 := by omega
      rw [h1]
      simp only [scalarDotLoopFrom]
      rw [scalarDotLoopFrom_add fadd fmul a b (idx + 1) k rem]
      have h2 : idx + 1 + k = idx + (k + 1) := by omega
      rw [h2]

private theorem vec2DotPairs_eq_scalarDotLoopFrom {α : Type} (fadd fmul : α → α → α) (a b : Nat) :
    ∀ (pairs idx : Nat) (acc : α) (mem : Nat → α),
      vec2DotPairs fadd fmul a b idx pairs acc mem =
      scalarDotLoopFrom fadd fmul a b idx (2 * pairs) acc mem
  | 0, _, _, _ => by simp [vec2DotPairs, scalarDotLoopFrom]
  | pairs + 1, idx, acc, mem => by
      have hArith : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
      rw [hArith]
      simp only [vec2DotPairs, scalarDotLoopFrom, v128BinOp, v128Load]
      rw [vec2DotPairs_eq_scalarDotLoopFrom fadd fmul a b pairs (idx + 2)]
      have h1 : a + (idx + 1) = a + idx + 1 := by omega
      have h2 : b + (idx + 1) = b + idx + 1 := by omega
      have h3 : idx + 1 + 1 = idx + 2 := by omega
      rw [h1, h2, h3]

/-- **Theorem 3a (`vec2DotLoop_eq_scalarDotLoop`)**:
    Strict left-to-right `f64x2` dot product (`f64x2.mul` + `extract_lane 0` + `f64.add` +
    `extract_lane 1` + `f64.add` + scalar tail) is bit-for-bit identical to scalar
    left-to-right dot product for ANY arbitrary (non-associative, non-commutative)
    `fadd` and `fmul`, and ANY length `n : Nat`. -/
theorem vec2DotLoop_eq_scalarDotLoop {α : Type}
    (fadd fmul : α → α → α) (a b n : Nat) (acc0 : α) (mem : Nat → α) :
    vec2DotLoop fadd fmul a b n acc0 mem = scalarDotLoop fadd fmul a b n acc0 mem := by
  unfold vec2DotLoop scalarDotLoop
  dsimp only
  rw [vec2DotPairs_eq_scalarDotLoopFrom]
  have hSplit := scalarDotLoopFrom_add fadd fmul a b 0 (2 * (n / 2)) (n % 2) acc0 mem
  have hEq : 2 * (n / 2) + n % 2 = n := by omega
  rw [hEq] at hSplit
  simp only [Nat.zero_add] at hSplit
  exact hSplit.symm

/-- Scalar 64-bit wrapping integer sum loop (`sum_i64`). -/
def scalarSumI64From (a : Nat) : Nat → Nat → BitVec 64 → (Nat → BitVec 64) → BitVec 64
  | _, 0, acc, _ => acc
  | idx, rem + 1, acc, mem =>
      scalarSumI64From a (idx + 1) rem (acc + mem (a + idx)) mem

/-- Top-level scalar `sum_i64` over `0 .. n - 1` starting from `0#64`. -/
def scalarSumI64 (a n : Nat) (mem : Nat → BitVec 64) : BitVec 64 :=
  scalarSumI64From a 0 n 0#64 mem

/-- Vectorized 2-wide `i64x2.add` accumulator loop (`#sumI64` in `simd128_opt.zed`). -/
def vec2SumI64Pairs (a : Nat) : Nat → Nat → V128 (BitVec 64) → (Nat → BitVec 64) → V128 (BitVec 64)
  | _, 0, vacc, _ => vacc
  | idx, pairs + 1, vacc, mem =>
      let v := v128Load mem (a + idx)
      let vacc' := v128BinOp (· + ·) vacc v
      vec2SumI64Pairs a (idx + 2) pairs vacc' mem

/-- Full vectorized `#sumI64` kernel: 2-lane `i64x2.add` accumulator from `⟨0#64, 0#64⟩`,
    horizontal reduction `lane0 + lane1` (`i64x2.extract_lane 0`, `i64x2.extract_lane 1`, `i64.add`),
    followed by scalar tail for odd `n`. -/
def vec2SumI64 (a n : Nat) (mem : Nat → BitVec 64) : BitVec 64 :=
  let pairs := n / 2
  let vacc := vec2SumI64Pairs a 0 pairs ⟨0#64, 0#64⟩ mem
  let horiz := vacc.lane0 + vacc.lane1
  scalarSumI64From a (2 * pairs) (n % 2) horiz mem

private theorem scalarSumI64From_add (a : Nat) :
    ∀ (idx k rem : Nat) (acc : BitVec 64) (mem : Nat → BitVec 64),
      scalarSumI64From a idx (k + rem) acc mem =
      scalarSumI64From a (idx + k) rem (scalarSumI64From a idx k acc mem) mem
  | idx, 0, rem, acc, mem => by simp [scalarSumI64From]
  | idx, k + 1, rem, acc, mem => by
      have h1 : k + 1 + rem = (k + rem) + 1 := by omega
      rw [h1]
      simp only [scalarSumI64From]
      rw [scalarSumI64From_add a (idx + 1) k rem]
      have h2 : idx + 1 + k = idx + (k + 1) := by omega
      rw [h2]

private theorem bv64_lane_reassoc (l0 l1 x0 x1 : BitVec 64) :
    (l0 + x0) + (l1 + x1) = ((l0 + l1) + x0) + x1 := by
  bv_omega

private theorem vec2SumI64Pairs_horiz_eq_scalar (a : Nat) :
    ∀ (pairs idx : Nat) (vacc : V128 (BitVec 64)) (mem : Nat → BitVec 64),
      let r := vec2SumI64Pairs a idx pairs vacc mem
      r.lane0 + r.lane1 = scalarSumI64From a idx (2 * pairs) (vacc.lane0 + vacc.lane1) mem
  | 0, _, _, _ => by simp [vec2SumI64Pairs, scalarSumI64From]
  | pairs + 1, idx, vacc, mem => by
      have hArith : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
      rw [hArith]
      simp only [vec2SumI64Pairs, scalarSumI64From, v128BinOp, v128Load]
      have hIH := vec2SumI64Pairs_horiz_eq_scalar a pairs (idx + 2)
        ⟨vacc.lane0 + mem (a + idx), vacc.lane1 + mem (a + idx + 1)⟩ mem
      rw [hIH]
      have hReassoc := bv64_lane_reassoc vacc.lane0 vacc.lane1 (mem (a + idx)) (mem (a + idx + 1))
      have h1 : a + (idx + 1) = a + idx + 1 := by omega
      have h2 : idx + 1 + 1 = idx + 2 := by omega
      rw [hReassoc, h1, h2]

/-- **Theorem 3b (`vec2SumI64_eq_scalarSumI64`)**:
    2-wide `i64x2.add` accumulation with horizontal lane reduction (`lane0 + lane1`)
    and scalar tail produces the EXACT 64-bit two's-complement sum as `scalarSumI64`
    for ALL `n : Nat` and ALL memory contents `mem : Nat → BitVec 64`. -/
theorem vec2SumI64_eq_scalarSumI64 (a n : Nat) (mem : Nat → BitVec 64) :
    vec2SumI64 a n mem = scalarSumI64 a n mem := by
  unfold vec2SumI64 scalarSumI64
  dsimp only
  have hHoriz := vec2SumI64Pairs_horiz_eq_scalar a (n / 2) 0 ⟨0#64, 0#64⟩ mem
  dsimp only at hHoriz
  have hZero : (0#64 : BitVec 64) + 0#64 = 0#64 := by bv_omega
  rw [hZero] at hHoriz
  rw [hHoriz]
  have hSplit := scalarSumI64From_add a 0 (2 * (n / 2)) (n % 2) 0#64 mem
  have hEq : 2 * (n / 2) + n % 2 = n := by omega
  rw [hEq] at hSplit
  simp only [Nat.zero_add] at hSplit
  exact hSplit.symm

/-- Kernel dispatch policy mirroring `emit_simd128_kernel` / `emit_simd128_kernel_or_fallback`
    in `zed/backend/wasm_full/simd128_opt.zed`. -/
inductive SimdEmitOutcome where
  | simd128
  | scalarFallback
  | errCryptosafeViolation
  | errSimdUnsupportedTarget
  deriving DecidableEq, Repr

def emitSimd128Kernel (simdEnabled cryptosafe : Bool) : SimdEmitOutcome :=
  if cryptosafe then .errCryptosafeViolation
  else if !simdEnabled then .errSimdUnsupportedTarget
  else .simd128

def emitSimd128KernelOrFallback (simdEnabled cryptosafe : Bool) : SimdEmitOutcome :=
  if cryptosafe then .errCryptosafeViolation
  else if simdEnabled then .simd128
  else .scalarFallback

/-- **Theorem 3c (`emitSimd128Kernel_rejects_cryptosafe`)**:
    `@cryptosafe` functions are unconditionally rejected fail-closed regardless of
    `simdEnabled`. -/
theorem emitSimd128Kernel_rejects_cryptosafe (simdEnabled : Bool) :
    emitSimd128Kernel simdEnabled true = .errCryptosafeViolation ∧
    emitSimd128KernelOrFallback simdEnabled true = .errCryptosafeViolation := by
  simp [emitSimd128Kernel, emitSimd128KernelOrFallback]

/-- **Theorem 3d (`emitSimd128Kernel_fallback_non_simd`)**:
    When `simdEnabled = false` and `cryptosafe = false`, strict emission fails closed
    and fallback emission selects the zero-`0xFD` scalar loop. -/
theorem emitSimd128Kernel_fallback_non_simd :
    emitSimd128Kernel false false = .errSimdUnsupportedTarget ∧
    emitSimd128KernelOrFallback false false = .scalarFallback := by
  simp [emitSimd128Kernel, emitSimd128KernelOrFallback]

/-! ============================================================================
    Part 4: Dense Wasm32 `br_table` (`0x0e`) Switch Lowering & Depth Safety
    ============================================================================ -/

/-- A 64-bit switch arm entry pairing a 64-bit key `key` with an arm index `armIdx`. -/
structure ArmEntry64 where
  key : BitVec 64
  armIdx : Nat
  deriving DecidableEq, Repr

/-- Pairwise distinct 64-bit keys. -/
def DistinctKeys64 (entries : List ArmEntry64) : Prop :=
  entries.Pairwise (fun a b => a.key ≠ b.key)

/-- Reference linear compare-chain switch semantics over 64-bit keys:
    returns `armFn e.armIdx` for the first matching key, else `defaultVal`. -/
def evalLinearSwitch64 {R : Type} (entries : List ArmEntry64)
    (armFn : Nat → R) (defaultVal : R) (k : BitVec 64) : R :=
  match entries with
  | [] => defaultVal
  | e :: rest => if k = e.key then armFn e.armIdx else evalLinearSwitch64 rest armFn defaultVal k

/-- Boxed atom-tag guard wrapping any 64-bit switch dispatcher (`expectedTag = some t` checks
    `tag = t`, else falls back to `defaultVal`; `none` is untagged). -/
def evalGuardedSwitch64 {R : Type} (expectedTag : Option (BitVec 64))
    (dispatch : BitVec 64 → R) (defaultVal : R) (tag key : BitVec 64) : R :=
  match expectedTag with
  | none => dispatch key
  | some t => if tag = t then dispatch key else defaultVal

/-- Dense Wasm32 `br_table` switch specification mirroring `wasm_emit_br_table_module`
    in `zed/backend/wasm/switch_br_table.zed`:
    - `lo` : 64-bit minimum key offset
    - `span` : number of dense table slots (`jtArms.length = span`, `span ≤ 2^32`)
    - `mArms` : number of distinct arm blocks (`0 .. mArms - 1`; default block is at depth `mArms`)
    - `jtArms` : length-`span` table where `-1` denotes a hole (default) and `0 ≤ a < mArms` an arm
    - `expectedTag` : optional boxed atom-tag guard. -/
structure WasmBrTableSpec where
  lo : BitVec 64
  span : Nat
  mArms : Nat
  jtArms : List Int
  expectedTag : Option (BitVec 64)
  deriving DecidableEq, Repr

/-- Encodes `jtArms` into Wasm `br_table` label depths (`-1 ↦ mArms`, `a ↦ a.toNat`),
    matching `out' = ws_uleb(out, if a < 0 then m_arms else a)` in `switch_br_table.zed`. -/
def wasmBrTableTargets (spec : WasmBrTableSpec) : List Nat :=
  spec.jtArms.map (fun a => if a < 0 then spec.mArms else a.toNat)

/-- Well-formedness predicate matching the validation loop in `wasm_emit_br_table_module`
    (`jtArms.length = span`, `span ≤ 2^32`, every slot `a` satisfies `-1 ≤ a < mArms`). -/
def WasmBrTableSpec.WellFormed (spec : WasmBrTableSpec) : Prop :=
  spec.jtArms.length = spec.span ∧
  spec.span ≤ 2 ^ 32 ∧
  ∀ a ∈ spec.jtArms, (-1 : Int) ≤ a ∧ a < (spec.mArms : Int)

/-- WebAssembly 2.0 `br_table` instruction semantics:
    given target label depths `targets`, default label depth `defaultDepth`, and
    32-bit unsigned index `idx32`, branches to `targets[idx32.toNat]` if in bounds
    else `defaultDepth`. -/
def evalWasmBrTableOp (targets : List Nat) (defaultDepth : Nat) (idx32 : BitVec 32) : Nat :=
  match targets[idx32.toNat]? with
  | some d => d
  | none => defaultDepth

/-- Structured Wasm32 `br_table` block-ladder execution semantics matching
    `wasm_emit_br_table_module`:
    1. Optional tag check: `if tag ≠ expectedTag then br mArms`
    2. `delta := key - lo` (`i64.sub`)
    3. Unsigned range guard: `if delta.toNat ≥ span then br mArms` (`i64.ge_u`)
    4. Narrowing: `idx32 := BitVec.truncate 32 delta` (`i32.wrap_i64`)
    5. `depth := evalWasmBrTableOp (wasmBrTableTargets spec) spec.mArms idx32`
    6. Block ladder exit: `depth < mArms` runs `armFn depth` and exits via `br (mArms - depth)`;
       `depth ≥ mArms` runs `defaultVal`. -/
def evalWasmBrTableSwitch {R : Type} (spec : WasmBrTableSpec)
    (armFn : Nat → R) (defaultVal : R) (tag key : BitVec 64) : R :=
  match spec.expectedTag with
  | some t =>
      if tag ≠ t then defaultVal
      else
        let delta : BitVec 64 := key - spec.lo
        if delta.toNat ≥ spec.span then defaultVal
        else
          let idx32 : BitVec 32 := BitVec.truncate 32 delta
          let depth := evalWasmBrTableOp (wasmBrTableTargets spec) spec.mArms idx32
          if depth < spec.mArms then armFn depth else defaultVal
  | none =>
      let delta : BitVec 64 := key - spec.lo
      if delta.toNat ≥ spec.span then defaultVal
      else
        let idx32 : BitVec 32 := BitVec.truncate 32 delta
        let depth := evalWasmBrTableOp (wasmBrTableTargets spec) spec.mArms idx32
        if depth < spec.mArms then armFn depth else defaultVal

/-- **Theorem 4a (`i32_wrap_i64_exact_of_lt_span`)**:
    When `span ≤ 2^32` and `delta.toNat < span` (enforced by the `i64.ge_u span; br_if mArms`
    guard), `i32.wrap_i64 delta` (`BitVec.truncate 32 delta`) preserves the exact unsigned
    offset with zero modular truncation. -/
theorem i32_wrap_i64_exact_of_lt_span (delta : BitVec 64) (span : Nat)
    (hSpan : span ≤ 2 ^ 32) (hLt : delta.toNat < span) :
    (BitVec.truncate 32 delta).toNat = delta.toNat := by
  simp only [BitVec.truncate, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt hSpan)

/-- **Theorem 4b (`wasmBrTable_targets_depth_valid`)**:
    Every target depth in `wasmBrTableTargets spec` (and the default depth `spec.mArms`)
    is `≤ spec.mArms`, guaranteeing structured WebAssembly branch-depth validity
    (mirroring `scan_br_table` in `simd128_opt.zed`). -/
theorem wasmBrTable_targets_depth_valid (spec : WasmBrTableSpec) (hWF : spec.WellFormed) :
    ∀ d ∈ wasmBrTableTargets spec, d ≤ spec.mArms := by
  intro d hd
  simp only [wasmBrTableTargets, List.mem_map] at hd
  rcases hd with ⟨a, haMem, rfl⟩
  have ⟨_, haLt⟩ := hWF.2.2 a haMem
  by_cases hNeg : a < 0
  · simp [hNeg]
  · simp only [hNeg, ↓reduceIte]
    omega

/-- Builds the dense `jtArms` slot list of length `span` from `entries` and base `lo`:
    slot `off` stores `(armIdx : Int)` if some entry has `(e.key - lo).toNat = off`,
    else `-1` (hole). -/
def lookupOffsetArm (entries : List ArmEntry64) (lo : BitVec 64) (off : Nat) : Int :=
  match entries with
  | [] => -1
  | e :: rest =>
      if (e.key - lo).toNat = off then (e.armIdx : Int)
      else lookupOffsetArm rest lo off

/-- Dense slot table builder of length `span`. -/
def buildDenseJtArms (entries : List ArmEntry64) (lo : BitVec 64) (span : Nat) : List Int :=
  (List.range span).map (lookupOffsetArm entries lo)

/-- All entries lie in the dense unsigned range `(e.key - lo).toNat < span` and have
    valid arm indices `e.armIdx < mArms`. -/
def EntriesInDenseRange (entries : List ArmEntry64) (lo : BitVec 64) (span mArms : Nat) : Prop :=
  ∀ e ∈ entries, (e.key - lo).toNat < span ∧ e.armIdx < mArms

private theorem lookupOffsetArm_bounds (entries : List ArmEntry64) (lo : BitVec 64) (mArms off : Nat)
    (hArms : ∀ e ∈ entries, e.armIdx < mArms) :
    (-1 : Int) ≤ lookupOffsetArm entries lo off ∧ lookupOffsetArm entries lo off < (mArms : Int) ∨
    (mArms = 0 ∧ lookupOffsetArm entries lo off = -1) := by
  induction entries with
  | nil =>
      simp only [lookupOffsetArm]
      by_cases hm : mArms = 0
      · exact Or.inr ⟨hm, trivial⟩
      · exact Or.inl ⟨by omega, by omega⟩
  | cons e rest ih =>
      simp only [lookupOffsetArm]
      by_cases hEq : (e.key - lo).toNat = off
      · simp only [hEq, ↓reduceIte]
        have he := hArms e (List.mem_cons_self ..)
        exact Or.inl ⟨by omega, by omega⟩
      · simp only [hEq, ↓reduceIte]
        exact ih (fun x hx => hArms x (List.mem_cons_of_mem e hx))

/-- **Theorem 4c (`buildDenseJtArms_wellFormed`)**:
    When `mArms > 0`, `span ≤ 2^32`, and every entry satisfies `EntriesInDenseRange`,
    the constructed `WasmBrTableSpec` is `WellFormed`. -/
theorem buildDenseJtArms_wellFormed (entries : List ArmEntry64)
    (lo : BitVec 64) (span mArms : Nat) (expectedTag : Option (BitVec 64))
    (hSpan : span ≤ 2 ^ 32) (hArmsPos : 0 < mArms)
    (hInRange : EntriesInDenseRange entries lo span mArms) :
    WasmBrTableSpec.WellFormed ⟨lo, span, mArms, buildDenseJtArms entries lo span, expectedTag⟩ := by
  refine ⟨?_, hSpan, ?_⟩
  · simp [buildDenseJtArms]
  · intro a ha
    simp only [buildDenseJtArms, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨off, _, rfl⟩
    have hB := lookupOffsetArm_bounds entries lo mArms off (fun e he => (hInRange e he).2)
    rcases hB with hOk | ⟨hm0, _⟩
    · exact hOk
    · omega

/-- Key bit-vector cancellation lemma: `(k1 - lo).toNat = (k2 - lo).toNat ↔ k1 = k2`. -/
private theorem sub_toNat_eq_iff (k1 k2 lo : BitVec 64) :
    (k1 - lo).toNat = (k2 - lo).toNat ↔ k1 = k2 := by
  constructor
  · intro h
    have hbv : k1 - lo = k2 - lo := BitVec.eq_of_toNat_eq h
    bv_omega
  · intro h
    subst h
    rfl

private theorem lookupOffsetArm_eval_eq {R : Type}
    (entries : List ArmEntry64) (lo : BitVec 64) (mArms : Nat)
    (armFn : Nat → R) (defaultVal : R) (k : BitVec 64)
    (hArms : ∀ e ∈ entries, e.armIdx < mArms) :
    (let a := lookupOffsetArm entries lo (k - lo).toNat
     let d := if a < 0 then mArms else a.toNat
     if d < mArms then armFn d else defaultVal) =
    evalLinearSwitch64 entries armFn defaultVal k := by
  induction entries with
  | nil =>
      simp [lookupOffsetArm, evalLinearSwitch64]
  | cons e rest ih =>
      simp only [lookupOffsetArm, evalLinearSwitch64]
      by_cases hk : k = e.key
      · subst hk
        have he : e.armIdx < mArms := hArms e (List.mem_cons_self ..)
        have hNotNeg : ¬ ((e.armIdx : Int) < 0) := by omega
        simp [hNotNeg, he]
      · have hne : (e.key - lo).toNat ≠ (k - lo).toNat := by
          intro hEq
          exact hk ((sub_toNat_eq_iff e.key k lo).mp hEq).symm
        simp only [hne, ↓reduceIte, hk]
        exact ih (fun x hx => hArms x (List.mem_cons_of_mem e hx))

private theorem evalLinearSwitch64_out_of_range {R : Type}
    (entries : List ArmEntry64) (lo : BitVec 64) (span mArms : Nat)
    (armFn : Nat → R) (defaultVal : R) (k : BitVec 64)
    (hInRange : EntriesInDenseRange entries lo span mArms)
    (hOob : (k - lo).toNat ≥ span) :
    evalLinearSwitch64 entries armFn defaultVal k = defaultVal := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
      simp only [evalLinearSwitch64]
      have he := (hInRange e (List.mem_cons_self ..)).1
      have hne : k ≠ e.key := by
        intro hEq
        subst hEq
        omega
      simp only [hne, ↓reduceIte]
      exact ih (fun x hx => hInRange x (List.mem_cons_of_mem e hx))

/-- **Theorem 4d (`evalWasmBrTableSwitch_eq_evalGuardedSwitch64`)**:
    Master equivalence theorem for dense Wasm32 `br_table` lowering:
    for ANY `entries`, `lo`, `span ≤ 2^32`, `mArms`, `expectedTag`, `armFn`, `defaultVal`,
    and EVERY 64-bit `(tag, key)` pair, executing the lowered Wasm32 `br_table` block ladder
    (`evalWasmBrTableSwitch`) produces the EXACT same result as the reference guarded linear
    compare-chain switch (`evalGuardedSwitch64`). -/
theorem evalWasmBrTableSwitch_eq_evalGuardedSwitch64 {R : Type}
    (entries : List ArmEntry64) (lo : BitVec 64) (span mArms : Nat)
    (expectedTag : Option (BitVec 64)) (armFn : Nat → R) (defaultVal : R)
    (hSpan : span ≤ 2 ^ 32)
    (hInRange : EntriesInDenseRange entries lo span mArms)
    (tag key : BitVec 64) :
    let spec : WasmBrTableSpec :=
      ⟨lo, span, mArms, buildDenseJtArms entries lo span, expectedTag⟩
    evalWasmBrTableSwitch spec armFn defaultVal tag key =
    evalGuardedSwitch64 expectedTag (evalLinearSwitch64 entries armFn defaultVal) defaultVal tag key := by
  dsimp only
  have hCore :
      (let delta : BitVec 64 := key - lo
       if delta.toNat ≥ span then defaultVal
       else
         let idx32 : BitVec 32 := BitVec.truncate 32 delta
         let depth := evalWasmBrTableOp
           (wasmBrTableTargets ⟨lo, span, mArms, buildDenseJtArms entries lo span, expectedTag⟩)
           mArms idx32
         if depth < mArms then armFn depth else defaultVal) =
      evalLinearSwitch64 entries armFn defaultVal key := by
    dsimp only
    by_cases hGe : (key - lo).toNat ≥ span
    · simp only [hGe, ↓reduceIte]
      exact (evalLinearSwitch64_out_of_range entries lo span mArms armFn defaultVal key hInRange hGe).symm
    · simp only [hGe, ↓reduceIte]
      have hLt : (key - lo).toNat < span := Nat.lt_of_not_le hGe
      have hTrunc : (BitVec.truncate 32 (key - lo)).toNat = (key - lo).toNat :=
        i32_wrap_i64_exact_of_lt_span (key - lo) span hSpan hLt
      simp only [evalWasmBrTableOp, wasmBrTableTargets, buildDenseJtArms, hTrunc,
        List.getElem?_map, List.getElem?_range hLt, Option.map_some]
      exact lookupOffsetArm_eval_eq entries lo mArms armFn defaultVal key
        (fun e he => (hInRange e he).2)
  cases expectedTag with
  | none =>
      simp only [evalWasmBrTableSwitch, evalGuardedSwitch64]
      exact hCore
  | some t =>
      simp only [evalWasmBrTableSwitch, evalGuardedSwitch64]
      by_cases hTag : tag = t
      · simp only [hTag, ne_eq, not_true_eq_false, ↓reduceIte]
        exact hCore
      · simp [hTag]

/-- **Theorem 4e (`evalWasmBrTableSwitch_tag_mismatch`)**:
    When `expectedTag = some t` and `tag ≠ t`, `evalWasmBrTableSwitch` immediately
    branches to the default arm regardless of `key`. -/
theorem evalWasmBrTableSwitch_tag_mismatch {R : Type}
    (spec : WasmBrTableSpec) (t : BitVec 64) (hExp : spec.expectedTag = some t)
    (armFn : Nat → R) (defaultVal : R) (tag key : BitVec 64) (hNe : tag ≠ t) :
    evalWasmBrTableSwitch spec armFn defaultVal tag key = defaultVal := by
  simp [evalWasmBrTableSwitch, hExp, hNe]

/-- **Theorem 4f (`evalWasmBrTableSwitch_hole_fallback`)**:
    When `key` lands on a gap slot (`jtArms[(key - lo).toNat]? = some (-1)`),
    `evalWasmBrTableSwitch` branches to depth `mArms` and returns `defaultVal`. -/
theorem evalWasmBrTableSwitch_hole_fallback {R : Type}
    (spec : WasmBrTableSpec) (armFn : Nat → R) (defaultVal : R) (tag key : BitVec 64)
    (hSpan : spec.span ≤ 2 ^ 32)
    (hLt : (key - spec.lo).toNat < spec.span)
    (hHole : spec.jtArms[(key - spec.lo).toNat]? = some (-1)) :
    evalWasmBrTableSwitch spec armFn defaultVal tag key = defaultVal := by
  have hTrunc : (BitVec.truncate 32 (key - spec.lo)).toNat = (key - spec.lo).toNat :=
    i32_wrap_i64_exact_of_lt_span (key - spec.lo) spec.span hSpan hLt
  have hNotGe : ¬ ((key - spec.lo).toNat ≥ spec.span) := by omega
  cases hExp : spec.expectedTag with
  | none =>
      simp only [evalWasmBrTableSwitch, hExp, hNotGe, ↓reduceIte,
        evalWasmBrTableOp, wasmBrTableTargets, hTrunc, List.getElem?_map, hHole, Option.map_some]
      simp
  | some t =>
      simp only [evalWasmBrTableSwitch, hExp]
      by_cases hTag : tag ≠ t
      · simp [hTag]
      · simp only [hTag, ↓reduceIte, hNotGe, evalWasmBrTableOp, wasmBrTableTargets,
          hTrunc, List.getElem?_map, hHole, Option.map_some]
        simp

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/-- A concrete non-associative binary operator modeling floating-point rounding
    non-associativity on `Int`: `roundAdd a b = (a + b) / 2` (arithmetic mean). -/
def nonAssocAdd (a b : Int) : Int := (a + b) / 2

/-- **Negative Control 1 (`neg_f64x2_reassoc_reduction_unsound`)**:
    Unlike `i64x2.add` (which is associative and commutative on `BitVec 64`),
    splitting a non-associative reduction (such as IEEE-754 `f64.add`) into even/odd
    `v128` lanes and horizontally combining at the end diverges from strict left-to-right
    scalar accumulation. This justifies why `#dotF64` in `simd128_opt.zed` extracts
    `lane 0` then `lane 1` strictly left-to-right instead of reducing in a `v128` register. -/
theorem neg_f64x2_reassoc_reduction_unsound :
    let x0 : Int := 16
    let x1 : Int := 0
    let x2 : Int := 0
    let x3 : Int := 0
    let scalarLeftToRight := nonAssocAdd (nonAssocAdd (nonAssocAdd (nonAssocAdd 0 x0) x1) x2) x3
    let laneEven := nonAssocAdd (nonAssocAdd 0 x0) x2
    let laneOdd := nonAssocAdd (nonAssocAdd 0 x1) x3
    let badSimdHoriz := nonAssocAdd laneEven laneOdd
    scalarLeftToRight ≠ badSimdHoriz := by
  decide

/-- **Negative Control 2 (`neg_shifted_overlap_alias_unsound`)**:
    When `dst = src + 1` (shifted 1-lane / 8-byte overlap violating `NoShiftedOverlap`),
    2-wide SIMD128 vectorization breaks the loop-carried RAW dependence `mem[i+1] = mem[i] + 1`,
    producing a different final memory state than the scalar loop. -/
theorem neg_shifted_overlap_alias_unsound :
    let initMem : Nat → Nat := fun i => if i = 0 then 10 else 0
    let op : Nat → Nat → Nat := fun x _ => x + 1
    let scalarFinal := scalarMapLoop op 1 0 0 2 initMem
    let badVecFinal := vec2MapLoop op 1 0 0 2 initMem
    scalarFinal 2 ≠ badVecFinal 2 := by
  decide

/-- **Negative Control 3 (`neg_missing_scalar_tail_odd_n_unsound`)**:
    Omitting the scalar tail loop on an odd trip count (`n = 3`) leaves index `2`
    unprocessed, diverging from `scalarMapLoop`. -/
theorem neg_missing_scalar_tail_odd_n_unsound :
    let initMem : Nat → Nat := fun _ => 5
    let op : Nat → Nat → Nat := fun x y => x + y
    let scalarFinal := scalarMapLoop op 0 0 0 3 initMem
    let noTailVecFinal := vec2MapPairs op 0 0 0 0 (3 / 2) initMem
    scalarFinal 2 ≠ noTailVecFinal 2 := by
  decide

/-- **Negative Control 4 (`neg_br_table_missing_u64_range_guard_unsound`)**:
    Omitting the 64-bit unsigned range guard (`delta.toNat ≥ span`) before `i32.wrap_i64`
    allows an out-of-range key `key = lo + 2^32` to wrap modulo `2^32` to `idx32 = 0`,
    falsely dispatching to arm `0` instead of the default arm. -/
theorem neg_br_table_missing_u64_range_guard_unsound :
    let lo : BitVec 64 := 10#64
    let span : Nat := 4
    let mArms : Nat := 2
    let entries : List ArmEntry64 := [⟨10#64, 0⟩, ⟨12#64, 1⟩]
    let spec : WasmBrTableSpec := ⟨lo, span, mArms, buildDenseJtArms entries lo span, none⟩
    let badKey : BitVec 64 := lo + BitVec.ofNat 64 (2 ^ 32)
    let armFn : Nat → Nat := fun a => a + 100
    let defaultVal : Nat := 999
    let refRes := evalLinearSwitch64 entries armFn defaultVal badKey
    let unguardedIdx32 := BitVec.truncate 32 (badKey - lo)
    let unguardedDepth := evalWasmBrTableOp (wasmBrTableTargets spec) mArms unguardedIdx32
    let unguardedRes := if unguardedDepth < mArms then armFn unguardedDepth else defaultVal
    refRes = 999 ∧ unguardedRes = 100 ∧ unguardedRes ≠ refRes := by
  decide

/-- **Negative Control 5 (`neg_br_table_signed_range_check_unsound`)**:
    Using a signed comparison `(key - lo).toInt < span` instead of an unsigned 64-bit
    comparison `(key - lo).toNat < span` fails to reject keys below `lo` (`key = lo - 1`,
    where signed delta is `-1 < span`). -/
theorem neg_br_table_signed_range_check_unsound :
    let lo : BitVec 64 := 10#64
    let span : Nat := 4
    let belowKey : BitVec 64 := 9#64
    let delta : BitVec 64 := belowKey - lo
    delta.toInt < (span : Int) ∧ ¬ (delta.toNat < span) := by
  decide

/-- **Negative Control 6 (`neg_br_table_oob_depth_rejected`)**:
    A `br_table` target list containing a label depth strictly greater than the
    enclosing block depth `mArms` violates `WellFormed` (rejected fail-closed by `scan_br_table`). -/
theorem neg_br_table_oob_depth_rejected :
    let badSpec : WasmBrTableSpec := ⟨0#64, 2, 2, [0, 5], none⟩
    ¬ badSpec.WellFormed := by
  dsimp only
  intro hWF
  have hMem : (5 : Int) ∈ ([0, 5] : List Int) := by simp
  have hLt : (5 : Int) < (2 : Nat) := (hWF.2.2 5 hMem).2
  omega

/-- Executable kernel-checked witness: `vec2SumI64`, `vec2DotLoop`, and `vec2AxpyLoop`
    match their scalar references on odd and even trip counts including wraparound `BitVec 64`. -/
theorem witness_simd128_kernels_odd_and_even :
    let mem64 : Nat → BitVec 64 := fun i =>
      match i with
      | 0 => 0xFFFFFFFFFFFFFFFE#64
      | 1 => 5#64
      | 2 => 0x7FFFFFFFFFFFFFFF#64
      | 3 => 10#64
      | 4 => 0x8000000000000001#64
      | _ => 0#64
    let memInt : Nat → Int := fun i => (i : Int) * 3 - 5
    (vec2SumI64 0 5 mem64 == scalarSumI64 0 5 mem64) = true ∧
    (vec2SumI64 0 4 mem64 == scalarSumI64 0 4 mem64) = true ∧
    (vec2DotLoop nonAssocAdd (· * ·) 0 10 5 7 memInt ==
      scalarDotLoop nonAssocAdd (· * ·) 0 10 5 7 memInt) = true ∧
    (vec2AxpyLoop nonAssocAdd (· * ·) 3 0 10 5 memInt 4 ==
      scalarAxpyLoop nonAssocAdd (· * ·) 3 0 10 5 memInt 4) = true := by
  decide

/-- Executable kernel-checked witness: dense Wasm32 `br_table` lowering with holes (`-1`),
    negative/high-bit 64-bit keys, and boxed atom-tag guard (`expectedTag = some 7#64`). -/
theorem witness_wasm_br_table_dispatch :
    let lo : BitVec 64 := BitVec.ofInt 64 (-3)
    let span : Nat := 8
    let mArms : Nat := 4
    let entries : List ArmEntry64 :=
      [⟨BitVec.ofInt 64 (-3), 0⟩, ⟨BitVec.ofInt 64 (-1), 1⟩, ⟨0#64, 2⟩, ⟨4#64, 3⟩]
    let spec : WasmBrTableSpec := ⟨lo, span, mArms, buildDenseJtArms entries lo span, some 7#64⟩
    let armFn : Nat → Nat := fun a => (a + 1) * 10
    let defaultVal : Nat := 999
    let probes : List (BitVec 64 × BitVec 64) :=
      [(7#64, BitVec.ofInt 64 (-4)),
       (7#64, BitVec.ofInt 64 (-3)),
       (7#64, BitVec.ofInt 64 (-2)),
       (7#64, BitVec.ofInt 64 (-1)),
       (7#64, 0#64),
       (7#64, 2#64),
       (7#64, 4#64),
       (7#64, 5#64),
       (7#64, lo + BitVec.ofNat 64 (2 ^ 32)),
       (7#64, 0x8000000000000000#64),
       (6#64, 0#64)]
    probes.all (fun p =>
      evalWasmBrTableSwitch spec armFn defaultVal p.1 p.2 ==
      evalGuardedSwitch64 (some 7#64) (evalLinearSwitch64 entries armFn defaultVal) defaultVal p.1 p.2) = true := by
  decide

/-! ============================================================================
    Part 6: Zero-Trust `#guard_msgs in #print axioms` Audit
    ============================================================================ -/

/--
info: 'ZedVerify.WasmSimd128BrTableSound.v128Store_eq_two_scalar_stores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.v128Store_eq_two_scalar_stores

/--
info: 'ZedVerify.WasmSimd128BrTableSound.vec2MapLoop_eq_scalarMapLoop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.vec2MapLoop_eq_scalarMapLoop

/--
info: 'ZedVerify.WasmSimd128BrTableSound.vec2AxpyLoop_eq_scalarAxpyLoop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.vec2AxpyLoop_eq_scalarAxpyLoop

/--
info: 'ZedVerify.WasmSimd128BrTableSound.vec2DotLoop_eq_scalarDotLoop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.vec2DotLoop_eq_scalarDotLoop

/--
info: 'ZedVerify.WasmSimd128BrTableSound.vec2SumI64_eq_scalarSumI64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.vec2SumI64_eq_scalarSumI64

/--
info: 'ZedVerify.WasmSimd128BrTableSound.emitSimd128Kernel_rejects_cryptosafe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.emitSimd128Kernel_rejects_cryptosafe

/--
info: 'ZedVerify.WasmSimd128BrTableSound.i32_wrap_i64_exact_of_lt_span' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.i32_wrap_i64_exact_of_lt_span

/--
info: 'ZedVerify.WasmSimd128BrTableSound.wasmBrTable_targets_depth_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.wasmBrTable_targets_depth_valid

/--
info: 'ZedVerify.WasmSimd128BrTableSound.evalWasmBrTableSwitch_eq_evalGuardedSwitch64' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.evalWasmBrTableSwitch_eq_evalGuardedSwitch64

/--
info: 'ZedVerify.WasmSimd128BrTableSound.evalWasmBrTableSwitch_hole_fallback' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.evalWasmBrTableSwitch_hole_fallback

/--
info: 'ZedVerify.WasmSimd128BrTableSound.neg_f64x2_reassoc_reduction_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.neg_f64x2_reassoc_reduction_unsound

/--
info: 'ZedVerify.WasmSimd128BrTableSound.neg_shifted_overlap_alias_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.neg_shifted_overlap_alias_unsound

/--
info: 'ZedVerify.WasmSimd128BrTableSound.neg_missing_scalar_tail_odd_n_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.neg_missing_scalar_tail_odd_n_unsound

/--
info: 'ZedVerify.WasmSimd128BrTableSound.neg_br_table_missing_u64_range_guard_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.neg_br_table_missing_u64_range_guard_unsound

/--
info: 'ZedVerify.WasmSimd128BrTableSound.neg_br_table_signed_range_check_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.neg_br_table_signed_range_check_unsound

/--
info: 'ZedVerify.WasmSimd128BrTableSound.neg_br_table_oob_depth_rejected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WasmSimd128BrTableSound.neg_br_table_oob_depth_rejected

end ZedVerify.WasmSimd128BrTableSound
