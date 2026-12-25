/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  AVX2 4-Lane `f64` (`vfmadd231pd`) Non-Reassociating Loop Vectorization
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Avx2FourLaneF64Sound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  zero-`sorry`, zero-`axiom` kernel-checked formal proofs covering:

    Part 1 — Exact 64-Bit IEEE-754 Bit-Patterns (`F64Bits`), 4-Lane `Ymm4` Vectors,
             and Opaque Non-Associative Elementwise Operator (`vfmadd231pd`)
      - Models IEEE-754 binary64 values as opaque `BitVec 64` bit patterns (preserving
        signed zeros, subnormals, infinities, and NaN payloads) and proves all results
        parametrically over any opaque ternary operator `f : α → α → α → α` with ZERO
        algebraic assumptions (no associativity, commutativity, or distributivity).

    Part 2 — Strip-Mining Index Partition (`n / 4` Aligned Chunks + `n % 4` Scalar Tail)
      - Proves for ALL `n : Nat` that the strip-mined index visit schedule
        `stripMinedIndices n` equals `List.range n`, yielding:
          * Complete coverage of `[0, n)`
          * Zero overlap (`Nodup`, disjoint chunks, disjoint vector/tail phases)
          * Zero out-of-bounds accesses (`∀ i ∈ stripMinedIndices n, i < n`)
          * Exact-once visit count (`count i = 1` for `i < n`, `count i = 0` for `n ≤ i`)

    Part 3 — Checked-Bounds Operational Semantics & Bit-Identical Equivalence
      - Explicit bounds-checked `Array` load/store and 4-lane `vload4`/`vstore4`
        returning `Option (Array α)` where any OOB access traps (`none`).
      - Proves that for both separate-output (`out[i] = f(a[i], b[i], c[i])`) and
        in-place accumulator (`c[i] = f(a[i], b[i], c[i])`, `vfmadd231pd` style)
        loops, the AVX2 4-lane strip-mined loop never traps when `n` is in bounds,
        preserves frame elements `i ≥ n`, and produces **bit-identical** outputs to
        the scalar reference loop.

    Part 4 — Strict IEEE-754 `f64` (`vfmadd231pd`) Non-Reassociation Corollaries
      - Specializes the parametric proofs to `F64Bits := BitVec 64` and `vfmadd231pd`,
        and proves via a concrete non-associative `F64Bits` witness that non-associativity
        is completely immaterial to 4-lane elementwise vectorization soundness.

    Part 5 — Instrumented Write-Trace Semantics & Exact-Once Access Verification
      - Tracks every index written during execution of the strip-mined loop and proves
        the write trace equals `List.range n` (exact-once, zero-overlap, zero-OOB).

    Part 6 — Executable Kernel-Checked Edge-Case Witnesses (`n = 0..9`) & Axiom Audits
-/

namespace ZedVerify.Avx2FourLaneF64Sound

/-! ### Part 1: Exact 64-Bit IEEE-754 Bit-Patterns & 4-Lane `Ymm4` Vectors -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (including `-0.0`, `+0.0`, NaN payloads). -/
abbrev F64Bits : Type := BitVec 64

/-- A 256-bit AVX2 YMM register viewed as 4 independent 64-bit lanes. -/
structure Ymm4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr

/-- Extract lane `k ∈ {0, 1, 2, 3}` from a 4-lane vector. -/
def Ymm4.lane {α : Type} (v : Ymm4 α) : Fin 4 → α
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1
  | ⟨2, _⟩ => v.l2
  | ⟨3, _⟩ => v.l3

/-- Elementwise 4-lane ternary vector operation (models `vfmadd231pd` and any 3-op SIMD ALU). -/
def vop4 {α : Type} (f : α → α → α → α) (va vb vc : Ymm4 α) : Ymm4 α where
  l0 := f va.l0 vb.l0 vc.l0
  l1 := f va.l1 vb.l1 vc.l1
  l2 := f va.l2 vb.l2 vc.l2
  l3 := f va.l3 vb.l3 vc.l3

/-- Concrete AVX2 `vfmadd231pd` instruction parameterized by an opaque IEEE-754 FMA oracle. -/
abbrev vfmadd231pd (fmaF64 : F64Bits → F64Bits → F64Bits → F64Bits)
    (va vb vc : Ymm4 F64Bits) : Ymm4 F64Bits :=
  vop4 fmaF64 va vb vc

/-- Every lane of `vop4` depends solely on the corresponding lane of its inputs (zero cross-lane
    reassociation or horizontal interaction). -/
theorem vop4_lane_exact {α : Type} (f : α → α → α → α) (va vb vc : Ymm4 α) (k : Fin 4) :
    (vop4 f va vb vc).lane k = f (va.lane k) (vb.lane k) (vc.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- `vfmadd231pd` lane-by-lane bit-exactness for any opaque IEEE-754 FMA operator. -/
theorem vfmadd231pd_lane_exact (fmaF64 : F64Bits → F64Bits → F64Bits → F64Bits)
    (va vb vc : Ymm4 F64Bits) (k : Fin 4) :
    (vfmadd231pd fmaF64 va vb vc).lane k = fmaF64 (va.lane k) (vb.lane k) (vc.lane k) :=
  vop4_lane_exact fmaF64 va vb vc k


/-! ### Part 2: Strip-Mining Index Partition (`n / 4` Chunks + `n % 4` Scalar Tail) -/

/-- Exact Euclidean division identity for 4-lane strip-mining. -/
theorem stripMined_partition_arith (n : Nat) : 4 * (n / 4) + n % 4 = n ∧ n % 4 < 4 :=
  ⟨Nat.div_add_mod n 4, Nat.mod_lt n (by decide)⟩

/-- Every lane of every aligned 4-lane vector chunk `q < n / 4` is strictly in bounds `[0, n)`. -/
theorem vecChunk_in_bounds {n q lane : Nat} (hq : q < n / 4) (hl : lane < 4) :
    4 * q + lane < n := by
  have h1 : 4 * q + 4 ≤ 4 * (n / 4) := by omega
  have h2 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  omega

/-- Every scalar tail iteration `r < n % 4` is strictly in bounds `[0, n)`. -/
theorem tail_in_bounds {n r : Nat} (hr : r < n % 4) :
    4 * (n / 4) + r < n := by
  have h := Nat.div_add_mod n 4
  omega

/-- Distinct `(chunk, lane)` pairs with `lane < 4` map to distinct indices (zero vector overlap). -/
theorem vecChunk_no_overlap {q1 q2 l1 l2 : Nat} (hl1 : l1 < 4) (hl2 : l2 < 4)
    (hEq : 4 * q1 + l1 = 4 * q2 + l2) : q1 = q2 ∧ l1 = l2 := by
  omega

/-- Every vector chunk index is strictly smaller than every scalar tail index (zero phase overlap). -/
theorem vec_tail_disjoint {n q lane r : Nat} (hq : q < n / 4) (hl : lane < 4) :
    4 * q + lane < 4 * (n / 4) + r := by
  omega

/-- Distinct scalar tail offsets map to distinct indices (zero tail overlap). -/
theorem tail_no_overlap {n r1 r2 : Nat}
    (hEq : 4 * (n / 4) + r1 = 4 * (n / 4) + r2) : r1 = r2 := by
  omega

/-- The 4 indices visited by aligned vector chunk `q`. -/
def vecChunkIndices (q : Nat) : List Nat :=
  [4 * q, 4 * q + 1, 4 * q + 2, 4 * q + 3]

/-- Indices visited by the first `chunks` aligned 4-lane vector chunks. -/
def vecChunksIndices : Nat → List Nat
  | 0 => []
  | chunks + 1 => vecChunksIndices chunks ++ vecChunkIndices chunks

/-- Indices visited by `rem` scalar tail iterations starting at `base`. -/
def tailRangeIndices (base : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 => tailRangeIndices base rem ++ [base + rem]

/-- Full strip-mined index visit schedule for trip count `n`: `n / 4` 4-lane chunks then `n % 4` tail. -/
def stripMinedIndices (n : Nat) : List Nat :=
  vecChunksIndices (n / 4) ++ tailRangeIndices (4 * (n / 4)) (n % 4)

/-- Helper: `List.range (k + 1)` splits as `List.range k ++ [k]`. -/
private theorem range_succ_eq (k : Nat) : List.range (k + 1) = List.range k ++ [k] :=
  List.range_succ

/-- The first `chunks` aligned 4-lane chunks visit `List.range (4 * chunks)` in exact order. -/
theorem vecChunksIndices_eq_range (chunks : Nat) :
    vecChunksIndices chunks = List.range (4 * chunks) := by
  induction chunks with
  | zero => rfl
  | succ k ih =>
    simp only [vecChunksIndices, vecChunkIndices, ih]
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4]
    rw [range_succ_eq (4 * k + 3), range_succ_eq (4 * k + 2),
        range_succ_eq (4 * k + 1), range_succ_eq (4 * k)]
    simp [List.append_assoc]

/-- Appending `tailRangeIndices base rem` to `List.range base` yields `List.range (base + rem)`. -/
theorem range_append_tailRangeIndices (base rem : Nat) :
    List.range base ++ tailRangeIndices base rem = List.range (base + rem) := by
  induction rem with
  | zero => simp [tailRangeIndices]
  | succ r ih =>
    simp only [tailRangeIndices, ← List.append_assoc, ih]
    have h : base + (r + 1) = (base + r) + 1 := by omega
    rw [h, range_succ_eq (base + r)]

/-- Master Partition Theorem: for EVERY `n : Nat`, the strip-mined index schedule
    (`n / 4` aligned 4-lane chunks followed by `n % 4` scalar tail iterations)
    is identical to `List.range n`. -/
theorem stripMinedIndices_eq_range (n : Nat) :
    stripMinedIndices n = List.range n := by
  unfold stripMinedIndices
  rw [vecChunksIndices_eq_range (n / 4)]
  rw [range_append_tailRangeIndices (4 * (n / 4)) (n % 4)]
  rw [Nat.div_add_mod n 4]

/-- Total number of element visits equals `n`. -/
theorem stripMinedIndices_length (n : Nat) :
    (stripMinedIndices n).length = n := by
  rw [stripMinedIndices_eq_range, List.length_range]

/-- Zero overlap: no index is ever visited more than once. -/
theorem stripMinedIndices_nodup (n : Nat) :
    (stripMinedIndices n).Nodup := by
  rw [stripMinedIndices_eq_range]
  exact List.nodup_range

/-- Zero out-of-bounds accesses: every visited index satisfies `i < n`. -/
theorem stripMinedIndices_all_in_bounds (n : Nat) :
    ∀ i ∈ stripMinedIndices n, i < n := by
  intro i hi
  rw [stripMinedIndices_eq_range, List.mem_range] at hi
  exact hi

/-- Complete coverage: an index `i` is visited if and only if `0 ≤ i < n`. -/
theorem stripMinedIndices_covers_all (n i : Nat) :
    i < n ↔ i ∈ stripMinedIndices n := by
  rw [stripMinedIndices_eq_range, List.mem_range]

/-- Helper: `count` of `i` in `List.range n` is `1` when `i < n` and `0` otherwise. -/
private theorem count_range_eq (n i : Nat) :
    (List.range n).count i = if i < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [range_succ_eq, List.count_append, ih]
    by_cases hik : i = k
    · subst hik
      simp
    · have hneq : (k == i) = false := by
        cases h : (k == i)
        · rfl
        · exact absurd (eq_of_beq h).symm hik
      have hlt : (i < k + 1) ↔ (i < k) := by omega
      simp [List.count_singleton, hneq, hlt]

/-- Exact-once visit theorem: every index `0 ≤ i < n` is visited **exactly once**. -/
theorem stripMinedIndices_count_eq_one (n i : Nat) (hi : i < n) :
    (stripMinedIndices n).count i = 1 := by
  rw [stripMinedIndices_eq_range, count_range_eq]
  simp [hi]

/-- Zero OOB visit theorem: every index `i ≥ n` is visited **zero times**. -/
theorem stripMinedIndices_count_oob_zero (n i : Nat) (hi : n ≤ i) :
    (stripMinedIndices n).count i = 0 := by
  have hnot : ¬ (i < n) := by omega
  rw [stripMinedIndices_eq_range, count_range_eq]
  simp [hnot]


/-! ### Part 3: Checked-Bounds Operational Semantics & Bit-Identical Equivalence -/

/-- Bounds-checked scalar load from an `Array`. Returns `none` on OOB access. -/
def loadAt {α : Type} (arr : Array α) (i : Nat) : Option α :=
  if h : i < arr.size then some arr[i] else none

/-- Bounds-checked scalar store to an `Array`. Returns `none` on OOB access. -/
def storeAt {α : Type} (arr : Array α) (i : Nat) (v : α) : Option (Array α) :=
  if h : i < arr.size then some (arr.set i v h) else none

/-- Bounds-checked 4-lane vector load (`vmovupd`) at base index `base`. -/
def vload4 {α : Type} (arr : Array α) (base : Nat) : Option (Ymm4 α) := do
  let x0 ← loadAt arr base
  let x1 ← loadAt arr (base + 1)
  let x2 ← loadAt arr (base + 2)
  let x3 ← loadAt arr (base + 3)
  pure ⟨x0, x1, x2, x3⟩

/-- Bounds-checked 4-lane vector store (`vmovupd`) at base index `base`. -/
def vstore4 {α : Type} (arr : Array α) (base : Nat) (v : Ymm4 α) : Option (Array α) := do
  let arr1 ← storeAt arr base v.l0
  let arr2 ← storeAt arr1 (base + 1) v.l1
  let arr3 ← storeAt arr2 (base + 2) v.l2
  storeAt arr3 (base + 3) v.l3

/-- Single scalar step at index `i`: `out[i] := f(a[i], b[i], c[i])`. -/
def scalarStep {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (i : Nat) : Option (Array α) := do
  let va ← loadAt a i
  let vb ← loadAt b i
  let vc ← loadAt c i
  storeAt out i (f va vb vc)

/-- Single 4-lane AVX2 vector chunk step at base index `base = 4 * q`:
    loads 4 lanes each from `a`, `b`, `c`, executes `vop4 f` (`vfmadd231pd`),
    and stores the 4 result lanes to `out[base .. base + 3]`. -/
def vecChunkStep {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (base : Nat) : Option (Array α) := do
  let va ← vload4 a base
  let vb ← vload4 b base
  let vc ← vload4 c base
  vstore4 out base (vop4 f va vb vc)

/-- Execute scalar steps over an arbitrary list of indices. -/
def runScalarList {α : Type} (f : α → α → α → α)
    (a b c out : Array α) : List Nat → Option (Array α)
  | [] => some out
  | i :: rest => do
    let out' ← scalarStep f a b c out i
    runScalarList f a b c out' rest

/-- Reference scalar loop over `0 ..< n`: `for i in 0..n: out[i] = f(a[i], b[i], c[i])`. -/
def runScalarLoop {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (n : Nat) : Option (Array α) :=
  runScalarList f a b c out (List.range n)

/-- Execute `chunks` aligned 4-lane vector chunks `q = 0 ..< chunks`. -/
def runVecChunks {α : Type} (f : α → α → α → α)
    (a b c out : Array α) : Nat → Option (Array α)
  | 0 => some out
  | chunks + 1 => do
    let out' ← runVecChunks f a b c out chunks
    vecChunkStep f a b c out' (4 * chunks)

/-- Execute `rem` scalar tail iterations starting at `base`. -/
def runScalarTail {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (base : Nat) : Nat → Option (Array α)
  | 0 => some out
  | rem + 1 => do
    let out' ← runScalarTail f a b c out base rem
    scalarStep f a b c out' (base + rem)

/-- AVX2 4-lane strip-mined loop: `n / 4` aligned vector chunks followed by `n % 4` scalar tail. -/
def runAvx2StripMinedLoop {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (n : Nat) : Option (Array α) := do
  let outVec ← runVecChunks f a b c out (n / 4)
  runScalarTail f a b c outVec (4 * (n / 4)) (n % 4)

/-- Helper: `runScalarList` distributes over list append (`++`). -/
theorem runScalarList_append {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (xs ys : List Nat) :
    runScalarList f a b c out (xs ++ ys) =
      (runScalarList f a b c out xs >>= fun out' => runScalarList f a b c out' ys) := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, runScalarList]
    cases h : scalarStep f a b c out x with
    | none => rfl
    | some out1 => exact ih out1

/-- Helper: `storeAt` preserves array size. -/
theorem storeAt_size {α : Type} {arr out' : Array α} {i : Nat} {v : α}
    (h : storeAt arr i v = some out') : out'.size = arr.size := by
  unfold storeAt at h
  split at h
  · injection h with hEq
    subst hEq
    exact Array.size_set ..
  · contradiction

/-- Helper: `scalarStep` preserves array size. -/
theorem scalarStep_size {α : Type} {f : α → α → α → α} {a b c out out' : Array α} {i : Nat}
    (h : scalarStep f a b c out i = some out') : out'.size = out.size := by
  unfold scalarStep at h
  cases ha : loadAt a i <;> simp [ha] at h
  cases hb : loadAt b i <;> simp [hb] at h
  cases hc : loadAt c i <;> simp [hc] at h
  exact storeAt_size h

/-- Helper: when all 4 lanes `[base, base + 3]` are in bounds of `a`, `b`, `c`, `out`,
    a single 4-lane `vecChunkStep` is **bit-identical** to 4 consecutive `scalarStep`s! -/
theorem vecChunkStep_eq_four_scalarSteps {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (base : Nat)
    (ha : base + 4 ≤ a.size) (hb : base + 4 ≤ b.size)
    (hc : base + 4 ≤ c.size) (hout : base + 4 ≤ out.size) :
    vecChunkStep f a b c out base =
      runScalarList f a b c out [base, base + 1, base + 2, base + 3] := by
  have ha0 : base < a.size := by omega
  have ha1 : base + 1 < a.size := by omega
  have ha2 : base + 2 < a.size := by omega
  have ha3 : base + 3 < a.size := by omega
  have hb0 : base < b.size := by omega
  have hb1 : base + 1 < b.size := by omega
  have hb2 : base + 2 < b.size := by omega
  have hb3 : base + 3 < b.size := by omega
  have hc0 : base < c.size := by omega
  have hc1 : base + 1 < c.size := by omega
  have hc2 : base + 2 < c.size := by omega
  have hc3 : base + 3 < c.size := by omega
  have ho0 : base < out.size := by omega
  simp [vecChunkStep, vload4, vstore4, vop4, runScalarList, scalarStep, loadAt, storeAt,
        ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3, ho0]

/-- Helper: `runScalarList` always succeeds and preserves `out.size` when every index in `xs`
    is in bounds of `a`, `b`, `c`, and `out`. -/
theorem runScalarList_some_of_in_bounds {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (xs : List Nat)
    (hxs : ∀ i ∈ xs, i < a.size ∧ i < b.size ∧ i < c.size ∧ i < out.size) :
    ∃ res, runScalarList f a b c out xs = some res ∧ res.size = out.size := by
  induction xs generalizing out with
  | nil => exact ⟨out, rfl, rfl⟩
  | cons x xs ih =>
    have hx := hxs x (List.mem_cons_self ..)
    rcases hx with ⟨hxa, hxb, hxc, hxo⟩
    have hstep : scalarStep f a b c out x =
        some (out.set x (f a[x] b[x] c[x]) hxo) := by
      simp [scalarStep, loadAt, storeAt, hxa, hxb, hxc, hxo]
    have hsize : (out.set x (f a[x] b[x] c[x]) hxo).size = out.size := Array.size_set ..
    have hxs' : ∀ i ∈ xs, i < a.size ∧ i < b.size ∧ i < c.size ∧
        i < (out.set x (f a[x] b[x] c[x]) hxo).size := by
      intro i hi
      have h := hxs i (List.mem_cons_of_mem x hi)
      rw [hsize]
      exact h
    rcases ih (out.set x (f a[x] b[x] c[x]) hxo) hxs' with ⟨res, hres, hressz⟩
    refine ⟨res, ?_, ?_⟩
    · simp only [runScalarList, hstep, bind, Option.bind, hres]
    · rw [hressz, hsize]

/-- All `chunks` 4-lane vector chunks produce the exact same result as `runScalarList`
    over `vecChunksIndices chunks`. -/
theorem runVecChunks_eq_runScalarList {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (chunks : Nat)
    (ha : 4 * chunks ≤ a.size) (hb : 4 * chunks ≤ b.size)
    (hc : 4 * chunks ≤ c.size) (hout : 4 * chunks ≤ out.size) :
    runVecChunks f a b c out chunks =
      runScalarList f a b c out (vecChunksIndices chunks) := by
  induction chunks with
  | zero => rfl
  | succ k ih =>
    have hak : 4 * k ≤ a.size := by omega
    have hbk : 4 * k ≤ b.size := by omega
    have hck : 4 * k ≤ c.size := by omega
    have hok : 4 * k ≤ out.size := by omega
    simp only [runVecChunks, vecChunksIndices]
    rw [runScalarList_append, ← ih hak hbk hck hok]
    have hin : ∀ i ∈ vecChunksIndices k,
        i < a.size ∧ i < b.size ∧ i < c.size ∧ i < out.size := by
      intro i hi
      rw [vecChunksIndices_eq_range, List.mem_range] at hi
      omega
    rcases runScalarList_some_of_in_bounds f a b c out (vecChunksIndices k) hin with
      ⟨out1, hout1, hout1sz⟩
    rw [← ih hak hbk hck hok] at hout1
    simp only [hout1, bind, Option.bind]
    exact vecChunkStep_eq_four_scalarSteps f a b c out1 (4 * k)
      (by omega) (by omega) (by omega) (by rw [hout1sz]; omega)

/-- All `rem` scalar tail iterations produce the exact same result as `runScalarList`
    over `tailRangeIndices base rem`. -/
theorem runScalarTail_eq_runScalarList {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (base rem : Nat) :
    runScalarTail f a b c out base rem =
      runScalarList f a b c out (tailRangeIndices base rem) := by
  induction rem with
  | zero => rfl
  | succ r ih =>
    simp only [runScalarTail, tailRangeIndices]
    rw [runScalarList_append, ← ih]
    cases runScalarTail f a b c out base r with
    | none => rfl
    | some out1 =>
      simp only [bind, Option.bind, runScalarList]
      cases scalarStep f a b c out1 (base + r) <;> rfl

/-- MASTER SOUNDNESS THEOREM (Parametric, Separate Output Buffer):
    For ANY type `α`, ANY opaque ternary operator `f : α → α → α → α` (zero algebraic
    laws assumed!), and ANY trip count `n : Nat` within buffer bounds:
    the AVX2 4-lane strip-mined loop (`n / 4` vector chunks + `n % 4` scalar tail)
    produces **bit-identical** output to the scalar reference loop `0 ..< n`. -/
theorem avx2_stripMined_eq_scalar {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    runAvx2StripMinedLoop f a b c out n = runScalarLoop f a b c out n := by
  have h4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  unfold runAvx2StripMinedLoop runScalarLoop
  rw [← stripMinedIndices_eq_range n]
  unfold stripMinedIndices
  rw [runScalarList_append]
  rw [runVecChunks_eq_runScalarList f a b c out (n / 4)
        (by omega) (by omega) (by omega) (by omega)]
  cases runScalarList f a b c out (vecChunksIndices (n / 4)) with
  | none => rfl
  | some outVec =>
    simp only [bind, Option.bind]
    exact runScalarTail_eq_runScalarList f a b c outVec (4 * (n / 4)) (n % 4)

/-- Pointwise specification & frame preservation for `runScalarLoop` (and hence for
    `runAvx2StripMinedLoop`): every `i < n` holds `f a[i] b[i] c[i]` and every
    `n ≤ i < out.size` is untouched! -/
theorem runScalarLoop_pointwise {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    ∃ (res : Array α) (hsz : res.size = out.size),
      runScalarLoop f a b c out n = some res ∧
      (∀ (i : Nat) (hi : i < n),
        res[i]'(by omega) = f (a[i]'(by omega)) (b[i]'(by omega)) (c[i]'(by omega))) ∧
      (∀ (i : Nat) (hi : i < out.size), n ≤ i →
        res[i]'(by omega) = out[i]'hi) := by
  induction n with
  | zero =>
    refine ⟨out, rfl, rfl, ?_, ?_⟩
    · intro i hi; omega
    · intro i hi _; rfl
  | succ k ih =>
    rcases ih (by omega) (by omega) (by omega) (by omega) with
      ⟨resK, hszK, hresK, hptK, hframeK⟩
    have hka : k < a.size := by omega
    have hkb : k < b.size := by omega
    have hkc : k < c.size := by omega
    have hko : k < resK.size := by omega
    let res' := resK.set k (f a[k] b[k] c[k]) hko
    have hstep : scalarStep f a b c resK k = some res' := by
      simp [scalarStep, loadAt, storeAt, hka, hkb, hkc, hko, res']
    have hloop : runScalarLoop f a b c out (k + 1) = some res' := by
      unfold runScalarLoop at hresK ⊢
      rw [range_succ_eq, runScalarList_append, hresK]
      simp [bind, Option.bind, runScalarList, hstep]
    have hsz' : res'.size = out.size := by
      simp [res', Array.size_set, hszK]
    refine ⟨res', hsz', hloop, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp [res', Array.getElem_set_self]
      · have hik' : i < k := by omega
        have hne : k ≠ i := fun h => hik h.symm
        have hget : res'[i]'(by omega) = resK[i]'(by omega) :=
          Array.getElem_set_ne hko (by omega) hne
        rw [hget]
        exact hptK i hik'
    · intro i hi hge
      have hne : k ≠ i := by omega
      have hget : res'[i]'(by omega) = resK[i]'(by omega) :=
        Array.getElem_set_ne hko (by omega) hne
      rw [hget]
      exact hframeK i hi (by omega)


/-! ### Part 3B: In-Place Accumulator (`c[i] = f(a[i], b[i], c[i])`, `vfmadd231pd` Pattern) -/

/-- Single in-place scalar step: `c[i] := f(a[i], b[i], c[i])`. -/
def scalarInPlaceStep {α : Type} (f : α → α → α → α)
    (a b c : Array α) (i : Nat) : Option (Array α) :=
  scalarStep f a b c c i

/-- Single in-place 4-lane vector chunk step (`vfmadd231pd ymm_c, ymm_a, ymm_b`):
    reads `c[base..base+3]`, computes 4 independent lanes, writes back to `c[base..base+3]`. -/
def vecChunkInPlaceStep {α : Type} (f : α → α → α → α)
    (a b c : Array α) (base : Nat) : Option (Array α) :=
  vecChunkStep f a b c c base

/-- Execute in-place scalar steps over a list of indices. -/
def runScalarInPlaceList {α : Type} (f : α → α → α → α)
    (a b c : Array α) : List Nat → Option (Array α)
  | [] => some c
  | i :: rest => do
    let c' ← scalarInPlaceStep f a b c i
    runScalarInPlaceList f a b c' rest

/-- Reference in-place scalar loop over `0 ..< n`: `c[i] = f(a[i], b[i], c[i])`. -/
def runScalarInPlaceLoop {α : Type} (f : α → α → α → α)
    (a b c : Array α) (n : Nat) : Option (Array α) :=
  runScalarInPlaceList f a b c (List.range n)

/-- Execute `chunks` aligned in-place 4-lane vector chunks. -/
def runVecChunksInPlace {α : Type} (f : α → α → α → α)
    (a b c : Array α) : Nat → Option (Array α)
  | 0 => some c
  | chunks + 1 => do
    let c' ← runVecChunksInPlace f a b c chunks
    vecChunkInPlaceStep f a b c' (4 * chunks)

/-- Execute `rem` in-place scalar tail iterations starting at `base`. -/
def runScalarTailInPlace {α : Type} (f : α → α → α → α)
    (a b c : Array α) (base : Nat) : Nat → Option (Array α)
  | 0 => some c
  | rem + 1 => do
    let c' ← runScalarTailInPlace f a b c base rem
    scalarInPlaceStep f a b c' (base + rem)

/-- AVX2 4-lane in-place strip-mined loop (`vfmadd231pd` accumulator pattern). -/
def runAvx2InPlaceLoop {α : Type} (f : α → α → α → α)
    (a b c : Array α) (n : Nat) : Option (Array α) := do
  let cVec ← runVecChunksInPlace f a b c (n / 4)
  runScalarTailInPlace f a b cVec (4 * (n / 4)) (n % 4)

/-- Helper: `runScalarInPlaceList` distributes over list append (`++`). -/
theorem runScalarInPlaceList_append {α : Type} (f : α → α → α → α)
    (a b c : Array α) (xs ys : List Nat) :
    runScalarInPlaceList f a b c (xs ++ ys) =
      (runScalarInPlaceList f a b c xs >>= fun c' => runScalarInPlaceList f a b c' ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, runScalarInPlaceList]
    cases h : scalarInPlaceStep f a b c x with
    | none => rfl
    | some c1 => exact ih c1

/-- Helper: `runScalarInPlaceList` always succeeds and preserves `c.size` when in bounds. -/
theorem runScalarInPlaceList_some_of_in_bounds {α : Type} (f : α → α → α → α)
    (a b c : Array α) (xs : List Nat)
    (hxs : ∀ i ∈ xs, i < a.size ∧ i < b.size ∧ i < c.size) :
    ∃ res, runScalarInPlaceList f a b c xs = some res ∧ res.size = c.size := by
  induction xs generalizing c with
  | nil => exact ⟨c, rfl, rfl⟩
  | cons x xs ih =>
    have hx := hxs x (List.mem_cons_self ..)
    rcases hx with ⟨hxa, hxb, hxc⟩
    have hstep : scalarInPlaceStep f a b c x =
        some (c.set x (f a[x] b[x] c[x]) hxc) := by
      simp [scalarInPlaceStep, scalarStep, loadAt, storeAt, hxa, hxb, hxc]
    have hsize : (c.set x (f a[x] b[x] c[x]) hxc).size = c.size := Array.size_set ..
    have hxs' : ∀ i ∈ xs, i < a.size ∧ i < b.size ∧
        i < (c.set x (f a[x] b[x] c[x]) hxc).size := by
      intro i hi
      have h := hxs i (List.mem_cons_of_mem x hi)
      rw [hsize]
      exact h
    rcases ih (c.set x (f a[x] b[x] c[x]) hxc) hxs' with ⟨res, hres, hressz⟩
    refine ⟨res, ?_, ?_⟩
    · simp only [runScalarInPlaceList, hstep, bind, Option.bind, hres]
    · rw [hressz, hsize]

/-- Key In-Place Lane-Independence Lemma: writing lane `base + k` of `c` does NOT clobber
    any higher lane `base + j` (`j > k`), so one in-place 4-lane `vecChunkInPlaceStep`
    is **bit-identical** to 4 consecutive in-place scalar steps! -/
theorem vecChunkInPlaceStep_eq_four_scalarInPlaceSteps {α : Type} (f : α → α → α → α)
    (a b c : Array α) (base : Nat)
    (ha : base + 4 ≤ a.size) (hb : base + 4 ≤ b.size) (hc : base + 4 ≤ c.size) :
    vecChunkInPlaceStep f a b c base =
      runScalarInPlaceList f a b c [base, base + 1, base + 2, base + 3] := by
  have ha0 : base < a.size := by omega
  have ha1 : base + 1 < a.size := by omega
  have ha2 : base + 2 < a.size := by omega
  have ha3 : base + 3 < a.size := by omega
  have hb0 : base < b.size := by omega
  have hb1 : base + 1 < b.size := by omega
  have hb2 : base + 2 < b.size := by omega
  have hb3 : base + 3 < b.size := by omega
  have hc0 : base < c.size := by omega
  have hc1 : base + 1 < c.size := by omega
  have hc2 : base + 2 < c.size := by omega
  have hc3 : base + 3 < c.size := by omega
  let c1 := c.set base (f a[base] b[base] c[base]) hc0
  have hc1_sz : c1.size = c.size := Array.size_set ..
  have hc1_1 : base + 1 < c1.size := by omega
  have hc1_get1 : c1[base + 1] = c[base + 1] :=
    Array.getElem_set_ne hc0 hc1 (by omega)
  let c2 := c1.set (base + 1) (f a[base + 1] b[base + 1] c[base + 1]) hc1_1
  have hc2_sz : c2.size = c.size := by simp [c2, Array.size_set, hc1_sz]
  have hc2_2 : base + 2 < c2.size := by omega
  have hc2_get2 : c2[base + 2] = c[base + 2] := by
    have h1 : c2[base + 2] = c1[base + 2]'(by omega) :=
      Array.getElem_set_ne hc1_1 (by omega) (by omega)
    have h2 : c1[base + 2]'(by omega) = c[base + 2] :=
      Array.getElem_set_ne hc0 hc2 (by omega)
    exact h1.trans h2
  let c3 := c2.set (base + 2) (f a[base + 2] b[base + 2] c[base + 2]) hc2_2
  have hc3_sz : c3.size = c.size := by simp [c3, Array.size_set, hc2_sz]
  have hc3_3 : base + 3 < c3.size := by omega
  have hc3_get3 : c3[base + 3] = c[base + 3] := by
    have h1 : c3[base + 3] = c2[base + 3]'(by omega) :=
      Array.getElem_set_ne hc2_2 (by omega) (by omega)
    have h2 : c2[base + 3]'(by omega) = c1[base + 3]'(by omega) :=
      Array.getElem_set_ne hc1_1 (by omega) (by omega)
    have h3 : c1[base + 3]'(by omega) = c[base + 3] :=
      Array.getElem_set_ne hc0 hc3 (by omega)
    exact h1.trans (h2.trans h3)
  have hlhs : vecChunkInPlaceStep f a b c base =
      some (c3.set (base + 3) (f a[base + 3] b[base + 3] c[base + 3]) hc3_3) := by
    simp [vecChunkInPlaceStep, vecChunkStep, vload4, vstore4, vop4, loadAt, storeAt,
          ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3, c1, c2, c3]
  have hs0 : scalarInPlaceStep f a b c base = some c1 := by
    simp [scalarInPlaceStep, scalarStep, loadAt, storeAt, ha0, hb0, hc0, c1]
  have hs1 : scalarInPlaceStep f a b c1 (base + 1) = some c2 := by
    simp [scalarInPlaceStep, scalarStep, loadAt, storeAt, ha1, hb1, hc1_1, hc1_get1, c2]
  have hs2 : scalarInPlaceStep f a b c2 (base + 2) = some c3 := by
    simp [scalarInPlaceStep, scalarStep, loadAt, storeAt, ha2, hb2, hc2_2, hc2_get2, c3]
  have hs3 : scalarInPlaceStep f a b c3 (base + 3) =
      some (c3.set (base + 3) (f a[base + 3] b[base + 3] c[base + 3]) hc3_3) := by
    simp [scalarInPlaceStep, scalarStep, loadAt, storeAt, ha3, hb3, hc3_3, hc3_get3]
  simp [runScalarInPlaceList, hlhs, hs0, hs1, hs2, hs3]

/-- In-place vector chunks equal in-place scalar steps over `vecChunksIndices chunks`. -/
theorem runVecChunksInPlace_eq_list {α : Type} (f : α → α → α → α)
    (a b c : Array α) (chunks : Nat)
    (ha : 4 * chunks ≤ a.size) (hb : 4 * chunks ≤ b.size) (hc : 4 * chunks ≤ c.size) :
    runVecChunksInPlace f a b c chunks =
      runScalarInPlaceList f a b c (vecChunksIndices chunks) := by
  induction chunks with
  | zero => rfl
  | succ k ih =>
    have hak : 4 * k ≤ a.size := by omega
    have hbk : 4 * k ≤ b.size := by omega
    have hck : 4 * k ≤ c.size := by omega
    simp only [runVecChunksInPlace, vecChunksIndices]
    rw [runScalarInPlaceList_append, ← ih hak hbk hck]
    have hin : ∀ i ∈ vecChunksIndices k,
        i < a.size ∧ i < b.size ∧ i < c.size := by
      intro i hi
      rw [vecChunksIndices_eq_range, List.mem_range] at hi
      omega
    rcases runScalarInPlaceList_some_of_in_bounds f a b c (vecChunksIndices k) hin with
      ⟨c1, hc1, hc1sz⟩
    rw [← ih hak hbk hck] at hc1
    simp only [hc1, bind, Option.bind]
    exact vecChunkInPlaceStep_eq_four_scalarInPlaceSteps f a b c1 (4 * k)
      (by omega) (by omega) (by rw [hc1sz]; omega)

/-- In-place scalar tail equals in-place scalar steps over `tailRangeIndices base rem`. -/
theorem runScalarTailInPlace_eq_list {α : Type} (f : α → α → α → α)
    (a b c : Array α) (base rem : Nat) :
    runScalarTailInPlace f a b c base rem =
      runScalarInPlaceList f a b c (tailRangeIndices base rem) := by
  induction rem with
  | zero => rfl
  | succ r ih =>
    simp only [runScalarTailInPlace, tailRangeIndices]
    rw [runScalarInPlaceList_append, ← ih]
    cases runScalarTailInPlace f a b c base r with
    | none => rfl
    | some c1 =>
      simp only [bind, Option.bind, runScalarInPlaceList]
      cases scalarInPlaceStep f a b c1 (base + r) <;> rfl

/-- MASTER IN-PLACE SOUNDNESS THEOREM (`c[i] = f(a[i], b[i], c[i])`):
    Even when `c` is mutated in-place (the exact `vfmadd231pd` accumulator pattern),
    the AVX2 4-lane strip-mined loop is **bit-identical** to the scalar in-place loop! -/
theorem avx2_inPlace_eq_scalar {α : Type} (f : α → α → α → α)
    (a b c : Array α) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) :
    runAvx2InPlaceLoop f a b c n = runScalarInPlaceLoop f a b c n := by
  have h4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  unfold runAvx2InPlaceLoop runScalarInPlaceLoop
  rw [← stripMinedIndices_eq_range n]
  unfold stripMinedIndices
  rw [runScalarInPlaceList_append]
  rw [runVecChunksInPlace_eq_list f a b c (n / 4) (by omega) (by omega) (by omega)]
  cases runScalarInPlaceList f a b c (vecChunksIndices (n / 4)) with
  | none => rfl
  | some cVec =>
    simp only [bind, Option.bind]
    exact runScalarTailInPlace_eq_list f a b cVec (4 * (n / 4)) (n % 4)


/-! ### Part 4: Strict IEEE-754 `f64` (`vfmadd231pd`) Non-Reassociation Corollaries -/

/-- Complete End-to-End AVX2 4-Lane `f64` (`vfmadd231pd`) Soundness Theorem:
    For EVERY opaque IEEE-754 `f64` FMA operator `fmaF64 : F64Bits → F64Bits → F64Bits → F64Bits`
    (no associativity, commutativity, or distributivity assumed), and EVERY `n : Nat` within bounds:
      1. Zero OOB: both the AVX2 4-lane strip-mined loop and scalar reference loop succeed (`some res`).
      2. Bit-identical outputs: the AVX2 loop produces the exact same `Array F64Bits` as the scalar loop.
      3. Pointwise & frame preservation: `res[i] = fmaF64 a[i] b[i] c[i]` for `i < n`, and
         `res[i] = out[i]` for `n ≤ i < out.size`.
      4. Exact-once, zero-overlap, zero-OOB coverage of `[0, n)` by `n / 4` chunks + `n % 4` tail. -/
theorem avx2_four_lane_f64_sound
    (fmaF64 : F64Bits → F64Bits → F64Bits → F64Bits)
    (a b c out : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    (∃ (res : Array F64Bits) (hsz : res.size = out.size),
      runAvx2StripMinedLoop fmaF64 a b c out n = some res ∧
      runScalarLoop fmaF64 a b c out n = some res ∧
      (∀ (i : Nat) (hi : i < n),
        res[i]'(by omega) = fmaF64 (a[i]'(by omega)) (b[i]'(by omega)) (c[i]'(by omega))) ∧
      (∀ (i : Nat) (hi : i < out.size), n ≤ i →
        res[i]'(by omega) = out[i]'hi)) ∧
    (stripMinedIndices n).Nodup ∧
    (∀ i ∈ stripMinedIndices n, i < n) ∧
    (∀ i, i < n → (stripMinedIndices n).count i = 1) ∧
    (∀ i, n ≤ i → (stripMinedIndices n).count i = 0) := by
  rcases runScalarLoop_pointwise fmaF64 a b c out n ha hb hc hout with
    ⟨res, hsz, hsc, hpt, hfr⟩
  have heq := avx2_stripMined_eq_scalar fmaF64 a b c out n ha hb hc hout
  refine ⟨⟨res, hsz, by rw [heq, hsc], hsc, hpt, hfr⟩,
          stripMinedIndices_nodup n,
          stripMinedIndices_all_in_bounds n,
          stripMinedIndices_count_eq_one n,
          stripMinedIndices_count_oob_zero n⟩

/-- End-to-End In-Place AVX2 4-Lane `f64` (`vfmadd231pd`) Soundness Theorem. -/
theorem avx2_four_lane_f64_inplace_sound
    (fmaF64 : F64Bits → F64Bits → F64Bits → F64Bits)
    (a b c : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) :
    (∃ res,
      runAvx2InPlaceLoop fmaF64 a b c n = some res ∧
      runScalarInPlaceLoop fmaF64 a b c n = some res ∧
      res.size = c.size) ∧
    (stripMinedIndices n).Nodup ∧
    (∀ i ∈ stripMinedIndices n, i < n) ∧
    (∀ i, i < n → (stripMinedIndices n).count i = 1) := by
  have heq := avx2_inPlace_eq_scalar fmaF64 a b c n ha hb hc
  have hin : ∀ i ∈ List.range n, i < a.size ∧ i < b.size ∧ i < c.size := by
    intro i hi
    rw [List.mem_range] at hi
    omega
  rcases runScalarInPlaceList_some_of_in_bounds fmaF64 a b c (List.range n) hin with
    ⟨res, hsc, hsz⟩
  refine ⟨⟨res, by rw [heq]; exact hsc, hsc, hsz⟩,
          stripMinedIndices_nodup n,
          stripMinedIndices_all_in_bounds n,
          stripMinedIndices_count_eq_one n⟩

/-- Concrete non-associative 64-bit operator witnessing that `avx2_four_lane_f64_sound`
    holds even when the underlying operator strictly violates associativity and commutativity
    (just like IEEE-754 binary64 FMA / floating-point addition). -/
def nonAssocF64Op (x y z : F64Bits) : F64Bits :=
  ((x ^^^ (y <<< 1)) + (z <<< 3)) ^^^ 0x3ff0000000000000#64

/-- Witness that `nonAssocF64Op` is genuinely non-associative (even in its first two args). -/
theorem nonAssocF64Op_is_not_associative :
    nonAssocF64Op (nonAssocF64Op 1#64 2#64 0#64) 3#64 0#64 ≠
    nonAssocF64Op 1#64 (nonAssocF64Op 2#64 3#64 0#64) 0#64 := by
  decide


/-! ### Part 5: Instrumented Write-Trace Semantics -/

/-- State of an instrumented strip-mined execution recording both the output buffer and
    the exact chronological trace of written memory indices. -/
structure TracedState (α : Type) where
  buf : Array α
  writes : List Nat
  deriving DecidableEq, Repr

/-- Traced 4-lane vector chunk execution. -/
def tracedVecChunks {α : Type} (f : α → α → α → α)
    (a b c : Array α) (st : TracedState α) : Nat → Option (TracedState α)
  | 0 => some st
  | chunks + 1 => do
    let st1 ← tracedVecChunks f a b c st chunks
    let buf2 ← vecChunkStep f a b c st1.buf (4 * chunks)
    pure ⟨buf2, st1.writes ++ vecChunkIndices chunks⟩

/-- Traced scalar tail execution. -/
def tracedScalarTail {α : Type} (f : α → α → α → α)
    (a b c : Array α) (st : TracedState α) (base : Nat) : Nat → Option (TracedState α)
  | 0 => some st
  | rem + 1 => do
    let st1 ← tracedScalarTail f a b c st base rem
    let buf2 ← scalarStep f a b c st1.buf (base + rem)
    pure ⟨buf2, st1.writes ++ [base + rem]⟩

/-- Full traced AVX2 4-lane strip-mined execution. -/
def runTracedAvx2Loop {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (n : Nat) : Option (TracedState α) := do
  let stVec ← tracedVecChunks f a b c ⟨out, []⟩ (n / 4)
  tracedScalarTail f a b c stVec (4 * (n / 4)) (n % 4)

/-- Helper: `tracedVecChunks` preserves the buffer semantics of `runVecChunks` and appends
    `vecChunksIndices chunks` to the write trace. -/
theorem tracedVecChunks_spec {α : Type} (f : α → α → α → α)
    (a b c : Array α) (st : TracedState α) (chunks : Nat) :
    tracedVecChunks f a b c st chunks =
      (runVecChunks f a b c st.buf chunks).map
        (fun buf' => ⟨buf', st.writes ++ vecChunksIndices chunks⟩) := by
  induction chunks with
  | zero => simp [tracedVecChunks, runVecChunks, vecChunksIndices]
  | succ k ih =>
    simp only [tracedVecChunks, runVecChunks, vecChunksIndices, ih]
    cases runVecChunks f a b c st.buf k with
    | none => rfl
    | some buf1 =>
      simp only [Option.map_some, bind, Option.bind]
      cases vecChunkStep f a b c buf1 (4 * k) with
      | none => rfl
      | some buf2 => simp [pure, List.append_assoc]

/-- Helper: `tracedScalarTail` preserves the buffer semantics of `runScalarTail` and appends
    `tailRangeIndices base rem` to the write trace. -/
theorem tracedScalarTail_spec {α : Type} (f : α → α → α → α)
    (a b c : Array α) (st : TracedState α) (base rem : Nat) :
    tracedScalarTail f a b c st base rem =
      (runScalarTail f a b c st.buf base rem).map
        (fun buf' => ⟨buf', st.writes ++ tailRangeIndices base rem⟩) := by
  induction rem with
  | zero => simp [tracedScalarTail, runScalarTail, tailRangeIndices]
  | succ r ih =>
    simp only [tracedScalarTail, runScalarTail, tailRangeIndices, ih]
    cases runScalarTail f a b c st.buf base r with
    | none => rfl
    | some buf1 =>
      simp only [Option.map_some, bind, Option.bind]
      cases scalarStep f a b c buf1 (base + r) with
      | none => rfl
      | some buf2 => simp [pure, List.append_assoc]

/-- Traced Execution Theorem: the AVX2 strip-mined loop writes the exact trace `List.range n`
    (every index `0 ≤ i < n` once, zero overlap, zero OOB) and yields the bit-identical
    scalar buffer! -/
theorem runTracedAvx2Loop_sound {α : Type} (f : α → α → α → α)
    (a b c out : Array α) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    ∃ res,
      runTracedAvx2Loop f a b c out n = some ⟨res, List.range n⟩ ∧
      runScalarLoop f a b c out n = some res := by
  have heq := avx2_stripMined_eq_scalar f a b c out n ha hb hc hout
  rcases runScalarLoop_pointwise f a b c out n ha hb hc hout with ⟨res, _, hsc, _, _⟩
  refine ⟨res, ?_, hsc⟩
  unfold runTracedAvx2Loop
  rw [tracedVecChunks_spec]
  unfold runAvx2StripMinedLoop at heq
  rw [hsc] at heq
  cases hvec : runVecChunks f a b c out (n / 4) with
  | none =>
    simp [hvec, bind, Option.bind] at heq
  | some outVec =>
    simp only [hvec, bind, Option.bind] at heq
    simp only [Option.map_some, bind, Option.bind, List.nil_append]
    rw [tracedScalarTail_spec, heq, Option.map_some]
    have htrace : vecChunksIndices (n / 4) ++ tailRangeIndices (4 * (n / 4)) (n % 4) =
        List.range n := stripMinedIndices_eq_range n
    rw [htrace]


/-! ### Part 6: Concrete Kernel-Checked Edge-Case Witnesses (`n = 0..9`) -/

private def sampleA : Array F64Bits :=
  #[0x3ff0000000000000#64, 0x4000000000000000#64, 0x4008000000000000#64,
    0x4010000000000000#64, 0x4014000000000000#64, 0x4018000000000000#64,
    0x401c000000000000#64, 0x4020000000000000#64, 0x8000000000000000#64]

private def sampleB : Array F64Bits :=
  #[0x0000000000000000#64, 0x8000000000000000#64, 0x7ff8000000000001#64,
    0x7ff8000000000002#64, 0x7ff0000000000000#64, 0xfff0000000000000#64,
    0x0000000000000001#64, 0x3fe0000000000000#64, 0xbfe0000000000000#64]

private def sampleC : Array F64Bits :=
  #[0x1111111111111111#64, 0x2222222222222222#64, 0x3333333333333333#64,
    0x4444444444444444#64, 0x5555555555555555#64, 0x6666666666666666#64,
    0x7777777777777777#64, 0x8888888888888888#64, 0x9999999999999999#64]

private def sampleOut : Array F64Bits :=
  #[0xdeadbeef00000000#64, 0xdeadbeef00000001#64, 0xdeadbeef00000002#64,
    0xdeadbeef00000003#64, 0xdeadbeef00000004#64, 0xdeadbeef00000005#64,
    0xdeadbeef00000006#64, 0xdeadbeef00000007#64, 0xdeadbeef00000008#64]

/-- Executable bit-exact check across all tail remainders (`n = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9`)
    for both separate-output and in-place loops with the non-associative `nonAssocF64Op`. -/
theorem smoke_all_remainders_bit_exact :
    (List.range 10).all (fun n =>
      runAvx2StripMinedLoop nonAssocF64Op sampleA sampleB sampleC sampleOut n ==
        runScalarLoop nonAssocF64Op sampleA sampleB sampleC sampleOut n &&
      runAvx2InPlaceLoop nonAssocF64Op sampleA sampleB sampleC n ==
        runScalarInPlaceLoop nonAssocF64Op sampleA sampleB sampleC n &&
      stripMinedIndices n == List.range n) = true := by
  decide

end ZedVerify.Avx2FourLaneF64Sound

/-! ### Zero-Trust Kernel Axiom Audits (Standard Lean Core Only, Zero `sorryAx`) -/

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_eq_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_eq_range

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_nodup

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_all_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_all_in_bounds

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_count_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.stripMinedIndices_count_eq_one

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.avx2_stripMined_eq_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.avx2_stripMined_eq_scalar

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.avx2_inPlace_eq_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.avx2_inPlace_eq_scalar

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.avx2_four_lane_f64_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.avx2_four_lane_f64_sound

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.avx2_four_lane_f64_inplace_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.avx2_four_lane_f64_inplace_sound

/-- info: 'ZedVerify.Avx2FourLaneF64Sound.runTracedAvx2Loop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2FourLaneF64Sound.runTracedAvx2Loop_sound
