/-
  Wave 39 — Stage 1 Dense 2D-Tensor Bounds-Check Hoisting & Affine Row-Pointer LICM Soundness
  (`w39_lean_dense_tensor_bce_licm_sound`).

  Models dense 2D-tensor nested counted loops (`0 ≤ i < M`, `0 ≤ j < N`) indexing flattened
  row-major storage `a[i * N + j]` as lowered and hoisted by the pure-Zed Stage 1 optimizer:
  - `zed/selfhost/stage1_driver/ir_opt_raw_farr_hoist.zed` (preheader flat-array `data_ptr`/`len`
    hoisting and fail-closed fallback versioning)
  - `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed` (batched loop flat-array hoisting & affine BCE)
  - `zed/selfhost/stage1_driver/ir_opt_iv_nonneg_bce.zed` (counted induction-variable BCE)
  - `zed/selfhost/stage1_driver/lower_bce.zed` (lexical bounds-check elimination)

  Proves:
  1. **Overflow-Free 2D Affine Bounds Soundness**:
     An overflow-free preheader check `0 ≤ M ∧ 0 ≤ N ∧ checkedMulI64 M N = some total ∧ total ≤ a.len`
     implies that for EVERY iteration `(i, j)` with `0 ≤ i < M` and `0 ≤ j < N`:
     - Both intermediate row offset `i * N` and element index `i * N + j` fit strictly inside
       signed 64-bit bounds `[I64_MIN, I64_MAX]` (zero two's-complement wraparound).
     - `0 ≤ i * N + j < a.len` (strictly in-bounds, zero `#outOfBounds` traps possible).
     - Distinct `(i, j)` coordinates map injectively to distinct flat indices (zero intra-tensor aliasing).
  2. **Affine Row-Pointer LICM & Strength Reduction Exactness**:
     Hoisting `data_ptr` and `len` into the preheader and hoisting the row base pointer
     `row_ptr(i) = data_ptr + (i * N) * 8` into the outer loop (or strength-reducing it via
     `row_ptr(i + 1) = row_ptr(i) + N * 8`) yields the exact byte address
     `data_ptr + (i * N + j) * 8` and satisfies strict memory safety at every inner iteration.
  3. **Full 2D Nested-Loop Semantic Preservation**:
     - For read-only / accumulating 2D tensor loops over immutable-length flat arrays, the
       preheader-guarded hoisted program produces the exact same `(accumulator, memory)` state as
       the unoptimized per-iteration bounds-checked baseline (routing failing guards to the
       fallback loop).
     - For in-place 2D tensor element writes (`a[i * N + j] := upd i j a[i * N + j]`) over
       immutable-length flat arrays, hoisting `data_ptr`/`len` and `row_ptr` preserves exact
       final heap contents and memory safety.
  4. **Executable / Constructive Negative-Control Counterexamples**:
     - Signed 64-bit multiplication wraparound to `0` (`M = 2^32, N = 2^32, len = 16`).
     - Signed 64-bit multiplication wraparound to negative (`M = 3037000500, N = 3037000500, len = 0`).
     - Omitted non-negativity guard (`M = -4, N = 4, len = 0`).
     - Mutated array length (shrink during row `0` causes `#outOfBounds` in baseline vs. memory
       fault in hoisted BCE).
     - Mutated `data_ptr` (reallocation during loop causes stale-pointer fault in hoisted LICM).
     - Omitted flat-storage (`trie == NULL`) guard.
     - Off-by-one preheader bound (`M * N = 12 > len = 11` faults at final cell `(2, 3)`).

  Standalone zero-trust Lean 4.36.0 proof: zero imports, zero `axiom`, zero `sorry`, zero `admit`,
  zero `unsafe`, zero `implemented_by`.
-/

namespace ZedVerify.Stage1DenseTensorBceLicmSound

/-! ============================================================================
    PART 1: SIGNED 64-BIT ARITHMETIC & OVERFLOW-FREE MULTIPLICATION MODEL
    ============================================================================ -/

/-- Element width in bytes for 64-bit flat-array elements (`i64` / `f64`). -/
def ELEM_BYTES : Nat := 8

/-- Signed 64-bit maximum (`2^63 - 1 = 9223372036854775807`). -/
def I64_MAX : Int := 9223372036854775807

/-- Signed 64-bit minimum (`-2^63 = -9223372036854775808`). -/
def I64_MIN : Int := -9223372036854775808

/-- Signed 64-bit wrap modulus (`2^64`). -/
def I64_MOD : Int := 18446744073709551616

/-- Predicate: mathematical integer `x` fits in signed 64-bit two's-complement range. -/
def InI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Two's-complement 64-bit signed wrapping (`(x + 2^63) mod 2^64 - 2^63`). -/
def wrapI64 (x : Int) : Int :=
  ((x - I64_MIN) % I64_MOD) + I64_MIN

/-- Theorem: any integer in `[I64_MIN, I64_MAX]` is fixed by `wrapI64`. -/
theorem wrapI64_eq_self {x : Int} (hx : InI64 x) : wrapI64 x = x := by
  unfold wrapI64 InI64 I64_MIN I64_MAX I64_MOD at *
  omega

/-- Overflow-checked non-negative 64-bit multiplication (`M * N` in `[0, I64_MAX]`).
    Models the preheader overflow-safe product check (`mul_overflow` / `imul` + `jo` guard). -/
def checkedMulI64 (M N : Int) : Option Int :=
  if 0 ≤ M ∧ 0 ≤ N ∧ M * N ≤ I64_MAX then
    some (M * N)
  else
    none

/-- Soundness of `checkedMulI64`: returning `some total` certifies non-negativity,
    exact product equality, and absence of 64-bit signed wraparound. -/
theorem checkedMulI64_sound {M N total : Int}
    (h : checkedMulI64 M N = some total) :
    0 ≤ M ∧ 0 ≤ N ∧ total = M * N ∧ InI64 total ∧ wrapI64 (M * N) = M * N := by
  unfold checkedMulI64 at h
  split at h
  · rename_i hcond
    injection h with hEq
    subst hEq
    have hmul_nonneg : 0 ≤ M * N := Int.mul_nonneg hcond.1 hcond.2.1
    have hle_max : M * N ≤ I64_MAX := hcond.2.2
    have hin : InI64 (M * N) := by
      unfold InI64 I64_MIN I64_MAX at *
      omega
    exact ⟨hcond.1, hcond.2.1, rfl, hin, wrapI64_eq_self hin⟩
  · contradiction

/-- Completeness of `checkedMulI64`: non-negative inputs whose exact product is `≤ I64_MAX`
    always succeed with `some (M * N)`. -/
theorem checkedMulI64_complete {M N : Int}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMax : M * N ≤ I64_MAX) :
    checkedMulI64 M N = some (M * N) := by
  unfold checkedMulI64
  simp [hM, hN, hMax]

/-! ============================================================================
    PART 2: 2D AFFINE INDEXING BOUNDS, INJECTIVITY & OVERFLOW-FREEDOM
    ============================================================================ -/

/-- Natural-number 2D affine index strictly below `M * N`. -/
theorem affine2D_nat_lt {M N i j : Nat} (hi : i < M) (hj : j < N) :
    i * N + j < M * N := by
  have h1 : i + 1 ≤ M := hi
  have h2 : (i + 1) * N ≤ M * N := Nat.mul_le_mul_right N h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Natural-number 2D affine index strictly below `len` whenever `M * N ≤ len`. -/
theorem affine2D_nat_in_bounds {M N len i j : Nat}
    (hpre : M * N ≤ len) (hi : i < M) (hj : j < N) :
    i * N + j < len :=
  Nat.lt_of_lt_of_le (affine2D_nat_lt hi hj) hpre

/-- Row end bound: for every valid row `i < M`, the entire row slice `[i * N, i * N + N)`
    lies within `[0, M * N) ⊆ [0, len)`. -/
theorem affine2D_nat_row_end_le {M N len i : Nat}
    (hpre : M * N ≤ len) (hi : i < M) :
    i * N + N ≤ len := by
  have h1 : (i + 1) * N ≤ M * N := Nat.mul_le_mul_right N hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Bijective / non-aliasing property of row-major 2D indexing: distinct valid `(i, j)`
    coordinates never collide on the same flat index. -/
theorem affine2D_nat_injective {N i₁ j₁ i₂ j₂ : Nat}
    (hj₁ : j₁ < N) (hj₂ : j₂ < N)
    (heq : i₁ * N + j₁ = i₂ * N + j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hlt : ¬ i₁ < i₂ := by
    intro h
    have hstep : (i₁ + 1) * N ≤ i₂ * N := Nat.mul_le_mul_right N h
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  have hgt : ¬ i₂ < i₁ := by
    intro h
    have hstep : (i₂ + 1) * N ≤ i₁ * N := Nat.mul_le_mul_right N h
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  have hi : i₁ = i₂ := by omega
  subst hi
  exact ⟨rfl, by omega⟩

/-- Signed-integer 2D affine bounds: `0 ≤ i < M` and `0 ≤ j < N` imply `0 ≤ i * N + j < M * N`. -/
theorem affine2D_int_bounds {M N i j : Int}
    (hi0 : 0 ≤ i) (hiM : i < M) (hj0 : 0 ≤ j) (hjN : j < N) :
    0 ≤ i * N + j ∧ i * N + j < M * N := by
  have hN0 : 0 ≤ N := by omega
  have hprod0 : 0 ≤ i * N := Int.mul_nonneg hi0 hN0
  have hdiff_nonneg : 0 ≤ M - (i + 1) := by omega
  have hmul_nonneg : 0 ≤ (M - (i + 1)) * N := Int.mul_nonneg hdiff_nonneg hN0
  have hexpand : (M - (i + 1)) * N = M * N - (i * N + N) := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul]
  omega

/-- Signed-integer 2D affine index is strictly in `[0, len)` whenever `M * N ≤ len`. -/
theorem affine2D_int_in_bounds {M N i j : Int} {len : Nat}
    (hpre : M * N ≤ (len : Int))
    (hi0 : 0 ≤ i) (hiM : i < M) (hj0 : 0 ≤ j) (hjN : j < N) :
    0 ≤ i * N + j ∧ i * N + j < (len : Int) := by
  have hb := affine2D_int_bounds hi0 hiM hj0 hjN
  exact ⟨hb.1, Int.lt_of_lt_of_le hb.2 hpre⟩

/-- Signed 64-bit overflow-freedom for EVERY intermediate arithmetic operation in `i * N + j`
    under the overflow-checked preheader guard `checkedMulI64 M N = some total`. -/
theorem affine2D_i64_no_overflow {M N total i j : Int} {len : Nat}
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (len : Int))
    (hi0 : 0 ≤ i) (hiM : i < M) (hj0 : 0 ≤ j) (hjN : j < N) :
    InI64 (i * N) ∧
    InI64 (i * N + j) ∧
    wrapI64 (i * N) = i * N ∧
    wrapI64 (wrapI64 (i * N) + j) = i * N + j ∧
    0 ≤ i * N + j ∧
    i * N + j < (len : Int) := by
  have hs := checkedMulI64_sound hchk
  have htotal : total = M * N := hs.2.2.1
  have hmax : M * N ≤ I64_MAX := by
    rw [← htotal]
    exact hs.2.2.2.1.2
  have hb := affine2D_int_bounds hi0 hiM hj0 hjN
  have hN0 : 0 ≤ N := hs.2.1
  have hiN0 : 0 ≤ i * N := Int.mul_nonneg hi0 hN0
  have hin_row : InI64 (i * N) := by
    unfold InI64 I64_MIN I64_MAX at *
    omega
  have hin_idx : InI64 (i * N + j) := by
    unfold InI64 I64_MIN I64_MAX at *
    omega
  have hwrap_row : wrapI64 (i * N) = i * N := wrapI64_eq_self hin_row
  have hwrap_idx : wrapI64 (wrapI64 (i * N) + j) = i * N + j := by
    rw [hwrap_row]
    exact wrapI64_eq_self hin_idx
  have hpre_len : M * N ≤ (len : Int) := by
    rw [← htotal]
    exact hlen
  have hbound := affine2D_int_in_bounds hpre_len hi0 hiM hj0 hjN
  exact ⟨hin_row, hin_idx, hwrap_row, hwrap_idx, hbound.1, hbound.2⟩

/-- Exact conversion between signed `Int` 2D index and `Nat` 2D index for non-negative
    coordinates `i, j, N`. -/
theorem affine2D_toNat_eq {i j N : Nat} :
    ((i : Int) * (N : Int) + (j : Int)).toNat = i * N + j := by
  have h1 : (i : Int) * (N : Int) + (j : Int) = ((i * N + j : Nat) : Int) := by
    rfl
  rw [h1]
  rfl

/-! ============================================================================
    PART 3: FLAT-ARRAY HEADER, AFFINE ROW-POINTER & MEMORY-SAFETY MODEL
    ============================================================================ -/

/-- Runtime flat-array header matching Zed's `s1_arr` / `s1_farr` layout
    (`ir_opt_raw_farr_hoist.zed`: `data_ptr` at offset +16, `len`, `trie == NULL` flat flag). -/
structure ArrHeader where
  dataPtr : Nat
  len : Nat
  isFlat : Bool
  deriving DecidableEq, Repr

/-- Machine memory state: array header + byte-addressed flat heap memory. -/
structure MemState where
  hdr : ArrHeader
  heap : Nat → Int

/-- Result of an array element access:
    - `ok v`: valid in-bounds value `v`
    - `trapOob`: safe language-level `#outOfBounds` / fallback trap
    - `faultMem`: unsafe out-of-bounds or stale-pointer raw memory fault -/
inductive AccessResult where
  | ok (v : Int)
  | trapOob
  | faultMem
  deriving DecidableEq, Repr

/-- Exact element byte address for flat index `k` from base pointer `base`. -/
def elemAddr (base : Nat) (k : Nat) : Nat :=
  base + k * ELEM_BYTES

/-- Affine outer-loop row base pointer: `data_ptr + (i * N) * ELEM_BYTES`. -/
def rowBasePtr (base : Nat) (i N : Nat) : Nat :=
  base + (i * N) * ELEM_BYTES

/-- Exact algebraic identity linking hoisted row base pointer + column offset to flat element
    address: `rowBasePtr base i N + j * 8 = elemAddr base (i * N + j)`. -/
theorem row_ptr_affine_identity (base i j N : Nat) :
    rowBasePtr base i N + j * ELEM_BYTES = elemAddr base (i * N + j) := by
  unfold rowBasePtr elemAddr
  rw [Nat.add_mul, Nat.add_assoc]

/-- Strength-reduction recurrence for outer-loop row pointer:
    `rowBasePtr base (i + 1) N = rowBasePtr base i N + N * ELEM_BYTES`. -/
theorem row_ptr_step_recurrence (base i N : Nat) :
    rowBasePtr base (i + 1) N = rowBasePtr base i N + N * ELEM_BYTES := by
  unfold rowBasePtr
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_assoc]

/-- Iterative row-pointer step function starting from `base` and adding `N * ELEM_BYTES`
    per outer iteration `i`. -/
def iterRowPtr (base N : Nat) : Nat → Nat
  | 0 => base
  | i + 1 => iterRowPtr base N i + N * ELEM_BYTES

/-- Master strength-reduction theorem: incremental `row_ptr += N * 8` matches
    `rowBasePtr base i N` at every outer iteration `i`. -/
theorem master_row_ptr_strength_reduction_exact (base N i : Nat) :
    iterRowPtr base N i = rowBasePtr base i N := by
  induction i with
  | zero =>
      unfold iterRowPtr rowBasePtr
      simp
  | succ k ih =>
      unfold iterRowPtr
      rw [ih, ← row_ptr_step_recurrence]

/-- Memory-safety predicate for a raw pointer dereference at byte address `addr` in state `s`:
    the array must be flat (`isFlat = true`) and `addr` must point to a live element `k < s.hdr.len`
    inside the array's current backing buffer `[s.hdr.dataPtr, s.hdr.dataPtr + s.hdr.len * 8)`. -/
def AddrInBounds (s : MemState) (addr : Nat) : Prop :=
  s.hdr.isFlat = true ∧ ∃ k : Nat, k < s.hdr.len ∧ addr = elemAddr s.hdr.dataPtr k

/-- Decidable check for `AddrInBounds` (enables executable counterexamples). -/
def addrInBoundsBool (s : MemState) (addr : Nat) : Bool :=
  s.hdr.isFlat &&
  decide (s.hdr.dataPtr ≤ addr) &&
  decide ((addr - s.hdr.dataPtr) % ELEM_BYTES = 0) &&
  decide ((addr - s.hdr.dataPtr) / ELEM_BYTES < s.hdr.len)

/-- Equivalence between `addrInBoundsBool` and `AddrInBounds`. -/
theorem addrInBoundsBool_eq_true_iff (s : MemState) (addr : Nat) :
    addrInBoundsBool s addr = true ↔ AddrInBounds s addr := by
  unfold addrInBoundsBool AddrInBounds elemAddr ELEM_BYTES
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hflat, hge⟩, hmod⟩, hlt⟩
    refine ⟨hflat, (addr - s.hdr.dataPtr) / 8, hlt, ?_⟩
    omega
  · intro h
    rcases h with ⟨hflat, k, hk, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hflat, by omega⟩, ?_⟩, ?_⟩
    · have hsub : s.hdr.dataPtr + k * 8 - s.hdr.dataPtr = k * 8 := by omega
      rw [hsub]
      omega
    · have hsub : s.hdr.dataPtr + k * 8 - s.hdr.dataPtr = k * 8 := by omega
      rw [hsub]
      omega

/-- Baseline per-iteration checked 2D read: computes 64-bit wrapping index
    `idx = wrapI64 (wrapI64 (i * N) + j)`, dynamically reloads `s.hdr.isFlat`, `s.hdr.len`,
    and `s.hdr.dataPtr`, and traps with `.trapOob` if non-flat or out of bounds. -/
def checkedRead2D (s : MemState) (i j N : Int) : AccessResult :=
  let idx := wrapI64 (wrapI64 (i * N) + j)
  if s.hdr.isFlat && decide (0 ≤ idx) && decide (idx < (s.hdr.len : Int)) then
    .ok (s.heap (elemAddr s.hdr.dataPtr idx.toNat))
  else
    .trapOob

/-- Hoisted unchecked 2D read using preheader-hoisted `hoistedPtr` and outer-loop-hoisted
    `rowPtr`, evaluated under the hardware memory-safety oracle `addrInBoundsBool`:
    returns `.ok` iff the raw dereference is genuinely memory-safe in the current state `s`,
    otherwise `.faultMem` (modeling UB / segfault / stale-pointer read). -/
def hoistedRead2DSafe (s : MemState) (rowPtr : Nat) (j : Nat) : AccessResult :=
  let addr := rowPtr + j * ELEM_BYTES
  if addrInBoundsBool s addr then
    .ok (s.heap addr)
  else
    .faultMem

/-- In-place heap store at byte address `addr`, leaving `s.hdr` completely unchanged. -/
def writeHeapAt (s : MemState) (addr : Nat) (v : Int) : MemState :=
  { hdr := s.hdr, heap := fun a => if a == addr then v else s.heap a }

/-- `writeHeapAt` preserves `hdr` identically. -/
theorem writeHeapAt_hdr (s : MemState) (addr : Nat) (v : Int) :
    (writeHeapAt s addr v).hdr = s.hdr := rfl

/-- Checked 2D in-place write: dynamically validates flat header + bounds, then updates heap. -/
def checkedWrite2D (s : MemState) (i j N v : Int) : Option MemState :=
  let idx := wrapI64 (wrapI64 (i * N) + j)
  if s.hdr.isFlat && decide (0 ≤ idx) && decide (idx < (s.hdr.len : Int)) then
    some (writeHeapAt s (elemAddr s.hdr.dataPtr idx.toNat) v)
  else
    none

/-- Hoisted unchecked 2D in-place write under the memory-safety oracle:
    returns `some (writeHeapAt s addr v)` if `addrInBoundsBool s addr`, else `none` (fault). -/
def hoistedWrite2DSafe (s : MemState) (rowPtr : Nat) (j : Nat) (v : Int) : Option MemState :=
  let addr := rowPtr + j * ELEM_BYTES
  if addrInBoundsBool s addr then
    some (writeHeapAt s addr v)
  else
    none

/-- Helper: non-negative `Int` strictly below `(len : Int)` converts via `toNat` to `< len`. -/
private theorem toNat_lt_of_lt_natCast {x : Int} {len : Nat}
    (hx0 : 0 ≤ x) (hxLt : x < (len : Int)) : x.toNat < len := by
  omega

/-- Single-access soundness theorem: whenever the overflow-free preheader check holds and
    `s.hdr` matches the hoisted header (`dataPtr`, `len`, `isFlat = true`), hoisted unchecked
    reading via `rowBasePtr` returns the EXACT same `.ok` value as `checkedRead2D` with zero
    traps and zero memory faults. -/
theorem hoistedRead2DSafe_eq_checkedRead2D
    {s : MemState} {M N total : Int} {i j : Nat}
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (s.hdr.len : Int))
    (hflat : s.hdr.isFlat = true)
    (hiM : (i : Int) < M)
    (hjN : (j : Int) < N) :
    hoistedRead2DSafe s (rowBasePtr s.hdr.dataPtr i N.toNat) j =
      checkedRead2D s (i : Int) (j : Int) N ∧
    AddrInBounds s (rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES) := by
  have hs := checkedMulI64_sound hchk
  have hN0 : 0 ≤ N := hs.2.1
  have hN_eq : (N.toNat : Int) = N := Int.toNat_of_nonneg hN0
  have hno := affine2D_i64_no_overflow hchk hlen (Int.natCast_nonneg i) hiM (Int.natCast_nonneg j) hjN
  rcases hno with ⟨_, _, _, hwrap, hidx0, hidxLt⟩
  have hidx_nat : ((i : Int) * N + (j : Int)).toNat = i * N.toNat + j := by
    rw [← hN_eq]
    exact affine2D_toNat_eq
  have hk_lt : i * N.toNat + j < s.hdr.len := by
    rw [← hidx_nat]
    exact toNat_lt_of_lt_natCast hidx0 hidxLt
  have haddr_eq :
      rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES =
      elemAddr s.hdr.dataPtr (i * N.toNat + j) :=
    row_ptr_affine_identity s.hdr.dataPtr i j N.toNat
  have hinb : AddrInBounds s (rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES) :=
    ⟨hflat, i * N.toNat + j, hk_lt, haddr_eq⟩
  have hbool : addrInBoundsBool s (rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES) = true :=
    (addrInBoundsBool_eq_true_iff s _).2 hinb
  refine ⟨?_, hinb⟩
  unfold hoistedRead2DSafe checkedRead2D
  simp only [hbool, ↓reduceIte]
  simp only [hwrap, hflat, hidx0, hidxLt, decide_true, Bool.and_self, ↓reduceIte, hidx_nat, haddr_eq]

/-- Single-access write soundness theorem: under the same overflow-free preheader check and
    flat header invariant, `hoistedWrite2DSafe` produces the exact same updated `MemState` as
    `checkedWrite2D`. -/
theorem hoistedWrite2DSafe_eq_checkedWrite2D
    {s : MemState} {M N total : Int} {i j : Nat} {v : Int}
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (s.hdr.len : Int))
    (hflat : s.hdr.isFlat = true)
    (hiM : (i : Int) < M)
    (hjN : (j : Int) < N) :
    hoistedWrite2DSafe s (rowBasePtr s.hdr.dataPtr i N.toNat) j v =
      checkedWrite2D s (i : Int) (j : Int) N v := by
  have hs := checkedMulI64_sound hchk
  have hN0 : 0 ≤ N := hs.2.1
  have hN_eq : (N.toNat : Int) = N := Int.toNat_of_nonneg hN0
  have hno := affine2D_i64_no_overflow hchk hlen (Int.natCast_nonneg i) hiM (Int.natCast_nonneg j) hjN
  rcases hno with ⟨_, _, _, hwrap, hidx0, hidxLt⟩
  have hidx_nat : ((i : Int) * N + (j : Int)).toNat = i * N.toNat + j := by
    rw [← hN_eq]
    exact affine2D_toNat_eq
  have hk_lt : i * N.toNat + j < s.hdr.len := by
    rw [← hidx_nat]
    exact toNat_lt_of_lt_natCast hidx0 hidxLt
  have haddr_eq :
      rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES =
      elemAddr s.hdr.dataPtr (i * N.toNat + j) :=
    row_ptr_affine_identity s.hdr.dataPtr i j N.toNat
  have hinb : AddrInBounds s (rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES) :=
    ⟨hflat, i * N.toNat + j, hk_lt, haddr_eq⟩
  have hbool : addrInBoundsBool s (rowBasePtr s.hdr.dataPtr i N.toNat + j * ELEM_BYTES) = true :=
    (addrInBoundsBool_eq_true_iff s _).2 hinb
  unfold hoistedWrite2DSafe checkedWrite2D
  simp only [hbool, ↓reduceIte]
  simp only [hwrap, hflat, hidx0, hidxLt, decide_true, Bool.and_self, ↓reduceIte, hidx_nat, haddr_eq]

/-! ============================================================================
    PART 4: FULL 2D NESTED COUNTED LOOP SEMANTICS (BASELINE VS. HOISTED LICM)
    ============================================================================ -/

/-- Outcome of executing a 2D nested counted loop. -/
inductive LoopOutcome where
  | done (acc : Int) (st : MemState)
  | trappedOob
  | faultedMem

/-- Status query: did the loop suffer an unsafe memory fault? -/
def LoopOutcome.isFault : LoopOutcome → Bool
  | .faultedMem => true
  | _ => false

/-- Status query: did the loop take a safe `#outOfBounds` trap? -/
def LoopOutcome.isTrap : LoopOutcome → Bool
  | .trappedOob => true
  | _ => false

/-- Preheader guard emitted by dense 2D-tensor BCE + LICM pass:
    checks `checkedMulI64 M N = some total`, `total ≤ a.len`, and `a.isFlat = true`. -/
def preheaderGuard (M N : Int) (hdr : ArrHeader) : Bool :=
  match checkedMulI64 M N with
  | some total => hdr.isFlat && decide (total ≤ (hdr.len : Int))
  | none => false

/-- Characterization of `preheaderGuard = true`. -/
theorem preheaderGuard_eq_true_iff (M N : Int) (hdr : ArrHeader) :
    preheaderGuard M N hdr = true ↔
      ∃ total, checkedMulI64 M N = some total ∧
        hdr.isFlat = true ∧ total ≤ (hdr.len : Int) := by
  unfold preheaderGuard
  cases h : checkedMulI64 M N with
  | none =>
      simp
  | some total =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hflat, hle⟩
        exact ⟨total, rfl, hflat, hle⟩
      · intro ⟨t, ht, hflat, hle⟩
        injection ht with hEq
        subst hEq
        exact ⟨hflat, hle⟩

/-- Loop body hook for a general 2D read-and-step loop:
    given `(i, j, acc, elemVal, mem)`, returns the updated `(acc', mem')`.
    (Can model pure reductions, disjoint output writes, or buggy length-mutating bodies.) -/
abbrev ReadBodyFn := Nat → Nat → Int → Int → MemState → Int × MemState

/-- Predicate: `body` never mutates the array header (`dataPtr`, `len`, `isFlat`).
    Models immutable-length flat arrays in Zed's zero-aliasing / read-only loop analysis. -/
def HeaderImmutable (body : ReadBodyFn) : Prop :=
  ∀ i j acc v s, (body i j acc v s).2.hdr = s.hdr

/-- Baseline inner loop `j = jCur, jCur + 1, ..., jCur + rem - 1` with per-iteration checked
    2D indexing `checkedRead2D`. -/
def execInnerBaseline (body : ReadBodyFn) (N : Int) (i : Nat) :
    Nat → Nat → Int → MemState → LoopOutcome
  | 0, _, acc, s => .done acc s
  | rem + 1, j, acc, s =>
      match checkedRead2D s (i : Int) (j : Int) N with
      | .ok v =>
          let (acc', s') := body i j acc v s
          execInnerBaseline body N i rem (j + 1) acc' s'
      | .trapOob => .trappedOob
      | .faultMem => .faultedMem

/-- Baseline outer loop `i = iCur, iCur + 1, ..., iCur + rem - 1`. -/
def execOuterBaseline (body : ReadBodyFn) (N : Int) (nCount : Nat) :
    Nat → Nat → Int → MemState → LoopOutcome
  | 0, _, acc, s => .done acc s
  | rem + 1, i, acc, s =>
      match execInnerBaseline body N i nCount 0 acc s with
      | .done acc' s' => execOuterBaseline body N nCount rem (i + 1) acc' s'
      | .trappedOob => .trappedOob
      | .faultedMem => .faultedMem

/-- Full baseline 2D nested counted loop `0 ≤ i < M`, `0 ≤ j < N`.
    If `M ≤ 0` or `N ≤ 0`, the counted loop executes 0 iterations (returns `.done acc s`). -/
def execProgramBaseline (body : ReadBodyFn) (M N : Int) (acc : Int) (s : MemState) : LoopOutcome :=
  if M ≤ 0 ∨ N ≤ 0 then
    .done acc s
  else
    execOuterBaseline body N N.toNat M.toNat 0 acc s

/-- Hoisted inner loop using the outer-loop-hoisted `rowPtr` and zero per-iteration bounds checks
    (evaluated under the memory-safety oracle `hoistedRead2DSafe`). -/
def execInnerHoisted (body : ReadBodyFn) (rowPtr : Nat) (i : Nat) :
    Nat → Nat → Int → MemState → LoopOutcome
  | 0, _, acc, s => .done acc s
  | rem + 1, j, acc, s =>
      match hoistedRead2DSafe s rowPtr j with
      | .ok v =>
          let (acc', s') := body i j acc v s
          execInnerHoisted body rowPtr i rem (j + 1) acc' s'
      | .trapOob => .trappedOob
      | .faultMem => .faultedMem

/-- Hoisted outer loop stepping `rowPtr` by `N * ELEM_BYTES` on each outer iteration
    (affine row-pointer LICM + strength reduction). -/
def execOuterHoisted (body : ReadBodyFn) (nCount : Nat) :
    Nat → Nat → Nat → Int → MemState → LoopOutcome
  | 0, _, _, acc, s => .done acc s
  | rem + 1, i, rowPtr, acc, s =>
      match execInnerHoisted body rowPtr i nCount 0 acc s with
      | .done acc' s' =>
          execOuterHoisted body nCount rem (i + 1) (rowPtr + nCount * ELEM_BYTES) acc' s'
      | .trappedOob => .trappedOob
      | .faultedMem => .faultedMem

/-- Full transformed 2D nested counted loop with preheader guard (`preheaderGuard`):
    - When `preheaderGuard M N s.hdr = true`, hoists `dataPtr := s.hdr.dataPtr`, runs the
      unchecked affine row-pointer fast loop (`execOuterHoisted`).
    - Otherwise, routes fail-closed to `execProgramBaseline`. -/
def execProgramHoisted (body : ReadBodyFn) (M N : Int) (acc : Int) (s : MemState) : LoopOutcome :=
  if M ≤ 0 ∨ N ≤ 0 then
    .done acc s
  else if preheaderGuard M N s.hdr then
    execOuterHoisted body N.toNat M.toNat 0 s.hdr.dataPtr acc s
  else
    execProgramBaseline body M N acc s

/-- Inner-loop lockstep preservation lemma under `HeaderImmutable` and the overflow-free
    preheader guard. -/
theorem execInnerHoisted_eq_baseline
    {body : ReadBodyFn} {M N total : Int} {hdr0 : ArrHeader} {i : Nat}
    (himm : HeaderImmutable body)
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (hdr0.len : Int))
    (hflat : hdr0.isFlat = true)
    (hiM : (i : Int) < M) :
    ∀ (rem j : Nat) (acc : Int) (s : MemState),
      s.hdr = hdr0 →
      ((j + rem : Nat) : Int) ≤ N →
      execInnerHoisted body (rowBasePtr hdr0.dataPtr i N.toNat) i rem j acc s =
        execInnerBaseline body N i rem j acc s ∧
      (∀ acc' s',
        execInnerBaseline body N i rem j acc s = .done acc' s' →
        s'.hdr = hdr0) ∧
      (execInnerHoisted body (rowBasePtr hdr0.dataPtr i N.toNat) i rem j acc s).isFault = false ∧
      (execInnerHoisted body (rowBasePtr hdr0.dataPtr i N.toNat) i rem j acc s).isTrap = false := by
  intro rem
  induction rem with
  | zero =>
      intro j acc s hs _
      refine ⟨rfl, ?_, rfl, rfl⟩
      intro acc' s' hdone
      unfold execInnerBaseline at hdone
      injection hdone with _ hsEq
      subst hsEq
      exact hs
  | succ r ih =>
      intro j acc s hs hbound
      have hjN : (j : Int) < N := by omega
      have hread := hoistedRead2DSafe_eq_checkedRead2D hchk (by rw [hs]; exact hlen)
        (by rw [hs]; exact hflat) hiM hjN
      have hread_eq :
          hoistedRead2DSafe s (rowBasePtr hdr0.dataPtr i N.toNat) j =
          checkedRead2D s (i : Int) (j : Int) N := by
        rw [← hs]
        exact hread.1
      have haddr_ok :
          addrInBoundsBool s (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES) = true := by
        rw [← hs]
        exact (addrInBoundsBool_eq_true_iff s _).2 hread.2
      have hhoist_val :
          hoistedRead2DSafe s (rowBasePtr hdr0.dataPtr i N.toNat) j =
          .ok (s.heap (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES)) := by
        unfold hoistedRead2DSafe
        simp [haddr_ok]
      have hchk_val :
          checkedRead2D s (i : Int) (j : Int) N =
          .ok (s.heap (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES)) := by
        rw [← hread_eq, hhoist_val]
      let v := s.heap (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES)
      let res := body i j acc v s
      have hres_hdr : res.2.hdr = hdr0 := by
        have h1 := himm i j acc v s
        rw [hs] at h1
        exact h1
      have hnext_bound : (((j + 1) + r : Nat) : Int) ≤ N := by omega
      have hih := ih (j + 1) res.1 res.2 hres_hdr hnext_bound
      unfold execInnerHoisted execInnerBaseline
      simp only [hhoist_val, hchk_val]
      exact hih

/-- Outer-loop lockstep preservation lemma under `HeaderImmutable` and the overflow-free
    preheader guard. -/
theorem execOuterHoisted_eq_baseline
    {body : ReadBodyFn} {M N total : Int} {hdr0 : ArrHeader}
    (himm : HeaderImmutable body)
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (hdr0.len : Int))
    (hflat : hdr0.isFlat = true) :
    ∀ (rem i : Nat) (acc : Int) (s : MemState),
      s.hdr = hdr0 →
      ((i + rem : Nat) : Int) ≤ M →
      execOuterHoisted body N.toNat rem i (rowBasePtr hdr0.dataPtr i N.toNat) acc s =
        execOuterBaseline body N N.toNat rem i acc s ∧
      (execOuterHoisted body N.toNat rem i (rowBasePtr hdr0.dataPtr i N.toNat) acc s).isFault = false ∧
      (execOuterHoisted body N.toNat rem i (rowBasePtr hdr0.dataPtr i N.toNat) acc s).isTrap = false := by
  intro rem
  induction rem with
  | zero =>
      intro i acc s _ _
      exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
      intro i acc s hs hbound
      have hs_chk := checkedMulI64_sound hchk
      have hN0 : 0 ≤ N := hs_chk.2.1
      have hiM : (i : Int) < M := by omega
      have hN_bound : ((0 + N.toNat : Nat) : Int) ≤ N := by omega
      have hinner := execInnerHoisted_eq_baseline himm hchk hlen hflat hiM N.toNat 0 acc s hs hN_bound
      rcases hinner with ⟨heq_in, hhdr_in, hnf_in, hnt_in⟩
      unfold execOuterHoisted execOuterBaseline
      rw [heq_in]
      cases hbase : execInnerBaseline body N i N.toNat 0 acc s with
      | done acc' s' =>
          have hs'_hdr : s'.hdr = hdr0 := hhdr_in acc' s' hbase
          have hstep : rowBasePtr hdr0.dataPtr i N.toNat + N.toNat * ELEM_BYTES =
              rowBasePtr hdr0.dataPtr (i + 1) N.toNat :=
            (row_ptr_step_recurrence hdr0.dataPtr i N.toNat).symm
          rw [hstep]
          exact ih (i + 1) acc' s' hs'_hdr (by omega)
      | trappedOob =>
          rw [heq_in, hbase] at hnt_in
          simp [LoopOutcome.isTrap] at hnt_in
      | faultedMem =>
          rw [heq_in, hbase] at hnf_in
          simp [LoopOutcome.isFault] at hnf_in

/-! ============================================================================
    PART 5: IN-PLACE 2D DENSE TENSOR WRITE LOOP SEMANTICS & PRESERVATION
    ============================================================================ -/

/-- Pure element update function for an in-place 2D dense tensor pass:
    computes new element value `a'[i, j] = upd i j oldVal`. -/
abbrev InPlaceUpdateFn := Nat → Nat → Int → Int

/-- Baseline in-place 2D inner loop (checked read + checked write at `i * N + j`). -/
def execInPlaceInnerBaseline (upd : InPlaceUpdateFn) (N : Int) (i : Nat) :
    Nat → Nat → MemState → Option MemState
  | 0, _, s => some s
  | rem + 1, j, s =>
      match checkedRead2D s (i : Int) (j : Int) N with
      | .ok oldV =>
          match checkedWrite2D s (i : Int) (j : Int) N (upd i j oldV) with
          | some s' => execInPlaceInnerBaseline upd N i rem (j + 1) s'
          | none => none
      | _ => none

/-- Baseline in-place 2D outer loop. -/
def execInPlaceOuterBaseline (upd : InPlaceUpdateFn) (N : Int) (nCount : Nat) :
    Nat → Nat → MemState → Option MemState
  | 0, _, s => some s
  | rem + 1, i, s =>
      match execInPlaceInnerBaseline upd N i nCount 0 s with
      | some s' => execInPlaceOuterBaseline upd N nCount rem (i + 1) s'
      | none => none

/-- Full baseline in-place 2D dense tensor loop. -/
def execInPlaceBaseline (upd : InPlaceUpdateFn) (M N : Int) (s : MemState) : Option MemState :=
  if M ≤ 0 ∨ N ≤ 0 then
    some s
  else
    execInPlaceOuterBaseline upd N N.toNat M.toNat 0 s

/-- Hoisted in-place 2D inner loop using `rowPtr` for both load and store. -/
def execInPlaceInnerHoisted (upd : InPlaceUpdateFn) (rowPtr : Nat) (i : Nat) :
    Nat → Nat → MemState → Option MemState
  | 0, _, s => some s
  | rem + 1, j, s =>
      match hoistedRead2DSafe s rowPtr j with
      | .ok oldV =>
          match hoistedWrite2DSafe s rowPtr j (upd i j oldV) with
          | some s' => execInPlaceInnerHoisted upd rowPtr i rem (j + 1) s'
          | none => none
      | _ => none

/-- Hoisted in-place 2D outer loop stepping `rowPtr` by `N * ELEM_BYTES`. -/
def execInPlaceOuterHoisted (upd : InPlaceUpdateFn) (nCount : Nat) :
    Nat → Nat → Nat → MemState → Option MemState
  | 0, _, _, s => some s
  | rem + 1, i, rowPtr, s =>
      match execInPlaceInnerHoisted upd rowPtr i nCount 0 s with
      | some s' =>
          execInPlaceOuterHoisted upd nCount rem (i + 1) (rowPtr + nCount * ELEM_BYTES) s'
      | none => none

/-- Full hoisted in-place 2D dense tensor loop with fail-closed preheader guard. -/
def execInPlaceHoisted (upd : InPlaceUpdateFn) (M N : Int) (s : MemState) : Option MemState :=
  if M ≤ 0 ∨ N ≤ 0 then
    some s
  else if preheaderGuard M N s.hdr then
    execInPlaceOuterHoisted upd N.toNat M.toNat 0 s.hdr.dataPtr s
  else
    execInPlaceBaseline upd M N s

/-- Inner-loop lockstep preservation for in-place 2D tensor writes. -/
theorem execInPlaceInnerHoisted_eq_baseline
    {upd : InPlaceUpdateFn} {M N total : Int} {hdr0 : ArrHeader} {i : Nat}
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (hdr0.len : Int))
    (hflat : hdr0.isFlat = true)
    (hiM : (i : Int) < M) :
    ∀ (rem j : Nat) (s : MemState),
      s.hdr = hdr0 →
      ((j + rem : Nat) : Int) ≤ N →
      execInPlaceInnerHoisted upd (rowBasePtr hdr0.dataPtr i N.toNat) i rem j s =
        execInPlaceInnerBaseline upd N i rem j s ∧
      ∃ s', execInPlaceInnerBaseline upd N i rem j s = some s' ∧ s'.hdr = hdr0 := by
  intro rem
  induction rem with
  | zero =>
      intro j s hs _
      exact ⟨rfl, s, rfl, hs⟩
  | succ r ih =>
      intro j s hs hbound
      have hjN : (j : Int) < N := by omega
      have hread := hoistedRead2DSafe_eq_checkedRead2D hchk (by rw [hs]; exact hlen)
        (by rw [hs]; exact hflat) hiM hjN
      have haddr_ok :
          addrInBoundsBool s (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES) = true := by
        rw [← hs]
        exact (addrInBoundsBool_eq_true_iff s _).2 hread.2
      have hhoist_rd :
          hoistedRead2DSafe s (rowBasePtr hdr0.dataPtr i N.toNat) j =
          .ok (s.heap (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES)) := by
        unfold hoistedRead2DSafe
        simp [haddr_ok]
      have hchk_rd :
          checkedRead2D s (i : Int) (j : Int) N =
          .ok (s.heap (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES)) := by
        have h1 := hread.1
        rw [hs] at h1
        rw [← h1, hhoist_rd]
      let oldV := s.heap (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES)
      let newV := upd i j oldV
      have hwrite := hoistedWrite2DSafe_eq_checkedWrite2D (v := newV) hchk
        (by rw [hs]; exact hlen) (by rw [hs]; exact hflat) hiM hjN
      have hhoist_wr :
          hoistedWrite2DSafe s (rowBasePtr hdr0.dataPtr i N.toNat) j newV =
          some (writeHeapAt s (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES) newV) := by
        unfold hoistedWrite2DSafe
        simp [haddr_ok]
      have hchk_wr :
          checkedWrite2D s (i : Int) (j : Int) N newV =
          some (writeHeapAt s (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES) newV) := by
        rw [hs] at hwrite
        rw [← hwrite, hhoist_wr]
      let s1 := writeHeapAt s (rowBasePtr hdr0.dataPtr i N.toNat + j * ELEM_BYTES) newV
      have hs1_hdr : s1.hdr = hdr0 := by
        rw [writeHeapAt_hdr]
        exact hs
      have hih := ih (j + 1) s1 hs1_hdr (by omega)
      unfold execInPlaceInnerHoisted execInPlaceInnerBaseline
      rw [hhoist_rd, hchk_rd]
      dsimp only
      rw [hhoist_wr, hchk_wr]
      exact hih

/-- Outer-loop lockstep preservation for in-place 2D tensor writes. -/
theorem execInPlaceOuterHoisted_eq_baseline
    {upd : InPlaceUpdateFn} {M N total : Int} {hdr0 : ArrHeader}
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (hdr0.len : Int))
    (hflat : hdr0.isFlat = true) :
    ∀ (rem i : Nat) (s : MemState),
      s.hdr = hdr0 →
      ((i + rem : Nat) : Int) ≤ M →
      execInPlaceOuterHoisted upd N.toNat rem i (rowBasePtr hdr0.dataPtr i N.toNat) s =
        execInPlaceOuterBaseline upd N N.toNat rem i s ∧
      ∃ s', execInPlaceOuterBaseline upd N N.toNat rem i s = some s' ∧ s'.hdr = hdr0 := by
  intro rem
  induction rem with
  | zero =>
      intro i s hs _
      exact ⟨rfl, s, rfl, hs⟩
  | succ r ih =>
      intro i s hs hbound
      have hs_chk := checkedMulI64_sound hchk
      have hN0 : 0 ≤ N := hs_chk.2.1
      have hiM : (i : Int) < M := by omega
      have hinner := execInPlaceInnerHoisted_eq_baseline (upd := upd) hchk hlen hflat hiM
        N.toNat 0 s hs (by omega)
      rcases hinner with ⟨heq_in, s1, hsome_in, hs1_hdr⟩
      unfold execInPlaceOuterHoisted execInPlaceOuterBaseline
      rw [heq_in, hsome_in]
      have hstep : rowBasePtr hdr0.dataPtr i N.toNat + N.toNat * ELEM_BYTES =
          rowBasePtr hdr0.dataPtr (i + 1) N.toNat :=
        (row_ptr_step_recurrence hdr0.dataPtr i N.toNat).symm
      rw [hstep]
      exact ih (i + 1) s1 hs1_hdr (by omega)

/-! ============================================================================
    PART 6: MASTER SOUNDNESS & PRESERVATION THEOREMS
    ============================================================================ -/

/-- **Master Theorem 1 (`master_preheader_implies_all_iterations_in_bounds`)**:
    An overflow-free preheader check `checkedMulI64 M N = some total` with `total ≤ s.hdr.len`
    and `s.hdr.isFlat = true` implies that for EVERY iteration `(i, j)` with `0 ≤ i < M` and
    `0 ≤ j < N`:
    1. `wrapI64 (wrapI64 (i * N) + j) = i * N + j` (zero 64-bit signed wraparound),
    2. `0 ≤ i * N + j < s.hdr.len` (strictly in bounds),
    3. The hoisted row-pointer address `rowBasePtr s.hdr.dataPtr i.toNat N.toNat + j.toNat * 8`
       equals `elemAddr s.hdr.dataPtr (i * N + j).toNat` and satisfies `AddrInBounds`. -/
theorem master_preheader_implies_all_iterations_in_bounds
    (M N total : Int) (s : MemState)
    (hchk : checkedMulI64 M N = some total)
    (hlen : total ≤ (s.hdr.len : Int))
    (hflat : s.hdr.isFlat = true) :
    ∀ i j : Int, 0 ≤ i → i < M → 0 ≤ j → j < N →
      wrapI64 (wrapI64 (i * N) + j) = i * N + j ∧
      0 ≤ i * N + j ∧
      i * N + j < (s.hdr.len : Int) ∧
      rowBasePtr s.hdr.dataPtr i.toNat N.toNat + j.toNat * ELEM_BYTES =
        elemAddr s.hdr.dataPtr (i * N + j).toNat ∧
      AddrInBounds s (rowBasePtr s.hdr.dataPtr i.toNat N.toNat + j.toNat * ELEM_BYTES) := by
  intro i j hi0 hiM hj0 hjN
  have hs := checkedMulI64_sound hchk
  have hN0 : 0 ≤ N := hs.2.1
  have hno := affine2D_i64_no_overflow hchk hlen hi0 hiM hj0 hjN
  rcases hno with ⟨_, _, _, hwrap, hidx0, hidxLt⟩
  have hi_eq : (i.toNat : Int) = i := Int.toNat_of_nonneg hi0
  have hj_eq : (j.toNat : Int) = j := Int.toNat_of_nonneg hj0
  have hN_eq : (N.toNat : Int) = N := Int.toNat_of_nonneg hN0
  have hidx_nat : (i * N + j).toNat = i.toNat * N.toNat + j.toNat := by
    rw [← hi_eq, ← hj_eq, ← hN_eq]
    exact affine2D_toNat_eq
  have haddr :
      rowBasePtr s.hdr.dataPtr i.toNat N.toNat + j.toNat * ELEM_BYTES =
      elemAddr s.hdr.dataPtr (i * N + j).toNat := by
    rw [hidx_nat]
    exact row_ptr_affine_identity s.hdr.dataPtr i.toNat j.toNat N.toNat
  have hk_lt : (i * N + j).toNat < s.hdr.len := toNat_lt_of_lt_natCast hidx0 hidxLt
  have hinb : AddrInBounds s (rowBasePtr s.hdr.dataPtr i.toNat N.toNat + j.toNat * ELEM_BYTES) :=
    ⟨hflat, (i * N + j).toNat, hk_lt, haddr⟩
  exact ⟨hwrap, hidx0, hidxLt, haddr, hinb⟩

/-- **Master Theorem 2 (`master_dense_2d_bce_licm_sound`)**:
    For ANY immutable-length 2D nested counted loop (`HeaderImmutable body`), arbitrary bounds
    `M, N : Int`, initial accumulator `acc`, and initial flat/non-flat state `s`, the
    preheader-guarded hoisted program (`execProgramHoisted`) produces the EXACT same outcome
    as the per-iteration bounds-checked baseline (`execProgramBaseline`), and when
    `preheaderGuard M N s.hdr = true`, executes with ZERO `#outOfBounds` traps and ZERO memory
    faults. -/
theorem master_dense_2d_bce_licm_sound
    (body : ReadBodyFn) (M N acc : Int) (s : MemState)
    (himm : HeaderImmutable body) :
    execProgramHoisted body M N acc s = execProgramBaseline body M N acc s ∧
    (preheaderGuard M N s.hdr = true →
      (execProgramHoisted body M N acc s).isFault = false ∧
      (execProgramHoisted body M N acc s).isTrap = false) := by
  unfold execProgramHoisted execProgramBaseline
  split
  · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rename_i hpos
    have hMpos : 0 < M := by omega
    have hNpos : 0 < N := by omega
    cases hpg : preheaderGuard M N s.hdr with
    | false =>
        simp
    | true =>
        simp only [↓reduceIte]
        have hspec := (preheaderGuard_eq_true_iff M N s.hdr).1 hpg
        rcases hspec with ⟨total, hchk, hflat, hlen⟩
        have hbase0 : s.hdr.dataPtr = rowBasePtr s.hdr.dataPtr 0 N.toNat := by
          unfold rowBasePtr
          simp
        rw [hbase0]
        have hout := execOuterHoisted_eq_baseline himm hchk hlen hflat M.toNat 0 acc s rfl
          (by omega)
        exact ⟨hout.1, fun _ => ⟨hout.2.1, hout.2.2⟩⟩

/-- **Master Theorem 3 (`master_dense_2d_inplace_write_licm_sound`)**:
    For ANY in-place 2D dense tensor update loop (`a[i * N + j] := upd i j a[i * N + j]`),
    hoisting `data_ptr`/`len` into the preheader and stepping `row_ptr += N * 8` across outer
    iterations preserves the EXACT final heap state of `execInPlaceBaseline`, and succeeds
    without faulting whenever `preheaderGuard M N s.hdr = true`. -/
theorem master_dense_2d_inplace_write_licm_sound
    (upd : InPlaceUpdateFn) (M N : Int) (s : MemState) :
    execInPlaceHoisted upd M N s = execInPlaceBaseline upd M N s ∧
    (preheaderGuard M N s.hdr = true →
      ∃ s', execInPlaceHoisted upd M N s = some s' ∧ s'.hdr = s.hdr) := by
  unfold execInPlaceHoisted execInPlaceBaseline
  split
  · exact ⟨rfl, fun _ => ⟨s, rfl, rfl⟩⟩
  · rename_i hpos
    have hMpos : 0 < M := by omega
    have hNpos : 0 < N := by omega
    cases hpg : preheaderGuard M N s.hdr with
    | false =>
        simp
    | true =>
        simp only [↓reduceIte]
        have hspec := (preheaderGuard_eq_true_iff M N s.hdr).1 hpg
        rcases hspec with ⟨total, hchk, hflat, hlen⟩
        have hbase0 : s.hdr.dataPtr = rowBasePtr s.hdr.dataPtr 0 N.toNat := by
          unfold rowBasePtr
          simp
        rw [hbase0]
        have hout := execInPlaceOuterHoisted_eq_baseline (upd := upd) hchk hlen hflat M.toNat 0 s
          rfl (by omega)
        rcases hout with ⟨heq, s', hsome, hs'_hdr⟩
        exact ⟨heq, fun _ => ⟨s', by rw [heq]; exact hsome, hs'_hdr⟩⟩

/-! ============================================================================
    PART 7: EXECUTABLE / CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Naive (buggy) preheader guard that omits overflow checking and uses wrapping 64-bit multiply. -/
def buggyWrappingPreheaderGuard (M N : Int) (hdr : ArrHeader) : Bool :=
  hdr.isFlat && decide (wrapI64 (M * N) ≤ (hdr.len : Int))

/-- **Negative Control 1 (`neg_i64_mul_overflow_wrap_to_zero`)**:
    When `M = 2^32 = 4294967296`, `N = 2^32 = 4294967296`, and `a.len = 16`:
    - The buggy wrapping preheader check `wrapI64 (M * N) ≤ 16` **falsely passes** because
      `wrapI64 (2^64) = 0 ≤ 16`!
    - Yet iteration `(i = 0, j = 16)` (and `(i = 1, j = 0)`) is strictly out-of-bounds:
      `checkedRead2D` returns `.trapOob`, while `hoistedRead2DSafe` faults with `.faultMem`!
    - Our overflow-free `preheaderGuard` cleanly rejects it (`preheaderGuard = false`). -/
theorem neg_i64_mul_overflow_wrap_to_zero :
    let M : Int := 4294967296
    let N : Int := 4294967296
    let s : MemState := {
      hdr := { dataPtr := 1000, len := 16, isFlat := true },
      heap := fun _ => 7
    }
    buggyWrappingPreheaderGuard M N s.hdr = true ∧
    preheaderGuard M N s.hdr = false ∧
    checkedMulI64 M N = none ∧
    checkedRead2D s 0 16 N = .trapOob ∧
    hoistedRead2DSafe s (rowBasePtr s.hdr.dataPtr 0 N.toNat) 16 = .faultMem := by
  decide

/-- **Negative Control 2 (`neg_i64_mul_overflow_wrap_negative`)**:
    When `M = 3037000500`, `N = 3037000500`, and `a.len = 0` (completely empty array!):
    - `M * N = 9223372037000250000 > I64_MAX`, so signed 64-bit `wrapI64 (M * N)` wraps to a
      **negative** integer (`-9223372036709301616 ≤ 0`)!
    - `buggyWrappingPreheaderGuard` falsely passes on an empty array, and iteration `(0, 0)`
      immediately memory-faults (`.faultMem`) under hoisted unchecked access!
    - Our overflow-free `preheaderGuard` cleanly rejects it (`preheaderGuard = false`). -/
theorem neg_i64_mul_overflow_wrap_negative :
    let M : Int := 3037000500
    let N : Int := 3037000500
    let s : MemState := {
      hdr := { dataPtr := 1000, len := 0, isFlat := true },
      heap := fun _ => 0
    }
    wrapI64 (M * N) < 0 ∧
    buggyWrappingPreheaderGuard M N s.hdr = true ∧
    preheaderGuard M N s.hdr = false ∧
    checkedRead2D s 0 0 N = .trapOob ∧
    hoistedRead2DSafe s (rowBasePtr s.hdr.dataPtr 0 N.toNat) 0 = .faultMem := by
  decide

/-- **Negative Control 3 (`neg_negative_dim_breaks_unchecked_preheader`)**:
    When `M = -4`, `N = 4`, and `a.len = 0`, `M * N = -16 ≤ 0`, so omitting non-negativity
    (`0 ≤ M ∧ 0 ≤ N`) lets `buggyWrappingPreheaderGuard` pass, whereas `preheaderGuard`
    and `checkedMulI64` both reject it. -/
theorem neg_negative_dim_breaks_unchecked_preheader :
    let M : Int := -4
    let N : Int := 4
    let hdr : ArrHeader := { dataPtr := 1000, len := 0, isFlat := true }
    buggyWrappingPreheaderGuard M N hdr = true ∧
    preheaderGuard M N hdr = false ∧
    checkedMulI64 M N = none := by
  decide

/-- **Negative Control 4 (`neg_mutated_len_shrink_causes_hoisted_fault`)**:
    Concrete loop where `M = 2, N = 4, initial len = 8` (`preheaderGuard = true`!),
    but the loop body shrinks `a.hdr.len` from `8` to `4` on iteration `(i = 0, j = 3)`
    (violating `HeaderImmutable`).
    - Baseline `execProgramBaseline` catches the shrink on `(i = 1, j = 0)` and cleanly returns
      `.trappedOob`.
    - Hoisted `execProgramHoisted` (relying on stale preheader `len = 8`) dereferences past the
      shrunk array and returns `.faultedMem`!
    Proves that `HeaderImmutable` is strictly necessary for soundness. -/
theorem neg_mutated_len_shrink_causes_hoisted_fault :
    let shrinkBody : ReadBodyFn := fun i j acc v s =>
      if i == 0 && j == 3 then
        (acc + v, { s with hdr := { s.hdr with len := 4 } })
      else
        (acc + v, s)
    let s0 : MemState := {
      hdr := { dataPtr := 1000, len := 8, isFlat := true },
      heap := fun _ => 1
    }
    preheaderGuard 2 4 s0.hdr = true ∧
    (execProgramBaseline shrinkBody 2 4 0 s0).isTrap = true ∧
    (execProgramHoisted shrinkBody 2 4 0 s0).isFault = true := by
  decide

/-- **Negative Control 5 (`neg_mutated_dataptr_realloc_causes_hoisted_fault`)**:
    Concrete loop where `M = 2, N = 4, initial len = 8` (`preheaderGuard = true`!),
    and `len` stays `8`, but the loop body reallocates/moves `a.hdr.dataPtr` from `1000` to
    `4000` on iteration `(i = 0, j = 3)`.
    - Baseline `execProgramBaseline` reloads `s.hdr.dataPtr = 4000` and completes cleanly
      (neither trapping nor faulting).
    - Hoisted `execProgramHoisted` still uses the stale hoisted `dataPtr = 1000` (now outside
      `[4000, 4064)`) and immediately faults with `.faultedMem`! -/
theorem neg_mutated_dataptr_realloc_causes_hoisted_fault :
    let reallocBody : ReadBodyFn := fun i j acc v s =>
      if i == 0 && j == 3 then
        (acc + v, { s with hdr := { s.hdr with dataPtr := 4000 } })
      else
        (acc + v, s)
    let s0 : MemState := {
      hdr := { dataPtr := 1000, len := 8, isFlat := true },
      heap := fun _ => 5
    }
    preheaderGuard 2 4 s0.hdr = true ∧
    (execProgramBaseline reallocBody 2 4 0 s0).isTrap = false ∧
    (execProgramBaseline reallocBody 2 4 0 s0).isFault = false ∧
    (execProgramHoisted reallocBody 2 4 0 s0).isFault = true := by
  decide

/-- **Negative Control 6 (`neg_non_flat_trie_rejected_by_preheader_guard`)**:
    When `a.hdr.isFlat = false` (`trie != NULL`) with `M = 2, N = 2, len = 4`:
    - Unchecked raw-pointer hoisting faults immediately with `.faultMem` at `(0, 0)`.
    - `preheaderGuard` rejects the non-flat array (`false`), so `execProgramHoisted` routes
      fail-closed to `execProgramBaseline` (returning `.trappedOob`, zero memory faults). -/
theorem neg_non_flat_trie_rejected_by_preheader_guard :
    let sumBody : ReadBodyFn := fun _ _ acc v s => (acc + v, s)
    let s0 : MemState := {
      hdr := { dataPtr := 1000, len := 4, isFlat := false },
      heap := fun _ => 1
    }
    preheaderGuard 2 2 s0.hdr = false ∧
    hoistedRead2DSafe s0 (rowBasePtr s0.hdr.dataPtr 0 2) 0 = .faultMem ∧
    (execProgramHoisted sumBody 2 2 0 s0).isTrap = true ∧
    (execProgramHoisted sumBody 2 2 0 s0).isFault = false := by
  decide

/-- **Negative Control 7 (`neg_off_by_one_len_faults_last_cell`)**:
    When `M = 3, N = 4, len = 11` (`M * N = 12 > 11`):
    - `preheaderGuard` returns `false`.
    - Omitting the preheader check succeeds on `(2, 2)` (`idx = 10 < 11`), but faults at the
      final cell `(2, 3)` (`idx = 11 = len`). -/
theorem neg_off_by_one_len_faults_last_cell :
    let s0 : MemState := {
      hdr := { dataPtr := 1000, len := 11, isFlat := true },
      heap := fun _ => 42
    }
    preheaderGuard 3 4 s0.hdr = false ∧
    hoistedRead2DSafe s0 (rowBasePtr s0.hdr.dataPtr 2 4) 2 = .ok 42 ∧
    hoistedRead2DSafe s0 (rowBasePtr s0.hdr.dataPtr 2 4) 3 = .faultMem ∧
    checkedRead2D s0 2 3 4 = .trapOob := by
  decide

/-! ============================================================================
    PART 8: ZERO-TRUST AXIOM AUDITS (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.master_preheader_implies_all_iterations_in_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.master_preheader_implies_all_iterations_in_bounds

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.master_dense_2d_bce_licm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.master_dense_2d_bce_licm_sound

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.master_dense_2d_inplace_write_licm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.master_dense_2d_inplace_write_licm_sound

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.master_row_ptr_strength_reduction_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.master_row_ptr_strength_reduction_exact

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_i64_mul_overflow_wrap_to_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_i64_mul_overflow_wrap_to_zero

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_i64_mul_overflow_wrap_negative' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_i64_mul_overflow_wrap_negative

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_negative_dim_breaks_unchecked_preheader' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_negative_dim_breaks_unchecked_preheader

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_mutated_len_shrink_causes_hoisted_fault' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_mutated_len_shrink_causes_hoisted_fault

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_mutated_dataptr_realloc_causes_hoisted_fault' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_mutated_dataptr_realloc_causes_hoisted_fault

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_non_flat_trie_rejected_by_preheader_guard' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_non_flat_trie_rejected_by_preheader_guard

/--
info: 'ZedVerify.Stage1DenseTensorBceLicmSound.neg_off_by_one_len_faults_last_cell' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Stage1DenseTensorBceLicmSound.neg_off_by_one_len_faults_last_cell

end ZedVerify.Stage1DenseTensorBceLicmSound
