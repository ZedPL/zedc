/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4-Wide AVX2 SLP Vectorization & FMA (`vfmadd231pd`) Packing Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SlpAvx2FmaSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`) covering 4-wide
  AVX2 256-bit `ymm` (`Vec4`) SLP vectorization, `@approx`-gated FMA packing,
  zero-aliasing `NoAlias` preconditions, memory bounds safety, and explicit
  fail-closed negative-control counterexamples:

    Part 1 — IEEE-754 `f64` Lane Semantics, 256-bit `ymm` (`Vec4`) & `@approx` FMA Gate
      - `vec4_ext`
      - `vaddpd_lane_exact`
      - `vsubpd_lane_exact`
      - `vmulpd_lane_exact`
      - `avx2_binop_lane_exact`
      - `vfmadd231pd_lane_exact`
      - `lowerMulAdd4_strict_bit_exact`
      - `lowerMulAdd4_approx_eq_vfmadd231pd`
      - `lowerMulAdd4_sound_all_modes`

    Part 2 — Memory Model, Hoisted Bounds Safety & 256-bit `vmovupd` Load/Store Equivalence
      - `inBounds4_iff_all_lanes`
      - `vload4_some_iff_inBounds4`
      - `vstore4_some_iff_inBounds4`
      - `vload4_eq_scalarLoad4`
      - `vstore4_eq_scalarStore4`
      - `vstore4_preserves_other_buf`
      - `vstore4_preserves_outside_range`
      - `vstore4_preserves_len`
      - `vstore4_vload4_roundtrip`

    Part 3 — Zero-Aliasing `NoAlias` Preconditions & Load/Store Commutativity
      - `noAlias_symm`
      - `noAlias_implies_lane_disjoint`
      - `load1_store1_disjoint`
      - `vload4_vstore4_noAlias`
      - `vstore4_comm_noAlias`

    Part 4 — 4-Wide SLP Expression Trees & End-to-End AVX2 Packing Soundness
      - `evalExprAvx2_some_iff_inBounds`
      - `evalExprAvx2_lane_exact`
      - `evalExprScalarLane_store1_indep`
      - `slp_avx2_fma_kernel_sound`

    Part 5 — Multi-Statement SLP Block Composition & AXPY / In-Place FMA Corollaries
      - `slp_avx2_block_sound`
      - `axpy4_avx2_sound`
      - `inplace_fma4_avx2_sound`

    Part 6 — Explicit Fail-Closed Negative-Control Counterexamples
      - `neg_strict_fma_contraction_unsound`
      - `neg_partial_alias_slp_unsound`
      - `neg_oob_lane3_vload4_traps`
      - `neg_oob_lane3_vstore4_traps`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SlpAvx2FmaSound.lean
-/

namespace ZedVerify.SlpAvx2FmaSound

/-! ============================================================================
    Part 1: IEEE-754 `f64` Lane Semantics, 256-bit `ymm` (`Vec4`) & `@approx` Gate
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern. -/
abbrev F64Bits := UInt64

/-- Abstract IEEE-754 binary64 arithmetic operations on raw 64-bit bit patterns.
    All positive soundness theorems are universally quantified over `IeeeOps`,
    making zero assumptions about rounding modes or NaN payload propagation. -/
structure IeeeOps where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits
  fma  : F64Bits → F64Bits → F64Bits → F64Bits

/-- Floating-point contraction mode:
    - `strict`: exact IEEE-754 semantics, zero FMA contraction.
    - `approx`: `@approx`-annotated region where single-rounding FMA (`vfmadd231pd`)
      is explicitly permitted. -/
inductive FpMode where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Lane index in a 4-wide 256-bit AVX2 `ymm` register (`f64x4`). -/
abbrev Lane := Fin 4

/-- 256-bit AVX2 `ymm` register holding four 64-bit IEEE-754 `f64` lanes. -/
structure Vec4 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr

/-- Extract lane `k : Fin 4` from a 256-bit `Vec4` register. -/
def Vec4.get (v : Vec4) (k : Lane) : F64Bits :=
  match k with
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1
  | ⟨2, _⟩ => v.l2
  | ⟨3, _⟩ => v.l3

/-- Construct a `Vec4` from a lane function `Fin 4 → F64Bits`. -/
def Vec4.ofFn (f : Lane → F64Bits) : Vec4 :=
  { l0 := f 0
    l1 := f 1
    l2 := f 2
    l3 := f 3 }

/-- Extensionality for `Vec4`: two `ymm` registers are equal iff all 4 lanes agree. -/
theorem vec4_ext {a b : Vec4} (h : ∀ k : Lane, a.get k = b.get k) : a = b := by
  cases a; cases b
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [Vec4.get] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

theorem vec4_get_ofFn (f : Lane → F64Bits) (k : Lane) :
    (Vec4.ofFn f).get k = f k := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Pointwise AVX2 binary `f64x4` opcodes (`vaddpd`, `vsubpd`, `vmulpd`). -/
inductive Avx2BinOp where
  | vaddpd
  | vsubpd
  | vmulpd
  deriving DecidableEq, Repr

/-- Scalar IEEE-754 binary operation (`addsd`, `subsd`, `mulsd`). -/
def evalScalarBinOp (ops : IeeeOps) : Avx2BinOp → F64Bits → F64Bits → F64Bits
  | .vaddpd, x, y => ops.fadd x y
  | .vsubpd, x, y => ops.fsub x y
  | .vmulpd, x, y => ops.fmul x y

/-- Scalar multiply-add `a * b + c` under `FpMode`:
    - `strict`: two separate roundings `fadd (fmul a b) c` (zero contraction).
    - `approx`: single-rounding fused multiply-add `fma a b c`. -/
def evalScalarMulAdd (ops : IeeeOps) (mode : FpMode) (a b c : F64Bits) : F64Bits :=
  match mode with
  | .strict => ops.fadd (ops.fmul a b) c
  | .approx => ops.fma a b c

/-- AVX2 `vaddpd ymm, ymm, ymm`: 4-lane packed `f64` addition. -/
def evalVaddpd (ops : IeeeOps) (a b : Vec4) : Vec4 :=
  { l0 := ops.fadd a.l0 b.l0
    l1 := ops.fadd a.l1 b.l1
    l2 := ops.fadd a.l2 b.l2
    l3 := ops.fadd a.l3 b.l3 }

/-- AVX2 `vsubpd ymm, ymm, ymm`: 4-lane packed `f64` subtraction. -/
def evalVsubpd (ops : IeeeOps) (a b : Vec4) : Vec4 :=
  { l0 := ops.fsub a.l0 b.l0
    l1 := ops.fsub a.l1 b.l1
    l2 := ops.fsub a.l2 b.l2
    l3 := ops.fsub a.l3 b.l3 }

/-- AVX2 `vmulpd ymm, ymm, ymm`: 4-lane packed `f64` multiplication. -/
def evalVmulpd (ops : IeeeOps) (a b : Vec4) : Vec4 :=
  { l0 := ops.fmul a.l0 b.l0
    l1 := ops.fmul a.l1 b.l1
    l2 := ops.fmul a.l2 b.l2
    l3 := ops.fmul a.l3 b.l3 }

/-- Dispatch a pointwise AVX2 `f64x4` binary instruction. -/
def evalAvx2BinOp (ops : IeeeOps) (op : Avx2BinOp) (a b : Vec4) : Vec4 :=
  match op with
  | .vaddpd => evalVaddpd ops a b
  | .vsubpd => evalVsubpd ops a b
  | .vmulpd => evalVmulpd ops a b

/-- AVX2/FMA3 `vfmadd231pd dst, src1, src2`: computes `src1 * src2 + dst` lane-wise
    with single IEEE-754 fused rounding per lane. -/
def evalVfmadd231pd (ops : IeeeOps) (dst src1 src2 : Vec4) : Vec4 :=
  { l0 := ops.fma src1.l0 src2.l0 dst.l0
    l1 := ops.fma src1.l1 src2.l1 dst.l1
    l2 := ops.fma src1.l2 src2.l2 dst.l2
    l3 := ops.fma src1.l3 src2.l3 dst.l3 }

/-- `@approx`-gated 4-wide multiply-add lowering for `a * b + c`:
    - `strict`: emits separate `vmulpd a b` followed by `vaddpd _ c` (never contracts).
    - `approx`: emits `vfmadd231pd c a b` (accumulates `a * b` into `c`). -/
def lowerMulAdd4 (ops : IeeeOps) (mode : FpMode) (a b c : Vec4) : Vec4 :=
  match mode with
  | .strict => evalVaddpd ops (evalVmulpd ops a b) c
  | .approx => evalVfmadd231pd ops c a b

/-- `vaddpd` is bit-exact lane-wise with scalar `fadd`. -/
theorem vaddpd_lane_exact (ops : IeeeOps) (a b : Vec4) (k : Lane) :
    (evalVaddpd ops a b).get k = ops.fadd (a.get k) (b.get k) := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- `vsubpd` is bit-exact lane-wise with scalar `fsub`. -/
theorem vsubpd_lane_exact (ops : IeeeOps) (a b : Vec4) (k : Lane) :
    (evalVsubpd ops a b).get k = ops.fsub (a.get k) (b.get k) := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- `vmulpd` is bit-exact lane-wise with scalar `fmul`. -/
theorem vmulpd_lane_exact (ops : IeeeOps) (a b : Vec4) (k : Lane) :
    (evalVmulpd ops a b).get k = ops.fmul (a.get k) (b.get k) := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Unified lane-wise bit-exactness for `vaddpd`, `vsubpd`, and `vmulpd`. -/
theorem avx2_binop_lane_exact (ops : IeeeOps) (op : Avx2BinOp) (a b : Vec4) (k : Lane) :
    (evalAvx2BinOp ops op a b).get k = evalScalarBinOp ops op (a.get k) (b.get k) := by
  cases op
  · exact vaddpd_lane_exact ops a b k
  · exact vsubpd_lane_exact ops a b k
  · exact vmulpd_lane_exact ops a b k

/-- `vfmadd231pd dst src1 src2` computes `fma src1[k] src2[k] dst[k]` on every lane. -/
theorem vfmadd231pd_lane_exact (ops : IeeeOps) (dst src1 src2 : Vec4) (k : Lane) :
    (evalVfmadd231pd ops dst src1 src2).get k = ops.fma (src1.get k) (src2.get k) (dst.get k) := by
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- In `strict` mode (without `@approx`), `lowerMulAdd4` never contracts into FMA
    and is bit-exact with four scalar two-rounding `fadd (fmul a[k] b[k]) c[k]`. -/
theorem lowerMulAdd4_strict_bit_exact (ops : IeeeOps) (a b c : Vec4) (k : Lane) :
    (lowerMulAdd4 ops .strict a b c).get k = ops.fadd (ops.fmul (a.get k) (b.get k)) (c.get k) := by
  simp only [lowerMulAdd4, vaddpd_lane_exact, vmulpd_lane_exact]

/-- In `approx` mode (`@approx`), `lowerMulAdd4` lowers directly to `vfmadd231pd c a b`. -/
theorem lowerMulAdd4_approx_eq_vfmadd231pd (ops : IeeeOps) (a b c : Vec4) :
    lowerMulAdd4 ops .approx a b c = evalVfmadd231pd ops c a b := rfl

/-- Unified mode-parametric soundness of `lowerMulAdd4` across both `strict` and `@approx`. -/
theorem lowerMulAdd4_sound_all_modes (ops : IeeeOps) (mode : FpMode) (a b c : Vec4) (k : Lane) :
    (lowerMulAdd4 ops mode a b c).get k =
      evalScalarMulAdd ops mode (a.get k) (b.get k) (c.get k) := by
  cases mode
  · exact lowerMulAdd4_strict_bit_exact ops a b c k
  · exact vfmadd231pd_lane_exact ops c a b k

/-! ============================================================================
    Part 2: Memory Model, Hoisted Bounds Safety & 256-bit `vmovupd` Equivalence
    ============================================================================ -/

/-- Allocation identifier for a flat contiguous `f64` heap buffer. -/
abbrev BufId := Nat

/-- Flat contiguous `f64` buffer with explicit length and cell contents. -/
structure Buffer where
  len   : Nat
  cells : Nat → F64Bits

/-- Multi-buffer heap memory mapping buffer IDs to optional live allocations. -/
abbrev Mem := BufId → Option Buffer

/-- Single-element bounds predicate: buffer `buf` is live and `idx < buf.len`. -/
def InBounds1 (m : Mem) (buf : BufId) (idx : Nat) : Prop :=
  ∃ b, m buf = some b ∧ idx < b.len

/-- Hoisted 4-lane (256-bit) bounds predicate: buffer `buf` is live and `base + 4 ≤ buf.len`. -/
def InBounds4 (m : Mem) (buf : BufId) (base : Nat) : Prop :=
  ∃ b, m buf = some b ∧ base + 4 ≤ b.len

/-- Exact equivalence between the hoisted 256-bit bounds check `base + 4 ≤ len`
    and four individual scalar bounds checks `base + k < len` (`k ∈ {0,1,2,3}`). -/
theorem inBounds4_iff_all_lanes (m : Mem) (buf : BufId) (base : Nat) :
    InBounds4 m buf base ↔ ∀ k : Lane, InBounds1 m buf (base + k.val) := by
  constructor
  · rintro ⟨b, hb, hlen⟩ ⟨k, hk⟩
    exact ⟨b, hb, by omega⟩
  · intro hall
    rcases hall 3 with ⟨b, hb, h3⟩
    have h3' : base + 3 < b.len := h3
    exact ⟨b, hb, by omega⟩

/-- Pointwise update of a single `f64` element in a buffer (preserving `len`). -/
def bufWrite1 (b : Buffer) (idx : Nat) (val : F64Bits) : Buffer :=
  { len := b.len, cells := fun i => if i = idx then val else b.cells i }

/-- Pointwise update of 4 contiguous `f64` elements `[base, base + 4)` in a buffer. -/
def bufWrite4 (b : Buffer) (base : Nat) (v : Vec4) : Buffer :=
  { len := b.len
    cells := fun i =>
      if i = base then v.l0
      else if i = base + 1 then v.l1
      else if i = base + 2 then v.l2
      else if i = base + 3 then v.l3
      else b.cells i }

/-- Update buffer `buf` in memory `m`. -/
def memSetBuf (m : Mem) (buf : BufId) (b : Buffer) : Mem :=
  fun id => if id = buf then some b else m id

/-- Checked scalar `f64` load (`vmovsd` with bounds check). Returns `none` on OOB. -/
def load1 (m : Mem) (buf : BufId) (idx : Nat) : Option F64Bits :=
  match m buf with
  | none => none
  | some b => if idx < b.len then some (b.cells idx) else none

/-- Checked scalar `f64` store (`vmovsd` with bounds check). Returns `none` on OOB. -/
def store1 (m : Mem) (buf : BufId) (idx : Nat) (val : F64Bits) : Option Mem :=
  match m buf with
  | none => none
  | some b => if idx < b.len then some (memSetBuf m buf (bufWrite1 b idx val)) else none

/-- Checked 256-bit `vmovupd` load: hoisted single bounds check `base + 4 ≤ len`,
    then reads four contiguous lanes `[base, base + 4)`. -/
def vload4 (m : Mem) (buf : BufId) (base : Nat) : Option Vec4 :=
  match m buf with
  | none => none
  | some b =>
    if base + 4 ≤ b.len then
      some { l0 := b.cells base
             l1 := b.cells (base + 1)
             l2 := b.cells (base + 2)
             l3 := b.cells (base + 3) }
    else none

/-- Checked 256-bit `vmovupd` store: hoisted single bounds check `base + 4 ≤ len`,
    then writes four contiguous lanes `[base, base + 4)`. -/
def vstore4 (m : Mem) (buf : BufId) (base : Nat) (v : Vec4) : Option Mem :=
  match m buf with
  | none => none
  | some b =>
    if base + 4 ≤ b.len then
      some (memSetBuf m buf (bufWrite4 b base v))
    else none

/-- Sequential 4-lane scalar loads (`load1` at `base + 0..3`). -/
def scalarLoad4 (m : Mem) (buf : BufId) (base : Nat) : Option Vec4 := do
  let x0 ← load1 m buf base
  let x1 ← load1 m buf (base + 1)
  let x2 ← load1 m buf (base + 2)
  let x3 ← load1 m buf (base + 3)
  pure { l0 := x0, l1 := x1, l2 := x2, l3 := x3 }

/-- Sequential 4-lane scalar stores (`store1` at `base + 0..3`). -/
def scalarStore4 (m : Mem) (buf : BufId) (base : Nat) (v : Vec4) : Option Mem := do
  let m1 ← store1 m buf base v.l0
  let m2 ← store1 m1 buf (base + 1) v.l1
  let m3 ← store1 m2 buf (base + 2) v.l2
  store1 m3 buf (base + 3) v.l3

/-- `vload4` succeeds iff `InBounds4` holds. -/
theorem vload4_some_iff_inBounds4 (m : Mem) (buf : BufId) (base : Nat) :
    (∃ v, vload4 m buf base = some v) ↔ InBounds4 m buf base := by
  unfold vload4 InBounds4
  cases h : m buf with
  | none => simp
  | some b =>
    by_cases hlen : base + 4 ≤ b.len
    · simp [hlen]
    · simp [hlen]

/-- `vstore4` succeeds iff `InBounds4` holds. -/
theorem vstore4_some_iff_inBounds4 (m : Mem) (buf : BufId) (base : Nat) (v : Vec4) :
    (∃ m', vstore4 m buf base v = some m') ↔ InBounds4 m buf base := by
  unfold vstore4 InBounds4
  cases h : m buf with
  | none => simp
  | some b =>
    by_cases hlen : base + 4 ≤ b.len
    · simp [hlen]
    · simp [hlen]

/-- Exact equivalence of 256-bit `vload4` and 4 sequential checked scalar `load1`s,
    including identical `none` trapping behavior on any out-of-bounds lane. -/
theorem vload4_eq_scalarLoad4 (m : Mem) (buf : BufId) (base : Nat) :
    vload4 m buf base = scalarLoad4 m buf base := by
  unfold vload4 scalarLoad4 load1
  cases h : m buf with
  | none => rfl
  | some b =>
    by_cases hlen : base + 4 ≤ b.len
    · have h0 : base < b.len := by omega
      have h1 : base + 1 < b.len := by omega
      have h2 : base + 2 < b.len := by omega
      have h3 : base + 3 < b.len := by omega
      simp [hlen, h0, h1, h2, h3]
    · by_cases h0 : base < b.len
      · by_cases h1 : base + 1 < b.len
        · by_cases h2 : base + 2 < b.len
          · have h3 : ¬ (base + 3 < b.len) := by omega
            simp [hlen, h0, h1, h2, h3]
          · simp [hlen, h0, h1, h2]
        · simp [hlen, h0, h1]
      · simp [hlen, h0]

/-- Helper: four sequential `bufWrite1` updates equal a single `bufWrite4` update. -/
private theorem bufWrite1_four_eq_bufWrite4 (b : Buffer) (base : Nat) (v : Vec4) :
    bufWrite1 (bufWrite1 (bufWrite1 (bufWrite1 b base v.l0) (base + 1) v.l1)
      (base + 2) v.l2) (base + 3) v.l3 = bufWrite4 b base v := by
  unfold bufWrite1 bufWrite4
  congr 1
  funext i
  by_cases h0 : i = base
  · rw [h0]; simp
  · by_cases h1 : i = base + 1
    · rw [h1]; simp
    · by_cases h2 : i = base + 2
      · rw [h2]; simp
      · by_cases h3 : i = base + 3
        · rw [h3]; simp
        · simp [h0, h1, h2, h3]

/-- Exact equivalence of 256-bit `vstore4` and 4 sequential checked scalar `store1`s,
    including identical `none` trapping behavior on any out-of-bounds lane. -/
theorem vstore4_eq_scalarStore4 (m : Mem) (buf : BufId) (base : Nat) (v : Vec4) :
    vstore4 m buf base v = scalarStore4 m buf base v := by
  unfold vstore4 scalarStore4 store1
  cases h : m buf with
  | none => rfl
  | some b =>
    by_cases hlen : base + 4 ≤ b.len
    · have h0 : base < b.len := by omega
      have h1 : base + 1 < b.len := by omega
      have h2 : base + 2 < b.len := by omega
      have h3 : base + 3 < b.len := by omega
      simp only [hlen, h0, h1, h2, h3, ↓reduceIte, bind, Option.bind, memSetBuf, bufWrite1]
      congr 1
      funext id
      unfold memSetBuf
      by_cases hid : id = buf
      · simp only [hid, ↓reduceIte]
        congr 1
        exact (bufWrite1_four_eq_bufWrite4 b base v).symm
      · simp only [hid, ↓reduceIte]
    · by_cases h0 : base < b.len
      · by_cases h1 : base + 1 < b.len
        · by_cases h2 : base + 2 < b.len
          · have h3 : ¬ (base + 3 < b.len) := by omega
            simp [hlen, h0, h1, h2, h3, memSetBuf, bufWrite1]
          · simp [hlen, h0, h1, h2, memSetBuf, bufWrite1]
        · simp [hlen, h0, h1, memSetBuf, bufWrite1]
      · simp [hlen, h0]

/-- `vstore4` leaves every other buffer completely untouched. -/
theorem vstore4_preserves_other_buf {m m' : Mem} {buf other : BufId} {base : Nat} {v : Vec4}
    (hne : other ≠ buf) (hs : vstore4 m buf base v = some m') :
    m' other = m other := by
  unfold vstore4 at hs
  cases hb : m buf with
  | none => simp [hb] at hs
  | some b =>
    simp only [hb] at hs
    split at hs
    · cases hs
      simp [memSetBuf, hne]
    · cases hs

/-- `vstore4` leaves every element outside `[base, base + 4)` in `buf` untouched. -/
theorem vstore4_preserves_outside_range {m m' : Mem} {buf : BufId} {base idx : Nat} {v : Vec4}
    (hout : idx < base ∨ base + 4 ≤ idx) (hs : vstore4 m buf base v = some m') :
    load1 m' buf idx = load1 m buf idx := by
  unfold vstore4 at hs
  cases hb : m buf with
  | none => simp [hb] at hs
  | some b =>
    simp only [hb] at hs
    split at hs
    · cases hs
      unfold load1 memSetBuf bufWrite4
      have h0 : idx ≠ base := by omega
      have h1 : idx ≠ base + 1 := by omega
      have h2 : idx ≠ base + 2 := by omega
      have h3 : idx ≠ base + 3 := by omega
      simp [hb, h0, h1, h2, h3]
    · cases hs

/-- `vstore4` preserves buffer length (and therefore preserves `InBounds4` for all slices). -/
theorem vstore4_preserves_len {m m' : Mem} {buf qbuf : BufId} {base : Nat} {v : Vec4}
    (hs : vstore4 m buf base v = some m') :
    (m' qbuf).map Buffer.len = (m qbuf).map Buffer.len := by
  unfold vstore4 at hs
  cases hb : m buf with
  | none => simp [hb] at hs
  | some b =>
    simp only [hb] at hs
    split at hs
    · cases hs
      by_cases hq : qbuf = buf
      · subst hq
        simp [memSetBuf, bufWrite4, hb]
      · simp [memSetBuf, hq]
    · cases hs

/-- `store1` also preserves buffer length for every buffer. -/
theorem store1_preserves_len {m m' : Mem} {buf qbuf : BufId} {idx : Nat} {val : F64Bits}
    (hs : store1 m buf idx val = some m') :
    (m' qbuf).map Buffer.len = (m qbuf).map Buffer.len := by
  unfold store1 at hs
  cases hb : m buf with
  | none => simp [hb] at hs
  | some b =>
    simp only [hb] at hs
    split at hs
    · cases hs
      by_cases hq : qbuf = buf
      · subst hq
        simp [memSetBuf, bufWrite1, hb]
      · simp [memSetBuf, hq]
    · cases hs

/-- `store1` preserves `InBounds4` for any buffer and base index. -/
theorem store1_preserves_inBounds4 {m m' : Mem} {buf qbuf : BufId} {idx qbase : Nat}
    {val : F64Bits} (hs : store1 m buf idx val = some m') :
    InBounds4 m' qbuf qbase ↔ InBounds4 m qbuf qbase := by
  have hlen := store1_preserves_len (qbuf := qbuf) hs
  unfold InBounds4
  cases h1 : m' qbuf <;> cases h2 : m qbuf <;> simp [h1, h2] at hlen ⊢
  omega

/-- `vstore4` preserves `InBounds4` for any buffer and base index. -/
theorem vstore4_preserves_inBounds4 {m m' : Mem} {buf qbuf : BufId} {base qbase : Nat}
    {v : Vec4} (hs : vstore4 m buf base v = some m') :
    InBounds4 m' qbuf qbase ↔ InBounds4 m qbuf qbase := by
  have hlen := vstore4_preserves_len (qbuf := qbuf) hs
  unfold InBounds4
  cases h1 : m' qbuf <;> cases h2 : m qbuf <;> simp [h1, h2] at hlen ⊢
  omega

/-- Store-then-load roundtrip for 256-bit `vstore4` / `vload4` at the same slice. -/
theorem vstore4_vload4_roundtrip {m m' : Mem} {buf : BufId} {base : Nat} {v : Vec4}
    (hs : vstore4 m buf base v = some m') :
    vload4 m' buf base = some v := by
  unfold vstore4 at hs
  cases hb : m buf with
  | none => simp [hb] at hs
  | some b =>
    simp only [hb] at hs
    split at hs
    · rename_i hlen
      cases hs
      unfold vload4 memSetBuf bufWrite4
      simp [hlen]
    · cases hs

/-! ============================================================================
    Part 3: Zero-Aliasing `NoAlias` Preconditions & Load/Store Commutativity
    ============================================================================ -/

/-- A 4-element contiguous 256-bit slice `[base, base + 4)` in buffer `buf`. -/
structure Slice4 where
  buf  : BufId
  base : Nat
  deriving DecidableEq, Repr

/-- Zero-aliasing precondition between two 4-wide slices: either distinct buffers
    or non-overlapping index intervals `[base, base + 4)`. -/
def NoAlias (s1 s2 : Slice4) : Prop :=
  s1.buf ≠ s2.buf ∨ s1.base + 4 ≤ s2.base ∨ s2.base + 4 ≤ s1.base

/-- Safe destination/source relation for 4-wide SLP packing:
    either strictly disjoint (`NoAlias dst src`) or exact in-place (`dst = src`).
    Partial overlaps (`0 < |dst.base - src.base| < 4` in the same buffer) are rejected. -/
def SlpSafeDstSrc (dst src : Slice4) : Prop :=
  NoAlias dst src ∨ dst = src

/-- `NoAlias` is symmetric. -/
theorem noAlias_symm {s1 s2 : Slice4} (h : NoAlias s1 s2) : NoAlias s2 s1 := by
  rcases h with hbuf | h1 | h2
  · exact Or.inl hbuf.symm
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- `NoAlias` implies that every pair of lanes `(j, k)` refers to disjoint memory addresses. -/
theorem noAlias_implies_lane_disjoint {s1 s2 : Slice4} (h : NoAlias s1 s2) (j k : Lane) :
    s1.buf ≠ s2.buf ∨ s1.base + j.val ≠ s2.base + k.val := by
  rcases h with hbuf | h1 | h2
  · exact Or.inl hbuf
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

/-- A scalar `load1` is unaffected by a `store1` to a disjoint address. -/
theorem load1_store1_disjoint {m m' : Mem} {wbuf rbuf : BufId} {widx ridx : Nat} {val : F64Bits}
    (hdisj : wbuf ≠ rbuf ∨ widx ≠ ridx)
    (hs : store1 m wbuf widx val = some m') :
    load1 m' rbuf ridx = load1 m rbuf ridx := by
  unfold store1 at hs
  cases hb : m wbuf with
  | none => simp [hb] at hs
  | some b =>
    simp only [hb] at hs
    split at hs
    · cases hs
      unfold load1 memSetBuf bufWrite1
      by_cases hbuf : rbuf = wbuf
      · subst hbuf
        have hidx : ridx ≠ widx := by
          rcases hdisj with hne | hne
          · exact absurd rfl hne
          · exact hne.symm
        simp [hb, hidx]
      · simp [hbuf]
    · cases hs

/-- A 256-bit `vload4` from `src` is completely unaffected by a `NoAlias` `vstore4` to `dst`. -/
theorem vload4_vstore4_noAlias {m m' : Mem} {dst src : Slice4} {v : Vec4}
    (hno : NoAlias dst src)
    (hs : vstore4 m dst.buf dst.base v = some m') :
    vload4 m' src.buf src.base = vload4 m src.buf src.base := by
  rw [vload4_eq_scalarLoad4, vload4_eq_scalarLoad4]
  unfold scalarLoad4
  have hlane : ∀ k : Lane, load1 m' src.buf (src.base + k.val) =
      load1 m src.buf (src.base + k.val) := by
    intro k
    rcases hno with hbuf | h1 | h2
    · have hmb := vstore4_preserves_other_buf (other := src.buf) hbuf.symm hs
      unfold load1
      rw [hmb]
    · have hout : src.base + k.val < dst.base ∨ dst.base + 4 ≤ src.base + k.val :=
        Or.inr (by omega)
      by_cases hbuf : src.buf = dst.buf
      · rw [hbuf]
        exact vstore4_preserves_outside_range hout hs
      · have hmb := vstore4_preserves_other_buf (other := src.buf) hbuf hs
        unfold load1; rw [hmb]
    · have hout : src.base + k.val < dst.base ∨ dst.base + 4 ≤ src.base + k.val :=
        Or.inl (by omega)
      by_cases hbuf : src.buf = dst.buf
      · rw [hbuf]
        exact vstore4_preserves_outside_range hout hs
      · have hmb := vstore4_preserves_other_buf (other := src.buf) hbuf hs
        unfold load1; rw [hmb]
  have h0 : load1 m' src.buf src.base = load1 m src.buf src.base := hlane 0
  have h1 : load1 m' src.buf (src.base + 1) = load1 m src.buf (src.base + 1) := hlane 1
  have h2 : load1 m' src.buf (src.base + 2) = load1 m src.buf (src.base + 2) := hlane 2
  have h3 : load1 m' src.buf (src.base + 3) = load1 m src.buf (src.base + 3) := hlane 3
  rw [h0, h1, h2, h3]

/-- Helper: two disjoint `bufWrite4` updates on the same buffer commute. -/
private theorem bufWrite4_comm_disjoint (b : Buffer) (base1 base2 : Nat) (v1 v2 : Vec4)
    (hdisj : base1 + 4 ≤ base2 ∨ base2 + 4 ≤ base1) :
    bufWrite4 (bufWrite4 b base1 v1) base2 v2 = bufWrite4 (bufWrite4 b base2 v2) base1 v1 := by
  unfold bufWrite4
  congr 1
  funext i
  dsimp only
  repeat (first | rfl | omega | split)

/-- Two `NoAlias` 256-bit `vstore4` operations commute identically. -/
theorem vstore4_comm_noAlias (m : Mem) (s1 s2 : Slice4) (v1 v2 : Vec4)
    (hno : NoAlias s1 s2) :
    (vstore4 m s1.buf s1.base v1 >>= fun m1 => vstore4 m1 s2.buf s2.base v2) =
    (vstore4 m s2.buf s2.base v2 >>= fun m2 => vstore4 m2 s1.buf s1.base v1) := by
  unfold vstore4
  by_cases hbuf : s1.buf = s2.buf
  · rcases hno with hne | hdisj
    · exact absurd hbuf hne
    · rw [hbuf]
      cases hb : m s2.buf with
      | none => rfl
      | some b =>
        by_cases h1 : s1.base + 4 ≤ b.len <;> by_cases h2 : s2.base + 4 ≤ b.len
        · simp only [h1, h2, ↓reduceIte, bind, Option.bind, memSetBuf, bufWrite4]
          congr 1
          funext id
          unfold memSetBuf
          by_cases hid : id = s2.buf
          · simp only [hid, ↓reduceIte]
            congr 1
            exact bufWrite4_comm_disjoint b s1.base s2.base v1 v2 hdisj
          · simp only [hid, ↓reduceIte]
        · simp [h1, h2, memSetBuf, bufWrite4]
        · simp [h1, h2, memSetBuf, bufWrite4]
        · simp [h1, h2]
  · cases hb1 : m s1.buf with
    | none =>
      cases hb2 : m s2.buf with
      | none => rfl
      | some b2 =>
        by_cases h2 : s2.base + 4 ≤ b2.len <;> simp [h2, memSetBuf, hbuf, hb1]
    | some b1 =>
      cases hb2 : m s2.buf with
      | none =>
        by_cases h1 : s1.base + 4 ≤ b1.len <;> simp [h1, memSetBuf, Ne.symm hbuf, hb2]
      | some b2 =>
        by_cases h1 : s1.base + 4 ≤ b1.len <;> by_cases h2 : s2.base + 4 ≤ b2.len
        · simp only [h1, h2, ↓reduceIte, bind, Option.bind, memSetBuf, hbuf, Ne.symm hbuf,
            hb1, hb2]
          congr 1
          funext id
          unfold memSetBuf
          by_cases hid1 : id = s1.buf
          · simp only [hid1, ↓reduceIte, hbuf]
          · by_cases hid2 : id = s2.buf
            · simp only [hid2, ↓reduceIte, Ne.symm hbuf]
            · simp only [hid1, hid2, ↓reduceIte]
        · simp [h1, h2, memSetBuf, Ne.symm hbuf, hb2]
        · simp [h1, h2, memSetBuf, hbuf, hb1]
        · simp [h1, h2]

/-! ============================================================================
    Part 4: 4-Wide SLP Expression Trees & End-to-End AVX2 Packing Soundness
    ============================================================================ -/

/-- Isomorphic 4-wide SLP expression tree lowered either as 4 scalar lanes or
    as 256-bit AVX2 `ymm` instructions (`vmovupd`, `vaddpd`/`vsubpd`/`vmulpd`,
    and `@approx`-gated `vfmadd231pd`). -/
inductive SlpExpr where
  | const4 (v : Vec4)
  | load   (s : Slice4)
  | binop  (op : Avx2BinOp) (e1 e2 : SlpExpr)
  | mulAdd (a b c : SlpExpr)
  deriving DecidableEq, Repr

/-- Broadcast a scalar `f64` constant across all 4 lanes (`vbroadcastsd`). -/
def SlpExpr.splat (x : F64Bits) : SlpExpr :=
  .const4 { l0 := x, l1 := x, l2 := x, l3 := x }

/-- Evaluate lane `k : Fin 4` of an `SlpExpr` using strictly scalar `f64`
    loads (`load1`) and scalar arithmetic. -/
def evalExprScalarLane (ops : IeeeOps) (mode : FpMode) (m : Mem) (k : Lane) :
    SlpExpr → Option F64Bits
  | .const4 v => some (v.get k)
  | .load s => load1 m s.buf (s.base + k.val)
  | .binop op e1 e2 => do
      let x1 ← evalExprScalarLane ops mode m k e1
      let x2 ← evalExprScalarLane ops mode m k e2
      pure (evalScalarBinOp ops op x1 x2)
  | .mulAdd a b c => do
      let xa ← evalExprScalarLane ops mode m k a
      let xb ← evalExprScalarLane ops mode m k b
      let xc ← evalExprScalarLane ops mode m k c
      pure (evalScalarMulAdd ops mode xa xb xc)

/-- Evaluate an `SlpExpr` using 256-bit AVX2 `ymm` instructions (`vload4`,
    `evalAvx2BinOp`, and `@approx`-gated `lowerMulAdd4`). -/
def evalExprAvx2 (ops : IeeeOps) (mode : FpMode) (m : Mem) :
    SlpExpr → Option Vec4
  | .const4 v => some v
  | .load s => vload4 m s.buf s.base
  | .binop op e1 e2 => do
      let v1 ← evalExprAvx2 ops mode m e1
      let v2 ← evalExprAvx2 ops mode m e2
      pure (evalAvx2BinOp ops op v1 v2)
  | .mulAdd a b c => do
      let va ← evalExprAvx2 ops mode m a
      let vb ← evalExprAvx2 ops mode m b
      let vc ← evalExprAvx2 ops mode m c
      pure (lowerMulAdd4 ops mode va vb vc)

/-- Every `load` leaf in `e` satisfies the hoisted 256-bit bounds check `InBounds4`. -/
def ExprInBounds (m : Mem) : SlpExpr → Prop
  | .const4 _ => True
  | .load s => InBounds4 m s.buf s.base
  | .binop _ e1 e2 => ExprInBounds m e1 ∧ ExprInBounds m e2
  | .mulAdd a b c => ExprInBounds m a ∧ ExprInBounds m b ∧ ExprInBounds m c

/-- Every `load` leaf in `e` is either `NoAlias` with `dst` or exact in-place (`dst = s`). -/
def ExprSafeWrtDst (dst : Slice4) : SlpExpr → Prop
  | .const4 _ => True
  | .load s => SlpSafeDstSrc dst s
  | .binop _ e1 e2 => ExprSafeWrtDst dst e1 ∧ ExprSafeWrtDst dst e2
  | .mulAdd a b c => ExprSafeWrtDst dst a ∧ ExprSafeWrtDst dst b ∧ ExprSafeWrtDst dst c

/-- `evalExprAvx2` succeeds iff `ExprInBounds m e` holds (complete memory bounds safety). -/
theorem evalExprAvx2_some_iff_inBounds (ops : IeeeOps) (mode : FpMode) (m : Mem) (e : SlpExpr) :
    (∃ v, evalExprAvx2 ops mode m e = some v) ↔ ExprInBounds m e := by
  induction e with
  | const4 v =>
    simp [evalExprAvx2, ExprInBounds]
  | load s =>
    exact vload4_some_iff_inBounds4 m s.buf s.base
  | binop op e1 e2 ih1 ih2 =>
    constructor
    · rintro ⟨v, hv⟩
      unfold evalExprAvx2 at hv
      cases h1 : evalExprAvx2 ops mode m e1 with
      | none => simp [h1] at hv
      | some v1 =>
        cases h2 : evalExprAvx2 ops mode m e2 with
        | none => simp [h1, h2] at hv
        | some v2 =>
          exact ⟨ih1.mp ⟨v1, h1⟩, ih2.mp ⟨v2, h2⟩⟩
    · rintro ⟨hb1, hb2⟩
      rcases ih1.mpr hb1 with ⟨v1, h1⟩
      rcases ih2.mpr hb2 with ⟨v2, h2⟩
      exact ⟨evalAvx2BinOp ops op v1 v2, by simp [evalExprAvx2, h1, h2]⟩
  | mulAdd a b c iha ihb ihc =>
    constructor
    · rintro ⟨v, hv⟩
      unfold evalExprAvx2 at hv
      cases ha : evalExprAvx2 ops mode m a with
      | none => simp [ha] at hv
      | some va =>
        cases hb : evalExprAvx2 ops mode m b with
        | none => simp [ha, hb] at hv
        | some vb =>
          cases hc : evalExprAvx2 ops mode m c with
          | none => simp [ha, hb, hc] at hv
          | some vc =>
            exact ⟨iha.mp ⟨va, ha⟩, ihb.mp ⟨vb, hb⟩, ihc.mp ⟨vc, hc⟩⟩
    · rintro ⟨hba, hbb, hbc⟩
      rcases iha.mpr hba with ⟨va, ha⟩
      rcases ihb.mpr hbb with ⟨vb, hb⟩
      rcases ihc.mpr hbc with ⟨vc, hc⟩
      exact ⟨lowerMulAdd4 ops mode va vb vc, by simp [evalExprAvx2, ha, hb, hc]⟩

/-- Helper: lane extraction from a successful `vload4` equals scalar `load1`. -/
private theorem vload4_some_lane {m : Mem} {buf : BufId} {base : Nat} {v : Vec4}
    (hv : vload4 m buf base = some v) (k : Lane) :
    load1 m buf (base + k.val) = some (v.get k) := by
  unfold vload4 at hv
  cases hb : m buf with
  | none => simp [hb] at hv
  | some b =>
    simp only [hb] at hv
    split at hv
    · rename_i hlen
      cases hv
      unfold load1
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        have h0 : base < b.len := by omega
        simp [hb, h0, Vec4.get]
      | 1, _ =>
        have h1 : base + 1 < b.len := by omega
        simp [hb, h1, Vec4.get]
      | 2, _ =>
        have h2 : base + 2 < b.len := by omega
        simp [hb, h2, Vec4.get]
      | 3, _ =>
        have h3 : base + 3 < b.len := by omega
        simp [hb, h3, Vec4.get]
    · cases hv

/-- Exact lane-wise semantic preservation for arbitrary 4-wide SLP expression trees:
    if `evalExprAvx2` produces `v`, then every scalar lane `k` evaluates to `v.get k`. -/
theorem evalExprAvx2_lane_exact (ops : IeeeOps) (mode : FpMode) (m : Mem) (e : SlpExpr) {v : Vec4}
    (hv : evalExprAvx2 ops mode m e = some v) (k : Lane) :
    evalExprScalarLane ops mode m k e = some (v.get k) := by
  induction e generalizing v with
  | const4 c =>
    simp [evalExprAvx2] at hv
    subst hv
    rfl
  | load s =>
    exact vload4_some_lane hv k
  | binop op e1 e2 ih1 ih2 =>
    unfold evalExprAvx2 at hv
    cases h1 : evalExprAvx2 ops mode m e1 with
    | none => simp [h1] at hv
    | some v1 =>
      cases h2 : evalExprAvx2 ops mode m e2 with
      | none => simp [h1, h2] at hv
      | some v2 =>
        simp [h1, h2] at hv
        subst hv
        simp [evalExprScalarLane, ih1 h1, ih2 h2, avx2_binop_lane_exact]
  | mulAdd a b c iha ihb ihc =>
    unfold evalExprAvx2 at hv
    cases ha : evalExprAvx2 ops mode m a with
    | none => simp [ha] at hv
    | some va =>
      cases hb : evalExprAvx2 ops mode m b with
      | none => simp [ha, hb] at hv
      | some vb =>
        cases hc : evalExprAvx2 ops mode m c with
        | none => simp [ha, hb, hc] at hv
        | some vc =>
          simp [ha, hb, hc] at hv
          subst hv
          simp [evalExprScalarLane, iha ha, ihb hb, ihc hc, lowerMulAdd4_sound_all_modes]

/-- Crucial non-interference lemma for SLP loop vectorization:
    if `ExprSafeWrtDst dst e`, then storing to lane `j` of `dst` does NOT affect
    evaluating any distinct lane `k ≠ j` of `e`! -/
theorem evalExprScalarLane_store1_indep (ops : IeeeOps) (mode : FpMode)
    {m m' : Mem} {dst : Slice4} {j k : Lane} {val : F64Bits} {e : SlpExpr}
    (hne : j ≠ k)
    (hsafe : ExprSafeWrtDst dst e)
    (hs : store1 m dst.buf (dst.base + j.val) val = some m') :
    evalExprScalarLane ops mode m' k e = evalExprScalarLane ops mode m k e := by
  induction e with
  | const4 _ => rfl
  | load s =>
    unfold evalExprScalarLane
    have hdisj : dst.buf ≠ s.buf ∨ dst.base + j.val ≠ s.base + k.val := by
      rcases hsafe with hno | heq
      · exact noAlias_implies_lane_disjoint hno j k
      · subst heq
        exact Or.inr (by intro h; exact hne (Fin.ext (by omega)))
    exact load1_store1_disjoint hdisj hs
  | binop op e1 e2 ih1 ih2 =>
    rcases hsafe with ⟨hs1, hs2⟩
    simp only [evalExprScalarLane, ih1 hs1, ih2 hs2]
  | mulAdd a b c iha ihb ihc =>
    rcases hsafe with ⟨hsa, hsb, hsc⟩
    simp only [evalExprScalarLane, iha hsa, ihb hsb, ihc hsc]

/-- Sequential 4-lane scalar execution of `dst[base + k] := e[k]` for `k = 0, 1, 2, 3`,
    threading memory state `m → m1 → m2 → m3 → m4` through each scalar store. -/
def execScalar4 (ops : IeeeOps) (mode : FpMode) (dst : Slice4) (e : SlpExpr) (m : Mem) :
    Option Mem := do
  let x0 ← evalExprScalarLane ops mode m 0 e
  let m1 ← store1 m dst.buf dst.base x0
  let x1 ← evalExprScalarLane ops mode m1 1 e
  let m2 ← store1 m1 dst.buf (dst.base + 1) x1
  let x2 ← evalExprScalarLane ops mode m2 2 e
  let m3 ← store1 m2 dst.buf (dst.base + 2) x2
  let x3 ← evalExprScalarLane ops mode m3 3 e
  store1 m3 dst.buf (dst.base + 3) x3

/-- 4-wide AVX2 SLP-packed execution: evaluates `e` into a 256-bit `ymm` register
    on initial memory `m`, then commits all 4 lanes via a single `vstore4`. -/
def execAvx2Slp (ops : IeeeOps) (mode : FpMode) (dst : Slice4) (e : SlpExpr) (m : Mem) :
    Option Mem := do
  let v ← evalExprAvx2 ops mode m e
  vstore4 m dst.buf dst.base v

/-- Main End-to-End Soundness Theorem (`slp_avx2_fma_kernel_sound`):
    Under hoisted destination bounds (`InBounds4`), expression bounds (`ExprInBounds`),
    and zero-aliasing / in-place safety (`ExprSafeWrtDst`):
      1. Both `execAvx2Slp` and `execScalar4` succeed with zero memory traps.
      2. `execAvx2Slp` produces the exact bit-identical memory state as `execScalar4`.
      3. Every lane `k` of `dst` holds the exact scalar lane result in `m'`. -/
theorem slp_avx2_fma_kernel_sound (ops : IeeeOps) (mode : FpMode) (dst : Slice4) (e : SlpExpr)
    (m : Mem)
    (hdst : InBounds4 m dst.buf dst.base)
    (he : ExprInBounds m e)
    (hsafe : ExprSafeWrtDst dst e) :
    ∃ v m',
      evalExprAvx2 ops mode m e = some v ∧
      execAvx2Slp ops mode dst e m = some m' ∧
      execScalar4 ops mode dst e m = some m' ∧
      vload4 m' dst.buf dst.base = some v := by
  rcases (evalExprAvx2_some_iff_inBounds ops mode m e).mpr he with ⟨v, hv⟩
  rcases (vstore4_some_iff_inBounds4 m dst.buf dst.base v).mpr hdst with ⟨m', hm'⟩
  have hscalarStore : scalarStore4 m dst.buf dst.base v = some m' := by
    rw [← vstore4_eq_scalarStore4]; exact hm'
  unfold scalarStore4 at hscalarStore
  cases hs0 : store1 m dst.buf dst.base v.l0 with
  | none => simp [hs0] at hscalarStore
  | some m1 =>
    simp [hs0] at hscalarStore
    cases hs1 : store1 m1 dst.buf (dst.base + 1) v.l1 with
    | none => simp [hs1] at hscalarStore
    | some m2 =>
      simp [hs1] at hscalarStore
      cases hs2 : store1 m2 dst.buf (dst.base + 2) v.l2 with
      | none => simp [hs2] at hscalarStore
      | some m3 =>
        simp [hs2] at hscalarStore
        have hs0' : store1 m dst.buf (dst.base + (0 : Lane).val) v.l0 = some m1 := hs0
        have hs1' : store1 m1 dst.buf (dst.base + (1 : Lane).val) v.l1 = some m2 := hs1
        have hs2' : store1 m2 dst.buf (dst.base + (2 : Lane).val) v.l2 = some m3 := hs2
        have hl0 : evalExprScalarLane ops mode m 0 e = some v.l0 :=
          evalExprAvx2_lane_exact ops mode m e hv 0
        have hl1 : evalExprScalarLane ops mode m1 1 e = some v.l1 := by
          rw [evalExprScalarLane_store1_indep ops mode (by decide) hsafe hs0']
          exact evalExprAvx2_lane_exact ops mode m e hv 1
        have hl2 : evalExprScalarLane ops mode m2 2 e = some v.l2 := by
          rw [evalExprScalarLane_store1_indep ops mode (by decide) hsafe hs1']
          rw [evalExprScalarLane_store1_indep ops mode (by decide) hsafe hs0']
          exact evalExprAvx2_lane_exact ops mode m e hv 2
        have hl3 : evalExprScalarLane ops mode m3 3 e = some v.l3 := by
          rw [evalExprScalarLane_store1_indep ops mode (by decide) hsafe hs2']
          rw [evalExprScalarLane_store1_indep ops mode (by decide) hsafe hs1']
          rw [evalExprScalarLane_store1_indep ops mode (by decide) hsafe hs0']
          exact evalExprAvx2_lane_exact ops mode m e hv 3
        refine ⟨v, m', hv, ?_, ?_, vstore4_vload4_roundtrip hm'⟩
        · simp [execAvx2Slp, hv, hm']
        · simp [execScalar4, hl0, hs0, hl1, hs1, hl2, hs2, hl3, hscalarStore]

/-! ============================================================================
    Part 5: Multi-Statement SLP Block Composition & AXPY / In-Place Corollaries
    ============================================================================ -/

/-- A single 4-wide SLP assignment statement `dst := e`. -/
structure SlpStmt where
  dst  : Slice4
  expr : SlpExpr
  deriving DecidableEq, Repr

/-- Every statement in a block satisfies bounds safety and `ExprSafeWrtDst`
    (since `vstore4` preserves all buffer lengths, initial `InBounds4` suffices
    for the entire block). -/
def BlockValid (m : Mem) : List SlpStmt → Prop
  | [] => True
  | s :: rest =>
      InBounds4 m s.dst.buf s.dst.base ∧
      ExprInBounds m s.expr ∧
      ExprSafeWrtDst s.dst s.expr ∧
      BlockValid m rest

/-- Execute a block of 4-wide statements sequentially via scalar 4-lane loops. -/
def execScalarBlock (ops : IeeeOps) (mode : FpMode) : List SlpStmt → Mem → Option Mem
  | [], m => some m
  | s :: rest, m => do
      let m' ← execScalar4 ops mode s.dst s.expr m
      execScalarBlock ops mode rest m'

/-- Execute a block of 4-wide statements via AVX2 SLP-packed 256-bit instructions. -/
def execAvx2Block (ops : IeeeOps) (mode : FpMode) : List SlpStmt → Mem → Option Mem
  | [], m => some m
  | s :: rest, m => do
      let m' ← execAvx2Slp ops mode s.dst s.expr m
      execAvx2Block ops mode rest m'

/-- Helper: `vstore4` preserves `ExprInBounds` for any expression tree. -/
private theorem vstore4_preserves_exprInBounds {m m' : Mem} {buf : BufId} {base : Nat} {v : Vec4}
    (hs : vstore4 m buf base v = some m') (e : SlpExpr) :
    ExprInBounds m' e ↔ ExprInBounds m e := by
  induction e with
  | const4 _ => rfl
  | load s => exact vstore4_preserves_inBounds4 hs
  | binop _ e1 e2 ih1 ih2 => simp [ExprInBounds, ih1, ih2]
  | mulAdd a b c iha ihb ihc => simp [ExprInBounds, iha, ihb, ihc]

/-- Helper: `vstore4` preserves `BlockValid` for any remaining statement block. -/
private theorem vstore4_preserves_blockValid {m m' : Mem} {buf : BufId} {base : Nat} {v : Vec4}
    (hs : vstore4 m buf base v = some m') (blk : List SlpStmt) :
    BlockValid m' blk ↔ BlockValid m blk := by
  induction blk with
  | nil => rfl
  | cons s rest ih =>
    simp [BlockValid, vstore4_preserves_inBounds4 hs, vstore4_preserves_exprInBounds hs, ih]

/-- Multi-statement SLP block composition theorem: any valid sequence of 4-wide
    AVX2 SLP statements preserves bit-exact memory semantics and traps nowhere. -/
theorem slp_avx2_block_sound (ops : IeeeOps) (mode : FpMode) (blk : List SlpStmt) (m : Mem)
    (hvalid : BlockValid m blk) :
    ∃ m', execAvx2Block ops mode blk m = some m' ∧ execScalarBlock ops mode blk m = some m' := by
  induction blk generalizing m with
  | nil =>
    exact ⟨m, rfl, rfl⟩
  | cons s rest ih =>
    rcases hvalid with ⟨hdst, he, hsafe, hrest⟩
    rcases slp_avx2_fma_kernel_sound ops mode s.dst s.expr m hdst he hsafe with
      ⟨v, m1, hv, havx, hsc, _⟩
    have hm1Store : vstore4 m s.dst.buf s.dst.base v = some m1 := by
      simp [execAvx2Slp, hv] at havx
      exact havx
    have hrest' : BlockValid m1 rest := (vstore4_preserves_blockValid hm1Store rest).mpr hrest
    rcases ih m1 hrest' with ⟨m2, havx2, hsc2⟩
    exact ⟨m2, by simp [execAvx2Block, havx, havx2], by simp [execScalarBlock, hsc, hsc2]⟩

/-- Concrete Corollary 1 — Out-of-place 4-wide AXPY (`dst[i] = alpha * x[i] + y[i]`):
    under `NoAlias` preconditions and hoisted bounds, AVX2 SLP packing is bit-exact
    in both `strict` mode (using `vmulpd` + `vaddpd`) and `@approx` mode (using `vfmadd231pd`). -/
theorem axpy4_avx2_sound (ops : IeeeOps) (mode : FpMode) (alpha : F64Bits)
    (dst x y : Slice4) (m : Mem)
    (hdst : InBounds4 m dst.buf dst.base)
    (hx : InBounds4 m x.buf x.base)
    (hy : InBounds4 m y.buf y.base)
    (hno_x : NoAlias dst x)
    (hno_y : NoAlias dst y) :
    let e := SlpExpr.mulAdd (.splat alpha) (.load x) (.load y)
    ∃ m', execAvx2Slp ops mode dst e m = some m' ∧ execScalar4 ops mode dst e m = some m' := by
  intro e
  have he : ExprInBounds m e := ⟨trivial, hx, hy⟩
  have hsafe : ExprSafeWrtDst dst e := ⟨trivial, Or.inl hno_x, Or.inl hno_y⟩
  rcases slp_avx2_fma_kernel_sound ops mode dst e m hdst he hsafe with ⟨_, m', _, havx, hsc, _⟩
  exact ⟨m', havx, hsc⟩

/-- Concrete Corollary 2 — In-place 4-wide FMA accumulation (`acc[i] = a[i] * b[i] + acc[i]`):
    when `dst = acc` (exact in-place) and `a, b` are `NoAlias` with `acc`, AVX2 SLP
    packing with `vfmadd231pd` (under `@approx`) or `vmulpd + vaddpd` (under `strict`)
    is bit-exact with the 4-lane scalar loop. -/
theorem inplace_fma4_avx2_sound (ops : IeeeOps) (mode : FpMode)
    (acc a b : Slice4) (m : Mem)
    (hacc : InBounds4 m acc.buf acc.base)
    (ha : InBounds4 m a.buf a.base)
    (hb : InBounds4 m b.buf b.base)
    (hno_a : NoAlias acc a)
    (hno_b : NoAlias acc b) :
    let e := SlpExpr.mulAdd (.load a) (.load b) (.load acc)
    ∃ m', execAvx2Slp ops mode acc e m = some m' ∧ execScalar4 ops mode acc e m = some m' := by
  intro e
  have he : ExprInBounds m e := ⟨ha, hb, hacc⟩
  have hsafe : ExprSafeWrtDst acc e := ⟨Or.inl hno_a, Or.inl hno_b, Or.inr rfl⟩
  rcases slp_avx2_fma_kernel_sound ops mode acc e m hacc he hsafe with ⟨_, m', _, havx, hsc, _⟩
  exact ⟨m', havx, hsc⟩

/-! ============================================================================
    Part 6: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Witness `IeeeOps` modeling a concrete IEEE-754 non-contraction case:
    `fadd (fmul a b) c` rounds the intermediate product to `0` while fused `fma a b c`
    retains the exact residual `1`. -/
private def nonContractingOps : IeeeOps :=
  { fadd := fun x y => x + y
    fsub := fun x y => x - y
    fmul := fun x y => (x * y) >>> 1
    fma  := fun x y z => ((x * y) >>> 1) + z + 1 }

/-- Negative Control 1 — Missing `@approx` Gate:
    Emitting `vfmadd231pd` when `mode = .strict` violates exact IEEE-754 lane-wise
    semantics! There exist `ops, a, b, c` where `vfmadd231pd` disagrees with
    `lowerMulAdd4 ops .strict`. -/
theorem neg_strict_fma_contraction_unsound :
    ∃ (ops : IeeeOps) (a b c : Vec4),
      evalVfmadd231pd ops c a b ≠ lowerMulAdd4 ops .strict a b c := by
  refine ⟨nonContractingOps, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 1⟩, ⟨0, 0, 0, 0⟩, ?_⟩
  intro h
  have h0 := congrArg Vec4.l0 h
  simp [evalVfmadd231pd, lowerMulAdd4, evalVaddpd, evalVmulpd, nonContractingOps] at h0

/-- Concrete memory buffer for partial-aliasing counterexample:
    buffer 0 has length 8, initialized to `[1, 0, 0, 0, 0, 0, 0, 0]`. -/
private def aliasCounterMem : Mem :=
  fun id =>
    if id = 0 then
      some { len := 8, cells := fun i => if i = 0 then 1 else 0 }
    else none

/-- Simple exact integer-arithmetic `IeeeOps` for aliasing counterexample. -/
private def exactIntOps : IeeeOps :=
  { fadd := fun x y => x + y
    fsub := fun x y => x - y
    fmul := fun x y => x * y
    fma  := fun x y z => x * y + z }

/-- Negative Control 2 — Missing `NoAlias` Precondition (Partial Overlap):
    For `dst = (buf 0, base 1)` and `src = (buf 0, base 0)` (loop-carried recurrence
    `a[i+1] := a[i] + 1`), `NoAlias` and `dst = src` both fail.
    Scalar execution propagates `1 → 2 → 3 → 4 → 5`, whereas naive AVX2 packing
    reads stale zeros `[1, 0, 0, 0]` and writes `[2, 1, 1, 1]`, producing a different
    memory state (`execAvx2Slp ≠ execScalar4`). -/
theorem neg_partial_alias_slp_unsound :
    let dst : Slice4 := ⟨0, 1⟩
    let src : Slice4 := ⟨0, 0⟩
    let e : SlpExpr := .binop .vaddpd (.load src) (.splat 1)
    ¬ SlpSafeDstSrc dst src ∧
    execAvx2Slp exactIntOps .strict dst e aliasCounterMem ≠
    execScalar4 exactIntOps .strict dst e aliasCounterMem := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with (hne | h1 | h2) | heq
    · exact hne rfl
    · simp at h1
    · simp at h2
    · cases heq
  · intro h
    have hload := congrArg (fun om => om >>= fun m => load1 m 0 2) h
    have havx : (execAvx2Slp exactIntOps .strict ⟨0, 1⟩
        (.binop .vaddpd (.load ⟨0, 0⟩) (.splat 1)) aliasCounterMem >>= fun m => load1 m 0 2) =
        some 1 := rfl
    have hsc : (execScalar4 exactIntOps .strict ⟨0, 1⟩
        (.binop .vaddpd (.load ⟨0, 0⟩) (.splat 1)) aliasCounterMem >>= fun m => load1 m 0 2) =
        some 3 := rfl
    rw [havx, hsc] at hload
    cases hload

/-- Concrete memory buffer of length 3 (lanes 0, 1, 2 in-bounds; lane 3 out-of-bounds). -/
private def shortBufMem : Mem :=
  fun id =>
    if id = 0 then
      some { len := 3, cells := fun _ => 42 }
    else none

/-- Negative Control 3 — Out-of-Bounds Lane 3 Load Traps:
    When `base = 0` and `len = 3`, `vload4` fails closed (`none`) even though lanes
    0, 1, 2 are in-bounds. -/
theorem neg_oob_lane3_vload4_traps :
    ¬ InBounds4 shortBufMem 0 0 ∧
    vload4 shortBufMem 0 0 = none ∧
    scalarLoad4 shortBufMem 0 0 = none := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb, hlen⟩
    simp [shortBufMem] at hb
    subst hb
    simp at hlen
  · simp [vload4, shortBufMem]
  · rw [← vload4_eq_scalarLoad4]
    simp [vload4, shortBufMem]

/-- Negative Control 4 — Out-of-Bounds Lane 3 Store Traps Without Partial Mutation:
    When `base = 0` and `len = 3`, `vstore4` fails closed (`none`) with zero memory writes. -/
theorem neg_oob_lane3_vstore4_traps (v : Vec4) :
    vstore4 shortBufMem 0 0 v = none ∧
    scalarStore4 shortBufMem 0 0 v = none := by
  constructor
  · simp [vstore4, shortBufMem]
  · rw [← vstore4_eq_scalarStore4]
    simp [vstore4, shortBufMem]

/-! ============================================================================
    Part 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.SlpAvx2FmaSound.vec4_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vec4_ext

/-- info: 'ZedVerify.SlpAvx2FmaSound.vaddpd_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vaddpd_lane_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.vsubpd_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vsubpd_lane_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.vmulpd_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vmulpd_lane_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.avx2_binop_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.avx2_binop_lane_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.vfmadd231pd_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vfmadd231pd_lane_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.lowerMulAdd4_strict_bit_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.lowerMulAdd4_strict_bit_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.lowerMulAdd4_approx_eq_vfmadd231pd' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.lowerMulAdd4_approx_eq_vfmadd231pd

/-- info: 'ZedVerify.SlpAvx2FmaSound.lowerMulAdd4_sound_all_modes' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.lowerMulAdd4_sound_all_modes

/-- info: 'ZedVerify.SlpAvx2FmaSound.inBounds4_iff_all_lanes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.inBounds4_iff_all_lanes

/-- info: 'ZedVerify.SlpAvx2FmaSound.vload4_some_iff_inBounds4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vload4_some_iff_inBounds4

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_some_iff_inBounds4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_some_iff_inBounds4

/-- info: 'ZedVerify.SlpAvx2FmaSound.vload4_eq_scalarLoad4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vload4_eq_scalarLoad4

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_eq_scalarStore4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_eq_scalarStore4

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_preserves_other_buf' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_preserves_other_buf

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_preserves_outside_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_preserves_outside_range

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_preserves_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_preserves_len

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_vload4_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_vload4_roundtrip

/-- info: 'ZedVerify.SlpAvx2FmaSound.noAlias_symm' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.noAlias_symm

/-- info: 'ZedVerify.SlpAvx2FmaSound.noAlias_implies_lane_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.noAlias_implies_lane_disjoint

/-- info: 'ZedVerify.SlpAvx2FmaSound.load1_store1_disjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.load1_store1_disjoint

/-- info: 'ZedVerify.SlpAvx2FmaSound.vload4_vstore4_noAlias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vload4_vstore4_noAlias

/-- info: 'ZedVerify.SlpAvx2FmaSound.vstore4_comm_noAlias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.vstore4_comm_noAlias

/-- info: 'ZedVerify.SlpAvx2FmaSound.evalExprAvx2_some_iff_inBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.evalExprAvx2_some_iff_inBounds

/-- info: 'ZedVerify.SlpAvx2FmaSound.evalExprAvx2_lane_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.evalExprAvx2_lane_exact

/-- info: 'ZedVerify.SlpAvx2FmaSound.evalExprScalarLane_store1_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.evalExprScalarLane_store1_indep

/-- info: 'ZedVerify.SlpAvx2FmaSound.slp_avx2_fma_kernel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.slp_avx2_fma_kernel_sound

/-- info: 'ZedVerify.SlpAvx2FmaSound.slp_avx2_block_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.slp_avx2_block_sound

/-- info: 'ZedVerify.SlpAvx2FmaSound.axpy4_avx2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.axpy4_avx2_sound

/-- info: 'ZedVerify.SlpAvx2FmaSound.inplace_fma4_avx2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.inplace_fma4_avx2_sound

/-- info: 'ZedVerify.SlpAvx2FmaSound.neg_strict_fma_contraction_unsound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.neg_strict_fma_contraction_unsound

/-- info: 'ZedVerify.SlpAvx2FmaSound.neg_partial_alias_slp_unsound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.neg_partial_alias_slp_unsound

/-- info: 'ZedVerify.SlpAvx2FmaSound.neg_oob_lane3_vload4_traps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.neg_oob_lane3_vload4_traps

/-- info: 'ZedVerify.SlpAvx2FmaSound.neg_oob_lane3_vstore4_traps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpAvx2FmaSound.neg_oob_lane3_vstore4_traps

end ZedVerify.SlpAvx2FmaSound
