/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4-Lane Independent-Output Strict IEEE-754 AVX2 Vectorization Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StrictIeeeSimdMultilaneSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) formally proving that 4-lane
  independent-output AVX2 vectorization (`vmovupd` / `vbroadcastsd` / `vmulpd` /
  `vaddpd` over 4 independent lanes preserving exact per-lane left-to-right order
  with zero FMA contraction) is bit-for-bit identical to 4 scalar IEEE-754
  executions:

    Part 1 — Exact IEEE-754 binary64 Bit-Pattern Model, 256-bit `Ymm` & Strict AVX2 Ops
      - `ymm_ext`, `ymm_get_ofFn`
      - `vbroadcastsd_lane_exact`
      - `vaddpd_lane_exact`, `vsubpd_lane_exact`, `vmulpd_lane_exact`
      - `strict_mul_add_lane_exact` (zero FMA contraction: two separate IEEE-754 roundings)
      - `lowerMulAdd4_strict_bit_exact`

    Part 2 — Flat Buffer Memory Model, 256-bit `vmovupd` Load/Store & Slice Disjointness
      - `inBounds4_iff_all_lanes`
      - `vmovupdLoad_some_iff`, `vmovupdStore_some_iff`
      - `vmovupdLoad_eq_four_scalar_loads`
      - `vmovupdStore_eq_four_scalar_stores`
      - `vmovupdStore_preserves_len`
      - `vmovupdStore_preserves_disjoint_slot`
      - `vmovupdStore_preserves_disjoint_load`
      - `vmovupdStore_comm_disjoint`
      - `vmovupdStore_vmovupdLoad_roundtrip`

    Part 3 — Operational Semantics: Scalar Machine vs. 4-Lane Strict AVX2 Machine
      - Small-step / big-step operational semantics for `ScalarInst` (`movsdLoad`,
        `movsdStore`, `movsdConst`, `addsd`, `subsd`, `mulsd`) and strict `Avx2Inst`
        (`vmovupdLoad`, `vmovupdStore`, `vbroadcastsdMem`, `vbroadcastsdConst`,
        `vaddpd`, `vsubpd`, `vmulpd` — zero FMA instructions)
      - `LaneIndependentProg`: independent-output & same-slice non-aliasing invariant
      - `execAvx2Inst_eq_four_scalar_insts` (single-instruction lockstep equivalence)
      - `execScalarInst_comm_prog` (lane `k1` instruction commutes past lane `k2` program)
      - `execAvx2Prog_eq_four_scalar_runs` (MAIN THEOREM: full 4-lane AVX2 program
        execution is bit-for-bit identical in memory and all 4 per-lane register files
        to 4 sequential scalar IEEE-754 executions)
      - `execAvx2Prog_independent_outputs_sound` (corollary for strictly disjoint outputs)

    Part 4 — Exact Per-Lane Left-to-Right Order & `N = 4*q + r` Vector+Epilogue Loops
      - `foldl_strict_vec4_lane_exact` (arbitrary-length left-to-right `vbroadcastsd` +
        `vmulpd` + `vaddpd` chain preserves exact per-lane left-to-right order)
      - `axpy4_avx2_strict_bit_exact` (concrete 4-lane AXPY `y[i] = a * x[i] + y[i]`)
      - `affine4_avx2_strict_bit_exact` (concrete 4-lane out-of-place `z[i] = a * x[i] + b * y[i]`)
      - `loop4_with_epilogue_bit_exact` (`N = 4*q + r` vector body + scalar epilogue
        equals `N` scalar IEEE-754 iterations bit-for-bit)

    Part 5 — Exact IEEE-754 binary64 RNE Evaluator & Fail-Closed Negative Controls (`¬...`)
      - `neg_ctrl_fma_contraction_diverges_ieee754` (exact binary64 witness:
        `(1 + 2^-52) * (1 + 2^-52) + (-(1 + 2^-51))`: strict = `+0.0`, FMA = `2^-104`)
      - `neg_ctrl_fma_contraction_not_bit_exact` (`¬ ∀ alu a b c, ...`)
      - `neg_ctrl_reassoc_breaks_left_to_right_ieee754` (exact binary64 witness:
        `(-2^53 + 2^53) + 1.0 = 1.0` vs `-2^53 + (2^53 + 1.0) = 0.0`)
      - `neg_ctrl_reassoc_not_bit_exact` (`¬ ∀ alu a b c, ...`)
      - `neg_ctrl_partial_alias_breaks_multilane` (shifted overlap `base + 1` diverges)
      - `neg_ctrl_broadcast_alias_breaks_multilane` (store overwriting broadcast slot diverges)
      - `neg_ctrl_oob_lane3_vmovupd_traps` (lane 3 out-of-bounds traps fail-closed)

    Part 6 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StrictIeeeSimdMultilaneSound.lean
-/

namespace ZedVerify.StrictIeeeSimdMultilaneSound

/-! ============================================================================
    Part 1: Exact IEEE-754 binary64 Bit-Pattern Model, 256-bit `Ymm` & Strict Ops
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (sign, exponent, significand,
    including `-0.0`, subnormals, `±∞`, and quiet/signaling NaN payloads). -/
abbrev F64Bits := BitVec 64

/-- Abstract strict IEEE-754 binary64 ALU operating on exact 64-bit bit patterns.
    No algebraic laws (associativity, distributivity, FMA contraction) are assumed. -/
structure Ieee754Alu where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits
  fma  : F64Bits → F64Bits → F64Bits → F64Bits

/-- The 4 independent 64-bit lanes of a 256-bit AVX2 `ymm` register. -/
inductive Lane where
  | l0
  | l1
  | l2
  | l3
  deriving DecidableEq, Repr

/-- Zero-based element index (`0, 1, 2, 3`) of a lane. -/
def Lane.toNat : Lane → Nat
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

/-- Byte offset (`0, 8, 16, 24`) of a 64-bit `f64` lane inside a 256-bit vector. -/
def Lane.byteOffset (k : Lane) : Nat := k.toNat * 8

theorem lane_toNat_lt_four (k : Lane) : k.toNat < 4 := by
  cases k <;> decide

theorem lane_toNat_injective {k1 k2 : Lane} (h : k1.toNat = k2.toNat) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [Lane.toNat] at h ⊢

/-- 256-bit AVX2 vector register (`ymm`) holding four `F64Bits` lanes. -/
structure Ymm where
  v0 : F64Bits
  v1 : F64Bits
  v2 : F64Bits
  v3 : F64Bits
  deriving DecidableEq, Repr

/-- Extract lane `k` from a 256-bit `Ymm` register. -/
def Ymm.get (v : Ymm) : Lane → F64Bits
  | .l0 => v.v0
  | .l1 => v.v1
  | .l2 => v.v2
  | .l3 => v.v3

/-- Construct a 256-bit `Ymm` register from a lane function. -/
def Ymm.ofFn (f : Lane → F64Bits) : Ymm :=
  { v0 := f .l0, v1 := f .l1, v2 := f .l2, v3 := f .l3 }

theorem ymm_ext {a b : Ymm} (h : ∀ k : Lane, a.get k = b.get k) : a = b := by
  cases a
  cases b
  have h0 := h .l0
  have h1 := h .l1
  have h2 := h .l2
  have h3 := h .l3
  simp only [Ymm.get] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rfl

theorem ymm_get_ofFn (f : Lane → F64Bits) (k : Lane) :
    (Ymm.ofFn f).get k = f k := by
  cases k <;> rfl

/-- AVX2 `vbroadcastsd ymm, m64/xmm`: broadcast one scalar `f64` bit pattern to all 4 lanes. -/
def evalVbroadcastsd (x : F64Bits) : Ymm :=
  { v0 := x, v1 := x, v2 := x, v3 := x }

/-- AVX2 `vaddpd ymm, ymm, ymm`: 4-lane strict IEEE-754 `fadd`. -/
def evalVaddpd (alu : Ieee754Alu) (a b : Ymm) : Ymm :=
  { v0 := alu.fadd a.v0 b.v0
    v1 := alu.fadd a.v1 b.v1
    v2 := alu.fadd a.v2 b.v2
    v3 := alu.fadd a.v3 b.v3 }

/-- AVX2 `vsubpd ymm, ymm, ymm`: 4-lane strict IEEE-754 `fsub`. -/
def evalVsubpd (alu : Ieee754Alu) (a b : Ymm) : Ymm :=
  { v0 := alu.fsub a.v0 b.v0
    v1 := alu.fsub a.v1 b.v1
    v2 := alu.fsub a.v2 b.v2
    v3 := alu.fsub a.v3 b.v3 }

/-- AVX2 `vmulpd ymm, ymm, ymm`: 4-lane strict IEEE-754 `fmul`. -/
def evalVmulpd (alu : Ieee754Alu) (a b : Ymm) : Ymm :=
  { v0 := alu.fmul a.v0 b.v0
    v1 := alu.fmul a.v1 b.v1
    v2 := alu.fmul a.v2 b.v2
    v3 := alu.fmul a.v3 b.v3 }

/-- FMA3 `vfmadd231pd ymm, ymm, ymm`: 4-lane fused multiply-add (forbidden under strict IEEE). -/
def evalVfmadd231pd (alu : Ieee754Alu) (a b c : Ymm) : Ymm :=
  { v0 := alu.fma a.v0 b.v0 c.v0
    v1 := alu.fma a.v1 b.v1 c.v1
    v2 := alu.fma a.v2 b.v2 c.v2
    v3 := alu.fma a.v3 b.v3 c.v3 }

/-- Scalar strict IEEE-754 multiply-add: two separate roundings, zero FMA contraction. -/
def evalScalarStrictMulAdd (alu : Ieee754Alu) (a b c : F64Bits) : F64Bits :=
  alu.fadd (alu.fmul a b) c

/-- Policy-gated 4-lane multiply-add lowering: when `strictIeee = true`, emits separate
    `vmulpd` followed by `vaddpd` with zero FMA contraction. -/
def lowerMulAdd4 (alu : Ieee754Alu) (strictIeee : Bool) (a b c : Ymm) : Ymm :=
  if strictIeee then
    evalVaddpd alu (evalVmulpd alu a b) c
  else
    evalVfmadd231pd alu a b c

theorem vbroadcastsd_lane_exact (x : F64Bits) (k : Lane) :
    (evalVbroadcastsd x).get k = x := by
  cases k <;> rfl

theorem vaddpd_lane_exact (alu : Ieee754Alu) (a b : Ymm) (k : Lane) :
    (evalVaddpd alu a b).get k = alu.fadd (a.get k) (b.get k) := by
  cases k <;> rfl

theorem vsubpd_lane_exact (alu : Ieee754Alu) (a b : Ymm) (k : Lane) :
    (evalVsubpd alu a b).get k = alu.fsub (a.get k) (b.get k) := by
  cases k <;> rfl

theorem vmulpd_lane_exact (alu : Ieee754Alu) (a b : Ymm) (k : Lane) :
    (evalVmulpd alu a b).get k = alu.fmul (a.get k) (b.get k) := by
  cases k <;> rfl

theorem strict_mul_add_lane_exact (alu : Ieee754Alu) (a b c : Ymm) (k : Lane) :
    (evalVaddpd alu (evalVmulpd alu a b) c).get k =
      evalScalarStrictMulAdd alu (a.get k) (b.get k) (c.get k) := by
  cases k <;> rfl

theorem lowerMulAdd4_strict_bit_exact (alu : Ieee754Alu) (a b c : Ymm) (k : Lane) :
    (lowerMulAdd4 alu true a b c).get k =
      evalScalarStrictMulAdd alu (a.get k) (b.get k) (c.get k) := by
  cases k <;> rfl

/-! ============================================================================
    Part 2: Flat Buffer Memory Model, 256-bit `vmovupd` Load/Store & Disjointness
    ============================================================================ -/

/-- Logical buffer identifier (each buffer holds `len b` contiguous 64-bit `f64` elements). -/
abbrev BufId := Nat

/-- Flat buffer-indexed memory state with exact per-buffer bounds. -/
structure Mem where
  len  : BufId → Nat
  data : BufId → Nat → F64Bits

theorem mem_ext {m1 m2 : Mem}
    (hlen : ∀ b, m1.len b = m2.len b)
    (hdata : ∀ b i, m1.data b i = m2.data b i) : m1 = m2 := by
  cases m1
  cases m2
  simp only [Mem.mk.injEq]
  exact ⟨funext hlen, funext (fun b => funext (fun i => hdata b i))⟩

/-- Scalar 64-bit load (`vmovsd xmm, [buf + idx*8]`): traps (`none`) if out of bounds. -/
def load1 (m : Mem) (b : BufId) (idx : Nat) : Option F64Bits :=
  if idx < m.len b then some (m.data b idx) else none

/-- Scalar 64-bit store (`vmovsd [buf + idx*8], xmm`): traps (`none`) if out of bounds. -/
def store1 (m : Mem) (b : BufId) (idx : Nat) (v : F64Bits) : Option Mem :=
  if idx < m.len b then
    some { len := m.len
           data := fun b' i' => if b' = b ∧ i' = idx then v else m.data b' i' }
  else
    none

/-- Hoisted 4-lane contiguous bounds predicate: `[base, base + 3]` is in bounds of `b`. -/
def inBounds4 (m : Mem) (b : BufId) (base : Nat) : Prop :=
  base + 3 < m.len b

instance (m : Mem) (b : BufId) (base : Nat) : Decidable (inBounds4 m b base) :=
  inferInstanceAs (Decidable (base + 3 < m.len b))

/-- 256-bit AVX2 contiguous load (`vmovupd ymm, [buf + base*8]`): loads 4 contiguous `f64`
    lanes `[base, base+1, base+2, base+3]`, trapping (`none`) unless all 4 are in bounds. -/
def vmovupdLoad (m : Mem) (b : BufId) (base : Nat) : Option Ymm :=
  if base + 3 < m.len b then
    some { v0 := m.data b base
           v1 := m.data b (base + 1)
           v2 := m.data b (base + 2)
           v3 := m.data b (base + 3) }
  else
    none

/-- 256-bit AVX2 contiguous store (`vmovupd [buf + base*8], ymm`): writes 4 contiguous `f64`
    lanes `[base, base+1, base+2, base+3]`, trapping (`none`) unless all 4 are in bounds. -/
def vmovupdStore (m : Mem) (b : BufId) (base : Nat) (v : Ymm) : Option Mem :=
  if base + 3 < m.len b then
    some { len := m.len
           data := fun b' i' =>
             if b' = b ∧ i' = base then v.v0
             else if b' = b ∧ i' = base + 1 then v.v1
             else if b' = b ∧ i' = base + 2 then v.v2
             else if b' = b ∧ i' = base + 3 then v.v3
             else m.data b' i' }
  else
    none

/-- Four sequential scalar stores at `base + 0, base + 1, base + 2, base + 3`. -/
def scalarStore4 (m : Mem) (b : BufId) (base : Nat) (v : Ymm) : Option Mem :=
  (store1 m b base v.v0).bind fun m0 =>
  (store1 m0 b (base + 1) v.v1).bind fun m1 =>
  (store1 m1 b (base + 2) v.v2).bind fun m2 =>
  store1 m2 b (base + 3) v.v3

/-- Four sequential scalar loads at `base + 0, base + 1, base + 2, base + 3`. -/
def scalarLoad4 (m : Mem) (b : BufId) (base : Nat) : Option Ymm :=
  (load1 m b base).bind fun x0 =>
  (load1 m b (base + 1)).bind fun x1 =>
  (load1 m b (base + 2)).bind fun x2 =>
  (load1 m b (base + 3)).bind fun x3 =>
  some { v0 := x0, v1 := x1, v2 := x2, v3 := x3 }

/-- Disjointness between a 4-element contiguous slice `(b1, [base1..base1+3])`
    and a single scalar slot `(b2, idx2)`. -/
def DisjointFromSlot (b1 : BufId) (base1 : Nat) (b2 : BufId) (idx2 : Nat) : Prop :=
  b1 ≠ b2 ∨ idx2 < base1 ∨ base1 + 4 ≤ idx2

/-- Disjointness between two 4-element contiguous slices. -/
def DisjointSlice (b1 : BufId) (base1 : Nat) (b2 : BufId) (base2 : Nat) : Prop :=
  b1 ≠ b2 ∨ base1 + 4 ≤ base2 ∨ base2 + 4 ≤ base1

theorem inBounds4_iff_all_lanes (m : Mem) (b : BufId) (base : Nat) :
    inBounds4 m b base ↔ ∀ k : Lane, base + k.toNat < m.len b := by
  constructor
  · intro h k
    have hk := lane_toNat_lt_four k
    unfold inBounds4 at h
    omega
  · intro h
    have h3 := h .l3
    simpa [inBounds4, Lane.toNat] using h3

theorem vmovupdLoad_some_iff (m : Mem) (b : BufId) (base : Nat) :
    (∃ v, vmovupdLoad m b base = some v) ↔ inBounds4 m b base := by
  unfold vmovupdLoad inBounds4
  split
  · rename_i h
    constructor
    · intro _; exact h
    · intro _; exact ⟨_, rfl⟩
  · rename_i h
    constructor
    · intro ⟨_, heq⟩; cases heq
    · intro hb; exact absurd hb h

theorem vmovupdStore_some_iff (m : Mem) (b : BufId) (base : Nat) (v : Ymm) :
    (∃ m', vmovupdStore m b base v = some m') ↔ inBounds4 m b base := by
  unfold vmovupdStore inBounds4
  split
  · rename_i h
    constructor
    · intro _; exact h
    · intro _; exact ⟨_, rfl⟩
  · rename_i h
    constructor
    · intro ⟨_, heq⟩; cases heq
    · intro hb; exact absurd hb h

theorem vmovupdLoad_eq_four_scalar_loads (m : Mem) (b : BufId) (base : Nat) :
    vmovupdLoad m b base = scalarLoad4 m b base := by
  unfold vmovupdLoad scalarLoad4 load1
  by_cases h3 : base + 3 < m.len b
  · have h0 : base < m.len b := by omega
    have h1 : base + 1 < m.len b := by omega
    have h2 : base + 2 < m.len b := by omega
    simp [h0, h1, h2, h3]
  · simp only [h3, ↓reduceIte]
    by_cases h0 : base < m.len b
    · by_cases h1 : base + 1 < m.len b
      · by_cases h2 : base + 2 < m.len b
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
      · simp [h0, h1]
    · simp [h0]

theorem store1_preserves_len {m m' : Mem} {b : BufId} {idx : Nat} {v : F64Bits}
    (h : store1 m b idx v = some m') : m'.len = m.len := by
  unfold store1 at h
  split at h
  · injection h with h'
    subst h'
    rfl
  · cases h

theorem vmovupdStore_preserves_len {m m' : Mem} {b : BufId} {base : Nat} {v : Ymm}
    (h : vmovupdStore m b base v = some m') : m'.len = m.len := by
  unfold vmovupdStore at h
  split at h
  · injection h with h'
    subst h'
    rfl
  · cases h

theorem vmovupdStore_eq_four_scalar_stores (m : Mem) (b : BufId) (base : Nat) (v : Ymm) :
    vmovupdStore m b base v = scalarStore4 m b base v := by
  unfold vmovupdStore scalarStore4 store1
  by_cases h3 : base + 3 < m.len b
  · have h0 : base < m.len b := by omega
    have h1 : base + 1 < m.len b := by omega
    have h2 : base + 2 < m.len b := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte, Option.bind_some]
    congr 1
    apply mem_ext
    · intro b'; rfl
    · intro b' i'
      by_cases hb : b' = b
      · subst hb
        by_cases hi0 : i' = base
        · subst hi0; simp
        · by_cases hi1 : i' = base + 1
          · subst hi1; simp
          · by_cases hi2 : i' = base + 2
            · subst hi2; simp
            · by_cases hi3 : i' = base + 3
              · subst hi3; simp
              · simp [hi0, hi1, hi2, hi3]
      · simp [hb]
  · simp only [h3, ↓reduceIte]
    by_cases h0 : base < m.len b
    · by_cases h1 : base + 1 < m.len b
      · by_cases h2 : base + 2 < m.len b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2]
      · simp [h0, h1]
    · simp [h0]

theorem vmovupdStore_preserves_disjoint_slot {m m' : Mem} {b sb : BufId} {base sidx : Nat}
    {v : Ymm}
    (hst : vmovupdStore m b base v = some m')
    (hdisj : DisjointFromSlot b base sb sidx) :
    load1 m' sb sidx = load1 m sb sidx := by
  unfold vmovupdStore at hst
  split at hst
  · injection hst with h'
    subst h'
    unfold load1
    simp only
    split
    · congr 1
      rcases hdisj with hne | hlt | hge
      · have hne' : sb ≠ b := Ne.symm hne
        simp [hne']
      · have h0 : sidx ≠ base := by omega
        have h1 : sidx ≠ base + 1 := by omega
        have h2 : sidx ≠ base + 2 := by omega
        have h3 : sidx ≠ base + 3 := by omega
        simp [h0, h1, h2, h3]
      · have h0 : sidx ≠ base := by omega
        have h1 : sidx ≠ base + 1 := by omega
        have h2 : sidx ≠ base + 2 := by omega
        have h3 : sidx ≠ base + 3 := by omega
        simp [h0, h1, h2, h3]
    · rfl
  · cases hst

theorem vmovupdStore_preserves_disjoint_load {m m' : Mem} {b1 b2 : BufId} {base1 base2 : Nat}
    {v : Ymm}
    (hst : vmovupdStore m b1 base1 v = some m')
    (hdisj : DisjointSlice b1 base1 b2 base2) :
    vmovupdLoad m' b2 base2 = vmovupdLoad m b2 base2 := by
  rw [vmovupdLoad_eq_four_scalar_loads, vmovupdLoad_eq_four_scalar_loads]
  unfold scalarLoad4
  have hslot : ∀ k : Nat, k < 4 → DisjointFromSlot b1 base1 b2 (base2 + k) := by
    intro k hk
    rcases hdisj with hne | hle1 | hle2
    · exact Or.inl hne
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  have h0 : DisjointFromSlot b1 base1 b2 base2 := by
    simpa using hslot 0 (by omega)
  rw [vmovupdStore_preserves_disjoint_slot hst h0,
      vmovupdStore_preserves_disjoint_slot hst (hslot 1 (by omega)),
      vmovupdStore_preserves_disjoint_slot hst (hslot 2 (by omega)),
      vmovupdStore_preserves_disjoint_slot hst (hslot 3 (by omega))]

theorem vmovupdStore_comm_disjoint {m : Mem} {b1 b2 : BufId} {base1 base2 : Nat}
    {v1 v2 : Ymm}
    (hdisj : DisjointSlice b1 base1 b2 base2) :
    ((vmovupdStore m b1 base1 v1).bind fun m1 => vmovupdStore m1 b2 base2 v2) =
    ((vmovupdStore m b2 base2 v2).bind fun m2 => vmovupdStore m2 b1 base1 v1) := by
  unfold vmovupdStore
  by_cases h1 : base1 + 3 < m.len b1 <;> by_cases h2 : base2 + 3 < m.len b2
  · simp only [h1, h2, ↓reduceIte, Option.bind_some]
    congr 1
    apply mem_ext
    · intro b; rfl
    · intro b i
      rcases hdisj with hne | hle1 | hle2
      · by_cases hb1 : b = b1
        · subst hb1
          simp [hne]
        · simp [hb1]
      · by_cases hb1 : b = b1
        · subst hb1
          by_cases hb2 : b = b2
          · subst hb2
            by_cases hi1 : i < base1 + 4
            · have hn0 : i ≠ base2 := by omega
              have hn1 : i ≠ base2 + 1 := by omega
              have hn2 : i ≠ base2 + 2 := by omega
              have hn3 : i ≠ base2 + 3 := by omega
              simp [hn0, hn1, hn2, hn3]
            · have hm0 : i ≠ base1 := by omega
              have hm1 : i ≠ base1 + 1 := by omega
              have hm2 : i ≠ base1 + 2 := by omega
              have hm3 : i ≠ base1 + 3 := by omega
              simp [hm0, hm1, hm2, hm3]
          · simp [hb2]
        · simp [hb1]
      · by_cases hb1 : b = b1
        · subst hb1
          by_cases hb2 : b = b2
          · subst hb2
            by_cases hi2 : i < base2 + 4
            · have hm0 : i ≠ base1 := by omega
              have hm1 : i ≠ base1 + 1 := by omega
              have hm2 : i ≠ base1 + 2 := by omega
              have hm3 : i ≠ base1 + 3 := by omega
              simp [hm0, hm1, hm2, hm3]
            · have hn0 : i ≠ base2 := by omega
              have hn1 : i ≠ base2 + 1 := by omega
              have hn2 : i ≠ base2 + 2 := by omega
              have hn3 : i ≠ base2 + 3 := by omega
              simp [hn0, hn1, hn2, hn3]
          · simp [hb2]
        · simp [hb1]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem vmovupdStore_vmovupdLoad_roundtrip {m m' : Mem} {b : BufId} {base : Nat} {v : Ymm}
    (hst : vmovupdStore m b base v = some m') :
    vmovupdLoad m' b base = some v := by
  unfold vmovupdStore at hst
  split at hst
  · rename_i hb
    injection hst with h'
    subst h'
    unfold vmovupdLoad
    simp only [hb, ↓reduceIte]
    cases v
    simp
  · cases hst

/-! ============================================================================
    Part 3: Operational Semantics — Scalar Machine vs. 4-Lane Strict AVX2 Machine
    ============================================================================ -/

/-- Register identifier (`0, 1, ..., 15` for `xmm0..xmm15` / `ymm0..ymm15`). -/
abbrev Reg := Nat

/-- Update a register file at register `r`. -/
def setReg {α : Type} (rf : Reg → α) (r : Reg) (v : α) : Reg → α :=
  fun r' => if r' = r then v else rf r'

/-- Scalar x86-64/SSE2 strict IEEE-754 instruction set. -/
inductive ScalarInst where
  | movsdLoad  (dst : Reg) (buf : BufId) (idx : Nat)
  | movsdStore (buf : BufId) (idx : Nat) (src : Reg)
  | movsdConst (dst : Reg) (bits : F64Bits)
  | addsd      (dst src1 src2 : Reg)
  | subsd      (dst src1 src2 : Reg)
  | mulsd      (dst src1 src2 : Reg)
  deriving DecidableEq, Repr

/-- Scalar machine state: scalar register file `xmm` + flat memory `mem`. -/
structure ScalarState where
  xmm : Reg → F64Bits
  mem : Mem

/-- Single-step operational semantics of `ScalarInst`. -/
def execScalarInst (alu : Ieee754Alu) (s : ScalarState) : ScalarInst → Option ScalarState
  | .movsdLoad dst buf idx =>
      (load1 s.mem buf idx).bind fun x => some { s with xmm := setReg s.xmm dst x }
  | .movsdStore buf idx src =>
      (store1 s.mem buf idx (s.xmm src)).bind fun m' => some { s with mem := m' }
  | .movsdConst dst bits =>
      some { s with xmm := setReg s.xmm dst bits }
  | .addsd dst src1 src2 =>
      some { s with xmm := setReg s.xmm dst (alu.fadd (s.xmm src1) (s.xmm src2)) }
  | .subsd dst src1 src2 =>
      some { s with xmm := setReg s.xmm dst (alu.fsub (s.xmm src1) (s.xmm src2)) }
  | .mulsd dst src1 src2 =>
      some { s with xmm := setReg s.xmm dst (alu.fmul (s.xmm src1) (s.xmm src2)) }

/-- Big-step operational semantics of a scalar program (strict sequential order). -/
def execScalarProg (alu : Ieee754Alu) (s : ScalarState) : List ScalarInst → Option ScalarState
  | [] => some s
  | inst :: rest => (execScalarInst alu s inst).bind fun s' => execScalarProg alu s' rest

/-- 4-lane strict IEEE-754 AVX2 instruction set (`vmovupd`, `vbroadcastsd`, `vmulpd`,
    `vaddpd`, `vsubpd`). Note: zero FMA instructions exist in this strict ISA subset. -/
inductive Avx2Inst where
  | vmovupdLoad       (dst : Reg) (buf : BufId) (base : Nat)
  | vmovupdStore      (buf : BufId) (base : Nat) (src : Reg)
  | vbroadcastsdMem   (dst : Reg) (buf : BufId) (idx : Nat)
  | vbroadcastsdConst (dst : Reg) (bits : F64Bits)
  | vaddpd            (dst src1 src2 : Reg)
  | vsubpd            (dst src1 src2 : Reg)
  | vmulpd            (dst src1 src2 : Reg)
  deriving DecidableEq, Repr

/-- 4-lane AVX2 machine state: 256-bit register file `ymm` + flat memory `mem`. -/
structure Avx2State where
  ymm : Reg → Ymm
  mem : Mem

/-- Single-step operational semantics of `Avx2Inst`. -/
def execAvx2Inst (alu : Ieee754Alu) (s : Avx2State) : Avx2Inst → Option Avx2State
  | .vmovupdLoad dst buf base =>
      (vmovupdLoad s.mem buf base).bind fun v => some { s with ymm := setReg s.ymm dst v }
  | .vmovupdStore buf base src =>
      (vmovupdStore s.mem buf base (s.ymm src)).bind fun m' => some { s with mem := m' }
  | .vbroadcastsdMem dst buf idx =>
      (load1 s.mem buf idx).bind fun x =>
        some { s with ymm := setReg s.ymm dst (evalVbroadcastsd x) }
  | .vbroadcastsdConst dst bits =>
      some { s with ymm := setReg s.ymm dst (evalVbroadcastsd bits) }
  | .vaddpd dst src1 src2 =>
      some { s with ymm := setReg s.ymm dst (evalVaddpd alu (s.ymm src1) (s.ymm src2)) }
  | .vsubpd dst src1 src2 =>
      some { s with ymm := setReg s.ymm dst (evalVsubpd alu (s.ymm src1) (s.ymm src2)) }
  | .vmulpd dst src1 src2 =>
      some { s with ymm := setReg s.ymm dst (evalVmulpd alu (s.ymm src1) (s.ymm src2)) }

/-- Big-step operational semantics of a 4-lane AVX2 program. -/
def execAvx2Prog (alu : Ieee754Alu) (s : Avx2State) : List Avx2Inst → Option Avx2State
  | [] => some s
  | inst :: rest => (execAvx2Inst alu s inst).bind fun s' => execAvx2Prog alu s' rest

/-- Exact scalarization of a 4-lane AVX2 instruction for lane `k ∈ {l0, l1, l2, l3}`. -/
def scalarizeInst (k : Lane) : Avx2Inst → ScalarInst
  | .vmovupdLoad dst buf base   => .movsdLoad dst buf (base + k.toNat)
  | .vmovupdStore buf base src  => .movsdStore buf (base + k.toNat) src
  | .vbroadcastsdMem dst buf i  => .movsdLoad dst buf i
  | .vbroadcastsdConst dst bits => .movsdConst dst bits
  | .vaddpd dst s1 s2           => .addsd dst s1 s2
  | .vsubpd dst s1 s2           => .subsd dst s1 s2
  | .vmulpd dst s1 s2           => .mulsd dst s1 s2

/-- Exact scalarization of a 4-lane AVX2 program for lane `k`, preserving exact
    instruction-by-instruction left-to-right order. -/
def scalarizeProg (k : Lane) (prog : List Avx2Inst) : List ScalarInst :=
  prog.map (scalarizeInst k)

/-- Extract lane `k`'s scalar register file from an AVX2 register file. -/
def projectLaneRegs (ymm : Reg → Ymm) (k : Lane) : Reg → F64Bits :=
  fun r => (ymm r).get k

/-- Result of running all 4 scalar lanes sequentially (`l0`, then `l1`, then `l2`, then `l3`),
    threading shared memory `mem` while giving each lane its own scalar register file. -/
structure FourLaneScalarResult where
  xmm0 : Reg → F64Bits
  xmm1 : Reg → F64Bits
  xmm2 : Reg → F64Bits
  xmm3 : Reg → F64Bits
  mem  : Mem

/-- Execute 4 scalar IEEE-754 lane programs sequentially (`l0 → l1 → l2 → l3`)
    from initial AVX2 state `s`. -/
def execFourScalarLanes (alu : Ieee754Alu) (s : Avx2State) (prog : List Avx2Inst) :
    Option FourLaneScalarResult :=
  (execScalarProg alu { xmm := projectLaneRegs s.ymm .l0, mem := s.mem }
    (scalarizeProg .l0 prog)).bind fun s0 =>
  (execScalarProg alu { xmm := projectLaneRegs s.ymm .l1, mem := s0.mem }
    (scalarizeProg .l1 prog)).bind fun s1 =>
  (execScalarProg alu { xmm := projectLaneRegs s.ymm .l2, mem := s1.mem }
    (scalarizeProg .l2 prog)).bind fun s2 =>
  (execScalarProg alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem }
    (scalarizeProg .l3 prog)).bind fun s3 =>
  some { xmm0 := s0.xmm, xmm1 := s1.xmm, xmm2 := s2.xmm, xmm3 := s3.xmm, mem := s3.mem }

/-- Lane-independence predicate between a store slice `(wb, wbase)` and any AVX2 instruction:
    - Any `vmovupdLoad` / `vmovupdStore` either targets a completely disjoint 4-lane slice
      OR the exact same 4-lane slice `(wb, wbase)` (so lane `k` only ever touches `wbase + k`,
      never another lane `k'`'s slot `wbase + k'`).
    - Any `vbroadcastsdMem` reads from a slot completely disjoint from `(wb, [wbase..wbase+3])`. -/
def StoreSliceLaneIndep (wb : BufId) (wbase : Nat) : Avx2Inst → Prop
  | .vmovupdLoad _ rb rbase =>
      DisjointSlice wb wbase rb rbase ∨ (wb = rb ∧ wbase = rbase)
  | .vmovupdStore rb rbase _ =>
      DisjointSlice wb wbase rb rbase ∨ (wb = rb ∧ wbase = rbase)
  | .vbroadcastsdMem _ sb sidx =>
      DisjointFromSlot wb wbase sb sidx
  | .vbroadcastsdConst _ _ => True
  | .vaddpd _ _ _ => True
  | .vsubpd _ _ _ => True
  | .vmulpd _ _ _ => True

/-- A 4-lane AVX2 program has **lane-independent outputs** when every store slice in `prog`
    is lane-independent of every instruction in `prog` (covering both strictly disjoint
    out-of-place outputs and in-place lane-aligned updates like `y[i] = a*x[i] + y[i]`). -/
def LaneIndependentProg (prog : List Avx2Inst) : Prop :=
  ∀ instW ∈ prog, ∀ wb wbase src,
    instW = .vmovupdStore wb wbase src →
    ∀ instAny ∈ prog, StoreSliceLaneIndep wb wbase instAny

/-- Strictly disjoint independent-output predicate: every store slice is completely disjoint
    from every load slice, broadcast slot, and distinct store slice. -/
def StrictlyIndependentOutputs (prog : List Avx2Inst) : Prop :=
  ∀ instW ∈ prog, ∀ wb wbase src,
    instW = .vmovupdStore wb wbase src →
    ∀ instAny ∈ prog,
      match instAny with
      | .vmovupdLoad _ rb rbase  => DisjointSlice wb wbase rb rbase
      | .vmovupdStore rb rbase _ => DisjointSlice wb wbase rb rbase ∨ (wb = rb ∧ wbase = rbase)
      | .vbroadcastsdMem _ sb si => DisjointFromSlot wb wbase sb si
      | _                        => True

theorem strictlyIndependent_implies_laneIndependent {prog : List Avx2Inst}
    (h : StrictlyIndependentOutputs prog) : LaneIndependentProg prog := by
  intro instW hW wb wbase src heq instAny hAny
  have hspec := h instW hW wb wbase src heq instAny hAny
  cases instAny with
  | vmovupdLoad _ rb rbase => exact Or.inl hspec
  | vmovupdStore rb rbase _ => exact hspec
  | vbroadcastsdMem _ sb si => exact hspec
  | vbroadcastsdConst _ _ => trivial
  | vaddpd _ _ _ => trivial
  | vsubpd _ _ _ => trivial
  | vmulpd _ _ _ => trivial

/-- Key geometric predicate: slot `(wb, widx)` does not alias any address touched by
    `scalarizeInst kr inst`. -/
def SlotDisjointFromInst (wb : BufId) (widx : Nat) (kr : Lane) : Avx2Inst → Prop
  | .vmovupdLoad _ rb rbase  => wb ≠ rb ∨ widx ≠ rbase + kr.toNat
  | .vmovupdStore rb rbase _ => wb ≠ rb ∨ widx ≠ rbase + kr.toNat
  | .vbroadcastsdMem _ sb si => wb ≠ sb ∨ widx ≠ si
  | .vbroadcastsdConst _ _   => True
  | .vaddpd _ _ _            => True
  | .vsubpd _ _ _            => True
  | .vmulpd _ _ _            => True

theorem storeSliceLaneIndep_implies_slotDisjoint {wb : BufId} {wbase : Nat} {kw kr : Lane}
    {inst : Avx2Inst}
    (hne : kw ≠ kr)
    (hind : StoreSliceLaneIndep wb wbase inst) :
    SlotDisjointFromInst wb (wbase + kw.toNat) kr inst := by
  have hkw := lane_toNat_lt_four kw
  have hkr := lane_toNat_lt_four kr
  have hnat_ne : kw.toNat ≠ kr.toNat := fun heq => hne (lane_toNat_injective heq)
  cases inst with
  | vmovupdLoad _ rb rbase =>
      rcases hind with (hb | hle1 | hle2) | ⟨hb, hbase⟩
      · exact Or.inl hb
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · subst hb; subst hbase; exact Or.inr (by omega)
  | vmovupdStore rb rbase _ =>
      rcases hind with (hb | hle1 | hle2) | ⟨hb, hbase⟩
      · exact Or.inl hb
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · subst hb; subst hbase; exact Or.inr (by omega)
  | vbroadcastsdMem _ sb si =>
      rcases hind with hb | hlt | hge
      · exact Or.inl hb
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  | vbroadcastsdConst _ _ => trivial
  | vaddpd _ _ _ => trivial
  | vsubpd _ _ _ => trivial
  | vmulpd _ _ _ => trivial

/-- Memory read invariance under a scalar store to a distinct address. -/
theorem load1_store1_other {m m' : Mem} {wb rb : BufId} {widx ridx : Nat} {v : F64Bits}
    (hst : store1 m wb widx v = some m')
    (hdisj : wb ≠ rb ∨ widx ≠ ridx) :
    load1 m' rb ridx = load1 m rb ridx := by
  unfold store1 at hst
  split at hst
  · injection hst with h'
    subst h'
    unfold load1
    simp only
    split
    · congr 1
      rcases hdisj with hne | hne
      · have hne' : rb ≠ wb := Ne.symm hne
        simp [hne']
      · have hne' : ridx ≠ widx := Ne.symm hne
        simp [hne']
    · rfl
  · cases hst

/-- Two scalar stores to distinct addresses commute bit-for-bit. -/
theorem store1_comm_other {m : Mem} {b1 b2 : BufId} {i1 i2 : Nat} {v1 v2 : F64Bits}
    (hdisj : b1 ≠ b2 ∨ i1 ≠ i2) :
    ((store1 m b1 i1 v1).bind fun m1 => store1 m1 b2 i2 v2) =
    ((store1 m b2 i2 v2).bind fun m2 => store1 m2 b1 i1 v1) := by
  unfold store1
  by_cases h1 : i1 < m.len b1 <;> by_cases h2 : i2 < m.len b2
  · simp only [h1, h2, ↓reduceIte, Option.bind_some]
    congr 1
    apply mem_ext
    · intro b; rfl
    · intro b i
      by_cases ha : b = b1 ∧ i = i1
      · rcases ha with ⟨rfl, rfl⟩
        have hb : ¬ (b = b2 ∧ i = i2) := by
          intro ⟨hb', hi'⟩
          rcases hdisj with hne | hne
          · exact hne hb'
          · exact hne hi'
        simp [hb]
      · simp [ha]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Helper: `execScalarInst` preserves memory buffer lengths. -/
theorem execScalarInst_preserves_len {alu : Ieee754Alu} {s s' : ScalarState} {inst : ScalarInst}
    (h : execScalarInst alu s inst = some s') : s'.mem.len = s.mem.len := by
  cases inst with
  | movsdLoad dst buf idx =>
      simp only [execScalarInst] at h
      cases hld : load1 s.mem buf idx with
      | none => rw [hld] at h; cases h
      | some x => rw [hld] at h; injection h with h'; subst h'; rfl
  | movsdStore buf idx src =>
      simp only [execScalarInst] at h
      cases hst : store1 s.mem buf idx (s.xmm src) with
      | none => rw [hst] at h; cases h
      | some m' => rw [hst] at h; injection h with h'; subst h'; exact store1_preserves_len hst
  | movsdConst _ _ => injection h with h'; subst h'; rfl
  | addsd _ _ _ => injection h with h'; subst h'; rfl
  | subsd _ _ _ => injection h with h'; subst h'; rfl
  | mulsd _ _ _ => injection h with h'; subst h'; rfl

/-- Single-instruction commutativity: a scalar store at `(wb, widx)` that is disjoint from
    `scalarizeInst kr inst` commutes with executing `scalarizeInst kr inst` (preserving both
    the scalar register file `xmm` and the resulting memory `mem`). -/
theorem execScalarInst_comm_store1 {alu : Ieee754Alu} {rf : Reg → F64Bits} {m m1 : Mem}
    {wb : BufId} {widx : Nat} {wv : F64Bits} {kr : Lane} {inst : Avx2Inst}
    (hst : store1 m wb widx wv = some m1)
    (hdisj : SlotDisjointFromInst wb widx kr inst) :
    ((execScalarInst alu { xmm := rf, mem := m } (scalarizeInst kr inst)).bind fun s' =>
      (store1 s'.mem wb widx wv).bind fun m' => some { s' with mem := m' }) =
    execScalarInst alu { xmm := rf, mem := m1 } (scalarizeInst kr inst) := by
  cases inst with
  | vmovupdLoad dst rb rbase =>
      simp only [scalarizeInst, execScalarInst]
      rw [load1_store1_other hst hdisj]
      cases load1 m rb (rbase + kr.toNat) with
      | none => rfl
      | some x => simp [hst]
  | vmovupdStore rb rbase src =>
      simp only [scalarizeInst, execScalarInst]
      have hcomm := store1_comm_other (m := m) (b1 := rb) (i1 := rbase + kr.toNat)
        (v1 := rf src) (b2 := wb) (i2 := widx) (v2 := wv)
        (by rcases hdisj with h | h; exact Or.inl (Ne.symm h); exact Or.inr (Ne.symm h))
      rw [hst, Option.bind_some] at hcomm
      cases hst2 : store1 m rb (rbase + kr.toNat) (rf src) with
      | none =>
          rw [hst2, Option.bind_none] at hcomm
          rw [← hcomm]
          rfl
      | some m2 =>
          rw [hst2, Option.bind_some] at hcomm
          simp only [Option.bind_some, ← hcomm]
  | vbroadcastsdMem dst sb si =>
      simp only [scalarizeInst, execScalarInst]
      rw [load1_store1_other hst hdisj]
      cases load1 m sb si with
      | none => rfl
      | some x => simp [hst]
  | vbroadcastsdConst dst bits =>
      simp [scalarizeInst, execScalarInst, hst]
  | vaddpd dst s1 s2 =>
      simp [scalarizeInst, execScalarInst, hst]
  | vsubpd dst s1 s2 =>
      simp [scalarizeInst, execScalarInst, hst]
  | vmulpd dst s1 s2 =>
      simp [scalarizeInst, execScalarInst, hst]

/-- Pairwise single-instruction commutativity between two distinct lanes `k1 ≠ k2`. -/
theorem execScalarInst_pair_comm {alu : Ieee754Alu} {k1 k2 : Lane} {inst1 i2 : Avx2Inst}
    {rf1 rf2 : Reg → F64Bits} {m0 : Mem}
    (hne : k1 ≠ k2)
    (hind1 : ∀ wb wbase src, inst1 = .vmovupdStore wb wbase src →
               StoreSliceLaneIndep wb wbase i2)
    (hind2 : ∀ wb wbase src, i2 = .vmovupdStore wb wbase src →
               StoreSliceLaneIndep wb wbase inst1) :
    ((execScalarInst alu { xmm := rf1, mem := m0 } (scalarizeInst k1 inst1)).bind fun s1 =>
      (execScalarInst alu { xmm := rf2, mem := s1.mem } (scalarizeInst k2 i2)).bind fun s2 =>
        some (s1.xmm, s2.xmm, s2.mem)) =
    ((execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2)).bind fun s2 =>
      (execScalarInst alu { xmm := rf1, mem := s2.mem } (scalarizeInst k1 inst1)).bind fun s1 =>
        some (s1.xmm, s2.xmm, s1.mem)) := by
  cases inst1 with
  | vmovupdStore wb wbase src =>
      have hd := storeSliceLaneIndep_implies_slotDisjoint hne (hind1 wb wbase src rfl)
      have hst_def : ∀ (m : Mem),
          execScalarInst alu { xmm := rf1, mem := m } (scalarizeInst k1 (.vmovupdStore wb wbase src)) =
          (store1 m wb (wbase + k1.toNat) (rf1 src)).bind fun m' => some { xmm := rf1, mem := m' } :=
        fun _ => rfl
      rw [hst_def m0]
      cases hst : store1 m0 wb (wbase + k1.toNat) (rf1 src) with
      | none =>
          simp only [Option.bind_none]
          cases h2 : execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2) with
          | none => rfl
          | some s2 =>
              simp only [Option.bind_some]
              rw [hst_def s2.mem]
              have hlen := execScalarInst_preserves_len h2
              unfold store1 at hst ⊢
              rw [hlen]
              split at hst
              · cases hst
              · rename_i hn; simp [hn]
      | some m1 =>
          simp only [Option.bind_some]
          have hcomm := execScalarInst_comm_store1 (alu := alu) (rf := rf2) hst hd
          rw [← hcomm]
          cases h2 : execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2) with
          | none => rfl
          | some s2 =>
              simp only [Option.bind_some]
              rw [hst_def s2.mem]
              cases store1 s2.mem wb (wbase + k1.toNat) (rf1 src) <;> rfl
  | vmovupdLoad dst rb rbase =>
      cases i2 with
      | vmovupdStore wb wbase src =>
          have hd := storeSliceLaneIndep_implies_slotDisjoint (Ne.symm hne)
            (hind2 wb wbase src rfl)
          simp only [scalarizeInst, execScalarInst]
          cases hst : store1 m0 wb (wbase + k2.toNat) (rf2 src) with
          | none =>
              cases load1 m0 rb (rbase + k1.toNat) <;> simp [hst]
          | some m1 =>
              simp only [Option.bind_some]
              rw [load1_store1_other hst hd]
              cases load1 m0 rb (rbase + k1.toNat) <;> simp [hst]
      | vmovupdLoad _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 rb (rbase + k1.toNat) <;> cases h2 : load1 m0 _ _ <;> simp [h1, h2]
      | vbroadcastsdMem _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 rb (rbase + k1.toNat) <;> cases h2 : load1 m0 _ _ <;> simp [h1, h2]
      | vbroadcastsdConst _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 rb (rbase + k1.toNat) <;> simp [h1]
      | vaddpd _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 rb (rbase + k1.toNat) <;> simp [h1]
      | vsubpd _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 rb (rbase + k1.toNat) <;> simp [h1]
      | vmulpd _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 rb (rbase + k1.toNat) <;> simp [h1]
  | vbroadcastsdMem dst sb si =>
      cases i2 with
      | vmovupdStore wb wbase src =>
          have hd := storeSliceLaneIndep_implies_slotDisjoint (Ne.symm hne)
            (hind2 wb wbase src rfl)
          simp only [scalarizeInst, execScalarInst]
          cases hst : store1 m0 wb (wbase + k2.toNat) (rf2 src) with
          | none =>
              cases load1 m0 sb si <;> simp [hst]
          | some m1 =>
              simp only [Option.bind_some]
              rw [load1_store1_other hst hd]
              cases load1 m0 sb si <;> simp [hst]
      | vmovupdLoad _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 sb si <;> cases h2 : load1 m0 _ _ <;> simp [h1, h2]
      | vbroadcastsdMem _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 sb si <;> cases h2 : load1 m0 _ _ <;> simp [h1, h2]
      | vbroadcastsdConst _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 sb si <;> simp [h1]
      | vaddpd _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 sb si <;> simp [h1]
      | vsubpd _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 sb si <;> simp [h1]
      | vmulpd _ _ _ =>
          simp only [scalarizeInst, execScalarInst]
          cases h1 : load1 m0 sb si <;> simp [h1]
  | vbroadcastsdConst dst bits =>
      have h1 : ∀ m, execScalarInst alu { xmm := rf1, mem := m }
          (scalarizeInst k1 (.vbroadcastsdConst dst bits)) =
          some { xmm := setReg rf1 dst bits, mem := m } := fun _ => rfl
      rw [h1 m0, Option.bind_some]
      cases execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2) with
      | none => rfl
      | some s2 => simp [h1]
  | vaddpd dst s1 s2 =>
      have h1 : ∀ m, execScalarInst alu { xmm := rf1, mem := m }
          (scalarizeInst k1 (.vaddpd dst s1 s2)) =
          some { xmm := setReg rf1 dst (alu.fadd (rf1 s1) (rf1 s2)), mem := m } := fun _ => rfl
      rw [h1 m0, Option.bind_some]
      cases execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2) with
      | none => rfl
      | some s2 => simp [h1]
  | vsubpd dst s1 s2 =>
      have h1 : ∀ m, execScalarInst alu { xmm := rf1, mem := m }
          (scalarizeInst k1 (.vsubpd dst s1 s2)) =
          some { xmm := setReg rf1 dst (alu.fsub (rf1 s1) (rf1 s2)), mem := m } := fun _ => rfl
      rw [h1 m0, Option.bind_some]
      cases execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2) with
      | none => rfl
      | some s2 => simp [h1]
  | vmulpd dst s1 s2 =>
      have h1 : ∀ m, execScalarInst alu { xmm := rf1, mem := m }
          (scalarizeInst k1 (.vmulpd dst s1 s2)) =
          some { xmm := setReg rf1 dst (alu.fmul (rf1 s1) (rf1 s2)), mem := m } := fun _ => rfl
      rw [h1 m0, Option.bind_some]
      cases execScalarInst alu { xmm := rf2, mem := m0 } (scalarizeInst k2 i2) with
      | none => rfl
      | some s2 => simp [h1]

/-- Executing a single scalarized instruction `scalarizeInst k1 inst1` followed by a
    full lane program `scalarizeProg k2 prog2` commutes whenever `inst1` is lane-independent
    of `prog2` and `k1 ≠ k2`. -/
theorem execScalarInst_comm_prog {alu : Ieee754Alu} {k1 k2 : Lane} {inst1 : Avx2Inst}
    {prog2 : List Avx2Inst} {rf1 rf2 : Reg → F64Bits} {m : Mem}
    (hne : k1 ≠ k2)
    (hind : ∀ wb wbase src, inst1 = .vmovupdStore wb wbase src →
              ∀ i2 ∈ prog2, StoreSliceLaneIndep wb wbase i2)
    (hind2 : ∀ i2 ∈ prog2, ∀ wb wbase src, i2 = .vmovupdStore wb wbase src →
              StoreSliceLaneIndep wb wbase inst1) :
    ((execScalarInst alu { xmm := rf1, mem := m } (scalarizeInst k1 inst1)).bind fun s1 =>
      (execScalarProg alu { xmm := rf2, mem := s1.mem } (scalarizeProg k2 prog2)).bind fun s2 =>
        some (s1.xmm, s2.xmm, s2.mem)) =
    ((execScalarProg alu { xmm := rf2, mem := m } (scalarizeProg k2 prog2)).bind fun s2 =>
      (execScalarInst alu { xmm := rf1, mem := s2.mem } (scalarizeInst k1 inst1)).bind fun s1 =>
        some (s1.xmm, s2.xmm, s1.mem)) := by
  induction prog2 generalizing rf2 m with
  | nil =>
      simp only [scalarizeProg, List.map_nil, execScalarProg, Option.bind_some]
  | cons i2 rest ih =>
      simp only [scalarizeProg, List.map_cons, execScalarProg]
      have hind_i2 : ∀ wb wbase src, inst1 = .vmovupdStore wb wbase src →
          StoreSliceLaneIndep wb wbase i2 :=
        fun wb wbase src h => hind wb wbase src h i2 (List.Mem.head _)
      have hind_rest : ∀ wb wbase src, inst1 = .vmovupdStore wb wbase src →
          ∀ i ∈ rest, StoreSliceLaneIndep wb wbase i :=
        fun wb wbase src h i hi => hind wb wbase src h i (List.Mem.tail _ hi)
      have hind2_i2 : ∀ wb wbase src, i2 = .vmovupdStore wb wbase src →
          StoreSliceLaneIndep wb wbase inst1 :=
        fun wb wbase src h => hind2 i2 (List.Mem.head _) wb wbase src h
      have hind2_rest : ∀ i ∈ rest, ∀ wb wbase src, i = .vmovupdStore wb wbase src →
          StoreSliceLaneIndep wb wbase inst1 :=
        fun i hi => hind2 i (List.Mem.tail _ hi)
      have hpair_m := execScalarInst_pair_comm (alu := alu) (rf1 := rf1) (rf2 := rf2) (m0 := m)
        hne hind_i2 hind2_i2
      cases h1 : execScalarInst alu { xmm := rf1, mem := m } (scalarizeInst k1 inst1) with
      | none =>
          rw [h1] at hpair_m
          simp only [Option.bind_none] at hpair_m ⊢
          cases h2 : execScalarInst alu { xmm := rf2, mem := m } (scalarizeInst k2 i2) with
          | none => rfl
          | some s2 =>
              rw [h2] at hpair_m
              simp only [Option.bind_some] at hpair_m ⊢
              cases h1' : execScalarInst alu { xmm := rf1, mem := s2.mem } (scalarizeInst k1 inst1) with
              | none =>
                  have h_ih := ih (rf2 := s2.xmm) (m := s2.mem) hind_rest hind2_rest
                  rw [h1', Option.bind_none] at h_ih
                  exact h_ih
              | some _ => rw [h1'] at hpair_m; cases hpair_m
      | some s1 =>
          rw [h1] at hpair_m
          simp only [Option.bind_some] at hpair_m ⊢
          cases h2 : execScalarInst alu { xmm := rf2, mem := m } (scalarizeInst k2 i2) with
          | none =>
              rw [h2] at hpair_m
              simp only [Option.bind_none] at hpair_m ⊢
              cases h2' : execScalarInst alu { xmm := rf2, mem := s1.mem } (scalarizeInst k2 i2) with
              | none => rfl
              | some _ => rw [h2'] at hpair_m; cases hpair_m
          | some s2 =>
              rw [h2] at hpair_m
              simp only [Option.bind_some] at hpair_m ⊢
              cases h2' : execScalarInst alu { xmm := rf2, mem := s1.mem } (scalarizeInst k2 i2) with
              | none =>
                  rw [h2', Option.bind_none] at hpair_m
                  cases h1' : execScalarInst alu { xmm := rf1, mem := s2.mem } (scalarizeInst k1 inst1) with
                  | none =>
                      have h_ih := ih (rf2 := s2.xmm) (m := s2.mem) hind_rest hind2_rest
                      rw [h1', Option.bind_none] at h_ih
                      exact h_ih
                  | some _ => rw [h1'] at hpair_m; cases hpair_m
              | some s2' =>
                  rw [h2', Option.bind_some] at hpair_m
                  cases h1' : execScalarInst alu { xmm := rf1, mem := s2.mem } (scalarizeInst k1 inst1) with
                  | none => rw [h1'] at hpair_m; cases hpair_m
                  | some s1' =>
                      rw [h1', Option.bind_some] at hpair_m
                      injection hpair_m with htuple
                      have hrf1 : s1.xmm = s1'.xmm := congrArg Prod.fst htuple
                      have hrf2 : s2'.xmm = s2.xmm := congrArg (fun p => p.2.1) htuple
                      have hmem : s2'.mem = s1'.mem := congrArg (fun p => p.2.2) htuple
                      have h_ih := ih (rf2 := s2.xmm) (m := s2.mem) hind_rest hind2_rest
                      rw [h1', Option.bind_some] at h_ih
                      have hs2' : s2' = { xmm := s2.xmm, mem := s1'.mem } := by
                        cases s2'; simp only at hrf2 hmem; subst hrf2; subst hmem; rfl
                      rw [hs2', hrf1]
                      exact h_ih

/-- Single-instruction lockstep equivalence: executing one `Avx2Inst` on `s` produces the
    exact same `Option` result (memory and all 4 per-lane register files) as executing the
    4 scalarized instructions for lanes `l0, l1, l2, l3` in sequence. -/
theorem execAvx2Inst_eq_four_scalar_insts (alu : Ieee754Alu) (s : Avx2State) (inst : Avx2Inst) :
    (execAvx2Inst alu s inst).map (fun s' =>
      FourLaneScalarResult.mk
        (projectLaneRegs s'.ymm .l0)
        (projectLaneRegs s'.ymm .l1)
        (projectLaneRegs s'.ymm .l2)
        (projectLaneRegs s'.ymm .l3)
        s'.mem) =
    execFourScalarLanes alu s [inst] := by
  unfold execFourScalarLanes scalarizeProg
  simp only [List.map_cons, List.map_nil, execScalarProg]
  cases inst with
  | vmovupdLoad dst buf base =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst, Lane.toNat, Nat.add_zero]
      rw [vmovupdLoad_eq_four_scalar_loads]
      unfold scalarLoad4
      cases h0 : load1 s.mem buf base with
      | none => rfl
      | some x0 =>
          simp only [Option.bind_some]
          cases h1 : load1 s.mem buf (base + 1) with
          | none => rfl
          | some x1 =>
              simp only [Option.bind_some]
              cases h2 : load1 s.mem buf (base + 2) with
              | none => rfl
              | some x2 =>
                  simp only [Option.bind_some]
                  cases h3 : load1 s.mem buf (base + 3) with
                  | none => rfl
                  | some x3 =>
                      simp only [Option.bind_some, Option.map_some, Option.some.injEq,
                        FourLaneScalarResult.mk.injEq]
                      refine ⟨?_, ?_, ?_, ?_, trivial⟩
                      · funext r; unfold projectLaneRegs setReg; split <;> rfl
                      · funext r; unfold projectLaneRegs setReg; split <;> rfl
                      · funext r; unfold projectLaneRegs setReg; split <;> rfl
                      · funext r; unfold projectLaneRegs setReg; split <;> rfl
  | vmovupdStore buf base src =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst, Lane.toNat, Nat.add_zero]
      rw [vmovupdStore_eq_four_scalar_stores]
      unfold scalarStore4
      have hg0 : projectLaneRegs s.ymm .l0 src = (s.ymm src).v0 := rfl
      have hg1 : projectLaneRegs s.ymm .l1 src = (s.ymm src).v1 := rfl
      have hg2 : projectLaneRegs s.ymm .l2 src = (s.ymm src).v2 := rfl
      have hg3 : projectLaneRegs s.ymm .l3 src = (s.ymm src).v3 := rfl
      rw [hg0, hg1, hg2, hg3]
      cases store1 s.mem buf base (s.ymm src).v0 with
      | none => rfl
      | some m0 =>
          simp only [Option.bind_some]
          cases store1 m0 buf (base + 1) (s.ymm src).v1 with
          | none => rfl
          | some m1 =>
              simp only [Option.bind_some]
              cases store1 m1 buf (base + 2) (s.ymm src).v2 with
              | none => rfl
              | some m2 =>
                  simp only [Option.bind_some]
                  cases store1 m2 buf (base + 3) (s.ymm src).v3 <;> rfl
  | vbroadcastsdMem dst buf idx =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst]
      cases hld : load1 s.mem buf idx with
      | none => rfl
      | some x =>
          simp only [hld, Option.bind_some, Option.map_some, Option.some.injEq,
            FourLaneScalarResult.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_, trivial⟩
          · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
          · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
          · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
          · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
  | vbroadcastsdConst dst bits =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst, Option.bind_some, Option.map_some,
        Option.some.injEq, FourLaneScalarResult.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVbroadcastsd; split <;> rfl
  | vaddpd dst s1 s2 =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst, Option.bind_some, Option.map_some,
        Option.some.injEq, FourLaneScalarResult.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · funext r; unfold projectLaneRegs setReg evalVaddpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVaddpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVaddpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVaddpd; split <;> rfl
  | vsubpd dst s1 s2 =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst, Option.bind_some, Option.map_some,
        Option.some.injEq, FourLaneScalarResult.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · funext r; unfold projectLaneRegs setReg evalVsubpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVsubpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVsubpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVsubpd; split <;> rfl
  | vmulpd dst s1 s2 =>
      simp only [execAvx2Inst, scalarizeInst, execScalarInst, Option.bind_some, Option.map_some,
        Option.some.injEq, FourLaneScalarResult.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · funext r; unfold projectLaneRegs setReg evalVmulpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVmulpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVmulpd; split <;> rfl
      · funext r; unfold projectLaneRegs setReg evalVmulpd; split <;> rfl

/-- Helper: reconstruct an `Avx2State` register file from 4 per-lane register files. -/
def packFourLaneRegs (r0 r1 r2 r3 : Reg → F64Bits) : Reg → Ymm :=
  fun r => { v0 := r0 r, v1 := r1 r, v2 := r2 r, v3 := r3 r }

/-- Helper: `LaneIndependentProg` is preserved by taking the tail of a program. -/
theorem laneIndependentProg_tail {inst : Avx2Inst} {rest : List Avx2Inst}
    (h : LaneIndependentProg (inst :: rest)) : LaneIndependentProg rest :=
  fun iw hiw wb wbase src heq ia hia =>
    h iw (List.Mem.tail _ hiw) wb wbase src heq ia (List.Mem.tail _ hia)

/-- MAIN SOUNDNESS THEOREM:
    For ANY strict IEEE-754 ALU `alu`, ANY initial 256-bit state `s`, and ANY
    lane-independent 4-lane AVX2 program `prog` (built from `vmovupd`, `vbroadcastsd`,
    `vmulpd`, `vaddpd`, `vsubpd` with zero FMA contraction), executing the vectorized
    AVX2 program `execAvx2Prog alu s prog` is **bit-for-bit identical** (same trapping
    behavior, exact same final memory `mem`, and exact same 64-bit bit patterns in all
    4 per-lane register files) to executing the 4 scalar IEEE-754 programs sequentially
    (`execFourScalarLanes alu s prog`)! -/
theorem execAvx2Prog_eq_four_scalar_runs (alu : Ieee754Alu) :
    ∀ (prog : List Avx2Inst) (s : Avx2State),
      LaneIndependentProg prog →
      (execAvx2Prog alu s prog).map (fun s' =>
        FourLaneScalarResult.mk
          (projectLaneRegs s'.ymm .l0)
          (projectLaneRegs s'.ymm .l1)
          (projectLaneRegs s'.ymm .l2)
          (projectLaneRegs s'.ymm .l3)
          s'.mem) =
      execFourScalarLanes alu s prog
  | [], s, _ => by
      simp [execAvx2Prog, execFourScalarLanes, scalarizeProg, execScalarProg]
  | inst :: rest, s, hind => by
      have hind_rest := laneIndependentProg_tail hind
      have hind_inst_rest : ∀ wb wbase src, inst = .vmovupdStore wb wbase src →
          ∀ i ∈ rest, StoreSliceLaneIndep wb wbase i :=
        fun wb wbase src heq i hi =>
          hind inst (List.Mem.head _) wb wbase src heq i (List.Mem.tail _ hi)
      have hind_rest_inst : ∀ i ∈ rest, ∀ wb wbase src, i = .vmovupdStore wb wbase src →
          StoreSliceLaneIndep wb wbase inst :=
        fun i hi wb wbase src heq =>
          hind i (List.Mem.tail _ hi) wb wbase src heq inst (List.Mem.head _)
      have hstep := execAvx2Inst_eq_four_scalar_insts alu s inst
      -- Step A: pull `inst` of lane 1 past `rest` of lane 0.
      have hpull10 : ∀ (r0 r1 : Reg → F64Bits) (m0 : Mem),
          ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
            (execScalarInst alu { xmm := r1, mem := s0.mem } (scalarizeInst .l1 inst)).bind fun s1h =>
              (execScalarProg alu s1h (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarInst alu { xmm := projectLaneRegs s.ymm .l2, mem := s1.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                  (execScalarProg alu s2h (scalarizeProg .l2 rest)).bind fun s2 =>
                    (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                      (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                        some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
          ((execScalarInst alu { xmm := r1, mem := m0 } (scalarizeInst .l1 inst)).bind fun s1h =>
            (execScalarProg alu { xmm := r0, mem := s1h.mem } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarProg alu { xmm := s1h.xmm, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarInst alu { xmm := projectLaneRegs s.ymm .l2, mem := s1.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                  (execScalarProg alu s2h (scalarizeProg .l2 rest)).bind fun s2 =>
                    (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                      (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                        some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
        intro r0 r1 m0
        have hc := execScalarInst_comm_prog (alu := alu) (k1 := .l1) (k2 := .l0)
          (inst1 := inst) (prog2 := rest) (rf1 := r1) (rf2 := r0) (m := m0)
          (by decide) hind_inst_rest hind_rest_inst
        have hEq := congrArg (fun t =>
          t.bind fun (rf1', rf0', m') =>
            (execScalarProg alu { xmm := rf1', mem := m' } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarInst alu { xmm := projectLaneRegs s.ymm .l2, mem := s1.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                (execScalarProg alu s2h (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                    (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk rf0' s1.xmm s2.xmm s3.xmm s3.mem)) hc
        simpa [Option.bind_assoc] using hEq.symm
      -- Step B: pull `inst` of lane 2 past `rest` of lane 1, then past `rest` of lane 0.
      have hpull2 : ∀ (r0 r1 r2 : Reg → F64Bits) (m0 : Mem),
          ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
            (execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarInst alu { xmm := r2, mem := s1.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                (execScalarProg alu s2h (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                    (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
          ((execScalarInst alu { xmm := r2, mem := m0 } (scalarizeInst .l2 inst)).bind fun s2h =>
            (execScalarProg alu { xmm := r0, mem := s2h.mem } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarProg alu { xmm := s2h.xmm, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                    (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
        intro r0 r1 r2 m0
        have h21 : ∀ (s0 : ScalarState),
            ((execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarInst alu { xmm := r2, mem := s1.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                (execScalarProg alu s2h (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                    (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
            ((execScalarInst alu { xmm := r2, mem := s0.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
              (execScalarProg alu { xmm := r1, mem := s2h.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarProg alu { xmm := s2h.xmm, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                    (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
          intro s0
          have hc := execScalarInst_comm_prog (alu := alu) (k1 := .l2) (k2 := .l1)
            (inst1 := inst) (prog2 := rest) (rf1 := r2) (rf2 := r1) (m := s0.mem)
            (by decide) hind_inst_rest hind_rest_inst
          have hEq := congrArg (fun t =>
            t.bind fun (rf2', rf1', m') =>
              (execScalarProg alu { xmm := rf2', mem := m' } (scalarizeProg .l2 rest)).bind fun s2 =>
                (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                  (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                    some (FourLaneScalarResult.mk s0.xmm rf1' s2.xmm s3.xmm s3.mem)) hc
          simpa [Option.bind_assoc] using hEq.symm
        have hstep1 :
            ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarInst alu { xmm := r2, mem := s1.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                  (execScalarProg alu s2h (scalarizeProg .l2 rest)).bind fun s2 =>
                    (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                      (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                        some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
            ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarInst alu { xmm := r2, mem := s0.mem } (scalarizeInst .l2 inst)).bind fun s2h =>
                (execScalarProg alu { xmm := r1, mem := s2h.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                  (execScalarProg alu { xmm := s2h.xmm, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                    (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                      (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                        some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
          congr 1; funext s0; exact h21 s0
        rw [hstep1]
        have hc := execScalarInst_comm_prog (alu := alu) (k1 := .l2) (k2 := .l0)
          (inst1 := inst) (prog2 := rest) (rf1 := r2) (rf2 := r0) (m := m0)
          (by decide) hind_inst_rest hind_rest_inst
        have hEq := congrArg (fun t =>
          t.bind fun (rf2', rf0', m') =>
            (execScalarProg alu { xmm := r1, mem := m' } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarProg alu { xmm := rf2', mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                (execScalarInst alu { xmm := projectLaneRegs s.ymm .l3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                  (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                    some (FourLaneScalarResult.mk rf0' s1.xmm s2.xmm s3.xmm s3.mem)) hc
        simpa [Option.bind_assoc] using hEq.symm
      -- Step C: pull `inst` of lane 3 past `rest` of lanes 2, 1, 0.
      have hpull3 : ∀ (r0 r1 r2 r3 : Reg → F64Bits) (m0 : Mem),
          ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
            (execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                (execScalarInst alu { xmm := r3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                  (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                    some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
          ((execScalarInst alu { xmm := r3, mem := m0 } (scalarizeInst .l3 inst)).bind fun s3h =>
            (execScalarProg alu { xmm := r0, mem := s3h.mem } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarProg alu { xmm := s3h.xmm, mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                    some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
        intro r0 r1 r2 r3 m0
        have h32 : ∀ (s0 s1 : ScalarState),
            ((execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
              (execScalarInst alu { xmm := r3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                  some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
            ((execScalarInst alu { xmm := r3, mem := s1.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
              (execScalarProg alu { xmm := r2, mem := s3h.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                (execScalarProg alu { xmm := s3h.xmm, mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                  some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
          intro s0 s1
          have hc := execScalarInst_comm_prog (alu := alu) (k1 := .l3) (k2 := .l2)
            (inst1 := inst) (prog2 := rest) (rf1 := r3) (rf2 := r2) (m := s1.mem)
            (by decide) hind_inst_rest hind_rest_inst
          have hEq := congrArg (fun t =>
            t.bind fun (rf3', rf2', m') =>
              (execScalarProg alu { xmm := rf3', mem := m' } (scalarizeProg .l3 rest)).bind fun s3 =>
                some (FourLaneScalarResult.mk s0.xmm s1.xmm rf2' s3.xmm s3.mem)) hc
          simpa [Option.bind_assoc] using hEq.symm
        have h31 : ∀ (s0 : ScalarState),
            ((execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarInst alu { xmm := r3, mem := s1.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                (execScalarProg alu { xmm := r2, mem := s3h.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarProg alu { xmm := s3h.xmm, mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                    some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
            ((execScalarInst alu { xmm := r3, mem := s0.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
              (execScalarProg alu { xmm := r1, mem := s3h.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarProg alu { xmm := s3h.xmm, mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                    some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
          intro s0
          have hc := execScalarInst_comm_prog (alu := alu) (k1 := .l3) (k2 := .l1)
            (inst1 := inst) (prog2 := rest) (rf1 := r3) (rf2 := r1) (m := s0.mem)
            (by decide) hind_inst_rest hind_rest_inst
          have hEq := congrArg (fun t =>
            t.bind fun (rf3', rf1', m') =>
              (execScalarProg alu { xmm := r2, mem := m' } (scalarizeProg .l2 rest)).bind fun s2 =>
                (execScalarProg alu { xmm := rf3', mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                  some (FourLaneScalarResult.mk s0.xmm rf1' s2.xmm s3.xmm s3.mem)) hc
          simpa [Option.bind_assoc] using hEq.symm
        have hs1 :
            ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarProg alu { xmm := r1, mem := s0.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                (execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                  (execScalarInst alu { xmm := r3, mem := s2.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                    (execScalarProg alu s3h (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) =
            ((execScalarProg alu { xmm := r0, mem := m0 } (scalarizeProg .l0 rest)).bind fun s0 =>
              (execScalarInst alu { xmm := r3, mem := s0.mem } (scalarizeInst .l3 inst)).bind fun s3h =>
                (execScalarProg alu { xmm := r1, mem := s3h.mem } (scalarizeProg .l1 rest)).bind fun s1 =>
                  (execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                    (execScalarProg alu { xmm := s3h.xmm, mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                      some (FourLaneScalarResult.mk s0.xmm s1.xmm s2.xmm s3.xmm s3.mem)) := by
          congr 1; funext s0
          exact Eq.trans (by congr 1; funext s1; exact h32 s0 s1) (h31 s0)
        rw [hs1]
        have hc := execScalarInst_comm_prog (alu := alu) (k1 := .l3) (k2 := .l0)
          (inst1 := inst) (prog2 := rest) (rf1 := r3) (rf2 := r0) (m := m0)
          (by decide) hind_inst_rest hind_rest_inst
        have hEq := congrArg (fun t =>
          t.bind fun (rf3', rf0', m') =>
            (execScalarProg alu { xmm := r1, mem := m' } (scalarizeProg .l1 rest)).bind fun s1 =>
              (execScalarProg alu { xmm := r2, mem := s1.mem } (scalarizeProg .l2 rest)).bind fun s2 =>
                (execScalarProg alu { xmm := rf3', mem := s2.mem } (scalarizeProg .l3 rest)).bind fun s3 =>
                  some (FourLaneScalarResult.mk rf0' s1.xmm s2.xmm s3.xmm s3.mem)) hc
        simpa [Option.bind_assoc] using hEq.symm
      -- Assemble all three pulls so RHS starts with `execFourScalarLanes alu s [inst]`:
      have hreassoc :
          execFourScalarLanes alu s (inst :: rest) =
          ((execFourScalarLanes alu s [inst]).bind fun mid =>
            execFourScalarLanes alu
              { ymm := packFourLaneRegs mid.xmm0 mid.xmm1 mid.xmm2 mid.xmm3, mem := mid.mem }
              rest) := by
        have hsc : ∀ k, scalarizeProg k (inst :: rest) =
            scalarizeInst k inst :: scalarizeProg k rest := fun _ => rfl
        have hsc1 : ∀ k, scalarizeProg k [inst] = [scalarizeInst k inst] := fun _ => rfl
        unfold execFourScalarLanes
        simp only [hsc, hsc1, execScalarProg, Option.bind_some, Option.bind_assoc]
        congr 1; funext ⟨r0, m0⟩
        rw [hpull10 r0 (projectLaneRegs s.ymm .l1) m0]
        congr 1; funext ⟨r1, m1⟩
        rw [hpull2 r0 r1 (projectLaneRegs s.ymm .l2) m1]
        congr 1; funext ⟨r2, m2⟩
        rw [hpull3 r0 r1 r2 (projectLaneRegs s.ymm .l3) m2]
        rfl
      -- Match LHS with RHS via `hstep` and induction hypothesis:
      rw [hreassoc, ← hstep]
      simp only [execAvx2Prog]
      cases h1 : execAvx2Inst alu s inst with
      | none => rfl
      | some s' =>
          simp only [Option.bind_some, Option.map_some]
          have hpack :
              packFourLaneRegs (projectLaneRegs s'.ymm .l0) (projectLaneRegs s'.ymm .l1)
                (projectLaneRegs s'.ymm .l2) (projectLaneRegs s'.ymm .l3) = s'.ymm := by
            funext r
            apply ymm_ext
            intro k
            cases k <;> rfl
          rw [hpack]
          exact execAvx2Prog_eq_four_scalar_runs alu rest s' hind_rest

/-- Corollary for strictly disjoint independent outputs (`StrictlyIndependentOutputs`):
    every AVX2 program whose output slices are disjoint from its inputs and broadcast scalars
    is bit-for-bit identical to 4 scalar IEEE-754 executions. -/
theorem execAvx2Prog_independent_outputs_sound (alu : Ieee754Alu) (s : Avx2State)
    (prog : List Avx2Inst) (h : StrictlyIndependentOutputs prog) :
    (execAvx2Prog alu s prog).map (fun s' =>
      FourLaneScalarResult.mk
        (projectLaneRegs s'.ymm .l0)
        (projectLaneRegs s'.ymm .l1)
        (projectLaneRegs s'.ymm .l2)
        (projectLaneRegs s'.ymm .l3)
        s'.mem) =
    execFourScalarLanes alu s prog :=
  execAvx2Prog_eq_four_scalar_runs alu prog s (strictlyIndependent_implies_laneIndependent h)

/-! ============================================================================
    Part 4: Per-Lane Left-to-Right Order & `N = 4*q + r` Vector+Epilogue Loops
    ============================================================================ -/

/-- Exact left-to-right scalar strict IEEE-754 multiply-add accumulation chain:
    `acc_{t+1} = fadd acc_t (fmul coeff_t x_t)` (zero FMA contraction, exact order). -/
def foldlStrictScalar (alu : Ieee754Alu) (init : F64Bits) :
    List (F64Bits × F64Bits) → F64Bits
  | [] => init
  | (c, x) :: rest => foldlStrictScalar alu (alu.fadd init (alu.fmul c x)) rest

/-- Exact left-to-right 4-lane AVX2 accumulation chain using `vbroadcastsd`, `vmulpd`,
    and `vaddpd` (zero FMA contraction, exact per-lane left-to-right order). -/
def foldlStrictAvx2 (alu : Ieee754Alu) (init : Ymm) :
    List (F64Bits × Ymm) → Ymm
  | [] => init
  | (c, xv) :: rest =>
      let bc := evalVbroadcastsd c
      let prod := evalVmulpd alu bc xv
      let next := evalVaddpd alu init prod
      foldlStrictAvx2 alu next rest

/-- Theorem: 4-lane `vbroadcastsd` + `vmulpd` + `vaddpd` left-to-right accumulation is
    bit-for-bit identical in every lane `k` to the scalar left-to-right IEEE-754 chain. -/
theorem foldl_strict_vec4_lane_exact (alu : Ieee754Alu) :
    ∀ (steps : List (F64Bits × Ymm)) (init : Ymm) (k : Lane),
      (foldlStrictAvx2 alu init steps).get k =
      foldlStrictScalar alu (init.get k) (steps.map (fun (c, xv) => (c, xv.get k)))
  | [], init, k => rfl
  | (c, xv) :: rest, init, k => by
      simp only [foldlStrictAvx2, List.map_cons, foldlStrictScalar]
      rw [foldl_strict_vec4_lane_exact alu rest _ k]
      rw [vaddpd_lane_exact, vmulpd_lane_exact, vbroadcastsd_lane_exact]

/-- Concrete 4-lane in-place AXPY AVX2 program (`y[base..base+3] = a * x[base..base+3] + y[base..base+3]`):
    `vbroadcastsd ymm0, [bufA + idxA*8]`
    `vmovupd      ymm1, [bufX + base*8]`
    `vmulpd       ymm2, ymm0, ymm1`
    `vmovupd      ymm3, [bufY + base*8]`
    `vaddpd       ymm4, ymm2, ymm3`
    `vmovupd      [bufY + base*8], ymm4` -/
def axpy4Avx2Prog (bufA : BufId) (idxA : Nat) (bufX bufY : BufId) (base : Nat) :
    List Avx2Inst :=
  [ .vbroadcastsdMem 0 bufA idxA
  , .vmovupdLoad 1 bufX base
  , .vmulpd 2 0 1
  , .vmovupdLoad 3 bufY base
  , .vaddpd 4 2 3
  , .vmovupdStore bufY base 4
  ]

theorem axpy4_avx2_strict_bit_exact (alu : Ieee754Alu) (s : Avx2State)
    (bufA : BufId) (idxA : Nat) (bufX bufY : BufId) (base : Nat)
    (hYA : DisjointFromSlot bufY base bufA idxA)
    (hYX : DisjointSlice bufY base bufX base ∨ bufY = bufX) :
    (execAvx2Prog alu s (axpy4Avx2Prog bufA idxA bufX bufY base)).map (fun s' =>
      FourLaneScalarResult.mk
        (projectLaneRegs s'.ymm .l0)
        (projectLaneRegs s'.ymm .l1)
        (projectLaneRegs s'.ymm .l2)
        (projectLaneRegs s'.ymm .l3)
        s'.mem) =
    execFourScalarLanes alu s (axpy4Avx2Prog bufA idxA bufX bufY base) := by
  apply execAvx2Prog_eq_four_scalar_runs
  intro instW hW wb wbase src heq instAny hAny
  simp only [axpy4Avx2Prog, List.mem_cons, List.not_mem_nil, or_false] at hW hAny
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl <;> cases heq
  rcases hAny with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hYA
  · rcases hYX with hd | heq'
    · exact Or.inl hd
    · exact Or.inr ⟨heq', rfl⟩
  · trivial
  · exact Or.inr ⟨rfl, rfl⟩
  · trivial
  · exact Or.inr ⟨rfl, rfl⟩

/-- Concrete 4-lane out-of-place affine AVX2 program
    (`z[base..base+3] = a * x[base..base+3] + b * y[base..base+3]`). -/
def affine4Avx2Prog (bufA : BufId) (idxA : Nat) (bufB : BufId) (idxB : Nat)
    (bufX bufY bufZ : BufId) (base : Nat) : List Avx2Inst :=
  [ .vbroadcastsdMem 0 bufA idxA
  , .vmovupdLoad 1 bufX base
  , .vmulpd 2 0 1
  , .vbroadcastsdMem 3 bufB idxB
  , .vmovupdLoad 4 bufY base
  , .vmulpd 5 3 4
  , .vaddpd 6 2 5
  , .vmovupdStore bufZ base 6
  ]

theorem affine4_avx2_strict_bit_exact (alu : Ieee754Alu) (s : Avx2State)
    (bufA : BufId) (idxA : Nat) (bufB : BufId) (idxB : Nat)
    (bufX bufY bufZ : BufId) (base : Nat)
    (hZA : DisjointFromSlot bufZ base bufA idxA)
    (hZB : DisjointFromSlot bufZ base bufB idxB)
    (hZX : DisjointSlice bufZ base bufX base)
    (hZY : DisjointSlice bufZ base bufY base) :
    (execAvx2Prog alu s (affine4Avx2Prog bufA idxA bufB idxB bufX bufY bufZ base)).map (fun s' =>
      FourLaneScalarResult.mk
        (projectLaneRegs s'.ymm .l0)
        (projectLaneRegs s'.ymm .l1)
        (projectLaneRegs s'.ymm .l2)
        (projectLaneRegs s'.ymm .l3)
        s'.mem) =
    execFourScalarLanes alu s (affine4Avx2Prog bufA idxA bufB idxB bufX bufY bufZ base) := by
  apply execAvx2Prog_independent_outputs_sound
  intro instW hW wb wbase src heq instAny hAny
  simp only [affine4Avx2Prog, List.mem_cons, List.not_mem_nil, or_false] at hW hAny
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases heq
  rcases hAny with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hZA
  · exact hZX
  · trivial
  · exact hZB
  · exact hZY
  · trivial
  · trivial
  · exact Or.inr ⟨rfl, rfl⟩

/-- Scalar loop applying a pure per-element strict IEEE-754 kernel `f : Nat → F64Bits`
    over indices `[start, start + count)`. -/
def runScalarLoop (f : Nat → F64Bits) (bufOut : BufId) : Nat → Nat → Mem → Option Mem
  | _, 0, m => some m
  | start, n + 1, m =>
      (store1 m bufOut start (f start)).bind fun m' =>
        runScalarLoop f bufOut (start + 1) n m'

/-- 4-wide AVX2 main loop (`q` iterations of `vmovupdStore`). -/
def runVec4MainLoop (f : Nat → F64Bits) (bufOut : BufId) : Nat → Nat → Mem → Option Mem
  | _, 0, m => some m
  | start, q + 1, m =>
      let v : Ymm :=
        { v0 := f start, v1 := f (start + 1), v2 := f (start + 2), v3 := f (start + 3) }
      (vmovupdStore m bufOut start v).bind fun m' =>
        runVec4MainLoop f bufOut (start + 4) q m'

/-- Full `N`-element vectorized loop: `N / 4` 4-lane AVX2 iterations + `N % 4` scalar epilogue. -/
def runVec4WithEpilogue (f : Nat → F64Bits) (bufOut : BufId) (n : Nat) (m : Mem) : Option Mem :=
  (runVec4MainLoop f bufOut 0 (n / 4) m).bind fun mMid =>
    runScalarLoop f bufOut (4 * (n / 4)) (n % 4) mMid

theorem runScalarLoop_add (f : Nat → F64Bits) (bufOut : BufId) :
    ∀ (a b start : Nat) (m : Mem),
      runScalarLoop f bufOut start (a + b) m =
      ((runScalarLoop f bufOut start a m).bind fun m' =>
        runScalarLoop f bufOut (start + a) b m')
  | 0, b, start, m => by simp [runScalarLoop]
  | a + 1, b, start, m => by
      have hsucc : a + 1 + b = (a + b) + 1 := by omega
      rw [hsucc]
      simp only [runScalarLoop, Option.bind_assoc]
      cases store1 m bufOut start (f start) with
      | none => rfl
      | some m' =>
          simp only [Option.bind_some]
          rw [runScalarLoop_add f bufOut a b (start + 1) m']
          have hidx : start + 1 + a = start + (a + 1) := by omega
          rw [hidx]

theorem runVec4MainLoop_eq_scalarLoop (f : Nat → F64Bits) (bufOut : BufId) :
    ∀ (q start : Nat) (m : Mem),
      runVec4MainLoop f bufOut start q m = runScalarLoop f bufOut start (4 * q) m
  | 0, start, m => rfl
  | q + 1, start, m => by
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, runScalarLoop_add]
      simp only [runVec4MainLoop]
      have hone :
          vmovupdStore m bufOut start
            { v0 := f start, v1 := f (start + 1), v2 := f (start + 2), v3 := f (start + 3) } =
          runScalarLoop f bufOut start 4 m := by
        rw [vmovupdStore_eq_four_scalar_stores]
        simp only [scalarStore4, runScalarLoop]
        cases store1 m bufOut start (f start) with
        | none => rfl
        | some m0 =>
            simp only [Option.bind_some]
            cases store1 m0 bufOut (start + 1) (f (start + 1)) with
            | none => rfl
            | some m1 =>
                simp only [Option.bind_some]
                have h2 : start + 1 + 1 = start + 2 := by omega
                have h3 : start + 1 + 1 + 1 = start + 3 := by omega
                rw [h2, h3]
                cases store1 m1 bufOut (start + 2) (f (start + 2)) with
                | none => rfl
                | some m2 =>
                    simp only [Option.bind_some]
                    cases store1 m2 bufOut (start + 3) (f (start + 3)) <;> rfl
      rw [hone]
      cases runScalarLoop f bufOut start 4 m with
      | none => rfl
      | some m' =>
          simp only [Option.bind_some]
          exact runVec4MainLoop_eq_scalarLoop f bufOut q (start + 4) m'

/-- Theorem: For any trip count `N`, the 4-wide AVX2 main loop (`N / 4` vector iterations)
    plus scalar epilogue (`N % 4` iterations) produces the exact bit-for-bit identical
    memory state as `N` scalar IEEE-754 iterations. -/
theorem loop4_with_epilogue_bit_exact (f : Nat → F64Bits) (bufOut : BufId) (n : Nat) (m : Mem) :
    runVec4WithEpilogue f bufOut n m = runScalarLoop f bufOut 0 n m := by
  unfold runVec4WithEpilogue
  rw [runVec4MainLoop_eq_scalarLoop]
  have hadd := runScalarLoop_add f bufOut (4 * (n / 4)) (n % 4) 0 m
  rw [Nat.zero_add, Nat.div_add_mod n 4] at hadd
  exact hadd.symm

/-! ============================================================================
    Part 5: Exact IEEE-754 binary64 RNE Witnesses & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Exact IEEE-754 binary64 round-to-nearest-even (RNE) rounding of an integer numerator
    `num` scaled by `2^(-scale)` for non-negative `num > 0` into a canonical normal binary64
    bit pattern (biased exponent `1..2046`, 52-bit trailing significand).
    Used strictly to ground concrete real-world IEEE-754 counterexamples without axioms. -/
def roundPosDyadicRNE (num : Nat) (scale : Nat) : F64Bits :=
  if num = 0 then
    0x0000000000000000#64
  else
    let e := Nat.log2 num
    if e ≤ 52 then
      let sig := num * 2 ^ (52 - e)
      let biasedExp := 1023 + e - scale
      let mant := sig - 2 ^ 52
      BitVec.ofNat 64 (biasedExp * 2 ^ 52 + mant)
    else
      let sh := e - 52
      let half := 2 ^ (sh - 1)
      let q := num / 2 ^ sh
      let r := num % 2 ^ sh
      let qRounded :=
        if r > half then q + 1
        else if r < half then q
        else if q % 2 == 1 then q + 1 else q
      if qRounded == 2 ^ 53 then
        let biasedExp := 1023 + e + 1 - scale
        BitVec.ofNat 64 (biasedExp * 2 ^ 52)
      else
        let biasedExp := 1023 + e - scale
        let mant := qRounded - 2 ^ 52
        BitVec.ofNat 64 (biasedExp * 2 ^ 52 + mant)

/-- Exact signed IEEE-754 binary64 RNE rounding of `num * 2^(-scale)` for `num : Int`. -/
def roundIntDyadicRNE (num : Int) (scale : Nat) : F64Bits :=
  if num = 0 then
    0x0000000000000000#64
  else if num > 0 then
    roundPosDyadicRNE num.toNat scale
  else
    BitVec.ofNat 64 (2 ^ 63) ||| roundPosDyadicRNE (-num).toNat scale

/-- Decode a normal finite `F64Bits` (biased exponent `1..2046`) into `(signedSig, shift)`
    representing `signedSig * 2^(shift - 1075)`. For `±0.0`, returns `(0, 0)`. -/
def decodeNormalF64 (w : F64Bits) : Int × Nat :=
  let raw := w.toNat
  let sign := raw / 2 ^ 63
  let exp := (raw / 2 ^ 52) % 2048
  let mant := raw % 2 ^ 52
  if exp = 0 then
    (0, 0)
  else
    let sig : Int := Int.ofNat (2 ^ 52 + mant)
    (if sign == 1 then -sig else sig, exp)

/-- Exact IEEE-754 binary64 RNE addition on normal finite numbers and `±0.0`. -/
def ieeeFaddNormal (a b : F64Bits) : F64Bits :=
  let (sa, ea) := decodeNormalF64 a
  let (sb, eb) := decodeNormalF64 b
  if sa = 0 then b
  else if sb = 0 then a
  else
    let minE := min ea eb
    let num := sa * Int.ofNat (2 ^ (ea - minE)) + sb * Int.ofNat (2 ^ (eb - minE))
    if minE ≤ 1075 then
      roundIntDyadicRNE num (1075 - minE)
    else
      roundIntDyadicRNE (num * Int.ofNat (2 ^ (minE - 1075))) 0

/-- Exact IEEE-754 binary64 RNE multiplication on normal finite numbers and `±0.0`. -/
def ieeeFmulNormal (a b : F64Bits) : F64Bits :=
  let (sa, ea) := decodeNormalF64 a
  let (sb, eb) := decodeNormalF64 b
  if sa = 0 ∨ sb = 0 then 0x0000000000000000#64
  else
    let prod := sa * sb
    let eSum := ea + eb
    if eSum ≤ 2150 then
      roundIntDyadicRNE prod (2150 - eSum)
    else
      roundIntDyadicRNE (prod * Int.ofNat (2 ^ (eSum - 2150))) 0

/-- Exact IEEE-754 binary64 RNE fused multiply-add (`fma a b c`) with single rounding
    on normal finite numbers and `±0.0`. -/
def ieeeFmaNormal (a b c : F64Bits) : F64Bits :=
  let (sa, ea) := decodeNormalF64 a
  let (sb, eb) := decodeNormalF64 b
  let (sc, ec) := decodeNormalF64 c
  if sa = 0 ∨ sb = 0 then c
  else if sc = 0 then ieeeFmulNormal a b
  else
    let eProd := ea + eb
    let eC := ec + 1075
    let minE := min eProd eC
    let num :=
      (sa * sb) * Int.ofNat (2 ^ (eProd - minE)) +
      sc * Int.ofNat (2 ^ (eC - minE))
    if minE ≤ 2150 then
      roundIntDyadicRNE num (2150 - minE)
    else
      roundIntDyadicRNE (num * Int.ofNat (2 ^ (minE - 2150))) 0

/-- Concrete exact IEEE-754 binary64 RNE ALU instance (for normal finite inputs and `0.0`). -/
def concreteIeeeAlu : Ieee754Alu :=
  { fadd := ieeeFaddNormal
    fsub := fun a b => ieeeFaddNormal a (b ^^^ BitVec.ofNat 64 (2 ^ 63))
    fmul := ieeeFmulNormal
    fma  := ieeeFmaNormal }

/-- NEGATIVE CONTROL 1 (Concrete IEEE-754 Binary64 Witness):
    FMA contraction (`vfmadd231pd`) diverges bit-for-bit from strict two-rounding
    `vaddpd (vmulpd a b) c` on `a = b = 1 + 2^-52` (`0x3ff0000000000001`),
    `c = -(1 + 2^-51)` (`0xbff0000000000002`):
    - Strict two-rounding produces `+0.0` (`0x0000000000000000`).
    - Fused FMA produces `2^-104` (`0x3970000000000000`). -/
theorem neg_ctrl_fma_contraction_diverges_ieee754 :
    let a : F64Bits := 0x3ff0000000000001#64
    let b : F64Bits := 0x3ff0000000000001#64
    let c : F64Bits := 0xbff0000000000002#64
    evalScalarStrictMulAdd concreteIeeeAlu a b c = 0x0000000000000000#64 ∧
    concreteIeeeAlu.fma a b c = 0x3970000000000000#64 ∧
    evalScalarStrictMulAdd concreteIeeeAlu a b c ≠ concreteIeeeAlu.fma a b c := by
  decide

/-- NEGATIVE CONTROL 1B (Universal Refutation):
    It is FALSE that FMA-contracted `lowerMulAdd4 alu false` equals strict `lowerMulAdd4 alu true`
    across all IEEE-754 ALUs and vector inputs. -/
theorem neg_ctrl_fma_contraction_not_bit_exact :
    ¬ (∀ (alu : Ieee754Alu) (a b c : Ymm),
        lowerMulAdd4 alu true a b c = lowerMulAdd4 alu false a b c) := by
  intro hall
  have h := hall concreteIeeeAlu
    (evalVbroadcastsd 0x3ff0000000000001#64)
    (evalVbroadcastsd 0x3ff0000000000001#64)
    (evalVbroadcastsd 0xbff0000000000002#64)
  have h0 := congrArg (fun v => v.get .l0) h
  have hdiv := neg_ctrl_fma_contraction_diverges_ieee754.2.2
  exact hdiv h0

/-- NEGATIVE CONTROL 2 (Concrete IEEE-754 Binary64 Witness):
    Reassociating left-to-right addition `(a + b) + c` into `a + (b + c)` diverges bit-for-bit
    on `a = -2^53` (`0xc340000000000000`), `b = 2^53` (`0x4340000000000000`),
    `c = 1.0` (`0x3ff0000000000000`):
    - Left-to-right: `(-2^53 + 2^53) + 1.0 = 1.0` (`0x3ff0000000000000`).
    - Right-associated: `-2^53 + (2^53 + 1.0) = -2^53 + 2^53 = +0.0` (`0x0000000000000000`). -/
theorem neg_ctrl_reassoc_breaks_left_to_right_ieee754 :
    let a : F64Bits := 0xc340000000000000#64
    let b : F64Bits := 0x4340000000000000#64
    let c : F64Bits := 0x3ff0000000000000#64
    concreteIeeeAlu.fadd (concreteIeeeAlu.fadd a b) c = 0x3ff0000000000000#64 ∧
    concreteIeeeAlu.fadd a (concreteIeeeAlu.fadd b c) = 0x0000000000000000#64 ∧
    concreteIeeeAlu.fadd (concreteIeeeAlu.fadd a b) c ≠
      concreteIeeeAlu.fadd a (concreteIeeeAlu.fadd b c) := by
  decide

/-- NEGATIVE CONTROL 2B (Universal Refutation):
    Reassociating IEEE-754 addition is NOT bit-exact. -/
theorem neg_ctrl_reassoc_not_bit_exact :
    ¬ (∀ (alu : Ieee754Alu) (a b c : F64Bits),
        alu.fadd (alu.fadd a b) c = alu.fadd a (alu.fadd b c)) := by
  intro hall
  exact neg_ctrl_reassoc_breaks_left_to_right_ieee754.2.2
    (hall concreteIeeeAlu 0xc340000000000000#64 0x4340000000000000#64 0x3ff0000000000000#64)

/-- NEGATIVE CONTROL 3 (Partial-Overlap Aliasing Breaks 4-Lane Equivalence):
    When a store to `(buf 0, base = 1)` partially overlaps a load from `(buf 0, base = 0)`
    (violating `LaneIndependentProg`), the 4-lane AVX2 program reads the pre-store `buf[1]`
    in lane 1, whereas sequential scalar execution reads lane 0's newly stored `buf[1]`. -/
theorem neg_ctrl_partial_alias_breaks_multilane :
    ¬ (∀ (alu : Ieee754Alu) (s : Avx2State) (prog : List Avx2Inst),
        (execAvx2Prog alu s prog).map (fun s' => s'.mem.data 0 2) =
        (execFourScalarLanes alu s prog).map (fun r => r.mem.data 0 2)) := by
  intro hall
  let one : F64Bits := 0x3ff0000000000000#64
  let initMem : Mem :=
    { len  := fun _ => 8
      data := fun _ _ => 0x0000000000000000#64 }
  let initState : Avx2State :=
    { ymm := fun _ => evalVbroadcastsd 0x0000000000000000#64
      mem := initMem }
  let badProg : List Avx2Inst :=
    [ .vmovupdLoad 0 0 0
    , .vbroadcastsdConst 1 one
    , .vaddpd 2 0 1
    , .vmovupdStore 0 1 2
    ]
  have h := hall concreteIeeeAlu initState badProg
  have hneq :
      (execAvx2Prog concreteIeeeAlu initState badProg).map (fun s' => s'.mem.data 0 2) ≠
      (execFourScalarLanes concreteIeeeAlu initState badProg).map (fun r => r.mem.data 0 2) := by
    decide
  exact hneq h

/-- NEGATIVE CONTROL 4 (Store Aliasing Broadcast Scalar Slot Breaks 4-Lane Equivalence):
    When a 4-lane store overwrites the memory slot read by a subsequent `vbroadcastsdMem`
    (violating `DisjointFromSlot`), AVX2 and 4-lane scalar execution diverge. -/
theorem neg_ctrl_broadcast_alias_breaks_multilane :
    ¬ (∀ (alu : Ieee754Alu) (s : Avx2State) (prog : List Avx2Inst),
        (execAvx2Prog alu s prog).map (fun s' => (s'.ymm 1).get .l1) =
        (execFourScalarLanes alu s prog).map (fun r => r.xmm1 1)) := by
  intro hall
  let one : F64Bits := 0x3ff0000000000000#64
  let initMem : Mem :=
    { len  := fun _ => 8
      data := fun _ _ => 0x0000000000000000#64 }
  let initState : Avx2State :=
    { ymm := fun _ => evalVbroadcastsd one
      mem := initMem }
  let badProg : List Avx2Inst :=
    [ .vbroadcastsdMem 1 0 0
    , .vmovupdStore 0 0 0
    ]
  have h := hall concreteIeeeAlu initState badProg
  have hneq :
      (execAvx2Prog concreteIeeeAlu initState badProg).map (fun s' => (s'.ymm 1).get .l1) ≠
      (execFourScalarLanes concreteIeeeAlu initState badProg).map (fun r => r.xmm1 1) := by
    decide
  exact hneq h

/-- NEGATIVE CONTROL 5 (Out-of-Bounds Lane 3 Fails Closed):
    When `m.len b = base + 3` (lanes 0, 1, 2 in bounds; lane 3 out of bounds), both
    `vmovupdLoad` and `vmovupdStore` trap (`none`). -/
theorem neg_ctrl_oob_lane3_vmovupd_traps (m : Mem) (b : BufId) (base : Nat) (v : Ymm)
    (hlen : m.len b = base + 3) :
    vmovupdLoad m b base = none ∧ vmovupdStore m b base v = none := by
  unfold vmovupdLoad vmovupdStore
  rw [hlen]
  have hlt : ¬ (base + 3 < base + 3) := Nat.lt_irrefl _
  simp [hlt]

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Audits
    ============================================================================ -/

/-- Executable witness: 4-lane AXPY `y[0..3] = 2.0 * x[0..3] + y[0..3]` via `execAvx2Prog`
    matches `execFourScalarLanes` bit-for-bit on every output slot. -/
theorem witness_axpy4_bit_exact :
    let two : F64Bits := 0x4000000000000000#64
    let one : F64Bits := 0x3ff0000000000000#64
    let three : F64Bits := 0x4008000000000000#64
    let mem0 : Mem :=
      { len := fun _ => 4
        data := fun b i =>
          if b = 0 then two
          else if b = 1 then (if i = 0 then one else if i = 1 then two else three)
          else one }
    let s0 : Avx2State := { ymm := fun _ => evalVbroadcastsd 0#64, mem := mem0 }
    let prog := axpy4Avx2Prog 0 0 1 2 0
    (execAvx2Prog concreteIeeeAlu s0 prog).map (fun s' =>
      (s'.mem.data 2 0, s'.mem.data 2 1, s'.mem.data 2 2, s'.mem.data 2 3)) =
    (execFourScalarLanes concreteIeeeAlu s0 prog).map (fun r =>
      (r.mem.data 2 0, r.mem.data 2 1, r.mem.data 2 2, r.mem.data 2 3)) := by
  decide

/-- Executable witness: 4-lane out-of-place affine `z[0..3] = a*x[0..3] + b*y[0..3]`
    via `execAvx2Prog` matches `execFourScalarLanes` bit-for-bit (and produces exact `+0.0`,
    not FMA's `2^-104`). -/
theorem witness_affine4_bit_exact :
    let a : F64Bits := 0x3ff0000000000001#64  -- 1 + 2^-52
    let b : F64Bits := 0xbff0000000000002#64  -- -(1 + 2^-51)
    let one : F64Bits := 0x3ff0000000000000#64
    let mem0 : Mem :=
      { len := fun _ => 4
        data := fun buf _ =>
          if buf = 0 then a
          else if buf = 1 then b
          else if buf = 2 then a
          else if buf = 3 then one
          else 0#64 }
    let s0 : Avx2State := { ymm := fun _ => evalVbroadcastsd 0#64, mem := mem0 }
    let prog := affine4Avx2Prog 0 0 1 0 2 3 4 0
    (execAvx2Prog concreteIeeeAlu s0 prog).map (fun s' =>
      (s'.mem.data 4 0, s'.mem.data 4 1, s'.mem.data 4 2, s'.mem.data 4 3)) =
    some (0#64, 0#64, 0#64, 0#64) ∧
    (execAvx2Prog concreteIeeeAlu s0 prog).map (fun s' =>
      (s'.mem.data 4 0, s'.mem.data 4 1, s'.mem.data 4 2, s'.mem.data 4 3)) =
    (execFourScalarLanes concreteIeeeAlu s0 prog).map (fun r =>
      (r.mem.data 4 0, r.mem.data 4 1, r.mem.data 4 2, r.mem.data 4 3)) := by
  decide

-- Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vbroadcastsd_lane_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vbroadcastsd_lane_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vaddpd_lane_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vaddpd_lane_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vmulpd_lane_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vmulpd_lane_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.strict_mul_add_lane_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.strict_mul_add_lane_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.lowerMulAdd4_strict_bit_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.lowerMulAdd4_strict_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdLoad_eq_four_scalar_loads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdLoad_eq_four_scalar_loads

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_eq_four_scalar_stores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_eq_four_scalar_stores

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_preserves_disjoint_load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_preserves_disjoint_load

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_comm_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_comm_disjoint

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_vmovupdLoad_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.vmovupdStore_vmovupdLoad_roundtrip

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.execAvx2Inst_eq_four_scalar_insts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.execAvx2Inst_eq_four_scalar_insts

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.execAvx2Prog_eq_four_scalar_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.execAvx2Prog_eq_four_scalar_runs

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.execAvx2Prog_independent_outputs_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.execAvx2Prog_independent_outputs_sound

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.foldl_strict_vec4_lane_exact' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.foldl_strict_vec4_lane_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.axpy4_avx2_strict_bit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.axpy4_avx2_strict_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.affine4_avx2_strict_bit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.affine4_avx2_strict_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.loop4_with_epilogue_bit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.loop4_with_epilogue_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_fma_contraction_diverges_ieee754' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_fma_contraction_diverges_ieee754

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_fma_contraction_not_bit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_fma_contraction_not_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_reassoc_breaks_left_to_right_ieee754' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_reassoc_breaks_left_to_right_ieee754

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_reassoc_not_bit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_reassoc_not_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_partial_alias_breaks_multilane' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_partial_alias_breaks_multilane

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_broadcast_alias_breaks_multilane' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_broadcast_alias_breaks_multilane

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_oob_lane3_vmovupd_traps' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.neg_ctrl_oob_lane3_vmovupd_traps

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.witness_axpy4_bit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.witness_axpy4_bit_exact

/-- info: 'ZedVerify.StrictIeeeSimdMultilaneSound.witness_affine4_bit_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StrictIeeeSimdMultilaneSound.witness_affine4_bit_exact

end ZedVerify.StrictIeeeSimdMultilaneSound
