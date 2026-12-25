/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4-Wide AVX2/FMA Auto-Vectorization (`vmovupd`/`vaddpd`/`vmulpd`/`vpaddq`),
  Exact IEEE-754 Tree-Reduction Preservation, and `@cryptosafe` Skip Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Avx2AutoVecStrictFpSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero unproved obligations, zero custom postulates,
  zero compiler-bypass reductions, zero warnings) covering:

    Part 1 — Exact 64-Bit Machine Words, 256-Bit `Ymm` (`Vec4`) & Strict IEEE-754 ALU
      - `Word64`, `Lane`, `Vec4`, `FpMode`, `StrictFpAlu` (no FP algebraic laws assumed)
      - 4-wide ops: `vaddpd`, `vmulpd`, `vfmadd231pd`, `vpaddq`, `vbroadcastsd`, `lowerMulAdd4`
      - Lane-exactness theorems and exact two's-complement `vpaddq` algebra

    Part 2 — Flat 64-Bit Memory, 256-Bit `vmovupd` Load/Store & `NoForwardOverlap4` Guard
      - `Mem`, `memLoad`, `memStore`, `InBounds4`, `vmovupdLoad`, `vmovupdStore`
      - Equivalence with 4 sequential scalar loads/stores, length & frame preservation
      - Byte-level alias guard `aliasGuardBytes` iff `NoForwardOverlap4`
      - 4-wide `vmovupd` + `vaddpd`/`vmulpd`/`vpaddq`/strict-AXPY soundness + `N = 4*q + r` epilogue

    Part 3 — Exact IEEE-754 Tree-Reduction Preservation, Strict Left-to-Right Fold & `vpaddq`
      - `ReduceTree`, `Vec4Tree`, `hredTreeF64`, `avx2_tree_reduction_exact`
      - Elementwise `vaddpd` tree lane preservation (`avx2_vaddpd_tree_lane_exact`)
      - 4-wide `vmulpd` + pairwise tree dot product preservation (`avx2_dot_tree_exact`)
      - Strict left-to-right `vmulpd` + `hredStrictLtrF64` + epilogue (`avx2_strict_dot_ltr_exact`)
      - Exact `i64` `vpaddq` 4-lane accumulator + horizontal tree reduction (`avx2_vpaddq_sum_exact`)

    Part 4 — Auto-Vectorization Gate, `@cryptosafe` Skip Soundness & DOIT Trace Non-Interference
      - `FuncAttrs`, `LoopKind`, `LoopDesc`, `AutoVecStatus`, `Avx2Opcode`
      - `planAutoVec`, `applyAutoVecPass`, `ObsEvent`, `traceOfProg`, `AllDoitSafe`, `NoYmmDirty`
      - `cryptosafe_always_skips`, `cryptosafe_pass_returns_scalar_verbatim`,
        `cryptosafe_preserves_obs_trace`, `cryptosafe_preserves_doit_and_no_ymm`,
        `strict_fp_never_emits_fma`

    Part 5 — Combined End-to-End Auto-Vectorization Soundness Theorem
      - `avx2_autovec_strict_fp_and_cryptosafe_sound`

    Part 6 — Concrete IEEE-754 binary64 Witness ALU & Negative Counterexample Theorems
      - `neg_tree_vs_ltr_reassoc_unsound` (exact binary64: `2^53, 0.0, 1.0, 1.0`)
      - `neg_strict_fma_contraction_unsound` (exact binary64: `(1+2^-52)^2 - (1+2^-51)`)
      - `neg_forward_alias_vmovupd_unsound` (`src = 0, dst = 1` forward overlap)
      - `neg_cryptosafe_forced_vec_violates_doit` (bypassing `@cryptosafe` breaks DOIT & trace)
      - `neg_oob_lane3_vmovupd_traps` (lane 3 out-of-bounds traps fail-closed)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Avx2AutoVecStrictFpSound.lean
-/

namespace ZedVerify.Avx2AutoVecStrictFpSound

/-! ============================================================================
    Part 1: Exact 64-Bit Machine Words, 256-Bit `Ymm` (`Vec4`) & Strict FP ALU
    ============================================================================ -/

/-- Exact 64-bit machine word representing either an IEEE-754 binary64 bit pattern
    (including `-0.0`, subnormals, `±∞`, and NaN payloads) or a two's-complement `i64`. -/
abbrev Word64 := BitVec 64

/-- The 4 independent 64-bit lanes of a 256-bit AVX2 `ymm` register. -/
inductive Lane where
  | l0
  | l1
  | l2
  | l3
  deriving DecidableEq, Repr

/-- Zero-based element index (`0, 1, 2, 3`) of an AVX2 64-bit lane. -/
def Lane.toNat : Lane → Nat
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

/-- A 256-bit AVX2 `ymm` register carrying 4 exact 64-bit lanes. -/
structure Vec4 where
  l0 : Word64
  l1 : Word64
  l2 : Word64
  l3 : Word64
  deriving DecidableEq, Repr

/-- Extract a single 64-bit lane from a 256-bit `Vec4`. -/
def Vec4.get (v : Vec4) : Lane → Word64
  | .l0 => v.l0
  | .l1 => v.l1
  | .l2 => v.l2
  | .l3 => v.l3

/-- Construct a `Vec4` from a lane-indexed function. -/
def Vec4.ofFn (f : Lane → Word64) : Vec4 :=
  ⟨f .l0, f .l1, f .l2, f .l3⟩

theorem vec4_ext {u v : Vec4} (h : ∀ k : Lane, u.get k = v.get k) : u = v := by
  cases u
  cases v
  have h0 := h .l0
  have h1 := h .l1
  have h2 := h .l2
  have h3 := h .l3
  simp [Vec4.get] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rfl

@[simp] theorem vec4_get_ofFn (f : Lane → Word64) (k : Lane) :
    (Vec4.ofFn f).get k = f k := by
  cases k <;> rfl

/-- Floating-point contraction/reassociation mode for a function.
    `strict` enforces exact IEEE-754 rounding (no FMA contraction, no reassociation).
    `approx` permits `@approx`-gated FMA contraction (`vfmadd231pd`). -/
inductive FpMode where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Abstract strict IEEE-754 binary64 ALU operating on exact 64-bit bit patterns.
    Deliberately assumes ZERO algebraic laws (no associativity, no commutativity,
    no distributivity, and no equality between `fma a b c` and `fadd (fmul a b) c`). -/
structure StrictFpAlu where
  fadd : Word64 → Word64 → Word64
  fmul : Word64 → Word64 → Word64
  fma  : Word64 → Word64 → Word64 → Word64

/-- AVX2 `vaddpd`: 4-lane strict IEEE-754 binary64 packed addition. -/
def vaddpd (alu : StrictFpAlu) (x y : Vec4) : Vec4 :=
  ⟨alu.fadd x.l0 y.l0, alu.fadd x.l1 y.l1, alu.fadd x.l2 y.l2, alu.fadd x.l3 y.l3⟩

/-- AVX2 `vmulpd`: 4-lane strict IEEE-754 binary64 packed multiplication. -/
def vmulpd (alu : StrictFpAlu) (x y : Vec4) : Vec4 :=
  ⟨alu.fmul x.l0 y.l0, alu.fmul x.l1 y.l1, alu.fmul x.l2 y.l2, alu.fmul x.l3 y.l3⟩

/-- FMA3 `vfmadd231pd`: 4-lane single-rounding fused multiply-add (`a * b + c`). -/
def vfmadd231pd (alu : StrictFpAlu) (a b c : Vec4) : Vec4 :=
  ⟨alu.fma a.l0 b.l0 c.l0, alu.fma a.l1 b.l1 c.l1,
   alu.fma a.l2 b.l2 c.l2, alu.fma a.l3 b.l3 c.l3⟩

/-- AVX2 `vpaddq`: 4-lane exact two's-complement 64-bit integer addition. -/
def vpaddq (x y : Vec4) : Vec4 :=
  ⟨x.l0 + y.l0, x.l1 + y.l1, x.l2 + y.l2, x.l3 + y.l3⟩

/-- AVX2 `vbroadcastsd`: replicate a single 64-bit scalar word across all 4 lanes. -/
def vbroadcastsd (w : Word64) : Vec4 :=
  ⟨w, w, w, w⟩

/-- Zero 256-bit `Vec4` register (`vpxor ymm, ymm, ymm`). -/
def vec4Zero : Vec4 :=
  ⟨0#64, 0#64, 0#64, 0#64⟩

/-- Mode-gated lowering of `a * b + c` across 4 lanes:
    strict IEEE-754 emits separate `vmulpd` then `vaddpd`; `@approx` emits `vfmadd231pd`. -/
def lowerMulAdd4 (alu : StrictFpAlu) (mode : FpMode) (a b c : Vec4) : Vec4 :=
  match mode with
  | .strict => vaddpd alu (vmulpd alu a b) c
  | .approx => vfmadd231pd alu a b c

@[simp] theorem vaddpd_lane_exact (alu : StrictFpAlu) (x y : Vec4) (k : Lane) :
    (vaddpd alu x y).get k = alu.fadd (x.get k) (y.get k) := by
  cases k <;> rfl

@[simp] theorem vmulpd_lane_exact (alu : StrictFpAlu) (x y : Vec4) (k : Lane) :
    (vmulpd alu x y).get k = alu.fmul (x.get k) (y.get k) := by
  cases k <;> rfl

@[simp] theorem vfmadd231pd_lane_exact (alu : StrictFpAlu) (a b c : Vec4) (k : Lane) :
    (vfmadd231pd alu a b c).get k = alu.fma (a.get k) (b.get k) (c.get k) := by
  cases k <;> rfl

@[simp] theorem vpaddq_lane_exact (x y : Vec4) (k : Lane) :
    (vpaddq x y).get k = x.get k + y.get k := by
  cases k <;> rfl

@[simp] theorem vbroadcastsd_lane_exact (w : Word64) (k : Lane) :
    (vbroadcastsd w).get k = w := by
  cases k <;> rfl

theorem lowerMulAdd4_strict_bit_exact (alu : StrictFpAlu) (a b c : Vec4) (k : Lane) :
    (lowerMulAdd4 alu .strict a b c).get k = alu.fadd (alu.fmul (a.get k) (b.get k)) (c.get k) := by
  cases k <;> rfl

theorem lowerMulAdd4_approx_eq_vfmadd231pd (alu : StrictFpAlu) (a b c : Vec4) :
    lowerMulAdd4 alu .approx a b c = vfmadd231pd alu a b c := rfl

theorem vpaddq_assoc (x y z : Vec4) : vpaddq (vpaddq x y) z = vpaddq x (vpaddq y z) := by
  apply vec4_ext
  intro k
  simp [BitVec.add_assoc]

theorem vpaddq_comm (x y : Vec4) : vpaddq x y = vpaddq y x := by
  apply vec4_ext
  intro k
  simp [BitVec.add_comm]

theorem vpaddq_zero_left (x : Vec4) : vpaddq vec4Zero x = x := by
  apply vec4_ext
  intro k
  cases k <;> simp [vpaddq, vec4Zero, Vec4.get]

/-! ============================================================================
    Part 2: Flat 64-Bit Word Memory, 256-Bit `vmovupd` & `NoForwardOverlap4`
    ============================================================================ -/

/-- Flat 64-bit word-addressed memory model (stride-8 bytes per word). -/
abbrev Mem := List Word64

/-- Checked scalar 64-bit word load (`movsd` / `mov qword`). -/
def memLoad (m : Mem) (idx : Nat) : Option Word64 :=
  m[idx]?

/-- Checked scalar 64-bit word store (`movsd` / `mov qword`). -/
def memStore (m : Mem) (idx : Nat) (val : Word64) : Option Mem :=
  if idx < m.length then some (m.set idx val) else none

/-- Contiguous 4-word bounds predicate for 256-bit `vmovupd` (`base .. base + 3`). -/
def InBounds4 (m : Mem) (base : Nat) : Prop :=
  base + 4 ≤ m.length

/-- 256-bit `vmovupd` unaligned 4-lane vector load. -/
def vmovupdLoad (m : Mem) (base : Nat) : Option Vec4 :=
  if base + 4 ≤ m.length then
    match m[base]?, m[base + 1]?, m[base + 2]?, m[base + 3]? with
    | some w0, some w1, some w2, some w3 => some ⟨w0, w1, w2, w3⟩
    | _, _, _, _ => none
  else
    none

/-- 256-bit `vmovupd` unaligned 4-lane vector store. -/
def vmovupdStore (m : Mem) (base : Nat) (v : Vec4) : Option Mem :=
  if base + 4 ≤ m.length then
    some ((((m.set base v.l0).set (base + 1) v.l1).set (base + 2) v.l2).set (base + 3) v.l3)
  else
    none

/-- Four sequential scalar loads at `base, base+1, base+2, base+3`. -/
def scalarLoad4 (m : Mem) (base : Nat) : Option Vec4 := do
  let w0 ← memLoad m base
  let w1 ← memLoad m (base + 1)
  let w2 ← memLoad m (base + 2)
  let w3 ← memLoad m (base + 3)
  pure ⟨w0, w1, w2, w3⟩

/-- Four sequential scalar stores at `base, base+1, base+2, base+3`. -/
def scalarStore4 (m : Mem) (base : Nat) (v : Vec4) : Option Mem := do
  let m1 ← memStore m base v.l0
  let m2 ← memStore m1 (base + 1) v.l1
  let m3 ← memStore m2 (base + 2) v.l2
  memStore m3 (base + 3) v.l3

theorem memLoad_some_iff (m : Mem) (idx : Nat) :
    (∃ w, memLoad m idx = some w) ↔ idx < m.length := by
  unfold memLoad
  constructor
  · rintro ⟨w, hw⟩
    by_cases h : idx < m.length
    · exact h
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hw
  · intro h
    exact ⟨m[idx], List.getElem?_eq_getElem h⟩

theorem memStore_preserves_length {m m' : Mem} {idx : Nat} {val : Word64}
    (h : memStore m idx val = some m') : m'.length = m.length := by
  unfold memStore at h
  split at h
  · cases h; simp
  · cases h

theorem memLoad_memStore_same {m m' : Mem} {idx : Nat} {val : Word64}
    (h : memStore m idx val = some m') : memLoad m' idx = some val := by
  unfold memStore at h
  split at h
  · rename_i hlt
    cases h
    unfold memLoad
    simp [List.getElem?_set_self hlt]
  · cases h

theorem memLoad_memStore_ne {m m' : Mem} {idx j : Nat} {val : Word64}
    (h : memStore m idx val = some m') (hne : idx ≠ j) :
    memLoad m' j = memLoad m j := by
  unfold memStore at h
  split at h
  · cases h
    unfold memLoad
    exact List.getElem?_set_ne hne
  · cases h

theorem inBounds4_iff_all_lanes (m : Mem) (base : Nat) :
    InBounds4 m base ↔ ∀ k : Lane, base + k.toNat < m.length := by
  unfold InBounds4
  constructor
  · intro h k
    cases k <;> simp [Lane.toNat] <;> omega
  · intro h
    have h3 := h .l3
    simp [Lane.toNat] at h3
    omega

theorem vmovupdLoad_some_iff (m : Mem) (base : Nat) :
    (∃ v, vmovupdLoad m base = some v) ↔ InBounds4 m base := by
  unfold vmovupdLoad InBounds4
  constructor
  · rintro ⟨v, hv⟩
    split at hv
    · assumption
    · cases hv
  · intro h
    have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    simp [h, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3]

theorem vmovupdStore_some_iff (m : Mem) (base : Nat) (v : Vec4) :
    (∃ m', vmovupdStore m base v = some m') ↔ InBounds4 m base := by
  unfold vmovupdStore InBounds4
  constructor
  · rintro ⟨m', hm'⟩
    split at hm'
    · assumption
    · cases hm'
  · intro h
    simp [h]

theorem vmovupdLoad_eq_scalarLoad4 (m : Mem) (base : Nat) :
    vmovupdLoad m base = scalarLoad4 m base := by
  unfold vmovupdLoad scalarLoad4 memLoad
  by_cases h : base + 4 ≤ m.length
  · have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    simp [h, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3]
  · simp [h]
    cases h0 : m[base]? with
    | none => rfl
    | some w0 =>
      cases h1 : m[base + 1]? with
      | none => rfl
      | some w1 =>
        cases h2 : m[base + 2]? with
        | none => rfl
        | some w2 =>
          have h3 : m.length ≤ base + 3 := by omega
          simp [List.getElem?_eq_none h3]

theorem vmovupdStore_eq_scalarStore4 (m : Mem) (base : Nat) (v : Vec4) :
    vmovupdStore m base v = scalarStore4 m base v := by
  unfold vmovupdStore scalarStore4 memStore
  by_cases h : base + 4 ≤ m.length
  · have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    simp [h, h0, h1, h2, h3]
  · simp [h]
    by_cases h0 : base < m.length
    · simp [h0]
      by_cases h1 : base + 1 < m.length
      · simp [h1]
        by_cases h2 : base + 2 < m.length
        · simp [h2]
          have h3 : m.length ≤ base + 3 := by omega
          simp [h3]
        · simp [h2]
      · simp [h1]
    · simp [h0]

theorem vmovupdStore_preserves_length {m m' : Mem} {base : Nat} {v : Vec4}
    (h : vmovupdStore m base v = some m') : m'.length = m.length := by
  unfold vmovupdStore at h
  split at h
  · cases h; simp
  · cases h

theorem vmovupdStore_preserves_outside {m m' : Mem} {base j : Nat} {v : Vec4}
    (h : vmovupdStore m base v = some m') (hout : j < base ∨ base + 4 ≤ j) :
    memLoad m' j = memLoad m j := by
  unfold vmovupdStore at h
  split at h
  · cases h
    unfold memLoad
    have h3 : base + 3 ≠ j := by omega
    have h2 : base + 2 ≠ j := by omega
    have h1 : base + 1 ≠ j := by omega
    have h0 : base ≠ j := by omega
    rw [List.getElem?_set_ne h3, List.getElem?_set_ne h2,
        List.getElem?_set_ne h1, List.getElem?_set_ne h0]
  · cases h

theorem vmovupdStore_vmovupdLoad_roundtrip {m m' : Mem} {base : Nat} {v : Vec4}
    (h : vmovupdStore m base v = some m') :
    vmovupdLoad m' base = some v := by
  unfold vmovupdStore at h
  split at h
  · rename_i hlt
    cases h
    have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    unfold vmovupdLoad
    have hlen : base + 4 ≤ ((((m.set base v.l0).set (base + 1) v.l1).set (base + 2) v.l2).set (base + 3) v.l3).length := by
      simp [hlt]
    simp only [hlen, ↓reduceIte]
    have g0 : ((((m.set base v.l0).set (base + 1) v.l1).set (base + 2) v.l2).set (base + 3) v.l3)[base]? = some v.l0 := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_self h0]
    have g1 : ((((m.set base v.l0).set (base + 1) v.l1).set (base + 2) v.l2).set (base + 3) v.l3)[base + 1]? = some v.l1 := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by simp [h1])]
    have g2 : ((((m.set base v.l0).set (base + 1) v.l1).set (base + 2) v.l2).set (base + 3) v.l3)[base + 2]? = some v.l2 := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [h2])]
    have g3 : ((((m.set base v.l0).set (base + 1) v.l1).set (base + 2) v.l2).set (base + 3) v.l3)[base + 3]? = some v.l3 := by
      rw [List.getElem?_set_self (by simp [h3])]
    rw [g0, g1, g2, g3]
  · cases h

/-- Exact non-forward-overlap condition for 4-wide vectorization (`dst ≤ src ∨ src + 4 ≤ dst`).
    Permits in-place (`dst = src`), backward overlap (`dst < src`), and disjoint slices
    (`src + 4 ≤ dst`), while rejecting loop-carried RAW forward overlap (`src < dst < src + 4`). -/
def NoForwardOverlap4 (src dst : Nat) : Prop :=
  dst ≤ src ∨ src + 4 ≤ dst

/-- Runtime byte-level alias check emitted by `simd_avx2`: rejects `0 < dstByte - srcByte < 32`. -/
def aliasGuardBytes (srcByte dstByte : Nat) : Bool :=
  !(srcByte < dstByte && dstByte < srcByte + 32)

theorem aliasGuardBytes_iff_noForwardOverlap4 (src dst : Nat) :
    aliasGuardBytes (8 * src) (8 * dst) = true ↔ NoForwardOverlap4 src dst := by
  unfold aliasGuardBytes NoForwardOverlap4
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Single scalar binary map step: `m[dst] := op m[src1] m[src2]`. -/
def scalarBinopStep (op : Word64 → Word64 → Word64) (m : Mem)
    (src1 src2 dst : Nat) : Option Mem := do
  let x ← memLoad m src1
  let y ← memLoad m src2
  memStore m dst (op x y)

/-- `n` sequential scalar binary map iterations starting at `(src1, src2, dst)`. -/
def scalarBinopLoop (op : Word64 → Word64 → Word64) :
    Nat → Mem → Nat → Nat → Nat → Option Mem
  | 0, m, _, _, _ => some m
  | n + 1, m, src1, src2, dst => do
    let m1 ← scalarBinopStep op m src1 src2 dst
    scalarBinopLoop op n m1 (src1 + 1) (src2 + 1) (dst + 1)

/-- Single 4-wide AVX2 vector binary map step using `vmovupd` loads and `vmovupd` store. -/
def avx2BinopStep4 (vop : Vec4 → Vec4 → Vec4) (m : Mem)
    (src1 src2 dst : Nat) : Option Mem := do
  let vx ← vmovupdLoad m src1
  let vy ← vmovupdLoad m src2
  vmovupdStore m dst (vop vx vy)

/-- `q` 4-wide AVX2 vector chunks followed by `r` scalar epilogue iterations (`N = 4*q + r`). -/
def avx2BinopLoopWithEpilogue (op : Word64 → Word64 → Word64) (vop : Vec4 → Vec4 → Vec4) :
    Nat → Nat → Mem → Nat → Nat → Nat → Option Mem
  | 0, r, m, src1, src2, dst => scalarBinopLoop op r m src1 src2 dst
  | q + 1, r, m, src1, src2, dst => do
    let m1 ← avx2BinopStep4 vop m src1 src2 dst
    avx2BinopLoopWithEpilogue op vop q r m1 (src1 + 4) (src2 + 4) (dst + 4)

/-- Helper: under `NoForwardOverlap4 src dst`, storing to `dst + j` (for `j < k`) never
    clobbers reading `src + k`. -/
theorem memLoad_set_noForwardOverlap {m : Mem} {src dst j k : Nat} {val : Word64}
    (hno : NoForwardOverlap4 src dst) (hjk : j < k) (hk : k < 4) :
    (m.set (dst + j) val)[src + k]? = m[src + k]? := by
  have hne : dst + j ≠ src + k := by
    rcases hno with hle | hge <;> omega
  exact List.getElem?_set_ne hne

/-- Core 4-lane vector step soundness: if `vop` is lane-exact with respect to `op`, and
    both input pointers satisfy `NoForwardOverlap4` against `dst` (and all 3 slices are
    in bounds), then one 4-wide `vmovupd` + `vop` + `vmovupd` step is bit-for-bit identical
    to 4 sequential scalar iterations. -/
theorem avx2BinopStep4_eq_scalar4
    (op : Word64 → Word64 → Word64) (vop : Vec4 → Vec4 → Vec4)
    (hlane : ∀ vx vy k, (vop vx vy).get k = op (vx.get k) (vy.get k))
    (m : Mem) (src1 src2 dst : Nat)
    (hno1 : NoForwardOverlap4 src1 dst)
    (hno2 : NoForwardOverlap4 src2 dst)
    (hb1 : InBounds4 m src1)
    (hb2 : InBounds4 m src2)
    (hbd : InBounds4 m dst) :
    avx2BinopStep4 vop m src1 src2 dst = scalarBinopLoop op 4 m src1 src2 dst := by
  unfold InBounds4 at hb1 hb2 hbd
  have hx0 : src1 < m.length := by omega
  have hx1 : src1 + 1 < m.length := by omega
  have hx2 : src1 + 2 < m.length := by omega
  have hx3 : src1 + 3 < m.length := by omega
  have hy0 : src2 < m.length := by omega
  have hy1 : src2 + 1 < m.length := by omega
  have hy2 : src2 + 2 < m.length := by omega
  have hy3 : src2 + 3 < m.length := by omega
  have hd0 : dst < m.length := by omega
  have hd1 : dst + 1 < m.length := by omega
  have hd2 : dst + 2 < m.length := by omega
  have hd3 : dst + 3 < m.length := by omega
  let vx : Vec4 := ⟨m[src1], m[src1 + 1], m[src1 + 2], m[src1 + 3]⟩
  let vy : Vec4 := ⟨m[src2], m[src2 + 1], m[src2 + 2], m[src2 + 3]⟩
  have hv0 : (vop vx vy).l0 = op m[src1] m[src2] := by
    simpa [Vec4.get, vx, vy] using hlane vx vy .l0
  have hv1 : (vop vx vy).l1 = op m[src1 + 1] m[src2 + 1] := by
    simpa [Vec4.get, vx, vy] using hlane vx vy .l1
  have hv2 : (vop vx vy).l2 = op m[src1 + 2] m[src2 + 2] := by
    simpa [Vec4.get, vx, vy] using hlane vx vy .l2
  have hv3 : (vop vx vy).l3 = op m[src1 + 3] m[src2 + 3] := by
    simpa [Vec4.get, vx, vy] using hlane vx vy .l3
  have hload_x : vmovupdLoad m src1 = some vx := by
    unfold vmovupdLoad
    simp [hb1, List.getElem?_eq_getElem hx0, List.getElem?_eq_getElem hx1,
          List.getElem?_eq_getElem hx2, List.getElem?_eq_getElem hx3, vx]
  have hload_y : vmovupdLoad m src2 = some vy := by
    unfold vmovupdLoad
    simp [hb2, List.getElem?_eq_getElem hy0, List.getElem?_eq_getElem hy1,
          List.getElem?_eq_getElem hy2, List.getElem?_eq_getElem hy3, vy]
  have hlhs : avx2BinopStep4 vop m src1 src2 dst =
      some ((((m.set dst (op m[src1] m[src2])).set (dst + 1) (op m[src1 + 1] m[src2 + 1])).set
        (dst + 2) (op m[src1 + 2] m[src2 + 2])).set (dst + 3) (op m[src1 + 3] m[src2 + 3])) := by
    unfold avx2BinopStep4
    rw [hload_x, hload_y]
    simp [vmovupdStore, hbd, hv0, hv1, hv2, hv3]
  -- Now evaluate the 4 sequential scalar steps using `memLoad_set_noForwardOverlap`.
  let m1 := m.set dst (op m[src1] m[src2])
  let m2 := m1.set (dst + 1) (op m[src1 + 1] m[src2 + 1])
  let m3 := m2.set (dst + 2) (op m[src1 + 2] m[src2 + 2])
  let m4 := m3.set (dst + 3) (op m[src1 + 3] m[src2 + 3])
  have hs0 : scalarBinopStep op m src1 src2 dst = some m1 := by
    unfold scalarBinopStep memLoad memStore
    simp [List.getElem?_eq_getElem hx0, List.getElem?_eq_getElem hy0, hd0, m1]
  have hm1_x1 : m1[src1 + 1]? = some m[src1 + 1] := by
    have := memLoad_set_noForwardOverlap (m := m) (val := op m[src1] m[src2]) hno1 (j := 0) (k := 1) (by omega) (by omega)
    simpa [m1, List.getElem?_eq_getElem hx1] using this
  have hm1_y1 : m1[src2 + 1]? = some m[src2 + 1] := by
    have := memLoad_set_noForwardOverlap (m := m) (val := op m[src1] m[src2]) hno2 (j := 0) (k := 1) (by omega) (by omega)
    simpa [m1, List.getElem?_eq_getElem hy1] using this
  have hs1 : scalarBinopStep op m1 (src1 + 1) (src2 + 1) (dst + 1) = some m2 := by
    unfold scalarBinopStep memLoad memStore
    simp [hm1_x1, hm1_y1, m1, hd1, m2]
  have hm2_x2 : m2[src1 + 2]? = some m[src1 + 2] := by
    have h2a := memLoad_set_noForwardOverlap (m := m1) (val := op m[src1 + 1] m[src2 + 1]) hno1 (j := 1) (k := 2) (by omega) (by omega)
    have h2b := memLoad_set_noForwardOverlap (m := m) (val := op m[src1] m[src2]) hno1 (j := 0) (k := 2) (by omega) (by omega)
    simpa [m2, m1, List.getElem?_eq_getElem hx2] using h2a.trans h2b
  have hm2_y2 : m2[src2 + 2]? = some m[src2 + 2] := by
    have h2a := memLoad_set_noForwardOverlap (m := m1) (val := op m[src1 + 1] m[src2 + 1]) hno2 (j := 1) (k := 2) (by omega) (by omega)
    have h2b := memLoad_set_noForwardOverlap (m := m) (val := op m[src1] m[src2]) hno2 (j := 0) (k := 2) (by omega) (by omega)
    simpa [m2, m1, List.getElem?_eq_getElem hy2] using h2a.trans h2b
  have hs2 : scalarBinopStep op m2 (src1 + 2) (src2 + 2) (dst + 2) = some m3 := by
    unfold scalarBinopStep memLoad memStore
    simp [hm2_x2, hm2_y2, m2, m1, hd2, m3]
  have hm3_x3 : m3[src1 + 3]? = some m[src1 + 3] := by
    have h3a := memLoad_set_noForwardOverlap (m := m2) (val := op m[src1 + 2] m[src2 + 2]) hno1 (j := 2) (k := 3) (by omega) (by omega)
    have h3b := memLoad_set_noForwardOverlap (m := m1) (val := op m[src1 + 1] m[src2 + 1]) hno1 (j := 1) (k := 3) (by omega) (by omega)
    have h3c := memLoad_set_noForwardOverlap (m := m) (val := op m[src1] m[src2]) hno1 (j := 0) (k := 3) (by omega) (by omega)
    simpa [m3, m2, m1, List.getElem?_eq_getElem hx3] using (h3a.trans h3b).trans h3c
  have hm3_y3 : m3[src2 + 3]? = some m[src2 + 3] := by
    have h3a := memLoad_set_noForwardOverlap (m := m2) (val := op m[src1 + 2] m[src2 + 2]) hno2 (j := 2) (k := 3) (by omega) (by omega)
    have h3b := memLoad_set_noForwardOverlap (m := m1) (val := op m[src1 + 1] m[src2 + 1]) hno2 (j := 1) (k := 3) (by omega) (by omega)
    have h3c := memLoad_set_noForwardOverlap (m := m) (val := op m[src1] m[src2]) hno2 (j := 0) (k := 3) (by omega) (by omega)
    simpa [m3, m2, m1, List.getElem?_eq_getElem hy3] using (h3a.trans h3b).trans h3c
  have hs3 : scalarBinopStep op m3 (src1 + 3) (src2 + 3) (dst + 3) = some m4 := by
    unfold scalarBinopStep memLoad memStore
    simp [hm3_x3, hm3_y3, m3, m2, m1, hd3, m4]
  rw [hlhs]
  simp only [scalarBinopLoop, hs0, hs1, hs2, hs3, bind, Option.bind, Nat.add_assoc]
  rfl

/-- Helper: splitting a scalar loop of length `4 + k` into 4 steps followed by `k` steps. -/
theorem scalarBinopLoop_add4 (op : Word64 → Word64 → Word64) (k : Nat)
    (m : Mem) (src1 src2 dst : Nat) :
    scalarBinopLoop op (k + 4) m src1 src2 dst =
      (scalarBinopLoop op 4 m src1 src2 dst).bind fun m4 =>
        scalarBinopLoop op k m4 (src1 + 4) (src2 + 4) (dst + 4) := by
  show (do
    let m1 ← scalarBinopStep op m src1 src2 dst
    let m2 ← scalarBinopStep op m1 (src1 + 1) (src2 + 1) (dst + 1)
    let m3 ← scalarBinopStep op m2 (src1 + 1 + 1) (src2 + 1 + 1) (dst + 1 + 1)
    let m4 ← scalarBinopStep op m3 (src1 + 1 + 1 + 1) (src2 + 1 + 1 + 1) (dst + 1 + 1 + 1)
    scalarBinopLoop op k m4 (src1 + 1 + 1 + 1 + 1) (src2 + 1 + 1 + 1 + 1) (dst + 1 + 1 + 1 + 1)) =
    ((do
      let m1 ← scalarBinopStep op m src1 src2 dst
      let m2 ← scalarBinopStep op m1 (src1 + 1) (src2 + 1) (dst + 1)
      let m3 ← scalarBinopStep op m2 (src1 + 1 + 1) (src2 + 1 + 1) (dst + 1 + 1)
      let m4 ← scalarBinopStep op m3 (src1 + 1 + 1 + 1) (src2 + 1 + 1 + 1) (dst + 1 + 1 + 1)
      some m4).bind fun m4 =>
        scalarBinopLoop op k m4 (src1 + 4) (src2 + 4) (dst + 4))
  cases scalarBinopStep op m src1 src2 dst with
  | none => rfl
  | some m1 =>
    dsimp only [bind, Option.bind]
    cases scalarBinopStep op m1 (src1 + 1) (src2 + 1) (dst + 1) with
    | none => rfl
    | some m2 =>
      dsimp only [bind, Option.bind]
      cases scalarBinopStep op m2 (src1 + 1 + 1) (src2 + 1 + 1) (dst + 1 + 1) with
      | none => rfl
      | some m3 =>
        dsimp only [bind, Option.bind]
        cases scalarBinopStep op m3 (src1 + 1 + 1 + 1) (src2 + 1 + 1 + 1) (dst + 1 + 1 + 1) with
        | none => rfl
        | some m4 =>
          simp only [Nat.add_assoc]

/-- Full `N = 4*q + r` vector-body + scalar-epilogue bit-exact soundness theorem for
    4-wide `vmovupd` + `vop` loops (`vaddpd`, `vmulpd`, `vpaddq`). -/
theorem loop4_binop_with_epilogue_sound
    (op : Word64 → Word64 → Word64) (vop : Vec4 → Vec4 → Vec4)
    (hlane : ∀ vx vy k, (vop vx vy).get k = op (vx.get k) (vy.get k)) :
    ∀ (q r : Nat) (m : Mem) (src1 src2 dst : Nat),
      NoForwardOverlap4 src1 dst →
      NoForwardOverlap4 src2 dst →
      src1 + (4 * q + r) ≤ m.length →
      src2 + (4 * q + r) ≤ m.length →
      dst + (4 * q + r) ≤ m.length →
      avx2BinopLoopWithEpilogue op vop q r m src1 src2 dst =
        scalarBinopLoop op (4 * q + r) m src1 src2 dst := by
  intro q
  induction q with
  | zero =>
    intro r m src1 src2 dst _ _ _ _ _
    simp [avx2BinopLoopWithEpilogue]
  | succ q ih =>
    intro r m src1 src2 dst hno1 hno2 hb1 hb2 hbd
    have hstep := avx2BinopStep4_eq_scalar4 op vop hlane m src1 src2 dst hno1 hno2
      (by unfold InBounds4; omega) (by unfold InBounds4; omega) (by unfold InBounds4; omega)
    have hsplit : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
    rw [hsplit, scalarBinopLoop_add4]
    unfold avx2BinopLoopWithEpilogue
    rw [hstep]
    cases hm4 : scalarBinopLoop op 4 m src1 src2 dst with
    | none => rfl
    | some m4 =>
      have hlen : m4.length = m.length := by
        rw [← hstep] at hm4
        unfold avx2BinopStep4 at hm4
        cases hvx : vmovupdLoad m src1 with
        | none => simp [hvx] at hm4
        | some vx =>
          cases hvy : vmovupdLoad m src2 with
          | none => simp [hvx, hvy] at hm4
          | some vy =>
            simp [hvx, hvy] at hm4
            exact vmovupdStore_preserves_length hm4
      have hno1' : NoForwardOverlap4 (src1 + 4) (dst + 4) := by
        unfold NoForwardOverlap4 at hno1 ⊢; omega
      have hno2' : NoForwardOverlap4 (src2 + 4) (dst + 4) := by
        unfold NoForwardOverlap4 at hno2 ⊢; omega
      simpa using ih r m4 (src1 + 4) (src2 + 4) (dst + 4) hno1' hno2'
        (by omega) (by omega) (by omega)

/-- Concrete corollary: 4-wide `vmovupd` + `vaddpd` loop with epilogue is bit-exact. -/
theorem vmovupd_vaddpd_loop_sound (alu : StrictFpAlu)
    (q r : Nat) (m : Mem) (src1 src2 dst : Nat)
    (hno1 : NoForwardOverlap4 src1 dst) (hno2 : NoForwardOverlap4 src2 dst)
    (hb1 : src1 + (4 * q + r) ≤ m.length)
    (hb2 : src2 + (4 * q + r) ≤ m.length)
    (hbd : dst + (4 * q + r) ≤ m.length) :
    avx2BinopLoopWithEpilogue alu.fadd (vaddpd alu) q r m src1 src2 dst =
      scalarBinopLoop alu.fadd (4 * q + r) m src1 src2 dst :=
  loop4_binop_with_epilogue_sound alu.fadd (vaddpd alu) (vaddpd_lane_exact alu)
    q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd

/-- Concrete corollary: 4-wide `vmovupd` + `vmulpd` loop with epilogue is bit-exact. -/
theorem vmovupd_vmulpd_loop_sound (alu : StrictFpAlu)
    (q r : Nat) (m : Mem) (src1 src2 dst : Nat)
    (hno1 : NoForwardOverlap4 src1 dst) (hno2 : NoForwardOverlap4 src2 dst)
    (hb1 : src1 + (4 * q + r) ≤ m.length)
    (hb2 : src2 + (4 * q + r) ≤ m.length)
    (hbd : dst + (4 * q + r) ≤ m.length) :
    avx2BinopLoopWithEpilogue alu.fmul (vmulpd alu) q r m src1 src2 dst =
      scalarBinopLoop alu.fmul (4 * q + r) m src1 src2 dst :=
  loop4_binop_with_epilogue_sound alu.fmul (vmulpd alu) (vmulpd_lane_exact alu)
    q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd

/-- Concrete corollary: 4-wide `vmovupd` + `vpaddq` loop with epilogue is bit-exact. -/
theorem vmovupd_vpaddq_loop_sound
    (q r : Nat) (m : Mem) (src1 src2 dst : Nat)
    (hno1 : NoForwardOverlap4 src1 dst) (hno2 : NoForwardOverlap4 src2 dst)
    (hb1 : src1 + (4 * q + r) ≤ m.length)
    (hb2 : src2 + (4 * q + r) ≤ m.length)
    (hbd : dst + (4 * q + r) ≤ m.length) :
    avx2BinopLoopWithEpilogue (· + ·) vpaddq q r m src1 src2 dst =
      scalarBinopLoop (· + ·) (4 * q + r) m src1 src2 dst :=
  loop4_binop_with_epilogue_sound (· + ·) vpaddq vpaddq_lane_exact
    q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd

/-- Concrete corollary: 4-wide strict IEEE-754 AXPY (`y[i] = a * x[i] + y[i]`, zero FMA
    contraction) with `vbroadcastsd` + `vmulpd` + `vaddpd` is bit-exact. -/
theorem vmovupd_strict_axpy_loop_sound (alu : StrictFpAlu) (alpha : Word64)
    (q r : Nat) (m : Mem) (xBase yBase : Nat)
    (hno : NoForwardOverlap4 xBase yBase)
    (hbx : xBase + (4 * q + r) ≤ m.length)
    (hby : yBase + (4 * q + r) ≤ m.length) :
    avx2BinopLoopWithEpilogue
      (fun x y => alu.fadd (alu.fmul alpha x) y)
      (fun vx vy => lowerMulAdd4 alu .strict (vbroadcastsd alpha) vx vy)
      q r m xBase yBase yBase =
    scalarBinopLoop
      (fun x y => alu.fadd (alu.fmul alpha x) y)
      (4 * q + r) m xBase yBase yBase := by
  apply loop4_binop_with_epilogue_sound
  · intro vx vy k
    simp [lowerMulAdd4_strict_bit_exact]
  · exact hno
  · exact Or.inl (Nat.le_refl yBase)
  · exact hbx
  · exact hby
  · exact hby

/-! ============================================================================
    Part 3: Exact IEEE-754 Tree-Reduction Preservation & `vpaddq` Integer Reduction
    ============================================================================ -/

/-- Canonical binary reduction tree specifying the exact parenthesization (rounding order)
    of a floating-point reduction. -/
inductive ReduceTree where
  | leaf (w : Word64)
  | node (l r : ReduceTree)
  deriving DecidableEq, Repr

/-- Exact IEEE-754 evaluation of a binary reduction tree without any reassociation. -/
def evalReduceTree (op : Word64 → Word64 → Word64) : ReduceTree → Word64
  | .leaf w => w
  | .node l r => op (evalReduceTree op l) (evalReduceTree op r)

/-- Pairwise 2-level horizontal tree reduction of a 256-bit `Vec4`:
    `((v.l0 + v.l1) + (v.l2 + v.l3))`. -/
def hredTreeF64 (alu : StrictFpAlu) (v : Vec4) : Word64 :=
  alu.fadd (alu.fadd v.l0 v.l1) (alu.fadd v.l2 v.l3)

/-- The canonical 4-leaf balanced binary tree corresponding to a single `Vec4`. -/
def chunkTree4 (v : Vec4) : ReduceTree :=
  .node (.node (.leaf v.l0) (.leaf v.l1)) (.node (.leaf v.l2) (.leaf v.l3))

theorem hredTreeF64_eq_evalReduceTree (alu : StrictFpAlu) (v : Vec4) :
    hredTreeF64 alu v = evalReduceTree alu.fadd (chunkTree4 v) := rfl

/-- A binary tree whose leaves are 4-wide `Vec4` chunks (e.g., loaded via `vmovupd`). -/
inductive Vec4Tree where
  | chunk (v : Vec4)
  | combine (l r : Vec4Tree)
  deriving DecidableEq, Repr

/-- Expand a `Vec4Tree` into its exact underlying scalar `ReduceTree`. -/
def Vec4Tree.toScalarTree : Vec4Tree → ReduceTree
  | .chunk v => chunkTree4 v
  | .combine l r => .node l.toScalarTree r.toScalarTree

/-- AVX2 tree reduction: reduces each 4-wide leaf via `hredTreeF64` and combines internal
    nodes in exact binary tree order via `alu.fadd`. -/
def evalVec4TreeAvx2 (alu : StrictFpAlu) : Vec4Tree → Word64
  | .chunk v => hredTreeF64 alu v
  | .combine l r => alu.fadd (evalVec4TreeAvx2 alu l) (evalVec4TreeAvx2 alu r)

/-- MAIN TREE-REDUCTION PRESERVATION THEOREM (A):
    For ANY `StrictFpAlu` (zero algebraic laws assumed) and ANY `Vec4Tree`, 4-wide AVX2
    tree reduction preserves the exact IEEE-754 binary tree rounding bit-for-bit. -/
theorem avx2_tree_reduction_exact (alu : StrictFpAlu) (t : Vec4Tree) :
    evalVec4TreeAvx2 alu t = evalReduceTree alu.fadd t.toScalarTree := by
  induction t with
  | chunk v => rfl
  | combine l r ihl ihr =>
    simp [evalVec4TreeAvx2, Vec4Tree.toScalarTree, evalReduceTree, ihl, ihr]

/-- Project lane `k` out of a `Vec4Tree` to obtain the per-lane scalar `ReduceTree`. -/
def Vec4Tree.projectLane (k : Lane) : Vec4Tree → ReduceTree
  | .chunk v => .leaf (v.get k)
  | .combine l r => .node (l.projectLane k) (r.projectLane k)

/-- Elementwise 4-wide `vaddpd` tree reduction over a `Vec4Tree` (vertical tree across
    vectors, keeping all 4 lanes independent). -/
def evalVec4ElemTree (alu : StrictFpAlu) : Vec4Tree → Vec4
  | .chunk v => v
  | .combine l r => vaddpd alu (evalVec4ElemTree alu l) (evalVec4ElemTree alu r)

/-- MAIN TREE-REDUCTION PRESERVATION THEOREM (B):
    Elementwise 4-wide `vaddpd` binary tree reduction preserves each lane's exact scalar
    binary reduction tree bit-for-bit without cross-lane contamination or reassociation. -/
theorem avx2_vaddpd_tree_lane_exact (alu : StrictFpAlu) (t : Vec4Tree) (k : Lane) :
    (evalVec4ElemTree alu t).get k = evalReduceTree alu.fadd (t.projectLane k) := by
  induction t with
  | chunk v => rfl
  | combine l r ihl ihr =>
    simp [evalVec4ElemTree, Vec4Tree.projectLane, evalReduceTree, ihl, ihr]

/-- Pairwise product of two `Vec4Tree`s of identical shape (representing a dot-product
    tree where each leaf pair is multiplied by `vmulpd` and reduced by `hredTreeF64`). -/
inductive Vec4PairTree where
  | chunk (x y : Vec4)
  | combine (l r : Vec4PairTree)
  deriving DecidableEq, Repr

/-- Exact scalar binary tree of pairwise products `alu.fmul x_i y_i`. -/
def Vec4PairTree.toScalarProdTree (alu : StrictFpAlu) : Vec4PairTree → ReduceTree
  | .chunk x y =>
    .node
      (.node (.leaf (alu.fmul x.l0 y.l0)) (.leaf (alu.fmul x.l1 y.l1)))
      (.node (.leaf (alu.fmul x.l2 y.l2)) (.leaf (alu.fmul x.l3 y.l3)))
  | .combine l r => .node (l.toScalarProdTree alu) (r.toScalarProdTree alu)

/-- 4-wide AVX2 `vmulpd` + `hredTreeF64` tree dot product (zero FMA contraction). -/
def evalDotPairTreeAvx2 (alu : StrictFpAlu) : Vec4PairTree → Word64
  | .chunk x y => hredTreeF64 alu (vmulpd alu x y)
  | .combine l r => alu.fadd (evalDotPairTreeAvx2 alu l) (evalDotPairTreeAvx2 alu r)

/-- MAIN TREE-REDUCTION PRESERVATION THEOREM (C):
    4-wide `vmulpd` + pairwise tree reduction `hredTreeF64` produces the exact bit-for-bit
    IEEE-754 result of the scalar binary product tree. -/
theorem avx2_dot_tree_exact (alu : StrictFpAlu) (t : Vec4PairTree) :
    evalDotPairTreeAvx2 alu t = evalReduceTree alu.fadd (t.toScalarProdTree alu) := by
  induction t with
  | chunk x y => rfl
  | combine l r ihl ihr =>
    simp [evalDotPairTreeAvx2, Vec4PairTree.toScalarProdTree, evalReduceTree, ihl, ihr]

/-- Strict left-to-right horizontal fold of a 4-lane vector onto an accumulator:
    `((((acc + v.l0) + v.l1) + v.l2) + v.l3)`.
    Preserves exact scalar `foldl` order when the source loop is strict left-to-right. -/
def hredStrictLtrF64 (alu : StrictFpAlu) (acc : Word64) (v : Vec4) : Word64 :=
  alu.fadd (alu.fadd (alu.fadd (alu.fadd acc v.l0) v.l1) v.l2) v.l3

/-- Scalar strict left-to-right dot product over `n` elements in memory. -/
def scalarDotLtr (alu : StrictFpAlu) : Nat → Mem → Nat → Nat → Word64 → Option Word64
  | 0, _, _, _, acc => some acc
  | n + 1, m, xBase, yBase, acc => do
    let x ← memLoad m xBase
    let y ← memLoad m yBase
    scalarDotLtr alu n m (xBase + 1) (yBase + 1) (alu.fadd acc (alu.fmul x y))

/-- 4-wide AVX2 strict left-to-right dot product: `vmovupd` + `vmulpd` + `hredStrictLtrF64`
    for `q` vector chunks, followed by `r` scalar epilogue iterations. -/
def avx2StrictDotLtr (alu : StrictFpAlu) :
    Nat → Nat → Mem → Nat → Nat → Word64 → Option Word64
  | 0, r, m, xBase, yBase, acc => scalarDotLtr alu r m xBase yBase acc
  | q + 1, r, m, xBase, yBase, acc => do
    let vx ← vmovupdLoad m xBase
    let vy ← vmovupdLoad m yBase
    let acc' := hredStrictLtrF64 alu acc (vmulpd alu vx vy)
    avx2StrictDotLtr alu q r m (xBase + 4) (yBase + 4) acc'

theorem scalarDotLtr_add4 (alu : StrictFpAlu) (k : Nat) (m : Mem)
    (xBase yBase : Nat) (acc : Word64)
    (hbx : InBounds4 m xBase) (hby : InBounds4 m yBase) :
    scalarDotLtr alu (k + 4) m xBase yBase acc =
      (do
        let vx ← vmovupdLoad m xBase
        let vy ← vmovupdLoad m yBase
        scalarDotLtr alu k m (xBase + 4) (yBase + 4)
          (hredStrictLtrF64 alu acc (vmulpd alu vx vy))) := by
  unfold InBounds4 at hbx hby
  have hx0 : xBase < m.length := by omega
  have hx1 : xBase + 1 < m.length := by omega
  have hx2 : xBase + 2 < m.length := by omega
  have hx3 : xBase + 3 < m.length := by omega
  have hy0 : yBase < m.length := by omega
  have hy1 : yBase + 1 < m.length := by omega
  have hy2 : yBase + 2 < m.length := by omega
  have hy3 : yBase + 3 < m.length := by omega
  have hlhs : scalarDotLtr alu (k + 4) m xBase yBase acc =
      scalarDotLtr alu k m (xBase + 4) (yBase + 4)
        (alu.fadd (alu.fadd (alu.fadd (alu.fadd acc
          (alu.fmul m[xBase] m[yBase]))
          (alu.fmul m[xBase + 1] m[yBase + 1]))
          (alu.fmul m[xBase + 2] m[yBase + 2]))
          (alu.fmul m[xBase + 3] m[yBase + 3])) := by
    simp only [scalarDotLtr, memLoad, bind, Option.bind, Nat.add_assoc,
               List.getElem?_eq_getElem hx0, List.getElem?_eq_getElem hx1,
               List.getElem?_eq_getElem hx2, List.getElem?_eq_getElem hx3,
               List.getElem?_eq_getElem hy0, List.getElem?_eq_getElem hy1,
               List.getElem?_eq_getElem hy2, List.getElem?_eq_getElem hy3]
  rw [hlhs]
  unfold vmovupdLoad
  simp only [hbx, hby, ↓reduceIte, bind, Option.bind,
             List.getElem?_eq_getElem hx0, List.getElem?_eq_getElem hx1,
             List.getElem?_eq_getElem hx2, List.getElem?_eq_getElem hx3,
             List.getElem?_eq_getElem hy0, List.getElem?_eq_getElem hy1,
             List.getElem?_eq_getElem hy2, List.getElem?_eq_getElem hy3,
             hredStrictLtrF64, vmulpd]

/-- MAIN STRICT LEFT-TO-RIGHT DOT-PRODUCT SOUNDNESS THEOREM:
    4-wide `vmovupd` + `vmulpd` + `hredStrictLtrF64` + scalar epilogue is bit-for-bit
    identical to `scalarDotLtr` for all `N = 4*q + r` under ANY `StrictFpAlu`. -/
theorem avx2_strict_dot_ltr_exact (alu : StrictFpAlu) :
    ∀ (q r : Nat) (m : Mem) (xBase yBase : Nat) (acc : Word64),
      xBase + (4 * q + r) ≤ m.length →
      yBase + (4 * q + r) ≤ m.length →
      avx2StrictDotLtr alu q r m xBase yBase acc =
        scalarDotLtr alu (4 * q + r) m xBase yBase acc := by
  intro q
  induction q with
  | zero =>
    intro r m xBase yBase acc _ _
    simp [avx2StrictDotLtr]
  | succ q ih =>
    intro r m xBase yBase acc hbx hby
    have hsplit : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
    rw [hsplit, scalarDotLtr_add4 alu (4 * q + r) m xBase yBase acc
      (by unfold InBounds4; omega) (by unfold InBounds4; omega)]
    unfold avx2StrictDotLtr
    cases hvx : vmovupdLoad m xBase with
    | none => rfl
    | some vx =>
      cases hvy : vmovupdLoad m yBase with
      | none => rfl
      | some vy =>
        simpa using ih r m (xBase + 4) (yBase + 4)
          (hredStrictLtrF64 alu acc (vmulpd alu vx vy))
          (by omega) (by omega)

/-- Pairwise horizontal tree reduction of a 4-lane `i64` accumulator (`vpaddq` reduction). -/
def hredTreeI64 (acc : Vec4) : Word64 :=
  (acc.l0 + acc.l1) + (acc.l2 + acc.l3)

/-- Scalar left-to-right `i64` sum over `n` words in memory. -/
def scalarSumI64 : Nat → Mem → Nat → Word64 → Option Word64
  | 0, _, _, acc => some acc
  | n + 1, m, base, acc => do
    let w ← memLoad m base
    scalarSumI64 n m (base + 1) (acc + w)

/-- 4-wide AVX2 `vpaddq` lane-accumulator loop over `q` vector chunks. -/
def avx2VpaddqAccum : Nat → Mem → Nat → Vec4 → Option Vec4
  | 0, _, _, acc => some acc
  | q + 1, m, base, acc => do
    let v ← vmovupdLoad m base
    avx2VpaddqAccum q m (base + 4) (vpaddq acc v)

/-- Complete 4-wide `vpaddq` sum reduction: 4-lane `vpaddq` loop + horizontal tree
    reduction `hredTreeI64` + scalar epilogue `r`. -/
def avx2SumI64 (q r : Nat) (m : Mem) (base : Nat) (init : Word64) : Option Word64 := do
  let vecAcc ← avx2VpaddqAccum q m base ⟨init, 0#64, 0#64, 0#64⟩
  scalarSumI64 r m (base + 4 * q) (hredTreeI64 vecAcc)

theorem hredTreeI64_vpaddq (acc v : Vec4) :
    hredTreeI64 (vpaddq acc v) =
      (((hredTreeI64 acc + v.l0) + v.l1) + v.l2) + v.l3 := by
  unfold hredTreeI64 vpaddq
  bv_omega

theorem scalarSumI64_add4 (k : Nat) (m : Mem) (base : Nat) (acc : Word64)
    (hb : InBounds4 m base) :
    scalarSumI64 (k + 4) m base acc =
      (do
        let v ← vmovupdLoad m base
        scalarSumI64 k m (base + 4) ((((acc + v.l0) + v.l1) + v.l2) + v.l3)) := by
  unfold InBounds4 at hb
  have h0 : base < m.length := by omega
  have h1 : base + 1 < m.length := by omega
  have h2 : base + 2 < m.length := by omega
  have h3 : base + 3 < m.length := by omega
  have hlhs : scalarSumI64 (k + 4) m base acc =
      scalarSumI64 k m (base + 4)
        ((((acc + m[base]) + m[base + 1]) + m[base + 2]) + m[base + 3]) := by
    simp only [scalarSumI64, memLoad, bind, Option.bind, Nat.add_assoc,
               List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
               List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3]
  rw [hlhs]
  unfold vmovupdLoad
  simp only [hb, ↓reduceIte, bind, Option.bind,
             List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
             List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3]

theorem avx2VpaddqAccum_hred_eq_scalar :
    ∀ (q r : Nat) (m : Mem) (base : Nat) (acc : Vec4),
      base + (4 * q + r) ≤ m.length →
      (do
        let vecAcc ← avx2VpaddqAccum q m base acc
        scalarSumI64 r m (base + 4 * q) (hredTreeI64 vecAcc)) =
      scalarSumI64 (4 * q + r) m base (hredTreeI64 acc) := by
  intro q
  induction q with
  | zero =>
    intro r m base acc _
    simp [avx2VpaddqAccum]
  | succ q ih =>
    intro r m base acc hb
    have hsplit : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
    rw [hsplit, scalarSumI64_add4 (4 * q + r) m base (hredTreeI64 acc)
      (by unfold InBounds4; omega)]
    unfold avx2VpaddqAccum
    cases hv : vmovupdLoad m base with
    | none => rfl
    | some v =>
      have hidx : base + 4 * (q + 1) = (base + 4) + 4 * q := by omega
      have hsub := ih r m (base + 4) (vpaddq acc v) (by omega)
      rw [hredTreeI64_vpaddq] at hsub
      simpa [hidx] using hsub

/-- MAIN `vpaddq` INTEGER REDUCTION SOUNDNESS THEOREM:
    4-wide `vpaddq` lane accumulation + `hredTreeI64` horizontal tree reduction + scalar
    epilogue is bit-for-bit identical to sequential left-to-right `i64` sum for all `N`. -/
theorem avx2_vpaddq_sum_exact (q r : Nat) (m : Mem) (base : Nat) (init : Word64)
    (hb : base + (4 * q + r) ≤ m.length) :
    avx2SumI64 q r m base init = scalarSumI64 (4 * q + r) m base init := by
  unfold avx2SumI64
  have h := avx2VpaddqAccum_hred_eq_scalar q r m base ⟨init, 0#64, 0#64, 0#64⟩ hb
  have hinit : hredTreeI64 ⟨init, 0#64, 0#64, 0#64⟩ = init := by
    unfold hredTreeI64
    bv_omega
  simpa [hinit] using h

/-! ============================================================================
    Part 4: Auto-Vectorization Pass Gate & `@cryptosafe` Skip Soundness
    ============================================================================ -/

/-- Function-level attributes governing AVX2/FMA auto-vectorization. -/
structure FuncAttrs where
  cryptosafe : Bool
  fpMode     : FpMode
  hasAvx2    : Bool
  hasFma     : Bool
  deriving DecidableEq, Repr

/-- Loop pattern classes eligible for 4-wide AVX2/FMA auto-vectorization. -/
inductive LoopKind where
  | mapF64Add
  | mapF64Mul
  | mapF64Fma
  | mapI64Add
  | reduceF64Tree
  | reduceF64StrictLtr
  | reduceI64Sum
  deriving DecidableEq, Repr

/-- Loop descriptor consumed by the auto-vectorization pass. -/
structure LoopDesc where
  kind         : LoopKind
  tripCount    : Nat
  strideElems  : Nat
  hasLoopDep   : Bool
  src1ByteOff  : Nat
  src2ByteOff  : Nat
  dstByteOff   : Nat
  deriving DecidableEq, Repr

/-- Fail-closed decision status of the AVX2 auto-vectorization planner. -/
inductive AutoVecStatus where
  | skippedCryptosafe
  | skippedNoFeature
  | skippedStride
  | skippedLoopDep
  | skippedTripCount
  | skippedAlias
  | vectorized
  deriving DecidableEq, Repr

/-- Abstract machine opcodes emitted by the x86-64 scalar / AVX2 backend. -/
inductive Avx2Opcode where
  | scalarIntOp
  | scalarMemOp
  | vmovupdLoad
  | vmovupdStore
  | vaddpd
  | vmulpd
  | vfmadd231pd
  | vpaddq
  | vzeroupper
  deriving DecidableEq, Repr

/-- Intel DOIT constant-time safety predicate matching `simd_avx2.zed`:
    floating-point arithmetic (`vaddpd`, `vmulpd`, `vfmadd231pd`) is NOT DOIT-safe
    because subnormals/denormals induce data-dependent latency. -/
def opIsDoitSafe : Avx2Opcode → Bool
  | .scalarIntOp  => true
  | .scalarMemOp  => true
  | .vmovupdLoad  => true
  | .vmovupdStore => true
  | .vaddpd       => false
  | .vmulpd       => false
  | .vfmadd231pd  => false
  | .vpaddq       => true
  | .vzeroupper   => true

/-- Returns `true` iff the opcode touches 256-bit `ymm` upper state (requiring `vzeroupper`
    hygiene before legacy SSE transitions). -/
def opUsesYmm : Avx2Opcode → Bool
  | .scalarIntOp  => false
  | .scalarMemOp  => false
  | .vmovupdLoad  => true
  | .vmovupdStore => true
  | .vaddpd       => true
  | .vmulpd       => true
  | .vfmadd231pd  => true
  | .vpaddq       => true
  | .vzeroupper   => false

/-- Microarchitectural observation event for constant-time trace equivalence. -/
structure ObsEvent where
  op         : Avx2Opcode
  usesYmm    : Bool
  isDoitSafe : Bool
  deriving DecidableEq, Repr

/-- Observable microarchitectural trace of an opcode stream. -/
def traceOfProg (prog : List Avx2Opcode) : List ObsEvent :=
  prog.map fun op => ⟨op, opUsesYmm op, opIsDoitSafe op⟩

/-- Program-level DOIT constant-time safety invariant. -/
def AllDoitSafe (prog : List Avx2Opcode) : Prop :=
  ∀ op ∈ prog, opIsDoitSafe op = true

/-- Program-level zero-YMM-dirty invariant. -/
def NoYmmDirty (prog : List Avx2Opcode) : Prop :=
  ∀ op ∈ prog, opUsesYmm op = false

/-- Returns `true` iff the loop kind writes through `dstByteOff` and requires alias checks. -/
def LoopKind.hasStore : LoopKind → Bool
  | .mapF64Add          => true
  | .mapF64Mul          => true
  | .mapF64Fma          => true
  | .mapI64Add          => true
  | .reduceF64Tree      => false
  | .reduceF64StrictLtr => false
  | .reduceI64Sum       => false

/-- Fail-closed 4-wide AVX2/FMA auto-vectorization planner.
    `@cryptosafe` is checked FIRST so secret-bearing functions are unconditionally skipped. -/
def planAutoVec (attrs : FuncAttrs) (desc : LoopDesc) : AutoVecStatus :=
  if attrs.cryptosafe then
    .skippedCryptosafe
  else if !attrs.hasAvx2 then
    .skippedNoFeature
  else if desc.kind == .mapF64Fma && attrs.fpMode == .approx && !attrs.hasFma then
    .skippedNoFeature
  else if desc.strideElems != 1 then
    .skippedStride
  else if desc.hasLoopDep then
    .skippedLoopDep
  else if desc.tripCount < 4 then
    .skippedTripCount
  else if desc.kind.hasStore &&
      !(aliasGuardBytes desc.src1ByteOff desc.dstByteOff &&
        aliasGuardBytes desc.src2ByteOff desc.dstByteOff) then
    .skippedAlias
  else
    .vectorized

/-- Vectorized opcode sequence emitted when `planAutoVec` succeeds.
    Note: in `strict` FP mode, `mapF64Fma` lowers to separate `vmulpd` + `vaddpd`
    (never `vfmadd231pd`). -/
def emitVectorizedOps (fpMode : FpMode) : LoopKind → List Avx2Opcode
  | .mapF64Add =>
    [.vmovupdLoad, .vmovupdLoad, .vaddpd, .vmovupdStore, .vzeroupper]
  | .mapF64Mul =>
    [.vmovupdLoad, .vmovupdLoad, .vmulpd, .vmovupdStore, .vzeroupper]
  | .mapF64Fma =>
    match fpMode with
    | .strict => [.vmovupdLoad, .vmovupdLoad, .vmulpd, .vaddpd, .vmovupdStore, .vzeroupper]
    | .approx => [.vmovupdLoad, .vmovupdLoad, .vfmadd231pd, .vmovupdStore, .vzeroupper]
  | .mapI64Add =>
    [.vmovupdLoad, .vmovupdLoad, .vpaddq, .vmovupdStore, .vzeroupper]
  | .reduceF64Tree =>
    [.vmovupdLoad, .vaddpd, .vzeroupper]
  | .reduceF64StrictLtr =>
    [.vmovupdLoad, .vmovupdLoad, .vmulpd, .vzeroupper]
  | .reduceI64Sum =>
    [.vmovupdLoad, .vpaddq, .vzeroupper]

/-- Full auto-vectorization pass over a scalar loop program:
    returns `(status, outProg)`, preserving `scalarProg` verbatim on any skip. -/
def applyAutoVecPass (attrs : FuncAttrs) (desc : LoopDesc)
    (scalarProg : List Avx2Opcode) : AutoVecStatus × List Avx2Opcode :=
  let st := planAutoVec attrs desc
  match st with
  | .vectorized => (st, emitVectorizedOps attrs.fpMode desc.kind)
  | _           => (st, scalarProg)

/-- `@cryptosafe` SKIP SOUNDNESS (1): `@cryptosafe` unconditionally skips vectorization
    regardless of CPU features, FP mode, trip count, stride, or aliasing. -/
theorem cryptosafe_always_skips (attrs : FuncAttrs) (desc : LoopDesc)
    (hcs : attrs.cryptosafe = true) :
    planAutoVec attrs desc = .skippedCryptosafe := by
  unfold planAutoVec
  simp [hcs]

/-- `@cryptosafe` SKIP SOUNDNESS (2): `@cryptosafe` functions are returned syntactically
    verbatim unchanged by `applyAutoVecPass`. -/
theorem cryptosafe_pass_returns_scalar_verbatim (attrs : FuncAttrs) (desc : LoopDesc)
    (scalarProg : List Avx2Opcode) (hcs : attrs.cryptosafe = true) :
    applyAutoVecPass attrs desc scalarProg = (.skippedCryptosafe, scalarProg) := by
  unfold applyAutoVecPass
  rw [cryptosafe_always_skips attrs desc hcs]

/-- `@cryptosafe` SKIP SOUNDNESS (3): Skipping `@cryptosafe` preserves the exact
    microarchitectural observation trace `ObsEvent` list. -/
theorem cryptosafe_preserves_obs_trace (attrs : FuncAttrs) (desc : LoopDesc)
    (scalarProg : List Avx2Opcode) (hcs : attrs.cryptosafe = true) :
    traceOfProg (applyAutoVecPass attrs desc scalarProg).2 = traceOfProg scalarProg := by
  rw [cryptosafe_pass_returns_scalar_verbatim attrs desc scalarProg hcs]

/-- `@cryptosafe` SKIP SOUNDNESS (4): Skipping `@cryptosafe` preserves both `AllDoitSafe`
    and `NoYmmDirty` invariants (zero FP latency leaks, zero YMM state dirtying). -/
theorem cryptosafe_preserves_doit_and_no_ymm (attrs : FuncAttrs) (desc : LoopDesc)
    (scalarProg : List Avx2Opcode) (hcs : attrs.cryptosafe = true)
    (hdoit : AllDoitSafe scalarProg) (hnoymm : NoYmmDirty scalarProg) :
    AllDoitSafe (applyAutoVecPass attrs desc scalarProg).2 ∧
    NoYmmDirty (applyAutoVecPass attrs desc scalarProg).2 := by
  rw [cryptosafe_pass_returns_scalar_verbatim attrs desc scalarProg hcs]
  exact ⟨hdoit, hnoymm⟩

/-- Strict IEEE-754 non-contraction theorem: when `fpMode = .strict`, `emitVectorizedOps`
    NEVER emits `vfmadd231pd` for any loop kind. -/
theorem strict_fp_emit_never_fma (kind : LoopKind) :
    ∀ op ∈ emitVectorizedOps .strict kind, op ≠ .vfmadd231pd := by
  cases kind <;> simp [emitVectorizedOps]

/-- End-to-end strict FP pass non-contraction: if `attrs.fpMode = .strict` and the input
    scalar program has no `vfmadd231pd`, the pass output never contains `vfmadd231pd`. -/
theorem strict_fp_pass_never_emits_fma (attrs : FuncAttrs) (desc : LoopDesc)
    (scalarProg : List Avx2Opcode) (hstrict : attrs.fpMode = .strict)
    (hnoFma : ∀ op ∈ scalarProg, op ≠ .vfmadd231pd) :
    ∀ op ∈ (applyAutoVecPass attrs desc scalarProg).2, op ≠ .vfmadd231pd := by
  unfold applyAutoVecPass
  cases planAutoVec attrs desc with
  | vectorized =>
    simpa [hstrict] using strict_fp_emit_never_fma desc.kind
  | skippedCryptosafe | skippedNoFeature | skippedStride | skippedLoopDep
  | skippedTripCount | skippedAlias =>
    exact hnoFma

/-! ============================================================================
    Part 5: Combined End-to-End Auto-Vectorization Soundness Theorem
    ============================================================================ -/

/-- MAIN COMBINED SOUNDNESS THEOREM:
    Packages all five core guarantees of Zed's 4-wide AVX2/FMA auto-vectorization pass:
      1. `@cryptosafe` functions skip verbatim with exact microarchitectural trace preservation;
      2. Strict IEEE-754 mode never introduces FMA contraction (`vfmadd231pd`);
      3. 4-wide `vmovupd` + `vaddpd` / `vmulpd` / `vpaddq` loops with `N = 4*q + r` scalar
         epilogue are bit-for-bit identical to scalar execution under `NoForwardOverlap4`;
      4. 4-wide AVX2 binary tree reductions (`evalVec4TreeAvx2` and `evalDotPairTreeAvx2`)
         preserve exact IEEE-754 binary tree rounding bit-for-bit;
      5. 4-wide `vpaddq` lane-accumulator + horizontal tree reduction + epilogue is
         bit-for-bit identical to sequential `i64` sum for all `N`. -/
theorem avx2_autovec_strict_fp_and_cryptosafe_sound (alu : StrictFpAlu) :
    -- (1) `@cryptosafe` verbatim skip & trace preservation
    (∀ attrs desc prog, attrs.cryptosafe = true →
      applyAutoVecPass attrs desc prog = (.skippedCryptosafe, prog) ∧
      traceOfProg (applyAutoVecPass attrs desc prog).2 = traceOfProg prog) ∧
    -- (2) Strict IEEE-754 non-contraction
    (∀ attrs desc prog, attrs.fpMode = .strict →
      (∀ op ∈ prog, op ≠ .vfmadd231pd) →
      ∀ op ∈ (applyAutoVecPass attrs desc prog).2, op ≠ .vfmadd231pd) ∧
    -- (3) 4-wide `vmovupd` + `vaddpd`/`vmulpd`/`vpaddq` + epilogue bit-exactness
    (∀ q r m src1 src2 dst,
      NoForwardOverlap4 src1 dst → NoForwardOverlap4 src2 dst →
      src1 + (4 * q + r) ≤ m.length → src2 + (4 * q + r) ≤ m.length →
      dst + (4 * q + r) ≤ m.length →
      avx2BinopLoopWithEpilogue alu.fadd (vaddpd alu) q r m src1 src2 dst =
        scalarBinopLoop alu.fadd (4 * q + r) m src1 src2 dst ∧
      avx2BinopLoopWithEpilogue alu.fmul (vmulpd alu) q r m src1 src2 dst =
        scalarBinopLoop alu.fmul (4 * q + r) m src1 src2 dst ∧
      avx2BinopLoopWithEpilogue (· + ·) vpaddq q r m src1 src2 dst =
        scalarBinopLoop (· + ·) (4 * q + r) m src1 src2 dst) ∧
    -- (4) Exact IEEE-754 binary tree-reduction & strict left-to-right preservation
    (∀ t : Vec4Tree, evalVec4TreeAvx2 alu t = evalReduceTree alu.fadd t.toScalarTree) ∧
    (∀ t : Vec4PairTree, evalDotPairTreeAvx2 alu t = evalReduceTree alu.fadd (t.toScalarProdTree alu)) ∧
    -- (5) Exact `i64` `vpaddq` 4-lane accumulator + tree reduction + epilogue
    (∀ q r m base init, base + (4 * q + r) ≤ m.length →
      avx2SumI64 q r m base init = scalarSumI64 (4 * q + r) m base init) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs desc prog hcs
    exact ⟨cryptosafe_pass_returns_scalar_verbatim attrs desc prog hcs,
           cryptosafe_preserves_obs_trace attrs desc prog hcs⟩
  · intro attrs desc prog hstrict hnoFma
    exact strict_fp_pass_never_emits_fma attrs desc prog hstrict hnoFma
  · intro q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd
    exact ⟨vmovupd_vaddpd_loop_sound alu q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd,
           vmovupd_vmulpd_loop_sound alu q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd,
           vmovupd_vpaddq_loop_sound q r m src1 src2 dst hno1 hno2 hb1 hb2 hbd⟩
  · exact avx2_tree_reduction_exact alu
  · exact avx2_dot_tree_exact alu
  · intro q r m base init hb
    exact avx2_vpaddq_sum_exact q r m base init hb

/-! ============================================================================
    Part 6: Concrete IEEE-754 binary64 Witnesses & Negative Counterexamples
    ============================================================================ -/

/-- Exact IEEE-754 binary64 bit patterns for concrete counterexample witnesses:
    - `+0.0`           = `0x0000000000000000`
    - `1.0`            = `0x3ff0000000000000`
    - `2.0`            = `0x4000000000000000`
    - `2^53`           = `0x4340000000000000` (ulp = `2.0`, half-ulp = `1.0`)
    - `2^53 + 2.0`     = `0x4340000000000001`
    - `1 + 2^-52`      = `0x3ff0000000000001`
    - `1 + 2^-51`      = `0x3ff0000000000002`
    - `-(1 + 2^-51)`   = `0xbff0000000000002`
    - `2^-104`         = `0x3970000000000000` -/
def f64Zero           : Word64 := 0x0000000000000000#64
def f64One            : Word64 := 0x3ff0000000000000#64
def f64Two            : Word64 := 0x4000000000000000#64
def f64Pow53          : Word64 := 0x4340000000000000#64
def f64Pow53Plus2     : Word64 := 0x4340000000000001#64
def f64OnePlusEps     : Word64 := 0x3ff0000000000001#64
def f64OnePlus2Eps    : Word64 := 0x3ff0000000000002#64
def f64NegOnePlus2Eps : Word64 := 0xbff0000000000002#64
def f64TwoPowNeg104   : Word64 := 0x3970000000000000#64

/-- Concrete IEEE-754 binary64 round-to-nearest-even (RNE) witness ALU matching exact
    hardware `addsd` / `mulsd` / `vfmadd231sd` behavior on the witness domain:
    - `2^53 + 0.0 = 2^53`, `0.0 + 2^53 = 2^53`
    - `2^53 + 1.0 = 2^53` (exact tie at half-ulp rounds to even significand `0`)
    - `1.0 + 1.0 = 2.0`, `2^53 + 2.0 = 2^53 + 2.0`
    - `(1 + 2^-52) * (1 + 2^-52) = 1 + 2^-51` (drops `2^-104` under RNE)
    - `(1 + 2^-51) + (-(1 + 2^-51)) = +0.0`
    - `fma(1 + 2^-52, 1 + 2^-52, -(1 + 2^-51)) = 2^-104` (single rounding retains `2^-104`). -/
def ieee754WitnessAlu : StrictFpAlu where
  fadd x y :=
    if x == f64Zero then y
    else if y == f64Zero then x
    else if x == f64Pow53 && y == f64One then f64Pow53
    else if x == f64One && y == f64Pow53 then f64Pow53
    else if x == f64One && y == f64One then f64Two
    else if x == f64Pow53 && y == f64Two then f64Pow53Plus2
    else if x == f64Two && y == f64Pow53 then f64Pow53Plus2
    else if x == f64OnePlus2Eps && y == f64NegOnePlus2Eps then f64Zero
    else x + y
  fmul x y :=
    if x == f64OnePlusEps && y == f64OnePlusEps then f64OnePlus2Eps
    else x * y
  fma a b c :=
    if a == f64OnePlusEps && b == f64OnePlusEps && c == f64NegOnePlus2Eps then f64TwoPowNeg104
    else a * b + c

/-- NEGATIVE COUNTEREXAMPLE 1 (Tree Reduction vs. Left-to-Right Reassociation):
    Proves that reassociating a strict left-to-right `f64` sum into a pairwise binary tree
    is UNSOUND under IEEE-754 binary64 RNE.
    Witness `v = ⟨2^53, 0.0, 1.0, 1.0⟩`:
    - Pairwise tree `hredTreeF64`: `(2^53 + 0.0) + (1.0 + 1.0) = 2^53 + 2.0` (`0x4340000000000001`)
    - Strict left-to-right `hredStrictLtrF64`: `(((0.0 + 2^53) + 0.0) + 1.0) + 1.0 = 2^53` (`0x4340000000000000`). -/
theorem neg_tree_vs_ltr_reassoc_unsound :
    let v : Vec4 := ⟨f64Pow53, f64Zero, f64One, f64One⟩
    hredTreeF64 ieee754WitnessAlu v = f64Pow53Plus2 ∧
    hredStrictLtrF64 ieee754WitnessAlu f64Zero v = f64Pow53 ∧
    hredTreeF64 ieee754WitnessAlu v ≠ hredStrictLtrF64 ieee754WitnessAlu f64Zero v := by
  decide

/-- Universal negative corollary: tree reduction is NOT bit-exact with left-to-right fold
    for arbitrary strict IEEE-754 ALUs. -/
theorem neg_tree_not_eq_ltr_forall :
    ¬ (∀ (alu : StrictFpAlu) (v : Vec4),
        hredTreeF64 alu v = hredStrictLtrF64 alu f64Zero v) := by
  intro hall
  have h := hall ieee754WitnessAlu ⟨f64Pow53, f64Zero, f64One, f64One⟩
  exact neg_tree_vs_ltr_reassoc_unsound.2.2 h

/-- NEGATIVE COUNTEREXAMPLE 2 (Strict IEEE-754 vs. FMA Contraction):
    Proves that contracting `vmulpd` + `vaddpd` into `vfmadd231pd` without `@approx` is
    UNSOUND under strict IEEE-754 binary64.
    Witness `a = b = 1 + 2^-52`, `c = -(1 + 2^-51)`:
    - Strict `lowerMulAdd4 .strict`: `+0.0` (`0x0000000000000000`)
    - FMA `vfmadd231pd`: `2^-104` (`0x3970000000000000`). -/
theorem neg_strict_fma_contraction_unsound :
    let va := vbroadcastsd f64OnePlusEps
    let vb := vbroadcastsd f64OnePlusEps
    let vc := vbroadcastsd f64NegOnePlus2Eps
    (lowerMulAdd4 ieee754WitnessAlu .strict va vb vc).l0 = f64Zero ∧
    (vfmadd231pd ieee754WitnessAlu va vb vc).l0 = f64TwoPowNeg104 ∧
    lowerMulAdd4 ieee754WitnessAlu .strict va vb vc ≠
      vfmadd231pd ieee754WitnessAlu va vb vc := by
  decide

/-- Universal negative corollary: FMA contraction is NOT bit-exact with strict `mul+add`. -/
theorem neg_fma_contraction_not_bit_exact_forall :
    ¬ (∀ (alu : StrictFpAlu) (a b c : Vec4),
        lowerMulAdd4 alu .strict a b c = vfmadd231pd alu a b c) := by
  intro hall
  have h := hall ieee754WitnessAlu
    (vbroadcastsd f64OnePlusEps)
    (vbroadcastsd f64OnePlusEps)
    (vbroadcastsd f64NegOnePlus2Eps)
  exact neg_strict_fma_contraction_unsound.2.2 h

/-- NEGATIVE COUNTEREXAMPLE 3 (Forward Alias Overlap Breaks `vmovupd` Vectorization):
    With `m = [1, 2, 3, 4, 5]`, `src1 = 0`, `src2 = 0`, `dst = 1` (`0 < dst - src < 4`),
    `NoForwardOverlap4 0 1` is FALSE (`aliasGuardBytes 0 8 = false`), and 4-wide
    `vmovupd` + `vpaddq` diverges from 4 sequential scalar iterations:
    - Scalar loop carries writes forward: `[1, 2, 4, 8, 16]`
    - 4-wide `vmovupd` loads pre-write values: `[1, 2, 4, 6, 8]`. -/
theorem neg_forward_alias_vmovupd_unsound :
    let m : Mem := [1#64, 2#64, 3#64, 4#64, 5#64]
    aliasGuardBytes 0 8 = false ∧
    avx2BinopStep4 vpaddq m 0 0 1 = some [1#64, 2#64, 4#64, 6#64, 8#64] ∧
    scalarBinopLoop (· + ·) 4 m 0 0 1 = some [1#64, 2#64, 4#64, 8#64, 16#64] ∧
    avx2BinopStep4 vpaddq m 0 0 1 ≠ scalarBinopLoop (· + ·) 4 m 0 0 1 := by
  decide

/-- NEGATIVE COUNTEREXAMPLE 4 (Bypassing `@cryptosafe` Skip Violates DOIT & Trace Safety):
    Forcing AVX2 FP emission (`emitVectorizedOps .strict .mapF64Add`) on a DOIT-safe,
    zero-YMM scalar program `[.scalarMemOp, .scalarIntOp, .scalarMemOp]` introduces
    non-DOIT `vaddpd`, dirties YMM state, and breaks `traceOfProg` equivalence. -/
theorem neg_cryptosafe_forced_vec_violates_doit :
    let scalarProg : List Avx2Opcode := [.scalarMemOp, .scalarIntOp, .scalarMemOp]
    let forcedVec := emitVectorizedOps .strict .mapF64Add
    AllDoitSafe scalarProg ∧
    NoYmmDirty scalarProg ∧
    ¬ AllDoitSafe forcedVec ∧
    ¬ NoYmmDirty forcedVec ∧
    traceOfProg forcedVec ≠ traceOfProg scalarProg := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro op hop
    simp [List.mem_cons] at hop
    rcases hop with rfl | rfl | rfl <;> rfl
  · intro op hop
    simp [List.mem_cons] at hop
    rcases hop with rfl | rfl | rfl <;> rfl
  · intro hdoit
    have hbad : opIsDoitSafe .vaddpd = true := hdoit .vaddpd (by simp [emitVectorizedOps])
    cases hbad
  · intro hnoymm
    have hbad : opUsesYmm .vmovupdLoad = false := hnoymm .vmovupdLoad (by simp [emitVectorizedOps])
    cases hbad
  · decide

/-- NEGATIVE COUNTEREXAMPLE 5 (Lane-3 Out-of-Bounds Boundary):
    On a 3-word buffer (`len = 3`), scalar loads at lanes 0, 1, 2 all succeed,
    yet 256-bit `vmovupdLoad` and `vmovupdStore` trap fail-closed (`none`), proving
    the `base + 4 ≤ m.length` bounds precondition is strictly necessary. -/
theorem neg_oob_lane3_vmovupd_traps :
    let m : Mem := [10#64, 20#64, 30#64]
    memLoad m 0 = some 10#64 ∧
    memLoad m 1 = some 20#64 ∧
    memLoad m 2 = some 30#64 ∧
    vmovupdLoad m 0 = none ∧
    vmovupdStore m 0 vec4Zero = none := by
  decide

end ZedVerify.Avx2AutoVecStrictFpSound
