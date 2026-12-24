/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Block Inner-Loop Nest 4-Wide AVX2 f64 Vectorization Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Avx2InnerLoopNestSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Exact IEEE-754 Binary64 Bit-Pattern Model, 4-Wide `Ymm` & Strict Non-Contraction
      - `F64Bits`, `Ieee754Alu` (no algebraic laws assumed), `Lane`, `Ymm`
      - `vaddpd`, `vsubpd`, `vmulpd`, `vfmadd231pd`
      - `OptFlags` (`approx`, `cryptosafe`), `MulAddLowering`, `selectMulAddLowering`
      - `strict_mulAdd_lane_exact`, `no_fma_without_approx`, `no_fma_under_cryptosafe`

    Part 2 — Flat `f64` Word Memory Model, `vmovupd` Load/Store & Non-Aliasing Algebra
      - `Mem`, `memLoad`, `memStore`, `vmovupdLoad`, `vmovupdStore`
      - `memStore_length`, `memLoad_memStore_same`, `memLoad_memStore_ne`, `memStore_comm`
      - `vmovupdLoad_some_iff`, `vmovupdStore_some_iff`, `vmovupdStore_preserves_length`
      - `DisjointRange`, `NoCrossLaneAlias`, `NoBroadcastAlias`
      - `noCrossLaneAlias_ne`, `noBroadcastAlias_ne`

    Part 3 — Multi-Block Inner-Loop CFG Operational Semantics & 4-Wide AVX2 Lowering
      - `InnerOp` (`loadIdx`, `loadInv`, `loadConst`, `fadd`, `fsub`, `fmul`, `mulAdd`, `storeIdx`)
      - `Avx2Op` (`vmovupdLoad`, `vbroadcastsd`, `vbroadcastConst`, `vaddpd`, `vsubpd`, `vmulpd`,
        `vfmadd231pd`, `vmovupdStore`)
      - `BlockTerm` (`goto`, `branchInv`, `branchLane`, `exit`), `BasicBlock`, `InnerCfg`, `Avx2Cfg`
      - `lowerOp`, `lowerOps`, `lowerBlock`, `lowerCfg` (strict non-contraction: `mulAdd` lowers to
        `vmulpd` + `vaddpd` unless `approx && !cryptosafe`)
      - `execScalarOp_comm`, `execScalarOp_comm_ops` (cross-lane commutation preserving `Option.none`)
      - `execAvx2Ops_eq_four_scalar_runs` (flat block lockstep equivalence)
      - `resolveBlockPath` & `execInnerCfgAvx2_eq_four_scalar_runs` (multi-block CFG equivalence)

    Part 4 — Scalar Tail Remainder (`N = 4*q + r`), Decidable Eligibility Gate, `@cryptosafe` Skip
             & End-to-End Outer-Loop Nest Soundness
      - `execInnerLoopScalar`, `execInnerLoopAvx2Main`, `execInnerLoopVecWithTail`
      - `inner_loop_vec_with_tail_sound` (arbitrary trip count `N = 4*q + r` bit-exactness)
      - Decidable compiler pass gate `checkInnerEligible` + soundness proof
      - `vectorizeInner` with mandatory `@cryptosafe` skip (`cryptosafe_always_skips`,
        `cryptosafe_emits_no_avx2`, `strict_ieee_emits_no_fma`)
      - `LoopNest`, `execLoopNestScalar`, `execLoopNestOpt`
      - `avx2_inner_loop_nest_sound` & `avx2_inner_loop_nest_cryptosafe_sound` (MAIN THEOREMS)

    Part 5 — Concrete Executable IEEE-754 Binary64 RNE Evaluator & Fail-Closed Negative Controls
      - `neg_ctrl_fma_without_approx_diverges` (exact binary64 FMA vs strict `vmulpd+vaddpd` witness)
      - `neg_ctrl_shifted_alias_breaks_soundness` (RAW loop-carried dependence `dst = src + 1`)
      - `neg_ctrl_broadcast_alias_breaks_soundness` (store clobbering loop-invariant broadcast slot)
      - `neg_ctrl_missing_tail_breaks_soundness` (omitting `N % 4` scalar remainder on `N = 5`)
      - `neg_ctrl_divergent_branch_breaks_soundness` (lane-dependent branch inside multi-block loop)
      - `neg_ctrl_dropping_cryptosafe_emits_avx2` (omitting `@cryptosafe` skip emits AVX2 ops)
      - `neg_ctrl_oob_vmovupd_traps` (4-wide `vmovupd` traps on `len = 3` where scalar succeeds)
      - `neg_ctrl_reassoc_breaks_strict_ieee` (left-to-right addition order witness)

    Part 6 — Executable Kernel-Checked End-to-End Multi-Block Loop Nest Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Avx2InnerLoopNestSound.lean
-/

namespace ZedVerify.Avx2InnerLoopNestSound

/-! ============================================================================
    Part 1: Exact IEEE-754 Binary64 Bit Patterns, 4-Wide `Ymm` & Non-Contraction
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (sign, exponent, significand,
    including `-0.0`, subnormals, `±∞`, and quiet/signaling NaN payloads). -/
abbrev F64Bits := BitVec 64

/-- Abstract strict IEEE-754 binary64 ALU operating on exact 64-bit bit patterns.
    No algebraic laws (associativity, commutativity, distributivity, or FMA contraction)
    are assumed. -/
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

/-- Byte offset (`0, 8, 16, 24`) of a 64-bit `f64` lane inside a 256-bit AVX2 vector. -/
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
def Ymm.get (y : Ymm) : Lane → F64Bits
  | .l0 => y.v0
  | .l1 => y.v1
  | .l2 => y.v2
  | .l3 => y.v3

/-- Construct a `Ymm` register from a per-lane function. -/
def Ymm.ofFn (f : Lane → F64Bits) : Ymm :=
  ⟨f .l0, f .l1, f .l2, f .l3⟩

/-- Broadcast a single `F64Bits` value to all 4 lanes (`vbroadcastsd`). -/
def Ymm.broadcast (x : F64Bits) : Ymm :=
  ⟨x, x, x, x⟩

theorem ymm_ext {a b : Ymm} (h : ∀ k : Lane, a.get k = b.get k) : a = b := by
  cases a
  cases b
  have h0 := h .l0
  have h1 := h .l1
  have h2 := h .l2
  have h3 := h .l3
  simp [Ymm.get] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rfl

theorem ymm_get_ofFn (f : Lane → F64Bits) (k : Lane) : (Ymm.ofFn f).get k = f k := by
  cases k <;> rfl

theorem ymm_get_broadcast (x : F64Bits) (k : Lane) : (Ymm.broadcast x).get k = x := by
  cases k <;> rfl

/-- AVX2 `vaddpd`: lane-wise strict IEEE-754 binary64 addition. -/
def vaddpd (alu : Ieee754Alu) (a b : Ymm) : Ymm :=
  ⟨alu.fadd a.v0 b.v0, alu.fadd a.v1 b.v1, alu.fadd a.v2 b.v2, alu.fadd a.v3 b.v3⟩

/-- AVX2 `vsubpd`: lane-wise strict IEEE-754 binary64 subtraction. -/
def vsubpd (alu : Ieee754Alu) (a b : Ymm) : Ymm :=
  ⟨alu.fsub a.v0 b.v0, alu.fsub a.v1 b.v1, alu.fsub a.v2 b.v2, alu.fsub a.v3 b.v3⟩

/-- AVX2 `vmulpd`: lane-wise strict IEEE-754 binary64 multiplication. -/
def vmulpd (alu : Ieee754Alu) (a b : Ymm) : Ymm :=
  ⟨alu.fmul a.v0 b.v0, alu.fmul a.v1 b.v1, alu.fmul a.v2 b.v2, alu.fmul a.v3 b.v3⟩

/-- FMA3 `vfmadd231pd`: lane-wise fused multiply-add (permitted ONLY under `@approx`
    when `@cryptosafe` is false). -/
def vfmadd231pd (alu : Ieee754Alu) (a b c : Ymm) : Ymm :=
  ⟨alu.fma a.v0 b.v0 c.v0, alu.fma a.v1 b.v1 c.v1, alu.fma a.v2 b.v2 c.v2, alu.fma a.v3 b.v3 c.v3⟩

theorem vaddpd_get (alu : Ieee754Alu) (a b : Ymm) (k : Lane) :
    (vaddpd alu a b).get k = alu.fadd (a.get k) (b.get k) := by
  cases k <;> rfl

theorem vsubpd_get (alu : Ieee754Alu) (a b : Ymm) (k : Lane) :
    (vsubpd alu a b).get k = alu.fsub (a.get k) (b.get k) := by
  cases k <;> rfl

theorem vmulpd_get (alu : Ieee754Alu) (a b : Ymm) (k : Lane) :
    (vmulpd alu a b).get k = alu.fmul (a.get k) (b.get k) := by
  cases k <;> rfl

theorem vfmadd231pd_get (alu : Ieee754Alu) (a b c : Ymm) (k : Lane) :
    (vfmadd231pd alu a b c).get k = alu.fma (a.get k) (b.get k) (c.get k) := by
  cases k <;> rfl

/-- Strict non-contracted multiply-add (`vmulpd` followed by `vaddpd`) is bit-for-bit
    identical on every lane to scalar `mulsd` followed by `addsd` (two IEEE-754 roundings). -/
theorem strict_mulAdd_lane_exact (alu : Ieee754Alu) (a b c : Ymm) (k : Lane) :
    (vaddpd alu (vmulpd alu a b) c).get k = alu.fadd (alu.fmul (a.get k) (b.get k)) (c.get k) := by
  cases k <;> rfl

/-- Function/loop optimization annotations governing AVX2 vectorization and FMA contraction. -/
structure OptFlags where
  approx : Bool
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Lowering policy for `a * b + c` patterns. -/
inductive MulAddLowering where
  | strictMulThenAdd
  | approxFma
  deriving DecidableEq, Repr

/-- Select multiply-add lowering: FMA contraction is permitted ONLY when `@approx` is
    explicitly enabled AND `@cryptosafe` is false. -/
def selectMulAddLowering (flags : OptFlags) : MulAddLowering :=
  if flags.approx && !flags.cryptosafe then .approxFma else .strictMulThenAdd

theorem no_fma_without_approx (flags : OptFlags) (h : flags.approx = false) :
    selectMulAddLowering flags = .strictMulThenAdd := by
  simp [selectMulAddLowering, h]

theorem no_fma_under_cryptosafe (flags : OptFlags) (h : flags.cryptosafe = true) :
    selectMulAddLowering flags = .strictMulThenAdd := by
  simp [selectMulAddLowering, h]

/-! ============================================================================
    Part 2: Flat `f64` Word Memory Model, `vmovupd` Load/Store & Non-Aliasing
    ============================================================================ -/

/-- Flat contiguous 64-bit `f64` word memory. Modeling flat address space directly
    captures exact in-place reuse (`dstBase = srcBase`), shifted partial aliasing
    (`dstBase = srcBase + 1`), and disjoint buffers (`DisjointRange`). -/
abbrev Mem := List F64Bits

/-- Scalar `movsd` load at word address `addr`. Traps (`none`) if out of bounds. -/
def memLoad (m : Mem) (addr : Nat) : Option F64Bits :=
  m[addr]?

/-- Scalar `movsd` store at word address `addr`. Traps (`none`) if out of bounds. -/
def memStore (m : Mem) (addr : Nat) (v : F64Bits) : Option Mem :=
  if addr < m.length then
    some (m.set addr v)
  else
    none

theorem memLoad_none_iff (m : Mem) (addr : Nat) :
    memLoad m addr = none ↔ m.length ≤ addr := by
  unfold memLoad
  by_cases h : addr < m.length
  · simp [List.getElem?_eq_getElem h, Nat.not_le.mpr h]
  · simp [Nat.le_of_not_lt h]

theorem memLoad_isSome_iff (m : Mem) (addr : Nat) :
    (memLoad m addr).isSome = true ↔ addr < m.length := by
  unfold memLoad
  by_cases h : addr < m.length <;> simp [h]

theorem memStore_length {m m' : Mem} {addr : Nat} {v : F64Bits}
    (h : memStore m addr v = some m') : m'.length = m.length := by
  unfold memStore at h
  split at h
  · injection h with hEq
    subst hEq
    exact List.length_set
  · cases h

theorem memStore_some_iff (m : Mem) (addr : Nat) (v : F64Bits) :
    (∃ m', memStore m addr v = some m') ↔ addr < m.length := by
  unfold memStore
  by_cases h : addr < m.length
  · simp [h]
  · simp [h]

theorem memLoad_memStore_same {m m' : Mem} {addr : Nat} {v : F64Bits}
    (h : memStore m addr v = some m') : memLoad m' addr = some v := by
  unfold memStore at h
  split at h
  · rename_i hlt
    injection h with hEq
    subst hEq
    unfold memLoad
    rw [List.getElem?_set_self hlt]
  · cases h

theorem memLoad_memStore_ne {m m' : Mem} {addr1 addr2 : Nat} {v : F64Bits}
    (h : memStore m addr1 v = some m') (hne : addr2 ≠ addr1) :
    memLoad m' addr2 = memLoad m addr2 := by
  unfold memStore at h
  split at h
  · injection h with hEq
    subst hEq
    unfold memLoad
    exact List.getElem?_set_ne (Ne.symm hne)
  · cases h

theorem list_set_comm {α : Type} :
    ∀ (l : List α) (i j : Nat) (a b : α), i ≠ j →
      (l.set i a).set j b = (l.set j b).set i a
  | [], _, _, _, _, _ => rfl
  | _ :: xs, 0, 0, _, _, hne => absurd rfl hne
  | _ :: xs, 0, j + 1, a, b, _ => by simp [List.set]
  | _ :: xs, i + 1, 0, a, b, _ => by simp [List.set]
  | x :: xs, i + 1, j + 1, a, b, hne => by
      simp only [List.set]
      congr 1
      exact list_set_comm xs i j a b (fun h => hne (congrArg Nat.succ h))

theorem memStore_comm (m : Mem) (addr1 addr2 : Nat) (v1 v2 : F64Bits) (hne : addr1 ≠ addr2) :
    ((memStore m addr1 v1).bind fun m1 => memStore m1 addr2 v2) =
    ((memStore m addr2 v2).bind fun m2 => memStore m2 addr1 v1) := by
  unfold memStore
  by_cases h1 : addr1 < m.length <;> by_cases h2 : addr2 < m.length
  · simp [h1, h2, List.length_set, list_set_comm m addr1 addr2 v1 v2 hne]
  · simp [h1, h2, List.length_set]
  · simp [h1, h2, List.length_set]
  · simp [h1, h2]

/-- AVX2 `vmovupd` load of 4 consecutive `f64` words at `base, base+1, base+2, base+3`.
    Fails closed (`none`) if any lane is out of bounds. -/
def vmovupdLoad (m : Mem) (base : Nat) : Option Ymm :=
  match memLoad m base, memLoad m (base + 1), memLoad m (base + 2), memLoad m (base + 3) with
  | some x0, some x1, some x2, some x3 => some ⟨x0, x1, x2, x3⟩
  | _, _, _, _ => none

/-- AVX2 `vmovupd` store of 4 consecutive `f64` words at `base, base+1, base+2, base+3`.
    Fails closed (`none`) if any lane is out of bounds. -/
def vmovupdStore (m : Mem) (base : Nat) (y : Ymm) : Option Mem :=
  (memStore m base y.v0).bind fun m1 =>
  (memStore m1 (base + 1) y.v1).bind fun m2 =>
  (memStore m2 (base + 2) y.v2).bind fun m3 =>
  memStore m3 (base + 3) y.v3

theorem vmovupdLoad_some_iff (m : Mem) (base : Nat) :
    (∃ y, vmovupdLoad m base = some y) ↔ base + 4 ≤ m.length := by
  unfold vmovupdLoad memLoad
  constructor
  · rintro ⟨y, hy⟩
    by_cases h3 : base + 3 < m.length
    · omega
    · have hnone : m[base + 3]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h3)
      simp [hnone] at hy
  · intro hlen
    have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    refine ⟨⟨m[base], m[base + 1], m[base + 2], m[base + 3]⟩, ?_⟩
    simp [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3]

theorem vmovupdStore_preserves_length {m m' : Mem} {base : Nat} {y : Ymm}
    (h : vmovupdStore m base y = some m') : m'.length = m.length := by
  unfold vmovupdStore at h
  cases h0 : memStore m base y.v0 with
  | none => rw [h0] at h; cases h
  | some m1 =>
      rw [h0] at h; simp only [Option.bind_some] at h
      cases h1 : memStore m1 (base + 1) y.v1 with
      | none => rw [h1] at h; cases h
      | some m2 =>
          rw [h1] at h; simp only [Option.bind_some] at h
          cases h2 : memStore m2 (base + 2) y.v2 with
          | none => rw [h2] at h; cases h
          | some m3 =>
              rw [h2] at h; simp only [Option.bind_some] at h
              have l1 := memStore_length h0
              have l2 := memStore_length h1
              have l3 := memStore_length h2
              have l4 := memStore_length h
              omega

theorem vmovupdStore_some_iff (m : Mem) (base : Nat) (y : Ymm) :
    (∃ m', vmovupdStore m base y = some m') ↔ base + 4 ≤ m.length := by
  unfold vmovupdStore memStore
  by_cases hlen : base + 4 ≤ m.length
  · have h0 : base < m.length := by omega
    have h1 : base + 1 < m.length := by omega
    have h2 : base + 2 < m.length := by omega
    have h3 : base + 3 < m.length := by omega
    simp [h0, h1, h2, h3, List.length_set, hlen]
  · constructor
    · rintro ⟨m', hm'⟩
      by_cases h0 : base < m.length
      · simp only [h0, ↓reduceIte, Option.bind_some, List.length_set] at hm'
        by_cases h1 : base + 1 < m.length
        · simp only [h1, ↓reduceIte, Option.bind_some, List.length_set] at hm'
          by_cases h2 : base + 2 < m.length
          · simp only [h2, ↓reduceIte, Option.bind_some, List.length_set] at hm'
            have h3 : ¬ (base + 3 < m.length) := by omega
            simp [h3] at hm'
          · simp [h2] at hm'
        · simp [h1] at hm'
      · simp [h0] at hm'
    · intro h; exact absurd h hlen

/-- Two address intervals `[b1, b1 + n1)` and `[b2, b2 + n2)` are strictly disjoint. -/
def DisjointRange (b1 n1 b2 n2 : Nat) : Prop :=
  b1 + n1 ≤ b2 ∨ b2 + n2 ≤ b1

instance (b1 n1 b2 n2 : Nat) : Decidable (DisjointRange b1 n1 b2 n2) := by
  unfold DisjointRange
  infer_instance

/-- Non-aliasing precondition between indexed destination `dstBase` and indexed access
    `srcBase` over an inner loop of end bound `endIdx`: either exact in-place reuse
    (`dstBase = srcBase`) or strictly disjoint slices (`DisjointRange`).
    Crucially excludes shifted partial overlap (`0 < |dstBase - srcBase| < endIdx`). -/
def NoCrossLaneAlias (dstBase srcBase endIdx : Nat) : Prop :=
  dstBase = srcBase ∨ DisjointRange dstBase endIdx srcBase endIdx

instance (dstBase srcBase endIdx : Nat) : Decidable (NoCrossLaneAlias dstBase srcBase endIdx) := by
  unfold NoCrossLaneAlias
  infer_instance

/-- Non-aliasing precondition between indexed destination slice `[dstBase, dstBase + endIdx)`
    and a loop-invariant broadcast memory address `bcastAddr`. -/
def NoBroadcastAlias (dstBase endIdx bcastAddr : Nat) : Prop :=
  bcastAddr < dstBase ∨ dstBase + endIdx ≤ bcastAddr

instance (dstBase endIdx bcastAddr : Nat) : Decidable (NoBroadcastAlias dstBase endIdx bcastAddr) := by
  unfold NoBroadcastAlias
  infer_instance

/-- Under `NoCrossLaneAlias`, distinct lanes `k1 ≠ k2` within a 4-wide chunk never
    access the same address. -/
theorem noCrossLaneAlias_ne {dstBase srcBase endIdx baseIdx k1 k2 : Nat}
    (hAlias : NoCrossLaneAlias dstBase srcBase endIdx)
    (hBound : baseIdx + 4 ≤ endIdx)
    (hk1 : k1 < 4) (hk2 : k2 < 4) (hne : k1 ≠ k2) :
    dstBase + (baseIdx + k1) ≠ srcBase + (baseIdx + k2) := by
  rcases hAlias with rfl | hDisj
  · omega
  · rcases hDisj with h1 | h2 <;> omega

/-- Under `NoBroadcastAlias`, no lane `k < 4` within a 4-wide chunk writes to the
    loop-invariant broadcast slot `bcastAddr`. -/
theorem noBroadcastAlias_ne {dstBase endIdx bcastAddr baseIdx k : Nat}
    (hAlias : NoBroadcastAlias dstBase endIdx bcastAddr)
    (hBound : baseIdx + 4 ≤ endIdx)
    (hk : k < 4) :
    dstBase + (baseIdx + k) ≠ bcastAddr := by
  rcases hAlias with h1 | h2 <;> omega

/-! ============================================================================
    Part 3: Multi-Block Inner-Loop CFG Operational Semantics & AVX2 Lowering
    ============================================================================ -/

/-- FP register identifier. -/
abbrev RegId := Nat

/-- Scalar FP register file (`xmm` scalar lanes). -/
abbrev ScalarRegs := RegId → F64Bits

/-- 4-wide AVX2 FP register file (`ymm` 256-bit vectors). -/
abbrev VecRegs := RegId → Ymm

/-- Pointwise register update. -/
def regSet {α : Type} (r : RegId → α) (id : RegId) (v : α) : RegId → α :=
  fun x => if x = id then v else r x

/-- Project lane `k` from a 4-wide `VecRegs` into a `ScalarRegs`. -/
def projectLane (vr : VecRegs) (k : Lane) : ScalarRegs :=
  fun id => (vr id).get k

/-- Pack four `ScalarRegs` into a single 4-wide `VecRegs`. -/
def packLanes (r0 r1 r2 r3 : ScalarRegs) : VecRegs :=
  fun id => ⟨r0 id, r1 id, r2 id, r3 id⟩

theorem projectLane_packLanes (r0 r1 r2 r3 : ScalarRegs) :
    projectLane (packLanes r0 r1 r2 r3) .l0 = r0 ∧
    projectLane (packLanes r0 r1 r2 r3) .l1 = r1 ∧
    projectLane (packLanes r0 r1 r2 r3) .l2 = r2 ∧
    projectLane (packLanes r0 r1 r2 r3) .l3 = r3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem packLanes_projectLane (vr : VecRegs) :
    packLanes (projectLane vr .l0) (projectLane vr .l1)
              (projectLane vr .l2) (projectLane vr .l3) = vr := by
  funext id
  apply ymm_ext
  intro k
  cases k <;> rfl

theorem projectLane_regSet (vr : VecRegs) (id : RegId) (y : Ymm) (k : Lane) :
    projectLane (regSet vr id y) k = regSet (projectLane vr k) id (y.get k) := by
  funext x
  unfold projectLane regSet
  by_cases hx : x = id <;> simp [hx]

/-- Inner-loop scalar IR operations (indexed by inner loop variable `idx`).
    `mulAdd dst tmp a b c` computes `tmp := a * b; dst := tmp + c` with two
    separate IEEE-754 roundings in scalar semantics. -/
inductive InnerOp where
  | loadIdx (dst : RegId) (base : Nat)
  | loadInv (dst : RegId) (addr : Nat)
  | loadConst (dst : RegId) (bits : F64Bits)
  | fadd (dst src1 src2 : RegId)
  | fsub (dst src1 src2 : RegId)
  | fmul (dst src1 src2 : RegId)
  | mulAdd (dst tmp a b c : RegId)
  | storeIdx (base : Nat) (src : RegId)
  deriving DecidableEq, Repr

/-- Lowered 4-wide AVX2 machine operations. -/
inductive Avx2Op where
  | vmovupdLoad (dst : RegId) (base : Nat)
  | vbroadcastsd (dst : RegId) (addr : Nat)
  | vbroadcastConst (dst : RegId) (bits : F64Bits)
  | vaddpd (dst src1 src2 : RegId)
  | vsubpd (dst src1 src2 : RegId)
  | vmulpd (dst src1 src2 : RegId)
  | vfmadd231pd (dst a b c : RegId)
  | vmovupdStore (base : Nat) (src : RegId)
  deriving DecidableEq, Repr

/-- Check whether an `Avx2Op` is an FMA instruction (`vfmadd231pd`). -/
def Avx2Op.isFma : Avx2Op → Bool
  | .vfmadd231pd _ _ _ _ => true
  | _ => false

/-- Lower one scalar `InnerOp` to 4-wide `Avx2Op` instructions under `OptFlags`.
    Under strict IEEE (`approx = false`) or `@cryptosafe`, `mulAdd` lowers strictly
    to `vmulpd` followed by `vaddpd` (ZERO FMA contraction). -/
def lowerOp (flags : OptFlags) : InnerOp → List Avx2Op
  | .loadIdx dst base => [.vmovupdLoad dst base]
  | .loadInv dst addr => [.vbroadcastsd dst addr]
  | .loadConst dst bits => [.vbroadcastConst dst bits]
  | .fadd dst s1 s2 => [.vaddpd dst s1 s2]
  | .fsub dst s1 s2 => [.vsubpd dst s1 s2]
  | .fmul dst s1 s2 => [.vmulpd dst s1 s2]
  | .mulAdd dst tmp a b c =>
      match selectMulAddLowering flags with
      | .approxFma => [.vfmadd231pd dst a b c]
      | .strictMulThenAdd => [.vmulpd tmp a b, .vaddpd dst tmp c]
  | .storeIdx base src => [.vmovupdStore base src]

/-- Lower a list of scalar inner-loop operations to 4-wide AVX2 operations. -/
def lowerOps (flags : OptFlags) (ops : List InnerOp) : List Avx2Op :=
  ops.flatMap (lowerOp flags)

theorem lowerOp_no_fma_of_strict (flags : OptFlags) (hStrict : flags.approx = false)
    (op : InnerOp) : ∀ aop ∈ lowerOp flags op, aop.isFma = false := by
  cases op with
  | mulAdd dst tmp a b c =>
      simp [lowerOp, selectMulAddLowering, hStrict, Avx2Op.isFma]
  | _ =>
      simp [lowerOp, Avx2Op.isFma]

theorem lowerOps_no_fma_of_strict (flags : OptFlags) (hStrict : flags.approx = false)
    (ops : List InnerOp) : ∀ aop ∈ lowerOps flags ops, aop.isFma = false := by
  intro aop hMem
  simp only [lowerOps, List.mem_flatMap] at hMem
  rcases hMem with ⟨op, _, hIn⟩
  exact lowerOp_no_fma_of_strict flags hStrict op aop hIn

/-- Execute a single scalar `InnerOp` at inner index `idx`. -/
def execScalarOp (alu : Ieee754Alu) (op : InnerOp) (idx : Nat)
    (r : ScalarRegs) (m : Mem) : Option (ScalarRegs × Mem) :=
  match op with
  | .loadIdx dst base =>
      (memLoad m (base + idx)).map fun v => (regSet r dst v, m)
  | .loadInv dst addr =>
      (memLoad m addr).map fun v => (regSet r dst v, m)
  | .loadConst dst bits =>
      some (regSet r dst bits, m)
  | .fadd dst s1 s2 =>
      some (regSet r dst (alu.fadd (r s1) (r s2)), m)
  | .fsub dst s1 s2 =>
      some (regSet r dst (alu.fsub (r s1) (r s2)), m)
  | .fmul dst s1 s2 =>
      some (regSet r dst (alu.fmul (r s1) (r s2)), m)
  | .mulAdd dst tmp a b c =>
      let r1 := regSet r tmp (alu.fmul (r a) (r b))
      some (regSet r1 dst (alu.fadd (r1 tmp) (r1 c)), m)
  | .storeIdx base src =>
      (memStore m (base + idx) (r src)).map fun m' => (r, m')

/-- Execute a list of scalar `InnerOp`s at inner index `idx`. -/
def execScalarOps (alu : Ieee754Alu) :
    List InnerOp → Nat → ScalarRegs → Mem → Option (ScalarRegs × Mem)
  | [], _, r, m => some (r, m)
  | op :: rest, idx, r, m =>
      (execScalarOp alu op idx r m).bind fun (r', m') =>
        execScalarOps alu rest idx r' m'

/-- Execute a single 4-wide `Avx2Op` at chunk base index `baseIdx`. -/
def execAvx2Op (alu : Ieee754Alu) (op : Avx2Op) (baseIdx : Nat)
    (vr : VecRegs) (m : Mem) : Option (VecRegs × Mem) :=
  match op with
  | .vmovupdLoad dst base =>
      (vmovupdLoad m (base + baseIdx)).map fun y => (regSet vr dst y, m)
  | .vbroadcastsd dst addr =>
      (memLoad m addr).map fun v => (regSet vr dst (Ymm.broadcast v), m)
  | .vbroadcastConst dst bits =>
      some (regSet vr dst (Ymm.broadcast bits), m)
  | .vaddpd dst s1 s2 =>
      some (regSet vr dst (vaddpd alu (vr s1) (vr s2)), m)
  | .vsubpd dst s1 s2 =>
      some (regSet vr dst (vsubpd alu (vr s1) (vr s2)), m)
  | .vmulpd dst s1 s2 =>
      some (regSet vr dst (vmulpd alu (vr s1) (vr s2)), m)
  | .vfmadd231pd dst a b c =>
      some (regSet vr dst (vfmadd231pd alu (vr a) (vr b) (vr c)), m)
  | .vmovupdStore base src =>
      (vmovupdStore m (base + baseIdx) (vr src)).map fun m' => (vr, m')

/-- Execute a list of 4-wide `Avx2Op`s at chunk base index `baseIdx`. -/
def execAvx2Ops (alu : Ieee754Alu) :
    List Avx2Op → Nat → VecRegs → Mem → Option (VecRegs × Mem)
  | [], _, vr, m => some (vr, m)
  | op :: rest, baseIdx, vr, m =>
      (execAvx2Op alu op baseIdx vr m).bind fun (vr', m') =>
        execAvx2Ops alu rest baseIdx vr' m'

theorem execAvx2Ops_append (alu : Ieee754Alu) (xs ys : List Avx2Op) (baseIdx : Nat)
    (vr : VecRegs) (m : Mem) :
    execAvx2Ops alu (xs ++ ys) baseIdx vr m =
    (execAvx2Ops alu xs baseIdx vr m).bind (fun (vr', m') => execAvx2Ops alu ys baseIdx vr' m') := by
  induction xs generalizing vr m with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execAvx2Ops, Option.bind_assoc]
      cases execAvx2Op alu x baseIdx vr m with
      | none => rfl
      | some p => exact ih p.1 p.2

theorem execScalarOps_append (alu : Ieee754Alu) (xs ys : List InnerOp) (idx : Nat)
    (r : ScalarRegs) (m : Mem) :
    execScalarOps alu (xs ++ ys) idx r m =
    (execScalarOps alu xs idx r m).bind (fun (r', m') => execScalarOps alu ys idx r' m') := by
  induction xs generalizing r m with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execScalarOps, Option.bind_assoc]
      cases execScalarOp alu x idx r m with
      | none => rfl
      | some p => exact ih p.1 p.2

theorem execScalarOp_preserves_length {alu : Ieee754Alu} {op : InnerOp} {idx : Nat}
    {r r' : ScalarRegs} {m m' : Mem}
    (h : execScalarOp alu op idx r m = some (r', m')) : m'.length = m.length := by
  cases op with
  | loadIdx dst base =>
      simp only [execScalarOp, Option.map_eq_some_iff] at h
      rcases h with ⟨_, _, hEq⟩
      injection hEq with _ hm; exact congrArg List.length hm.symm
  | loadInv dst addr =>
      simp only [execScalarOp, Option.map_eq_some_iff] at h
      rcases h with ⟨_, _, hEq⟩
      injection hEq with _ hm; exact congrArg List.length hm.symm
  | loadConst _ _ | fadd _ _ _ | fsub _ _ _ | fmul _ _ _ | mulAdd _ _ _ _ _ =>
      simp only [execScalarOp] at h
      injection h with hEq; injection hEq with _ hm; exact congrArg List.length hm.symm
  | storeIdx base src =>
      simp only [execScalarOp, Option.map_eq_some_iff] at h
      rcases h with ⟨m1, hm1, hEq⟩
      injection hEq with _ hm; subst hm
      exact memStore_length hm1

/-- Pairwise non-aliasing relation between two `InnerOp`s executed on distinct lanes
    within a 4-wide chunk up to `endIdx`. -/
def OpsNonAliasing (op1 op2 : InnerOp) (endIdx : Nat) : Prop :=
  match op1, op2 with
  | .storeIdx b1 _, .loadIdx _ b2 => NoCrossLaneAlias b1 b2 endIdx
  | .storeIdx b1 _, .loadInv _ addr => NoBroadcastAlias b1 endIdx addr
  | .storeIdx b1 _, .storeIdx b2 _ => NoCrossLaneAlias b1 b2 endIdx
  | .loadIdx _ b2, .storeIdx b1 _ => NoCrossLaneAlias b1 b2 endIdx
  | .loadInv _ addr, .storeIdx b1 _ => NoBroadcastAlias b1 endIdx addr
  | _, _ => True

instance (op1 op2 : InnerOp) (endIdx : Nat) : Decidable (OpsNonAliasing op1 op2 endIdx) := by
  cases op1 <;> cases op2 <;> unfold OpsNonAliasing <;> infer_instance

theorem opsNonAliasing_symm {op1 op2 : InnerOp} {endIdx : Nat}
    (h : OpsNonAliasing op1 op2 endIdx) : OpsNonAliasing op2 op1 endIdx := by
  cases op1 <;> cases op2 <;> simp only [OpsNonAliasing] at h ⊢
  all_goals try exact h
  -- storeIdx / storeIdx symmetry
  rcases h with rfl | hDisj
  · exact Or.inl rfl
  · exact Or.inr (Or.symm hDisj)

/-- Helper: when `op1` (at `baseIdx + k1`) and `op2` (at `baseIdx + k2`, `k1 ≠ k2`)
    are pairwise non-aliasing, executing `op1` on register file `r1` and `op2` on
    separate register file `r2` commutes identically (including failure `none`). -/
theorem execScalarOp_comm (alu : Ieee754Alu) (op1 op2 : InnerOp)
    (endIdx baseIdx k1 k2 : Nat) (r1 r2 : ScalarRegs) (m : Mem)
    (hAlias : OpsNonAliasing op1 op2 endIdx)
    (hBound : baseIdx + 4 ≤ endIdx)
    (hk1 : k1 < 4) (hk2 : k2 < 4) (hne : k1 ≠ k2) :
    ((execScalarOp alu op1 (baseIdx + k1) r1 m).bind fun (r1', m1) =>
      (execScalarOp alu op2 (baseIdx + k2) r2 m1).map fun (r2', m2) => (r1', r2', m2)) =
    ((execScalarOp alu op2 (baseIdx + k2) r2 m).bind fun (r2', m1) =>
      (execScalarOp alu op1 (baseIdx + k1) r1 m1).map fun (r1', m2) => (r1', r2', m2)) := by
  cases op1 with
  | loadIdx d1 b1 =>
      cases op2 with
      | storeIdx b2 s2 =>
          simp only [OpsNonAliasing] at hAlias
          have haddr : b2 + (baseIdx + k2) ≠ b1 + (baseIdx + k1) :=
            noCrossLaneAlias_ne hAlias hBound hk2 hk1 (Ne.symm hne)
          simp only [execScalarOp]
          cases hStore : memStore m (b2 + (baseIdx + k2)) (r2 s2) with
          | none =>
              cases hLoad : memLoad m (b1 + (baseIdx + k1)) with
              | none => rfl
              | some v1 => simp [hStore]
          | some m1 =>
              have hLoadEq : memLoad m1 (b1 + (baseIdx + k1)) = memLoad m (b1 + (baseIdx + k1)) :=
                memLoad_memStore_ne hStore (Ne.symm haddr)
              cases hLoad : memLoad m (b1 + (baseIdx + k1)) with
              | none => simp [hLoadEq, hLoad]
              | some v1 => simp [hLoadEq, hLoad, hStore]
      | loadIdx d2 b2 =>
          simp only [execScalarOp]
          cases h1 : memLoad m (b1 + (baseIdx + k1)) <;>
            cases h2 : memLoad m (b2 + (baseIdx + k2)) <;> simp [h1, h2]
      | loadInv d2 a2 =>
          simp only [execScalarOp]
          cases h1 : memLoad m (b1 + (baseIdx + k1)) <;>
            cases h2 : memLoad m a2 <;> simp [h1, h2]
      | loadConst _ _ | fadd _ _ _ | fsub _ _ _ | fmul _ _ _ | mulAdd _ _ _ _ _ =>
          simp only [execScalarOp]
          cases h1 : memLoad m (b1 + (baseIdx + k1)) <;> simp [h1]
  | loadInv d1 a1 =>
      cases op2 with
      | storeIdx b2 s2 =>
          simp only [OpsNonAliasing] at hAlias
          have haddr : b2 + (baseIdx + k2) ≠ a1 :=
            noBroadcastAlias_ne hAlias hBound hk2
          simp only [execScalarOp]
          cases hStore : memStore m (b2 + (baseIdx + k2)) (r2 s2) with
          | none =>
              cases memLoad m a1 <;> simp [hStore]
          | some m1 =>
              have hLoadEq : memLoad m1 a1 = memLoad m a1 :=
                memLoad_memStore_ne hStore (Ne.symm haddr)
              cases hLoad : memLoad m a1 with
              | none => simp [hLoadEq, hLoad]
              | some v1 => simp [hLoadEq, hLoad, hStore]
      | loadIdx d2 b2 =>
          simp only [execScalarOp]
          cases h1 : memLoad m a1 <;> cases h2 : memLoad m (b2 + (baseIdx + k2)) <;> simp [h1, h2]
      | loadInv d2 a2 =>
          simp only [execScalarOp]
          cases h1 : memLoad m a1 <;> cases h2 : memLoad m a2 <;> simp [h1, h2]
      | loadConst _ _ | fadd _ _ _ | fsub _ _ _ | fmul _ _ _ | mulAdd _ _ _ _ _ =>
          simp only [execScalarOp]
          cases h1 : memLoad m a1 <;> simp [h1]
  | storeIdx b1 s1 =>
      cases op2 with
      | loadIdx d2 b2 =>
          simp only [OpsNonAliasing] at hAlias
          have haddr : b1 + (baseIdx + k1) ≠ b2 + (baseIdx + k2) :=
            noCrossLaneAlias_ne hAlias hBound hk1 hk2 hne
          simp only [execScalarOp]
          cases hStore : memStore m (b1 + (baseIdx + k1)) (r1 s1) with
          | none =>
              cases memLoad m (b2 + (baseIdx + k2)) <;> simp [hStore]
          | some m1 =>
              have hLoadEq : memLoad m1 (b2 + (baseIdx + k2)) = memLoad m (b2 + (baseIdx + k2)) :=
                memLoad_memStore_ne hStore (Ne.symm haddr)
              cases hLoad : memLoad m (b2 + (baseIdx + k2)) with
              | none => simp [hLoadEq, hLoad]
              | some v2 => simp [hLoadEq, hLoad, hStore]
      | loadInv d2 a2 =>
          simp only [OpsNonAliasing] at hAlias
          have haddr : b1 + (baseIdx + k1) ≠ a2 :=
            noBroadcastAlias_ne hAlias hBound hk1
          simp only [execScalarOp]
          cases hStore : memStore m (b1 + (baseIdx + k1)) (r1 s1) with
          | none =>
              cases memLoad m a2 <;> simp [hStore]
          | some m1 =>
              have hLoadEq : memLoad m1 a2 = memLoad m a2 :=
                memLoad_memStore_ne hStore (Ne.symm haddr)
              cases hLoad : memLoad m a2 with
              | none => simp [hLoadEq, hLoad]
              | some v2 => simp [hLoadEq, hLoad, hStore]
      | storeIdx b2 s2 =>
          simp only [OpsNonAliasing] at hAlias
          have haddr : b1 + (baseIdx + k1) ≠ b2 + (baseIdx + k2) :=
            noCrossLaneAlias_ne hAlias hBound hk1 hk2 hne
          simp only [execScalarOp]
          have hcomm := memStore_comm m (b1 + (baseIdx + k1)) (b2 + (baseIdx + k2))
            (r1 s1) (r2 s2) haddr
          cases hs1 : memStore m (b1 + (baseIdx + k1)) (r1 s1) with
          | none =>
              rw [hs1] at hcomm
              cases hs2 : memStore m (b2 + (baseIdx + k2)) (r2 s2) with
              | none => rfl
              | some m2 =>
                  rw [hs2] at hcomm
                  simp only [Option.bind_none, Option.bind_some] at hcomm
                  simp [hcomm.symm]
          | some m1 =>
              rw [hs1] at hcomm
              cases hs2 : memStore m (b2 + (baseIdx + k2)) (r2 s2) with
              | none =>
                  rw [hs2] at hcomm
                  simp only [Option.bind_none, Option.bind_some] at hcomm
                  simp [hcomm]
              | some m2 =>
                  rw [hs2] at hcomm
                  simp only [Option.bind_some] at hcomm
                  simp only [Option.map_some, Option.bind_some, hcomm]
                  cases memStore m2 (b1 + (baseIdx + k1)) (r1 s1) <;> rfl
      | loadConst _ _ | fadd _ _ _ | fsub _ _ _ | fmul _ _ _ | mulAdd _ _ _ _ _ =>
          simp only [execScalarOp]
          cases h1 : memStore m (b1 + (baseIdx + k1)) (r1 s1) <;> simp [h1]
  | loadConst _ _ | fadd _ _ _ | fsub _ _ _ | fmul _ _ _ | mulAdd _ _ _ _ _ =>
      cases op2 with
      | loadIdx d2 b2 =>
          simp only [execScalarOp]; cases h2 : memLoad m (b2 + (baseIdx + k2)) <;> simp [h2]
      | loadInv d2 a2 =>
          simp only [execScalarOp]; cases h2 : memLoad m a2 <;> simp [h2]
      | storeIdx b2 s2 =>
          simp only [execScalarOp]; cases h2 : memStore m (b2 + (baseIdx + k2)) (r2 s2) <;> simp [h2]
      | loadConst _ _ | fadd _ _ _ | fsub _ _ _ | fmul _ _ _ | mulAdd _ _ _ _ _ =>
          rfl

/-- Commute a single scalar op on lane `k1` past an entire instruction sequence `ops`
    on a distinct lane `k2` (`k1 ≠ k2`). -/
theorem execScalarOp_comm_ops (alu : Ieee754Alu) (op1 : InnerOp) (ops2 : List InnerOp)
    (endIdx baseIdx k1 k2 : Nat) (r1 r2 : ScalarRegs) (m : Mem)
    (hAlias : ∀ op2 ∈ ops2, OpsNonAliasing op1 op2 endIdx)
    (hBound : baseIdx + 4 ≤ endIdx)
    (hk1 : k1 < 4) (hk2 : k2 < 4) (hne : k1 ≠ k2) :
    ((execScalarOp alu op1 (baseIdx + k1) r1 m).bind fun (r1', m1) =>
      (execScalarOps alu ops2 (baseIdx + k2) r2 m1).map fun (r2', m2) => (r1', r2', m2)) =
    ((execScalarOps alu ops2 (baseIdx + k2) r2 m).bind fun (r2', m1) =>
      (execScalarOp alu op1 (baseIdx + k1) r1 m1).map fun (r1', m2) => (r1', r2', m2)) := by
  induction ops2 generalizing r2 m with
  | nil =>
      simp only [execScalarOps, Option.bind_some]
      cases execScalarOp alu op1 (baseIdx + k1) r1 m <;> rfl
  | cons op2 rest ih =>
      have h12 : OpsNonAliasing op1 op2 endIdx := hAlias op2 (List.mem_cons_self ..)
      have hRest : ∀ x ∈ rest, OpsNonAliasing op1 x endIdx :=
        fun x hx => hAlias x (List.mem_cons_of_mem op2 hx)
      have hStep := execScalarOp_comm alu op1 op2 endIdx baseIdx k1 k2 r1 r2 m h12 hBound hk1 hk2 hne
      simp only [execScalarOps]
      calc
        ((execScalarOp alu op1 (baseIdx + k1) r1 m).bind fun (r1', m1) =>
          ((execScalarOp alu op2 (baseIdx + k2) r2 m1).bind fun (r2a, m2) =>
            execScalarOps alu rest (baseIdx + k2) r2a m2).map fun (r2', m3) => (r1', r2', m3))
          = (((execScalarOp alu op1 (baseIdx + k1) r1 m).bind fun (r1', m1) =>
              (execScalarOp alu op2 (baseIdx + k2) r2 m1).map fun (r2a, m2) => (r1', r2a, m2)).bind
              fun (r1', r2a, m2) =>
                (execScalarOps alu rest (baseIdx + k2) r2a m2).map fun (r2', m3) => (r1', r2', m3)) := by
              cases execScalarOp alu op1 (baseIdx + k1) r1 m with
              | none => rfl
              | some p1 =>
                  simp only [Option.bind_some]
                  cases execScalarOp alu op2 (baseIdx + k2) r2 p1.2 <;> rfl
        _ = (((execScalarOp alu op2 (baseIdx + k2) r2 m).bind fun (r2a, m1) =>
              (execScalarOp alu op1 (baseIdx + k1) r1 m1).map fun (r1', m2) => (r1', r2a, m2)).bind
              fun (r1', r2a, m2) =>
                (execScalarOps alu rest (baseIdx + k2) r2a m2).map fun (r2', m3) => (r1', r2', m3)) := by
              rw [hStep]
        _ = ((execScalarOp alu op2 (baseIdx + k2) r2 m).bind fun (r2a, m1) =>
              ((execScalarOp alu op1 (baseIdx + k1) r1 m1).bind fun (r1', m2) =>
                (execScalarOps alu rest (baseIdx + k2) r2a m2).map fun (r2', m3) => (r1', r2', m3))) := by
              cases execScalarOp alu op2 (baseIdx + k2) r2 m with
              | none => rfl
              | some p2 =>
                  simp only [Option.bind_some]
                  cases execScalarOp alu op1 (baseIdx + k1) r1 p2.2 <;> rfl
        _ = ((execScalarOp alu op2 (baseIdx + k2) r2 m).bind fun (r2a, m1) =>
              ((execScalarOps alu rest (baseIdx + k2) r2a m1).bind fun (r2', m2) =>
                (execScalarOp alu op1 (baseIdx + k1) r1 m2).map fun (r1', m3) => (r1', r2', m3))) := by
              cases execScalarOp alu op2 (baseIdx + k2) r2 m with
              | none => rfl
              | some p2 =>
                  simp only [Option.bind_some]
                  exact ih p2.1 p2.2 hRest
        _ = (((execScalarOp alu op2 (baseIdx + k2) r2 m).bind fun (r2a, m1) =>
              execScalarOps alu rest (baseIdx + k2) r2a m1).bind fun (r2', m2) =>
                (execScalarOp alu op1 (baseIdx + k1) r1 m2).map fun (r1', m3) => (r1', r2', m3)) := by
              cases execScalarOp alu op2 (baseIdx + k2) r2 m <;> rfl

/-- Run a single scalar op sequentially across all 4 lanes `0, 1, 2, 3`. -/
def execFourScalarOp (alu : Ieee754Alu) (op : InnerOp) (baseIdx : Nat)
    (vr : VecRegs) (m : Mem) : Option (VecRegs × Mem) :=
  (execScalarOp alu op (baseIdx + 0) (projectLane vr .l0) m).bind fun (r0, m0) =>
  (execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1, m1) =>
  (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2, m2) =>
  (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).map fun (r3, m3) =>
    (packLanes r0 r1 r2 r3, m3)

/-- Run a full list of scalar ops sequentially across all 4 lanes `0, 1, 2, 3`
    (all of `ops` for lane 0, then all of `ops` for lane 1, lane 2, lane 3). -/
def execFourScalarRuns (alu : Ieee754Alu) (ops : List InnerOp) (baseIdx : Nat)
    (vr : VecRegs) (m : Mem) : Option (VecRegs × Mem) :=
  (execScalarOps alu ops (baseIdx + 0) (projectLane vr .l0) m).bind fun (r0, m0) =>
  (execScalarOps alu ops (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1, m1) =>
  (execScalarOps alu ops (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2, m2) =>
  (execScalarOps alu ops (baseIdx + 3) (projectLane vr .l3) m2).map fun (r3, m3) =>
    (packLanes r0 r1 r2 r3, m3)

/-- Single-instruction lockstep equivalence: lowering one `InnerOp` under strict IEEE
    (`approx = false`) and executing it in 4-wide AVX2 mode is bit-for-bit identical
    to executing that scalar op on lanes `0, 1, 2, 3`. -/
theorem execAvx2LowerOp_eq_four_scalar_op (alu : Ieee754Alu) (flags : OptFlags)
    (op : InnerOp) (baseIdx : Nat) (vr : VecRegs) (m : Mem)
    (hStrict : flags.approx = false) :
    execAvx2Ops alu (lowerOp flags op) baseIdx vr m =
    execFourScalarOp alu op baseIdx vr m := by
  cases op with
  | loadIdx dst base =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp, vmovupdLoad]
      have h0 : base + (baseIdx + 0) = base + baseIdx := by omega
      have h1 : base + (baseIdx + 1) = base + baseIdx + 1 := by omega
      have h2 : base + (baseIdx + 2) = base + baseIdx + 2 := by omega
      have h3 : base + (baseIdx + 3) = base + baseIdx + 3 := by omega
      rw [h0, h1, h2, h3]
      cases hm0 : memLoad m (base + baseIdx) with
      | none => rfl
      | some x0 =>
          simp only [Option.map_some, Option.bind_some]
          cases hm1 : memLoad m (base + baseIdx + 1) with
          | none => simp
          | some x1 =>
              simp only [Option.map_some, Option.bind_some]
              cases hm2 : memLoad m (base + baseIdx + 2) with
              | none => simp
              | some x2 =>
                  simp only [Option.map_some, Option.bind_some]
                  cases hm3 : memLoad m (base + baseIdx + 3) with
                  | none => simp
                  | some x3 =>
                      simp only [Option.map_some, Option.bind_some]
                      congr 1
                      congr 1
                      funext id
                      apply ymm_ext
                      intro k
                      unfold packLanes projectLane regSet
                      by_cases hid : id = dst <;> cases k <;> simp [hid, Ymm.get]
  | loadInv dst addr =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp]
      cases hm : memLoad m addr with
      | none => rfl
      | some v =>
          simp only [Option.map_some, Option.bind_some, hm]
          congr 1
          congr 1
          funext id
          apply ymm_ext
          intro k
          unfold packLanes projectLane regSet Ymm.broadcast
          by_cases hid : id = dst <;> cases k <;> simp [hid, Ymm.get]
  | loadConst dst bits =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp,
                 Option.bind_some, Option.map_some]
      congr 1
      congr 1
      funext id
      apply ymm_ext
      intro k
      unfold packLanes projectLane regSet Ymm.broadcast
      by_cases hid : id = dst <;> cases k <;> simp [hid, Ymm.get]
  | fadd dst s1 s2 =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp,
                 Option.bind_some, Option.map_some]
      congr 1
      congr 1
      funext id
      apply ymm_ext
      intro k
      unfold packLanes projectLane regSet vaddpd
      by_cases hid : id = dst <;> cases k <;> simp [hid, Ymm.get]
  | fsub dst s1 s2 =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp,
                 Option.bind_some, Option.map_some]
      congr 1
      congr 1
      funext id
      apply ymm_ext
      intro k
      unfold packLanes projectLane regSet vsubpd
      by_cases hid : id = dst <;> cases k <;> simp [hid, Ymm.get]
  | fmul dst s1 s2 =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp,
                 Option.bind_some, Option.map_some]
      congr 1
      congr 1
      funext id
      apply ymm_ext
      intro k
      unfold packLanes projectLane regSet vmulpd
      by_cases hid : id = dst <;> cases k <;> simp [hid, Ymm.get]
  | mulAdd dst tmp a b c =>
      simp only [lowerOp, selectMulAddLowering, hStrict, Bool.false_and, Bool.false_eq_true,
                 ↓reduceIte, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp,
                 Option.bind_some, Option.map_some]
      congr 1
      congr 1
      funext id
      apply ymm_ext
      intro k
      unfold packLanes projectLane regSet vaddpd vmulpd
      by_cases hd : id = dst
      · subst hd
        by_cases hct : c = tmp <;> cases k <;> simp [hct, Ymm.get]
      · by_cases ht : id = tmp
        · subst ht; cases k <;> simp [hd, Ymm.get]
        · cases k <;> simp [hd, ht, Ymm.get]
  | storeIdx base src =>
      simp only [lowerOp, execAvx2Ops, execAvx2Op, execFourScalarOp, execScalarOp, vmovupdStore]
      have h0 : base + (baseIdx + 0) = base + baseIdx := by omega
      have h1 : base + (baseIdx + 1) = base + baseIdx + 1 := by omega
      have h2 : base + (baseIdx + 2) = base + baseIdx + 2 := by omega
      have h3 : base + (baseIdx + 3) = base + baseIdx + 3 := by omega
      rw [h0, h1, h2, h3]
      unfold projectLane
      simp only [Ymm.get]
      cases memStore m (base + baseIdx) (vr src).v0 with
      | none => rfl
      | some m1 =>
          simp only [Option.map_some, Option.bind_some]
          cases memStore m1 (base + baseIdx + 1) (vr src).v1 with
          | none => rfl
          | some m2 =>
              simp only [Option.map_some, Option.bind_some]
              cases memStore m2 (base + baseIdx + 2) (vr src).v2 with
              | none => rfl
              | some m3 =>
                  simp only [Option.map_some, Option.bind_some]
                  cases memStore m3 (base + baseIdx + 3) (vr src).v3 with
                  | none => rfl
                  | some m4 =>
                      simp only [Option.map_some, Option.bind_some]
                      congr 1

/-- All pairs of instructions in a list are cross-lane non-aliasing up to `endIdx`. -/
def AllOpsNonAliasing (ops : List InnerOp) (endIdx : Nat) : Prop :=
  ∀ op1 ∈ ops, ∀ op2 ∈ ops, OpsNonAliasing op1 op2 endIdx

/-- Helper: executing one step `execFourScalarOp op` followed by `execFourScalarRuns rest`
    equals `execFourScalarRuns (op :: rest)` when `op` is non-aliasing with all ops in `rest`. -/
theorem execFourScalarOp_bind_runs (alu : Ieee754Alu) (op : InnerOp) (rest : List InnerOp)
    (endIdx baseIdx : Nat) (vr : VecRegs) (m : Mem)
    (hAlias : ∀ op2 ∈ rest, OpsNonAliasing op op2 endIdx)
    (hBound : baseIdx + 4 ≤ endIdx) :
    ((execFourScalarOp alu op baseIdx vr m).bind fun (vr', m') =>
      execFourScalarRuns alu rest baseIdx vr' m') =
    execFourScalarRuns alu (op :: rest) baseIdx vr m := by
  unfold execFourScalarOp execFourScalarRuns
  -- Peel lane 0 step, then commute lane 1, 2, 3 ops past earlier lanes' `rest`
  cases hs0 : execScalarOp alu op (baseIdx + 0) (projectLane vr .l0) m with
  | none =>
      simp only [Option.bind_none, execScalarOps, hs0]
  | some p0 =>
      simp only [Option.bind_some, execScalarOps, hs0]
      rcases p0 with ⟨r0a, m0⟩
      -- Commute lane 1's `op` past lane 0's `rest`
      have hComm10 := execScalarOp_comm_ops alu op rest endIdx baseIdx 1 0
        (projectLane vr .l1) r0a m0 hAlias hBound (by omega) (by omega) (by omega)
      -- Commute lane 2's `op` past lane 0's `rest` and lane 1's `rest`
      -- Commute lane 3's `op` past lane 0's `rest`, lane 1's `rest`, and lane 2's `rest`
      -- Do this cleanly step-by-step via calc!
      -- Step 1: move op@3 past rest@0, rest@1, rest@2
      -- Actually, moving op@1, op@2, op@3 past rest@0 first, then op@2, op@3 past rest@1,
      -- then op@3 past rest@2 is super clean!
      have move_op_past_rest :
          ∀ (kOp kRest : Nat) (rOp rRest : ScalarRegs) (mIn : Mem)
            (hkOp : kOp < 4) (hkRest : kRest < 4) (hne : kOp ≠ kRest)
            (cont : ScalarRegs → ScalarRegs → Mem → Option (VecRegs × Mem)),
            ((execScalarOp alu op (baseIdx + kOp) rOp mIn).bind fun (rOp', m1) =>
              (execScalarOps alu rest (baseIdx + kRest) rRest m1).bind fun (rRest', m2) =>
                cont rOp' rRest' m2) =
            ((execScalarOps alu rest (baseIdx + kRest) rRest mIn).bind fun (rRest', m1) =>
              (execScalarOp alu op (baseIdx + kOp) rOp m1).bind fun (rOp', m2) =>
                cont rOp' rRest' m2) := by
        intro kOp kRest rOp rRest mIn hkOp hkRest hne cont
        have hc := execScalarOp_comm_ops alu op rest endIdx baseIdx kOp kRest
          rOp rRest mIn hAlias hBound hkOp hkRest hne
        have hLHS :
            ((execScalarOp alu op (baseIdx + kOp) rOp mIn).bind fun (rOp', m1) =>
              (execScalarOps alu rest (baseIdx + kRest) rRest m1).bind fun (rRest', m2) =>
                cont rOp' rRest' m2) =
            (((execScalarOp alu op (baseIdx + kOp) rOp mIn).bind fun (rOp', m1) =>
              (execScalarOps alu rest (baseIdx + kRest) rRest m1).map fun (rRest', m2) =>
                (rOp', rRest', m2)).bind fun (rOp', rRest', m2) => cont rOp' rRest' m2) := by
          cases execScalarOp alu op (baseIdx + kOp) rOp mIn with
          | none => rfl
          | some q1 =>
              simp only [Option.bind_some]
              cases execScalarOps alu rest (baseIdx + kRest) rRest q1.2 <;> rfl
        have hRHS :
            ((execScalarOps alu rest (baseIdx + kRest) rRest mIn).bind fun (rRest', m1) =>
              (execScalarOp alu op (baseIdx + kOp) rOp m1).bind fun (rOp', m2) =>
                cont rOp' rRest' m2) =
            (((execScalarOps alu rest (baseIdx + kRest) rRest mIn).bind fun (rRest', m1) =>
              (execScalarOp alu op (baseIdx + kOp) rOp m1).map fun (rOp', m2) =>
                (rOp', rRest', m2)).bind fun (rOp', rRest', m2) => cont rOp' rRest' m2) := by
          cases execScalarOps alu rest (baseIdx + kRest) rRest mIn with
          | none => rfl
          | some q1 =>
              simp only [Option.bind_some]
              cases execScalarOp alu op (baseIdx + kOp) rOp q1.2 <;> rfl
        rw [hLHS, hRHS, hc]
      -- Normalize LHS by flattening the `Option.bind` chain and simplifying `projectLane (packLanes ...)`
      have hFlatten :
          (((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1, m1) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).map fun (r3, m3) =>
              (packLanes r0a r1 r2 r3, m3)).bind fun (vr', m') =>
            (execScalarOps alu rest (baseIdx + 0) (projectLane vr' .l0) m').bind fun (r0f, m0f) =>
            (execScalarOps alu rest (baseIdx + 1) (projectLane vr' .l1) m0f).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) (projectLane vr' .l2) m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) (projectLane vr' .l3) m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) =
          ((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1a, m1) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2a, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 0) r0a m3).bind fun (r0f, m0f) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m0f).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) := by
        cases execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0 with
        | none => rfl
        | some p1 =>
            simp only [Option.bind_some]
            cases execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) p1.2 with
            | none => rfl
            | some p2 =>
                simp only [Option.bind_some]
                cases execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) p2.2 with
                | none => rfl
                | some p3 =>
                    simp only [Option.map_some, Option.bind_some, projectLane_packLanes]
      rw [hFlatten]
      -- Bubble `rest@0` left past `op@3`, `op@2`, `op@1`
      -- 1) swap op@3 and rest@0
      have s1 :
          ((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1a, m1) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2a, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 0) r0a m3).bind fun (r0f, m0f) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m0f).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) =
          ((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1a, m1) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2a, m2) =>
            (execScalarOps alu rest (baseIdx + 0) r0a m2).bind fun (r0f, m0f) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m0f).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m3).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) := by
        cases execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0 with
        | none => rfl
        | some p1 =>
            simp only [Option.bind_some]
            cases execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) p1.2 with
            | none => rfl
            | some p2 =>
                simp only [Option.bind_some]
                exact move_op_past_rest 3 0 (projectLane vr .l3) r0a p2.2
                  (by omega) (by omega) (by omega)
                  (fun r3a r0f m3 =>
                    (execScalarOps alu rest (baseIdx + 1) p1.1 m3).bind fun (r1f, m1f) =>
                    (execScalarOps alu rest (baseIdx + 2) p2.1 m1f).bind fun (r2f, m2f) =>
                    (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                      (packLanes r0f r1f r2f r3f, m3f))
      rw [s1]
      -- 2) swap op@2 and rest@0
      have s2 :
          ((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1a, m1) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2a, m2) =>
            (execScalarOps alu rest (baseIdx + 0) r0a m2).bind fun (r0f, m0f) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m0f).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m3).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) =
          ((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1a, m1) =>
            (execScalarOps alu rest (baseIdx + 0) r0a m1).bind fun (r0f, m0f) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m0f).bind fun (r2a, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m3).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) := by
        cases execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0 with
        | none => rfl
        | some p1 =>
            simp only [Option.bind_some]
            exact move_op_past_rest 2 0 (projectLane vr .l2) r0a p1.2
              (by omega) (by omega) (by omega)
              (fun r2a r0f m2 =>
                (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
                (execScalarOps alu rest (baseIdx + 1) p1.1 m3).bind fun (r1f, m1f) =>
                (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
                (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                  (packLanes r0f r1f r2f r3f, m3f))
      rw [s2]
      -- 3) swap op@1 and rest@0
      have s3 :
          ((execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1a, m1) =>
            (execScalarOps alu rest (baseIdx + 0) r0a m1).bind fun (r0f, m0f) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m0f).bind fun (r2a, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m3).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) =
          ((execScalarOps alu rest (baseIdx + 0) r0a m0).bind fun (r0f, m0f) =>
            (execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) m0f).bind fun (r1a, m1) =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2a, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m3).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f)) := by
        exact move_op_past_rest 1 0 (projectLane vr .l1) r0a m0
          (by omega) (by omega) (by omega)
          (fun r1a r0f m1 =>
            (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2a, m2) =>
            (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
            (execScalarOps alu rest (baseIdx + 1) r1a m3).bind fun (r1f, m1f) =>
            (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
            (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
              (packLanes r0f r1f r2f r3f, m3f))
      rw [s3]
      -- Now peel `rest@0` and `op@1`
      cases execScalarOps alu rest (baseIdx + 0) r0a m0 with
      | none => rfl
      | some q0 =>
          simp only [Option.bind_some]
          cases execScalarOp alu op (baseIdx + 1) (projectLane vr .l1) q0.2 with
          | none => rfl
          | some p1 =>
              simp only [Option.bind_some]
              -- Bubble `rest@1` left past `op@3`, then `op@2`
              have s4 :
                  ((execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) p1.2).bind fun (r2a, m2) =>
                    (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
                    (execScalarOps alu rest (baseIdx + 1) p1.1 m3).bind fun (r1f, m1f) =>
                    (execScalarOps alu rest (baseIdx + 2) r2a m1f).bind fun (r2f, m2f) =>
                    (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                      (packLanes q0.1 r1f r2f r3f, m3f)) =
                  ((execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) p1.2).bind fun (r2a, m2) =>
                    (execScalarOps alu rest (baseIdx + 1) p1.1 m2).bind fun (r1f, m1f) =>
                    (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m1f).bind fun (r3a, m3) =>
                    (execScalarOps alu rest (baseIdx + 2) r2a m3).bind fun (r2f, m2f) =>
                    (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                      (packLanes q0.1 r1f r2f r3f, m3f)) := by
                cases execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) p1.2 with
                | none => rfl
                | some p2 =>
                    simp only [Option.bind_some]
                    exact move_op_past_rest 3 1 (projectLane vr .l3) p1.1 p2.2
                      (by omega) (by omega) (by omega)
                      (fun r3a r1f m3 =>
                        (execScalarOps alu rest (baseIdx + 2) p2.1 m3).bind fun (r2f, m2f) =>
                        (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                          (packLanes q0.1 r1f r2f r3f, m3f))
              rw [s4]
              have s5 :
                  ((execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) p1.2).bind fun (r2a, m2) =>
                    (execScalarOps alu rest (baseIdx + 1) p1.1 m2).bind fun (r1f, m1f) =>
                    (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m1f).bind fun (r3a, m3) =>
                    (execScalarOps alu rest (baseIdx + 2) r2a m3).bind fun (r2f, m2f) =>
                    (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                      (packLanes q0.1 r1f r2f r3f, m3f)) =
                  ((execScalarOps alu rest (baseIdx + 1) p1.1 p1.2).bind fun (r1f, m1f) =>
                    (execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) m1f).bind fun (r2a, m2) =>
                    (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
                    (execScalarOps alu rest (baseIdx + 2) r2a m3).bind fun (r2f, m2f) =>
                    (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                      (packLanes q0.1 r1f r2f r3f, m3f)) := by
                exact move_op_past_rest 2 1 (projectLane vr .l2) p1.1 p1.2
                  (by omega) (by omega) (by omega)
                  (fun r2a r1f m2 =>
                    (execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) m2).bind fun (r3a, m3) =>
                    (execScalarOps alu rest (baseIdx + 2) r2a m3).bind fun (r2f, m2f) =>
                    (execScalarOps alu rest (baseIdx + 3) r3a m2f).map fun (r3f, m3f) =>
                      (packLanes q0.1 r1f r2f r3f, m3f))
              rw [s5]
              cases execScalarOps alu rest (baseIdx + 1) p1.1 p1.2 with
              | none => rfl
              | some q1 =>
                  simp only [Option.bind_some]
                  cases execScalarOp alu op (baseIdx + 2) (projectLane vr .l2) q1.2 with
                  | none => rfl
                  | some p2 =>
                      simp only [Option.bind_some]
                      -- Finally swap `op@3` and `rest@2`
                      rw [move_op_past_rest 3 2 (projectLane vr .l3) p2.1 p2.2
                        (by omega) (by omega) (by omega)
                        (fun r3a r2f m3 =>
                          (execScalarOps alu rest (baseIdx + 3) r3a m3).map fun (r3f, m3f) =>
                            (packLanes q0.1 q1.1 r2f r3f, m3f))]
                      cases execScalarOps alu rest (baseIdx + 2) p2.1 p2.2 with
                      | none => rfl
                      | some q2 =>
                          simp only [Option.bind_some]
                          cases execScalarOp alu op (baseIdx + 3) (projectLane vr .l3) q2.2 <;> rfl

/-- Full instruction-sequence equivalence: executing the lowered 4-wide AVX2 sequence
    on `(vr, m)` at `baseIdx` is bit-for-bit identical in both `VecRegs` and `Mem`
    to executing `ops` sequentially 4 times for lanes `0, 1, 2, 3`. -/
theorem execAvx2Ops_eq_four_scalar_runs (alu : Ieee754Alu) (flags : OptFlags)
    (ops : List InnerOp) (endIdx baseIdx : Nat) (vr : VecRegs) (m : Mem)
    (hStrict : flags.approx = false)
    (hAlias : AllOpsNonAliasing ops endIdx)
    (hBound : baseIdx + 4 ≤ endIdx) :
    execAvx2Ops alu (lowerOps flags ops) baseIdx vr m =
    execFourScalarRuns alu ops baseIdx vr m := by
  induction ops generalizing vr m with
  | nil =>
      simp only [lowerOps, List.flatMap_nil, execAvx2Ops, execFourScalarRuns, execScalarOps,
                 Option.bind_some, Option.map_some, packLanes_projectLane]
  | cons op rest ih =>
      have hFlat : lowerOps flags (op :: rest) = lowerOp flags op ++ lowerOps flags rest := rfl
      rw [hFlat, execAvx2Ops_append]
      rw [execAvx2LowerOp_eq_four_scalar_op alu flags op baseIdx vr m hStrict]
      have hRestAlias : AllOpsNonAliasing rest endIdx :=
        fun a ha b hb => hAlias a (List.mem_cons_of_mem op ha) b (List.mem_cons_of_mem op hb)
      have hHeadRest : ∀ op2 ∈ rest, OpsNonAliasing op op2 endIdx :=
        fun op2 h2 => hAlias op (List.mem_cons_self ..) op2 (List.mem_cons_of_mem op h2)
      have hBind :
          ((execFourScalarOp alu op baseIdx vr m).bind fun (vr', m') =>
            execAvx2Ops alu (lowerOps flags rest) baseIdx vr' m') =
          ((execFourScalarOp alu op baseIdx vr m).bind fun (vr', m') =>
            execFourScalarRuns alu rest baseIdx vr' m') := by
        cases execFourScalarOp alu op baseIdx vr m with
        | none => rfl
        | some p =>
            simp only [Option.bind_some]
            exact ih p.1 p.2 hRestAlias
      rw [hBind]
      exact execFourScalarOp_bind_runs alu op rest endIdx baseIdx vr m hHeadRest hBound

/-! ----------------------------------------------------------------------------
    Multi-Block Inner-Loop CFG (Header, Uniform Branches, Multiple Body Blocks,
    Merge, Latch / Exit)
    ---------------------------------------------------------------------------- -/

/-- Branch evaluation environment for an inner-loop execution:
    - `invCond`: loop-invariant (outer-loop) branch flags, uniform across all 4 lanes.
    - `laneCond`: lane-dependent branch predicates (rejected by the vectorizer). -/
structure LoopEnv where
  invCond : Nat → Bool
  laneCond : Nat → Nat → Bool

/-- Terminator of a basic block inside a multi-block inner loop. -/
inductive BlockTerm where
  | goto (next : Nat)
  | branchInv (condId : Nat) (thenBlk elseBlk : Nat)
  | branchLane (condId : Nat) (thenBlk elseBlk : Nat)
  | exit
  deriving DecidableEq, Repr

/-- Whether a block terminator is uniform across all 4 SIMD lanes (no `branchLane`). -/
def BlockTerm.isUniform : BlockTerm → Bool
  | .branchLane _ _ _ => false
  | _ => true

/-- A scalar basic block inside the multi-block inner-loop CFG. -/
structure BasicBlock where
  instrs : List InnerOp
  term : BlockTerm
  deriving DecidableEq, Repr

/-- A vectorized 4-wide AVX2 basic block inside the lowered multi-block inner-loop CFG. -/
structure Avx2BasicBlock where
  instrs : List Avx2Op
  term : BlockTerm
  deriving DecidableEq, Repr

/-- Multi-block inner-loop CFG with explicit acyclic depth bound `fuel`. -/
structure InnerCfg where
  blocks : List BasicBlock
  entry : Nat
  fuel : Nat
  deriving DecidableEq, Repr

/-- Lowered multi-block 4-wide AVX2 inner-loop CFG. -/
structure Avx2Cfg where
  blocks : List Avx2BasicBlock
  entry : Nat
  fuel : Nat
  deriving DecidableEq, Repr

/-- Lower a scalar `BasicBlock` into a 4-wide `Avx2BasicBlock`. -/
def lowerBlock (flags : OptFlags) (b : BasicBlock) : Avx2BasicBlock :=
  { instrs := lowerOps flags b.instrs, term := b.term }

/-- Lower a multi-block `InnerCfg` into a multi-block `Avx2Cfg`. -/
def lowerCfg (flags : OptFlags) (cfg : InnerCfg) : Avx2Cfg :=
  { blocks := cfg.blocks.map (lowerBlock flags), entry := cfg.entry, fuel := cfg.fuel }

/-- Uniformity predicate: every basic block in the multi-block CFG has a uniform
    terminator (`goto`, `branchInv`, or `exit`; zero `branchLane`). -/
def UniformCfg (cfg : InnerCfg) : Prop :=
  ∀ b ∈ cfg.blocks, b.term.isUniform = true

/-- All instructions across all basic blocks in the multi-block CFG are pairwise
    cross-lane non-aliasing up to `endIdx`. -/
def AllCfgOps (cfg : InnerCfg) : List InnerOp :=
  cfg.blocks.flatMap (fun b => b.instrs)

def AllCfgNonAliasing (cfg : InnerCfg) (endIdx : Nat) : Prop :=
  AllOpsNonAliasing (AllCfgOps cfg) endIdx

/-- Execute a multi-block scalar inner-loop CFG starting at block `blkId` with `fuel`. -/
def execInnerCfgScalarAux (alu : Ieee754Alu) (blocks : List BasicBlock) (env : LoopEnv)
    (idx : Nat) : Nat → Nat → ScalarRegs → Mem → Option (ScalarRegs × Mem)
  | 0, _, _, _ => none
  | fuel + 1, blkId, r, m =>
      match blocks[blkId]? with
      | none => none
      | some blk =>
          (execScalarOps alu blk.instrs idx r m).bind fun (r', m') =>
            match blk.term with
            | .exit => some (r', m')
            | .goto next => execInnerCfgScalarAux alu blocks env idx fuel next r' m'
            | .branchInv cid t e =>
                let next := if env.invCond cid then t else e
                execInnerCfgScalarAux alu blocks env idx fuel next r' m'
            | .branchLane cid t e =>
                let next := if env.laneCond cid idx then t else e
                execInnerCfgScalarAux alu blocks env idx fuel next r' m'

/-- Execute a multi-block scalar inner-loop CFG from its entry block. -/
def execInnerCfgScalar (alu : Ieee754Alu) (cfg : InnerCfg) (env : LoopEnv)
    (idx : Nat) (r : ScalarRegs) (m : Mem) : Option (ScalarRegs × Mem) :=
  execInnerCfgScalarAux alu cfg.blocks env idx cfg.fuel cfg.entry r m

/-- Execute a multi-block 4-wide AVX2 inner-loop CFG starting at block `blkId` with `fuel`.
    Fails closed (`none`) if a `branchLane` terminator is encountered. -/
def execInnerCfgAvx2Aux (alu : Ieee754Alu) (blocks : List Avx2BasicBlock) (env : LoopEnv)
    (baseIdx : Nat) : Nat → Nat → VecRegs → Mem → Option (VecRegs × Mem)
  | 0, _, _, _ => none
  | fuel + 1, blkId, vr, m =>
      match blocks[blkId]? with
      | none => none
      | some blk =>
          (execAvx2Ops alu blk.instrs baseIdx vr m).bind fun (vr', m') =>
            match blk.term with
            | .exit => some (vr', m')
            | .goto next => execInnerCfgAvx2Aux alu blocks env baseIdx fuel next vr' m'
            | .branchInv cid t e =>
                let next := if env.invCond cid then t else e
                execInnerCfgAvx2Aux alu blocks env baseIdx fuel next vr' m'
            | .branchLane _ _ _ => none

/-- Execute a multi-block 4-wide AVX2 inner-loop CFG from its entry block. -/
def execInnerCfgAvx2 (alu : Ieee754Alu) (vcfg : Avx2Cfg) (env : LoopEnv)
    (baseIdx : Nat) (vr : VecRegs) (m : Mem) : Option (VecRegs × Mem) :=
  execInnerCfgAvx2Aux alu vcfg.blocks env baseIdx vcfg.fuel vcfg.entry vr m

/-- Static path trace along a uniform multi-block CFG: collects the exact sequence
    of `InnerOp`s executed along the uniform control-flow path, or `none` if the
    path traps (out-of-bounds block ID, fuel exhaustion, or `branchLane`). -/
def resolveUniformPath (blocks : List BasicBlock) (env : LoopEnv) :
    Nat → Nat → Option (List InnerOp)
  | 0, _ => none
  | fuel + 1, blkId =>
      match blocks[blkId]? with
      | none => none
      | some blk =>
          match blk.term with
          | .exit => some blk.instrs
          | .goto next =>
              (resolveUniformPath blocks env fuel next).map fun rest => blk.instrs ++ rest
          | .branchInv cid t e =>
              let next := if env.invCond cid then t else e
              (resolveUniformPath blocks env fuel next).map fun rest => blk.instrs ++ rest
          | .branchLane _ _ _ => none

theorem resolveUniformPath_subset {blocks : List BasicBlock} {env : LoopEnv}
    {fuel blkId : Nat} {ops : List InnerOp}
    (hPath : resolveUniformPath blocks env fuel blkId = some ops) :
    ∀ op ∈ ops, op ∈ blocks.flatMap (fun b => b.instrs) := by
  induction fuel generalizing blkId ops with
  | zero => cases hPath
  | succ fuel ih =>
      unfold resolveUniformPath at hPath
      cases hBlk : blocks[blkId]? with
      | none => rw [hBlk] at hPath; cases hPath
      | some blk =>
          simp only [hBlk] at hPath
          have hBlkMem : blk ∈ blocks := List.mem_of_getElem? hBlk
          cases hTerm : blk.term with
          | exit =>
              rw [hTerm] at hPath
              injection hPath with hEq
              subst hEq
              intro op hop
              exact List.mem_flatMap.mpr ⟨blk, hBlkMem, hop⟩
          | goto next =>
              rw [hTerm] at hPath
              simp only [Option.map_eq_some_iff] at hPath
              rcases hPath with ⟨rest, hRest, rfl⟩
              intro op hop
              rcases List.mem_append.mp hop with h1 | h2
              · exact List.mem_flatMap.mpr ⟨blk, hBlkMem, h1⟩
              · exact ih hRest op h2
          | branchInv cid t e =>
              rw [hTerm] at hPath
              simp only [Option.map_eq_some_iff] at hPath
              rcases hPath with ⟨rest, hRest, rfl⟩
              intro op hop
              rcases List.mem_append.mp hop with h1 | h2
              · exact List.mem_flatMap.mpr ⟨blk, hBlkMem, h1⟩
              · exact ih hRest op h2
          | branchLane _ _ _ =>
              rw [hTerm] at hPath; cases hPath

/-- Helper: if `resolveUniformPath` returns `none` on a uniform CFG, then scalar
    execution returns `none` (control-flow traps before exiting). -/
theorem execInnerCfgScalarAux_of_path_none (alu : Ieee754Alu) (blocks : List BasicBlock)
    (env : LoopEnv) (idx : Nat)
    (hUnif : ∀ b ∈ blocks, b.term.isUniform = true) :
    ∀ (fuel blkId : Nat) (r : ScalarRegs) (m : Mem),
      resolveUniformPath blocks env fuel blkId = none →
      execInnerCfgScalarAux alu blocks env idx fuel blkId r m = none
  | 0, _, _, _, _ => rfl
  | fuel + 1, blkId, r, m, hNone => by
      unfold resolveUniformPath at hNone
      unfold execInnerCfgScalarAux
      cases hBlk : blocks[blkId]? with
      | none => rfl
      | some blk =>
          simp only [hBlk] at hNone ⊢
          have hBlkUnif := hUnif blk (List.mem_of_getElem? hBlk)
          cases hTerm : blk.term with
          | exit => simp [hTerm] at hNone
          | goto next =>
              simp [hTerm] at hNone ⊢
              intro r' m' _
              exact execInnerCfgScalarAux_of_path_none alu blocks env idx hUnif
                fuel next r' m' hNone
          | branchInv cid t e =>
              simp [hTerm] at hNone ⊢
              intro r' m' _
              exact execInnerCfgScalarAux_of_path_none alu blocks env idx hUnif
                fuel (if env.invCond cid then t else e) r' m' hNone
          | branchLane _ _ _ =>
              rw [hTerm] at hBlkUnif; cases hBlkUnif

/-- Helper: if `resolveUniformPath` returns `some ops` on a uniform CFG, then scalar
    execution equals `execScalarOps alu ops idx r m`. -/
theorem execInnerCfgScalarAux_of_path_some (alu : Ieee754Alu) (blocks : List BasicBlock)
    (env : LoopEnv) (idx : Nat) :
    ∀ (fuel blkId : Nat) (ops : List InnerOp) (r : ScalarRegs) (m : Mem),
      resolveUniformPath blocks env fuel blkId = some ops →
      execInnerCfgScalarAux alu blocks env idx fuel blkId r m =
      execScalarOps alu ops idx r m
  | 0, _, _, _, _, hSome => by cases hSome
  | fuel + 1, blkId, ops, r, m, hSome => by
      unfold resolveUniformPath at hSome
      unfold execInnerCfgScalarAux
      cases hBlk : blocks[blkId]? with
      | none => rw [hBlk] at hSome; cases hSome
      | some blk =>
          simp only [hBlk] at hSome
          cases hTerm : blk.term with
          | exit =>
              simp only [hTerm] at hSome ⊢
              injection hSome with hEq; subst hEq
              cases execScalarOps alu blk.instrs idx r m <;> rfl
          | goto next =>
              simp only [hTerm] at hSome ⊢
              simp only [Option.map_eq_some_iff] at hSome
              rcases hSome with ⟨rest, hRest, rfl⟩
              rw [execScalarOps_append]
              cases execScalarOps alu blk.instrs idx r m with
              | none => rfl
              | some p =>
                  simp only [Option.bind_some]
                  exact execInnerCfgScalarAux_of_path_some alu blocks env idx fuel next rest p.1 p.2 hRest
          | branchInv cid t e =>
              simp only [hTerm] at hSome ⊢
              simp only [Option.map_eq_some_iff] at hSome
              rcases hSome with ⟨rest, hRest, rfl⟩
              rw [execScalarOps_append]
              cases execScalarOps alu blk.instrs idx r m with
              | none => rfl
              | some p =>
                  simp only [Option.bind_some]
                  exact execInnerCfgScalarAux_of_path_some alu blocks env idx fuel
                    (if env.invCond cid then t else e) rest p.1 p.2 hRest
          | branchLane _ _ _ =>
              simp only [hTerm] at hSome; cases hSome

/-- Helper: if `resolveUniformPath` returns `none`, then 4-wide AVX2 CFG execution
    returns `none`. -/
theorem execInnerCfgAvx2Aux_of_path_none (alu : Ieee754Alu) (flags : OptFlags)
    (blocks : List BasicBlock) (env : LoopEnv) (baseIdx : Nat) :
    ∀ (fuel blkId : Nat) (vr : VecRegs) (m : Mem),
      resolveUniformPath blocks env fuel blkId = none →
      execInnerCfgAvx2Aux alu (blocks.map (lowerBlock flags)) env baseIdx fuel blkId vr m = none
  | 0, _, _, _, _ => rfl
  | fuel + 1, blkId, vr, m, hNone => by
      unfold resolveUniformPath at hNone
      unfold execInnerCfgAvx2Aux
      rw [List.getElem?_map]
      cases hBlk : blocks[blkId]? with
      | none => rfl
      | some blk =>
          simp only [hBlk] at hNone
          simp only [Option.map_some, lowerBlock]
          cases hTerm : blk.term with
          | exit => simp only [hTerm] at hNone; cases hNone
          | goto next =>
              simp [hTerm] at hNone ⊢
              intro vr' m' _
              exact execInnerCfgAvx2Aux_of_path_none alu flags blocks env baseIdx
                fuel next vr' m' hNone
          | branchInv cid t e =>
              simp [hTerm] at hNone ⊢
              intro vr' m' _
              exact execInnerCfgAvx2Aux_of_path_none alu flags blocks env baseIdx
                fuel (if env.invCond cid then t else e) vr' m' hNone
          | branchLane _ _ _ =>
              cases execAvx2Ops alu (lowerOps flags blk.instrs) baseIdx vr m <;> rfl

/-- Helper: if `resolveUniformPath` returns `some ops`, then 4-wide AVX2 CFG execution
    equals `execAvx2Ops alu (lowerOps flags ops) baseIdx vr m`. -/
theorem execInnerCfgAvx2Aux_of_path_some (alu : Ieee754Alu) (flags : OptFlags)
    (blocks : List BasicBlock) (env : LoopEnv) (baseIdx : Nat) :
    ∀ (fuel blkId : Nat) (ops : List InnerOp) (vr : VecRegs) (m : Mem),
      resolveUniformPath blocks env fuel blkId = some ops →
      execInnerCfgAvx2Aux alu (blocks.map (lowerBlock flags)) env baseIdx fuel blkId vr m =
      execAvx2Ops alu (lowerOps flags ops) baseIdx vr m
  | 0, _, _, _, _, hSome => by cases hSome
  | fuel + 1, blkId, ops, vr, m, hSome => by
      unfold resolveUniformPath at hSome
      unfold execInnerCfgAvx2Aux
      rw [List.getElem?_map]
      cases hBlk : blocks[blkId]? with
      | none => rw [hBlk] at hSome; cases hSome
      | some blk =>
          simp only [hBlk] at hSome
          simp only [Option.map_some, lowerBlock]
          cases hTerm : blk.term with
          | exit =>
              rw [hTerm] at hSome
              injection hSome with hEq; subst hEq
              cases execAvx2Ops alu (lowerOps flags blk.instrs) baseIdx vr m <;> rfl
          | goto next =>
              rw [hTerm] at hSome
              simp only [Option.map_eq_some_iff] at hSome
              rcases hSome with ⟨rest, hRest, rfl⟩
              have hApp : lowerOps flags (blk.instrs ++ rest) =
                  lowerOps flags blk.instrs ++ lowerOps flags rest := List.flatMap_append
              rw [hApp, execAvx2Ops_append]
              cases execAvx2Ops alu (lowerOps flags blk.instrs) baseIdx vr m with
              | none => rfl
              | some p =>
                  simp only [Option.bind_some]
                  exact execInnerCfgAvx2Aux_of_path_some alu flags blocks env baseIdx
                    fuel next rest p.1 p.2 hRest
          | branchInv cid t e =>
              rw [hTerm] at hSome
              simp only [Option.map_eq_some_iff] at hSome
              rcases hSome with ⟨rest, hRest, rfl⟩
              have hApp : lowerOps flags (blk.instrs ++ rest) =
                  lowerOps flags blk.instrs ++ lowerOps flags rest := List.flatMap_append
              rw [hApp, execAvx2Ops_append]
              cases execAvx2Ops alu (lowerOps flags blk.instrs) baseIdx vr m with
              | none => rfl
              | some p =>
                  simp only [Option.bind_some]
                  exact execInnerCfgAvx2Aux_of_path_some alu flags blocks env baseIdx
                    fuel (if env.invCond cid then t else e) rest p.1 p.2 hRest
          | branchLane _ _ _ =>
              rw [hTerm] at hSome; cases hSome

/-- Run a multi-block scalar CFG 4 times sequentially for `baseIdx + 0, +1, +2, +3`. -/
def execFourScalarCfgRuns (alu : Ieee754Alu) (cfg : InnerCfg) (env : LoopEnv)
    (baseIdx : Nat) (vr : VecRegs) (m : Mem) : Option (VecRegs × Mem) :=
  (execInnerCfgScalar alu cfg env (baseIdx + 0) (projectLane vr .l0) m).bind fun (r0, m0) =>
  (execInnerCfgScalar alu cfg env (baseIdx + 1) (projectLane vr .l1) m0).bind fun (r1, m1) =>
  (execInnerCfgScalar alu cfg env (baseIdx + 2) (projectLane vr .l2) m1).bind fun (r2, m2) =>
  (execInnerCfgScalar alu cfg env (baseIdx + 3) (projectLane vr .l3) m2).map fun (r3, m3) =>
    (packLanes r0 r1 r2 r3, m3)

/-- Multi-Block CFG Equivalence Theorem:
    Under uniform control flow (`UniformCfg`), cross-lane non-aliasing (`AllCfgNonAliasing`),
    and strict IEEE non-contraction (`flags.approx = false`), executing the lowered 4-wide
    AVX2 multi-block CFG at `baseIdx` is bit-for-bit identical in all 4 lanes' register files
    and memory to executing the scalar multi-block CFG 4 times sequentially! -/
theorem execInnerCfgAvx2_eq_four_scalar_runs (alu : Ieee754Alu) (flags : OptFlags)
    (cfg : InnerCfg) (env : LoopEnv) (endIdx baseIdx : Nat) (vr : VecRegs) (m : Mem)
    (hStrict : flags.approx = false)
    (hUnif : UniformCfg cfg)
    (hAlias : AllCfgNonAliasing cfg endIdx)
    (hBound : baseIdx + 4 ≤ endIdx) :
    execInnerCfgAvx2 alu (lowerCfg flags cfg) env baseIdx vr m =
    execFourScalarCfgRuns alu cfg env baseIdx vr m := by
  unfold execInnerCfgAvx2 lowerCfg execFourScalarCfgRuns execInnerCfgScalar
  cases hPath : resolveUniformPath cfg.blocks env cfg.fuel cfg.entry with
  | none =>
      rw [execInnerCfgAvx2Aux_of_path_none alu flags cfg.blocks env baseIdx cfg.fuel cfg.entry vr m hPath]
      rw [execInnerCfgScalarAux_of_path_none alu cfg.blocks env (baseIdx + 0) hUnif
            cfg.fuel cfg.entry (projectLane vr .l0) m hPath]
      rfl
  | some ops =>
      rw [execInnerCfgAvx2Aux_of_path_some alu flags cfg.blocks env baseIdx cfg.fuel cfg.entry ops vr m hPath]
      rw [execInnerCfgScalarAux_of_path_some alu cfg.blocks env (baseIdx + 0) cfg.fuel cfg.entry ops _ m hPath]
      have hSub := resolveUniformPath_subset hPath
      have hOpsAlias : AllOpsNonAliasing ops endIdx := fun op1 h1 op2 h2 =>
        hAlias op1 (hSub op1 h1) op2 (hSub op2 h2)
      have hEq := execAvx2Ops_eq_four_scalar_runs alu flags ops endIdx baseIdx vr m hStrict hOpsAlias hBound
      rw [hEq]
      unfold execFourScalarRuns
      cases execScalarOps alu ops (baseIdx + 0) (projectLane vr .l0) m with
      | none => rfl
      | some p0 =>
          simp only [Option.bind_some]
          rw [execInnerCfgScalarAux_of_path_some alu cfg.blocks env (baseIdx + 1) cfg.fuel cfg.entry ops _ p0.2 hPath]
          cases execScalarOps alu ops (baseIdx + 1) (projectLane vr .l1) p0.2 with
          | none => rfl
          | some p1 =>
              simp only [Option.bind_some]
              rw [execInnerCfgScalarAux_of_path_some alu cfg.blocks env (baseIdx + 2) cfg.fuel cfg.entry ops _ p1.2 hPath]
              cases execScalarOps alu ops (baseIdx + 2) (projectLane vr .l2) p1.2 with
              | none => rfl
              | some p2 =>
                  simp only [Option.bind_some]
                  rw [execInnerCfgScalarAux_of_path_some alu cfg.blocks env (baseIdx + 3) cfg.fuel cfg.entry ops _ p2.2 hPath]

/-! ============================================================================
    Part 4: Scalar Tail Remainder (`N = 4*q + r`), Decidable Eligibility Gate,
            `@cryptosafe` Skip & End-to-End Outer-Loop Nest Soundness
    ============================================================================ -/

/-- Execute the scalar multi-block inner loop for `count` iterations starting at `start`. -/
def execInnerLoopScalar (alu : Ieee754Alu) (cfg : InnerCfg) (env : LoopEnv)
    (initRegs : ScalarRegs) : Nat → Nat → Mem → Option Mem
  | _, 0, m => some m
  | start, n + 1, m =>
      (execInnerCfgScalar alu cfg env start initRegs m).bind fun (_, m') =>
        execInnerLoopScalar alu cfg env initRegs (start + 1) n m'

/-- Execute the 4-wide AVX2 main inner loop for `q` vector chunks starting at `start`. -/
def execInnerLoopAvx2Main (alu : Ieee754Alu) (vcfg : Avx2Cfg) (env : LoopEnv)
    (initRegs : ScalarRegs) : Nat → Nat → Mem → Option Mem
  | _, 0, m => some m
  | start, q + 1, m =>
      let initV := packLanes initRegs initRegs initRegs initRegs
      (execInnerCfgAvx2 alu vcfg env start initV m).bind fun (_, m') =>
        execInnerLoopAvx2Main alu vcfg env initRegs (start + 4) q m'

/-- Execute the vectorized inner loop (`trip / 4` 4-wide AVX2 chunks) followed by
    the scalar tail remainder (`trip % 4` scalar iterations). -/
def execInnerLoopVecWithTail (alu : Ieee754Alu) (cfg : InnerCfg) (vcfg : Avx2Cfg)
    (env : LoopEnv) (initRegs : ScalarRegs) (start trip : Nat) (m : Mem) : Option Mem :=
  (execInnerLoopAvx2Main alu vcfg env initRegs start (trip / 4) m).bind fun mMid =>
    execInnerLoopScalar alu cfg env initRegs (start + 4 * (trip / 4)) (trip % 4) mMid

theorem execInnerLoopScalar_add (alu : Ieee754Alu) (cfg : InnerCfg) (env : LoopEnv)
    (initRegs : ScalarRegs) :
    ∀ (a b start : Nat) (m : Mem),
      execInnerLoopScalar alu cfg env initRegs start (a + b) m =
      ((execInnerLoopScalar alu cfg env initRegs start a m).bind fun m' =>
        execInnerLoopScalar alu cfg env initRegs (start + a) b m')
  | 0, b, start, m => by simp [execInnerLoopScalar]
  | a + 1, b, start, m => by
      have hsucc : a + 1 + b = (a + b) + 1 := by omega
      rw [hsucc]
      simp only [execInnerLoopScalar, Option.bind_assoc]
      cases execInnerCfgScalar alu cfg env start initRegs m with
      | none => rfl
      | some p =>
          simp only [Option.bind_some]
          rw [execInnerLoopScalar_add alu cfg env initRegs a b (start + 1) p.2]
          have hidx : start + 1 + a = start + (a + 1) := by omega
          rw [hidx]

/-- Helper: one 4-wide AVX2 multi-block chunk equals 4 scalar multi-block iterations
    in memory state. -/
theorem execInnerCfgAvx2_mem_eq_four_scalar (alu : Ieee754Alu) (flags : OptFlags)
    (cfg : InnerCfg) (env : LoopEnv) (initRegs : ScalarRegs) (endIdx baseIdx : Nat) (m : Mem)
    (hStrict : flags.approx = false)
    (hUnif : UniformCfg cfg)
    (hAlias : AllCfgNonAliasing cfg endIdx)
    (hBound : baseIdx + 4 ≤ endIdx) :
    ((execInnerCfgAvx2 alu (lowerCfg flags cfg) env baseIdx
        (packLanes initRegs initRegs initRegs initRegs) m).map Prod.snd) =
    execInnerLoopScalar alu cfg env initRegs baseIdx 4 m := by
  rw [execInnerCfgAvx2_eq_four_scalar_runs alu flags cfg env endIdx baseIdx
        (packLanes initRegs initRegs initRegs initRegs) m hStrict hUnif hAlias hBound]
  unfold execFourScalarCfgRuns
  simp only [projectLane_packLanes, Nat.add_zero, execInnerLoopScalar]
  have h2 : baseIdx + 1 + 1 = baseIdx + 2 := by omega
  have h3 : baseIdx + 1 + 1 + 1 = baseIdx + 3 := by omega
  rw [h2, h3]
  cases execInnerCfgScalar alu cfg env baseIdx initRegs m with
  | none => rfl
  | some p0 =>
      simp only [Option.bind_some]
      cases execInnerCfgScalar alu cfg env (baseIdx + 1) initRegs p0.2 with
      | none => rfl
      | some p1 =>
          simp only [Option.bind_some]
          cases execInnerCfgScalar alu cfg env (baseIdx + 2) initRegs p1.2 with
          | none => rfl
          | some p2 =>
              simp only [Option.bind_some]
              cases execInnerCfgScalar alu cfg env (baseIdx + 3) initRegs p2.2 <;> rfl

/-- Vector main loop (`q` chunks of 4) equals `4 * q` scalar multi-block iterations. -/
theorem execInnerLoopAvx2Main_eq_scalar (alu : Ieee754Alu) (flags : OptFlags)
    (cfg : InnerCfg) (env : LoopEnv) (initRegs : ScalarRegs) (endIdx : Nat)
    (hStrict : flags.approx = false)
    (hUnif : UniformCfg cfg)
    (hAlias : AllCfgNonAliasing cfg endIdx) :
    ∀ (q start : Nat) (m : Mem),
      start + 4 * q ≤ endIdx →
      execInnerLoopAvx2Main alu (lowerCfg flags cfg) env initRegs start q m =
      execInnerLoopScalar alu cfg env initRegs start (4 * q) m
  | 0, start, m, _ => rfl
  | q + 1, start, m, hBound => by
      have h4 : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4, execInnerLoopScalar_add]
      unfold execInnerLoopAvx2Main
      have hChunkBound : start + 4 ≤ endIdx := by omega
      have hChunk := execInnerCfgAvx2_mem_eq_four_scalar alu flags cfg env initRegs
        endIdx start m hStrict hUnif hAlias hChunkBound
      have hBindMap :
          ((execInnerCfgAvx2 alu (lowerCfg flags cfg) env start
              (packLanes initRegs initRegs initRegs initRegs) m).bind fun (_, m') =>
            execInnerLoopAvx2Main alu (lowerCfg flags cfg) env initRegs (start + 4) q m') =
          (((execInnerCfgAvx2 alu (lowerCfg flags cfg) env start
              (packLanes initRegs initRegs initRegs initRegs) m).map Prod.snd).bind fun m' =>
            execInnerLoopAvx2Main alu (lowerCfg flags cfg) env initRegs (start + 4) q m') := by
        cases execInnerCfgAvx2 alu (lowerCfg flags cfg) env start
                (packLanes initRegs initRegs initRegs initRegs) m <;> rfl
      rw [hBindMap, hChunk]
      cases execInnerLoopScalar alu cfg env initRegs start 4 m with
      | none => rfl
      | some m' =>
          simp only [Option.bind_some]
          exact execInnerLoopAvx2Main_eq_scalar alu flags cfg env initRegs endIdx
            hStrict hUnif hAlias q (start + 4) m' (by omega)

/-- Inner-Loop Vector + Scalar Tail Remainder Soundness Theorem:
    For ANY trip count `trip : Nat` (divisible by 4 or not, including `0, 1, 2, 3, 5, 7, ...`),
    the 4-wide AVX2 multi-block inner loop (`trip / 4` chunks) followed by the scalar tail
    remainder (`trip % 4` iterations) is bit-for-bit identical in memory to `trip` scalar
    multi-block iterations! -/
theorem inner_loop_vec_with_tail_sound (alu : Ieee754Alu) (flags : OptFlags)
    (cfg : InnerCfg) (env : LoopEnv) (initRegs : ScalarRegs) (start trip : Nat) (m : Mem)
    (hStrict : flags.approx = false)
    (hUnif : UniformCfg cfg)
    (hAlias : AllCfgNonAliasing cfg (start + trip)) :
    execInnerLoopVecWithTail alu cfg (lowerCfg flags cfg) env initRegs start trip m =
    execInnerLoopScalar alu cfg env initRegs start trip m := by
  unfold execInnerLoopVecWithTail
  have hMainBound : start + 4 * (trip / 4) ≤ start + trip := by omega
  rw [execInnerLoopAvx2Main_eq_scalar alu flags cfg env initRegs (start + trip)
        hStrict hUnif hAlias (trip / 4) start m hMainBound]
  have hSplit := execInnerLoopScalar_add alu cfg env initRegs (4 * (trip / 4)) (trip % 4) start m
  have hDivMod : 4 * (trip / 4) + trip % 4 = trip := Nat.div_add_mod trip 4
  rw [hDivMod] at hSplit
  exact hSplit.symm

/-! ----------------------------------------------------------------------------
    Decidable Static Eligibility Checker, `@cryptosafe` Skip & Outer-Loop Nest
    ---------------------------------------------------------------------------- -/

/-- Decidable check that every block in `cfg` has a uniform terminator. -/
def checkUniformCfg (cfg : InnerCfg) : Bool :=
  cfg.blocks.all (fun b => b.term.isUniform)

/-- Decidable check that all pairs of instructions in `cfg` are non-aliasing up to `endIdx`. -/
def checkNonAliasingCfg (cfg : InnerCfg) (endIdx : Nat) : Bool :=
  let ops := AllCfgOps cfg
  ops.all (fun op1 => ops.all (fun op2 => decide (OpsNonAliasing op1 op2 endIdx)))

/-- Decidable static eligibility gate for 4-wide AVX2 vectorization of a multi-block
    inner loop (excluding `@cryptosafe` and `@approx`, which are checked in `vectorizeInner`). -/
def checkInnerEligible (cfg : InnerCfg) (start trip : Nat) : Bool :=
  checkUniformCfg cfg && checkNonAliasingCfg cfg (start + trip)

theorem checkUniformCfg_sound {cfg : InnerCfg} (h : checkUniformCfg cfg = true) :
    UniformCfg cfg := by
  unfold checkUniformCfg at h
  intro b hb
  exact List.all_eq_true.mp h b hb

theorem checkNonAliasingCfg_sound {cfg : InnerCfg} {endIdx : Nat}
    (h : checkNonAliasingCfg cfg endIdx = true) :
    AllCfgNonAliasing cfg endIdx := by
  unfold checkNonAliasingCfg at h
  intro op1 h1 op2 h2
  have hOuter := List.all_eq_true.mp h op1 h1
  have hInner := List.all_eq_true.mp hOuter op2 h2
  exact of_decide_eq_true hInner

theorem checkInnerEligible_sound {cfg : InnerCfg} {start trip : Nat}
    (h : checkInnerEligible cfg start trip = true) :
    UniformCfg cfg ∧ AllCfgNonAliasing cfg (start + trip) := by
  unfold checkInnerEligible at h
  rw [Bool.and_eq_true] at h
  exact ⟨checkUniformCfg_sound h.1, checkNonAliasingCfg_sound h.2⟩

/-- Output of the AVX2 inner-loop vectorization pass for one inner loop. -/
inductive LoweredInner where
  | scalar (cfg : InnerCfg)
  | avx2WithTail (scalarCfg : InnerCfg) (vecCfg : Avx2Cfg)
  deriving DecidableEq, Repr

/-- Whether a `LoweredInner` emits any 4-wide AVX2 vector instructions. -/
def loweredUsesAvx2 : LoweredInner → Bool
  | .scalar _ => false
  | .avx2WithTail _ _ => true

/-- Whether a `LoweredInner` contains any FMA (`vfmadd231pd`) instructions. -/
def loweredUsesFma : LoweredInner → Bool
  | .scalar _ => false
  | .avx2WithTail _ vcfg => vcfg.blocks.any (fun b => b.instrs.any Avx2Op.isFma)

/-- Compiler pass: transform a multi-block inner loop under `OptFlags`.
    1. `@cryptosafe` ALWAYS skips vectorization (returns `.scalar cfg`), even if `@approx` is set.
    2. Otherwise, if `checkInnerEligible cfg start trip` holds, emits `.avx2WithTail`.
    3. Otherwise, falls back fail-closed to `.scalar cfg`. -/
def vectorizeInner (flags : OptFlags) (cfg : InnerCfg) (start trip : Nat) : LoweredInner :=
  if flags.cryptosafe then
    .scalar cfg
  else if checkInnerEligible cfg start trip then
    .avx2WithTail cfg (lowerCfg flags cfg)
  else
    .scalar cfg

/-- Execute a `LoweredInner` loop. -/
def execLoweredInner (alu : Ieee754Alu) (li : LoweredInner) (env : LoopEnv)
    (initRegs : ScalarRegs) (start trip : Nat) (m : Mem) : Option Mem :=
  match li with
  | .scalar cfg => execInnerLoopScalar alu cfg env initRegs start trip m
  | .avx2WithTail cfg vcfg => execInnerLoopVecWithTail alu cfg vcfg env initRegs start trip m

/-- `@cryptosafe` ALWAYS skips vectorization unconditionally (even if `@approx = true`). -/
theorem cryptosafe_always_skips (flags : OptFlags) (cfg : InnerCfg) (start trip : Nat)
    (hCrypto : flags.cryptosafe = true) :
    vectorizeInner flags cfg start trip = .scalar cfg := by
  simp [vectorizeInner, hCrypto]

/-- `@cryptosafe` guarantees ZERO AVX2 vector instructions are emitted. -/
theorem cryptosafe_emits_no_avx2 (flags : OptFlags) (cfg : InnerCfg) (start trip : Nat)
    (hCrypto : flags.cryptosafe = true) :
    loweredUsesAvx2 (vectorizeInner flags cfg start trip) = false := by
  rw [cryptosafe_always_skips flags cfg start trip hCrypto]
  rfl

/-- Strict IEEE (`approx = false`) guarantees ZERO FMA instructions are emitted. -/
theorem strict_ieee_emits_no_fma (flags : OptFlags) (cfg : InnerCfg) (start trip : Nat)
    (hStrict : flags.approx = false) :
    loweredUsesFma (vectorizeInner flags cfg start trip) = false := by
  unfold vectorizeInner
  split
  · rfl
  · split
    · unfold loweredUsesFma lowerCfg
      rw [Bool.eq_false_iff]
      intro hAny
      rw [List.any_eq_true] at hAny
      rcases hAny with ⟨vb, hvbMem, hvbAny⟩
      rw [List.mem_map] at hvbMem
      rcases hvbMem with ⟨b, _, rfl⟩
      rw [List.any_eq_true] at hvbAny
      rcases hvbAny with ⟨aop, haopMem, haopFma⟩
      have hNoFma := lowerOps_no_fma_of_strict flags hStrict b.instrs aop haopMem
      rw [hNoFma] at haopFma
      cases haopFma
    · rfl

/-- `@cryptosafe` also guarantees ZERO FMA instructions even when `approx = true`. -/
theorem cryptosafe_emits_no_fma (flags : OptFlags) (cfg : InnerCfg) (start trip : Nat)
    (hCrypto : flags.cryptosafe = true) :
    loweredUsesFma (vectorizeInner flags cfg start trip) = false := by
  rw [cryptosafe_always_skips flags cfg start trip hCrypto]
  rfl

/-- Single-inner-loop pass soundness: under strict IEEE (`approx = false`), executing
    `vectorizeInner` is ALWAYS bit-for-bit identical to executing the original scalar
    multi-block inner loop! -/
theorem vectorizeInner_sound (alu : Ieee754Alu) (flags : OptFlags) (cfg : InnerCfg)
    (env : LoopEnv) (initRegs : ScalarRegs) (start trip : Nat) (m : Mem)
    (hStrict : flags.approx = false) :
    execLoweredInner alu (vectorizeInner flags cfg start trip) env initRegs start trip m =
    execInnerLoopScalar alu cfg env initRegs start trip m := by
  unfold vectorizeInner
  split
  · rfl
  · split
    · rename_i hElig
      have ⟨hUnif, hAlias⟩ := checkInnerEligible_sound hElig
      exact inner_loop_vec_with_tail_sound alu flags cfg env initRegs start trip m
        hStrict hUnif hAlias
    · rfl

/-- Specification of one outer-loop iteration's inner loop (supporting rectangular
    as well as triangular/row-strided multi-block loop nests). -/
structure OuterIterSpec where
  cfg : InnerCfg
  env : LoopEnv
  initRegs : ScalarRegs
  start : Nat
  trip : Nat

/-- Complete outer+inner multi-block loop nest under optimization flags `flags`. -/
structure LoopNest where
  outerTrip : Nat
  iterSpec : Nat → OuterIterSpec
  flags : OptFlags

/-- Execute the original scalar loop nest for `count` outer iterations starting at `oStart`. -/
def execLoopNestScalarAux (alu : Ieee754Alu) (nest : LoopNest) :
    Nat → Nat → Mem → Option Mem
  | _, 0, m => some m
  | oStart, n + 1, m =>
      let sp := nest.iterSpec oStart
      (execInnerLoopScalar alu sp.cfg sp.env sp.initRegs sp.start sp.trip m).bind fun m' =>
        execLoopNestScalarAux alu nest (oStart + 1) n m'

def execLoopNestScalar (alu : Ieee754Alu) (nest : LoopNest) (m : Mem) : Option Mem :=
  execLoopNestScalarAux alu nest 0 nest.outerTrip m

/-- Execute the AVX2-vectorized loop nest (with scalar tail remainder and `@cryptosafe`
    skip) for `count` outer iterations starting at `oStart`. -/
def execLoopNestOptAux (alu : Ieee754Alu) (nest : LoopNest) :
    Nat → Nat → Mem → Option Mem
  | _, 0, m => some m
  | oStart, n + 1, m =>
      let sp := nest.iterSpec oStart
      let li := vectorizeInner nest.flags sp.cfg sp.start sp.trip
      (execLoweredInner alu li sp.env sp.initRegs sp.start sp.trip m).bind fun m' =>
        execLoopNestOptAux alu nest (oStart + 1) n m'

def execLoopNestOpt (alu : Ieee754Alu) (nest : LoopNest) (m : Mem) : Option Mem :=
  execLoopNestOptAux alu nest 0 nest.outerTrip m

theorem execLoopNestOptAux_eq_scalar (alu : Ieee754Alu) (nest : LoopNest)
    (hStrict : nest.flags.approx = false) :
    ∀ (count oStart : Nat) (m : Mem),
      execLoopNestOptAux alu nest oStart count m =
      execLoopNestScalarAux alu nest oStart count m
  | 0, _, _ => rfl
  | count + 1, oStart, m => by
      simp only [execLoopNestOptAux, execLoopNestScalarAux]
      rw [vectorizeInner_sound alu nest.flags _ _ _ _ _ m hStrict]
      cases execInnerLoopScalar alu (nest.iterSpec oStart).cfg (nest.iterSpec oStart).env
              (nest.iterSpec oStart).initRegs (nest.iterSpec oStart).start
              (nest.iterSpec oStart).trip m with
      | none => rfl
      | some m' =>
          simp only [Option.bind_some]
          exact execLoopNestOptAux_eq_scalar alu nest hStrict count (oStart + 1) m'

/-- MAIN THEOREM 1 (End-to-End Multi-Block Inner-Loop Nest Soundness):
    For any multi-block loop nest under strict IEEE (`approx = false`) and any initial
    memory `m`:
    1. Every outer iteration's lowered inner loop emits zero FMA instructions;
    2. If `cryptosafe = true`, every outer iteration skips vectorization (zero AVX2 ops);
    3. Executing the vectorized loop nest (with 4-wide AVX2 main loop + scalar tail
       remainder) is bit-for-bit identical in final `Option Mem` to scalar execution! -/
theorem avx2_inner_loop_nest_sound (alu : Ieee754Alu) (nest : LoopNest) (m : Mem)
    (hStrict : nest.flags.approx = false) :
    execLoopNestOpt alu nest m = execLoopNestScalar alu nest m ∧
    (∀ o, loweredUsesFma (vectorizeInner nest.flags (nest.iterSpec o).cfg
            (nest.iterSpec o).start (nest.iterSpec o).trip) = false) ∧
    (nest.flags.cryptosafe = true →
      ∀ o, loweredUsesAvx2 (vectorizeInner nest.flags (nest.iterSpec o).cfg
            (nest.iterSpec o).start (nest.iterSpec o).trip) = false) := by
  refine ⟨execLoopNestOptAux_eq_scalar alu nest hStrict nest.outerTrip 0 m, ?_, ?_⟩
  · intro o
    exact strict_ieee_emits_no_fma nest.flags _ _ _ hStrict
  · intro hCrypto o
    exact cryptosafe_emits_no_avx2 nest.flags _ _ _ hCrypto

theorem execLoopNestOptAux_cryptosafe_eq_scalar (alu : Ieee754Alu) (nest : LoopNest)
    (hCrypto : nest.flags.cryptosafe = true) :
    ∀ (count oStart : Nat) (m : Mem),
      execLoopNestOptAux alu nest oStart count m =
      execLoopNestScalarAux alu nest oStart count m
  | 0, _, _ => rfl
  | count + 1, oStart, m => by
      simp only [execLoopNestOptAux, execLoopNestScalarAux]
      rw [cryptosafe_always_skips nest.flags _ _ _ hCrypto]
      simp only [execLoweredInner]
      cases execInnerLoopScalar alu (nest.iterSpec oStart).cfg (nest.iterSpec oStart).env
              (nest.iterSpec oStart).initRegs (nest.iterSpec oStart).start
              (nest.iterSpec oStart).trip m with
      | none => rfl
      | some m' =>
          simp only [Option.bind_some]
          exact execLoopNestOptAux_cryptosafe_eq_scalar alu nest hCrypto count (oStart + 1) m'

/-- MAIN THEOREM 2 (`@cryptosafe` Dominance Soundness):
    When `cryptosafe = true`, even if `approx = true` is also set, the pass skips
    vectorization on every outer iteration, emits zero AVX2 and zero FMA instructions,
    and preserves exact scalar semantics! -/
theorem avx2_inner_loop_nest_cryptosafe_sound (alu : Ieee754Alu) (nest : LoopNest) (m : Mem)
    (hCrypto : nest.flags.cryptosafe = true) :
    execLoopNestOpt alu nest m = execLoopNestScalar alu nest m ∧
    (∀ o, loweredUsesAvx2 (vectorizeInner nest.flags (nest.iterSpec o).cfg
            (nest.iterSpec o).start (nest.iterSpec o).trip) = false) ∧
    (∀ o, loweredUsesFma (vectorizeInner nest.flags (nest.iterSpec o).cfg
            (nest.iterSpec o).start (nest.iterSpec o).trip) = false) := by
  refine ⟨execLoopNestOptAux_cryptosafe_eq_scalar alu nest hCrypto nest.outerTrip 0 m, ?_, ?_⟩
  · intro o
    exact cryptosafe_emits_no_avx2 nest.flags _ _ _ hCrypto
  · intro o
    exact cryptosafe_emits_no_fma nest.flags _ _ _ hCrypto

/-! ============================================================================
    Part 5: Concrete Executable IEEE-754 Binary64 RNE Evaluator &
            Fail-Closed Negative-Control Counterexample Theorems (`decide`)
    ============================================================================ -/

/-- Exact IEEE-754 binary64 round-to-nearest-even (RNE) rounding of `num * 2^(-scale)`
    for `num > 0` into a canonical normal binary64 bit pattern.
    Used strictly to ground concrete IEEE-754 counterexamples with zero axioms. -/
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

/-- Exact signed IEEE-754 binary64 RNE rounding of `num * 2^(-scale)`. -/
def roundIntDyadicRNE (num : Int) (scale : Nat) : F64Bits :=
  if num = 0 then
    0x0000000000000000#64
  else if num > 0 then
    roundPosDyadicRNE num.toNat scale
  else
    BitVec.ofNat 64 (2 ^ 63) ||| roundPosDyadicRNE (-num).toNat scale

/-- Decode a normal finite `F64Bits` (or `±0.0`) into `(signedSig, biasedExp)` representing
    `signedSig * 2^(biasedExp - 1075)`. -/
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

/-- Exact IEEE-754 binary64 RNE subtraction on normal finite numbers and `±0.0`. -/
def ieeeFsubNormal (a b : F64Bits) : F64Bits :=
  ieeeFaddNormal a (b ^^^ BitVec.ofNat 64 (2 ^ 63))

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

/-- Exact IEEE-754 binary64 single-rounding fused multiply-add `fma(a, b, c)`. -/
def ieeeFmaNormal (a b c : F64Bits) : F64Bits :=
  let (sa, ea) := decodeNormalF64 a
  let (sb, eb) := decodeNormalF64 b
  let (sc, ec) := decodeNormalF64 c
  if sa = 0 ∨ sb = 0 then c
  else if sc = 0 then ieeeFmulNormal a b
  else
    let prod := sa * sb
    let eProd := ea + eb           -- value = prod * 2^(eProd - 2150)
    let eC := ec + 1075            -- value = sc * 2^(eC - 2150)
    let minE := min eProd eC
    let num := prod * Int.ofNat (2 ^ (eProd - minE)) + sc * Int.ofNat (2 ^ (eC - minE))
    if minE ≤ 2150 then
      roundIntDyadicRNE num (2150 - minE)
    else
      roundIntDyadicRNE (num * Int.ofNat (2 ^ (minE - 2150))) 0

/-- Concrete executable IEEE-754 binary64 ALU instance. -/
def concreteIeeeAlu : Ieee754Alu :=
  { fadd := ieeeFaddNormal
  , fsub := ieeeFsubNormal
  , fmul := ieeeFmulNormal
  , fma  := ieeeFmaNormal }

/-- Common exact IEEE-754 binary64 bit constants for concrete witnesses. -/
def F64_ZERO : F64Bits := 0x0000000000000000#64  -- +0.0
def F64_ONE  : F64Bits := 0x3FF0000000000000#64  -- 1.0
def F64_TWO  : F64Bits := 0x4000000000000000#64  -- 2.0
def F64_THREE : F64Bits := 0x4008000000000000#64 -- 3.0
def F64_FOUR : F64Bits := 0x4010000000000000#64  -- 4.0
def F64_FIVE : F64Bits := 0x4014000000000000#64  -- 5.0
def F64_ONE_PLUS_EPS : F64Bits := 0x3FF0000000000001#64    -- 1 + 2^-52
def F64_NEG_ONE_PLUS_2EPS : F64Bits := 0xBFF0000000000002#64 -- -(1 + 2^-51)
def F64_TWO_POW_NEG104 : F64Bits := 0x3970000000000000#64  -- 2^-104
def F64_TWO_POW_53 : F64Bits := 0x4340000000000000#64      -- 2^53
def F64_NEG_TWO_POW_53 : F64Bits := 0xC340000000000000#64  -- -2^53

def zeroRegs : ScalarRegs := fun _ => F64_ZERO

def uniformEnv (flag : Bool) : LoopEnv :=
  { invCond := fun _ => flag, laneCond := fun _ _ => false }

/-! --- Negative Control 1: Dropping Strict-IEEE Non-Contraction (FMA without `@approx`) --- -/

/-- Exact IEEE-754 binary64 witness:
    `(1 + 2^-52) * (1 + 2^-52) + (-(1 + 2^-51))`:
    - Strict `vmulpd` + `vaddpd` (two roundings): rounds product to `1 + 2^-51`, adds `-(1 + 2^-51)` -> `+0.0`.
    - FMA `vfmadd231pd` (single rounding): exact `1 + 2^-51 + 2^-104 - (1 + 2^-51)` -> `2^-104`. -/
theorem neg_ctrl_fma_without_approx_values :
    concreteIeeeAlu.fadd (concreteIeeeAlu.fmul F64_ONE_PLUS_EPS F64_ONE_PLUS_EPS)
      F64_NEG_ONE_PLUS_2EPS = F64_ZERO ∧
    concreteIeeeAlu.fma F64_ONE_PLUS_EPS F64_ONE_PLUS_EPS
      F64_NEG_ONE_PLUS_2EPS = F64_TWO_POW_NEG104 ∧
    F64_ZERO ≠ F64_TWO_POW_NEG104 := by
  decide

/-- Concrete inner-loop program computing `dst[i] = a[i] * b[i] + c[i]` via `mulAdd`. -/
def mulAddTestCfg : InnerCfg :=
  { blocks :=
      [ { instrs :=
            [ .loadIdx 0 0      -- a[i]
            , .loadIdx 1 4      -- b[i]
            , .loadIdx 2 8      -- c[i]
            , .mulAdd 3 4 0 1 2 -- tmp(4) := a*b; dst(3) := tmp + c
            , .storeIdx 12 3    -- dst[i] := r3
            ]
        , term := .exit } ]
  , entry := 0
  , fuel := 2 }

def mulAddTestMem : Mem :=
  [ F64_ONE_PLUS_EPS, F64_ONE_PLUS_EPS, F64_ONE_PLUS_EPS, F64_ONE_PLUS_EPS
  , F64_ONE_PLUS_EPS, F64_ONE_PLUS_EPS, F64_ONE_PLUS_EPS, F64_ONE_PLUS_EPS
  , F64_NEG_ONE_PLUS_2EPS, F64_NEG_ONE_PLUS_2EPS, F64_NEG_ONE_PLUS_2EPS, F64_NEG_ONE_PLUS_2EPS
  , F64_ZERO, F64_ZERO, F64_ZERO, F64_ZERO ]

/-- Negative Control 1 (End-to-End): Enabling FMA contraction (`approx = true`) diverges
    from strict-IEEE scalar execution on `mulAddTestCfg`, proving that dropping the
    `flags.approx = false` precondition breaks bit-exact soundness. -/
theorem neg_ctrl_fma_without_approx_diverges :
    execInnerLoopVecWithTail concreteIeeeAlu mulAddTestCfg
      (lowerCfg { approx := true, cryptosafe := false } mulAddTestCfg)
      (uniformEnv true) zeroRegs 0 4 mulAddTestMem ≠
    execInnerLoopScalar concreteIeeeAlu mulAddTestCfg
      (uniformEnv true) zeroRegs 0 4 mulAddTestMem := by
  decide

/-- Universal refutation: FMA-contracted lowering is NOT bit-for-bit sound in general. -/
theorem neg_ctrl_fma_not_generally_sound :
    ¬ (∀ (alu : Ieee754Alu) (cfg : InnerCfg) (env : LoopEnv) (m : Mem),
        execInnerLoopVecWithTail alu cfg
          (lowerCfg { approx := true, cryptosafe := false } cfg) env zeroRegs 0 4 m =
        execInnerLoopScalar alu cfg env zeroRegs 0 4 m) := by
  intro hAll
  exact neg_ctrl_fma_without_approx_diverges
    (hAll concreteIeeeAlu mulAddTestCfg (uniformEnv true) mulAddTestMem)

/-! --- Negative Control 2: Dropping Non-Aliasing (Shifted Overlap / Loop-Carried RAW) --- -/

/-- Shifted-overlap loop `mem[i + 1] = mem[i] + 1.0` (`dstBase = 1`, `srcBase = 0`, distance 1 RAW).
    Scalar propagates `+1.0` across consecutive elements (`1, 2, 3, 4, 5`);
    4-wide AVX2 loads all 4 old values before storing (`1, 2, 1, 1, 1`). -/
def shiftedAliasCfg : InnerCfg :=
  { blocks :=
      [ { instrs :=
            [ .loadIdx 0 0
            , .loadConst 1 F64_ONE
            , .fadd 2 0 1
            ]
        , term := .goto 1 }
      , { instrs :=
            [ .storeIdx 1 2 ]
        , term := .exit } ]
  , entry := 0
  , fuel := 4 }

def shiftedAliasMem : Mem :=
  [ F64_ONE, F64_ZERO, F64_ZERO, F64_ZERO, F64_ZERO ]

/-- Negative Control 2: Dropping the non-aliasing precondition breaks soundness on a
    shifted-overlap multi-block loop, and `checkInnerEligible` correctly rejects it. -/
theorem neg_ctrl_shifted_alias_breaks_soundness :
    checkInnerEligible shiftedAliasCfg 0 4 = false ∧
    execInnerLoopVecWithTail concreteIeeeAlu shiftedAliasCfg
      (lowerCfg { approx := false, cryptosafe := false } shiftedAliasCfg)
      (uniformEnv true) zeroRegs 0 4 shiftedAliasMem ≠
    execInnerLoopScalar concreteIeeeAlu shiftedAliasCfg
      (uniformEnv true) zeroRegs 0 4 shiftedAliasMem := by
  decide

/-! --- Negative Control 3: Dropping Broadcast-Slot Non-Aliasing --- -/

/-- Broadcast-aliasing loop `mem[i] = mem[i] + mem[1]` (`dstBase = 0`, `bcastAddr = 1`).
    Scalar updates `mem[1]` on iteration 1 so iterations 2 and 3 read the updated `mem[1]`;
    4-wide AVX2 broadcasts the original `mem[1]` before storing! -/
def broadcastAliasCfg : InnerCfg :=
  { blocks :=
      [ { instrs :=
            [ .loadIdx 0 0
            , .loadInv 1 1
            , .fadd 2 0 1
            , .storeIdx 0 2 ]
        , term := .exit } ]
  , entry := 0
  , fuel := 2 }

def broadcastAliasMem : Mem :=
  [ F64_ONE, F64_ONE, F64_ONE, F64_ONE ]

/-- Negative Control 3: Dropping the broadcast non-aliasing precondition breaks soundness,
    and `checkInnerEligible` correctly rejects it. -/
theorem neg_ctrl_broadcast_alias_breaks_soundness :
    checkInnerEligible broadcastAliasCfg 0 4 = false ∧
    execInnerLoopVecWithTail concreteIeeeAlu broadcastAliasCfg
      (lowerCfg { approx := false, cryptosafe := false } broadcastAliasCfg)
      (uniformEnv true) zeroRegs 0 4 broadcastAliasMem ≠
    execInnerLoopScalar concreteIeeeAlu broadcastAliasCfg
      (uniformEnv true) zeroRegs 0 4 broadcastAliasMem := by
  decide

/-! --- Negative Control 4: Dropping Scalar Tail Remainder (`N = 5`, `N % 4 = 1`) --- -/

/-- Simple non-aliasing loop `mem[i] = mem[i] + 1.0`. -/
def incCfg : InnerCfg :=
  { blocks :=
      [ { instrs :=
            [ .loadIdx 0 0
            , .loadConst 1 F64_ONE
            , .fadd 2 0 1
            , .storeIdx 0 2 ]
        , term := .exit } ]
  , entry := 0
  , fuel := 2 }

def tailTestMem : Mem :=
  [ F64_ONE, F64_ONE, F64_ONE, F64_ONE, F64_ONE ]

/-- Negative Control 4: Running only the 4-wide AVX2 main loop (`5 / 4 = 1` chunk) WITHOUT
    the scalar tail remainder leaves element 4 un-incremented, diverging from scalar `N = 5`. -/
theorem neg_ctrl_missing_tail_breaks_soundness :
    execInnerLoopAvx2Main concreteIeeeAlu
      (lowerCfg { approx := false, cryptosafe := false } incCfg)
      (uniformEnv true) zeroRegs 0 (5 / 4) tailTestMem ≠
    execInnerLoopScalar concreteIeeeAlu incCfg
      (uniformEnv true) zeroRegs 0 5 tailTestMem := by
  decide

/-! --- Negative Control 5: Dropping Multi-Block Uniform-Branch Precondition --- -/

/-- Multi-block inner loop with a lane-dependent branch (`branchLane`):
    even lanes execute block 1 (`+ 1.0`), odd lanes execute block 2 (`+ 2.0`),
    then both merge at block 3 (`storeIdx 0`). -/
def divergentBranchCfg : InnerCfg :=
  { blocks :=
      [ { instrs := [ .loadIdx 0 0 ]
        , term := .branchLane 0 1 2 }
      , { instrs := [ .loadConst 1 F64_ONE, .fadd 2 0 1 ]
        , term := .goto 3 }
      , { instrs := [ .loadConst 1 F64_TWO, .fadd 2 0 1 ]
        , term := .goto 3 }
      , { instrs := [ .storeIdx 0 2 ]
        , term := .exit } ]
  , entry := 0
  , fuel := 5 }

/-- Unsoundly forcing uniform vectorization on a `branchLane` CFG by replacing
    `branchLane` with `branchInv` (using lane 0's decision for all 4 lanes). -/
def unsoundForceUniformCfg (cfg : InnerCfg) : InnerCfg :=
  { cfg with
    blocks := cfg.blocks.map fun b =>
      match b.term with
      | .branchLane cid t e => { b with term := .branchInv cid t e }
      | _ => b }

def parityEnv : LoopEnv :=
  { invCond := fun _ => true
  , laneCond := fun _ idx => idx % 2 == 0 }

def divergentMem : Mem :=
  [ F64_ONE, F64_ONE, F64_ONE, F64_ONE ]

/-- Negative Control 5: Dropping `UniformCfg` (forcing a lane-divergent multi-block inner
    loop into uniform 4-wide AVX2 execution) diverges from scalar execution, and
    `checkInnerEligible` correctly rejects `divergentBranchCfg`. -/
theorem neg_ctrl_divergent_branch_breaks_soundness :
    checkInnerEligible divergentBranchCfg 0 4 = false ∧
    execInnerLoopVecWithTail concreteIeeeAlu (unsoundForceUniformCfg divergentBranchCfg)
      (lowerCfg { approx := false, cryptosafe := false } (unsoundForceUniformCfg divergentBranchCfg))
      parityEnv zeroRegs 0 4 divergentMem ≠
    execInnerLoopScalar concreteIeeeAlu divergentBranchCfg
      parityEnv zeroRegs 0 4 divergentMem := by
  decide

/-! --- Negative Control 6: Dropping `@cryptosafe` Skip Precondition --- -/

/-- Buggy vectorization pass that forgets to check `flags.cryptosafe`. -/
def buggyVectorizeWithoutCryptosafe (flags : OptFlags) (cfg : InnerCfg)
    (start trip : Nat) : LoweredInner :=
  if checkInnerEligible cfg start trip then
    .avx2WithTail cfg (lowerCfg flags cfg)
  else
    .scalar cfg

/-- Negative Control 6: Dropping the `@cryptosafe` skip guard causes a `@cryptosafe`
    inner loop to emit AVX2 vector instructions (`loweredUsesAvx2 = true`), violating
    the `@cryptosafe` invariant, whereas `vectorizeInner` keeps `loweredUsesAvx2 = false`. -/
theorem neg_ctrl_dropping_cryptosafe_emits_avx2 :
    loweredUsesAvx2 (buggyVectorizeWithoutCryptosafe
      { approx := false, cryptosafe := true } incCfg 0 4) = true ∧
    loweredUsesAvx2 (vectorizeInner
      { approx := false, cryptosafe := true } incCfg 0 4) = false := by
  decide

/-! --- Negative Control 7: Dropping 4-Wide Bounds Safety (`len = 3 < 4`) --- -/

def shortMem3 : Mem := [ F64_ONE, F64_TWO, F64_THREE ]

/-- Negative Control 7: Attempting 1 chunk of 4-wide `vmovupd` on a 3-element buffer
    traps (`none`), whereas scalar execution over `trip = 3` succeeds (`some _`). -/
theorem neg_ctrl_oob_vmovupd_traps :
    execInnerLoopAvx2Main concreteIeeeAlu
      (lowerCfg { approx := false, cryptosafe := false } incCfg)
      (uniformEnv true) zeroRegs 0 1 shortMem3 = none ∧
    (execInnerLoopScalar concreteIeeeAlu incCfg
      (uniformEnv true) zeroRegs 0 3 shortMem3).isSome = true := by
  decide

/-! --- Negative Control 8: Dropping Strict Left-to-Right Addition Order --- -/

/-- Negative Control 8: Reassociating `(-2^53 + 2^53) + 1.0` to `-2^53 + (2^53 + 1.0)`
    under IEEE-754 binary64 RNE produces `1.0 ≠ 0.0`, proving strict left-to-right
    order must be preserved without `@approx`. -/
theorem neg_ctrl_reassoc_breaks_strict_ieee :
    concreteIeeeAlu.fadd (concreteIeeeAlu.fadd F64_NEG_TWO_POW_53 F64_TWO_POW_53) F64_ONE =
      F64_ONE ∧
    concreteIeeeAlu.fadd F64_NEG_TWO_POW_53 (concreteIeeeAlu.fadd F64_TWO_POW_53 F64_ONE) =
      F64_ZERO ∧
    F64_ONE ≠ F64_ZERO := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked End-to-End Multi-Block Loop Nest Witnesses
    ============================================================================ -/

/-- Realistic 4-block diamond inner-loop CFG for a 2D row-strided affine kernel:
    - Block 0 (header): load `x[row + j]`, branch on loop-invariant mode flag `condId = 0`.
    - Block 1 (`then` branch): load broadcast scalar `alpha` from `bcastAddr`, load `y[row + j]`,
      compute `mulAdd`: `y[row + j] + alpha * x[row + j]` (strict `vmulpd + vaddpd`).
    - Block 2 (`else` branch): load `y[row + j]`, compute `y[row + j] - x[row + j]`.
    - Block 3 (merge/latch): store result to `dst[row + j]` and exit. -/
def diamondInnerCfg (xBase yBase dstBase bcastAddr : Nat) : InnerCfg :=
  { blocks :=
      [ { instrs := [ .loadIdx 0 xBase ]
        , term := .branchInv 0 1 2 }
      , { instrs :=
            [ .loadInv 1 bcastAddr
            , .loadIdx 2 yBase
            , .mulAdd 3 4 1 0 2 ]
        , term := .goto 3 }
      , { instrs :=
            [ .loadIdx 2 yBase
            , .fsub 3 2 0 ]
        , term := .goto 3 }
      , { instrs := [ .storeIdx dstBase 3 ]
        , term := .exit } ]
  , entry := 0
  , fuel := 5 }

/-- 2-row outer-loop nest (`outerTrip = 2`, `innerTrip = 5 = 4 * 1 + 1` per row, exercising
    both the 4-wide AVX2 main chunk and the 1-element scalar tail remainder on each row,
    with row 0 taking the `then` (`mulAdd`) branch and row 1 taking the `else` (`fsub`) branch!).
    Memory layout (32 words):
      - `x`:   `[0..9]`   (row 0: `[0..4]`, row 1: `[5..9]`)
      - `y`:   `[10..19]` (row 0: `[10..14]`, row 1: `[15..19]`)
      - `dst`: `[20..29]` (row 0: `[20..24]`, row 1: `[25..29]`)
      - `alpha`: `[30]` (broadcast scalar `2.0`) -/
def sample2DNest (flags : OptFlags) : LoopNest :=
  { outerTrip := 2
  , iterSpec := fun o =>
      { cfg := diamondInnerCfg (o * 5) (10 + o * 5) (20 + o * 5) 30
      , env := uniformEnv (o == 0)
      , initRegs := zeroRegs
      , start := 0
      , trip := 5 }
  , flags := flags }

def sample2DMem : Mem :=
  -- x (10 words)
  [ F64_ONE, F64_TWO, F64_THREE, F64_FOUR, F64_FIVE
  , F64_ONE, F64_ONE, F64_ONE, F64_ONE, F64_ONE
  -- y (10 words)
  , F64_ONE, F64_ONE, F64_ONE, F64_ONE, F64_ONE
  , F64_FIVE, F64_FOUR, F64_THREE, F64_TWO, F64_ONE
  -- dst (10 words, initialized to 0.0)
  , F64_ZERO, F64_ZERO, F64_ZERO, F64_ZERO, F64_ZERO
  , F64_ZERO, F64_ZERO, F64_ZERO, F64_ZERO, F64_ZERO
  -- alpha (word 30 = 2.0)
  , F64_TWO ]

/-- Witness 1: Both outer rows of `sample2DNest` pass `checkInnerEligible`, emit AVX2
    (not scalar fallback), emit zero FMA instructions, and produce the exact bit-for-bit
    identical 31-word memory as scalar execution (covering `N = 5 = 4 * 1 + 1` with tail)! -/
theorem witness_2d_diamond_nest_strict_avx2 :
    checkInnerEligible ((sample2DNest { approx := false, cryptosafe := false }).iterSpec 0).cfg 0 5 = true ∧
    checkInnerEligible ((sample2DNest { approx := false, cryptosafe := false }).iterSpec 1).cfg 0 5 = true ∧
    loweredUsesAvx2 (vectorizeInner { approx := false, cryptosafe := false }
      ((sample2DNest { approx := false, cryptosafe := false }).iterSpec 0).cfg 0 5) = true ∧
    loweredUsesFma (vectorizeInner { approx := false, cryptosafe := false }
      ((sample2DNest { approx := false, cryptosafe := false }).iterSpec 0).cfg 0 5) = false ∧
    execLoopNestOpt concreteIeeeAlu (sample2DNest { approx := false, cryptosafe := false }) sample2DMem =
      execLoopNestScalar concreteIeeeAlu (sample2DNest { approx := false, cryptosafe := false }) sample2DMem := by
  decide

/-- Witness 2: Under `@cryptosafe` (even with `approx = true`), `sample2DNest` skips
    vectorization on both outer rows (zero AVX2, zero FMA) and matches scalar bit-for-bit. -/
theorem witness_2d_diamond_nest_cryptosafe_skip :
    loweredUsesAvx2 (vectorizeInner { approx := true, cryptosafe := true }
      ((sample2DNest { approx := true, cryptosafe := true }).iterSpec 0).cfg 0 5) = false ∧
    loweredUsesFma (vectorizeInner { approx := true, cryptosafe := true }
      ((sample2DNest { approx := true, cryptosafe := true }).iterSpec 0).cfg 0 5) = false ∧
    execLoopNestOpt concreteIeeeAlu (sample2DNest { approx := true, cryptosafe := true }) sample2DMem =
      execLoopNestScalar concreteIeeeAlu (sample2DNest { approx := true, cryptosafe := true }) sample2DMem := by
  decide

/-- Witness 3: All remainder classes `trip ∈ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}` match scalar
    execution bit-for-bit under `incCfg`. -/
theorem witness_all_tail_remainders :
    let flags : OptFlags := { approx := false, cryptosafe := false }
    let mem9 : Mem := [ F64_ONE, F64_TWO, F64_THREE, F64_FOUR, F64_FIVE,
                        F64_ONE, F64_TWO, F64_THREE, F64_FOUR ]
    (List.range 10).all (fun trip =>
      execLoweredInner concreteIeeeAlu (vectorizeInner flags incCfg 0 trip)
        (uniformEnv true) zeroRegs 0 trip mem9 ==
      execInnerLoopScalar concreteIeeeAlu incCfg
        (uniformEnv true) zeroRegs 0 trip mem9) = true := by
  decide

end ZedVerify.Avx2InnerLoopNestSound
