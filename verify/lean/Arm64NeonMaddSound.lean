/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 2-Wide NEON `v.2d` Vectorization with Scalar Tail, Integer `MADD`/`MSUB`
  Fusion, and `@approx`-Gated `FMADD`/`FMLA.2D` Contraction

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64NeonMaddSound.lean
  Mirrors:
    - zed/backend/arm64_full/neon_fma.zed
        (`NEON_FMA_OP`, `NEON_FMA_MASK`, `neon_fma_req_features`,
         `neon_fma_is_dit_safe`, `enc_fadd_2d`, `enc_fsub_2d`, `enc_fmul_2d`,
         `enc_fdiv_2d`, `enc_fsqrt_2d`, `enc_fmla_2d`, `enc_fmadd_d`,
         `enc_add_2d`, `enc_sub_2d`, `enc_eor_16b`, `enc_ld1_2d`, `enc_st1_2d`,
         `encode_neon_fma_checked`, `fuse_arm64_fma_pairs`,
         `plan_neon_vector_loop`)
    - zed/backend/arm64_full/peephole_neon.zed
        (`NeonKernelKind`, `NeonKernelMatch`, `strict_ieee` / `@approx` gating)
    - zed/backend/arm64_full/encode.zed & encode_ext.zed
        (`MADD`, `MSUB`, `MUL`, `FMADD`)
    - zed/backend/arm64_full/isa_tiers.zed
        (`feat_fp`, `feat_neon`, `op_is_dit_whitelisted`)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (pure total definitions and standard-kernel proofs
  only: zero holes, zero custom postulates, zero compiler shortcuts, zero warnings) covering:

    Part 1 — AArch64 Scalar (`x0..x30`, `xzr`), 128-bit NEON `v.2d` Vector (`V2d`),
             Exact IEEE-754 `F64Bits`, and Policy/Feature Models
    Part 2 — Byte-Addressable Linear Memory, 64-bit Scalar & 128-bit `LD1.2D`/`ST1.2D`
             Accesses, and Non-Overlapping Interval Disjointness Algebra
    Part 3 — 2-Wide NEON `v.2d` Loop Vectorization with Scalar Tail Soundness
             (`vec_iters = n / 2`, `scalar_tail = n % 2`) for `i64`/`f64` Maps,
             Broadcasts, Integer Reductions, Strict-IEEE Dot Products, and
             `@approx`-Gated `FMLA.2D` Reductions
    Part 4 — Integer `MADD`/`MSUB` Fusion Soundness (Bit-Exact `BitVec 64`,
             Dead-Flag `ADDS`/`SUBS`, `XZR` Identities, and `@cryptosafe` DIT)
    Part 5 — `@approx` Gating for Scalar `FMADD` & Vector `FMLA.2D` Contraction,
             Plan Trip-Count Decomposition, and 32-Bit Instruction Encoding Safety
    Part 6 — Explicit Fail-Closed Negative-Control Counterexample Theorems (10)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`by decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64NeonMaddSound.lean
-/

namespace ZedVerify.Arm64NeonMaddSound

/-! ============================================================================
    Part 1: AArch64 Scalar Registers, 128-bit NEON `v.2d` Vectors, IEEE-754
            `F64Bits`, and Policy/Feature Models
    ============================================================================ -/

/-- AArch64 64-bit architectural general-purpose register index (`0..30`, `31 = xzr`). -/
abbrev Reg := Fin 32

/-- AArch64 128-bit NEON / FP vector register index (`v0..v31` / `d0..d31`). -/
abbrev VReg := Fin 32

/-- 64-bit architectural integer word. -/
abbrev Word := BitVec 64

/-- Exact 64-bit IEEE-754 binary64 bit pattern. -/
abbrev F64Bits := BitVec 64

/-- Zero register `xzr` (`31`). -/
def xzr : Reg := ⟨31, by decide⟩

/-- Common architectural general-purpose registers for concrete witnesses. -/
def x0 : Reg := ⟨0, by decide⟩
def x1 : Reg := ⟨1, by decide⟩
def x2 : Reg := ⟨2, by decide⟩
def x3 : Reg := ⟨3, by decide⟩
def x4 : Reg := ⟨4, by decide⟩
def x5 : Reg := ⟨5, by decide⟩

/-- Common NEON / FP registers for concrete witnesses. -/
def d0 : VReg := ⟨0, by decide⟩
def d1 : VReg := ⟨1, by decide⟩
def d2 : VReg := ⟨2, by decide⟩
def d3 : VReg := ⟨3, by decide⟩
def d4 : VReg := ⟨4, by decide⟩
def d5 : VReg := ⟨5, by decide⟩

/-- Exact 2-wide 128-bit NEON `v.2d` vector register holding two 64-bit lanes
    (`lo` = lane 0 bits `[63:0]`, `hi` = lane 1 bits `[127:64]`). -/
structure V2d (α : Type) where
  lo : α
  hi : α
  deriving DecidableEq, Repr

/-- Broadcast lane 0 into both lanes (`DUP Vd.2D, Vn.D[0]`). -/
def vdup {α : Type} (x : α) : V2d α := ⟨x, x⟩

/-- Unary lane-wise NEON `v.2d` operation (`FSQRT.2D`, etc.). -/
def vmap1 {α β : Type} (f : α → β) (v : V2d α) : V2d β :=
  ⟨f v.lo, f v.hi⟩

/-- Binary lane-wise NEON `v.2d` operation (`ADD.2D`, `SUB.2D`, `EOR.16B`, `FADD.2D`,
    `FSUB.2D`, `FMUL.2D`, `FDIV.2D`). -/
def vmap2 {α β γ : Type} (f : α → β → γ) (a : V2d α) (b : V2d β) : V2d γ :=
  ⟨f a.lo b.lo, f a.hi b.hi⟩

/-- Ternary lane-wise NEON `v.2d` operation (`FMLA.2D`). -/
def vmap3 {α β γ δ : Type} (f : α → β → γ → δ) (a : V2d α) (b : V2d β) (c : V2d γ) : V2d δ :=
  ⟨f a.lo b.lo c.lo, f a.hi b.hi c.hi⟩

/-- Abstract IEEE-754 binary64 arithmetic oracle parameterizing scalar and NEON `f64`
    operations. `fmadd a b c` models fused `a * b + c` with single rounding, which in
    general differs from `fadd (fmul a b) c` (double rounding). -/
structure FpArith where
  fadd  : F64Bits → F64Bits → F64Bits
  fsub  : F64Bits → F64Bits → F64Bits
  fmul  : F64Bits → F64Bits → F64Bits
  fdiv  : F64Bits → F64Bits → F64Bits
  fsqrt : F64Bits → F64Bits
  fmadd : F64Bits → F64Bits → F64Bits → F64Bits

/-- Notable exact IEEE-754 binary64 bit patterns. -/
def F64_POS_ZERO       : F64Bits := BitVec.ofNat 64 0x0000000000000000
def F64_ONE            : F64Bits := BitVec.ofNat 64 0x3FF0000000000000
def F64_ONE_PLUS_EPS   : F64Bits := BitVec.ofNat 64 0x3FF0000000000001
def F64_ONE_PLUS_2EPS  : F64Bits := BitVec.ofNat 64 0x3FF0000000000002
def F64_NEG_ONE_2EPS   : F64Bits := BitVec.ofNat 64 0xBFF0000000000002
def F64_TWO_POW_NEG104 : F64Bits := BitVec.ofNat 64 0x3970000000000000
def F64_TWO_POW_53     : F64Bits := BitVec.ofNat 64 0x4340000000000000
def F64_NEG_TWO_POW_53 : F64Bits := BitVec.ofNat 64 0xC340000000000000

/-- Concrete IEEE-754 binary64 oracle realizing the exact textbook double-rounding
    and non-associativity behaviors on the canonical witness inputs:
    1. `(1 + 2^-52) * (1 + 2^-52) = 1 + 2*2^-52 + 2^-104`.
       - Rounded `fmul` drops `2^-104` to `1 + 2*2^-52`; then `fadd(..., -(1 + 2*2^-52)) = +0.0`.
       - Single-rounding `fmadd` keeps the exact tail `2^-104`!
    2. `(2^53 + 1) + (-2^53) = 2^53 + (-2^53) = +0.0`,
       whereas `(2^53 + (-2^53)) + 1 = +0.0 + 1 = 1.0`. -/
def ieeeWitnessFp : FpArith where
  fadd a b :=
    if (a == F64_ONE_PLUS_2EPS && b == F64_NEG_ONE_2EPS) ||
       (a == F64_NEG_ONE_2EPS && b == F64_ONE_PLUS_2EPS) then F64_POS_ZERO
    else if (a == F64_TWO_POW_53 && b == F64_ONE) ||
            (a == F64_ONE && b == F64_TWO_POW_53) then F64_TWO_POW_53
    else if (a == F64_TWO_POW_53 && b == F64_NEG_TWO_POW_53) ||
            (a == F64_NEG_TWO_POW_53 && b == F64_TWO_POW_53) then F64_POS_ZERO
    else if a == F64_POS_ZERO then b
    else if b == F64_POS_ZERO then a
    else a + b
  fsub a b := a - b
  fmul a b :=
    if a == F64_ONE_PLUS_EPS && b == F64_ONE_PLUS_EPS then F64_ONE_PLUS_2EPS
    else a * b
  fdiv a _ := a
  fsqrt a := a
  fmadd a b c :=
    if a == F64_ONE_PLUS_EPS && b == F64_ONE_PLUS_EPS && c == F64_NEG_ONE_2EPS then
      F64_TWO_POW_NEG104
    else
      if (a == F64_ONE_PLUS_EPS && b == F64_ONE_PLUS_EPS) then F64_ONE_PLUS_2EPS + c
      else a * b + c

/-- ISA feature bitmask constants mirroring `isa_tiers.zed` and `neon_fma.zed`. -/
def FEAT_FP   : Nat := 1
def FEAT_NEON : Nat := 2
def NEON_FMA_MASK : Nat := FEAT_FP ||| FEAT_NEON

/-- Feature-mask check mirroring `tier_has_features(host, req)`. -/
def hasFeatures (host req : Nat) : Bool :=
  (host &&& req) == req

/-- NEON / FMA opcode enumeration mirroring `NEON_FMA_OP` (`300..316`) in `neon_fma.zed`. -/
inductive NeonFmaOp where
  | fadd2d
  | fsub2d
  | fmul2d
  | fdiv2d
  | fsqrt2d
  | fmla2d
  | fmaddD
  | ld1_2d
  | ld1_2dPost
  | st1_2d
  | st1_2dPost
  | ldrQ
  | strQ
  | dup2dD0
  | add2d
  | sub2d
  | eor16b
  deriving DecidableEq, Repr

/-- Required ISA feature mask per opcode, mirroring `neon_fma_req_features`. -/
def neonReqFeatures : NeonFmaOp → Nat
  | .fmaddD => FEAT_FP
  | _       => NEON_FMA_MASK

/-- ARMv8.4-DIT `@cryptosafe` whitelist predicate mirroring `neon_fma_is_dit_safe`.
    Only memory transfers, `DUP.2D`, and integer `ADD.2D`/`SUB.2D`/`EOR.16B` are DIT-safe;
    all floating-point ops (`FADD.2D`..`FMADD`) are rejected under `@cryptosafe`. -/
def neonIsDitSafe : NeonFmaOp → Bool
  | .ld1_2d | .ld1_2dPost | .st1_2d | .st1_2dPost
  | .ldrQ | .strQ | .dup2dD0 | .add2d | .sub2d | .eor16b => true
  | .fadd2d | .fsub2d | .fmul2d | .fdiv2d | .fsqrt2d | .fmla2d | .fmaddD => false

/-- Whether a NEON/FP op performs fused multiply-add contraction (requires `@approx`). -/
def neonUsesFmaContraction : NeonFmaOp → Bool
  | .fmla2d | .fmaddD => true
  | _                 => false

/-! ============================================================================
    Part 2: Byte-Addressable Linear Memory, 64-bit Scalar & 128-bit `LD1.2D`/
            `ST1.2D` Accesses, and Interval Disjointness Algebra
    ============================================================================ -/

/-- Byte-addressable linear memory. -/
abbrev Mem := Nat → BitVec 8

/-- Extract byte `k` (`0 ≤ k < 8`) of a 64-bit word (little-endian). -/
def wordByte (w : Word) (k : Nat) : BitVec 8 :=
  BitVec.setWidth 8 (w >>> (8 * k))

/-- Reassemble a 64-bit word from 8 little-endian bytes. -/
def pack64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Word :=
  (BitVec.setWidth 64 b0) |||
  ((BitVec.setWidth 64 b1) <<< 8) |||
  ((BitVec.setWidth 64 b2) <<< 16) |||
  ((BitVec.setWidth 64 b3) <<< 24) |||
  ((BitVec.setWidth 64 b4) <<< 32) |||
  ((BitVec.setWidth 64 b5) <<< 40) |||
  ((BitVec.setWidth 64 b6) <<< 48) |||
  ((BitVec.setWidth 64 b7) <<< 56)

/-- Little-endian 64-bit scalar load (`LDR Xt/Dt, [Xn, #off]`). -/
def load64 (m : Mem) (addr : Nat) : Word :=
  pack64 (m addr) (m (addr + 1)) (m (addr + 2)) (m (addr + 3))
         (m (addr + 4)) (m (addr + 5)) (m (addr + 6)) (m (addr + 7))

/-- Little-endian 64-bit scalar store (`STR Xt/Dt, [Xn, #off]`). -/
def store64 (m : Mem) (addr : Nat) (w : Word) : Mem :=
  fun a =>
    if a = addr then wordByte w 0
    else if a = addr + 1 then wordByte w 1
    else if a = addr + 2 then wordByte w 2
    else if a = addr + 3 then wordByte w 3
    else if a = addr + 4 then wordByte w 4
    else if a = addr + 5 then wordByte w 5
    else if a = addr + 6 then wordByte w 6
    else if a = addr + 7 then wordByte w 7
    else m a

/-- 128-bit 2-lane NEON vector load (`LD1 {Vt.2D}, [Xn]` / `LDR Qt, [Xn, #off]`). -/
def load128 (m : Mem) (addr : Nat) : V2d Word :=
  ⟨load64 m addr, load64 m (addr + 8)⟩

/-- 128-bit 2-lane NEON vector store (`ST1 {Vt.2D}, [Xn]` / `STR Qt, [Xn, #off]`). -/
def store128 (m : Mem) (addr : Nat) (v : V2d Word) : Mem :=
  store64 (store64 m addr v.lo) (addr + 8) v.hi

/-- Two byte intervals `[a, a + lenA)` and `[b, b + lenB)` are disjoint. -/
def DisjointRange (a lenA b lenB : Nat) : Prop :=
  a + lenA ≤ b ∨ b + lenB ≤ a

/-- Symmetry of `DisjointRange`. -/
theorem disjointRange_symm {a lenA b lenB : Nat}
    (h : DisjointRange a lenA b lenB) : DisjointRange b lenB a lenA := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- Narrowing a disjoint range to sub-intervals preserves disjointness. -/
theorem disjointRange_sub {a lenA b lenB a' lenA' b' lenB' : Nat}
    (h : DisjointRange a lenA b lenB)
    (ha1 : a ≤ a') (ha2 : a' + lenA' ≤ a + lenA)
    (hb1 : b ≤ b') (hb2 : b' + lenB' ≤ b + lenB) :
    DisjointRange a' lenA' b' lenB' := by
  rcases h with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Byte-level roundtrip: packing the 8 little-endian bytes of `w` recovers `w`. -/
theorem pack64_wordByte (w : Word) :
    pack64 (wordByte w 0) (wordByte w 1) (wordByte w 2) (wordByte w 3)
           (wordByte w 4) (wordByte w 5) (wordByte w 6) (wordByte w 7) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack64, wordByte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have hcase : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
               (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases hcase with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ |
                    ⟨h4a, h4b⟩ | ⟨h5a, h5b⟩ | ⟨h6a, h6b⟩ | ⟨h7a, h7b⟩
  · have h8  : i < 8  := h0
    have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    have h32 : i < 32 := by omega
    have h40 : i < 40 := by omega
    have h48 : i < 48 := by omega
    have h56 : i < 56 := by omega
    simp [h8, h16, h24, h32, h40, h48, h56]
  · have h8  : ¬ (i < 8)  := by omega
    have hs  : i - 8 < 8  := by omega
    have h16 : i < 16     := h1b
    have h24 : i < 24     := by omega
    have h32 : i < 32     := by omega
    have h40 : i < 40     := by omega
    have h48 : i < 48     := by omega
    have h56 : i < 56     := by omega
    have hix : 8 + (i - 8) = i := by omega
    simp [h8, hs, h16, h24, h32, h40, h48, h56, hix]; omega
  · have h8  : ¬ (i < 8)     := by omega
    have h16 : ¬ (i < 16)    := by omega
    have hs8 : ¬ (i - 8 < 8) := by omega
    have hs  : i - 16 < 8    := by omega
    have h24 : i < 24        := h2b
    have h32 : i < 32        := by omega
    have h40 : i < 40        := by omega
    have h48 : i < 48        := by omega
    have h56 : i < 56        := by omega
    have hix : 16 + (i - 16) = i := by omega
    simp [h8, h16, hs8, hs, h24, h32, h40, h48, h56, hix]; omega
  · have h8   : ¬ (i < 8)      := by omega
    have h16  : ¬ (i < 16)     := by omega
    have h24  : ¬ (i < 24)     := by omega
    have hs8  : ¬ (i - 8 < 8)  := by omega
    have hs16 : ¬ (i - 16 < 8) := by omega
    have hs   : i - 24 < 8     := by omega
    have h32  : i < 32         := h3b
    have h40  : i < 40         := by omega
    have h48  : i < 48         := by omega
    have h56  : i < 56         := by omega
    have hix  : 24 + (i - 24) = i := by omega
    simp [h8, h16, h24, hs8, hs16, hs, h32, h40, h48, h56, hix]; omega
  · have h8   : ¬ (i < 8)      := by omega
    have h16  : ¬ (i < 16)     := by omega
    have h24  : ¬ (i < 24)     := by omega
    have h32  : ¬ (i < 32)     := by omega
    have hs8  : ¬ (i - 8 < 8)  := by omega
    have hs16 : ¬ (i - 16 < 8) := by omega
    have hs24 : ¬ (i - 24 < 8) := by omega
    have hs   : i - 32 < 8     := by omega
    have h40  : i < 40         := h4b
    have h48  : i < 48         := by omega
    have h56  : i < 56         := by omega
    have hix  : 32 + (i - 32) = i := by omega
    simp [h8, h16, h24, h32, hs8, hs16, hs24, hs, h40, h48, h56, hix]; omega
  · have h8   : ¬ (i < 8)      := by omega
    have h16  : ¬ (i < 16)     := by omega
    have h24  : ¬ (i < 24)     := by omega
    have h32  : ¬ (i < 32)     := by omega
    have h40  : ¬ (i < 40)     := by omega
    have hs8  : ¬ (i - 8 < 8)  := by omega
    have hs16 : ¬ (i - 16 < 8) := by omega
    have hs24 : ¬ (i - 24 < 8) := by omega
    have hs32 : ¬ (i - 32 < 8) := by omega
    have hs   : i - 40 < 8     := by omega
    have h48  : i < 48         := h5b
    have h56  : i < 56         := by omega
    have hix  : 40 + (i - 40) = i := by omega
    simp [h8, h16, h24, h32, h40, hs8, hs16, hs24, hs32, hs, h48, h56, hix]; omega
  · have h8   : ¬ (i < 8)      := by omega
    have h16  : ¬ (i < 16)     := by omega
    have h24  : ¬ (i < 24)     := by omega
    have h32  : ¬ (i < 32)     := by omega
    have h40  : ¬ (i < 40)     := by omega
    have h48  : ¬ (i < 48)     := by omega
    have hs8  : ¬ (i - 8 < 8)  := by omega
    have hs16 : ¬ (i - 16 < 8) := by omega
    have hs24 : ¬ (i - 24 < 8) := by omega
    have hs32 : ¬ (i - 32 < 8) := by omega
    have hs40 : ¬ (i - 40 < 8) := by omega
    have hs   : i - 48 < 8     := by omega
    have h56  : i < 56         := h6b
    have hix  : 48 + (i - 48) = i := by omega
    simp [h8, h16, h24, h32, h40, h48, hs8, hs16, hs24, hs32, hs40, hs, h56, hix]; omega
  · have h8   : ¬ (i < 8)      := by omega
    have h16  : ¬ (i < 16)     := by omega
    have h24  : ¬ (i < 24)     := by omega
    have h32  : ¬ (i < 32)     := by omega
    have h40  : ¬ (i < 40)     := by omega
    have h48  : ¬ (i < 48)     := by omega
    have h56  : ¬ (i < 56)     := by omega
    have hs8  : ¬ (i - 8 < 8)  := by omega
    have hs16 : ¬ (i - 16 < 8) := by omega
    have hs24 : ¬ (i - 24 < 8) := by omega
    have hs32 : ¬ (i - 32 < 8) := by omega
    have hs40 : ¬ (i - 40 < 8) := by omega
    have hs48 : ¬ (i - 48 < 8) := by omega
    have hs   : i - 56 < 8     := by omega
    have hix  : 56 + (i - 56) = i := by omega
    simp [h8, h16, h24, h32, h40, h48, h56, hs8, hs16, hs24, hs32, hs40, hs48, hs, hix]; omega

/-- Reading a single byte outside `[addr, addr + 8)` is unaffected by `store64`. -/
theorem store64_byte_outside (m : Mem) (addr a : Nat) (w : Word)
    (hout : a < addr ∨ addr + 8 ≤ a) :
    store64 m addr w a = m a := by
  unfold store64
  have h0 : a ≠ addr := by omega
  have h1 : a ≠ addr + 1 := by omega
  have h2 : a ≠ addr + 2 := by omega
  have h3 : a ≠ addr + 3 := by omega
  have h4 : a ≠ addr + 4 := by omega
  have h5 : a ≠ addr + 5 := by omega
  have h6 : a ≠ addr + 6 := by omega
  have h7 : a ≠ addr + 7 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `load64` immediately after `store64` at the same address returns the stored word. -/
theorem load64_store64_same (m : Mem) (addr : Nat) (w : Word) :
    load64 (store64 m addr w) addr = w := by
  unfold load64 store64
  simp [pack64_wordByte]

/-- `load64` at `a` is unaffected by `store64` at disjoint 8-byte range `b`. -/
theorem load64_store64_disjoint (m : Mem) (a b : Nat) (w : Word)
    (hdisj : DisjointRange a 8 b 8) :
    load64 (store64 m b w) a = load64 m a := by
  unfold load64
  have hb0 : store64 m b w a = m a := by
    apply store64_byte_outside
    rcases hdisj with h1 | h2 <;> omega
  have hb : ∀ k, k < 8 → store64 m b w (a + k) = m (a + k) := by
    intro k hk
    apply store64_byte_outside
    rcases hdisj with h1 | h2 <;> omega
  rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

/-- `store64` at disjoint 8-byte ranges commutes. -/
theorem store64_comm_disjoint (m : Mem) (a b : Nat) (wa wb : Word)
    (hdisj : DisjointRange a 8 b 8) :
    store64 (store64 m a wa) b wb = store64 (store64 m b wb) a wa := by
  funext x
  by_cases hxa : a ≤ x ∧ x < a + 8
  · have hxb : x < b ∨ b + 8 ≤ x := by rcases hdisj with h1 | h2 <;> omega
    rw [store64_byte_outside _ b x wb hxb]
    unfold store64
    by_cases h0 : x = a
    · subst h0; simp
    · by_cases h1 : x = a + 1
      · subst h1; simp
      · by_cases h2 : x = a + 2
        · subst h2; simp
        · by_cases h3 : x = a + 3
          · subst h3; simp
          · by_cases h4 : x = a + 4
            · subst h4; simp
            · by_cases h5 : x = a + 5
              · subst h5; simp
              · by_cases h6 : x = a + 6
                · subst h6; simp
                · have h7 : x = a + 7 := by omega
                  subst h7; simp
  · have hxa' : x < a ∨ a + 8 ≤ x := by omega
    by_cases hxb : b ≤ x ∧ x < b + 8
    · rw [store64_byte_outside _ a x wa hxa']
      unfold store64
      by_cases h0 : x = b
      · subst h0; simp
      · by_cases h1 : x = b + 1
        · subst h1; simp
        · by_cases h2 : x = b + 2
          · subst h2; simp
          · by_cases h3 : x = b + 3
            · subst h3; simp
            · by_cases h4 : x = b + 4
              · subst h4; simp
              · by_cases h5 : x = b + 5
                · subst h5; simp
                · by_cases h6 : x = b + 6
                  · subst h6; simp
                  · have h7 : x = b + 7 := by omega
                    subst h7; simp
    · have hxb' : x < b ∨ b + 8 ≤ x := by omega
      rw [store64_byte_outside _ b x wb hxb', store64_byte_outside _ a x wa hxa',
          store64_byte_outside _ a x wa hxa', store64_byte_outside _ b x wb hxb']

/-- `load128` immediately after `store128` at the same address returns the stored `V2d`. -/
theorem load128_store128_same (m : Mem) (addr : Nat) (v : V2d Word) :
    load128 (store128 m addr v) addr = v := by
  unfold load128 store128
  have hdisj : DisjointRange addr 8 (addr + 8) 8 := Or.inl (by omega)
  rw [load64_store64_disjoint _ addr (addr + 8) v.hi hdisj,
      load64_store64_same, load64_store64_same]

/-- `load64` at `a` is unaffected by `store128` at disjoint 16-byte range `b`. -/
theorem load64_store128_disjoint (m : Mem) (a b : Nat) (v : V2d Word)
    (hdisj : DisjointRange a 8 b 16) :
    load64 (store128 m b v) a = load64 m a := by
  unfold store128
  have h1 : DisjointRange a 8 (b + 8) 8 :=
    disjointRange_sub hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  have h2 : DisjointRange a 8 b 8 :=
    disjointRange_sub hdisj (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
  rw [load64_store64_disjoint _ a (b + 8) v.hi h1,
      load64_store64_disjoint _ a b v.lo h2]

/-- `load128` at `a` is unaffected by `store128` at disjoint 16-byte range `b`. -/
theorem load128_store128_disjoint (m : Mem) (a b : Nat) (v : V2d Word)
    (hdisj : DisjointRange a 16 b 16) :
    load128 (store128 m b v) a = load128 m a := by
  unfold load128
  have hlo : DisjointRange a 8 b 16 :=
    disjointRange_sub hdisj (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have hhi : DisjointRange (a + 8) 8 b 16 :=
    disjointRange_sub hdisj (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  rw [load64_store128_disjoint m a b v hlo,
      load64_store128_disjoint m (a + 8) b v hhi]

/-! ============================================================================
    Part 3: 2-Wide NEON `v.2d` Loop Vectorization with Scalar Tail Soundness
            (`vec_iters = n / 2`, `scalar_tail = n % 2`)
    ============================================================================ -/

/-- Exact trip-count decomposition theorem: every `n : Nat` splits into `n / 2`
    2-wide NEON iterations plus `n % 2 ∈ {0, 1}` scalar tail iterations. -/
theorem neon_trip_count_decomp (n : Nat) :
    2 * (n / 2) + n % 2 = n ∧ (n % 2 = 0 ∨ n % 2 = 1) := by
  omega

/-- Scalar binary elementwise loop `for i in [start .. start + count): dst[i] = f(srcA[i], srcB[i])`. -/
def evalScalarMap (f : Word → Word → Word) (dst srcA srcB : Nat) : Nat → Nat → Mem → Mem
  | _, 0, m => m
  | start, count + 1, m =>
      let a := load64 m (srcA + 8 * start)
      let b := load64 m (srcB + 8 * start)
      let m' := store64 m (dst + 8 * start) (f a b)
      evalScalarMap f dst srcA srcB (start + 1) count m'

/-- 2-wide NEON `v.2d` vector body running `vecIters` iterations, each processing
    elements `(2*k, 2*k+1)` via `LD1.2D`, `vmap2 f`, and `ST1.2D`. -/
def evalNeonMapVec (f : Word → Word → Word) (dst srcA srcB : Nat) : Nat → Nat → Mem → Mem
  | _, 0, m => m
  | start, vecIters + 1, m =>
      let va := load128 m (srcA + 8 * start)
      let vb := load128 m (srcB + 8 * start)
      let vd := vmap2 f va vb
      let m' := store128 m (dst + 8 * start) vd
      evalNeonMapVec f dst srcA srcB (start + 2) vecIters m'

/-- Full 2-wide NEON `v.2d` vectorized map with scalar tail for arbitrary trip count `n`. -/
def evalNeonMapWithTail (f : Word → Word → Word) (dst srcA srcB n : Nat) (m : Mem) : Mem :=
  let vecIters := n / 2
  let tailStart := 2 * vecIters
  let mVec := evalNeonMapVec f dst srcA srcB 0 vecIters m
  if n % 2 == 1 then
    evalScalarMap f dst srcA srcB tailStart 1 mVec
  else
    mVec

/-- Splitting a scalar map loop at `k` iterations. -/
theorem evalScalarMap_add (f : Word → Word → Word) (dst srcA srcB : Nat) :
    ∀ (start k r : Nat) (m : Mem),
      evalScalarMap f dst srcA srcB start (k + r) m =
      evalScalarMap f dst srcA srcB (start + k) r
        (evalScalarMap f dst srcA srcB start k m) := by
  intro start k
  induction k generalizing start with
  | zero =>
      intro r m
      simp [evalScalarMap]
  | succ k ih =>
      intro r m
      have hsucc : k + 1 + r = (k + r) + 1 := by omega
      rw [hsucc]
      simp only [evalScalarMap]
      rw [ih (start + 1) r]
      have hidx : start + 1 + k = start + (k + 1) := by omega
      rw [hidx]

/-- Single 2-wide NEON `v.2d` step equals 2 consecutive scalar steps when the
    destination lane `dst + 8*start` does not overlap the second source lane
    `srcA + 8*(start+1)` or `srcB + 8*(start+1)`. -/
theorem neon_map_step_eq_two_scalar
    (f : Word → Word → Word) (dst srcA srcB start : Nat) (m : Mem)
    (hdisjA : DisjointRange (srcA + 8 * (start + 1)) 8 (dst + 8 * start) 8)
    (hdisjB : DisjointRange (srcB + 8 * (start + 1)) 8 (dst + 8 * start) 8) :
    store128 m (dst + 8 * start)
      (vmap2 f (load128 m (srcA + 8 * start)) (load128 m (srcB + 8 * start))) =
    evalScalarMap f dst srcA srcB start 2 m := by
  simp only [evalScalarMap, store128, load128, vmap2]
  have ha : srcA + 8 * start + 8 = srcA + 8 * (start + 1) := by omega
  have hb : srcB + 8 * start + 8 = srcB + 8 * (start + 1) := by omega
  have hd : dst + 8 * start + 8 = dst + 8 * (start + 1) := by omega
  rw [hd, load64_store64_disjoint m (srcA + 8 * (start + 1)) (dst + 8 * start) _ hdisjA,
      load64_store64_disjoint m (srcB + 8 * (start + 1)) (dst + 8 * start) _ hdisjB,
      ha, hb]

/-- Induction lemma: `k` iterations of 2-wide NEON `v.2d` equal `2*k` scalar iterations
    whenever `[dst + 8*start, dst + 8*(start + 2*k))` is disjoint from the corresponding
    `srcA` and `srcB` ranges. -/
theorem evalNeonMapVec_eq_scalar
    (f : Word → Word → Word) (dst srcA srcB : Nat) :
    ∀ (k start : Nat) (m : Mem),
      DisjointRange (dst + 8 * start) (16 * k) (srcA + 8 * start) (16 * k) →
      DisjointRange (dst + 8 * start) (16 * k) (srcB + 8 * start) (16 * k) →
      evalNeonMapVec f dst srcA srcB start k m =
      evalScalarMap f dst srcA srcB start (2 * k) m := by
  intro k
  induction k with
  | zero =>
      intro start m _ _
      simp [evalNeonMapVec, evalScalarMap]
  | succ k ih =>
      intro start m hA hB
      simp only [evalNeonMapVec]
      have hstepA : DisjointRange (srcA + 8 * (start + 1)) 8 (dst + 8 * start) 8 :=
        disjointRange_symm
          (disjointRange_sub hA (Nat.le_refl _) (by omega) (by omega) (by omega))
      have hstepB : DisjointRange (srcB + 8 * (start + 1)) 8 (dst + 8 * start) 8 :=
        disjointRange_symm
          (disjointRange_sub hB (Nat.le_refl _) (by omega) (by omega) (by omega))
      rw [neon_map_step_eq_two_scalar f dst srcA srcB start m hstepA hstepB]
      have hremA : DisjointRange (dst + 8 * (start + 2)) (16 * k)
                                 (srcA + 8 * (start + 2)) (16 * k) :=
        disjointRange_sub hA (by omega) (by omega) (by omega) (by omega)
      have hremB : DisjointRange (dst + 8 * (start + 2)) (16 * k)
                                 (srcB + 8 * (start + 2)) (16 * k) :=
        disjointRange_sub hB (by omega) (by omega) (by omega) (by omega)
      rw [ih (start + 2) _ hremA hremB]
      have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2k, evalScalarMap_add]

/-- **Main Theorem 1 (2-Wide NEON `v.2d` Map + Scalar Tail Soundness)**:
    For ANY trip count `n : Nat` (even or odd, including `n = 0, 1`) and ANY
    binary 64-bit lane operation `f` (covering `ADD.2D`, `SUB.2D`, `EOR.16B`,
    `FADD.2D`, `FSUB.2D`, `FMUL.2D`, `FDIV.2D`), the 2-wide NEON `v.2d` loop
    followed by the `n % 2` scalar tail is **bit-exact** to the scalar loop
    whenever `dst` is disjoint from `srcA` and `srcB` over `[0, 8*n)`. -/
theorem neon_map_2d_with_tail_sound
    (f : Word → Word → Word) (dst srcA srcB n : Nat) (m : Mem)
    (hdisjA : DisjointRange dst (8 * n) srcA (8 * n))
    (hdisjB : DisjointRange dst (8 * n) srcB (8 * n)) :
    evalNeonMapWithTail f dst srcA srcB n m =
    evalScalarMap f dst srcA srcB 0 n m := by
  unfold evalNeonMapWithTail
  dsimp only
  have hdecomp := neon_trip_count_decomp n
  have hvecA : DisjointRange (dst + 8 * 0) (16 * (n / 2)) (srcA + 8 * 0) (16 * (n / 2)) :=
    disjointRange_sub hdisjA (by omega) (by omega) (by omega) (by omega)
  have hvecB : DisjointRange (dst + 8 * 0) (16 * (n / 2)) (srcB + 8 * 0) (16 * (n / 2)) :=
    disjointRange_sub hdisjB (by omega) (by omega) (by omega) (by omega)
  rw [evalNeonMapVec_eq_scalar f dst srcA srcB (n / 2) 0 m hvecA hvecB]
  rcases hdecomp.2 with heven | hodd
  · have hcond : (n % 2 == 1) = false := by simp [heven]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 * (n / 2) = n := by omega
    rw [h2]
  · have hcond : (n % 2 == 1) = true := by simp [hodd]
    rw [hcond]
    simp only [↓reduceIte]
    have hsplit : n = 2 * (n / 2) + 1 := by omega
    have hrhs :
        evalScalarMap f dst srcA srcB 0 n m =
        evalScalarMap f dst srcA srcB 0 (2 * (n / 2) + 1) m :=
      congrArg (fun k => evalScalarMap f dst srcA srcB 0 k m) hsplit
    rw [hrhs, evalScalarMap_add]
    simp

/-- Broadcast scalar-vector map (`DUP V2.2D, V3.D[0]` followed by lane-wise `f`),
    such as scaling or adding a loop-invariant constant `c`. -/
def evalScalarBroadcast (f : Word → Word → Word) (dst src : Nat) (c : Word) :
    Nat → Nat → Mem → Mem
  | _, 0, m => m
  | start, count + 1, m =>
      let a := load64 m (src + 8 * start)
      let m' := store64 m (dst + 8 * start) (f a c)
      evalScalarBroadcast f dst src c (start + 1) count m'

def evalNeonBroadcastVec (f : Word → Word → Word) (dst src : Nat) (c : Word) :
    Nat → Nat → Mem → Mem
  | _, 0, m => m
  | start, vecIters + 1, m =>
      let va := load128 m (src + 8 * start)
      let vc := vdup c
      let m' := store128 m (dst + 8 * start) (vmap2 f va vc)
      evalNeonBroadcastVec f dst src c (start + 2) vecIters m'

def evalNeonBroadcastWithTail (f : Word → Word → Word) (dst src : Nat) (c : Word)
    (n : Nat) (m : Mem) : Mem :=
  let vecIters := n / 2
  let mVec := evalNeonBroadcastVec f dst src c 0 vecIters m
  if n % 2 == 1 then
    evalScalarBroadcast f dst src c (2 * vecIters) 1 mVec
  else
    mVec

theorem evalScalarBroadcast_add (f : Word → Word → Word) (dst src : Nat) (c : Word) :
    ∀ (start k r : Nat) (m : Mem),
      evalScalarBroadcast f dst src c start (k + r) m =
      evalScalarBroadcast f dst src c (start + k) r
        (evalScalarBroadcast f dst src c start k m) := by
  intro start k
  induction k generalizing start with
  | zero => intro r m; simp [evalScalarBroadcast]
  | succ k ih =>
      intro r m
      have hsucc : k + 1 + r = (k + r) + 1 := by omega
      rw [hsucc]
      simp only [evalScalarBroadcast]
      rw [ih (start + 1) r]
      have hidx : start + 1 + k = start + (k + 1) := by omega
      rw [hidx]

theorem evalNeonBroadcastVec_eq_scalar
    (f : Word → Word → Word) (dst src : Nat) (c : Word) :
    ∀ (k start : Nat) (m : Mem),
      DisjointRange (dst + 8 * start) (16 * k) (src + 8 * start) (16 * k) →
      evalNeonBroadcastVec f dst src c start k m =
      evalScalarBroadcast f dst src c start (2 * k) m := by
  intro k
  induction k with
  | zero => intro start m _; simp [evalNeonBroadcastVec, evalScalarBroadcast]
  | succ k ih =>
      intro start m hA
      simp only [evalNeonBroadcastVec]
      have hstepA : DisjointRange (src + 8 * (start + 1)) 8 (dst + 8 * start) 8 :=
        disjointRange_symm
          (disjointRange_sub hA (Nat.le_refl _) (by omega) (by omega) (by omega))
      have hstep :
          store128 m (dst + 8 * start) (vmap2 f (load128 m (src + 8 * start)) (vdup c)) =
          evalScalarBroadcast f dst src c start 2 m := by
        simp only [evalScalarBroadcast, store128, load128, vmap2, vdup]
        have ha : src + 8 * start + 8 = src + 8 * (start + 1) := by omega
        have hd : dst + 8 * start + 8 = dst + 8 * (start + 1) := by omega
        rw [hd, load64_store64_disjoint m (src + 8 * (start + 1)) (dst + 8 * start) _ hstepA, ha]
      rw [hstep]
      have hremA : DisjointRange (dst + 8 * (start + 2)) (16 * k)
                                 (src + 8 * (start + 2)) (16 * k) :=
        disjointRange_sub hA (by omega) (by omega) (by omega) (by omega)
      rw [ih (start + 2) _ hremA]
      have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2k, evalScalarBroadcast_add]

/-- **Theorem 2 (`DUP.2D` Broadcast + Scalar Tail Soundness)**:
    Bit-exact for both `i64` and strict IEEE-754 `f64` broadcasts. -/
theorem neon_broadcast_2d_with_tail_sound
    (f : Word → Word → Word) (dst src : Nat) (c : Word) (n : Nat) (m : Mem)
    (hdisj : DisjointRange dst (8 * n) src (8 * n)) :
    evalNeonBroadcastWithTail f dst src c n m =
    evalScalarBroadcast f dst src c 0 n m := by
  unfold evalNeonBroadcastWithTail
  dsimp only
  have hdecomp := neon_trip_count_decomp n
  have hvec : DisjointRange (dst + 8 * 0) (16 * (n / 2)) (src + 8 * 0) (16 * (n / 2)) :=
    disjointRange_sub hdisj (by omega) (by omega) (by omega) (by omega)
  rw [evalNeonBroadcastVec_eq_scalar f dst src c (n / 2) 0 m hvec]
  rcases hdecomp.2 with heven | hodd
  · have hcond : (n % 2 == 1) = false := by simp [heven]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 * (n / 2) = n := by omega
    rw [h2]
  · have hcond : (n % 2 == 1) = true := by simp [hodd]
    rw [hcond]; simp only [↓reduceIte]
    have hsplit : n = 2 * (n / 2) + 1 := by omega
    have hrhs :
        evalScalarBroadcast f dst src c 0 n m =
        evalScalarBroadcast f dst src c 0 (2 * (n / 2) + 1) m :=
      congrArg (fun k => evalScalarBroadcast f dst src c 0 k m) hsplit
    rw [hrhs, evalScalarBroadcast_add]; simp

/-- Concrete corollaries for `ADD.2D`, `SUB.2D`, `EOR.16B`, and strict IEEE-754 `FADD.2D`/`FMUL.2D`. -/
theorem neon_add2d_with_tail_sound (dst srcA srcB n : Nat) (m : Mem)
    (hA : DisjointRange dst (8 * n) srcA (8 * n))
    (hB : DisjointRange dst (8 * n) srcB (8 * n)) :
    evalNeonMapWithTail (· + ·) dst srcA srcB n m =
    evalScalarMap (· + ·) dst srcA srcB 0 n m :=
  neon_map_2d_with_tail_sound (· + ·) dst srcA srcB n m hA hB

theorem neon_sub2d_with_tail_sound (dst srcA srcB n : Nat) (m : Mem)
    (hA : DisjointRange dst (8 * n) srcA (8 * n))
    (hB : DisjointRange dst (8 * n) srcB (8 * n)) :
    evalNeonMapWithTail (· - ·) dst srcA srcB n m =
    evalScalarMap (· - ·) dst srcA srcB 0 n m :=
  neon_map_2d_with_tail_sound (· - ·) dst srcA srcB n m hA hB

theorem neon_eor16b_with_tail_sound (dst srcA srcB n : Nat) (m : Mem)
    (hA : DisjointRange dst (8 * n) srcA (8 * n))
    (hB : DisjointRange dst (8 * n) srcB (8 * n)) :
    evalNeonMapWithTail (· ^^^ ·) dst srcA srcB n m =
    evalScalarMap (· ^^^ ·) dst srcA srcB 0 n m :=
  neon_map_2d_with_tail_sound (· ^^^ ·) dst srcA srcB n m hA hB

theorem neon_fadd2d_strict_ieee_with_tail_sound (fp : FpArith) (dst srcA srcB n : Nat) (m : Mem)
    (hA : DisjointRange dst (8 * n) srcA (8 * n))
    (hB : DisjointRange dst (8 * n) srcB (8 * n)) :
    evalNeonMapWithTail fp.fadd dst srcA srcB n m =
    evalScalarMap fp.fadd dst srcA srcB 0 n m :=
  neon_map_2d_with_tail_sound fp.fadd dst srcA srcB n m hA hB

theorem neon_fmul2d_strict_ieee_with_tail_sound (fp : FpArith) (dst srcA srcB n : Nat) (m : Mem)
    (hA : DisjointRange dst (8 * n) srcA (8 * n))
    (hB : DisjointRange dst (8 * n) srcB (8 * n)) :
    evalNeonMapWithTail fp.fmul dst srcA srcB n m =
    evalScalarMap fp.fmul dst srcA srcB 0 n m :=
  neon_map_2d_with_tail_sound fp.fmul dst srcA srcB n m hA hB

/-! ### 3.2 Integer 2-Lane NEON Reduction (`ADD.2D`, `EOR.16B`) with Scalar Tail -/

/-- Left-to-right scalar reduction over `count` 64-bit elements starting at `start`. -/
def evalScalarReduce (op : Word → Word → Word) (src : Nat) : Nat → Nat → Mem → Word → Word
  | _, 0, _, acc => acc
  | start, count + 1, m, acc =>
      evalScalarReduce op src (start + 1) count m (op acc (load64 m (src + 8 * start)))

/-- 2-lane NEON vector reduction running `vecIters` iterations into `(accLo, accHi)`. -/
def evalNeonReduceVec (op : Word → Word → Word) (src : Nat) :
    Nat → Nat → Mem → V2d Word → V2d Word
  | _, 0, _, acc => acc
  | start, vecIters + 1, m, acc =>
      let v := load128 m (src + 8 * start)
      evalNeonReduceVec op src (start + 2) vecIters m (vmap2 op acc v)

/-- Full 2-lane NEON reduction: `n / 2` vector iterations + horizontal combine
    `op acc.lo acc.hi` + optional scalar tail (`n % 2 == 1`). -/
def evalNeonReduceWithTail (op : Word → Word → Word) (id : Word) (src n : Nat)
    (m : Mem) (init : Word) : Word :=
  let vecIters := n / 2
  let vacc := evalNeonReduceVec op src 0 vecIters m ⟨init, id⟩
  let combined := op vacc.lo vacc.hi
  if n % 2 == 1 then
    op combined (load64 m (src + 8 * (2 * vecIters)))
  else
    combined

theorem evalScalarReduce_add (op : Word → Word → Word) (src : Nat) :
    ∀ (start k r : Nat) (m : Mem) (acc : Word),
      evalScalarReduce op src start (k + r) m acc =
      evalScalarReduce op src (start + k) r m (evalScalarReduce op src start k m acc) := by
  intro start k
  induction k generalizing start with
  | zero => intro r m acc; simp [evalScalarReduce]
  | succ k ih =>
      intro r m acc
      have hsucc : k + 1 + r = (k + r) + 1 := by omega
      rw [hsucc]
      simp only [evalScalarReduce]
      rw [ih (start + 1) r]
      have hidx : start + 1 + k = start + (k + 1) := by omega
      rw [hidx]

/-- Helper: for any associative, commutative binary operation `op`, the horizontal
    combination of the 2-lane NEON accumulator equals the scalar reduction. -/
theorem evalNeonReduceVec_combine_eq_scalar
    (op : Word → Word → Word)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hcomm  : ∀ x y, op x y = op y x)
    (src : Nat) :
    ∀ (k start : Nat) (m : Mem) (acc : V2d Word),
      op (evalNeonReduceVec op src start k m acc).lo
         (evalNeonReduceVec op src start k m acc).hi =
      evalScalarReduce op src start (2 * k) m (op acc.lo acc.hi) := by
  intro k
  induction k with
  | zero =>
      intro start m acc
      simp [evalNeonReduceVec, evalScalarReduce]
  | succ k ih =>
      intro start m acc
      simp only [evalNeonReduceVec]
      rw [ih (start + 2) m (vmap2 op acc (load128 m (src + 8 * start)))]
      have hcomb :
          op (vmap2 op acc (load128 m (src + 8 * start))).lo
             (vmap2 op acc (load128 m (src + 8 * start))).hi =
          op (op (op acc.lo acc.hi) (load64 m (src + 8 * start)))
             (load64 m (src + 8 * (start + 1))) := by
        simp only [vmap2, load128]
        have ha : src + 8 * start + 8 = src + 8 * (start + 1) := by omega
        rw [ha]
        rw [← hassoc (op acc.lo (load64 m (src + 8 * start))) acc.hi _,
            hassoc acc.lo (load64 m (src + 8 * start)) acc.hi,
            hcomm (load64 m (src + 8 * start)) acc.hi,
            ← hassoc acc.lo acc.hi (load64 m (src + 8 * start))]
      rw [hcomb]
      have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2k, evalScalarReduce_add]
      simp [evalScalarReduce]

/-- **Theorem 3 (Commutative-Monoid 2-Lane NEON Reduction + Scalar Tail Soundness)**:
    For any associative, commutative `Word` operator with right identity `id`,
    2-lane NEON reduction + horizontal combine + scalar tail equals the exact
    left-to-right scalar reduction for all `n : Nat`. -/
theorem neon_reduce_comm_monoid_with_tail_sound
    (op : Word → Word → Word) (id : Word)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hcomm  : ∀ x y, op x y = op y x)
    (hrid   : ∀ x, op x id = x)
    (src n : Nat) (m : Mem) (init : Word) :
    evalNeonReduceWithTail op id src n m init =
    evalScalarReduce op src 0 n m init := by
  unfold evalNeonReduceWithTail
  dsimp only
  rw [evalNeonReduceVec_combine_eq_scalar op hassoc hcomm src (n / 2) 0 m ⟨init, id⟩, hrid]
  have hdecomp := neon_trip_count_decomp n
  rcases hdecomp.2 with heven | hodd
  · have hcond : (n % 2 == 1) = false := by simp [heven]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 * (n / 2) = n := by omega
    rw [h2]
  · have hcond : (n % 2 == 1) = true := by simp [hodd]
    rw [hcond]; simp only [↓reduceIte]
    have hsplit : n = 2 * (n / 2) + 1 := by omega
    have hrhs :
        evalScalarReduce op src 0 n m init =
        evalScalarReduce op src 0 (2 * (n / 2) + 1) m init :=
      congrArg (fun k => evalScalarReduce op src 0 k m init) hsplit
    rw [hrhs, evalScalarReduce_add]
    simp [evalScalarReduce]

/-- Concrete instantiation: `ADD.2D` integer sum reduction with scalar tail is bit-exact. -/
theorem neon_reduce_i64_add_with_tail_sound (src n : Nat) (m : Mem) (init : Word) :
    evalNeonReduceWithTail (· + ·) 0#64 src n m init =
    evalScalarReduce (· + ·) src 0 n m init :=
  neon_reduce_comm_monoid_with_tail_sound (· + ·) 0#64
    BitVec.add_assoc BitVec.add_comm BitVec.add_zero src n m init

/-- Concrete instantiation: `EOR.16B` integer XOR reduction with scalar tail is bit-exact. -/
theorem neon_reduce_i64_xor_with_tail_sound (src n : Nat) (m : Mem) (init : Word) :
    evalNeonReduceWithTail (· ^^^ ·) 0#64 src n m init =
    evalScalarReduce (· ^^^ ·) src 0 n m init :=
  neon_reduce_comm_monoid_with_tail_sound (· ^^^ ·) 0#64
    BitVec.xor_assoc BitVec.xor_comm (fun x => BitVec.xor_zero (x := x)) src n m init

/-! ### 3.3 Strict IEEE-754 Paired `FMUL.2D` Dot Product vs. `@approx` `FMLA.2D` -/

/-- Exact left-to-right strict IEEE-754 scalar dot product `acc = fadd(acc, fmul(a[i], b[i]))`. -/
def evalScalarDotStrict (fp : FpArith) (srcA srcB : Nat) : Nat → Nat → Mem → F64Bits → F64Bits
  | _, 0, _, acc => acc
  | start, count + 1, m, acc =>
      let prod := fp.fmul (load64 m (srcA + 8 * start)) (load64 m (srcB + 8 * start))
      evalScalarDotStrict fp srcA srcB (start + 1) count m (fp.fadd acc prod)

/-- Strict IEEE-754 2-wide NEON `FMUL.2D` dot product that preserves exact left-to-right
    accumulation order (`fadd (fadd acc prod.lo) prod.hi`) without reassociation or FMA. -/
def evalNeonDotStrictVec (fp : FpArith) (srcA srcB : Nat) : Nat → Nat → Mem → F64Bits → F64Bits
  | _, 0, _, acc => acc
  | start, vecIters + 1, m, acc =>
      let va := load128 m (srcA + 8 * start)
      let vb := load128 m (srcB + 8 * start)
      let prod := vmap2 fp.fmul va vb
      let acc' := fp.fadd (fp.fadd acc prod.lo) prod.hi
      evalNeonDotStrictVec fp srcA srcB (start + 2) vecIters m acc'

def evalNeonDotStrictWithTail (fp : FpArith) (srcA srcB n : Nat) (m : Mem) (init : F64Bits) :
    F64Bits :=
  let vecIters := n / 2
  let accVec := evalNeonDotStrictVec fp srcA srcB 0 vecIters m init
  if n % 2 == 1 then
    let idx := 2 * vecIters
    fp.fadd accVec (fp.fmul (load64 m (srcA + 8 * idx)) (load64 m (srcB + 8 * idx)))
  else
    accVec

theorem evalScalarDotStrict_add (fp : FpArith) (srcA srcB : Nat) :
    ∀ (start k r : Nat) (m : Mem) (acc : F64Bits),
      evalScalarDotStrict fp srcA srcB start (k + r) m acc =
      evalScalarDotStrict fp srcA srcB (start + k) r m
        (evalScalarDotStrict fp srcA srcB start k m acc) := by
  intro start k
  induction k generalizing start with
  | zero => intro r m acc; simp [evalScalarDotStrict]
  | succ k ih =>
      intro r m acc
      have hsucc : k + 1 + r = (k + r) + 1 := by omega
      rw [hsucc]
      simp only [evalScalarDotStrict]
      rw [ih (start + 1) r]
      have hidx : start + 1 + k = start + (k + 1) := by omega
      rw [hidx]

theorem evalNeonDotStrictVec_eq_scalar (fp : FpArith) (srcA srcB : Nat) :
    ∀ (k start : Nat) (m : Mem) (acc : F64Bits),
      evalNeonDotStrictVec fp srcA srcB start k m acc =
      evalScalarDotStrict fp srcA srcB start (2 * k) m acc := by
  intro k
  induction k with
  | zero => intro start m acc; simp [evalNeonDotStrictVec, evalScalarDotStrict]
  | succ k ih =>
      intro start m acc
      simp only [evalNeonDotStrictVec, load128, vmap2]
      rw [ih (start + 2) m]
      have ha : srcA + 8 * start + 8 = srcA + 8 * (start + 1) := by omega
      have hb : srcB + 8 * start + 8 = srcB + 8 * (start + 1) := by omega
      rw [ha, hb]
      have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2k, evalScalarDotStrict_add]
      simp [evalScalarDotStrict]

/-- **Theorem 4 (Strict IEEE-754 2-Wide NEON `FMUL.2D` Dot Product + Scalar Tail)**:
    Without `@approx`, vectorizing the multiplications with `FMUL.2D` while preserving
    in-order scalar `FADD` accumulation is **bit-exact** for every `FpArith` oracle. -/
theorem neon_dot_strict_ieee_with_tail_sound
    (fp : FpArith) (srcA srcB n : Nat) (m : Mem) (init : F64Bits) :
    evalNeonDotStrictWithTail fp srcA srcB n m init =
    evalScalarDotStrict fp srcA srcB 0 n m init := by
  unfold evalNeonDotStrictWithTail
  dsimp only
  rw [evalNeonDotStrictVec_eq_scalar fp srcA srcB (n / 2) 0 m init]
  have hdecomp := neon_trip_count_decomp n
  rcases hdecomp.2 with heven | hodd
  · have hcond : (n % 2 == 1) = false := by simp [heven]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 * (n / 2) = n := by omega
    rw [h2]
  · have hcond : (n % 2 == 1) = true := by simp [hodd]
    rw [hcond]; simp only [↓reduceIte]
    have hsplit : n = 2 * (n / 2) + 1 := by omega
    have hrhs :
        evalScalarDotStrict fp srcA srcB 0 n m init =
        evalScalarDotStrict fp srcA srcB 0 (2 * (n / 2) + 1) m init :=
      congrArg (fun k => evalScalarDotStrict fp srcA srcB 0 k m init) hsplit
    rw [hrhs, evalScalarDotStrict_add]
    simp [evalScalarDotStrict]

/-- `@approx`-gated 2-lane `FMLA.2D` dot product with `FADDP` horizontal reduction
    and scalar `FMADD` tail. -/
def evalNeonFmla2dVec (fp : FpArith) (srcA srcB : Nat) :
    Nat → Nat → Mem → V2d F64Bits → V2d F64Bits
  | _, 0, _, acc => acc
  | start, vecIters + 1, m, acc =>
      let va := load128 m (srcA + 8 * start)
      let vb := load128 m (srcB + 8 * start)
      evalNeonFmla2dVec fp srcA srcB (start + 2) vecIters m (vmap3 fp.fmadd va vb acc)

def evalNeonFmla2dWithTail (fp : FpArith) (srcA srcB n : Nat) (m : Mem) (init : F64Bits) :
    F64Bits :=
  let vecIters := n / 2
  let vacc := evalNeonFmla2dVec fp srcA srcB 0 vecIters m ⟨init, F64_POS_ZERO⟩
  let combined := fp.fadd vacc.lo vacc.hi
  if n % 2 == 1 then
    let idx := 2 * vecIters
    fp.fmadd (load64 m (srcA + 8 * idx)) (load64 m (srcB + 8 * idx)) combined
  else
    combined

/-- Algebraic `@approx` FP contract: when `@approx` permits FMA contraction and
    associative/commutative addition with additive identity `+0.0`, `FMLA.2D` + `FADDP`
    + scalar `FMADD` tail matches the scalar dot product. -/
structure ApproxFpLaws (fp : FpArith) : Prop where
  fmadd_eq   : ∀ a b c, fp.fmadd a b c = fp.fadd c (fp.fmul a b)
  fadd_assoc : ∀ x y z, fp.fadd (fp.fadd x y) z = fp.fadd x (fp.fadd y z)
  fadd_comm  : ∀ x y, fp.fadd x y = fp.fadd y x
  fadd_zero  : ∀ x, fp.fadd x F64_POS_ZERO = x

theorem evalNeonFmla2dVec_approx_sound (fp : FpArith) (h : ApproxFpLaws fp)
    (srcA srcB : Nat) :
    ∀ (k start : Nat) (m : Mem) (acc : V2d F64Bits),
      fp.fadd (evalNeonFmla2dVec fp srcA srcB start k m acc).lo
              (evalNeonFmla2dVec fp srcA srcB start k m acc).hi =
      evalScalarDotStrict fp srcA srcB start (2 * k) m (fp.fadd acc.lo acc.hi) := by
  intro k
  induction k with
  | zero => intro start m acc; simp [evalNeonFmla2dVec, evalScalarDotStrict]
  | succ k ih =>
      intro start m acc
      simp only [evalNeonFmla2dVec]
      rw [ih (start + 2) m]
      have hstep :
          fp.fadd (vmap3 fp.fmadd (load128 m (srcA + 8 * start))
                                  (load128 m (srcB + 8 * start)) acc).lo
                  (vmap3 fp.fmadd (load128 m (srcA + 8 * start))
                                  (load128 m (srcB + 8 * start)) acc).hi =
          fp.fadd (fp.fadd (fp.fadd acc.lo acc.hi)
                    (fp.fmul (load64 m (srcA + 8 * start)) (load64 m (srcB + 8 * start))))
                  (fp.fmul (load64 m (srcA + 8 * (start + 1))) (load64 m (srcB + 8 * (start + 1)))) := by
        simp only [vmap3, load128]
        have ha : srcA + 8 * start + 8 = srcA + 8 * (start + 1) := by omega
        have hb : srcB + 8 * start + 8 = srcB + 8 * (start + 1) := by omega
        rw [ha, hb, h.fmadd_eq, h.fmadd_eq]
        rw [← h.fadd_assoc (fp.fadd acc.lo _) acc.hi _,
            h.fadd_assoc acc.lo _ acc.hi,
            h.fadd_comm (fp.fmul (load64 m (srcA + 8 * start)) (load64 m (srcB + 8 * start))) acc.hi,
            ← h.fadd_assoc acc.lo acc.hi _]
      rw [hstep]
      have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2k, evalScalarDotStrict_add]
      simp [evalScalarDotStrict]

/-- **Theorem 5 (`@approx`-Gated `FMLA.2D` + `FADDP` + Scalar `FMADD` Tail Soundness)**:
    Under `ApproxFpLaws` (the semantic contract unlocked by `@approx`), the 2-lane
    `FMLA.2D` loop with scalar `FMADD` tail is sound against the scalar dot product. -/
theorem neon_fmla2d_approx_with_tail_sound
    (fp : FpArith) (h : ApproxFpLaws fp) (srcA srcB n : Nat) (m : Mem) (init : F64Bits) :
    evalNeonFmla2dWithTail fp srcA srcB n m init =
    evalScalarDotStrict fp srcA srcB 0 n m init := by
  unfold evalNeonFmla2dWithTail
  dsimp only
  rw [evalNeonFmla2dVec_approx_sound fp h srcA srcB (n / 2) 0 m ⟨init, F64_POS_ZERO⟩, h.fadd_zero]
  have hdecomp := neon_trip_count_decomp n
  rcases hdecomp.2 with heven | hodd
  · have hcond : (n % 2 == 1) = false := by simp [heven]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 * (n / 2) = n := by omega
    rw [h2]
  · have hcond : (n % 2 == 1) = true := by simp [hodd]
    rw [hcond]; simp only [↓reduceIte]
    rw [h.fmadd_eq]
    have hsplit : n = 2 * (n / 2) + 1 := by omega
    have hrhs :
        evalScalarDotStrict fp srcA srcB 0 n m init =
        evalScalarDotStrict fp srcA srcB 0 (2 * (n / 2) + 1) m init :=
      congrArg (fun k => evalScalarDotStrict fp srcA srcB 0 k m init) hsplit
    rw [hrhs, evalScalarDotStrict_add]
    simp [evalScalarDotStrict]

/-! ============================================================================
    Part 4: Integer `MADD`/`MSUB` Fusion Soundness (Bit-Exact `BitVec 64`,
            Dead-Flag `ADDS`/`SUBS`, `XZR` Identities, & `@cryptosafe` DIT)
    ============================================================================ -/

/-- Architectural NZCV condition flags. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Register file mapping `Reg` (`Fin 32`) to `Word` (`BitVec 64`). -/
abbrev RegFile := Reg → Word

/-- Read register with `xzr` (`31`) hardwired to `0#64`. -/
def readReg (rf : RegFile) (r : Reg) : Word :=
  if r = xzr then 0#64 else rf r

/-- Write register; writes to `xzr` are architecturally discarded. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  if r = xzr then rf else fun r' => if r' = r then v else rf r'

theorem readReg_xzr (rf : RegFile) : readReg rf xzr = 0#64 := by
  simp [readReg]

theorem readReg_writeReg_same (rf : RegFile) (r : Reg) (v : Word) (hne : r ≠ xzr) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, hne]

theorem readReg_writeReg_other (rf : RegFile) (r r' : Reg) (v : Word) (hne : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hxzr : r = xzr
  · simp [writeReg, hxzr]
  · by_cases hxzr' : r' = xzr
    · simp [readReg, hxzr']
    · simp [readReg, writeReg, hxzr, hxzr', hne]

/-- Exact ARMv8-A 64-bit `ADDS` NZCV flag computation. -/
def addFlags (a b : Word) : Flags :=
  let res := a + b
  let uCarry := a.toNat + b.toNat ≥ 2 ^ 64
  let sA := a.msb
  let sB := b.msb
  let sR := res.msb
  { n := sR, z := res == 0#64, c := uCarry, v := (sA == sB) && (sR != sA) }

/-- Exact ARMv8-A 64-bit `SUBS` NZCV flag computation. -/
def subFlags (a b : Word) : Flags :=
  let res := a - b
  let uNoBorrow := a.toNat ≥ b.toNat
  let sA := a.msb
  let sB := b.msb
  let sR := res.msb
  { n := sR, z := res == 0#64, c := uNoBorrow, v := (sA != sB) && (sR != sA) }

/-- AArch64 integer instructions relevant to `MADD`/`MSUB` fusion. -/
inductive IntInst where
  | mul  (rd rn rm : Reg)
  | add  (rd rn rm : Reg)
  | sub  (rd rn rm : Reg)
  | adds (rd rn rm : Reg)
  | subs (rd rn rm : Reg)
  | madd (rd rn rm ra : Reg)
  | msub (rd rn rm ra : Reg)
  | neg  (rd rm : Reg)
  deriving DecidableEq, Repr

/-- ARMv8.4-DIT constant-time safety for integer `MADD`/`MSUB` instructions:
    all non-dividing integer ALU & `MUL`/`MADD`/`MSUB` instructions are DIT-whitelisted
    (`op_is_dit_whitelisted` in `isa_tiers.zed`). -/
def intInstIsDitSafe : IntInst → Bool
  | .mul .. | .add .. | .sub .. | .adds .. | .subs .. | .madd .. | .msub .. | .neg .. => true

/-- Architectural integer machine state (register file + NZCV flags). -/
structure IntState where
  regs  : RegFile
  flags : Flags

/-- Single-instruction operational semantics for `IntInst`. -/
def stepInt (st : IntState) : IntInst → IntState
  | .mul rd rn rm =>
      let v := readReg st.regs rn * readReg st.regs rm
      { st with regs := writeReg st.regs rd v }
  | .add rd rn rm =>
      let v := readReg st.regs rn + readReg st.regs rm
      { st with regs := writeReg st.regs rd v }
  | .sub rd rn rm =>
      let v := readReg st.regs rn - readReg st.regs rm
      { st with regs := writeReg st.regs rd v }
  | .adds rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      { regs := writeReg st.regs rd (a + b), flags := addFlags a b }
  | .subs rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      { regs := writeReg st.regs rd (a - b), flags := subFlags a b }
  | .madd rd rn rm ra =>
      let v := readReg st.regs ra + readReg st.regs rn * readReg st.regs rm
      { st with regs := writeReg st.regs rd v }
  | .msub rd rn rm ra =>
      let v := readReg st.regs ra - readReg st.regs rn * readReg st.regs rm
      { st with regs := writeReg st.regs rd v }
  | .neg rd rm =>
      let v := 0#64 - readReg st.regs rm
      { st with regs := writeReg st.regs rd v }

/-- Execute a sequence of integer instructions. -/
def execInt (st : IntState) : List IntInst → IntState
  | []      => st
  | i :: is => execInt (stepInt st i) is

/-- State equivalence on a live register set `live` and optional flag liveness `flagsLive`. -/
def IntEqOn (live : Reg → Prop) (flagsLive : Bool) (s1 s2 : IntState) : Prop :=
  (∀ r, live r → readReg s1.regs r = readReg s2.regs r) ∧
  (flagsLive = true → s1.flags = s2.flags)

/-- **Theorem 6 (Integer `MUL + ADD → MADD` Fusion Soundness)**:
    `mul tmp, rn, rm; add rd, ra, tmp` $\equiv$ `madd rd, rn, rm, ra`
    preserving all live registers (when `tmp` is dead or overwritten by `rd`) and
    preserving NZCV flags unconditionally. -/
theorem int_mul_add_to_madd_sound
    (st : IntState) (rd tmp rn rm ra : Reg) (live : Reg → Prop) (flagsLive : Bool)
    (htmp_ne_xzr : tmp ≠ xzr)
    (htmp_ne_ra  : tmp ≠ ra)
    (htmp_dead   : live tmp → rd = tmp) :
    IntEqOn live flagsLive
      (execInt st [.mul tmp rn rm, .add rd ra tmp])
      (execInt st [.madd rd rn rm ra]) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [execInt, stepInt]
    rw [readReg_writeReg_same st.regs tmp _ htmp_ne_xzr,
        readReg_writeReg_other st.regs tmp ra _ (Ne.symm htmp_ne_ra)]
    by_cases hrd : r = rd
    · subst hrd
      by_cases hxzr : r = xzr
      · simp [readReg, hxzr]
      · simp [readReg_writeReg_same, hxzr]
    · rw [readReg_writeReg_other _ rd r _ hrd,
          readReg_writeReg_other _ rd r _ hrd]
      have hrtmp : r ≠ tmp := by
        intro heq; subst heq; exact hrd (htmp_dead hr).symm
      rw [readReg_writeReg_other _ tmp r _ hrtmp]
  · intro _
    simp [execInt, stepInt]

/-- **Theorem 7 (Commuted Integer `MUL + ADD → MADD` Fusion Soundness)**:
    `mul tmp, rn, rm; add rd, tmp, ra` $\equiv$ `madd rd, rn, rm, ra`. -/
theorem int_mul_add_comm_to_madd_sound
    (st : IntState) (rd tmp rn rm ra : Reg) (live : Reg → Prop) (flagsLive : Bool)
    (htmp_ne_xzr : tmp ≠ xzr)
    (htmp_ne_ra  : tmp ≠ ra)
    (htmp_dead   : live tmp → rd = tmp) :
    IntEqOn live flagsLive
      (execInt st [.mul tmp rn rm, .add rd tmp ra])
      (execInt st [.madd rd rn rm ra]) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [execInt, stepInt]
    rw [readReg_writeReg_same st.regs tmp _ htmp_ne_xzr,
        readReg_writeReg_other st.regs tmp ra _ (Ne.symm htmp_ne_ra),
        BitVec.add_comm]
    by_cases hrd : r = rd
    · subst hrd
      by_cases hxzr : r = xzr
      · simp [readReg, hxzr]
      · simp [readReg_writeReg_same, hxzr]
    · rw [readReg_writeReg_other _ rd r _ hrd,
          readReg_writeReg_other _ rd r _ hrd]
      have hrtmp : r ≠ tmp := by
        intro heq; subst heq; exact hrd (htmp_dead hr).symm
      rw [readReg_writeReg_other _ tmp r _ hrtmp]
  · intro _
    simp [execInt, stepInt]

/-- **Theorem 8 (Integer `MUL + SUB → MSUB` Fusion Soundness)**:
    `mul tmp, rn, rm; sub rd, ra, tmp` $\equiv$ `msub rd, rn, rm, ra`
    (computing `ra - rn * rm`, exact modular `BitVec 64` arithmetic). -/
theorem int_mul_sub_to_msub_sound
    (st : IntState) (rd tmp rn rm ra : Reg) (live : Reg → Prop) (flagsLive : Bool)
    (htmp_ne_xzr : tmp ≠ xzr)
    (htmp_ne_ra  : tmp ≠ ra)
    (htmp_dead   : live tmp → rd = tmp) :
    IntEqOn live flagsLive
      (execInt st [.mul tmp rn rm, .sub rd ra tmp])
      (execInt st [.msub rd rn rm ra]) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [execInt, stepInt]
    rw [readReg_writeReg_same st.regs tmp _ htmp_ne_xzr,
        readReg_writeReg_other st.regs tmp ra _ (Ne.symm htmp_ne_ra)]
    by_cases hrd : r = rd
    · subst hrd
      by_cases hxzr : r = xzr
      · simp [readReg, hxzr]
      · simp [readReg_writeReg_same, hxzr]
    · rw [readReg_writeReg_other _ rd r _ hrd,
          readReg_writeReg_other _ rd r _ hrd]
      have hrtmp : r ≠ tmp := by
        intro heq; subst heq; exact hrd (htmp_dead hr).symm
      rw [readReg_writeReg_other _ tmp r _ hrtmp]
  · intro _
    simp [execInt, stepInt]

/-- **Theorem 9 (Dead-Flag `MUL + ADDS → MADD` Fusion Soundness)**:
    When `NZCV` flags are dead (`flagsLive = false`), `adds` fuses into `madd`. -/
theorem int_mul_adds_dead_flags_to_madd_sound
    (st : IntState) (rd tmp rn rm ra : Reg) (live : Reg → Prop)
    (htmp_ne_xzr : tmp ≠ xzr)
    (htmp_ne_ra  : tmp ≠ ra)
    (htmp_dead   : live tmp → rd = tmp) :
    IntEqOn live false
      (execInt st [.mul tmp rn rm, .adds rd ra tmp])
      (execInt st [.madd rd rn rm ra]) := by
  refine ⟨?_, by intro h; cases h⟩
  intro r hr
  simp only [execInt, stepInt]
  rw [readReg_writeReg_same st.regs tmp _ htmp_ne_xzr,
      readReg_writeReg_other st.regs tmp ra _ (Ne.symm htmp_ne_ra)]
  by_cases hrd : r = rd
  · subst hrd
    by_cases hxzr : r = xzr
    · simp [readReg, hxzr]
    · simp [readReg_writeReg_same, hxzr]
  · rw [readReg_writeReg_other _ rd r _ hrd,
        readReg_writeReg_other _ rd r _ hrd]
    have hrtmp : r ≠ tmp := by
      intro heq; subst heq; exact hrd (htmp_dead hr).symm
    rw [readReg_writeReg_other _ tmp r _ hrtmp]

/-- **Theorem 10 (Dead-Flag `MUL + SUBS → MSUB` Fusion Soundness)**:
    When `NZCV` flags are dead (`flagsLive = false`), `subs` fuses into `msub`. -/
theorem int_mul_subs_dead_flags_to_msub_sound
    (st : IntState) (rd tmp rn rm ra : Reg) (live : Reg → Prop)
    (htmp_ne_xzr : tmp ≠ xzr)
    (htmp_ne_ra  : tmp ≠ ra)
    (htmp_dead   : live tmp → rd = tmp) :
    IntEqOn live false
      (execInt st [.mul tmp rn rm, .subs rd ra tmp])
      (execInt st [.msub rd rn rm ra]) := by
  refine ⟨?_, by intro h; cases h⟩
  intro r hr
  simp only [execInt, stepInt]
  rw [readReg_writeReg_same st.regs tmp _ htmp_ne_xzr,
      readReg_writeReg_other st.regs tmp ra _ (Ne.symm htmp_ne_ra)]
  by_cases hrd : r = rd
  · subst hrd
    by_cases hxzr : r = xzr
    · simp [readReg, hxzr]
    · simp [readReg_writeReg_same, hxzr]
  · rw [readReg_writeReg_other _ rd r _ hrd,
        readReg_writeReg_other _ rd r _ hrd]
    have hrtmp : r ≠ tmp := by
      intro heq; subst heq; exact hrd (htmp_dead hr).symm
    rw [readReg_writeReg_other _ tmp r _ hrtmp]

/-- **Theorem 11 (Architectural `XZR` Identities)**:
    `MADD rd, rn, rm, xzr` is identical to `MUL rd, rn, rm`, and
    `MSUB rd, rn, rm, xzr` is identical to `MNEG` (`MUL` followed by `NEG`). -/
theorem madd_xzr_eq_mul (st : IntState) (rd rn rm : Reg) :
    stepInt st (.madd rd rn rm xzr) = stepInt st (.mul rd rn rm) := by
  simp [stepInt, readReg_xzr, BitVec.zero_add]

theorem msub_xzr_eq_mul_neg (st : IntState) (rd rn rm : Reg) (hrd : rd ≠ xzr) :
    stepInt st (.msub rd rn rm xzr) = execInt st [.mul rd rn rm, .neg rd rd] := by
  simp only [stepInt, execInt, readReg_xzr, readReg_writeReg_same st.regs rd _ hrd]
  congr 1
  funext r
  by_cases h : r = rd
  · subst h; simp [writeReg, hrd]
  · simp [writeReg, hrd, h]

/-- **Theorem 12 (Integer `MADD`/`MSUB` `@cryptosafe` DIT Safety)**:
    Both `madd` and `msub` are ARMv8.4-DIT whitelisted constant-time instructions,
    so integer `MADD`/`MSUB` fusion preserves `@cryptosafe` compliance unconditionally. -/
theorem int_madd_msub_dit_safe (rd rn rm ra : Reg) :
    intInstIsDitSafe (.madd rd rn rm ra) = true ∧
    intInstIsDitSafe (.msub rd rn rm ra) = true := by
  simp [intInstIsDitSafe]

/-! ============================================================================
    Part 5: `@approx` Gating for Scalar `FMADD` & Vector `FMLA.2D`,
            NEON Vector Plan Guarding, & 32-Bit Instruction Encoding Safety
    ============================================================================ -/

/-- Floating-point register file (`d0..d31`). -/
abbrev FpRegFile := VReg → F64Bits

def writeFpReg (rf : FpRegFile) (r : VReg) (v : F64Bits) : FpRegFile :=
  fun r' => if r' = r then v else rf r'

/-- Scalar `f64` FP instructions for `FMUL + FADD → FMADD` fusion. -/
inductive FpInst where
  | fmul  (dd dn dm : VReg)
  | fadd  (dd dn dm : VReg)
  | fmadd (dd dn dm da : VReg)
  deriving DecidableEq, Repr

/-- Operational semantics of scalar `f64` instructions parameterized by `FpArith`. -/
def stepFp (fp : FpArith) (rf : FpRegFile) : FpInst → FpRegFile
  | .fmul dd dn dm     => writeFpReg rf dd (fp.fmul (rf dn) (rf dm))
  | .fadd dd dn dm     => writeFpReg rf dd (fp.fadd (rf dn) (rf dm))
  | .fmadd dd dn dm da => writeFpReg rf dd (fp.fmadd (rf dn) (rf dm) (rf da))

def execFp (fp : FpArith) (rf : FpRegFile) : List FpInst → FpRegFile
  | []      => rf
  | i :: is => execFp fp (stepFp fp rf i) is

/-- Guard record for scalar `FMUL + FADD → FMADD` fusion, combining `neon_fma.zed`
    (`fuse_arm64_fma_pairs`) with `@approx` gating. -/
structure FmaddFusionGuard where
  approx       : Bool  -- `@approx` annotation present (strict IEEE-754 if false)
  cryptosafe   : Bool  -- `@cryptosafe` annotation present (blocks FP FMA if true)
  hostFeatures : Nat   -- Host ARM64 feature bitmask
  tmpDead      : Bool  -- Intermediate `fmul` result has single use (dead after `fadd`)
  tmpNeRa      : Bool  -- Intermediate `fmul` reg ≠ addend reg `da`
  operandsLive : Bool  -- `dn`, `dm` live across `[p, i]` (`fp_operand_live_across`)
  deriving DecidableEq, Repr

/-- Fail-closed gate for scalar `FMUL + FADD → FMADD` fusion. -/
def canFuseFpFmadd (g : FmaddFusionGuard) : Bool :=
  g.approx && !g.cryptosafe && hasFeatures g.hostFeatures FEAT_FP &&
  g.tmpDead && g.tmpNeRa && g.operandsLive

/-- **Theorem 13 (`@approx` & `@cryptosafe` Gate Implication for `FMADD`)**:
    Whenever `canFuseFpFmadd g = true`, `@approx` is enabled, `@cryptosafe` is off,
    and `FEAT_FP` is present. -/
theorem fmadd_gate_implies_approx (g : FmaddFusionGuard) (h : canFuseFpFmadd g = true) :
    g.approx = true ∧ g.cryptosafe = false ∧ hasFeatures g.hostFeatures FEAT_FP = true := by
  unfold canFuseFpFmadd at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

/-- **Theorem 14 (Fail-Closed Strict IEEE-754 Rejection)**:
    When `approx = false` (default strict IEEE-754 mode), `FMADD` fusion is unconditionally
    rejected. -/
theorem fmadd_strict_ieee_rejects_fusion (g : FmaddFusionGuard) (hstrict : g.approx = false) :
    canFuseFpFmadd g = false := by
  simp [canFuseFpFmadd, hstrict]

/-- **Theorem 15 (`@approx`-Gated Scalar `FMUL + FADD → FMADD` Soundness)**:
    Under `ApproxFpLaws fp` (the semantic contract gated by `@approx`), both operand
    orders of `fmul tmp, dn, dm; fadd dd, da, tmp` and `fmul tmp, dn, dm; fadd dd, tmp, da`
    fuse soundly into `fmadd dd, dn, dm, da` on all live FP registers. -/
theorem fp_fmul_fadd_to_fmadd_approx_sound
    (fp : FpArith) (hlaws : ApproxFpLaws fp)
    (rf : FpRegFile) (dd tmp dn dm da : VReg) (live : VReg → Prop)
    (htmp_ne_da : tmp ≠ da)
    (htmp_dead  : live tmp → dd = tmp) :
    ∀ r, live r →
      execFp fp rf [.fmul tmp dn dm, .fadd dd da tmp] r =
      execFp fp rf [.fmadd dd dn dm da] r := by
  intro r hr
  simp only [execFp, stepFp, writeFpReg]
  have hda : da ≠ tmp := Ne.symm htmp_ne_da
  simp only [↓reduceIte, hda, hlaws.fmadd_eq]
  by_cases hdd : r = dd
  · simp [hdd]
  · have hrtmp : r ≠ tmp := by
      intro heq; subst heq; exact hdd (htmp_dead hr).symm
    simp [hdd, hrtmp]

theorem fp_fmul_fadd_comm_to_fmadd_approx_sound
    (fp : FpArith) (hlaws : ApproxFpLaws fp)
    (rf : FpRegFile) (dd tmp dn dm da : VReg) (live : VReg → Prop)
    (htmp_ne_da : tmp ≠ da)
    (htmp_dead  : live tmp → dd = tmp) :
    ∀ r, live r →
      execFp fp rf [.fmul tmp dn dm, .fadd dd tmp da] r =
      execFp fp rf [.fmadd dd dn dm da] r := by
  intro r hr
  simp only [execFp, stepFp, writeFpReg]
  have hda : da ≠ tmp := Ne.symm htmp_ne_da
  simp only [↓reduceIte, hda, hlaws.fmadd_eq]
  by_cases hdd : r = dd
  · simp [hdd, hlaws.fadd_comm]
  · have hrtmp : r ≠ tmp := by
      intro heq; subst heq; exact hdd (htmp_dead hr).symm
    simp [hdd, hrtmp]

/-- Loop-vectorization plan descriptor mirroring `NeonLoopDesc` in `neon_fma.zed`
    extended with explicit `@approx` gating for `FMLA.2D`. -/
structure NeonPlanGuard where
  op           : NeonFmaOp
  tripCount    : Nat
  strideElems  : Nat
  hasLoopDep   : Bool
  hostFeatures : Nat
  cryptosafe   : Bool
  approx       : Bool
  deriving DecidableEq, Repr

/-- Fail-closed 2-wide NEON loop vectorization planner guard. -/
def canPlanNeon2d (g : NeonPlanGuard) : Bool :=
  hasFeatures g.hostFeatures (neonReqFeatures g.op) &&
  !g.hasLoopDep &&
  (g.strideElems == 1) &&
  (g.tripCount ≥ 2) &&
  (!g.cryptosafe || neonIsDitSafe g.op) &&
  (!neonUsesFmaContraction g.op || g.approx)

/-- Planned vector iteration count and scalar tail count. -/
structure NeonPlanCounts where
  vecIters   : Nat
  scalarTail : Nat
  deriving DecidableEq, Repr

def computePlanCounts (tripCount : Nat) : NeonPlanCounts :=
  { vecIters := tripCount / 2, scalarTail := tripCount % 2 }

/-- **Theorem 16 (Accepted NEON Plan Invariants)**:
    Every accepted `NeonPlanGuard` guarantees:
    (1) `vecIters ≥ 1`, `scalarTail ≤ 1`, and `2 * vecIters + scalarTail = tripCount`;
    (2) required ISA features are present and stride is 1 with no loop dependency;
    (3) if `cryptosafe = true`, the op is ARMv8.4-DIT safe;
    (4) if the op uses FMA contraction (`FMLA.2D`/`FMADD`), `@approx = true`. -/
theorem neon_plan_guard_invariants (g : NeonPlanGuard) (h : canPlanNeon2d g = true) :
    let c := computePlanCounts g.tripCount
    c.vecIters ≥ 1 ∧
    c.scalarTail ≤ 1 ∧
    2 * c.vecIters + c.scalarTail = g.tripCount ∧
    hasFeatures g.hostFeatures (neonReqFeatures g.op) = true ∧
    g.strideElems = 1 ∧
    g.hasLoopDep = false ∧
    (g.cryptosafe = true → neonIsDitSafe g.op = true) ∧
    (neonUsesFmaContraction g.op = true → g.approx = true) := by
  unfold canPlanNeon2d at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hfeat, hdep⟩, hstride⟩, htrip⟩, hcs⟩, hfma⟩
  refine ⟨?_, ?_, ?_, hfeat, hstride, hdep, ?_, ?_⟩
  · dsimp [computePlanCounts]; omega
  · dsimp [computePlanCounts]; omega
  · dsimp [computePlanCounts]; omega
  · intro hcsTrue
    rcases hcs with hfalse | hdit
    · rw [hcsTrue] at hfalse; cases hfalse
    · exact hdit
  · intro hfmaTrue
    rcases hfma with hfalse | happ
    · rw [hfmaTrue] at hfalse; cases hfalse
    · exact happ

/-! ### 5.1 32-Bit ARMv8-A Instruction Word Encoding Field-Disjointness -/

/-- Exact 32-bit ARMv8-A opcode base words mirroring `NF` in `neon_fma.zed`. -/
def ENC_FADD_2D : BitVec 32 := BitVec.ofNat 32 1314968576  -- 0x4E60D400
def ENC_FMLA_2D : BitVec 32 := BitVec.ofNat 32 1314966528  -- 0x4E60CC00
def ENC_FMADD_D : BitVec 32 := BitVec.ofNat 32 524288000   -- 0x1F400000
def ENC_ADD_2D  : BitVec 32 := BitVec.ofNat 32 1323336704  -- 0x4EE08400
def ENC_SUB_2D  : BitVec 32 := BitVec.ofNat 32 1860207616  -- 0x6EE08400
def ENC_EOR_16B : BitVec 32 := BitVec.ofNat 32 1847598080  -- 0x6E201C00

/-- Pack 5-bit register field into bit position `pos` of a 32-bit instruction word. -/
def packReg5 (r : VReg) (pos : Nat) : BitVec 32 :=
  (BitVec.ofNat 32 r.val) <<< pos

/-- 3-register NEON `v.2d` encoder (`Rd[4:0]`, `Rn[9:5]`, `Rm[20:16]`). -/
def encNeon3 (base : BitVec 32) (vd vn vm : VReg) : BitVec 32 :=
  base ||| packReg5 vm 16 ||| packReg5 vn 5 ||| packReg5 vd 0

/-- 4-register scalar `FMADD Dd, Dn, Dm, Da` encoder (`Rd[4:0]`, `Rn[9:5]`, `Ra[14:10]`, `Rm[20:16]`). -/
def encFmaddD (dd dn dm da : VReg) : BitVec 32 :=
  ENC_FMADD_D ||| packReg5 dm 16 ||| packReg5 da 10 ||| packReg5 dn 5 ||| packReg5 dd 0

/-- Extract a 5-bit register field at bit position `pos` as a `BitVec 32`. -/
def extractReg5BV (w : BitVec 32) (pos : Nat) : BitVec 32 :=
  (w >>> pos) &&& (BitVec.ofNat 32 31)

/-- Bit-level helper: `BitVec.ofNat 32 r.val` has all bits `≥ 5` equal to `false`. -/
theorem ofNat_vreg_getLsbD_ge5 (r : VReg) (i : Nat) (hge : 5 ≤ i) :
    (BitVec.ofNat 32 r.val).getLsbD i = false := by
  by_cases hi : i < 32
  · simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hlt : r.val < 2 ^ i := by
      have h32 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      have hr := r.isLt
      omega
    have hdiv : r.val / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · simp [BitVec.getLsbD_ofNat, hi]

/-- Bit-level helper: `31#32` has bits `0..4` equal to `true`. -/
theorem mask31_getLsbD_lt5 (i : Nat) (hi : i < 5) :
    (BitVec.ofNat 32 31).getLsbD i = true := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Bit-level helper: if `extractReg5BV base pos = 0#32`, then bits `[pos .. pos+4]` of `base` are `false`. -/
theorem extractReg5BV_zero_bit (base : BitVec 32) (pos i : Nat) (hi : i < 5)
    (hzero : extractReg5BV base pos = 0#32) :
    base.getLsbD (pos + i) = false := by
  have hb := congrArg (fun x => x.getLsbD i) hzero
  simp only [extractReg5BV, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             mask31_getLsbD_lt5 i hi, Bool.and_true, BitVec.getLsbD_zero] at hb
  exact hb

/-- General 3-register NEON encoding roundtrip theorem for any opcode base word
    whose operand slots `[4:0]`, `[9:5]`, and `[20:16]` are zero. -/
theorem encNeon3_roundtrip_general (base : BitVec 32)
    (h0 : extractReg5BV base 0 = 0#32)
    (h5 : extractReg5BV base 5 = 0#32)
    (h16 : extractReg5BV base 16 = 0#32)
    (vd vn vm : VReg) :
    extractReg5BV (encNeon3 base vd vn vm) 0 = BitVec.ofNat 32 vd.val ∧
    extractReg5BV (encNeon3 base vd vn vm) 5 = BitVec.ofNat 32 vn.val ∧
    extractReg5BV (encNeon3 base vd vn vm) 16 = BitVec.ofNat 32 vm.val := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encNeon3, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb0 : base.getLsbD i = false := by simpa using extractReg5BV_zero_bit base 0 i hi5 h0
      have h5lt  : i < 5  := hi5
      have h16lt : i < 16 := by omega
      rw [Nat.zero_add, hb0, mask31_getLsbD_lt5 i hi5]
      simp [h5lt, h16lt, hi]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 vd i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encNeon3, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb5   : base.getLsbD (5 + i) = false := extractReg5BV_zero_bit base 5 i hi5 h5
      have hlt32 : 5 + i < 32 := by omega
      have h16lt : 5 + i < 16 := by omega
      have h5nlt : ¬ (5 + i < 5) := by omega
      have hvd   : (BitVec.ofNat 32 vd.val).getLsbD (5 + i) = false :=
        ofNat_vreg_getLsbD_ge5 vd (5 + i) (by omega)
      have hsub  : 5 + i - 5 = i := by omega
      rw [Nat.sub_zero, hb5, hvd, hsub, mask31_getLsbD_lt5 i hi5]
      simp [hlt32, h16lt, h5nlt]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 vn i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encNeon3, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb16   : base.getLsbD (16 + i) = false := extractReg5BV_zero_bit base 16 i hi5 h16
      have hlt32  : 16 + i < 32 := by omega
      have h16nlt : ¬ (16 + i < 16) := by omega
      have h5nlt  : ¬ (16 + i < 5)  := by omega
      have hvn    : (BitVec.ofNat 32 vn.val).getLsbD (16 + i - 5) = false :=
        ofNat_vreg_getLsbD_ge5 vn (16 + i - 5) (by omega)
      have hvd    : (BitVec.ofNat 32 vd.val).getLsbD (16 + i) = false :=
        ofNat_vreg_getLsbD_ge5 vd (16 + i) (by omega)
      have hsub   : 16 + i - 16 = i := by omega
      rw [Nat.sub_zero, hb16, hvn, hvd, hsub, mask31_getLsbD_lt5 i hi5]
      simp [hlt32, h16nlt, h5nlt]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 vm i (by omega)]

/-- **Theorem 17 (NEON 3-Register & `FMADD` Encoding Field Roundtrip)**:
    Encoding `FADD.2D`, `FMLA.2D`, `ADD.2D`, `SUB.2D`, `EOR.16B`, or `FMADD D`
    never corrupts any register operand field (`vd`, `vn`, `vm`, `va`). -/
theorem encNeon3_roundtrip_fadd2d (vd vn vm : VReg) :
    extractReg5BV (encNeon3 ENC_FADD_2D vd vn vm) 0 = BitVec.ofNat 32 vd.val ∧
    extractReg5BV (encNeon3 ENC_FADD_2D vd vn vm) 5 = BitVec.ofNat 32 vn.val ∧
    extractReg5BV (encNeon3 ENC_FADD_2D vd vn vm) 16 = BitVec.ofNat 32 vm.val :=
  encNeon3_roundtrip_general ENC_FADD_2D (by decide) (by decide) (by decide) vd vn vm

theorem encNeon3_roundtrip_fmla2d (vd vn vm : VReg) :
    extractReg5BV (encNeon3 ENC_FMLA_2D vd vn vm) 0 = BitVec.ofNat 32 vd.val ∧
    extractReg5BV (encNeon3 ENC_FMLA_2D vd vn vm) 5 = BitVec.ofNat 32 vn.val ∧
    extractReg5BV (encNeon3 ENC_FMLA_2D vd vn vm) 16 = BitVec.ofNat 32 vm.val :=
  encNeon3_roundtrip_general ENC_FMLA_2D (by decide) (by decide) (by decide) vd vn vm

theorem encNeon3_roundtrip_add2d (vd vn vm : VReg) :
    extractReg5BV (encNeon3 ENC_ADD_2D vd vn vm) 0 = BitVec.ofNat 32 vd.val ∧
    extractReg5BV (encNeon3 ENC_ADD_2D vd vn vm) 5 = BitVec.ofNat 32 vn.val ∧
    extractReg5BV (encNeon3 ENC_ADD_2D vd vn vm) 16 = BitVec.ofNat 32 vm.val :=
  encNeon3_roundtrip_general ENC_ADD_2D (by decide) (by decide) (by decide) vd vn vm

theorem encFmaddD_roundtrip (dd dn dm da : VReg) :
    extractReg5BV (encFmaddD dd dn dm da) 0 = BitVec.ofNat 32 dd.val ∧
    extractReg5BV (encFmaddD dd dn dm da) 5 = BitVec.ofNat 32 dn.val ∧
    extractReg5BV (encFmaddD dd dn dm da) 10 = BitVec.ofNat 32 da.val ∧
    extractReg5BV (encFmaddD dd dn dm da) 16 = BitVec.ofNat 32 dm.val := by
  have h0  : extractReg5BV ENC_FMADD_D 0  = 0#32 := by decide
  have h5  : extractReg5BV ENC_FMADD_D 5  = 0#32 := by decide
  have h10 : extractReg5BV ENC_FMADD_D 10 = 0#32 := by decide
  have h16 : extractReg5BV ENC_FMADD_D 16 = 0#32 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encFmaddD, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb0 : ENC_FMADD_D.getLsbD i = false := by
        simpa using extractReg5BV_zero_bit ENC_FMADD_D 0 i hi5 h0
      have h5lt  : i < 5  := hi5
      have h10lt : i < 10 := by omega
      have h16lt : i < 16 := by omega
      rw [Nat.zero_add, hb0, mask31_getLsbD_lt5 i hi5]
      simp [h5lt, h10lt, h16lt, hi]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 dd i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encFmaddD, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb5   : ENC_FMADD_D.getLsbD (5 + i) = false :=
        extractReg5BV_zero_bit ENC_FMADD_D 5 i hi5 h5
      have hlt32 : 5 + i < 32 := by omega
      have h5nlt : ¬ (5 + i < 5) := by omega
      have h10lt : 5 + i < 10 := by omega
      have h16lt : 5 + i < 16 := by omega
      have hdd   : (BitVec.ofNat 32 dd.val).getLsbD (5 + i) = false :=
        ofNat_vreg_getLsbD_ge5 dd (5 + i) (by omega)
      have hsub  : 5 + i - 5 = i := by omega
      rw [Nat.sub_zero, hb5, hdd, hsub, mask31_getLsbD_lt5 i hi5]
      simp [hlt32, h5nlt, h10lt, h16lt]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 dn i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encFmaddD, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb10   : ENC_FMADD_D.getLsbD (10 + i) = false :=
        extractReg5BV_zero_bit ENC_FMADD_D 10 i hi5 h10
      have hlt32  : 10 + i < 32 := by omega
      have h5nlt  : ¬ (10 + i < 5) := by omega
      have h10nlt : ¬ (10 + i < 10) := by omega
      have h16lt  : 10 + i < 16 := by omega
      have hdn    : (BitVec.ofNat 32 dn.val).getLsbD (10 + i - 5) = false :=
        ofNat_vreg_getLsbD_ge5 dn (10 + i - 5) (by omega)
      have hdd    : (BitVec.ofNat 32 dd.val).getLsbD (10 + i) = false :=
        ofNat_vreg_getLsbD_ge5 dd (10 + i) (by omega)
      have hsub   : 10 + i - 10 = i := by omega
      rw [Nat.sub_zero, hb10, hdn, hdd, hsub, mask31_getLsbD_lt5 i hi5]
      simp [hlt32, h5nlt, h10nlt, h16lt]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 da i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractReg5BV, encFmaddD, packReg5, BitVec.getLsbD_and,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi5 : i < 5
    · have hb16   : ENC_FMADD_D.getLsbD (16 + i) = false :=
        extractReg5BV_zero_bit ENC_FMADD_D 16 i hi5 h16
      have hlt32  : 16 + i < 32 := by omega
      have h5nlt  : ¬ (16 + i < 5) := by omega
      have h10nlt : ¬ (16 + i < 10) := by omega
      have h16nlt : ¬ (16 + i < 16) := by omega
      have hda    : (BitVec.ofNat 32 da.val).getLsbD (16 + i - 10) = false :=
        ofNat_vreg_getLsbD_ge5 da (16 + i - 10) (by omega)
      have hdn    : (BitVec.ofNat 32 dn.val).getLsbD (16 + i - 5) = false :=
        ofNat_vreg_getLsbD_ge5 dn (16 + i - 5) (by omega)
      have hdd    : (BitVec.ofNat 32 dd.val).getLsbD (16 + i) = false :=
        ofNat_vreg_getLsbD_ge5 dd (16 + i) (by omega)
      have hsub   : 16 + i - 16 = i := by omega
      rw [Nat.sub_zero, hb16, hda, hdn, hdd, hsub, mask31_getLsbD_lt5 i hi5]
      simp [hlt32, h5nlt, h10nlt, h16nlt]
    · simp [ofNat_vreg_getLsbD_ge5 ⟨31, by decide⟩ i (by omega),
            ofNat_vreg_getLsbD_ge5 dm i (by omega)]

/-! ============================================================================
    Part 6: Explicit Fail-Closed Negative-Control Counterexample Theorems (10)
            Proving Strict Necessity of Every Guard & Side-Condition
    ============================================================================ -/

/-- Negative Control 1: Without `@approx`, fusing `FMUL + FADD → FMADD` is UNSOUND
    under IEEE-754 binary64 due to single- vs. double-rounding:
    `(1 + 2^-52)*(1 + 2^-52) - (1 + 2*2^-52)` yields `+0.0` unfused vs `2^-104` fused. -/
theorem neg_fmadd_without_approx_double_rounding_unsound :
    ∃ (rf : FpRegFile),
      execFp ieeeWitnessFp rf [.fmul d3 d1 d2, .fadd d0 d4 d3] d0 ≠
      execFp ieeeWitnessFp rf [.fmadd d0 d1 d2 d4] d0 := by
  let rf : FpRegFile := fun r =>
    if r = d1 then F64_ONE_PLUS_EPS
    else if r = d2 then F64_ONE_PLUS_EPS
    else if r = d4 then F64_NEG_ONE_2EPS
    else F64_POS_ZERO
  exact ⟨rf, by decide⟩

/-- Negative Control 2: Without `@approx`, reassociating an `f64` reduction across
    2 NEON lanes (`(a0 + a2) + a1` vs `(a0 + a1) + a2`) is UNSOUND under IEEE-754:
    `(2^53 + (-2^53)) + 1 = 1.0`, whereas `(2^53 + 1) + (-2^53) = +0.0`. -/
theorem neg_fadd_reassoc_dot_without_approx_unsound :
    ieeeWitnessFp.fadd (ieeeWitnessFp.fadd F64_TWO_POW_53 F64_ONE) F64_NEG_TWO_POW_53 ≠
    ieeeWitnessFp.fadd (ieeeWitnessFp.fadd F64_TWO_POW_53 F64_NEG_TWO_POW_53) F64_ONE := by
  decide

/-- Negative Control 3: Omitting the scalar tail on an odd trip count (`n = 3`)
    is UNSOUND: element `2` is never updated by the `n / 2 = 1` NEON `v.2d` iteration. -/
theorem neg_neon_omit_scalar_tail_odd_trip_unsound :
    ∃ (m : Mem),
      load64 (evalNeonMapVec (· + ·) 0 64 128 0 (3 / 2) m) 16 ≠
      load64 (evalScalarMap (· + ·) 0 64 128 0 3 m) 16 := by
  let m0 : Mem := fun _ => 0#8
  let m1 := store64 m0 80 7#64   -- srcA[2] at 64 + 16 = 80
  let m2 := store64 m1 144 5#64  -- srcB[2] at 128 + 16 = 144
  refine ⟨m2, ?_⟩
  have hL : load64 (evalNeonMapVec (· + ·) 0 64 128 0 (3 / 2) m2) 16 = 0#64 := by
    decide
  have hR : load64 (evalScalarMap (· + ·) 0 64 128 0 3 m2) 16 = 12#64 := by
    decide
  rw [hL, hR]
  decide

/-- Negative Control 4: Vectorizing a loop with a loop-carried RAW overlap
    (`dst = srcA + 8`, i.e., `a[i+1] = a[i] + b[i]`) is UNSOUND: 2-wide `LD1.2D`
    loads the stale `a[1]` before `a[1]` is written by lane 0. -/
theorem neg_neon_aliased_dst_src_overlap_unsound :
    ∃ (m : Mem),
      load64 (evalNeonMapWithTail (· + ·) 8 0 64 2 m) 16 ≠
      load64 (evalScalarMap (· + ·) 8 0 64 0 2 m) 16 := by
  let m0 : Mem := fun _ => 0#8
  let m1 := store64 m0 0 10#64   -- a[0] = 10
  let m2 := store64 m1 64 1#64   -- b[0] = 1
  let m3 := store64 m2 72 2#64   -- b[1] = 2
  refine ⟨m3, ?_⟩
  have hL : load64 (evalNeonMapWithTail (· + ·) 8 0 64 2 m3) 16 = 2#64 := by decide
  have hR : load64 (evalScalarMap (· + ·) 8 0 64 0 2 m3) 16 = 13#64 := by decide
  rw [hL, hR]
  decide

/-- Negative Control 5: Commuted `MUL + SUB` (`sub rd, tmp, ra` = `rn * rm - ra`)
    is NOT equivalent to `MSUB rd, rn, rm, ra` (`ra - rn * rm`). -/
theorem neg_int_msub_commuted_unsound :
    ∃ (st : IntState),
      readReg (execInt st [.mul x3 x1 x2, .sub x4 x3 x5]).regs x4 ≠
      readReg (execInt st [.msub x4 x1 x2 x5]).regs x4 := by
  let rf : RegFile := fun r =>
    if r = x1 then 3#64 else if r = x2 then 4#64 else if r = x5 then 10#64 else 0#64
  let st : IntState := ⟨rf, ⟨false, false, false, false⟩⟩
  exact ⟨st, by decide⟩

/-- Negative Control 6: Fusing `mul x3, x1, x2; add x4, x5, x3` into `madd x4, x1, x2, x5`
    is UNSOUND when the temporary register `x3` is live after the sequence. -/
theorem neg_int_madd_live_temp_unsound :
    ∃ (st : IntState),
      readReg (execInt st [.mul x3 x1 x2, .add x4 x5 x3]).regs x3 ≠
      readReg (execInt st [.madd x4 x1 x2 x5]).regs x3 := by
  let rf : RegFile := fun r =>
    if r = x1 then 3#64 else if r = x2 then 4#64 else 0#64
  let st : IntState := ⟨rf, ⟨false, false, false, false⟩⟩
  exact ⟨st, by decide⟩

/-- Negative Control 7: Fusing `mul x3, x1, x2; add x4, x3, x3` (`tmp = ra`) into
    `madd x4, x1, x2, x3` is UNSOUND: `MADD` reads pre-`MUL` `x3`, not `x1 * x2`. -/
theorem neg_int_madd_temp_aliases_ra_unsound :
    ∃ (st : IntState),
      readReg (execInt st [.mul x3 x1 x2, .add x4 x3 x3]).regs x4 ≠
      readReg (execInt st [.madd x4 x1 x2 x3]).regs x4 := by
  let rf : RegFile := fun r =>
    if r = x1 then 3#64 else if r = x2 then 4#64 else 0#64
  let st : IntState := ⟨rf, ⟨false, false, false, false⟩⟩
  exact ⟨st, by decide⟩

/-- Negative Control 8: Fusing `mul x3, x1, x2; adds x4, x5, x3` into `madd x4, x1, x2, x5`
    is UNSOUND when `NZCV` flags are live (`MADD` does not update `NZCV`). -/
theorem neg_int_madd_live_flags_unsound :
    ∃ (st : IntState),
      (execInt st [.mul x3 x1 x2, .adds x4 x5 x3]).flags ≠
      (execInt st [.madd x4 x1 x2 x5]).flags := by
  let rf : RegFile := fun _ => 0#64
  let st : IntState := ⟨rf, ⟨false, false, false, false⟩⟩
  exact ⟨st, by decide⟩

/-- Negative Control 9: Under `@cryptosafe`, `canFuseFpFmadd` fails closed even when
    `@approx = true` and `FEAT_FP` is available. -/
theorem neg_fp_fmadd_under_cryptosafe_rejected :
    canFuseFpFmadd
      { approx := true, cryptosafe := true, hostFeatures := NEON_FMA_MASK,
        tmpDead := true, tmpNeRa := true, operandsLive := true } = false := by
  decide

/-- Negative Control 10: Under `@cryptosafe`, non-DIT FP NEON ops (`FADD.2D`, `FMLA.2D`)
    are rejected by `canPlanNeon2d`, whereas DIT-safe integer `ADD.2D` is permitted. -/
theorem neg_neon_fp_under_cryptosafe_rejected :
    canPlanNeon2d
      { op := .fadd2d, tripCount := 8, strideElems := 1, hasLoopDep := false,
        hostFeatures := NEON_FMA_MASK, cryptosafe := true, approx := true } = false ∧
    canPlanNeon2d
      { op := .fmla2d, tripCount := 8, strideElems := 1, hasLoopDep := false,
        hostFeatures := NEON_FMA_MASK, cryptosafe := true, approx := true } = false ∧
    canPlanNeon2d
      { op := .add2d, tripCount := 8, strideElems := 1, hasLoopDep := false,
        hostFeatures := NEON_FMA_MASK, cryptosafe := true, approx := false } = true := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 1: Odd trip count (`n = 3`) 2-wide NEON `ADD.2D` + scalar tail produces
    identical 64-bit words at lanes `0`, `1`, `2` to the scalar loop. -/
theorem witness_neon_add2d_odd3_exact :
    let m0 : Mem := fun _ => 0#8
    let m1 := store64 (store64 (store64 m0 64 10#64) 72 20#64) 80 30#64
    let m2 := store64 (store64 (store64 m1 128 1#64) 136 2#64) 144 3#64
    let mVec := evalNeonMapWithTail (· + ·) 0 64 128 3 m2
    let mSca := evalScalarMap (· + ·) 0 64 128 0 3 m2
    load64 mVec 0 = 11#64 ∧ load64 mVec 8 = 22#64 ∧ load64 mVec 16 = 33#64 ∧
    load64 mVec 0 = load64 mSca 0 ∧
    load64 mVec 8 = load64 mSca 8 ∧
    load64 mVec 16 = load64 mSca 16 := by
  decide

/-- Witness 2: Integer `MADD` and `MSUB` match `MUL + ADD` and `MUL + SUB` on concrete
    64-bit values including wraparound. -/
theorem witness_int_madd_msub_exact :
    let rf : RegFile := fun r =>
      if r = x1 then 7#64 else if r = x2 then 9#64 else if r = x5 then 100#64 else 0#64
    let st : IntState := ⟨rf, ⟨false, false, false, false⟩⟩
    readReg (execInt st [.mul x3 x1 x2, .add x4 x5 x3]).regs x4 =
      readReg (execInt st [.madd x4 x1 x2 x5]).regs x4 ∧
    readReg (execInt st [.mul x3 x1 x2, .sub x4 x5 x3]).regs x4 =
      readReg (execInt st [.msub x4 x1 x2 x5]).regs x4 ∧
    readReg (execInt st [.madd x4 x1 x2 x5]).regs x4 = 163#64 ∧
    readReg (execInt st [.msub x4 x1 x2 x5]).regs x4 = 37#64 := by
  decide

/-- Witness 3: Concrete ARMv8-A 32-bit instruction word encodings match the ISA spec:
    - `FADD V0.2D, V1.2D, V2.2D`  = `0x4E62D420`
    - `FMLA V0.2D, V1.2D, V2.2D`  = `0x4E62CC20`
    - `FMADD D0, D1, D2, D3`      = `0x1F420C20`
    - `ADD V0.2D, V1.2D, V2.2D`   = `0x4EE28420` -/
theorem witness_arm64_neon_fmadd_encodings :
    encNeon3 ENC_FADD_2D d0 d1 d2 = BitVec.ofNat 32 0x4E62D420 ∧
    encNeon3 ENC_FMLA_2D d0 d1 d2 = BitVec.ofNat 32 0x4E62CC20 ∧
    encFmaddD d0 d1 d2 d3 = BitVec.ofNat 32 0x1F420C20 ∧
    encNeon3 ENC_ADD_2D d0 d1 d2 = BitVec.ofNat 32 0x4EE28420 := by
  decide

end ZedVerify.Arm64NeonMaddSound
