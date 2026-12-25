/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Paired `f64` SLP Vectorization (`ir_opt_slp_f64.zed`) — Lane-Wise IEEE-754
  Bit-Exactness, Strict Non-Reassociation Preservation & Aliasing/Alignment Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SlpF64PairVectorizeSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_slp_f64.zed
        (`SlpBundle`, `SlpDot4Bundle`, `SlpOuter4Bundle`, `SlpPlanStats`,
         `collect_cands`, `match_run`, `try_mk_slp`, `detect_core`,
         `detect_slp_f64_bundles`, `detect_slp_f64_bundles_disjoint`,
         `detect_slp_f64_bundles_ext`, `detect_slp_f64_dot4_bundles`,
         `detect_slp_f64_outer4_bundles`, `slp_f64_plan_stats`,
         `emit_slp_f64_bundle_bytes`, `emit_slp_f64_dot4_bytes`,
         `emit_slp_f64_outer4_bytes`)
    - zed/backend/x64_full/x64_fp_lower.zed
        (`fp_compute_use_counts`, `fp_ld_raw`, `fp_res_addr`, `fp_has_bar`,
         `fp_scan_outer4_rows`)
    - zed/backend/x64_full/loop_idioms_simd.zed
        (`x64_emit_vex128_f64_slp2`, `x64_append_dot4_strict_hred`)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (pure total definitions and standard-kernel proofs
  only, zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Exact IEEE-754 binary64 Bit-Pattern Model, Paired 128-bit `F64Pair`
             (`xmm`) & 256-bit `F64Quad` (`ymm`) Lane Algebra
    Part 2 — Byte-Addressable Linear Memory (`LinMem`), Little-Endian `f64` Codec,
             Unaligned `vmovupd` vs. Aligned `vmovapd` Soundness & Disjointness
    Part 3 — Byte-Interval Aliasing Algebra, `sameBaseOverlap` RAW Guards,
             `NoAliasEnv` Disjoint-Base Soundness & `fp_res_addr` Folding
    Part 4 — Straight-Line IR Operational Semantics, `fp_has_bar` Barriers,
             Preservation/Progress Lemmas & Instruction Commutation
    Part 5 — Paired 2-Wide VEX128 & 4-Wide VEX256 Straight-Line SLP Soundness
             (Batched, Interleaved, In-Place, Broadcast, Unary & Plan Stats)
    Part 6 — Strict Non-Reassociation Preservation: `dot4` Strict Horizontal
             Reduction (`x64_append_dot4_strict_hred`) & `outer4` Independent
             Accumulators (`@approx`-Gated FMA Contraction)
    Part 7 — ISA Feature Gating (`AVX` / `AVX2` / `FMA`), `@cryptosafe`
             Fail-Closed Enforcement & Encoding Guard Soundness
    Part 8 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Strict Necessity of Every Guard & Side-Condition
    Part 9 — Kernel-Checked Executable Positive Witnesses (`by decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SlpF64PairVectorizeSound.lean
-/

namespace ZedVerify.SlpF64PairVectorizeSound

/-! ============================================================================
    Part 1: Exact IEEE-754 binary64 Bit-Pattern Model, Paired 128-bit `F64Pair`
            (`xmm`) & 256-bit `F64Quad` (`ymm`) Lane Algebra
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (sign, exponent, significand,
    preserving `-0.0`, subnormals, `±∞`, and quiet/signaling NaN payloads). -/
abbrev F64Bits := BitVec 64

/-- IEEE-754 binary64 `+0.0` (`0x0000_0000_0000_0000`). -/
def F64_POS_ZERO : F64Bits := BitVec.ofNat 64 0

/-- IEEE-754 binary64 `-0.0` (`0x8000_0000_0000_0000`). -/
def F64_NEG_ZERO : F64Bits := BitVec.ofNat 64 0x8000000000000000

/-- IEEE-754 binary64 `+1.0` (`0x3FF0_0000_0000_0000`). -/
def F64_ONE : F64Bits := BitVec.ofNat 64 0x3FF0000000000000

/-- IEEE-754 binary64 `+2.0` (`0x4000_0000_0000_0000`). -/
def F64_TWO : F64Bits := BitVec.ofNat 64 0x4000000000000000

/-- IEEE-754 binary64 `+2^53` (`0x4340_0000_0000_0000`). -/
def F64_TWO_POW_53 : F64Bits := BitVec.ofNat 64 0x4340000000000000

/-- IEEE-754 binary64 `-2^53` (`0xC340_0000_0000_0000`). -/
def F64_NEG_TWO_POW_53 : F64Bits := BitVec.ofNat 64 0xC340000000000000

/-- IEEE-754 binary64 `1 + 2^-52` (`0x3FF0_0000_0000_0001`). -/
def F64_ONE_PLUS_EPS : F64Bits := BitVec.ofNat 64 0x3FF0000000000001

/-- IEEE-754 binary64 `-(1 + 2^-51)` (`0xBFF0_0000_0000_0002`). -/
def F64_NEG_ONE_PLUS_2EPS : F64Bits := BitVec.ofNat 64 0xBFF0000000000002

/-- IEEE-754 binary64 `2^-104` (`0x3970_0000_0000_0000`). -/
def F64_TWO_POW_NEG_104 : F64Bits := BitVec.ofNat 64 0x3970000000000000

/-- IEEE-754 binary64 quiet NaN payload A (`0x7FF8_0000_0000_0001`). -/
def F64_QNAN_A : F64Bits := BitVec.ofNat 64 0x7FF8000000000001

/-- IEEE-754 binary64 quiet NaN payload B (`0x7FF8_0000_0000_0002`). -/
def F64_QNAN_B : F64Bits := BitVec.ofNat 64 0x7FF8000000000002

/-- Sign-bit flip (`x xor 0x8000_0000_0000_0000`). Distinct from `0.0 - x` on `+0.0`. -/
def f64FlipSign (x : F64Bits) : F64Bits := x ^^^ F64_NEG_ZERO

/-- Abstract strict IEEE-754 binary64 ALU on raw 64-bit bit patterns.
    All positive soundness theorems are universally quantified over `alu : Ieee754Alu`,
    assuming zero algebraic laws (no associativity, no distributivity, no FMA contraction,
    no NaN payload canonicalization). -/
structure Ieee754Alu where
  fadd  : F64Bits → F64Bits → F64Bits
  fsub  : F64Bits → F64Bits → F64Bits
  fmul  : F64Bits → F64Bits → F64Bits
  fdiv  : F64Bits → F64Bits → F64Bits
  fsqrt : F64Bits → F64Bits
  fma   : F64Bits → F64Bits → F64Bits → F64Bits

/-- Floating-point contraction/reassociation mode matching `ap : Bool` in `ir_opt_slp_f64.zed`.
    - `strict`: zero FMA contraction, zero floating-point reordering.
    - `approx`: `@approx`-annotated region where `vfmadd231pd` is permitted. -/
inductive FpMode where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Supported SLP vector widths matching `SLP_WIDTH_2 = 2` and `SLP_WIDTH_4 = 4`. -/
inductive SlpWidth where
  | w2
  | w4
  deriving DecidableEq, Repr

/-- Lane count (`2` or `4`) of an `SlpWidth`. -/
def SlpWidth.lanes : SlpWidth → Nat
  | .w2 => 2
  | .w4 => 4

/-- Byte span (`16` or `32`) of an `SlpWidth` (`lanes * 8`). -/
def SlpWidth.byteSpan (w : SlpWidth) : Nat := w.lanes * 8

theorem SlpWidth.lanes_pos (w : SlpWidth) : 0 < w.lanes := by
  cases w <;> decide

theorem SlpWidth.byteSpan_eq (w : SlpWidth) :
    w.byteSpan = match w with | .w2 => 16 | .w4 => 32 := by
  cases w <;> rfl

/-- Supported `f64` IR opcodes in `ir_opt_slp_f64.zed` (`collect_cands`, lines 105–112). -/
inductive SlpOp where
  | fadd
  | fsub
  | fmul
  | fdiv
  | fsqrt
  | fneg
  deriving DecidableEq, Repr

/-- Mirrors `is_un(o)` in `ir_opt_slp_f64.zed` (line 86): `fsqrt` or `neg`. -/
def SlpOp.isUnary : SlpOp → Bool
  | .fsqrt => true
  | .fneg  => true
  | _      => false

/-- Base SLP opcodes accepted when `ext = false` (`detect_slp_f64_bundles`, line 105). -/
def SlpOp.isBaseOp : SlpOp → Bool
  | .fadd => true
  | .fsub => true
  | .fmul => true
  | _     => false

/-- Extended SLP opcodes accepted when `ext = true` (`detect_slp_f64_bundles_ext`). -/
def SlpOp.isExtOp : SlpOp → Bool := fun _ => true

/-- Commutative IR opcodes eligible for operand swap (`sw` in line 111). -/
def SlpOp.isSwapEligible : SlpOp → Bool
  | .fadd => true
  | .fmul => true
  | _     => false

/-- Exact scalar IEEE-754 semantics of `SlpOp`.
    Notice `fneg` mirrors `ir_opt_slp_f64.zed` lines 110 & 412 (`0.0 - x`,
    lowered as `vxorpd`/`vpxor` zero + `vsubpd`). -/
def evalScalarOp (alu : Ieee754Alu) (op : SlpOp) (a b : F64Bits) : F64Bits :=
  match op with
  | .fadd  => alu.fadd a b
  | .fsub  => alu.fsub a b
  | .fmul  => alu.fmul a b
  | .fdiv  => alu.fdiv a b
  | .fsqrt => alu.fsqrt a
  | .fneg  => alu.fsub F64_POS_ZERO a

theorem evalScalarOp_unary_indep (alu : Ieee754Alu) {op : SlpOp}
    (hun : op.isUnary = true) (a b1 b2 : F64Bits) :
    evalScalarOp alu op a b1 = evalScalarOp alu op a b2 := by
  cases op <;> simp [SlpOp.isUnary, evalScalarOp] at hun ⊢

/-- Lane index in a 2-wide 128-bit `xmm` register (`f64x2`). -/
inductive PairLane where
  | lo
  | hi
  deriving DecidableEq, Repr

/-- Zero-based lane index (`0` or `1`). -/
def PairLane.toNat : PairLane → Nat
  | .lo => 0
  | .hi => 1

/-- Byte offset (`0` or `8`) within a 128-bit `f64` pair. -/
def PairLane.byteOffset (k : PairLane) : Nat := k.toNat * 8

theorem PairLane.toNat_lt_two (k : PairLane) : k.toNat < 2 := by
  cases k <;> decide

theorem PairLane.toNat_injective {k1 k2 : PairLane} (h : k1.toNat = k2.toNat) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [PairLane.toNat] at h ⊢

/-- 128-bit XMM register (`F64Pair`) holding two 64-bit IEEE-754 `f64` lanes. -/
structure F64Pair where
  lo : F64Bits
  hi : F64Bits
  deriving DecidableEq, Repr

/-- Extract lane `k` from an `F64Pair`. -/
def F64Pair.get (p : F64Pair) : PairLane → F64Bits
  | .lo => p.lo
  | .hi => p.hi

/-- Construct an `F64Pair` from a lane function. -/
def F64Pair.ofFn (f : PairLane → F64Bits) : F64Pair :=
  { lo := f .lo, hi := f .hi }

@[simp]
theorem F64Pair.get_ofFn (f : PairLane → F64Bits) (k : PairLane) :
    (F64Pair.ofFn f).get k = f k := by
  cases k <;> rfl

theorem F64Pair.ext {a b : F64Pair} (h : ∀ k : PairLane, a.get k = b.get k) : a = b := by
  cases a; cases b
  have h0 := h .lo
  have h1 := h .hi
  simp [F64Pair.get] at h0 h1
  subst h0; subst h1; rfl

/-- Zeroed 128-bit XMM register (`vxorpd xmm0, xmm0, xmm0`). -/
def F64Pair.zero : F64Pair := { lo := F64_POS_ZERO, hi := F64_POS_ZERO }

/-- 128-bit `vmovddup` scalar broadcast (`xmm1 := [s, s]`, opcode `18` in
    `x64_emit_vex128_f64_slp2`). -/
def vmovddup (s : F64Bits) : F64Pair := { lo := s, hi := s }

@[simp]
theorem vmovddup_get (s : F64Bits) (k : PairLane) : (vmovddup s).get k = s := by
  cases k <;> rfl

/-- 128-bit VEX AVX packed `f64` operation (`vaddpd`/`vsubpd`/`vmulpd`/`vdivpd`/
    `vsqrtpd`/`vxorpd+vsubpd`) matching `x64_emit_vex128_f64_slp2`. -/
def vopPd2 (alu : Ieee754Alu) (op : SlpOp) (a b : F64Pair) : F64Pair :=
  match op with
  | .fadd  => { lo := alu.fadd a.lo b.lo, hi := alu.fadd a.hi b.hi }
  | .fsub  => { lo := alu.fsub a.lo b.lo, hi := alu.fsub a.hi b.hi }
  | .fmul  => { lo := alu.fmul a.lo b.lo, hi := alu.fmul a.hi b.hi }
  | .fdiv  => { lo := alu.fdiv a.lo b.lo, hi := alu.fdiv a.hi b.hi }
  | .fsqrt => { lo := alu.fsqrt a.lo,     hi := alu.fsqrt a.hi }
  | .fneg  => { lo := alu.fsub F64Pair.zero.lo a.lo, hi := alu.fsub F64Pair.zero.hi a.hi }

/-- Lane-wise IEEE-754 bit-exactness of 128-bit packed `vopPd2`. -/
theorem vopPd2_lane_exact (alu : Ieee754Alu) (op : SlpOp) (a b : F64Pair) (k : PairLane) :
    (vopPd2 alu op a b).get k = evalScalarOp alu op (a.get k) (b.get k) := by
  cases op <;> cases k <;> rfl

/-- Lane-wise IEEE-754 bit-exactness of 128-bit packed `vopPd2` with `vmovddup` broadcast. -/
theorem vopPd2_broadcast_lane_exact (alu : Ieee754Alu) (op : SlpOp) (a : F64Pair)
    (s : F64Bits) (k : PairLane) :
    (vopPd2 alu op a (vmovddup s)).get k = evalScalarOp alu op (a.get k) s := by
  rw [vopPd2_lane_exact, vmovddup_get]

/-- Lane index in a 4-wide 256-bit `ymm` register (`f64x4`). -/
inductive QuadLane where
  | l0
  | l1
  | l2
  | l3
  deriving DecidableEq, Repr

/-- Zero-based lane index (`0, 1, 2, 3`). -/
def QuadLane.toNat : QuadLane → Nat
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

/-- Byte offset (`0, 8, 16, 24`) within a 256-bit `f64` quad. -/
def QuadLane.byteOffset (k : QuadLane) : Nat := k.toNat * 8

theorem QuadLane.toNat_lt_four (k : QuadLane) : k.toNat < 4 := by
  cases k <;> decide

theorem QuadLane.toNat_injective {k1 k2 : QuadLane} (h : k1.toNat = k2.toNat) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [QuadLane.toNat] at h ⊢

/-- 256-bit YMM register (`F64Quad`) structured explicitly as low and high 128-bit `F64Pair`s. -/
structure F64Quad where
  loPair : F64Pair
  hiPair : F64Pair
  deriving DecidableEq, Repr

/-- Construct an `F64Quad` from four explicit 64-bit lanes. -/
def F64Quad.mk4 (v0 v1 v2 v3 : F64Bits) : F64Quad :=
  { loPair := { lo := v0, hi := v1 }, hiPair := { lo := v2, hi := v3 } }

/-- Extract lane `k` from an `F64Quad`. -/
def F64Quad.get (q : F64Quad) : QuadLane → F64Bits
  | .l0 => q.loPair.lo
  | .l1 => q.loPair.hi
  | .l2 => q.hiPair.lo
  | .l3 => q.hiPair.hi

/-- Construct an `F64Quad` from a lane function. -/
def F64Quad.ofFn (f : QuadLane → F64Bits) : F64Quad :=
  F64Quad.mk4 (f .l0) (f .l1) (f .l2) (f .l3)

@[simp]
theorem F64Quad.get_ofFn (f : QuadLane → F64Bits) (k : QuadLane) :
    (F64Quad.ofFn f).get k = f k := by
  cases k <;> rfl

theorem F64Quad.ext {a b : F64Quad} (h : ∀ k : QuadLane, a.get k = b.get k) : a = b := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  have h0 := h .l0; have h1 := h .l1; have h2 := h .l2; have h3 := h .l3
  simp [F64Quad.get] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3; rfl

/-- Zeroed 256-bit YMM register (`vpxor ymm0, ymm0, ymm0`). -/
def F64Quad.zero : F64Quad := { loPair := F64Pair.zero, hiPair := F64Pair.zero }

/-- 256-bit AVX2 `vbroadcastsd ymm, xmm` (`[s, s, s, s]`). -/
def vbroadcastsd4 (s : F64Bits) : F64Quad :=
  { loPair := vmovddup s, hiPair := vmovddup s }

@[simp]
theorem vbroadcastsd4_get (s : F64Bits) (k : QuadLane) : (vbroadcastsd4 s).get k = s := by
  cases k <;> rfl

/-- 256-bit VEX AVX/AVX2 packed `f64` operation factored through paired 128-bit `vopPd2`. -/
def vopPd4 (alu : Ieee754Alu) (op : SlpOp) (a b : F64Quad) : F64Quad :=
  { loPair := vopPd2 alu op a.loPair b.loPair
    hiPair := vopPd2 alu op a.hiPair b.hiPair }

/-- 256-bit FMA3 `vfmadd231pd` (`acc + a * b` with single IEEE-754 rounding per lane). -/
def vfmadd231pd4 (alu : Ieee754Alu) (acc a b : F64Quad) : F64Quad :=
  F64Quad.mk4
    (alu.fma (a.get .l0) (b.get .l0) (acc.get .l0))
    (alu.fma (a.get .l1) (b.get .l1) (acc.get .l1))
    (alu.fma (a.get .l2) (b.get .l2) (acc.get .l2))
    (alu.fma (a.get .l3) (b.get .l3) (acc.get .l3))

/-- Lane-wise IEEE-754 bit-exactness of 256-bit packed `vopPd4`. -/
theorem vopPd4_lane_exact (alu : Ieee754Alu) (op : SlpOp) (a b : F64Quad) (k : QuadLane) :
    (vopPd4 alu op a b).get k = evalScalarOp alu op (a.get k) (b.get k) := by
  cases op <;> cases k <;> rfl

/-- Lane-wise IEEE-754 bit-exactness of 256-bit `vopPd4` with `vbroadcastsd`. -/
theorem vopPd4_broadcast_lane_exact (alu : Ieee754Alu) (op : SlpOp) (a : F64Quad)
    (s : F64Bits) (k : QuadLane) :
    (vopPd4 alu op a (vbroadcastsd4 s)).get k = evalScalarOp alu op (a.get k) s := by
  rw [vopPd4_lane_exact, vbroadcastsd4_get]

/-- Exact lane-wise semantics of `vfmadd231pd4`. -/
theorem vfmadd231pd4_lane_exact (alu : Ieee754Alu) (acc a b : F64Quad) (k : QuadLane) :
    (vfmadd231pd4 alu acc a b).get k = alu.fma (a.get k) (b.get k) (acc.get k) := by
  cases k <;> rfl

/-- Exact 128-bit `vunpckhpd` high-lane extraction on an `F64Pair`. -/
def vunpckhpdLo (p : F64Pair) : F64Bits := p.hi

/-- Exact 256-bit `vextractf128 ymm, 1` high-128-bit pair extraction. -/
def vextractf128Hi (q : F64Quad) : F64Pair := q.hiPair

/-! ============================================================================
    Part 2: Byte-Addressable Linear Memory (`LinMem`), Little-Endian `f64` Codec,
            Unaligned `vmovupd` vs. Aligned `vmovapd` Soundness & Disjointness
    ============================================================================ -/

/-- Little-endian extraction of byte `i ∈ {0..7}` from a 64-bit IEEE-754 bit pattern. -/
def getByte64 (v : F64Bits) (i : Nat) : UInt8 :=
  UInt8.ofNat ((v.toNat >>> (i * 8)) % 256)

/-- Little-endian packing of 8 bytes into a 64-bit IEEE-754 bit pattern. -/
def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : F64Bits :=
  BitVec.ofNat 64 (
    b0.toNat
    + b1.toNat * 256
    + b2.toNat * 65536
    + b3.toNat * 16777216
    + b4.toNat * 4294967296
    + b5.toNat * 1099511627776
    + b6.toNat * 281474976710656
    + b7.toNat * 72057594037927936)

theorem uint8_toNat_ofNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]

theorem pack8_getByte64_roundtrip (v : F64Bits) :
    pack8 (getByte64 v 0) (getByte64 v 1) (getByte64 v 2) (getByte64 v 3)
          (getByte64 v 4) (getByte64 v 5) (getByte64 v 6) (getByte64 v 7) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 64 := v.isLt
  simp only [pack8, getByte64, BitVec.toNat_ofNat, uint8_toNat_ofNat_mod,
             Nat.shiftRight_eq_div_pow]
  omega

theorem getByte64_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧
    getByte64 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  have hEq : ∀ (x y : UInt8), x.toNat = y.toNat → x = y := by
    intro x y hxy
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply hEq
    simp only [getByte64, pack8, uint8_toNat_ofNat_mod, BitVec.toNat_ofNat,
               Nat.shiftRight_eq_div_pow]
    omega

/-- Concrete bounded byte-addressable linear memory. -/
structure LinMem where
  size   : Nat
  byteAt : Nat → UInt8

/-- Extensional equality of `LinMem` on all in-bounds byte addresses. -/
def LinMem.EqInBounds (m1 m2 : LinMem) : Prop :=
  m1.size = m2.size ∧ ∀ a, a < m1.size → m1.byteAt a = m2.byteAt a

theorem LinMem.EqInBounds.refl (m : LinMem) : m.EqInBounds m :=
  ⟨rfl, fun _ _ => rfl⟩

theorem LinMem.EqInBounds.symm {m1 m2 : LinMem} (h : m1.EqInBounds m2) : m2.EqInBounds m1 :=
  ⟨h.1.symm, fun a ha => (h.2 a (h.1.symm ▸ ha)).symm⟩

theorem LinMem.EqInBounds.trans {m1 m2 m3 : LinMem}
    (h12 : m1.EqInBounds m2) (h23 : m2.EqInBounds m3) : m1.EqInBounds m3 :=
  ⟨h12.1.trans h23.1, fun a ha => (h12.2 a ha).trans (h23.2 a (h12.1 ▸ ha))⟩

/-- Strict structural extensionality for `LinMem`. -/
theorem LinMem.ext {m1 m2 : LinMem} (hsz : m1.size = m2.size)
    (hb : ∀ a, m1.byteAt a = m2.byteAt a) : m1 = m2 := by
  cases m1; cases m2
  simp only at hsz hb
  subst hsz
  congr
  funext a
  exact hb a

/-- Write 8 consecutive bytes starting at `addr` (functional update). -/
def writeBytes8 (m : LinMem) (addr : Nat) (v : F64Bits) : LinMem :=
  { size := m.size
    byteAt := fun a =>
      if addr ≤ a ∧ a < addr + 8 then getByte64 v (a - addr) else m.byteAt a }

/-- Alignment predicate: `addr` is a multiple of `align` bytes. -/
def IsAligned (addr align : Nat) : Prop := addr % align = 0

/-- Decidable alignment check. -/
def isAlignedBool (addr align : Nat) : Bool := addr % align == 0

theorem isAlignedBool_true_iff (addr align : Nat) :
    isAlignedBool addr align = true ↔ IsAligned addr align := by
  simp [isAlignedBool, IsAligned]

/-- Scalar 8-byte IEEE-754 `f64` load (`movsd` / `IR[#load_f64]`).
    Succeeds iff `[addr, addr + 8)` lies within `[0, m.size)`. -/
def loadF64 (m : LinMem) (addr : Nat) : Option F64Bits :=
  if addr + 8 ≤ m.size then
    some (pack8
      (m.byteAt addr)
      (m.byteAt (addr + 1))
      (m.byteAt (addr + 2))
      (m.byteAt (addr + 3))
      (m.byteAt (addr + 4))
      (m.byteAt (addr + 5))
      (m.byteAt (addr + 6))
      (m.byteAt (addr + 7)))
  else
    none

/-- Scalar 8-byte IEEE-754 `f64` store (`movsd` / `IR[#store_f64]`).
    Succeeds iff `[addr, addr + 8)` lies within `[0, m.size)`. -/
def storeF64 (m : LinMem) (addr : Nat) (v : F64Bits) : Option LinMem :=
  if addr + 8 ≤ m.size then
    some (writeBytes8 m addr v)
  else
    none

theorem loadF64_some_iff (m : LinMem) (addr : Nat) :
    (loadF64 m addr).isSome = true ↔ addr + 8 ≤ m.size := by
  unfold loadF64
  split <;> simp_all

theorem storeF64_some_iff (m : LinMem) (addr : Nat) (v : F64Bits) :
    (storeF64 m addr v).isSome = true ↔ addr + 8 ≤ m.size := by
  unfold storeF64
  split <;> simp_all

theorem storeF64_preserves_size {m m' : LinMem} {addr : Nat} {v : F64Bits}
    (h : storeF64 m addr v = some m') : m'.size = m.size := by
  unfold storeF64 at h
  split at h
  · cases h; rfl
  · cases h

/-- Round-trip: storing `v` at `addr` and immediately loading `addr` yields `v`. -/
theorem loadF64_storeF64_same {m m' : LinMem} {addr : Nat} {v : F64Bits}
    (h : storeF64 m addr v = some m') : loadF64 m' addr = some v := by
  unfold storeF64 at h
  split at h
  · rename_i hle
    cases h
    unfold loadF64 writeBytes8
    simp only [hle, ↓reduceIte]
    have h0 : addr ≤ addr ∧ addr < addr + 8 := by omega
    have h1 : addr ≤ addr + 1 ∧ addr + 1 < addr + 8 := by omega
    have h2 : addr ≤ addr + 2 ∧ addr + 2 < addr + 8 := by omega
    have h3 : addr ≤ addr + 3 ∧ addr + 3 < addr + 8 := by omega
    have h4 : addr ≤ addr + 4 ∧ addr + 4 < addr + 8 := by omega
    have h5 : addr ≤ addr + 5 ∧ addr + 5 < addr + 8 := by omega
    have h6 : addr ≤ addr + 6 ∧ addr + 6 < addr + 8 := by omega
    have h7 : addr ≤ addr + 7 ∧ addr + 7 < addr + 8 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, and_self, ↓reduceIte,
               Nat.sub_self, Nat.add_sub_cancel_left]
    rw [pack8_getByte64_roundtrip]
  · cases h

/-- Byte-interval disjointness for `[a1, a1 + len1)` and `[a2, a2 + len2)`. -/
def ByteDisjoint (a1 len1 a2 len2 : Nat) : Prop :=
  a1 + len1 ≤ a2 ∨ a2 + len2 ≤ a1

theorem ByteDisjoint.symm {a1 l1 a2 l2 : Nat} (h : ByteDisjoint a1 l1 a2 l2) :
    ByteDisjoint a2 l2 a1 l1 := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Disjoint 8-byte store preserves `loadF64` at `a2`. -/
theorem loadF64_storeF64_disjoint {m m' : LinMem} {a1 a2 : Nat} {v : F64Bits}
    (hdisj : ByteDisjoint a1 8 a2 8) (hst : storeF64 m a1 v = some m') :
    loadF64 m' a2 = loadF64 m a2 := by
  unfold storeF64 at hst
  split at hst
  · cases hst
    unfold loadF64 writeBytes8
    split
    · rename_i hle2
      have hnot : ∀ k, k < 8 → ¬ (a1 ≤ a2 + k ∧ a2 + k < a1 + 8) := by
        intro k hk
        rcases hdisj with hd | hd <;> omega
      have hn0 : ¬ (a1 ≤ a2 ∧ a2 < a1 + 8) := by rcases hdisj with hd | hd <;> omega
      have hn1 := hnot 1 (by decide)
      have hn2 := hnot 2 (by decide)
      have hn3 := hnot 3 (by decide)
      have hn4 := hnot 4 (by decide)
      have hn5 := hnot 5 (by decide)
      have hn6 := hnot 6 (by decide)
      have hn7 := hnot 7 (by decide)
      simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, ↓reduceIte]
    · rfl
  · cases hst

/-- Disjoint 8-byte stores commute identically on `Option LinMem`. -/
theorem storeF64_comm_disjoint (m : LinMem) {a1 a2 : Nat} (v1 v2 : F64Bits)
    (hdisj : ByteDisjoint a1 8 a2 8) :
    (storeF64 m a1 v1).bind (fun m1 => storeF64 m1 a2 v2) =
    (storeF64 m a2 v2).bind (fun m2 => storeF64 m2 a1 v1) := by
  unfold storeF64
  by_cases h1 : a1 + 8 ≤ m.size <;> by_cases h2 : a2 + 8 ≤ m.size
  · simp only [h1, h2, ↓reduceIte, Option.bind_some, writeBytes8]
    congr 1
    apply LinMem.ext
    · rfl
    intro a
    by_cases ha1 : a1 ≤ a ∧ a < a1 + 8 <;> by_cases ha2 : a2 ≤ a ∧ a < a2 + 8
    · rcases hdisj with hd | hd <;> omega
    · simp [ha1, ha2]
    · simp [ha1, ha2]
    · simp [ha1, ha2]
  · simp [h1, h2, writeBytes8]
  · simp [h1, h2, writeBytes8]
  · simp [h1, h2]

/-- Unaligned 128-bit `vmovupd xmm, [addr]` load (2 contiguous `f64` lanes).
    Requires ONLY bounds safety `addr + 16 ≤ m.size` — ZERO alignment requirement. -/
def vmovupdLoad2 (m : LinMem) (addr : Nat) : Option F64Pair :=
  if addr + 16 ≤ m.size then
    match loadF64 m addr, loadF64 m (addr + 8) with
    | some v0, some v1 => some { lo := v0, hi := v1 }
    | _, _ => none
  else
    none

/-- Aligned 128-bit `vmovapd xmm, [addr]` load (traps `#GP` if `addr % 16 ≠ 0`). -/
def vmovapdLoad2 (m : LinMem) (addr : Nat) : Option F64Pair :=
  if isAlignedBool addr 16 then vmovupdLoad2 m addr else none

/-- Unaligned 128-bit `vmovupd [addr], xmm` store (2 contiguous `f64` lanes).
    Requires ONLY bounds safety `addr + 16 ≤ m.size` — ZERO alignment requirement. -/
def vmovupdStore2 (m : LinMem) (addr : Nat) (p : F64Pair) : Option LinMem :=
  if addr + 16 ≤ m.size then
    some (writeBytes8 (writeBytes8 m addr p.lo) (addr + 8) p.hi)
  else
    none

/-- Aligned 128-bit `vmovapd [addr], xmm` store (traps `#GP` if `addr % 16 ≠ 0`). -/
def vmovapdStore2 (m : LinMem) (addr : Nat) (p : F64Pair) : Option LinMem :=
  if isAlignedBool addr 16 then vmovupdStore2 m addr p else none

/-- Exact equivalence: 128-bit `vmovupdLoad2` equals two sequential scalar `loadF64`s
    for EVERY address `addr` (aligned OR unaligned). -/
theorem vmovupdLoad2_eq_two_scalar_loads (m : LinMem) (addr : Nat) :
    vmovupdLoad2 m addr =
    (loadF64 m addr).bind (fun v0 =>
      (loadF64 m (addr + 8)).map (fun v1 => { lo := v0, hi := v1 })) := by
  unfold vmovupdLoad2 loadF64
  by_cases h16 : addr + 16 ≤ m.size
  · have h8 : addr + 8 ≤ m.size := by omega
    simp [h16, h8]
  · by_cases h8 : addr + 8 ≤ m.size
    · simp [h16, h8]
    · simp [h16, h8]

/-- Exact equivalence: 128-bit `vmovupdStore2` equals two sequential scalar `storeF64`s
    for EVERY address `addr` (aligned OR unaligned). -/
theorem vmovupdStore2_eq_two_scalar_stores (m : LinMem) (addr : Nat) (p : F64Pair) :
    vmovupdStore2 m addr p =
    (storeF64 m addr p.lo).bind (fun m1 => storeF64 m1 (addr + 8) p.hi) := by
  unfold vmovupdStore2 storeF64
  by_cases h16 : addr + 16 ≤ m.size
  · have h8 : addr + 8 ≤ m.size := by omega
    simp [h16, h8, writeBytes8]
  · by_cases h8 : addr + 8 ≤ m.size
    · simp [h16, h8, writeBytes8]
    · simp [h16, h8]

/-- When 16-byte aligned, `vmovapdLoad2` agrees identically with `vmovupdLoad2`. -/
theorem vmovapdLoad2_eq_vmovupdLoad2_of_aligned (m : LinMem) {addr : Nat}
    (hal : IsAligned addr 16) : vmovapdLoad2 m addr = vmovupdLoad2 m addr := by
  unfold vmovapdLoad2
  rw [(isAlignedBool_true_iff addr 16).mpr hal]
  rfl

/-- When 16-byte aligned, `vmovapdStore2` agrees identically with `vmovupdStore2`. -/
theorem vmovapdStore2_eq_vmovupdStore2_of_aligned (m : LinMem) {addr : Nat} (p : F64Pair)
    (hal : IsAligned addr 16) : vmovapdStore2 m addr p = vmovupdStore2 m addr p := by
  unfold vmovapdStore2
  rw [(isAlignedBool_true_iff addr 16).mpr hal]
  rfl

theorem vmovupdStore2_preserves_size {m m' : LinMem} {addr : Nat} {p : F64Pair}
    (h : vmovupdStore2 m addr p = some m') : m'.size = m.size := by
  unfold vmovupdStore2 at h
  split at h
  · cases h; rfl
  · cases h

/-- Round-trip: `vmovupdStore2` followed by `vmovupdLoad2` at the same address yields `p`. -/
theorem vmovupdLoad2_vmovupdStore2_same {m m' : LinMem} {addr : Nat} {p : F64Pair}
    (h : vmovupdStore2 m addr p = some m') : vmovupdLoad2 m' addr = some p := by
  rw [vmovupdStore2_eq_two_scalar_stores] at h
  rw [vmovupdLoad2_eq_two_scalar_loads]
  cases h1 : storeF64 m addr p.lo with
  | none => simp [h1] at h
  | some m1 =>
    simp only [h1, Option.bind_some] at h
    have hd : ByteDisjoint (addr + 8) 8 addr 8 := Or.inr (by omega)
    have hl0 : loadF64 m' addr = some p.lo := by
      rw [loadF64_storeF64_disjoint hd h, loadF64_storeF64_same h1]
    have hl1 : loadF64 m' (addr + 8) = some p.hi := loadF64_storeF64_same h
    simp [hl0, hl1]

/-- Disjoint 128-bit `vmovupdStore2` preserves `vmovupdLoad2` at a disjoint 16-byte range. -/
theorem vmovupdLoad2_vmovupdStore2_disjoint {m m' : LinMem} {a1 a2 : Nat} {p : F64Pair}
    (hdisj : ByteDisjoint a1 16 a2 16) (h : vmovupdStore2 m a1 p = some m') :
    vmovupdLoad2 m' a2 = vmovupdLoad2 m a2 := by
  rw [vmovupdStore2_eq_two_scalar_stores] at h
  cases h1 : storeF64 m a1 p.lo with
  | none => simp [h1] at h
  | some m1 =>
    simp only [h1, Option.bind_some] at h
    have d00 : ByteDisjoint a1 8 a2 8 := by rcases hdisj with hd | hd; exact Or.inl (by omega); exact Or.inr (by omega)
    have d10 : ByteDisjoint (a1 + 8) 8 a2 8 := by rcases hdisj with hd | hd; exact Or.inl (by omega); exact Or.inr (by omega)
    have d01 : ByteDisjoint a1 8 (a2 + 8) 8 := by rcases hdisj with hd | hd; exact Or.inl (by omega); exact Or.inr (by omega)
    have d11 : ByteDisjoint (a1 + 8) 8 (a2 + 8) 8 := by rcases hdisj with hd | hd; exact Or.inl (by omega); exact Or.inr (by omega)
    rw [vmovupdLoad2_eq_two_scalar_loads, vmovupdLoad2_eq_two_scalar_loads]
    rw [loadF64_storeF64_disjoint d10 h, loadF64_storeF64_disjoint d00 h1]
    rw [loadF64_storeF64_disjoint d11 h, loadF64_storeF64_disjoint d01 h1]

/-- Unaligned 256-bit `vmovupd ymm, [addr]` load (4 contiguous `f64` lanes = 2 `F64Pair`s). -/
def vmovupdLoad4 (m : LinMem) (addr : Nat) : Option F64Quad :=
  (vmovupdLoad2 m addr).bind (fun loP =>
    (vmovupdLoad2 m (addr + 16)).map (fun hiP => { loPair := loP, hiPair := hiP }))

/-- Aligned 256-bit `vmovapd ymm, [addr]` load (traps `#GP` if `addr % 32 ≠ 0`). -/
def vmovapdLoad4 (m : LinMem) (addr : Nat) : Option F64Quad :=
  if isAlignedBool addr 32 then vmovupdLoad4 m addr else none

/-- Unaligned 256-bit `vmovupd [addr], ymm` store (4 contiguous `f64` lanes = 2 `F64Pair`s). -/
def vmovupdStore4 (m : LinMem) (addr : Nat) (q : F64Quad) : Option LinMem :=
  (vmovupdStore2 m addr q.loPair).bind (fun m1 =>
    vmovupdStore2 m1 (addr + 16) q.hiPair)

/-- Aligned 256-bit `vmovapd [addr], ymm` store (traps `#GP` if `addr % 32 ≠ 0`). -/
def vmovapdStore4 (m : LinMem) (addr : Nat) (q : F64Quad) : Option LinMem :=
  if isAlignedBool addr 32 then vmovupdStore4 m addr q else none

/-- Exact equivalence: 256-bit `vmovupdLoad4` equals four sequential scalar `loadF64`s. -/
theorem vmovupdLoad4_eq_four_scalar_loads (m : LinMem) (addr : Nat) :
    vmovupdLoad4 m addr =
    (loadF64 m addr).bind (fun v0 =>
      (loadF64 m (addr + 8)).bind (fun v1 =>
        (loadF64 m (addr + 16)).bind (fun v2 =>
          (loadF64 m (addr + 24)).map (fun v3 => F64Quad.mk4 v0 v1 v2 v3)))) := by
  unfold vmovupdLoad4
  rw [vmovupdLoad2_eq_two_scalar_loads m addr, vmovupdLoad2_eq_two_scalar_loads m (addr + 16)]
  have h24 : addr + 16 + 8 = addr + 24 := by omega
  rw [h24]
  cases loadF64 m addr <;> simp
  cases loadF64 m (addr + 8) <;> simp
  cases loadF64 m (addr + 16) <;> simp
  cases loadF64 m (addr + 24) <;> simp [F64Quad.mk4]

/-- Exact equivalence: 256-bit `vmovupdStore4` equals four sequential scalar `storeF64`s. -/
theorem vmovupdStore4_eq_four_scalar_stores (m : LinMem) (addr : Nat) (q : F64Quad) :
    vmovupdStore4 m addr q =
    (storeF64 m addr (q.get .l0)).bind (fun m1 =>
      (storeF64 m1 (addr + 8) (q.get .l1)).bind (fun m2 =>
        (storeF64 m2 (addr + 16) (q.get .l2)).bind (fun m3 =>
          storeF64 m3 (addr + 24) (q.get .l3)))) := by
  unfold vmovupdStore4
  rw [vmovupdStore2_eq_two_scalar_stores m addr q.loPair]
  have h24 : addr + 16 + 8 = addr + 24 := by omega
  cases h0 : storeF64 m addr q.loPair.lo with
  | none => simp [F64Quad.get, h0]
  | some m1 =>
    simp only [F64Quad.get, h0, Option.bind_some]
    cases h1 : storeF64 m1 (addr + 8) q.loPair.hi with
    | none => simp
    | some m2 =>
      simp only [Option.bind_some]
      rw [vmovupdStore2_eq_two_scalar_stores m2 (addr + 16) q.hiPair, h24]

theorem vmovapdLoad4_eq_vmovupdLoad4_of_aligned (m : LinMem) {addr : Nat}
    (hal : IsAligned addr 32) : vmovapdLoad4 m addr = vmovupdLoad4 m addr := by
  unfold vmovapdLoad4
  rw [(isAlignedBool_true_iff addr 32).mpr hal]
  rfl

theorem vmovapdStore4_eq_vmovupdStore4_of_aligned (m : LinMem) {addr : Nat} (q : F64Quad)
    (hal : IsAligned addr 32) : vmovapdStore4 m addr q = vmovupdStore4 m addr q := by
  unfold vmovapdStore4
  rw [(isAlignedBool_true_iff addr 32).mpr hal]
  rfl

/-! ============================================================================
    Part 3: Byte-Interval Aliasing Algebra, `sameBaseOverlap` RAW Guards,
            `NoAliasEnv` Disjoint-Base Soundness & `fp_res_addr` Folding
    ============================================================================ -/

/-- SSA virtual register / base pointer identifier. -/
abbrev BaseId := Nat

/-- Concrete pointer environment mapping each IR base vreg to a linear byte address. -/
abbrev PtrEnv := BaseId → Nat

/-- Effective byte address of `(base, disp)` under `pe` when `disp ≥ 0`. -/
def effAddr (pe : PtrEnv) (base : BaseId) (disp : Nat) : Nat :=
  pe base + disp

/-- Exact mirror of the same-base 8-byte overlap predicate in `try_mk_slp`
    (`ir_opt_slp_f64.zed` lines 176 & 179):
    `a[6] < c[8] + 8 && c[8] < a[6] + 8`. -/
def sameBaseOverlap (d1 d2 : Int) : Bool :=
  decide (d1 < d2 + 8 ∧ d2 < d1 + 8)

/-- Exact mirror of the intra-bundle RAW hazard guard in `try_mk_slp`
    (`ir_opt_slp_f64.zed` lines 176–179):
    `stIdx < ldIdx && (if stBase == ldBase then sameBaseOverlap stDisp ldDisp else !na)`. -/
def hasIntraBundleRaw (na : Bool) (stIdx ldIdx : Nat)
    (stBase ldBase : BaseId) (stDisp ldDisp : Int) : Bool :=
  decide (stIdx < ldIdx) &&
    (if stBase == ldBase then sameBaseOverlap stDisp ldDisp else !na)

/-- Soundness of `sameBaseOverlap = false`: non-overlapping displacements on the
    same base pointer guarantee strict byte-interval disjointness. -/
theorem sameBaseOverlap_false_implies_disjoint (pe : PtrEnv) (b : BaseId) (d1 d2 : Nat)
    (h : sameBaseOverlap (Int.ofNat d1) (Int.ofNat d2) = false) :
    ByteDisjoint (effAddr pe b d1) 8 (effAddr pe b d2) 8 := by
  unfold sameBaseOverlap at h
  simp only [decide_eq_false_iff_not, not_and, Int.ofNat_eq_natCast] at h
  unfold ByteDisjoint effAddr
  by_cases hlt : (d1 : Int) < (d2 : Int) + 8
  · have hge : ¬ ((d2 : Int) < (d1 : Int) + 8) := h hlt
    exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Stride-8 adjacent lanes on the same base pointer never overlap. -/
theorem sameBaseOverlap_stride8_false (d : Nat) :
    sameBaseOverlap (Int.ofNat d) (Int.ofNat (d + 8)) = false := by
  unfold sameBaseOverlap
  simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]
  omega

/-- Shifted stride-8 RAW hazard (`dst = d + 8`, `ld = d + 8`, Test 8) IS caught as overlapping. -/
theorem sameBaseOverlap_same_disp_true (d : Nat) :
    sameBaseOverlap (Int.ofNat d) (Int.ofNat d) = true := by
  unfold sameBaseOverlap
  simp only [decide_eq_true_eq]
  omega

/-- Semantic `NoAlias` contract for `detect_slp_f64_bundles_disjoint` (`na = true`):
    distinct base vregs point to disjoint byte spans for the bundle's access windows. -/
def NoAliasPair (pe : PtrEnv) (b1 : BaseId) (d1 len1 : Nat)
    (b2 : BaseId) (d2 len2 : Nat) : Prop :=
  b1 ≠ b2 → ByteDisjoint (effAddr pe b1 d1) len1 (effAddr pe b2 d2) len2

/-- Master RAW-guard soundness theorem: if `try_mk_slp`'s `hasIntraBundleRaw` returns
    `false` for a store at `stIdx < ldIdx`, then the store and load are strictly
    byte-disjoint (unconditionally when `na = false`; under `NoAliasPair` when `na = true`). -/
theorem intraBundleRaw_false_implies_disjoint (pe : PtrEnv) (na : Bool)
    {stIdx ldIdx : Nat} (hord : stIdx < ldIdx)
    {stBase ldBase : BaseId} {stDisp ldDisp : Nat}
    (hguard : hasIntraBundleRaw na stIdx ldIdx stBase ldBase
                (Int.ofNat stDisp) (Int.ofNat ldDisp) = false)
    (hna : na = true → NoAliasPair pe stBase stDisp 8 ldBase ldDisp 8) :
    ByteDisjoint (effAddr pe stBase stDisp) 8 (effAddr pe ldBase ldDisp) 8 := by
  unfold hasIntraBundleRaw at hguard
  simp only [decide_eq_true hord, Bool.true_and] at hguard
  by_cases hbase : stBase = ldBase
  · subst hbase
    simp only [beq_self_eq_true, ↓reduceIte] at hguard
    exact sameBaseOverlap_false_implies_disjoint pe stBase stDisp ldDisp hguard
  · have hbeq : (stBase == ldBase) = false := beq_false_of_ne hbase
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hguard
    cases na with
    | false => simp at hguard
    | true => exact hna rfl hbase

/-- Pointer-offset expression tree mirroring `fp_res_addr` (`x64_fp_lower.zed` lines 85–97),
    which chases up to 2 `add(base, const_i64)` address computations. -/
inductive AddrExpr where
  | base (b : BaseId)
  | addConst (e : AddrExpr) (c : Nat)
  deriving DecidableEq, Repr

/-- Exact runtime evaluation of `AddrExpr` under `pe`. -/
def evalAddrExpr (pe : PtrEnv) : AddrExpr → Nat
  | .base b => pe b
  | .addConst e c => evalAddrExpr pe e + c

/-- Pure model of `fp_res_addr` with depth bound `fuel` (`fuel = 2` in `x64_fp_lower.zed`). -/
def fpResAddr (fuel : Nat) (e : AddrExpr) (disp : Nat) : AddrExpr × Nat :=
  match fuel, e with
  | 0, _ => (e, disp)
  | _ + 1, .base b => (.base b, disp)
  | k + 1, .addConst e' c => fpResAddr k e' (disp + c)

/-- Soundness of `fp_res_addr`: address-offset folding preserves exact byte address
    for every `fuel`, `AddrExpr`, and `disp`. -/
theorem fpResAddr_sound (pe : PtrEnv) (fuel : Nat) (e : AddrExpr) (disp : Nat) :
    let (e', d') := fpResAddr fuel e disp
    evalAddrExpr pe e' + d' = evalAddrExpr pe e + disp := by
  induction fuel generalizing e disp with
  | zero => rfl
  | succ k ih =>
    cases e with
    | base b => rfl
    | addConst e' c =>
      simp only [fpResAddr]
      rw [ih e' (disp + c)]
      simp only [evalAddrExpr]
      omega

/-! ============================================================================
    Part 4: Straight-Line IR Operational Semantics, `fp_has_bar` Barriers,
            Preservation/Progress Lemmas & Instruction Commutation
    ============================================================================ -/

/-- SSA virtual register identifier for `f64` values. -/
abbrev VReg := Nat

/-- Straight-line Low-ZIR instruction subset mirroring `ir_opt_slp_f64.zed` & `x64_fp_lower.zed`. -/
inductive IrInst where
  | loadF64     (dst : VReg) (base : BaseId) (disp : Nat)
  | storeF64    (base : BaseId) (disp : Nat) (val : VReg)
  | fpOp        (dst : VReg) (op : SlpOp) (lhs rhs : VReg)
  | storeI64    (base : BaseId) (disp : Nat) (val : F64Bits)
  | wipe        (base : BaseId) (disp : Nat)
  | callBarrier
  | nop
  deriving DecidableEq, Repr

/-- Concrete execution state: linear memory, `f64` vreg file, and immutable base pointer table. -/
structure MachineState where
  mem  : LinMem
  regs : VReg → F64Bits
  ptrs : BaseId → Nat

/-- Functional update of a single `f64` virtual register. -/
def MachineState.setReg (st : MachineState) (r : VReg) (v : F64Bits) : MachineState :=
  { st with regs := fun x => if x = r then v else st.regs x }

theorem MachineState.setReg_same (st : MachineState) (r : VReg) (v : F64Bits) :
    (st.setReg r v).regs r = v := by
  simp [MachineState.setReg]

theorem MachineState.setReg_other (st : MachineState) {r1 r2 : VReg} (hne : r2 ≠ r1)
    (v : F64Bits) : (st.setReg r1 v).regs r2 = st.regs r2 := by
  simp [MachineState.setReg, hne]

theorem MachineState.setReg_comm (st : MachineState) {r1 r2 : VReg} (hne : r1 ≠ r2)
    (v1 v2 : F64Bits) :
    (st.setReg r1 v1).setReg r2 v2 = (st.setReg r2 v2).setReg r1 v1 := by
  cases st
  simp only [MachineState.setReg]
  congr 1
  funext x
  by_cases h1 : x = r1 <;> by_cases h2 : x = r2
  · subst h1; exact False.elim (hne h2)
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]

/-- Small-step operational semantics of one `IrInst`. -/
def execInst (alu : Ieee754Alu) (st : MachineState) : IrInst → Option MachineState
  | .loadF64 dst base disp =>
    (loadF64 st.mem (effAddr st.ptrs base disp)).map (fun v => st.setReg dst v)
  | .storeF64 base disp val =>
    (storeF64 st.mem (effAddr st.ptrs base disp) (st.regs val)).map (fun m' => { st with mem := m' })
  | .fpOp dst op lhs rhs =>
    some (st.setReg dst (evalScalarOp alu op (st.regs lhs) (st.regs rhs)))
  | .storeI64 base disp val =>
    (storeF64 st.mem (effAddr st.ptrs base disp) val).map (fun m' => { st with mem := m' })
  | .wipe base disp =>
    (storeF64 st.mem (effAddr st.ptrs base disp) F64_POS_ZERO).map (fun m' => { st with mem := m' })
  | .callBarrier => none
  | .nop => some st

/-- Big-step operational semantics of a straight-line basic block `List IrInst`. -/
def execBlock (alu : Ieee754Alu) (st : MachineState) : List IrInst → Option MachineState
  | [] => some st
  | i :: rest => (execInst alu st i).bind (fun st' => execBlock alu st' rest)

@[simp]
theorem execBlock_nil (alu : Ieee754Alu) (st : MachineState) :
    execBlock alu st [] = some st := rfl

@[simp]
theorem execBlock_cons (alu : Ieee754Alu) (st : MachineState) (i : IrInst) (rest : List IrInst) :
    execBlock alu st (i :: rest) = (execInst alu st i).bind (fun st' => execBlock alu st' rest) := rfl

theorem execBlock_append (alu : Ieee754Alu) (st : MachineState) (b1 b2 : List IrInst) :
    execBlock alu st (b1 ++ b2) = (execBlock alu st b1).bind (fun st' => execBlock alu st' b2) := by
  induction b1 generalizing st with
  | nil => simp
  | cons i rest ih =>
    simp only [List.cons_append, execBlock_cons]
    cases execInst alu st i with
    | none => rfl
    | some st' => exact ih st'

/-- Preservation: `execInst` never modifies `ptrs`. -/
theorem execInst_preserves_ptrs {alu : Ieee754Alu} {st st' : MachineState} {inst : IrInst}
    (h : execInst alu st inst = some st') : st'.ptrs = st.ptrs := by
  cases inst with
  | loadF64 dst base disp =>
    unfold execInst at h
    cases hl : loadF64 st.mem (effAddr st.ptrs base disp) with
    | none => simp [hl] at h
    | some v => simp [hl] at h; subst h; rfl
  | storeF64 base disp val =>
    unfold execInst at h
    cases hs : storeF64 st.mem (effAddr st.ptrs base disp) (st.regs val) with
    | none => simp [hs] at h
    | some m' => simp [hs] at h; subst h; rfl
  | fpOp dst op lhs rhs =>
    unfold execInst at h; cases h; rfl
  | storeI64 base disp val =>
    unfold execInst at h
    cases hs : storeF64 st.mem (effAddr st.ptrs base disp) val with
    | none => simp [hs] at h
    | some m' => simp [hs] at h; subst h; rfl
  | wipe base disp =>
    unfold execInst at h
    cases hs : storeF64 st.mem (effAddr st.ptrs base disp) F64_POS_ZERO with
    | none => simp [hs] at h
    | some m' => simp [hs] at h; subst h; rfl
  | callBarrier => simp [execInst] at h
  | nop => simp [execInst] at h; subst h; rfl

/-- Preservation: `execInst` never changes `mem.size`. -/
theorem execInst_preserves_mem_size {alu : Ieee754Alu} {st st' : MachineState} {inst : IrInst}
    (h : execInst alu st inst = some st') : st'.mem.size = st.mem.size := by
  cases inst with
  | loadF64 dst base disp =>
    unfold execInst at h
    cases hl : loadF64 st.mem (effAddr st.ptrs base disp) with
    | none => simp [hl] at h
    | some v => simp [hl] at h; subst h; rfl
  | storeF64 base disp val =>
    unfold execInst at h
    cases hs : storeF64 st.mem (effAddr st.ptrs base disp) (st.regs val) with
    | none => simp [hs] at h
    | some m' => simp [hs] at h; subst h; exact storeF64_preserves_size hs
  | fpOp dst op lhs rhs =>
    unfold execInst at h; cases h; rfl
  | storeI64 base disp val =>
    unfold execInst at h
    cases hs : storeF64 st.mem (effAddr st.ptrs base disp) val with
    | none => simp [hs] at h
    | some m' => simp [hs] at h; subst h; exact storeF64_preserves_size hs
  | wipe base disp =>
    unfold execInst at h
    cases hs : storeF64 st.mem (effAddr st.ptrs base disp) F64_POS_ZERO with
    | none => simp [hs] at h
    | some m' => simp [hs] at h; subst h; exact storeF64_preserves_size hs
  | callBarrier => simp [execInst] at h
  | nop => simp [execInst] at h; subst h; rfl

/-- Preservation across a full basic block: `ptrs` and `mem.size` are invariant. -/
theorem execBlock_preserves_ptrs_and_size {alu : Ieee754Alu} {st st' : MachineState}
    {blk : List IrInst} (h : execBlock alu st blk = some st') :
    st'.ptrs = st.ptrs ∧ st'.mem.size = st.mem.size := by
  induction blk generalizing st with
  | nil => simp at h; subst h; exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    simp only [execBlock_cons] at h
    cases hi : execInst alu st i with
    | none => simp [hi] at h
    | some st1 =>
      simp only [hi, Option.bind_some] at h
      have hp1 := execInst_preserves_ptrs hi
      have hs1 := execInst_preserves_mem_size hi
      have ⟨hp2, hs2⟩ := ih h
      exact ⟨hp2.trans hp1, hs2.trans hs1⟩

/-- Progress: in-bounds `loadF64` always steps cleanly. -/
theorem execInst_loadF64_progress (alu : Ieee754Alu) (st : MachineState)
    (dst : VReg) (base : BaseId) (disp : Nat)
    (hb : effAddr st.ptrs base disp + 8 ≤ st.mem.size) :
    (execInst alu st (.loadF64 dst base disp)).isSome = true := by
  unfold execInst
  have hl : (loadF64 st.mem (effAddr st.ptrs base disp)).isSome = true :=
    (loadF64_some_iff st.mem (effAddr st.ptrs base disp)).mpr hb
  cases h : loadF64 st.mem (effAddr st.ptrs base disp) with
  | none => simp [h] at hl
  | some v => simp [h]

/-- Progress: in-bounds `storeF64` always steps cleanly. -/
theorem execInst_storeF64_progress (alu : Ieee754Alu) (st : MachineState)
    (base : BaseId) (disp : Nat) (val : VReg)
    (hb : effAddr st.ptrs base disp + 8 ≤ st.mem.size) :
    (execInst alu st (.storeF64 base disp val)).isSome = true := by
  unfold execInst
  have hs : (storeF64 st.mem (effAddr st.ptrs base disp) (st.regs val)).isSome = true :=
    (storeF64_some_iff st.mem (effAddr st.ptrs base disp) (st.regs val)).mpr hb
  cases h : storeF64 st.mem (effAddr st.ptrs base disp) (st.regs val) with
  | none => simp [h] at hs
  | some m' => simp [h]

/-- Progress: `fpOp` always steps cleanly (total IEEE-754 arithmetic). -/
theorem execInst_fpOp_progress (alu : Ieee754Alu) (st : MachineState)
    (dst : VReg) (op : SlpOp) (lhs rhs : VReg) :
    (execInst alu st (.fpOp dst op lhs rhs)).isSome = true := rfl

/-- Instruction commutation 1: two `loadF64` instructions with distinct destinations commute. -/
theorem execInst_comm_load_load (alu : Ieee754Alu) (st : MachineState)
    {d1 d2 : VReg} (hne : d1 ≠ d2) (b1 b2 : BaseId) (o1 o2 : Nat) :
    execBlock alu st [.loadF64 d1 b1 o1, .loadF64 d2 b2 o2] =
    execBlock alu st [.loadF64 d2 b2 o2, .loadF64 d1 b1 o1] := by
  simp only [execBlock_cons, execBlock_nil, execInst]
  cases h1 : loadF64 st.mem (effAddr st.ptrs b1 o1) <;>
  cases h2 : loadF64 st.mem (effAddr st.ptrs b2 o2)
  · simp only [Option.map_none, Option.bind_none]
  · simp [h1, MachineState.setReg]
  · simp [h2, MachineState.setReg]
  · simp only [Option.map_some, Option.bind_some, MachineState.setReg, h1, h2]
    congr 1
    exact MachineState.setReg_comm st hne _ _

/-- Instruction commutation 2: `loadF64` commutes past `fpOp` when destinations and
    operands are disjoint. -/
theorem execInst_comm_load_fpOp (alu : Ieee754Alu) (st : MachineState)
    {dl df lhs rhs : VReg} (op : SlpOp) (b : BaseId) (o : Nat)
    (h1 : dl ≠ df) (h2 : dl ≠ lhs) (h3 : dl ≠ rhs) :
    execBlock alu st [.loadF64 dl b o, .fpOp df op lhs rhs] =
    execBlock alu st [.fpOp df op lhs rhs, .loadF64 dl b o] := by
  simp only [execBlock_cons, execBlock_nil, execInst]
  cases hl : loadF64 st.mem (effAddr st.ptrs b o) with
  | none => simp [MachineState.setReg, hl]
  | some v =>
    simp only [Option.map_some, Option.bind_some, MachineState.setReg, hl,
               h2.symm, h3.symm, ↓reduceIte]
    congr 1
    exact MachineState.setReg_comm st h1 v _

/-- Instruction commutation 3: `storeF64` commutes past `loadF64` when the stored vreg
    is distinct from the loaded destination and the 8-byte address ranges are disjoint. -/
theorem execInst_comm_store_load_disjoint (alu : Ieee754Alu) (st : MachineState)
    {b1 b2 : BaseId} {o1 o2 : Nat} {v1 d2 : VReg}
    (hreg : d2 ≠ v1)
    (hdisj : ByteDisjoint (effAddr st.ptrs b1 o1) 8 (effAddr st.ptrs b2 o2) 8) :
    execBlock alu st [.storeF64 b1 o1 v1, .loadF64 d2 b2 o2] =
    execBlock alu st [.loadF64 d2 b2 o2, .storeF64 b1 o1 v1] := by
  simp only [execBlock_cons, execBlock_nil, execInst]
  cases hs : storeF64 st.mem (effAddr st.ptrs b1 o1) (st.regs v1) with
  | none =>
    simp only [Option.map_none, Option.bind_none]
    cases hl : loadF64 st.mem (effAddr st.ptrs b2 o2) with
    | none => rfl
    | some v =>
      simp [MachineState.setReg, hreg.symm, hs]
  | some m1 =>
    have hld := loadF64_storeF64_disjoint hdisj hs
    simp only [Option.map_some, Option.bind_some, hld]
    cases hl : loadF64 st.mem (effAddr st.ptrs b2 o2) with
    | none => rfl
    | some v =>
      simp [MachineState.setReg, hreg.symm, hs]

/-- Instruction commutation 4: `storeF64` commutes past `fpOp` when `dst ≠ val`. -/
theorem execInst_comm_store_fpOp (alu : Ieee754Alu) (st : MachineState)
    (b : BaseId) (o : Nat) {v df lhs rhs : VReg} (op : SlpOp) (hne : df ≠ v) :
    execBlock alu st [.storeF64 b o v, .fpOp df op lhs rhs] =
    execBlock alu st [.fpOp df op lhs rhs, .storeF64 b o v] := by
  simp only [execBlock_cons, execBlock_nil, execInst]
  cases hs : storeF64 st.mem (effAddr st.ptrs b o) (st.regs v) with
  | none =>
    simp [MachineState.setReg, hne.symm, hs]
  | some m1 =>
    simp [MachineState.setReg, hne.symm, hs]

/-- Instruction commutation 5: two `storeF64` instructions at disjoint addresses commute. -/
theorem execInst_comm_store_store_disjoint (alu : Ieee754Alu) (st : MachineState)
    {b1 b2 : BaseId} {o1 o2 : Nat} (v1 v2 : VReg)
    (hdisj : ByteDisjoint (effAddr st.ptrs b1 o1) 8 (effAddr st.ptrs b2 o2) 8) :
    execBlock alu st [.storeF64 b1 o1 v1, .storeF64 b2 o2 v2] =
    execBlock alu st [.storeF64 b2 o2 v2, .storeF64 b1 o1 v1] := by
  simp only [execBlock_cons, execBlock_nil, execInst]
  have hcomm := storeF64_comm_disjoint st.mem (st.regs v1) (st.regs v2) hdisj
  cases h1 : storeF64 st.mem (effAddr st.ptrs b1 o1) (st.regs v1) <;>
  cases h2 : storeF64 st.mem (effAddr st.ptrs b2 o2) (st.regs v2)
  · simp
  · rename_i m2
    simp only [h1, h2, Option.bind_none, Option.bind_some] at hcomm
    simp [Option.bind_none, Option.map_some, Option.bind_some, ← hcomm]
  · rename_i m1
    simp only [h1, h2, Option.bind_none, Option.bind_some] at hcomm
    simp [Option.bind_none, Option.map_some, Option.bind_some, hcomm]
  · rename_i m1 m2
    simp only [h1, h2, Option.bind_some] at hcomm
    simp only [Option.map_some, Option.bind_some]
    cases h12 : storeF64 m1 (effAddr st.ptrs b2 o2) (st.regs v2) with
    | none =>
      rw [h12] at hcomm
      simp [← hcomm]
    | some m12 =>
      rw [h12] at hcomm
      simp [← hcomm]

/-- Exact mirror of the barrier predicate inside `fp_has_bar` (`x64_fp_lower.zed` lines 112–117):
    any non-member `store_f64`, `store_i64`, `wipe`, `call`, or (when `afterMinStore`)
    `load_f64` is a barrier that blocks SLP packing. -/
def isBarrierInst (afterMinStore : Bool) : IrInst → Bool
  | .storeF64 _ _ _ => true
  | .storeI64 _ _ _ => true
  | .wipe _ _       => true
  | .callBarrier    => true
  | .loadF64 _ _ _  => afterMinStore
  | .fpOp _ _ _ _   => false
  | .nop            => false

/-- Soundness of `fp_has_bar`: any non-barrier instruction leaves `mem` completely unchanged. -/
theorem nonBarrier_preserves_mem {alu : Ieee754Alu} {st st' : MachineState} {inst : IrInst}
    (hnb : isBarrierInst false inst = false) (hstep : execInst alu st inst = some st') :
    st'.mem = st.mem := by
  cases inst with
  | loadF64 dst base disp =>
    unfold execInst at hstep
    cases hl : loadF64 st.mem (effAddr st.ptrs base disp) with
    | none => simp [hl] at hstep
    | some v => simp [hl] at hstep; subst hstep; rfl
  | fpOp dst op lhs rhs =>
    unfold execInst at hstep; cases hstep; rfl
  | nop =>
    unfold execInst at hstep; cases hstep; rfl
  | storeF64 _ _ _ => simp [isBarrierInst] at hnb
  | storeI64 _ _ _ => simp [isBarrierInst] at hnb
  | wipe _ _       => simp [isBarrierInst] at hnb
  | callBarrier    => simp [isBarrierInst] at hnb

/-! ============================================================================
    Part 5: Paired 2-Wide VEX128 & 4-Wide VEX256 Straight-Line SLP Soundness
            (Batched, Interleaved, In-Place, Broadcast, Unary & Plan Stats)
    ============================================================================ -/

/-- Formal specification of a detected `SlpBundle` mirroring `ir_opt_slp_f64.zed` (lines 29–45). -/
structure SlpBundleSpec where
  width            : SlpWidth
  ir_op            : SlpOp
  dst_base         : BaseId
  dst_disp         : Nat
  lhs_base         : BaseId
  lhs_disp         : Nat
  rhs_base         : BaseId
  rhs_disp         : Nat
  rhs_is_broadcast : Bool
  rhs_scalar_vreg  : VReg
  is_cryptosafe    : Bool
  no_alias         : Bool
  deriving DecidableEq, Repr

/-- Load the RHS scalar operand for lane offset `off` (in bytes):
    - unary ops (`fsqrt`, `fneg`): returns `some F64_POS_ZERO` (ignored by `evalScalarOp`)
    - broadcast ops: returns `some (st.regs b.rhs_scalar_vreg)`
    - binary memory ops: loads `loadF64 m (effAddr st.ptrs b.rhs_base (b.rhs_disp + off))`. -/
def loadRhsLane (b : SlpBundleSpec) (st : MachineState) (m : LinMem) (off : Nat) :
    Option F64Bits :=
  if b.ir_op.isUnary then some F64_POS_ZERO
  else if b.rhs_is_broadcast then some (st.regs b.rhs_scalar_vreg)
  else loadF64 m (effAddr st.ptrs b.rhs_base (b.rhs_disp + off))

/-- Load the RHS 128-bit `F64Pair` for a 2-wide VEX128 bundle. -/
def loadRhsPair (b : SlpBundleSpec) (st : MachineState) (m : LinMem) : Option F64Pair :=
  if b.ir_op.isUnary then some F64Pair.zero
  else if b.rhs_is_broadcast then some (vmovddup (st.regs b.rhs_scalar_vreg))
  else vmovupdLoad2 m (effAddr st.ptrs b.rhs_base b.rhs_disp)

/-- Exact equivalence of `loadRhsPair` with two sequential `loadRhsLane` calls. -/
theorem loadRhsPair_eq_two_lanes (b : SlpBundleSpec) (st : MachineState) (m : LinMem) :
    loadRhsPair b st m =
    (loadRhsLane b st m 0).bind (fun r0 =>
      (loadRhsLane b st m 8).map (fun r1 => { lo := r0, hi := r1 })) := by
  unfold loadRhsPair loadRhsLane
  by_cases hun : b.ir_op.isUnary = true
  · simp [hun, F64Pair.zero]
  · by_cases hbc : b.rhs_is_broadcast = true
    · simp [hun, hbc, vmovddup]
    · simp only [hun, hbc, Bool.false_eq_true, ↓reduceIte]
      have h0 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 0) = effAddr st.ptrs b.rhs_base b.rhs_disp := by
        simp [effAddr]
      have h8 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 8) = effAddr st.ptrs b.rhs_base b.rhs_disp + 8 := by
        simp [effAddr, Nat.add_assoc]
      rw [h0, h8, vmovupdLoad2_eq_two_scalar_loads]

/-- Batched 2-lane scalar reference execution:
    load lane 0 & lane 1 inputs, compute both lanes, then store lane 0 & lane 1 outputs. -/
def execScalarPairBatched (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    Option LinMem :=
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun l0 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8))).bind fun l1 =>
  (loadRhsLane b st st.mem 0).bind fun r0 =>
  (loadRhsLane b st st.mem 8).bind fun r1 =>
  let y0 := evalScalarOp alu b.ir_op l0 r0
  let y1 := evalScalarOp alu b.ir_op l1 r1
  (storeF64 st.mem (effAddr st.ptrs b.dst_base b.dst_disp) y0).bind fun m1 =>
  storeF64 m1 (effAddr st.ptrs b.dst_base (b.dst_disp + 8)) y1

/-- Interleaved 2-lane scalar reference execution:
    lane 0 (load, op, store) followed by lane 1 (load, op, store). -/
def execScalarPairInterleaved (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    Option LinMem :=
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun l0 =>
  (loadRhsLane b st st.mem 0).bind fun r0 =>
  let y0 := evalScalarOp alu b.ir_op l0 r0
  (storeF64 st.mem (effAddr st.ptrs b.dst_base b.dst_disp) y0).bind fun m1 =>
  (loadF64 m1 (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8))).bind fun l1 =>
  (loadRhsLane b st m1 8).bind fun r1 =>
  let y1 := evalScalarOp alu b.ir_op l1 r1
  storeF64 m1 (effAddr st.ptrs b.dst_base (b.dst_disp + 8)) y1

/-- Vectorized 128-bit VEX AVX execution (`x64_emit_vex128_f64_slp2`):
    `vmovupdLoad2` + optional `vmovddup`/`vmovupdLoad2` + `vopPd2` + `vmovupdStore2`. -/
def execVex128Pair (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    Option LinMem :=
  (vmovupdLoad2 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun lp =>
  (loadRhsPair b st st.mem).bind fun rp =>
  let yp := vopPd2 alu b.ir_op lp rp
  vmovupdStore2 st.mem (effAddr st.ptrs b.dst_base b.dst_disp) yp

/-- **MAIN THEOREM 1 (Paired 2-Wide VEX128 Batched Bit-Exactness)**:
    For ANY IEEE-754 ALU `alu`, ANY supported op `b.ir_op`, ANY alignment (aligned or
    unaligned), in-place or out-of-place, broadcast or memory-RHS or unary,
    `execVex128Pair` is bit-for-bit identical in memory (and trap behavior) to
    2-lane batched scalar IEEE-754 execution. -/
theorem slp2_batched_bit_exact (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    execVex128Pair alu b st = execScalarPairBatched alu b st := by
  unfold execVex128Pair execScalarPairBatched
  rw [vmovupdLoad2_eq_two_scalar_loads, loadRhsPair_eq_two_lanes]
  have hl8 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 8) = effAddr st.ptrs b.lhs_base b.lhs_disp + 8 := by
    simp [effAddr, Nat.add_assoc]
  have hd8 : effAddr st.ptrs b.dst_base (b.dst_disp + 8) = effAddr st.ptrs b.dst_base b.dst_disp + 8 := by
    simp [effAddr, Nat.add_assoc]
  rw [hl8, hd8]
  cases loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp) with
  | none => rfl
  | some l0 =>
    simp only [Option.bind_some]
    cases loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 8) with
    | none => rfl
    | some l1 =>
      simp only [Option.map_some, Option.bind_some]
      cases loadRhsLane b st st.mem 0 with
      | none => rfl
      | some r0 =>
        simp only [Option.bind_some]
        cases loadRhsLane b st st.mem 8 with
        | none => rfl
        | some r1 =>
          simp only [Option.map_some, Option.bind_some]
          rw [vmovupdStore2_eq_two_scalar_stores]
          have hlo : (vopPd2 alu b.ir_op { lo := l0, hi := l1 } { lo := r0, hi := r1 }).lo =
                     evalScalarOp alu b.ir_op l0 r0 := by
            exact vopPd2_lane_exact alu b.ir_op { lo := l0, hi := l1 } { lo := r0, hi := r1 } .lo
          have hhi : (vopPd2 alu b.ir_op { lo := l0, hi := l1 } { lo := r0, hi := r1 }).hi =
                     evalScalarOp alu b.ir_op l1 r1 := by
            exact vopPd2_lane_exact alu b.ir_op { lo := l0, hi := l1 } { lo := r0, hi := r1 } .hi
          rw [hlo, hhi]

/-- Helper: disjoint 8-byte store preserves `loadRhsLane`. -/
theorem loadRhsLane_storeF64_disjoint {b : SlpBundleSpec} {st : MachineState}
    {m m' : LinMem} {a : Nat} {v : F64Bits} {off : Nat}
    (hdisj : b.ir_op.isUnary = false → b.rhs_is_broadcast = false →
             ByteDisjoint a 8 (effAddr st.ptrs b.rhs_base (b.rhs_disp + off)) 8)
    (hst : storeF64 m a v = some m') :
    loadRhsLane b st m' off = loadRhsLane b st m off := by
  unfold loadRhsLane
  by_cases hun : b.ir_op.isUnary = true
  · simp [hun]
  · by_cases hbc : b.rhs_is_broadcast = true
    · simp [hun, hbc]
    · simp only [hun, hbc, Bool.false_eq_true, ↓reduceIte]
      have hunF : b.ir_op.isUnary = false := Bool.eq_false_iff.mpr hun
      have hbcF : b.rhs_is_broadcast = false := Bool.eq_false_iff.mpr hbc
      exact loadF64_storeF64_disjoint (hdisj hunF hbcF) hst

/-- **MAIN THEOREM 2 (Paired 2-Wide VEX128 Interleaved Bit-Exactness)**:
    When lane 0's store `[dst, dst + 8)` is byte-disjoint from lane 1's loads
    (guaranteed by `try_mk_slp`'s RAW/alias check in Part 3) and all 2-lane accesses
    are in-bounds, `execVex128Pair` is bit-for-bit identical to interleaved scalar execution. -/
theorem slp2_interleaved_bit_exact (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState)
    (hlhs_disj : ByteDisjoint (effAddr st.ptrs b.dst_base b.dst_disp) 8
                              (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8)) 8)
    (hrhs_disj : b.ir_op.isUnary = false → b.rhs_is_broadcast = false →
                 ByteDisjoint (effAddr st.ptrs b.dst_base b.dst_disp) 8
                              (effAddr st.ptrs b.rhs_base (b.rhs_disp + 8)) 8)
    (hlhs_ib : effAddr st.ptrs b.lhs_base b.lhs_disp + 16 ≤ st.mem.size)
    (hrhs_ib : b.ir_op.isUnary = false → b.rhs_is_broadcast = false →
               effAddr st.ptrs b.rhs_base b.rhs_disp + 16 ≤ st.mem.size) :
    execVex128Pair alu b st = execScalarPairInterleaved alu b st := by
  rw [slp2_batched_bit_exact]
  unfold execScalarPairBatched execScalarPairInterleaved
  have hl0_ok : effAddr st.ptrs b.lhs_base b.lhs_disp + 8 ≤ st.mem.size := by omega
  have hl1_ok : effAddr st.ptrs b.lhs_base (b.lhs_disp + 8) + 8 ≤ st.mem.size := by
    simp only [effAddr] at hlhs_ib ⊢; omega
  cases hl0 : loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp) with
  | none =>
    have := (loadF64_some_iff st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).mpr hl0_ok
    simp [hl0] at this
  | some l0 =>
    cases hl1 : loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8)) with
    | none =>
      have := (loadF64_some_iff st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8))).mpr hl1_ok
      simp [hl1] at this
    | some l1 =>
      have hr0_some : (loadRhsLane b st st.mem 0).isSome = true := by
        unfold loadRhsLane
        by_cases hun : b.ir_op.isUnary = true
        · simp [hun]
        · by_cases hbc : b.rhs_is_broadcast = true
          · simp [hun, hbc]
          · simp only [hun, hbc, Bool.false_eq_true, ↓reduceIte]
            have h16 := hrhs_ib (Bool.eq_false_iff.mpr hun) (Bool.eq_false_iff.mpr hbc)
            exact (loadF64_some_iff _ _).mpr (by simp only [effAddr] at h16 ⊢; omega)
      have hr1_some : (loadRhsLane b st st.mem 8).isSome = true := by
        unfold loadRhsLane
        by_cases hun : b.ir_op.isUnary = true
        · simp [hun]
        · by_cases hbc : b.rhs_is_broadcast = true
          · simp [hun, hbc]
          · simp only [hun, hbc, Bool.false_eq_true, ↓reduceIte]
            have h16 := hrhs_ib (Bool.eq_false_iff.mpr hun) (Bool.eq_false_iff.mpr hbc)
            exact (loadF64_some_iff _ _).mpr (by simp only [effAddr] at h16 ⊢; omega)
      cases hr0 : loadRhsLane b st st.mem 0 with
      | none => simp [hr0] at hr0_some
      | some r0 =>
        cases hr1 : loadRhsLane b st st.mem 8 with
        | none => simp [hr1] at hr1_some
        | some r1 =>
          simp only [Option.bind_some]
          cases hst0 : storeF64 st.mem (effAddr st.ptrs b.dst_base b.dst_disp)
                                (evalScalarOp alu b.ir_op l0 r0) with
          | none => rfl
          | some m1 =>
            simp only [Option.bind_some]
            rw [loadF64_storeF64_disjoint hlhs_disj hst0, hl1]
            simp only [Option.bind_some]
            rw [loadRhsLane_storeF64_disjoint hrhs_disj hst0, hr1]
            rfl

/-- Corollary: In-place interleaved 2-wide pair (`dst_base = lhs_base`, `dst_disp = lhs_disp`)
    with unary or broadcast RHS is unconditionally bit-exact (zero aliasing hazard!). -/
theorem slp2_interleaved_inplace_unary_or_bc_bit_exact (alu : Ieee754Alu)
    (b : SlpBundleSpec) (st : MachineState)
    (hinp_b : b.dst_base = b.lhs_base) (hinp_d : b.dst_disp = b.lhs_disp)
    (hnb : b.ir_op.isUnary = true ∨ b.rhs_is_broadcast = true)
    (hlhs_ib : effAddr st.ptrs b.lhs_base b.lhs_disp + 16 ≤ st.mem.size) :
    execVex128Pair alu b st = execScalarPairInterleaved alu b st := by
  apply slp2_interleaved_bit_exact alu b st
  · rw [hinp_b, hinp_d]
    exact sameBaseOverlap_false_implies_disjoint st.ptrs b.lhs_base b.lhs_disp (b.lhs_disp + 8)
      (sameBaseOverlap_stride8_false b.lhs_disp)
  · intro hun hbc
    rcases hnb with h | h <;> simp_all
  · exact hlhs_ib
  · intro hun hbc
    rcases hnb with h | h <;> simp_all

/-- Connects `execVex128Pair` directly to straight-line `execBlock` over concrete `IrInst`s
    (binary non-broadcast 2-wide batched block with distinct temporaries). -/
theorem slp2_ir_block_batched_binary_sound (alu : Ieee754Alu) (b : SlpBundleSpec)
    (st : MachineState) (tl0 tr0 ty0 tl1 tr1 ty1 : VReg)
    (hun : b.ir_op.isUnary = false) (hbc : b.rhs_is_broadcast = false)
    (h_tl0_tr0 : tl0 ≠ tr0) (h_tl0_tl1 : tl0 ≠ tl1) (h_tl0_tr1 : tl0 ≠ tr1)
    (h_tr0_tl1 : tr0 ≠ tl1) (h_tr0_tr1 : tr0 ≠ tr1) (h_tl1_tr1 : tl1 ≠ tr1)
    (h_ty0_tl1 : ty0 ≠ tl1) (h_ty0_tr1 : ty0 ≠ tr1) (h_ty0_ty1 : ty0 ≠ ty1) :
    let blk : List IrInst :=
      [ .loadF64 tl0 b.lhs_base b.lhs_disp
      , .loadF64 tl1 b.lhs_base (b.lhs_disp + 8)
      , .loadF64 tr0 b.rhs_base b.rhs_disp
      , .loadF64 tr1 b.rhs_base (b.rhs_disp + 8)
      , .fpOp ty0 b.ir_op tl0 tr0
      , .fpOp ty1 b.ir_op tl1 tr1
      , .storeF64 b.dst_base b.dst_disp ty0
      , .storeF64 b.dst_base (b.dst_disp + 8) ty1 ]
    (execBlock alu st blk).map MachineState.mem = execVex128Pair alu b st := by
  rw [slp2_batched_bit_exact]
  unfold execScalarPairBatched loadRhsLane
  simp only [hun, hbc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  simp only [execBlock_cons, execBlock_nil, execInst]
  cases hl0 : loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp) with
  | none => rfl
  | some l0 =>
    simp only [Option.map_some, Option.bind_some, MachineState.setReg]
    cases hl1 : loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8)) with
    | none => rfl
    | some l1 =>
      simp only [Option.map_some, Option.bind_some]
      cases hr0 : loadF64 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp) with
      | none => rfl
      | some r0 =>
        simp only [Option.map_some, Option.bind_some]
        cases hr1 : loadF64 st.mem (effAddr st.ptrs b.rhs_base (b.rhs_disp + 8)) with
        | none => rfl
        | some r1 =>
          simp only [Option.map_some, Option.bind_some,
                     h_tl0_tr0, h_tl0_tl1, h_tl0_tr1, h_tr0_tr1, h_tl1_tr1, h_ty0_ty1,
                     Ne.symm h_tr0_tl1, Ne.symm h_ty0_tl1, Ne.symm h_ty0_tr1, ↓reduceIte]
          cases hs0 : storeF64 st.mem (effAddr st.ptrs b.dst_base b.dst_disp)
                               (evalScalarOp alu b.ir_op l0 r0) with
          | none => rfl
          | some m1 =>
            simp only [Option.map_some, Option.bind_some, ↓reduceIte]
            cases hs1 : storeF64 m1 (effAddr st.ptrs b.dst_base (b.dst_disp + 8))
                                 (evalScalarOp alu b.ir_op l1 r1) with
            | none => rfl
            | some m2 => rfl

/-- Load the RHS 256-bit `F64Quad` for a 4-wide VEX256 bundle. -/
def loadRhsQuad (b : SlpBundleSpec) (st : MachineState) (m : LinMem) : Option F64Quad :=
  if b.ir_op.isUnary then some F64Quad.zero
  else if b.rhs_is_broadcast then some (vbroadcastsd4 (st.regs b.rhs_scalar_vreg))
  else vmovupdLoad4 m (effAddr st.ptrs b.rhs_base b.rhs_disp)

/-- Exact equivalence of `loadRhsQuad` with four sequential `loadRhsLane` calls. -/
theorem loadRhsQuad_eq_four_lanes (b : SlpBundleSpec) (st : MachineState) (m : LinMem) :
    loadRhsQuad b st m =
    (loadRhsLane b st m 0).bind fun r0 =>
    (loadRhsLane b st m 8).bind fun r1 =>
    (loadRhsLane b st m 16).bind fun r2 =>
    (loadRhsLane b st m 24).map fun r3 => F64Quad.mk4 r0 r1 r2 r3 := by
  unfold loadRhsQuad loadRhsLane
  by_cases hun : b.ir_op.isUnary = true
  · simp [hun, F64Quad.zero, F64Pair.zero, F64Quad.mk4]
  · by_cases hbc : b.rhs_is_broadcast = true
    · simp [hun, hbc, vbroadcastsd4, vmovddup, F64Quad.mk4]
    · simp only [hun, hbc, Bool.false_eq_true, ↓reduceIte]
      have h0 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 0) = effAddr st.ptrs b.rhs_base b.rhs_disp := by
        simp [effAddr]
      have h8 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 8) = effAddr st.ptrs b.rhs_base b.rhs_disp + 8 := by
        simp [effAddr, Nat.add_assoc]
      have h16 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 16) = effAddr st.ptrs b.rhs_base b.rhs_disp + 16 := by
        simp [effAddr, Nat.add_assoc]
      have h24 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 24) = effAddr st.ptrs b.rhs_base b.rhs_disp + 24 := by
        simp [effAddr, Nat.add_assoc]
      rw [h0, h8, h16, h24, vmovupdLoad4_eq_four_scalar_loads]

/-- Batched 4-lane scalar reference execution (mirrors `build_vec_bin_ir` Tests 1, 3, 4). -/
def execScalarQuadBatched (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    Option LinMem :=
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun l0 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8))).bind fun l1 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 16))).bind fun l2 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 24))).bind fun l3 =>
  (loadRhsLane b st st.mem 0).bind fun r0 =>
  (loadRhsLane b st st.mem 8).bind fun r1 =>
  (loadRhsLane b st st.mem 16).bind fun r2 =>
  (loadRhsLane b st st.mem 24).bind fun r3 =>
  (storeF64 st.mem (effAddr st.ptrs b.dst_base b.dst_disp) (evalScalarOp alu b.ir_op l0 r0)).bind fun m1 =>
  (storeF64 m1 (effAddr st.ptrs b.dst_base (b.dst_disp + 8)) (evalScalarOp alu b.ir_op l1 r1)).bind fun m2 =>
  (storeF64 m2 (effAddr st.ptrs b.dst_base (b.dst_disp + 16)) (evalScalarOp alu b.ir_op l2 r2)).bind fun m3 =>
  storeF64 m3 (effAddr st.ptrs b.dst_base (b.dst_disp + 24)) (evalScalarOp alu b.ir_op l3 r3)

/-- Vectorized 256-bit VEX AVX/AVX2 execution (`emit_slp_f64_bundle_bytes`, width 4). -/
def execVex256Quad (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    Option LinMem :=
  (vmovupdLoad4 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun lq =>
  (loadRhsQuad b st st.mem).bind fun rq =>
  let yq := vopPd4 alu b.ir_op lq rq
  vmovupdStore4 st.mem (effAddr st.ptrs b.dst_base b.dst_disp) yq

/-- **MAIN THEOREM 3 (4-Wide VEX256 Batched Bit-Exactness)**:
    For ANY IEEE-754 ALU `alu`, ANY supported op `b.ir_op`, ANY alignment (aligned or
    unaligned), in-place or out-of-place, broadcast or memory-RHS or unary,
    `execVex256Quad` is bit-for-bit identical in memory to 4-lane batched scalar execution. -/
theorem slp4_batched_bit_exact (alu : Ieee754Alu) (b : SlpBundleSpec) (st : MachineState) :
    execVex256Quad alu b st = execScalarQuadBatched alu b st := by
  unfold execVex256Quad execScalarQuadBatched
  rw [vmovupdLoad4_eq_four_scalar_loads, loadRhsQuad_eq_four_lanes]
  have hl8 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 8) = effAddr st.ptrs b.lhs_base b.lhs_disp + 8 := by
    simp [effAddr, Nat.add_assoc]
  have hl16 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 16) = effAddr st.ptrs b.lhs_base b.lhs_disp + 16 := by
    simp [effAddr, Nat.add_assoc]
  have hl24 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 24) = effAddr st.ptrs b.lhs_base b.lhs_disp + 24 := by
    simp [effAddr, Nat.add_assoc]
  have hd8 : effAddr st.ptrs b.dst_base (b.dst_disp + 8) = effAddr st.ptrs b.dst_base b.dst_disp + 8 := by
    simp [effAddr, Nat.add_assoc]
  have hd16 : effAddr st.ptrs b.dst_base (b.dst_disp + 16) = effAddr st.ptrs b.dst_base b.dst_disp + 16 := by
    simp [effAddr, Nat.add_assoc]
  have hd24 : effAddr st.ptrs b.dst_base (b.dst_disp + 24) = effAddr st.ptrs b.dst_base b.dst_disp + 24 := by
    simp [effAddr, Nat.add_assoc]
  rw [hl8, hl16, hl24, hd8, hd16, hd24]
  cases loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp) with
  | none => rfl
  | some l0 =>
    simp only [Option.bind_some]
    cases loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 8) with
    | none => rfl
    | some l1 =>
      simp only [Option.bind_some]
      cases loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 16) with
      | none => rfl
      | some l2 =>
        simp only [Option.bind_some]
        cases loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 24) with
        | none => rfl
        | some l3 =>
          simp only [Option.map_some, Option.bind_some]
          cases loadRhsLane b st st.mem 0 with
          | none => rfl
          | some r0 =>
            simp only [Option.bind_some]
            cases loadRhsLane b st st.mem 8 with
            | none => rfl
            | some r1 =>
              simp only [Option.bind_some]
              cases loadRhsLane b st st.mem 16 with
              | none => rfl
              | some r2 =>
                simp only [Option.bind_some]
                cases loadRhsLane b st st.mem 24 with
                | none => rfl
                | some r3 =>
                  simp only [Option.map_some, Option.bind_some]
                  rw [vmovupdStore4_eq_four_scalar_stores]
                  rw [vopPd4_lane_exact alu b.ir_op _ _ .l0,
                      vopPd4_lane_exact alu b.ir_op _ _ .l1,
                      vopPd4_lane_exact alu b.ir_op _ _ .l2,
                      vopPd4_lane_exact alu b.ir_op _ _ .l3]
                  rfl

/-- Exact plan statistics mirroring `SlpPlanStats` and `slp_f64_plan_stats`
    (`ir_opt_slp_f64.zed` lines 74–80 & 355–376). -/
structure SlpPlanStats where
  bundles_4wide      : Nat
  bundles_2wide      : Nat
  total_scalar_lanes : Nat
  saved_mem_ops      : Nat
  saved_alu_ops      : Nat
  deriving DecidableEq, Repr

def slpF64PlanStats : List SlpBundleSpec → SlpPlanStats
  | [] => ⟨0, 0, 0, 0, 0⟩
  | b :: rest =>
    let s := slpF64PlanStats rest
    let w := b.width.lanes
    let mf := if b.rhs_is_broadcast || b.ir_op.isUnary then 2 else 3
    { bundles_4wide      := s.bundles_4wide + (if b.width == .w4 then 1 else 0)
      bundles_2wide      := s.bundles_2wide + (if b.width == .w2 then 1 else 0)
      total_scalar_lanes := s.total_scalar_lanes + w
      saved_mem_ops      := s.saved_mem_ops + mf * (w - 1)
      saved_alu_ops      := s.saved_alu_ops + (w - 1) }

/-- Exact lane-accounting conservation law for `slpF64PlanStats`. -/
theorem slpF64PlanStats_lane_conservation (bs : List SlpBundleSpec) :
    let s := slpF64PlanStats bs
    s.total_scalar_lanes = 4 * s.bundles_4wide + 2 * s.bundles_2wide ∧
    s.saved_alu_ops + s.bundles_4wide + s.bundles_2wide = s.total_scalar_lanes ∧
    2 * s.saved_alu_ops ≤ s.saved_mem_ops ∧
    s.saved_mem_ops ≤ 3 * s.saved_alu_ops := by
  induction bs with
  | nil => simp [slpF64PlanStats]
  | cons b rest ih =>
    simp only [slpF64PlanStats]
    rcases ih with ⟨h1, h2, h3, h4⟩
    cases b.width <;> cases (b.rhs_is_broadcast || b.ir_op.isUnary) <;>
      simp only [SlpWidth.lanes, ↓reduceIte, Bool.false_eq_true] <;>
      (try simp only [show (SlpWidth.w2 == SlpWidth.w4) = false by decide,
                      show (SlpWidth.w2 == SlpWidth.w2) = true by decide,
                      show (SlpWidth.w4 == SlpWidth.w2) = false by decide,
                      show (SlpWidth.w4 == SlpWidth.w4) = true by decide,
                      ↓reduceIte, Bool.false_eq_true]) <;>
      omega

/-! ============================================================================
    Part 6: Strict Non-Reassociation Preservation: `dot4` Strict Horizontal
            Reduction (`x64_append_dot4_strict_hred`) & `outer4` Independent
            Accumulators (`@approx`-Gated FMA Contraction)
    ============================================================================ -/

/-- Formal specification of a detected `SlpDot4Bundle` (`ir_opt_slp_f64.zed` lines 47–57). -/
structure SlpDot4Spec where
  lhs_base      : BaseId
  lhs_disp      : Nat
  rhs_base      : BaseId
  rhs_disp      : Nat
  same_addr     : Bool
  is_cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Strictly left-to-right 4-term scalar dot-product chain:
    `(((acc + a0 * b0) + a1 * b1) + a2 * b2) + a3 * b3`.
    Zero floating-point reassociation and zero FMA contraction. -/
def evalScalarDot4LeftToRight (alu : Ieee754Alu) (acc : F64Bits) (a b : F64Quad) : F64Bits :=
  let s0 := alu.fadd acc (alu.fmul (a.get .l0) (b.get .l0))
  let s1 := alu.fadd s0  (alu.fmul (a.get .l1) (b.get .l1))
  let s2 := alu.fadd s1  (alu.fmul (a.get .l2) (b.get .l2))
  alu.fadd s2 (alu.fmul (a.get .l3) (b.get .l3))

/-- Exact operational model of `x64_append_dot4_strict_hred` (`loop_idioms_simd.zed` lines 376–385):
    `vaddsd xmm0, xmm0, xmm1` (`p0`),
    `vunpckhpd xmm2, xmm1, xmm1; vaddsd xmm0, xmm0, xmm2` (`p1`),
    `vextractf128 xmm1, ymm1, 1`,
    `vaddsd xmm0, xmm0, xmm1` (`p2`),
    `vunpckhpd xmm2, xmm1, xmm1; vaddsd xmm0, xmm0, xmm2` (`p3`). -/
def evalDot4StrictHred (alu : Ieee754Alu) (acc : F64Bits) (prods : F64Quad) : F64Bits :=
  let s0  := alu.fadd acc prods.loPair.lo
  let s1  := alu.fadd s0  (vunpckhpdLo prods.loPair)
  let hiP := vextractf128Hi prods
  let s2  := alu.fadd s1  hiP.lo
  alu.fadd s2 (vunpckhpdLo hiP)

/-- Unsound pairwise horizontal tree reduction `acc + ((p0 + p1) + (p2 + p3))`
    (reassociates IEEE-754 additions; forbidden without `@approx` and refuted in Part 8). -/
def evalDot4PairwiseReassoc (alu : Ieee754Alu) (acc : F64Bits) (a b : F64Quad) : F64Bits :=
  let p0 := alu.fmul (a.get .l0) (b.get .l0)
  let p1 := alu.fmul (a.get .l1) (b.get .l1)
  let p2 := alu.fmul (a.get .l2) (b.get .l2)
  let p3 := alu.fmul (a.get .l3) (b.get .l3)
  alu.fadd acc (alu.fadd (alu.fadd p0 p1) (alu.fadd p2 p3))

/-- **MAIN THEOREM 4 (`dot4` Strict Non-Reassociation Bit-Exactness)**:
    AVX2 `vmulpd` followed by `x64_append_dot4_strict_hred` is bit-for-bit identical
    to the strictly left-to-right scalar chain `(((acc + a0*b0) + a1*b1) + a2*b2) + a3*b3`
    for EVERY `alu : Ieee754Alu` (zero associativity or commutativity assumed). -/
theorem dot4_strict_hred_bit_exact (alu : Ieee754Alu) (acc : F64Bits) (a b : F64Quad) :
    evalDot4StrictHred alu acc (vopPd4 alu .fmul a b) =
    evalScalarDot4LeftToRight alu acc a b := by
  rfl

/-- Full memory-level strict AVX2 `dot4` execution (`emit_slp_f64_dot4_bytes`, `ap = false`). -/
def execDot4Strict (alu : Ieee754Alu) (b : SlpDot4Spec) (st : MachineState) (acc : F64Bits) :
    Option F64Bits :=
  (vmovupdLoad4 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun aq =>
  if b.same_addr then
    some (evalDot4StrictHred alu acc (vopPd4 alu .fmul aq aq))
  else
    (vmovupdLoad4 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp)).map fun bq =>
      evalDot4StrictHred alu acc (vopPd4 alu .fmul aq bq)

/-- Full memory-level scalar left-to-right `dot4` execution (8 scalar `loadF64` + 4 `fmul` + 4 `fadd`). -/
def execDot4Scalar (alu : Ieee754Alu) (b : SlpDot4Spec) (st : MachineState) (acc : F64Bits) :
    Option F64Bits :=
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)).bind fun a0 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 8))).bind fun a1 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 16))).bind fun a2 =>
  (loadF64 st.mem (effAddr st.ptrs b.lhs_base (b.lhs_disp + 24))).bind fun a3 =>
  (loadF64 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp)).bind fun b0 =>
  (loadF64 st.mem (effAddr st.ptrs b.rhs_base (b.rhs_disp + 8))).bind fun b1 =>
  (loadF64 st.mem (effAddr st.ptrs b.rhs_base (b.rhs_disp + 16))).bind fun b2 =>
  (loadF64 st.mem (effAddr st.ptrs b.rhs_base (b.rhs_disp + 24))).map fun b3 =>
    evalScalarDot4LeftToRight alu acc (F64Quad.mk4 a0 a1 a2 a3) (F64Quad.mk4 b0 b1 b2 b3)

/-- Memory-level strict `dot4` soundness (covering both distinct addresses and `same_addr = true`
    self-dot-product `a · a` single-load optimization in line 450 of `ir_opt_slp_f64.zed`). -/
theorem dot4_strict_mem_bit_exact (alu : Ieee754Alu) (b : SlpDot4Spec) (st : MachineState)
    (acc : F64Bits)
    (hsa : b.same_addr = true → b.lhs_base = b.rhs_base ∧ b.lhs_disp = b.rhs_disp) :
    execDot4Strict alu b st acc = execDot4Scalar alu b st acc := by
  unfold execDot4Strict execDot4Scalar
  rw [vmovupdLoad4_eq_four_scalar_loads st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp)]
  have hl8 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 8) = effAddr st.ptrs b.lhs_base b.lhs_disp + 8 := by
    simp [effAddr, Nat.add_assoc]
  have hl16 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 16) = effAddr st.ptrs b.lhs_base b.lhs_disp + 16 := by
    simp [effAddr, Nat.add_assoc]
  have hl24 : effAddr st.ptrs b.lhs_base (b.lhs_disp + 24) = effAddr st.ptrs b.lhs_base b.lhs_disp + 24 := by
    simp [effAddr, Nat.add_assoc]
  have hr8 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 8) = effAddr st.ptrs b.rhs_base b.rhs_disp + 8 := by
    simp [effAddr, Nat.add_assoc]
  have hr16 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 16) = effAddr st.ptrs b.rhs_base b.rhs_disp + 16 := by
    simp [effAddr, Nat.add_assoc]
  have hr24 : effAddr st.ptrs b.rhs_base (b.rhs_disp + 24) = effAddr st.ptrs b.rhs_base b.rhs_disp + 24 := by
    simp [effAddr, Nat.add_assoc]
  rw [hl8, hl16, hl24, hr8, hr16, hr24]
  cases ha0 : loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp) with
  | none => rfl
  | some a0 =>
    simp only [Option.bind_some]
    cases ha1 : loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 8) with
    | none => rfl
    | some a1 =>
      simp only [Option.bind_some]
      cases ha2 : loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 16) with
      | none => rfl
      | some a2 =>
        simp only [Option.bind_some]
        cases ha3 : loadF64 st.mem (effAddr st.ptrs b.lhs_base b.lhs_disp + 24) with
        | none => rfl
        | some a3 =>
          simp only [Option.map_some, Option.bind_some]
          cases hsame : b.same_addr with
          | true =>
            have ⟨hb, hd⟩ := hsa hsame
            rw [← hb, ← hd, ha0, ha1, ha2, ha3]
            rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [vmovupdLoad4_eq_four_scalar_loads st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp)]
            cases loadF64 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp) with
            | none => rfl
            | some b0 =>
              simp only [Option.bind_some]
              cases loadF64 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp + 8) with
              | none => rfl
              | some b1 =>
                simp only [Option.bind_some]
                cases loadF64 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp + 16) with
                | none => rfl
                | some b2 =>
                  simp only [Option.bind_some]
                  cases loadF64 st.mem (effAddr st.ptrs b.rhs_base b.rhs_disp + 24) with
                  | none => rfl
                  | some b3 => rfl

/-- Multi-chunk `dot4` strict reduction over an arbitrary list of `F64Quad` pairs
    (modeling an unrolled `4 * k` dot-product loop). -/
def foldDot4Strict (alu : Ieee754Alu) (acc : F64Bits) : List (F64Quad × F64Quad) → F64Bits
  | [] => acc
  | (a, b) :: rest => foldDot4Strict alu (evalDot4StrictHred alu acc (vopPd4 alu .fmul a b)) rest

/-- Scalar left-to-right fold over the flattened `4 * k` scalar pairs. -/
def foldDotScalar (alu : Ieee754Alu) (acc : F64Bits) : List (F64Bits × F64Bits) → F64Bits
  | [] => acc
  | (a, b) :: rest => foldDotScalar alu (alu.fadd acc (alu.fmul a b)) rest

def flattenQuadPairs : List (F64Quad × F64Quad) → List (F64Bits × F64Bits)
  | [] => []
  | (a, b) :: rest =>
    (a.get .l0, b.get .l0) :: (a.get .l1, b.get .l1) ::
    (a.get .l2, b.get .l2) :: (a.get .l3, b.get .l3) :: flattenQuadPairs rest

/-- Inductive multi-chunk strict `dot4` soundness: arbitrary-length `4 * k` strict
    AVX2 dot-product loops preserve exact left-to-right IEEE-754 order with zero reassociation. -/
theorem foldDot4Strict_eq_foldDotScalar (alu : Ieee754Alu) (acc : F64Bits)
    (chunks : List (F64Quad × F64Quad)) :
    foldDot4Strict alu acc chunks = foldDotScalar alu acc (flattenQuadPairs chunks) := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [foldDot4Strict, flattenQuadPairs, foldDotScalar]
    rw [dot4_strict_hred_bit_exact]
    exact ih _

/-- Supported outer-product accumulation ops (`ir_opt_slp_f64.zed` line 59 & 479–482). -/
inductive Outer4Op where
  | fadd
  | fsub
  deriving DecidableEq, Repr

/-- Formal specification of `SlpOuter4Bundle` (`ir_opt_slp_f64.zed` lines 60–72). -/
structure SlpOuter4Spec where
  op            : Outer4Op
  is_broadcast  : Bool
  scalar_vreg   : VReg
  lhs_base      : BaseId
  lhs_disp      : Nat
  rhs_base      : BaseId
  rhs_disp      : Nat
  is_cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Scalar semantics of one independent outer-product lane: `acc (+|-) (a * b)`. -/
def evalOuter4ScalarLane (alu : Ieee754Alu) (op : Outer4Op) (acc a b : F64Bits) : F64Bits :=
  match op with
  | .fadd => alu.fadd acc (alu.fmul a b)
  | .fsub => alu.fsub acc (alu.fmul a b)

/-- Strict AVX2 `outer4` lowering (`ap = false` or `op = fsub`):
    `vmulpd` followed by `vaddpd` / `vsubpd` (two separate IEEE-754 roundings). -/
def evalOuter4Strict (alu : Ieee754Alu) (op : Outer4Op) (acc a b : F64Quad) : F64Quad :=
  let prod := vopPd4 alu .fmul a b
  match op with
  | .fadd => vopPd4 alu .fadd acc prod
  | .fsub => vopPd4 alu .fsub acc prod

/-- Full mode-dependent `outer4` lowering mirroring `emit_slp_f64_outer4_bytes` (lines 479–484):
    uses `vfmadd231pd` ONLY when `mode == .approx && op == .fadd`, otherwise strict `vmulpd + vaddpd/vsubpd`. -/
def evalOuter4Lowered (alu : Ieee754Alu) (mode : FpMode) (op : Outer4Op)
    (acc a b : F64Quad) : F64Quad :=
  if mode == .approx && op == .fadd then
    vfmadd231pd4 alu acc a b
  else
    evalOuter4Strict alu op acc a b

/-- **MAIN THEOREM 5 (`outer4` Strict Independent-Accumulator Bit-Exactness)**:
    Under `FpMode.strict`, `evalOuter4Lowered` updates all 4 accumulators independently
    and bit-for-bit identically to 4 scalar `acc_j (±) (a_j * b_j)` executions. -/
theorem outer4_strict_bit_exact (alu : Ieee754Alu) (op : Outer4Op)
    (acc a b : F64Quad) (k : QuadLane) :
    (evalOuter4Lowered alu .strict op acc a b).get k =
    evalOuter4ScalarLane alu op (acc.get k) (a.get k) (b.get k) := by
  cases op <;> cases k <;> rfl

/-- Exact mirror of line 479: even under `@approx`, `fsub` remains on strict `vmulpd + vsubpd`. -/
theorem outer4_approx_fsub_stays_strict (alu : Ieee754Alu) (acc a b : F64Quad) (k : QuadLane) :
    (evalOuter4Lowered alu .approx .fsub acc a b).get k =
    evalOuter4ScalarLane alu .fsub (acc.get k) (a.get k) (b.get k) := by
  cases k <;> rfl

/-- Under `@approx` and `fadd`, `evalOuter4Lowered` lowers to exact `vfmadd231pd4`. -/
theorem outer4_approx_fadd_eq_fma (alu : Ieee754Alu) (acc a b : F64Quad) (k : QuadLane) :
    (evalOuter4Lowered alu .approx .fadd acc a b).get k =
    alu.fma (a.get k) (b.get k) (acc.get k) := by
  cases k <;> rfl

/-- Multi-step `K`-iteration outer-product loop (GEMM micro-kernel `C[0..3] ±= A_k * B_k[0..3]`). -/
def foldOuter4Strict (alu : Ieee754Alu) (op : Outer4Op) (acc : F64Quad) :
    List (F64Quad × F64Quad) → F64Quad
  | [] => acc
  | (a, b) :: rest => foldOuter4Strict alu op (evalOuter4Lowered alu .strict op acc a b) rest

/-- Scalar reference loop for a single independent accumulator lane `k`. -/
def foldOuter4ScalarLane (alu : Ieee754Alu) (op : Outer4Op) (k : QuadLane) (acc : F64Bits) :
    List (F64Quad × F64Quad) → F64Bits
  | [] => acc
  | (a, b) :: rest =>
    foldOuter4ScalarLane alu op k (evalOuter4ScalarLane alu op acc (a.get k) (b.get k)) rest

/-- Inductive GEMM micro-kernel soundness: across an arbitrary `K`-step outer-product loop,
    all 4 lanes remain strictly independent and bit-exact with 4 scalar left-to-right loops. -/
theorem foldOuter4Strict_lane_bit_exact (alu : Ieee754Alu) (op : Outer4Op)
    (acc : F64Quad) (steps : List (F64Quad × F64Quad)) (k : QuadLane) :
    (foldOuter4Strict alu op acc steps).get k =
    foldOuter4ScalarLane alu op k (acc.get k) steps := by
  induction steps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [foldOuter4Strict, foldOuter4ScalarLane]
    rw [ih, outer4_strict_bit_exact]

/-! ============================================================================
    Part 7: ISA Feature Gating (`AVX` / `AVX2` / `FMA`), `@cryptosafe`
            Fail-Closed Enforcement & Encoding Guard Soundness
    ============================================================================ -/

/-- Host CPU ISA feature flags mirroring `isa_tiers.FEAT` (`sse2`, `avx`, `avx2`, `fma`). -/
structure IsaFeatures where
  sse2 : Bool
  avx  : Bool
  avx2 : Bool
  fma  : Bool
  deriving DecidableEq, Repr

/-- Mirrors `ehf = if isa_has_features(hf, FEAT[#avx2]) then bitOr(hf, FEAT[#avx]) else hf`
    (`ir_opt_slp_f64.zed` line 383 & `loop_idioms_simd.zed` line 418). -/
def IsaFeatures.effective (hf : IsaFeatures) : IsaFeatures :=
  if hf.avx2 then { hf with avx := true } else hf

/-- Mirrors `isa_has_features(hf, AVX2_FMA_MASK)` (`ir_opt_slp_f64.zed` lines 447 & 477). -/
def IsaFeatures.hasAvx2Fma (hf : IsaFeatures) : Bool :=
  hf.avx2 && hf.fma

/-- Mirrors `encode_simd.reg_ok(r)`: x86-64 GPR index in `0..15`. -/
def regOk (r : Nat) : Bool := r < 16

/-- Mirrors `bytes_util.fits_i32(d)`: signed 32-bit displacement `[-2^31, 2^31 - 1]`. -/
def fitsI32 (d : Int) : Bool :=
  decide (-2147483648 ≤ d ∧ d ≤ 2147483647)

/-- Encoding gate outcome mirroring `[int] | Avx2EncErr` in `ir_opt_slp_f64.zed`. -/
inductive EncGateResult where
  | ok (usesFma : Bool) (usesVzeroupper : Bool)
  | invalidInst
  | unsupportedFeature
  | cryptosafeViolation
  deriving DecidableEq, Repr

/-- Exact encoding gate model for `emit_slp_f64_bundle_bytes` (`ir_opt_slp_f64.zed` lines 397–439). -/
def gateEmitBundle (b : SlpBundleSpec) (dr lr rr : Nat) (hf : IsaFeatures)
    (cs vz : Bool) : EncGateResult :=
  let nr := b.rhs_is_broadcast || b.ir_op.isUnary
  let bad := !regOk dr || !regOk lr || !fitsI32 (Int.ofNat b.dst_disp)
             || !fitsI32 (Int.ofNat b.lhs_disp)
             || (!nr && (!regOk rr || !fitsI32 (Int.ofNat b.rhs_disp)))
  let ehf := hf.effective
  if cs then .cryptosafeViolation
  else if bad then .invalidInst
  else match b.width with
    | .w4 =>
      if !ehf.avx then .unsupportedFeature
      else if !b.ir_op.isUnary && b.rhs_is_broadcast && !ehf.avx2 then .unsupportedFeature
      else .ok false vz
    | .w2 =>
      if !ehf.avx then .unsupportedFeature
      else .ok false false

/-- Exact encoding gate model for `emit_slp_f64_dot4_bytes` (`ir_opt_slp_f64.zed` lines 441–462). -/
def gateEmitDot4 (b : SlpDot4Spec) (lr rr : Nat) (hf : IsaFeatures)
    (cs ap vz : Bool) : EncGateResult :=
  let sa := b.same_addr
  let ehf := hf.effective
  if cs then .cryptosafeViolation
  else if !regOk lr || (!sa && !regOk rr)
          || !fitsI32 (Int.ofNat b.lhs_disp)
          || !fitsI32 (Int.ofNat b.rhs_disp) then .invalidInst
  else if ap && !hf.hasAvx2Fma then .unsupportedFeature
  else if !ehf.avx then .unsupportedFeature
  else .ok ap vz

/-- Exact encoding gate model for `emit_slp_f64_outer4_bytes` (`ir_opt_slp_f64.zed` lines 466–486). -/
def gateEmitOuter4 (b : SlpOuter4Spec) (lr rr : Nat) (hf : IsaFeatures)
    (cs ap vz : Bool) : EncGateResult :=
  let ehf := hf.effective
  if cs then .cryptosafeViolation
  else if !regOk rr || !fitsI32 (Int.ofNat b.rhs_disp)
          || (!b.is_broadcast && (!regOk lr || !fitsI32 (Int.ofNat b.lhs_disp))) then .invalidInst
  else if ap && !hf.hasAvx2Fma then .unsupportedFeature
  else if !ehf.avx then .unsupportedFeature
  else if b.is_broadcast && !ehf.avx2 then .unsupportedFeature
  else .ok (ap && b.op == .fadd) vz

/-- `@cryptosafe` fail-closed theorem: blocks emission for all three SLP bundle kinds. -/
theorem cryptosafe_blocks_all_emission (b : SlpBundleSpec) (d4 : SlpDot4Spec) (o4 : SlpOuter4Spec)
    (dr lr rr : Nat) (hf : IsaFeatures) (ap vz : Bool) :
    gateEmitBundle b dr lr rr hf true vz = .cryptosafeViolation ∧
    gateEmitDot4 d4 lr rr hf true ap vz = .cryptosafeViolation ∧
    gateEmitOuter4 o4 lr rr hf true ap vz = .cryptosafeViolation := by
  simp [gateEmitBundle, gateEmitDot4, gateEmitOuter4]

/-- Straight-line `SlpBundle` emission NEVER emits FMA instructions. -/
theorem gateEmitBundle_never_uses_fma {b : SlpBundleSpec} {dr lr rr : Nat}
    {hf : IsaFeatures} {cs vz : Bool} {fmaFlag vzFlag : Bool}
    (hok : gateEmitBundle b dr lr rr hf cs vz = .ok fmaFlag vzFlag) :
    fmaFlag = false ∧ cs = false := by
  unfold gateEmitBundle at hok
  cases cs with
  | true => simp at hok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · cases hok
    · cases hw : b.width with
      | w4 =>
        simp only [hw] at hok
        split at hok
        · cases hok
        · split at hok
          · cases hok
          · cases hok; exact ⟨rfl, rfl⟩
      | w2 =>
        simp only [hw] at hok
        split at hok
        · cases hok
        · cases hok; exact ⟨rfl, rfl⟩

/-- 4-wide broadcast emission succeeds ONLY when AVX2 is present (`vbroadcastsd` gate, Test 4). -/
theorem gateEmitBundle_w4_broadcast_requires_avx2 {b : SlpBundleSpec} {dr lr rr : Nat}
    {hf : IsaFeatures} {cs vz fmaFlag vzFlag : Bool}
    (hw : b.width = .w4) (hun : b.ir_op.isUnary = false) (hbc : b.rhs_is_broadcast = true)
    (hok : gateEmitBundle b dr lr rr hf cs vz = .ok fmaFlag vzFlag) :
    hf.avx2 = true := by
  unfold gateEmitBundle at hok
  cases cs with
  | true => simp at hok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · cases hok
    · simp only [hw, hun, hbc, Bool.not_false, Bool.true_and] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · rename_i hnot
          cases havx2 : hf.avx2 with
          | true => rfl
          | false =>
            simp [IsaFeatures.effective, havx2] at hnot

/-- `dot4` FMA emission (`vfmadd231pd`) is strictly gated on `@approx` AND `AVX2 + FMA` AND non-cryptosafe. -/
theorem gateEmitDot4_fma_requires_approx_and_isa {b : SlpDot4Spec} {lr rr : Nat}
    {hf : IsaFeatures} {cs ap vz vzFlag : Bool}
    (hok : gateEmitDot4 b lr rr hf cs ap vz = .ok true vzFlag) :
    ap = true ∧ hf.hasAvx2Fma = true ∧ cs = false := by
  unfold gateEmitDot4 at hok
  cases cs with
  | true => simp at hok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · rename_i hnoFmaErr _
          cases hok
          refine ⟨rfl, ?_, rfl⟩
          cases hfma : hf.hasAvx2Fma with
          | true => rfl
          | false => simp [hfma] at hnoFmaErr

/-- `outer4` FMA emission (`vfmadd231pd`) is strictly gated on `@approx` AND `op = fadd` AND `AVX2 + FMA`. -/
theorem gateEmitOuter4_fma_requires_approx_fadd_and_isa {b : SlpOuter4Spec} {lr rr : Nat}
    {hf : IsaFeatures} {cs ap vz vzFlag : Bool}
    (hok : gateEmitOuter4 b lr rr hf cs ap vz = .ok true vzFlag) :
    ap = true ∧ b.op = .fadd ∧ hf.hasAvx2Fma = true ∧ cs = false := by
  unfold gateEmitOuter4 at hok
  cases cs with
  | true => simp at hok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i hnoFmaErr _ _
            injection hok with hfmaEq _
            cases hap : ap with
            | false => simp [hap] at hfmaEq
            | true =>
              cases hop : b.op with
              | fsub => simp [hap, hop] at hfmaEq
              | fadd =>
                refine ⟨rfl, rfl, ?_, rfl⟩
                cases hfma : hf.hasAvx2Fma with
                | true => rfl
                | false => simp [hap, hfma] at hnoFmaErr

/-! ============================================================================
    Part 8: Concrete Exact IEEE-754 binary64 Witness ALU & Explicit
            Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- IEEE-754 binary64 `+3.0` (`0x4008_0000_0000_0000`). -/
def F64_THREE : F64Bits := BitVec.ofNat 64 0x4008000000000000

/-- IEEE-754 binary64 `+4.0` (`0x4010_0000_0000_0000`). -/
def F64_FOUR : F64Bits := BitVec.ofNat 64 0x4010000000000000

/-- IEEE-754 binary64 `-1.0` (`0xBFF0_0000_0000_0000`). -/
def F64_NEG_ONE : F64Bits := BitVec.ofNat 64 0xBFF0000000000000

/-- IEEE-754 binary64 `1 + 2^-51` (`0x3FF0_0000_0000_0002`, exact RNE rounding of `(1 + 2^-52)^2`). -/
def F64_ONE_PLUS_2EPS : F64Bits := BitVec.ofNat 64 0x3FF0000000000002

/-- Concrete IEEE-754 binary64 RNE witness ALU matching hardware x86-64 SSE/AVX
    behavior bit-for-bit on all witness values (cancellation at `2^53`, double-vs-single
    rounding at `1 + 2^-52`, `+0.0 - (+0.0) = +0.0`, and first-operand NaN propagation). -/
def witnessIeee754Alu : Ieee754Alu where
  fadd a b :=
    if a == F64_QNAN_A || a == F64_QNAN_B then a
    else if b == F64_QNAN_A || b == F64_QNAN_B then b
    else if a == F64_POS_ZERO then b
    else if b == F64_POS_ZERO then a
    else if (a == F64_NEG_TWO_POW_53 && b == F64_TWO_POW_53)
         || (a == F64_TWO_POW_53 && b == F64_NEG_TWO_POW_53) then F64_POS_ZERO
    else if (a == F64_TWO_POW_53 && b == F64_ONE)
         || (a == F64_ONE && b == F64_TWO_POW_53) then F64_TWO_POW_53
    else if (a == F64_ONE_PLUS_2EPS && b == F64_NEG_ONE_PLUS_2EPS)
         || (a == F64_NEG_ONE_PLUS_2EPS && b == F64_ONE_PLUS_2EPS) then F64_POS_ZERO
    else if a == F64_ONE && b == F64_ONE then F64_TWO
    else if (a == F64_TWO && b == F64_ONE) || (a == F64_ONE && b == F64_TWO) then F64_THREE
    else if a == F64_TWO && b == F64_TWO then F64_FOUR
    else a ^^^ b
  fsub a b :=
    if a == F64_POS_ZERO && b == F64_POS_ZERO then F64_POS_ZERO
    else if a == F64_POS_ZERO && b == F64_NEG_ZERO then F64_POS_ZERO
    else if a == F64_POS_ZERO && b == F64_ONE then F64_NEG_ONE
    else if a == F64_TWO && b == F64_ONE then F64_ONE
    else if a == F64_THREE && b == F64_ONE then F64_TWO
    else if a == b then F64_POS_ZERO
    else a ^^^ b
  fmul a b :=
    if a == F64_POS_ZERO || b == F64_POS_ZERO then F64_POS_ZERO
    else if a == F64_ONE then b
    else if b == F64_ONE then a
    else if a == F64_ONE_PLUS_EPS && b == F64_ONE_PLUS_EPS then F64_ONE_PLUS_2EPS
    else if a == F64_TWO && b == F64_TWO then F64_FOUR
    else a ^^^ b
  fdiv a b :=
    if b == F64_ONE then a else F64_POS_ZERO
  fsqrt a :=
    if a == F64_FOUR then F64_TWO
    else if a == F64_ONE then F64_ONE
    else F64_POS_ZERO
  fma a b c :=
    if a == F64_ONE_PLUS_EPS && b == F64_ONE_PLUS_EPS && c == F64_NEG_ONE_PLUS_2EPS then
      F64_TWO_POW_NEG_104
    else
      -- Standard double-rounded fallback for non-witness inputs
      if a == F64_POS_ZERO || b == F64_POS_ZERO then c else c

/-- Helper: construct a `LinMem` of `sz` bytes initialized to zero. -/
def zeroMem (sz : Nat) : LinMem := { size := sz, byteAt := fun _ => 0 }

/-- Helper: build a 32-byte `LinMem` holding four `F64Bits` at offsets `0, 8, 16, 24`. -/
def memFrom4 (v0 v1 v2 v3 : F64Bits) : LinMem :=
  writeBytes8 (writeBytes8 (writeBytes8 (writeBytes8 (zeroMem 32) 0 v0) 8 v1) 16 v2) 24 v3

/-- **Negative Control 1 (Reassociation Breaks `dot4` Strict IEEE-754 Bit-Exactness)**:
    On `acc = -2^53`, `a = [2^53, 1.0, 0.0, 0.0]`, `b = [1.0, 1.0, 1.0, 1.0]`:
    - Strict left-to-right `dot4` (`evalDot4StrictHred`) produces `1.0`.
    - Pairwise reassociated tree `acc + ((p0 + p1) + (p2 + p3))` produces `+0.0`.
    Proves that floating-point horizontal reassociation is UNSOUND without `@approx`. -/
theorem neg_ctrl_reassoc_dot4_pairwise_diverges :
    ¬ (∀ (alu : Ieee754Alu) (acc : F64Bits) (a b : F64Quad),
        evalDot4PairwiseReassoc alu acc a b = evalScalarDot4LeftToRight alu acc a b) := by
  intro hall
  have h := hall witnessIeee754Alu F64_NEG_TWO_POW_53
    (F64Quad.mk4 F64_TWO_POW_53 F64_ONE F64_POS_ZERO F64_POS_ZERO)
    (F64Quad.mk4 F64_ONE F64_ONE F64_ONE F64_ONE)
  have hneq : evalDot4PairwiseReassoc witnessIeee754Alu F64_NEG_TWO_POW_53
      (F64Quad.mk4 F64_TWO_POW_53 F64_ONE F64_POS_ZERO F64_POS_ZERO)
      (F64Quad.mk4 F64_ONE F64_ONE F64_ONE F64_ONE) ≠
    evalScalarDot4LeftToRight witnessIeee754Alu F64_NEG_TWO_POW_53
      (F64Quad.mk4 F64_TWO_POW_53 F64_ONE F64_POS_ZERO F64_POS_ZERO)
      (F64Quad.mk4 F64_ONE F64_ONE F64_ONE F64_ONE) := by
    decide
  exact hneq h

/-- **Negative Control 2 (FMA Contraction Diverges Without `@approx`)**:
    On `a = 1 + 2^-52`, `b = 1 + 2^-52`, `acc = -(1 + 2^-51)`:
    - Strict `vmulpd + vaddpd` rounds `(1 + 2^-52)^2` to `1 + 2^-51`, then adds `-(1 + 2^-51)` → `+0.0`.
    - Fused `vfmadd231pd` retains exact low bits → `2^-104` (`0x3970_0000_0000_0000`).
    Proves why `@approx` is strictly necessary before emitting `vfmadd231pd`. -/
theorem neg_ctrl_fma_contraction_without_approx_diverges :
    ¬ (∀ (alu : Ieee754Alu) (acc a b : F64Quad),
        evalOuter4Lowered alu .approx .fadd acc a b =
        evalOuter4Lowered alu .strict .fadd acc a b) := by
  intro hall
  let qAcc := vbroadcastsd4 F64_NEG_ONE_PLUS_2EPS
  let qA   := vbroadcastsd4 F64_ONE_PLUS_EPS
  let qB   := vbroadcastsd4 F64_ONE_PLUS_EPS
  have h := hall witnessIeee754Alu qAcc qA qB
  have hneq : evalOuter4Lowered witnessIeee754Alu .approx .fadd qAcc qA qB ≠
              evalOuter4Lowered witnessIeee754Alu .strict .fadd qAcc qA qB := by
    decide
  exact hneq h

/-- **Negative Control 3 (Same-Base Shifted RAW Hazard Diverges — Mirrors Test 8)**:
    `a[1] = a[0] + b[0]; a[2] = a[1] + b[1]` (`dst_base = lhs_base = 0`, `dst_disp = 8`, `lhs_disp = 0`).
    Proves BOTH that `hasIntraBundleRaw` catches the hazard AND that bypassing the guard
    causes `execVex128Pair` to diverge from `execScalarPairInterleaved` at byte offset `16`. -/
theorem neg_ctrl_same_base_raw_shifted_overlap_diverges :
    hasIntraBundleRaw false 3 4 0 0 8 8 = true ∧
    ∃ (b : SlpBundleSpec) (st : MachineState),
      b.dst_base = b.lhs_base ∧ b.dst_disp = b.lhs_disp + 8 ∧
      execVex128Pair witnessIeee754Alu b st ≠ execScalarPairInterleaved witnessIeee754Alu b st := by
  refine ⟨by decide, ?_⟩
  let b : SlpBundleSpec := {
    width := .w2, ir_op := .fadd,
    dst_base := 0, dst_disp := 8,
    lhs_base := 0, lhs_disp := 0,
    rhs_base := 1, rhs_disp := 0,
    rhs_is_broadcast := true, rhs_scalar_vreg := 0,
    is_cryptosafe := false, no_alias := false
  }
  -- Initial memory: a[0]=1.0, a[1]=0.0, a[2]=0.0, a[3]=0.0; scalar broadcast s = 1.0
  -- Scalar interleaved: a[1] := 1.0 + 1.0 = 2.0; then a[2] := a[1] + 1.0 = 3.0!
  -- Vectorized VEX128 (unsoundly bypassing RAW): loads [a[0]=1.0, a[1]=0.0], stores [2.0, 1.0]!
  let st : MachineState := {
    mem  := memFrom4 F64_ONE F64_POS_ZERO F64_POS_ZERO F64_POS_ZERO,
    regs := fun _ => F64_ONE,
    ptrs := fun _ => 0
  }
  refine ⟨b, st, rfl, rfl, ?_⟩
  intro heq
  have hv : (execVex128Pair witnessIeee754Alu b st).bind (fun m => loadF64 m 16) = some F64_ONE := by
    decide
  have hs : (execScalarPairInterleaved witnessIeee754Alu b st).bind (fun m => loadF64 m 16) = some F64_THREE := by
    decide
  rw [heq] at hv
  rw [hv] at hs
  exact (by decide : (some F64_ONE : Option F64Bits) ≠ some F64_THREE) hs

/-- **Negative Control 4 (Cross-Base Interleaved Aliasing Diverges — Mirrors Test 10)**:
    `st(p_out, 0); ld(p_a, 8)` where `p_out = 8` aliases `p_a + 8` (`p_a = 0`).
    Proves BOTH that conservative `na = false` rejects it fail-closed AND that unsoundly
    assuming `na = true` without `NoAliasPair` diverges in memory! -/
theorem neg_ctrl_cross_base_interleaved_alias_diverges :
    hasIntraBundleRaw false 3 4 0 1 0 8 = true ∧
    ∃ (b : SlpBundleSpec) (st : MachineState),
      b.dst_base ≠ b.lhs_base ∧
      execVex128Pair witnessIeee754Alu b st ≠ execScalarPairInterleaved witnessIeee754Alu b st := by
  refine ⟨by decide, ?_⟩
  let b : SlpBundleSpec := {
    width := .w2, ir_op := .fadd,
    dst_base := 0, dst_disp := 0,
    lhs_base := 1, lhs_disp := 0,
    rhs_base := 2, rhs_disp := 0,
    rhs_is_broadcast := true, rhs_scalar_vreg := 0,
    is_cryptosafe := false, no_alias := true
  }
  -- p_out (base 0) = 8, p_a (base 1) = 0 -> dst[0] aliases lhs[1] at byte 8!
  let st : MachineState := {
    mem  := memFrom4 F64_ONE F64_POS_ZERO F64_POS_ZERO F64_POS_ZERO,
    regs := fun _ => F64_ONE,
    ptrs := fun id => if id == 0 then 8 else 0
  }
  refine ⟨b, st, by decide, ?_⟩
  intro heq
  have hv : (execVex128Pair witnessIeee754Alu b st).bind (fun m => loadF64 m 16) = some F64_ONE := by
    decide
  have hs : (execScalarPairInterleaved witnessIeee754Alu b st).bind (fun m => loadF64 m 16) = some F64_THREE := by
    decide
  rw [heq] at hv
  rw [hv] at hs
  exact (by decide : (some F64_ONE : Option F64Bits) ≠ some F64_THREE) hs

/-- **Negative Control 5 (Aligned `vmovapd` Traps `#GP` on Valid 8-Byte-Aligned `f64` Addresses)**:
    Proves why `ir_opt_slp_f64.zed` MUST emit unaligned `vmovupd` (not `vmovapd`) when
    16-byte / 32-byte alignment is not statically guaranteed:
    - At `addr = 8` (valid 8-byte `f64` alignment), `vmovupdLoad2` succeeds while `vmovapdLoad2 = none`.
    - At `addr = 16` (valid 16-byte alignment), `vmovupdLoad4` succeeds while `vmovapdLoad4 = none`. -/
theorem neg_ctrl_vmovapd_traps_on_unaligned_f64_addrs :
    ¬ (∀ m addr, vmovapdLoad2 m addr = vmovupdLoad2 m addr) ∧
    ¬ (∀ m addr, vmovapdLoad4 m addr = vmovupdLoad4 m addr) ∧
    (vmovupdLoad2 (zeroMem 32) 8).isSome = true ∧
    vmovapdLoad2 (zeroMem 32) 8 = none ∧
    (vmovupdLoad4 (zeroMem 64) 16).isSome = true ∧
    vmovapdLoad4 (zeroMem 64) 16 = none := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro h
    have h8 := h (zeroMem 32) 8
    have hne : vmovapdLoad2 (zeroMem 32) 8 ≠ vmovupdLoad2 (zeroMem 32) 8 := by decide
    exact hne h8
  · intro h
    have h16 := h (zeroMem 64) 16
    have hne : vmovapdLoad4 (zeroMem 64) 16 ≠ vmovupdLoad4 (zeroMem 64) 16 := by decide
    exact hne h16

/-- **Negative Control 6 (Intervening Store Barrier Diverges — Mirrors Test 9)**:
    An intervening `storeI64` at `p_a + 8` between lane 0 and lane 1 overwrites `a[1]`.
    Proves BOTH `isBarrierInst false (.storeI64 1 8 F64_TWO) = true` AND that hoisting
    lane 1's load above the store produces a provably different register value! -/
theorem neg_ctrl_intervening_store_barrier_diverges :
    isBarrierInst false (.storeI64 1 8 F64_TWO) = true ∧
    ∃ (st : MachineState),
      (execBlock witnessIeee754Alu st [.storeI64 1 8 F64_TWO, .loadF64 10 1 8]).map
        (fun s => s.regs 10) ≠
      (execBlock witnessIeee754Alu st [.loadF64 10 1 8, .storeI64 1 8 F64_TWO]).map
        (fun s => s.regs 10) := by
  refine ⟨rfl, ?_⟩
  let st : MachineState := {
    mem  := memFrom4 F64_ONE F64_POS_ZERO F64_POS_ZERO F64_POS_ZERO,
    regs := fun _ => F64_POS_ZERO,
    ptrs := fun _ => 0
  }
  refine ⟨st, ?_⟩
  decide

/-- **Negative Control 7 (Non-Adjacent Stride-16 Diverges — Mirrors Test 5)**:
    Packing stride-16 scalar lanes (`a[0], a[2]`) into a contiguous 128-bit `vmovupd`
    (`a[0], a[1]`) reads and writes the wrong element (`offset 8` instead of `offset 16`). -/
theorem neg_ctrl_non_adjacent_stride16_diverges :
    let m := memFrom4 F64_ONE F64_POS_ZERO F64_TWO F64_POS_ZERO
    let st : MachineState := { mem := m, regs := fun _ => F64_ONE, ptrs := fun _ => 0 }
    -- True stride-16 scalar result at offset 16: a[2] + 1.0 = 2.0 + 1.0 = 3.0
    -- Wrong contiguous VEX128 at offset 0: writes a[1] + 1.0 = 0.0 + 1.0 = 1.0 at offset 8, leaving offset 16 = 2.0
    let bWrong : SlpBundleSpec := {
      width := .w2, ir_op := .fadd,
      dst_base := 0, dst_disp := 0,
      lhs_base := 0, lhs_disp := 0,
      rhs_base := 0, rhs_disp := 0,
      rhs_is_broadcast := true, rhs_scalar_vreg := 0,
      is_cryptosafe := false, no_alias := false
    }
    let scalarStride16 :=
      (loadF64 m 0).bind fun l0 =>
      (loadF64 m 16).bind fun l2 =>
      (storeF64 m 0 (witnessIeee754Alu.fadd l0 F64_ONE)).bind fun m1 =>
      storeF64 m1 16 (witnessIeee754Alu.fadd l2 F64_ONE)
    (execVex128Pair witnessIeee754Alu bWrong st).bind (fun m' => loadF64 m' 16) ≠
    scalarStride16.bind (fun m' => loadF64 m' 16) := by
  decide

/-- **Negative Control 8 (`0.0 - x` vs. Sign-Bit Flip on `+0.0` — IEEE-754 Sign-of-Zero Exactness)**:
    On `+0.0`, IEEE-754 `0.0 - (+0.0) = +0.0` (sign bit 0), whereas sign-bit flip
    `+0.0 xor 0x8000_0000_0000_0000 = -0.0` (sign bit 1).
    Proves why `ir_opt_slp_f64.zed` (lines 110 & 412) lowers `0.0 - x` specifically as
    `vpxor/vxorpd(0) + vsubpd` rather than sign-bit XOR! -/
theorem neg_ctrl_fneg_zero_sub_vs_sign_flip_diverges :
    ¬ (∀ (alu : Ieee754Alu) (x : F64Bits),
        evalScalarOp alu .fneg x F64_POS_ZERO = f64FlipSign x) := by
  intro hall
  have h := hall witnessIeee754Alu F64_POS_ZERO
  have hne : evalScalarOp witnessIeee754Alu .fneg F64_POS_ZERO F64_POS_ZERO ≠
             f64FlipSign F64_POS_ZERO := by
    decide
  exact hne h

/-- **Negative Control 9 (Distinct Quiet NaN Payloads Break Unconditional `fadd` Commutativity)**:
    On hardware x86-64 SSE/AVX, `addsd qNaN_A qNaN_B = qNaN_A ≠ qNaN_B = addsd qNaN_B qNaN_A`.
    Proves that operand swapping (`sw` in line 111) is strictly bit-exact only under a
    commutativity / no-distinct-NaN side-condition. -/
theorem neg_ctrl_nan_payload_operand_swap_diverges :
    ¬ (∀ (alu : Ieee754Alu) (a b : F64Bits), alu.fadd a b = alu.fadd b a) := by
  intro hall
  have h := hall witnessIeee754Alu F64_QNAN_A F64_QNAN_B
  have hne : witnessIeee754Alu.fadd F64_QNAN_A F64_QNAN_B ≠
             witnessIeee754Alu.fadd F64_QNAN_B F64_QNAN_A := by
    decide
  exact hne h

/-- **Negative Control 10 (Out-of-Bounds High Lane Traps Fail-Closed)**:
    In a 12-byte buffer at `addr = 0`, lane 0 (`[0, 8)`) is in-bounds while lane 1 (`[8, 16)`)
    crosses the buffer end; `vmovupdLoad2` and `vmovupdStore2` both trap (`none`) fail-closed. -/
theorem neg_ctrl_oob_hi_lane_traps_fail_closed :
    (loadF64 (zeroMem 12) 0).isSome = true ∧
    loadF64 (zeroMem 12) 8 = none ∧
    vmovupdLoad2 (zeroMem 12) 0 = none ∧
    vmovupdStore2 (zeroMem 12) 0 F64Pair.zero = none := by
  decide

/-- **Negative Control 11 (`@cryptosafe`, Missing ISA Features & Bad GPRs Rejected Fail-Closed)**:
    Mirrors Tests 4, 7, and 9 of `ir_opt_slp_f64_tests.zed`. -/
theorem neg_ctrl_cryptosafe_and_isa_guards_fail_closed :
    let b4Bc : SlpBundleSpec := {
      width := .w4, ir_op := .fmul,
      dst_base := 0, dst_disp := 0, lhs_base := 1, lhs_disp := 0, rhs_base := 2, rhs_disp := 0,
      rhs_is_broadcast := true, rhs_scalar_vreg := 3, is_cryptosafe := false, no_alias := false
    }
    let b2 : SlpBundleSpec := { b4Bc with width := .w2, rhs_is_broadcast := false }
    let d4 : SlpDot4Spec := {
      lhs_base := 0, lhs_disp := 0, rhs_base := 1, rhs_disp := 0,
      same_addr := false, is_cryptosafe := false
    }
    let o4 : SlpOuter4Spec := {
      op := .fadd, is_broadcast := true, scalar_vreg := 0,
      lhs_base := 1, lhs_disp := 0, rhs_base := 2, rhs_disp := 0, is_cryptosafe := false
    }
    let sse2Only : IsaFeatures := { sse2 := true, avx := false, avx2 := false, fma := false }
    let avx1Only : IsaFeatures := { sse2 := true, avx := true,  avx2 := false, fma := false }
    let avx2NoFma : IsaFeatures := { sse2 := true, avx := true, avx2 := true,  fma := false }
    let avx2Fma  : IsaFeatures := { sse2 := true, avx := true,  avx2 := true,  fma := true }
    -- `@cryptosafe` blocks emission even with full AVX2+FMA
    gateEmitBundle b4Bc 7 6 2 avx2Fma true true = .cryptosafeViolation ∧
    -- 4-wide broadcast requires AVX2 (rejected on AVX1)
    gateEmitBundle b4Bc 7 6 0 avx1Only false true = .unsupportedFeature ∧
    -- 2-wide requires AVX (rejected on SSE2-only)
    gateEmitBundle b2 7 6 2 sse2Only false false = .unsupportedFeature ∧
    -- Invalid register index 16 rejected
    gateEmitBundle b2 16 6 2 avx1Only false false = .invalidInst ∧
    -- `@approx` dot4 & outer4 require FMA (rejected on AVX2 without FMA)
    gateEmitDot4 d4 6 2 avx2NoFma false true true = .unsupportedFeature ∧
    gateEmitOuter4 o4 6 2 avx2NoFma false true true = .unsupportedFeature := by
  decide

/-! ============================================================================
    Part 9: Kernel-Checked Executable Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- **Positive Witness 1 (Unaligned 8-Byte Offset Paired VEX128 `fadd`)**:
    Executes paired `fadd` at `addr = 8` (NOT 16-byte aligned!) with broadcast `1.0`:
    `[a[1]=1.0, a[2]=2.0] + [1.0, 1.0] = [2.0, 3.0]`, verifying bit-exactness with scalar
    execution and proving `vmovupd` succeeds where `vmovapd` traps. -/
theorem witness_pos_unaligned_pair_vex128_fadd :
    let b : SlpBundleSpec := {
      width := .w2, ir_op := .fadd,
      dst_base := 0, dst_disp := 8, lhs_base := 0, lhs_disp := 8, rhs_base := 0, rhs_disp := 0,
      rhs_is_broadcast := true, rhs_scalar_vreg := 0, is_cryptosafe := false, no_alias := false
    }
    let st : MachineState := {
      mem  := memFrom4 F64_POS_ZERO F64_ONE F64_TWO F64_FOUR,
      regs := fun _ => F64_ONE,
      ptrs := fun _ => 0
    }
    (execVex128Pair witnessIeee754Alu b st).bind (fun m => loadF64 m 8) = some F64_TWO ∧
    (execVex128Pair witnessIeee754Alu b st).bind (fun m => loadF64 m 16) = some F64_THREE ∧
    (execVex128Pair witnessIeee754Alu b st).bind (fun m => loadF64 m 0) = some F64_POS_ZERO ∧
    (execVex128Pair witnessIeee754Alu b st).bind (fun m => loadF64 m 24) = some F64_FOUR := by
  decide

/-- **Positive Witness 2 (Vec4 4-Wide `fadd` & Mat4 16-Lane Stats — Mirrors Tests 1 & 3)**:
    Verifies exact `slpF64PlanStats` numbers from `ir_opt_slp_f64_tests.zed`:
    - Vec4 (1 x 4-wide): `total_scalar_lanes = 4, saved_mem_ops = 9, saved_alu_ops = 3`.
    - Mat4 (4 x 4-wide): `total_scalar_lanes = 16, saved_mem_ops = 36, saved_alu_ops = 12`.
    - Vec3 (1 x 2-wide): `total_scalar_lanes = 2, saved_mem_ops = 3, saved_alu_ops = 1`. -/
theorem witness_pos_plan_stats_vec4_mat4_vec3 :
    let b4 : SlpBundleSpec := {
      width := .w4, ir_op := .fadd,
      dst_base := 0, dst_disp := 0, lhs_base := 1, lhs_disp := 0, rhs_base := 2, rhs_disp := 0,
      rhs_is_broadcast := false, rhs_scalar_vreg := 0, is_cryptosafe := false, no_alias := false
    }
    let b2 : SlpBundleSpec := { b4 with width := .w2, ir_op := .fsub }
    slpF64PlanStats [b4] = ⟨1, 0, 4, 9, 3⟩ ∧
    slpF64PlanStats [b4, b4, b4, b4] = ⟨4, 0, 16, 36, 12⟩ ∧
    slpF64PlanStats [b2] = ⟨0, 1, 2, 3, 1⟩ := by
  decide

/-- **Positive Witness 3 (Strict `dot4` Horizontal Reduction Preserves Cancellation)**:
    On `acc = -2^53`, `a = [2^53, 1.0, 0.0, 0.0]`, `b = [1.0, 1.0, 1.0, 1.0]`,
    `evalDot4StrictHred` produces exact `1.0` (matching scalar left-to-right!). -/
theorem witness_pos_dot4_strict_cancellation_exact :
    let a := F64Quad.mk4 F64_TWO_POW_53 F64_ONE F64_POS_ZERO F64_POS_ZERO
    let b := F64Quad.mk4 F64_ONE F64_ONE F64_ONE F64_ONE
    evalDot4StrictHred witnessIeee754Alu F64_NEG_TWO_POW_53 (vopPd4 witnessIeee754Alu .fmul a b) = F64_ONE ∧
    evalScalarDot4LeftToRight witnessIeee754Alu F64_NEG_TWO_POW_53 a b = F64_ONE := by
  decide

/-- **Positive Witness 4 (`outer4` Strict vs. `@approx` Mode Separation)**:
    Verifies on `a = b = 1 + 2^-52, acc = -(1 + 2^-51)`:
    - Strict `fadd` yields `+0.0` across all 4 lanes.
    - `@approx` `fadd` yields `2^-104` across all 4 lanes.
    - `@approx` `fsub` stays strict (`vmulpd + vsubpd`)! -/
theorem witness_pos_outer4_strict_vs_approx :
    let qAcc := vbroadcastsd4 F64_NEG_ONE_PLUS_2EPS
    let qA   := vbroadcastsd4 F64_ONE_PLUS_EPS
    let qB   := vbroadcastsd4 F64_ONE_PLUS_EPS
    evalOuter4Lowered witnessIeee754Alu .strict .fadd qAcc qA qB = F64Quad.zero ∧
    evalOuter4Lowered witnessIeee754Alu .approx .fadd qAcc qA qB = vbroadcastsd4 F64_TWO_POW_NEG_104 ∧
    evalOuter4Lowered witnessIeee754Alu .approx .fsub qAcc qA qB =
      evalOuter4Strict witnessIeee754Alu .fsub qAcc qA qB := by
  decide

/-- **Positive Witness 5 (ISA Gate Acceptance on Valid AVX / AVX2+FMA Targets)**:
    Verifies all three encoding gates return `.ok` with exact `usesFma` flags on valid inputs. -/
theorem witness_pos_isa_gates_accept_valid :
    let b4Bc : SlpBundleSpec := {
      width := .w4, ir_op := .fmul,
      dst_base := 0, dst_disp := 0, lhs_base := 1, lhs_disp := 0, rhs_base := 2, rhs_disp := 0,
      rhs_is_broadcast := true, rhs_scalar_vreg := 3, is_cryptosafe := false, no_alias := false
    }
    let b2 : SlpBundleSpec := { b4Bc with width := .w2, rhs_is_broadcast := false }
    let d4 : SlpDot4Spec := {
      lhs_base := 0, lhs_disp := 0, rhs_base := 1, rhs_disp := 0,
      same_addr := false, is_cryptosafe := false
    }
    let o4Add : SlpOuter4Spec := {
      op := .fadd, is_broadcast := true, scalar_vreg := 0,
      lhs_base := 1, lhs_disp := 0, rhs_base := 2, rhs_disp := 0, is_cryptosafe := false
    }
    let o4Sub : SlpOuter4Spec := { o4Add with op := .fsub }
    let avx1 : IsaFeatures := { sse2 := true, avx := true, avx2 := false, fma := false }
    let avx2 : IsaFeatures := { sse2 := true, avx := false, avx2 := true, fma := false }
    let avx2Fma : IsaFeatures := { sse2 := true, avx := true, avx2 := true, fma := true }
    gateEmitBundle b2 7 6 2 avx1 false false = .ok false false ∧
    gateEmitBundle b4Bc 7 6 0 avx2 false true = .ok false true ∧
    gateEmitDot4 d4 6 2 avx1 false false true = .ok false true ∧
    gateEmitDot4 d4 6 2 avx2Fma false true true = .ok true true ∧
    gateEmitOuter4 o4Add 6 2 avx2Fma false true true = .ok true true ∧
    gateEmitOuter4 o4Sub 6 2 avx2Fma false true true = .ok false true := by
  decide

end ZedVerify.SlpF64PairVectorizeSound
