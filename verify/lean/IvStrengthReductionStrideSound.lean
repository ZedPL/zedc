/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Induction-Variable Strength Reduction (IV-SR), Stride Recurrence Equivalence,
  Pointer/Byte-Offset Increment PHIs, Signed/Unsigned No-Overflow Bounds,
  and Fail-Closed Low-ZIR Loop Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IvStrengthReductionStrideSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_iv_sr.zed`
      (`IvSrStats`, `SrLoop`, `BasicIv`, `SrCand`, `SrEdges`,
       `is_inv`, `find_basic_ivs`, `collect_cands`, `emit_pre`, `rewrite_loop`,
       `optimize_iv_sr_fn`, `optimize_iv_sr_workspace`;
       former helpers SK, RP, analyze_loop, phi_src, loop_high_rp, find_unique_add, is_c3, patch_jmps were removed/refactored)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — 64-Bit Machine Word (`BitVec 64`) & Exact Signed/Unsigned Integer Algebra
      - `W64`, `shl3`, `iterVal`, `InI64Range`, `InU64Range`, `MemRegion`, `InBoundsPtr`
      - Exact bit-level shift-by-3 linearity (`shl3_eq_mul_8`, `shl3_add`, `shl3_mul_nat`)
      - Closed-form strength-reduction identities in `W64` for all 6 candidate kinds:
        `mul`, `aff1`, `aff2`, `add_iv`, `shl`, `ptr_shl` (plus unit-step specialization)
      - Signed 64-bit (`InI64Range`) and unsigned 64-bit (`InU64Range`) no-overflow
        homomorphism and monotonic endpoint interval preservation
      - Pointer/byte-offset bounds and 8-byte alignment preservation (`InBoundsPtr`, `Aligned8`)

    Part 2 — Low-ZIR Loop IR, Dominance, Single-Entry Natural Loop & Register Pressure
      - `IrOp`, `IrType`, `PhiEdge`, `IrInst`, `IrBlock`, `IrFunc`, `DomRel`, `DomWF`
      - `SrLoop`, `ValidNaturalLoop`, `isLoopInvariant`, `isLoopInvariant_not_in_loop`
      - `MAX_HEADER_PHIS = 10`, `MAX_LIVE_INS = 12`, `MAX_TOTAL_RP = 14`, `MAX_DERIVED_IVS = 2`
      - `loopHighRp` and register-pressure budget bound after IV-SR

    Part 3 — Basic IV Recognition, Derived Candidate Kinds, Chaining DAG & Unique-Use Fusion
      - `BasicIv`, `ValidBasicIv`, `SrKind`, `SrCand`, `UniqueUseInLoop`, `ValidCandList`
      - Acyclic candidate chaining (`pc < c`), secret-taint exclusion (`secret = false`),
        wrapping-arithmetic guard (`imm = 0`), and `TY_I64` enforcement

    Part 4 — Operational Semantics of Original vs. Strength-Reduced Loops & IR Rewrite
      - `OrigLoopState`, `SrLoopState`, `emitPreInit`, `emitPreStride`, `srLatchStep`
      - `evalOrigCand`, `stepOrigLoop`, `stepSrLoop`, `execOrigLoop`, `execSrLoop`
      - `IvSrStats`, `optimizeIvSrFn`, `optimizeIvSrWorkspace` with `@cryptosafe`,
        register-pressure, and fail-closed `irValidate` gates

    Part 5 — Soundness, Lockstep Bisimulation, Preservation, Progress & Master Theorem
      - `SrSimInv` base case (`srSimInv_init`), inductive step (`srSimInv_step`),
        and multi-iteration lockstep equivalence (`sr_multi_iter_equiv`)
      - Memory-load/store address & state equivalence (`sr_memory_equiv`)
      - Dead-code drop safety (`dropped_insts_unreferenced`) and loop progress (`sr_loop_progress`)
      - `@cryptosafe` & `secret` preservation, signed no-overflow exactness,
        in-bounds aligned pointer soundness, `IvSrStats` accounting, and master theorem
        `iv_strength_reduction_stride_sound`

    Part 6 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 9 constructive counterexamples proving strict necessity of every guard/side-condition

    Part 7 — Kernel-Checked Executable Witnesses (`rfl` / `decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IvStrengthReductionStrideSound.lean
-/

namespace ZedVerify.IvStrengthReductionStrideSound

/-! ============================================================================
    Part 1: 64-Bit Machine Word (`BitVec 64`) & Exact Integer / Address Algebra
    ============================================================================ -/

/-- 64-bit Low-ZIR machine integer (`TY_I64`). -/
abbrev W64 := BitVec 64

/-- Constant shift amount `3` (`SK[#sh3] = 3`) for 8-byte word/pointer scaling. -/
def PTR_SHIFT_3 : Nat := 3

/-- Constant byte stride `8 = 2^3` for 64-bit word/pointer indexing. -/
def PTR_STRIDE_8 : W64 := 8#64

/-- Left shift by 3 bits in 64-bit two's-complement arithmetic (`x << 3`). -/
def shl3 (x : W64) : W64 := x <<< PTR_SHIFT_3

/-- Signed 64-bit integer lower bound `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Signed 64-bit integer upper bound `2^63 - 1`. -/
def I64_MAX : Int := (2 ^ 63) - 1

/-- Unsigned 64-bit modulus `2^64`. -/
def U64_MOD : Nat := 2 ^ 64

/-- Exact predicate asserting an integer lies in signed 64-bit range `[-2^63, 2^63 - 1]`. -/
def InI64Range (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Exact predicate asserting a natural number lies in unsigned 64-bit range `[0, 2^64 - 1]`. -/
def InU64Range (x : Nat) : Prop := x < U64_MOD

/-- Exact predicate asserting a signed integer is non-negative and fits in `U64`. -/
def InNonNegU64 (x : Int) : Prop := 0 ≤ x ∧ x < (U64_MOD : Int)

/-- Convert an integer to `W64` (two's-complement wrapping). -/
def w64OfInt (x : Int) : W64 := BitVec.ofInt 64 x

/-- Convert a natural number to `W64` (mod `2^64`). -/
def w64OfNat (n : Nat) : W64 := BitVec.ofNat 64 n

/-- Arithmetic progression in `W64`: `init + k * step` at loop iteration `k`. -/
def iterVal (init step : W64) (k : Nat) : W64 :=
  init + w64OfNat k * step

/-- Arithmetic progression in exact integers `Int`: `init + k * step`. -/
def iterInt (init step : Int) (k : Nat) : Int :=
  init + (k : Int) * step

/-- Arithmetic progression in exact naturals `Nat`: `init + k * step`. -/
def iterNat (init step : Nat) (k : Nat) : Nat :=
  init + k * step

/-! ### Fundamental `W64` Ring & Shift-by-3 Identities -/

@[simp]
theorem w64OfNat_zero : w64OfNat 0 = 0#64 := rfl

@[simp]
theorem w64OfNat_one : w64OfNat 1 = 1#64 := rfl

theorem w64OfNat_add (a b : Nat) :
    w64OfNat (a + b) = w64OfNat a + w64OfNat b := by
  apply BitVec.eq_of_toNat_eq
  simp [w64OfNat, BitVec.toNat_add, Nat.add_mod]

theorem w64OfNat_succ (k : Nat) :
    w64OfNat (k + 1) = w64OfNat k + 1#64 := by
  exact w64OfNat_add k 1

theorem w64OfNat_mul (a b : Nat) :
    w64OfNat (a * b) = w64OfNat a * w64OfNat b := by
  apply BitVec.eq_of_toNat_eq
  simp [w64OfNat, BitVec.toNat_mul, Nat.mul_mod]

theorem w64_add_assoc (a b c : W64) : (a + b) + c = a + (b + c) := BitVec.add_assoc a b c

theorem w64_add_comm (a b : W64) : a + b = b + a := BitVec.add_comm a b

theorem w64_add_zero (a : W64) : a + 0#64 = a := BitVec.add_zero a

theorem w64_zero_add (a : W64) : 0#64 + a = a := BitVec.zero_add a

theorem w64_mul_comm (a b : W64) : a * b = b * a := BitVec.mul_comm a b

theorem w64_mul_assoc (a b c : W64) : (a * b) * c = a * (b * c) := BitVec.mul_assoc a b c

theorem w64_mul_one (a : W64) : a * 1#64 = a := BitVec.mul_one a

theorem w64_one_mul (a : W64) : 1#64 * a = a := BitVec.one_mul a

theorem w64_zero_mul (a : W64) : 0#64 * a = 0#64 := BitVec.zero_mul

theorem w64_mul_zero (a : W64) : a * 0#64 = 0#64 := BitVec.mul_zero

theorem w64_left_distrib (a b c : W64) : a * (b + c) = a * b + a * c := BitVec.mul_add

theorem w64_right_distrib (a b c : W64) : (a + b) * c = a * c + b * c := BitVec.add_mul

/-- Exact bit-level theorem: left-shifting a `W64` by `3` equals multiplying by `8#64`. -/
theorem shl3_eq_mul_8 (x : W64) : shl3 x = x * PTR_STRIDE_8 := by
  apply BitVec.eq_of_toNat_eq
  simp [shl3, PTR_SHIFT_3, PTR_STRIDE_8, BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-- Exact linearity of `shl3` over 64-bit addition: `(x + y) << 3 = (x << 3) + (y << 3)`. -/
theorem shl3_add (x y : W64) : shl3 (x + y) = shl3 x + shl3 y := by
  rw [shl3_eq_mul_8, shl3_eq_mul_8, shl3_eq_mul_8, w64_right_distrib]

/-- Exact homogeneity of `shl3` over 64-bit multiplication. -/
theorem shl3_mul (a x : W64) : shl3 (a * x) = a * shl3 x := by
  rw [shl3_eq_mul_8, shl3_eq_mul_8, w64_mul_assoc]

/-- Exact homogeneity of `shl3` over natural-number scaling. -/
theorem shl3_mul_nat (k : Nat) (x : W64) :
    shl3 (w64OfNat k * x) = w64OfNat k * shl3 x :=
  shl3_mul (w64OfNat k) x

/-! ### `iterVal` Recurrence & Strength-Reduction Closed-Form Identities in `W64` -/

@[simp]
theorem iterVal_zero (init step : W64) : iterVal init step 0 = init := by
  simp [iterVal]

theorem iterVal_succ (init step : W64) (k : Nat) :
    iterVal init step (k + 1) = iterVal init step k + step := by
  unfold iterVal
  rw [w64OfNat_succ, w64_right_distrib, w64_one_mul, w64_add_assoc]

/-- Kind 1 (`#mul`): `(i_0 + k*s) * a = (i_0 * a) + k * (a * s)` in `W64`. -/
theorem sr_mul_equiv (i0 s a : W64) (k : Nat) :
    iterVal i0 s k * a = iterVal (i0 * a) (a * s) k := by
  unfold iterVal
  rw [w64_right_distrib, w64_mul_assoc, w64_mul_comm s a]

/-- Kind 1 (`#mul`) unit-step specialization (`step_c && step_val == 1`):
    `(i_0 + k*1) * a = (i_0 * a) + k * a`. -/
theorem sr_mul_unit_step_equiv (i0 a : W64) (k : Nat) :
    iterVal i0 1#64 k * a = iterVal (i0 * a) a k := by
  rw [sr_mul_equiv, w64_mul_one]

/-- Kind 2a (`#aff` 1-add): `(i_0 + k*s) * a + b = ((i_0 * a) + b) + k * (a * s)` in `W64`. -/
theorem sr_aff1_equiv (i0 s a b : W64) (k : Nat) :
    iterVal i0 s k * a + b = iterVal (i0 * a + b) (a * s) k := by
  rw [sr_mul_equiv]
  unfold iterVal
  rw [w64_add_assoc, w64_add_comm (w64OfNat k * (a * s)) b, ← w64_add_assoc]

/-- Kind 2a (`#aff` 1-add) unit-step specialization. -/
theorem sr_aff1_unit_step_equiv (i0 a b : W64) (k : Nat) :
    iterVal i0 1#64 k * a + b = iterVal (i0 * a + b) a k := by
  rw [sr_aff1_equiv, w64_mul_one]

/-- Kind 2b (`#aff` 2-add): `((i_0 + k*s) * a + b) + c = (((i_0 * a) + b) + c) + k * (a * s)`. -/
theorem sr_aff2_equiv (i0 s a b c : W64) (k : Nat) :
    (iterVal i0 s k * a + b) + c = iterVal ((i0 * a + b) + c) (a * s) k := by
  rw [sr_aff1_equiv]
  unfold iterVal
  rw [w64_add_assoc, w64_add_comm (w64OfNat k * (a * s)) c, ← w64_add_assoc]

/-- Kind 2b (`#aff` 2-add) unit-step specialization. -/
theorem sr_aff2_unit_step_equiv (i0 a b c : W64) (k : Nat) :
    (iterVal i0 1#64 k * a + b) + c = iterVal ((i0 * a + b) + c) a k := by
  rw [sr_aff2_equiv, w64_mul_one]

/-- Kind 3 (`#add_iv`): `(i_0 + k*s) + b = (i_0 + b) + k * s` in `W64`. -/
theorem sr_add_iv_equiv (i0 s b : W64) (k : Nat) :
    iterVal i0 s k + b = iterVal (i0 + b) s k := by
  unfold iterVal
  rw [w64_add_assoc, w64_add_comm (w64OfNat k * s) b, ← w64_add_assoc]

/-- Kind 4 (`#shl`): `(x_0 + k*dx) << 3 = (x_0 << 3) + k * (dx << 3)` in `W64`. -/
theorem sr_shl3_equiv (x0 dx : W64) (k : Nat) :
    shl3 (iterVal x0 dx k) = iterVal (shl3 x0) (shl3 dx) k := by
  unfold iterVal
  rw [shl3_add, shl3_mul_nat]

/-- Kind 5 (`#ptr_shl`): `b + ((x_0 + k*dx) << 3) = (b + (x_0 << 3)) + k * (dx << 3)` in `W64`. -/
theorem sr_ptr_shl3_equiv (b x0 dx : W64) (k : Nat) :
    b + shl3 (iterVal x0 dx k) = iterVal (b + shl3 x0) (shl3 dx) k := by
  rw [sr_shl3_equiv]
  unfold iterVal
  rw [← w64_add_assoc]

/-- Chained 2D matrix pointer theorem:
    `base + ((((i_0 + k*s) * rowStride) + col) << 3)` equals a single pointer PHI! -/
theorem sr_chained_2d_ptr_equiv (base i0 s rowStride col : W64) (k : Nat) :
    base + shl3 (iterVal i0 s k * rowStride + col) =
      iterVal (base + shl3 (i0 * rowStride + col)) (shl3 (rowStride * s)) k := by
  rw [sr_aff1_equiv, sr_ptr_shl3_equiv]

/-! ### Exact Signed (`Int`) & Unsigned (`Nat`) No-Overflow Bounds & Pointer Safety -/

theorem w64OfInt_add (a b : Int) :
    w64OfInt (a + b) = w64OfInt a + w64OfInt b := by
  unfold w64OfInt
  rw [BitVec.ofInt_add]

theorem w64OfInt_mul (a b : Int) :
    w64OfInt (a * b) = w64OfInt a * w64OfInt b := by
  unfold w64OfInt
  rw [BitVec.ofInt_mul]

theorem w64OfInt_ofNat (n : Nat) :
    w64OfInt (n : Int) = w64OfNat n := by
  unfold w64OfInt w64OfNat
  exact BitVec.ofInt_natCast 64 n

theorem w64OfInt_toInt_eq {x : Int} (hx : InI64Range x) :
    (w64OfInt x).toInt = x := by
  unfold w64OfInt
  rw [BitVec.toInt_ofInt]
  unfold InI64Range I64_MIN I64_MAX at hx
  have h1 : -(2 ^ 63 : Int) ≤ x := hx.1
  have h2 : x < (2 ^ 63 : Int) := by omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem w64OfNat_toNat_eq {n : Nat} (hn : InU64Range n) :
    (w64OfNat n).toNat = n := by
  unfold w64OfNat InU64Range U64_MOD at *
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Exact signed `iterInt` recurrence maps homomorphically to `iterVal` in `W64`. -/
theorem w64OfInt_iterInt (init step : Int) (k : Nat) :
    w64OfInt (iterInt init step k) = iterVal (w64OfInt init) (w64OfInt step) k := by
  unfold iterInt iterVal
  rw [w64OfInt_add, w64OfInt_mul, w64OfInt_ofNat]

/-- Exact unsigned `iterNat` recurrence maps homomorphically to `iterVal` in `W64`. -/
theorem w64OfNat_iterNat (init step k : Nat) :
    w64OfNat (iterNat init step k) = iterVal (w64OfNat init) (w64OfNat step) k := by
  unfold iterNat iterVal
  rw [w64OfNat_add, w64OfNat_mul]

/-- Monotonic signed interval bound: if `v0` and `v0 + N * Δ` both lie in `InI64Range`,
    then every intermediate iteration `0 ≤ k ≤ N` lies in `InI64Range` (zero signed overflow!). -/
theorem iterInt_inI64Range_of_endpoints {v0 delta : Int} {N k : Nat}
    (hk : k ≤ N)
    (h0 : InI64Range v0)
    (hN : InI64Range (iterInt v0 delta N)) :
    InI64Range (iterInt v0 delta k) := by
  unfold InI64Range iterInt at *
  have hk_le : (k : Int) ≤ (N : Int) := Int.ofNat_le.mpr hk
  have hk_nonneg : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  by_cases hpos : 0 ≤ delta
  · have hmul1 : 0 ≤ (k : Int) * delta := Int.mul_nonneg hk_nonneg hpos
    have hmul2 : (k : Int) * delta ≤ (N : Int) * delta := Int.mul_le_mul_of_nonneg_right hk_le hpos
    omega
  · have hneg : delta ≤ 0 := by omega
    have hneg_d : 0 ≤ -delta := by omega
    have hmul1 : (k : Int) * (-delta) ≤ (N : Int) * (-delta) :=
      Int.mul_le_mul_of_nonneg_right hk_le hneg_d
    have hmul2 : 0 ≤ (k : Int) * (-delta) := Int.mul_nonneg hk_nonneg hneg_d
    have hrewrite_k : (k : Int) * (-delta) = -((k : Int) * delta) := Int.mul_neg (k : Int) delta
    have hrewrite_N : (N : Int) * (-delta) = -((N : Int) * delta) := Int.mul_neg (N : Int) delta
    omega

/-- Monotonic unsigned interval bound: if `v0 + N * Δ < 2^64`, then every `0 ≤ k ≤ N`
    stays strictly inside `InU64Range` (zero unsigned wraparound!). -/
theorem iterNat_inU64Range_of_endpoint {v0 delta N k : Nat}
    (hk : k ≤ N)
    (hN : InU64Range (iterNat v0 delta N)) :
    InU64Range (iterNat v0 delta k) := by
  unfold InU64Range iterNat at *
  have hmul : k * delta ≤ N * delta := Nat.mul_le_mul_right delta hk
  omega

/-- Exact signed equivalence between `W64` strength-reduced PHI and mathematical integer `iterInt`
    whenever endpoints lie in `InI64Range`. -/
theorem iterVal_toInt_eq_iterInt {v0 delta : Int} {N k : Nat}
    (hk : k ≤ N)
    (h0 : InI64Range v0)
    (hN : InI64Range (iterInt v0 delta N)) :
    (iterVal (w64OfInt v0) (w64OfInt delta) k).toInt = iterInt v0 delta k := by
  rw [← w64OfInt_iterInt]
  exact w64OfInt_toInt_eq (iterInt_inI64Range_of_endpoints hk h0 hN)

/-- Exact unsigned equivalence between `W64` strength-reduced PHI and mathematical natural `iterNat`
    whenever the final endpoint fits in `U64`. -/
theorem iterVal_toNat_eq_iterNat {v0 delta N k : Nat}
    (hk : k ≤ N)
    (hN : InU64Range (iterNat v0 delta N)) :
    (iterVal (w64OfNat v0) (w64OfNat delta) k).toNat = iterNat v0 delta k := by
  rw [← w64OfNat_iterNat]
  exact w64OfNat_toNat_eq (iterNat_inU64Range_of_endpoint hk hN)

/-- Exact signed strength-reduction identity in `Int` for `mul`: `(i0 + k*s)*a = i0*a + k*(a*s)`. -/
theorem iterInt_mul_equiv (i0 s a : Int) (k : Nat) :
    iterInt i0 s k * a = iterInt (i0 * a) (a * s) k := by
  unfold iterInt
  rw [Int.add_mul, Int.mul_assoc, Int.mul_comm s a]

/-- Exact signed strength-reduction identity in `Int` for `aff1`. -/
theorem iterInt_aff1_equiv (i0 s a b : Int) (k : Nat) :
    iterInt i0 s k * a + b = iterInt (i0 * a + b) (a * s) k := by
  rw [iterInt_mul_equiv]
  unfold iterInt
  omega

/-- Exact signed strength-reduction identity in `Int` for `aff2`. -/
theorem iterInt_aff2_equiv (i0 s a b c : Int) (k : Nat) :
    (iterInt i0 s k * a + b) + c = iterInt ((i0 * a + b) + c) (a * s) k := by
  rw [iterInt_aff1_equiv]
  unfold iterInt
  omega

/-- Exact signed strength-reduction identity in `Int` for `shl3` (`* 8`). -/
theorem iterInt_shl3_equiv (x0 dx : Int) (k : Nat) :
    iterInt x0 dx k * 8 = iterInt (x0 * 8) (dx * 8) k := by
  unfold iterInt
  rw [Int.add_mul, Int.mul_assoc]

/-- Exact signed strength-reduction identity in `Int` for `ptr_shl` (`b + x * 8`). -/
theorem iterInt_ptr_shl3_equiv (b x0 dx : Int) (k : Nat) :
    b + iterInt x0 dx k * 8 = iterInt (b + x0 * 8) (dx * 8) k := by
  rw [iterInt_shl3_equiv]
  unfold iterInt
  omega

/-- Contiguous byte-addressable memory region `[base, base + byteLen)` within 64-bit address space. -/
structure MemRegion where
  base : Nat
  byteLen : Nat
  noAddrWrap : base + byteLen ≤ U64_MOD
  aligned8 : base % 8 = 0
  deriving DecidableEq, Repr

/-- Predicate asserting a 64-bit pointer `ptr` addresses an 8-byte word strictly inside `reg`. -/
def InBoundsWord8 (reg : MemRegion) (ptr : W64) : Prop :=
  reg.base ≤ ptr.toNat ∧ ptr.toNat + 8 ≤ reg.base + reg.byteLen

/-- Predicate asserting a 64-bit pointer `ptr` is 8-byte aligned. -/
def Aligned8 (ptr : W64) : Prop := ptr.toNat % 8 = 0

/-- Exact pointer/byte-offset bounds and 8-byte alignment theorem for `ptr_shl` PHIs:
    if element indices `idx_k = idx0 + k * step` satisfy `8 * (idx0 + N * step) + 8 ≤ reg.byteLen`,
    then at every iteration `0 ≤ k ≤ N`, the strength-reduced pointer PHI:
    (1) equals the exact byte address `reg.base + 8 * (idx0 + k * step)` without wraparound,
    (2) stays strictly within `[reg.base, reg.base + reg.byteLen - 8]`, and
    (3) preserves 8-byte alignment! -/
theorem ptr_shl3_inbounds_and_aligned
    (reg : MemRegion) (idx0 step N k : Nat)
    (hk : k ≤ N)
    (hElemBound : 8 * (idx0 + N * step) + 8 ≤ reg.byteLen) :
    let ptrPhi := iterVal (w64OfNat reg.base + shl3 (w64OfNat idx0)) (shl3 (w64OfNat step)) k
    ptrPhi.toNat = reg.base + 8 * (idx0 + k * step) ∧
    InBoundsWord8 reg ptrPhi ∧
    Aligned8 ptrPhi := by
  intro ptrPhi
  have hsh0 : shl3 (w64OfNat idx0) = w64OfNat (8 * idx0) := by
    rw [shl3_eq_mul_8, PTR_STRIDE_8]
    have h8 : (8#64 : W64) = w64OfNat 8 := rfl
    rw [h8, ← w64OfNat_mul, Nat.mul_comm]
  have hshs : shl3 (w64OfNat step) = w64OfNat (8 * step) := by
    rw [shl3_eq_mul_8, PTR_STRIDE_8]
    have h8 : (8#64 : W64) = w64OfNat 8 := rfl
    rw [h8, ← w64OfNat_mul, Nat.mul_comm]
  have hphi_eq : ptrPhi = iterVal (w64OfNat (reg.base + 8 * idx0)) (w64OfNat (8 * step)) k := by
    dsimp only [ptrPhi]
    rw [hsh0, hshs, ← w64OfNat_add]
  have hN_lt : InU64Range (iterNat (reg.base + 8 * idx0) (8 * step) N) := by
    unfold InU64Range iterNat
    have hno := reg.noAddrWrap
    have hdist : 8 * (idx0 + N * step) = 8 * idx0 + N * (8 * step) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 8 N, Nat.mul_assoc]
    omega
  have htoNat : ptrPhi.toNat = iterNat (reg.base + 8 * idx0) (8 * step) k := by
    rw [hphi_eq]
    exact iterVal_toNat_eq_iterNat hk hN_lt
  have harith : iterNat (reg.base + 8 * idx0) (8 * step) k = reg.base + 8 * (idx0 + k * step) := by
    unfold iterNat
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm k 8, Nat.mul_assoc]
  have haddr : ptrPhi.toNat = reg.base + 8 * (idx0 + k * step) := by
    rw [htoNat, harith]
  refine ⟨haddr, ?_, ?_⟩
  · unfold InBoundsWord8
    rw [haddr]
    have hkmul : k * step ≤ N * step := Nat.mul_le_mul_right step hk
    omega
  · unfold Aligned8
    rw [haddr, Nat.add_mod, reg.aligned8, Nat.mul_mod_right]

/-! ============================================================================
    Part 2: Low-ZIR Loop IR, Dominance, Single-Entry Natural Loop & RP Guard
    ============================================================================ -/

/-- Basic block identifier in `IrFunc`. -/
abbrev BlockId := Nat

/-- SSA instruction / value identifier in `IrFunc`. -/
abbrev InstId := Nat

/-- Low-ZIR instruction opcodes relevant to `ir_opt_iv_sr.zed`. -/
inductive IrOp where
  | blockParam : IrOp
  | constI64   : IrOp
  | add        : IrOp
  | mul        : IrOp
  | shl        : IrOp
  | load       : IrOp
  | store      : IrOp
  | jmp        : IrOp
  | brIf       : IrOp
  | ret        : IrOp
  | call       : IrOp
  | other      : IrOp
  deriving DecidableEq, Repr

/-- Low-ZIR scalar value type (only `TY_I64` participates in IV-SR). -/
inductive IrType where
  | tyI64   : IrType
  | tyOther : IrType
  deriving DecidableEq, Repr

/-- Parallel PHI edge assignment `(dst := src)` attached to an `IR[#jmp]` terminator. -/
structure PhiEdge where
  dst : InstId
  src : InstId
  deriving DecidableEq, Repr

/-- Low-ZIR instruction record mirroring the flat SoA fields of `IrFunc`. -/
structure IrInst where
  op       : IrOp
  ty       : IrType := .tyI64
  a0       : InstId := 0
  a1       : InstId := 0
  a2       : InstId := 0
  imm      : Int    := 0
  secret   : Bool   := false
  phiEdges : List PhiEdge := []
  callArgs : List InstId := []
  deriving DecidableEq, Repr

/-- Low-ZIR basic block slice metadata. -/
structure IrBlock where
  startIdx : Nat
  len      : Nat
  deriving DecidableEq, Repr

/-- Low-ZIR function representation mirroring `IrFunc`. -/
structure IrFunc where
  cryptosafe : Bool
  blocks     : List IrBlock
  insts      : List IrInst
  vblk       : InstId → Option BlockId

/-- Register pressure thresholds mirroring `RP = {#max_phi -> 10, #max_li -> 12, #max_tot -> 14}`. -/
def MAX_HEADER_PHIS : Nat := 10
def MAX_LIVE_INS    : Nat := 12
def MAX_TOTAL_RP    : Nat := 14

/-- Per-loop cap on derived IVs mirroring `SK[#max_iv] = 2`. -/
def MAX_DERIVED_IVS : Nat := 2

/-- Dominance relation over basic blocks (`ir_dom_dominates`). -/
abbrev DomRel := BlockId → BlockId → Bool

/-- Well-formedness of a dominator tree relation (reflexive, transitive, antisymmetric). -/
structure DomWF (dom : DomRel) : Prop where
  refl  : ∀ b, dom b b = true
  trans : ∀ a b c, dom a b = true → dom b c = true → dom a c = true
  anti  : ∀ a b, dom a b = true → dom b a = true → a = b

/-- Analyzed single-preheader, single-latch natural loop mirroring `SrLoop`. -/
structure SrLoop where
  hdr    : BlockId
  pre    : BlockId
  latch  : BlockId
  inLoop : BlockId → Bool

/-- Terminator instruction index of block `b` (`bt(irf, b)`). -/
def blockTermIdx (irf : IrFunc) (b : BlockId) : Option InstId :=
  match irf.blocks[b]? with
  | some blk => if blk.len > 0 then some (blk.startIdx + blk.len - 1) else none
  | none     => none

/-- Edge predicate `has_edge(irf, p, dst)` on `jmp` / `brIf` terminators. -/
def hasEdge (irf : IrFunc) (p dst : BlockId) : Bool :=
  match blockTermIdx irf p with
  | none => false
  | some ti =>
    match irf.insts[ti]? with
    | none => false
    | some inst =>
      (inst.op == .jmp && inst.a0 == dst) ||
      (inst.op == .brIf && (inst.a1 == dst || inst.a2 == dst))

/-- Look up the incoming source value for block parameter `bp` on a `jmp` instruction (`phi_src`). -/
def phiSrcOfEdges : List PhiEdge → InstId → Option InstId
  | [], _ => none
  | e :: es, bp => if e.dst == bp then some e.src else phiSrcOfEdges es bp

def phiSrc (irf : IrFunc) (jmpIdx bp : InstId) : Option InstId :=
  match irf.insts[jmpIdx]? with
  | some inst => if inst.op == .jmp then phiSrcOfEdges inst.phiEdges bp else none
  | none => none

/-- Full structural validity of an `SrLoop` mirroring `analyze_loop`. -/
structure ValidNaturalLoop (irf : IrFunc) (dom : DomRel) (lp : SrLoop) : Prop where
  pre_lt_hdr       : lp.pre < lp.hdr
  hdr_le_latch     : lp.hdr ≤ lp.latch
  dom_pre_hdr      : dom lp.pre lp.hdr = true
  dom_hdr_latch    : dom lp.hdr lp.latch = true
  pre_not_in_loop  : lp.inLoop lp.pre = false
  hdr_in_loop      : lp.inLoop lp.hdr = true
  latch_in_loop    : lp.inLoop lp.latch = true
  pre_jmp_hdr      : ∃ ti inst, blockTermIdx irf lp.pre = some ti ∧
                                irf.insts[ti]? = some inst ∧
                                inst.op = .jmp ∧ inst.a0 = lp.hdr
  latch_jmp_hdr    : ∃ ti inst, blockTermIdx irf lp.latch = some ti ∧
                                irf.insts[ti]? = some inst ∧
                                inst.op = .jmp ∧ inst.a0 = lp.hdr
  loop_hdr_bounds  : ∀ b, lp.inLoop b = true → lp.hdr ≤ b ∧ dom lp.hdr b = true
  single_entry     : ∀ p b, lp.inLoop b = true → b ≠ lp.hdr →
                            hasEdge irf p b = true → lp.inLoop p = true

/-- Loop-invariance predicate mirroring `is_inv(v, lp, d)` in `ir_opt_iv_sr.zed`:
    `vb ≤ lp.pre ∧ vb < lp.hdr ∧ dom vb lp.pre`. -/
def isLoopInvariant (irf : IrFunc) (lp : SrLoop) (dom : DomRel) (v : InstId) : Bool :=
  match irf.vblk v with
  | none => false
  | some vb => decide (vb ≤ lp.pre) && decide (vb < lp.hdr) && dom vb lp.pre

/-- Key lemma: every loop-invariant value is defined strictly outside the loop body. -/
theorem isLoopInvariant_not_in_loop
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop} {v : InstId} {vb : BlockId}
    (hlp : ValidNaturalLoop irf dom lp)
    (hvb : irf.vblk v = some vb)
    (hinv : isLoopInvariant irf lp dom v = true) :
    lp.inLoop vb = false := by
  unfold isLoopInvariant at hinv
  rw [hvb] at hinv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv
  have hlt : vb < lp.hdr := hinv.1.2
  cases h : lp.inLoop vb with
  | false => rfl
  | true =>
    exact absurd hlt (Nat.not_lt.mpr (hlp.loop_hdr_bounds vb h).1)

/-- Key lemma: every loop-invariant value's defining block dominates the loop header. -/
theorem isLoopInvariant_dom_hdr
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop} {v : InstId} {vb : BlockId}
    (hdwf : DomWF dom)
    (hlp : ValidNaturalLoop irf dom lp)
    (hvb : irf.vblk v = some vb)
    (hinv : isLoopInvariant irf lp dom v = true) :
    dom vb lp.hdr = true := by
  unfold isLoopInvariant at hinv
  rw [hvb] at hinv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinv
  exact hdwf.trans vb lp.pre lp.hdr hinv.2 hlp.dom_pre_hdr

/-- Register pressure check mirroring `loop_high_rp`. -/
def loopHighRp (headerPhis liveIns : Nat) : Bool :=
  decide (headerPhis > MAX_HEADER_PHIS) ||
  decide (liveIns > MAX_LIVE_INS) ||
  decide (headerPhis + liveIns > MAX_TOTAL_RP)

/-- If a loop passes `loopHighRp = false` and IV-SR adds at most `MAX_DERIVED_IVS = 2`
    derived PHIs, the transformed header has at most `12` PHIs and `headerPhis + liveIns + added ≤ 16`. -/
theorem rp_budget_after_sr_bounded
    {headerPhis liveIns added : Nat}
    (hrp : loopHighRp headerPhis liveIns = false)
    (hadd : added ≤ MAX_DERIVED_IVS) :
    headerPhis + added ≤ MAX_HEADER_PHIS + MAX_DERIVED_IVS ∧
    headerPhis + liveIns + added ≤ MAX_TOTAL_RP + MAX_DERIVED_IVS := by
  simp [loopHighRp, MAX_HEADER_PHIS, MAX_LIVE_INS, MAX_TOTAL_RP, MAX_DERIVED_IVS] at hrp hadd ⊢
  omega

/-! ============================================================================
    Part 3: Basic IV Recognition, Derived Candidates, Chaining DAG & Unique-Use
    ============================================================================ -/

/-- Basic induction variable recognized by `find_basic_ivs` in `ir_opt_iv_sr.zed`. -/
structure BasicIv where
  bp        : InstId
  init      : InstId
  next      : InstId
  stepV     : InstId
  stepVal   : Int
  stepConst : Bool
  deriving DecidableEq, Repr

/-- Decidable check whether instruction `v` is defined inside loop `lp`. -/
def instInLoop (irf : IrFunc) (lp : SrLoop) (v : InstId) : Bool :=
  match irf.vblk v with
  | some b => lp.inLoop b
  | none   => false

/-- Predicate asserting `v` is a `const_i64` with immediate `3` (`is_c3` in `ir_opt_iv_sr.zed`). -/
def isConst3 (irf : IrFunc) (v : InstId) : Bool :=
  match irf.insts[v]? with
  | some inst => inst.op == .constI64 && inst.imm == 3
  | none      => false

/-- Structural validity of a `BasicIv`, mirroring `find_basic_ivs` lines 173–200. -/
structure ValidBasicIv (irf : IrFunc) (dom : DomRel) (lp : SrLoop) (iv : BasicIv) : Prop where
  bp_in_hdr       : irf.vblk iv.bp = some lp.hdr
  bp_inst         : ∃ inst, irf.insts[iv.bp]? = some inst ∧
                            inst.op = .blockParam ∧ inst.ty = .tyI64 ∧ inst.secret = false
  pre_phi         : ∃ pj, blockTermIdx irf lp.pre = some pj ∧
                          phiSrc irf pj iv.bp = some iv.init
  init_inv        : isLoopInvariant irf lp dom iv.init = true
  latch_phi       : ∃ lj, blockTermIdx irf lp.latch = some lj ∧
                          phiSrc irf lj iv.bp = some iv.next
  next_in_loop    : instInLoop irf lp iv.next = true
  next_inst       : ∃ inst, irf.insts[iv.next]? = some inst ∧
                            inst.op = .add ∧ inst.ty = .tyI64 ∧
                            inst.imm = 0 ∧ inst.secret = false ∧
                            ((inst.a0 = iv.bp ∧ inst.a1 = iv.stepV) ∨
                             (inst.a0 = iv.stepV ∧ inst.a1 = iv.bp))
  step_valid      : ∃ sinst, irf.insts[iv.stepV]? = some sinst ∧
                             sinst.ty = .tyI64 ∧ sinst.secret = false ∧
                             ((iv.stepConst = true ∧ sinst.op = .constI64 ∧
                               sinst.imm = iv.stepVal ∧ iv.stepVal ≠ 0) ∨
                              (iv.stepConst = false ∧ sinst.op ≠ .constI64 ∧
                               isLoopInvariant irf lp dom iv.stepV = true))

/-- Derived IV candidate kinds mirroring `SK = {#mul, #aff, #add_iv, #shl, #ptr_shl}`
    (splitting 1-add and 2-add affine explicitly for exact proof granularity). -/
inductive SrKind where
  | kMul    : SrKind  -- `i * a`
  | kAff1   : SrKind  -- `(i * a) + b`
  | kAff2   : SrKind  -- `((i * a) + b) + c`
  | kAddIv  : SrKind  -- `i + b`
  | kShl    : SrKind  -- `x << 3`
  | kPtrShl : SrKind  -- `b + (x << 3)`
  deriving DecidableEq, Repr

/-- Numeric kind code matching `SK` in `ir_opt_iv_sr.zed`. -/
def SrKind.code : SrKind → Nat
  | .kMul    => 1
  | .kAff1   => 2
  | .kAff2   => 2
  | .kAddIv  => 3
  | .kShl    => 4
  | .kPtrShl => 5

/-- Source operand of a derived IV candidate: either a basic IV or a prior candidate. -/
inductive SrSource where
  | fromBasicIv    (ivIdx : Nat) : SrSource
  | fromParentCand (candIdx : Nat) : SrSource
  deriving DecidableEq, Repr

/-- Derived IV strength-reduction candidate mirroring `SrCand`. -/
structure SrCand where
  kind      : SrKind
  target    : InstId
  fused1    : Option InstId := none
  fused2    : Option InstId := none
  src       : SrSource
  strideVar : InstId := 0
  base1     : InstId := 0
  base2     : InstId := 0
  deriving DecidableEq, Repr

/-- Whether opcode uses operand `a0` (`ir_uses_a0`). -/
def usesA0 : IrOp → Bool
  | .add | .mul | .shl | .load | .store | .brIf | .ret => true
  | _ => false

/-- Whether opcode uses operand `a1` (`ir_uses_a1`). -/
def usesA1 : IrOp → Bool
  | .add | .mul | .shl | .store => true
  | _ => false

/-- Whether opcode uses operand `a2` (`ir_uses_a2`). -/
def usesA2 : IrOp → Bool
  | _ => false

/-- Count how many times SSA value `v` is directly used as an operand or call arg of `inst`. -/
def instUsesCount (inst : IrInst) (v : InstId) : Nat :=
  (if usesA0 inst.op && inst.a0 == v then 1 else 0) +
  (if usesA1 inst.op && inst.a1 == v then 1 else 0) +
  (if usesA2 inst.op && inst.a2 == v then 1 else 0) +
  (if inst.op == .call then inst.callArgs.countP (fun a => a == v) else 0)

/-- Count how many times SSA value `v` appears as a PHI source on `inst`. -/
def instPhiSrcUses (inst : IrInst) (v : InstId) : Nat :=
  if inst.op == .jmp then inst.phiEdges.countP (fun e => e.src == v) else 0

/-- Total PHI source uses of `v` across the entire function `irf`. -/
def phiUsesCount (irf : IrFunc) (v : InstId) : Nat :=
  irf.insts.foldl (fun acc inst => acc + instPhiSrcUses inst v) 0

/-- Unique-use fusion side condition mirroring `find_unique_add` lines 222–254:
    `srcIdx` has zero PHI uses and is used exactly once in the entire function,
    specifically by in-loop instruction `userIdx > srcIdx`. -/
structure UniqueUseInLoop (irf : IrFunc) (lp : SrLoop) (srcIdx userIdx : InstId) : Prop where
  no_phi_uses    : ∀ (u : Nat) (inst : IrInst), irf.insts[u]? = some inst → instPhiSrcUses inst srcIdx = 0
  strict_order   : srcIdx < userIdx
  user_in_loop   : instInLoop irf lp userIdx = true
  unique_user    : ∀ (u : Nat) (inst : IrInst), irf.insts[u]? = some inst →
                     instUsesCount inst srcIdx > 0 →
                     u = userIdx ∧ instUsesCount inst srcIdx = 1

/-- Instructions dropped by `rewrite_loop` for a single candidate `cd` (lines 393–400). -/
def droppedOfCand (cd : SrCand) : List InstId :=
  match cd.kind with
  | .kMul | .kAddIv | .kShl => [cd.target]
  | .kAff1 | .kPtrShl =>
    match cd.fused1 with
    | some x => [cd.target, x]
    | none   => [cd.target]
  | .kAff2 =>
    match cd.fused1, cd.fused2 with
    | some x, some x2 => [cd.target, x, x2]
    | some x, none    => [cd.target, x]
    | none, some x2   => [cd.target, x2]
    | none, none      => [cd.target]

/-- All instructions dropped by `rewrite_loop` for candidate list `cs`. -/
def droppedOfCands (cs : List SrCand) : List InstId :=
  cs.flatMap droppedOfCand

/-- Decidable check whether instruction `v` is dropped (not copied) by `rewrite_loop`. -/
def isDroppedInst (cs : List SrCand) (v : InstId) : Bool :=
  (droppedOfCands cs).any (fun d => d == v)

/-- Predicate asserting `v` is a replaced candidate target (mapped to a new header PHI). -/
def isCandTarget (cs : List SrCand) (v : InstId) : Bool :=
  cs.any (fun cd => cd.target == v)

/-- Predicate asserting `v` is a fused intermediate instruction dropped exclusively because
    its sole consumer is fused into the same candidate. -/
def isFusedIntermediate (cs : List SrCand) (v : InstId) : Bool :=
  cs.any (fun cd =>
    match cd.kind with
    | .kAff1 | .kPtrShl => cd.fused1 == some v
    | .kAff2            => cd.fused1 == some v || cd.fused2 == some v
    | _                 => false)

/-- Validity of a single candidate `cd` at index `c` in candidate list `cs`,
    mirroring every guard in `collect_cands` (lines 260–306). -/
structure ValidCandAt
    (irf : IrFunc) (dom : DomRel) (lp : SrLoop)
    (ivs : List BasicIv) (cs : List SrCand) (c : Nat) (cd : SrCand) : Prop where
  target_in_loop : instInLoop irf lp cd.target = true
  target_header  : ∃ inst, irf.insts[cd.target]? = some inst ∧
                           inst.ty = .tyI64 ∧ inst.imm = 0 ∧ inst.secret = false
  source_valid   : match cd.src with
                   | .fromBasicIv idx => idx < ivs.length
                   | .fromParentCand pc =>
                     pc < c ∧ (cd.kind = .kShl ∨ cd.kind = .kPtrShl)
  kind_spec      : match cd.kind with
    | .kMul =>
      ∃ ivIdx iv inst,
        cd.src = .fromBasicIv ivIdx ∧ ivs[ivIdx]? = some iv ∧
        cd.fused1 = none ∧ cd.fused2 = none ∧
        irf.insts[cd.target]? = some inst ∧ inst.op = .mul ∧
        ((inst.a0 = iv.bp ∧ inst.a1 = cd.strideVar) ∨
         (inst.a0 = cd.strideVar ∧ inst.a1 = iv.bp)) ∧
        isLoopInvariant irf lp dom cd.strideVar = true
    | .kAff1 =>
      ∃ ivIdx iv x mulInst addInst,
        cd.src = .fromBasicIv ivIdx ∧ ivs[ivIdx]? = some iv ∧
        cd.fused1 = some x ∧ cd.fused2 = none ∧
        instInLoop irf lp x = true ∧
        irf.insts[x]? = some mulInst ∧ mulInst.op = .mul ∧
        mulInst.ty = .tyI64 ∧ mulInst.imm = 0 ∧ mulInst.secret = false ∧
        ((mulInst.a0 = iv.bp ∧ mulInst.a1 = cd.strideVar) ∨
         (mulInst.a0 = cd.strideVar ∧ mulInst.a1 = iv.bp)) ∧
        isLoopInvariant irf lp dom cd.strideVar = true ∧
        UniqueUseInLoop irf lp x cd.target ∧
        irf.insts[cd.target]? = some addInst ∧ addInst.op = .add ∧
        ((addInst.a0 = x ∧ addInst.a1 = cd.base1) ∨
         (addInst.a0 = cd.base1 ∧ addInst.a1 = x)) ∧
        isLoopInvariant irf lp dom cd.base1 = true
    | .kAff2 =>
      ∃ ivIdx iv x x2 mulInst add1Inst add2Inst,
        cd.src = .fromBasicIv ivIdx ∧ ivs[ivIdx]? = some iv ∧
        cd.fused1 = some x ∧ cd.fused2 = some x2 ∧
        instInLoop irf lp x = true ∧ instInLoop irf lp x2 = true ∧
        irf.insts[x]? = some mulInst ∧ mulInst.op = .mul ∧
        mulInst.ty = .tyI64 ∧ mulInst.imm = 0 ∧ mulInst.secret = false ∧
        ((mulInst.a0 = iv.bp ∧ mulInst.a1 = cd.strideVar) ∨
         (mulInst.a0 = cd.strideVar ∧ mulInst.a1 = iv.bp)) ∧
        isLoopInvariant irf lp dom cd.strideVar = true ∧
        UniqueUseInLoop irf lp x x2 ∧
        irf.insts[x2]? = some add1Inst ∧ add1Inst.op = .add ∧
        add1Inst.ty = .tyI64 ∧ add1Inst.imm = 0 ∧ add1Inst.secret = false ∧
        ((add1Inst.a0 = x ∧ add1Inst.a1 = cd.base1) ∨
         (add1Inst.a0 = cd.base1 ∧ add1Inst.a1 = x)) ∧
        isLoopInvariant irf lp dom cd.base1 = true ∧
        UniqueUseInLoop irf lp x2 cd.target ∧
        irf.insts[cd.target]? = some add2Inst ∧ add2Inst.op = .add ∧
        ((add2Inst.a0 = x2 ∧ add2Inst.a1 = cd.base2) ∨
         (add2Inst.a0 = cd.base2 ∧ add2Inst.a1 = x2)) ∧
        isLoopInvariant irf lp dom cd.base2 = true
    | .kAddIv =>
      ∃ ivIdx iv inst binst,
        cd.src = .fromBasicIv ivIdx ∧ ivs[ivIdx]? = some iv ∧
        cd.fused1 = none ∧ cd.fused2 = none ∧
        cd.target ≠ iv.next ∧
        irf.insts[cd.target]? = some inst ∧ inst.op = .add ∧
        ((inst.a0 = iv.bp ∧ inst.a1 = cd.base1) ∨
         (inst.a0 = cd.base1 ∧ inst.a1 = iv.bp)) ∧
        isLoopInvariant irf lp dom cd.base1 = true ∧
        irf.insts[cd.base1]? = some binst ∧ binst.op ≠ .constI64
    | .kShl =>
      ∃ srcVar inst,
        cd.fused1 = none ∧ cd.fused2 = none ∧
        (match cd.src with
         | .fromBasicIv ivIdx => ∃ iv, ivs[ivIdx]? = some iv ∧ srcVar = iv.bp
         | .fromParentCand pc => ∃ pcd, cs[pc]? = some pcd ∧ srcVar = pcd.target) ∧
        irf.insts[cd.target]? = some inst ∧ inst.op = .shl ∧
        inst.a0 = srcVar ∧ inst.a1 = cd.strideVar ∧
        isConst3 irf cd.strideVar = true
    | .kPtrShl =>
      ∃ srcVar x shlInst addInst,
        cd.fused1 = some x ∧ cd.fused2 = none ∧
        (match cd.src with
         | .fromBasicIv ivIdx => ∃ iv, ivs[ivIdx]? = some iv ∧ srcVar = iv.bp
         | .fromParentCand pc => ∃ pcd, cs[pc]? = some pcd ∧ srcVar = pcd.target) ∧
        instInLoop irf lp x = true ∧
        irf.insts[x]? = some shlInst ∧ shlInst.op = .shl ∧
        shlInst.ty = .tyI64 ∧ shlInst.imm = 0 ∧ shlInst.secret = false ∧
        shlInst.a0 = srcVar ∧ shlInst.a1 = cd.strideVar ∧
        isConst3 irf cd.strideVar = true ∧
        UniqueUseInLoop irf lp x cd.target ∧
        irf.insts[cd.target]? = some addInst ∧ addInst.op = .add ∧
        ((addInst.a0 = x ∧ addInst.a1 = cd.base1) ∨
         (addInst.a0 = cd.base1 ∧ addInst.a1 = x)) ∧
        isLoopInvariant irf lp dom cd.base1 = true

/-- Full validity of a candidate list `cs` produced by `collect_cands`. -/
structure ValidCandList
    (irf : IrFunc) (dom : DomRel) (lp : SrLoop)
    (ivs : List BasicIv) (cs : List SrCand) : Prop where
  len_le_max : cs.length ≤ MAX_DERIVED_IVS
  distinct_targets : ∀ (c1 c2 : Nat) (cd1 cd2 : SrCand),
    cs[c1]? = some cd1 → cs[c2]? = some cd2 → cd1.target = cd2.target → c1 = c2
  all_valid : ∀ (c : Nat) (cd : SrCand), cs[c]? = some cd → ValidCandAt irf dom lp ivs cs c cd

/-- Every valid candidate list respects the DAG acyclicity condition `pc < c`. -/
theorem validCandList_acyclic
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop}
    {ivs : List BasicIv} {cs : List SrCand}
    (hcs : ValidCandList irf dom lp ivs cs)
    {c pc : Nat} {cd : SrCand}
    (hcd : cs[c]? = some cd)
    (hsrc : cd.src = .fromParentCand pc) :
    pc < c := by
  have hv := (hcs.all_valid c cd hcd).source_valid
  rw [hsrc] at hv
  exact hv.1

/-! ============================================================================
    Part 4: Operational Semantics of Original vs. Strength-Reduced Loops & Pass
    ============================================================================ -/

/-- SSA value environment mapping instruction IDs to 64-bit machine words. -/
abbrev ValEnv := InstId → W64

/-- Flat byte-addressable 64-bit memory state mapping 64-bit addresses to 64-bit words. -/
abbrev MemState := W64 → W64

/-- Initial value of a basic IV upon entering the loop header from the preheader. -/
def evalIvInit (invEnv : ValEnv) (iv : BasicIv) : W64 :=
  invEnv iv.init

/-- Per-iteration step of a basic IV (`const_i64` immediate or loop-invariant value). -/
def evalIvStep (invEnv : ValEnv) (iv : BasicIv) : W64 :=
  if iv.stepConst then w64OfInt iv.stepVal else invEnv iv.stepV

/-- Preheader computation for a single candidate `cd`, given already-computed
    `(init, stride)` pairs `acc` for prior candidates `0 .. c-1`.
    Mirrors `emit_pre` (lines 312–355 of `ir_opt_iv_sr.zed`) verbatim, including
    the unit-step specialization `iv.stepConst && iv.stepVal == 1`. -/
def emitPreOne (invEnv : ValEnv) (ivs : List BasicIv) (acc : List (W64 × W64)) (cd : SrCand) :
    W64 × W64 :=
  match cd.kind with
  | .kMul =>
    match cd.src with
    | .fromBasicIv idx =>
      match ivs[idx]? with
      | some iv =>
        let ii := evalIvInit invEnv iv
        let sv := invEnv cd.strideVar
        let stv := if iv.stepConst && iv.stepVal == 1 then sv else sv * evalIvStep invEnv iv
        (ii * sv, stv)
      | none => (0#64, 0#64)
    | .fromParentCand _ => (0#64, 0#64)
  | .kAff1 =>
    match cd.src with
    | .fromBasicIv idx =>
      match ivs[idx]? with
      | some iv =>
        let ii := evalIvInit invEnv iv
        let sv := invEnv cd.strideVar
        let stv := if iv.stepConst && iv.stepVal == 1 then sv else sv * evalIvStep invEnv iv
        (ii * sv + invEnv cd.base1, stv)
      | none => (0#64, 0#64)
    | .fromParentCand _ => (0#64, 0#64)
  | .kAff2 =>
    match cd.src with
    | .fromBasicIv idx =>
      match ivs[idx]? with
      | some iv =>
        let ii := evalIvInit invEnv iv
        let sv := invEnv cd.strideVar
        let stv := if iv.stepConst && iv.stepVal == 1 then sv else sv * evalIvStep invEnv iv
        ((ii * sv + invEnv cd.base1) + invEnv cd.base2, stv)
      | none => (0#64, 0#64)
    | .fromParentCand _ => (0#64, 0#64)
  | .kAddIv =>
    match cd.src with
    | .fromBasicIv idx =>
      match ivs[idx]? with
      | some iv => (evalIvInit invEnv iv + invEnv cd.base1, evalIvStep invEnv iv)
      | none => (0#64, 0#64)
    | .fromParentCand _ => (0#64, 0#64)
  | .kShl =>
    let (xi, xs) :=
      match cd.src with
      | .fromBasicIv idx =>
        match ivs[idx]? with
        | some iv => (evalIvInit invEnv iv, evalIvStep invEnv iv)
        | none => (0#64, 0#64)
      | .fromParentCand pc => acc[pc]?.getD (0#64, 0#64)
    (shl3 xi, shl3 xs)
  | .kPtrShl =>
    let (xi, xs) :=
      match cd.src with
      | .fromBasicIv idx =>
        match ivs[idx]? with
        | some iv => (evalIvInit invEnv iv, evalIvStep invEnv iv)
        | none => (0#64, 0#64)
      | .fromParentCand pc => acc[pc]?.getD (0#64, 0#64)
    (invEnv cd.base1 + shl3 xi, shl3 xs)

/-- Sequential preheader table builder mirroring the `emit_pre` loop in `ir_opt_iv_sr.zed`. -/
def emitPreLoop (invEnv : ValEnv) (ivs : List BasicIv) :
    List SrCand → List (W64 × W64) → List (W64 × W64)
  | [], acc => acc
  | cd :: rest, acc =>
    let pair := emitPreOne invEnv ivs acc cd
    emitPreLoop invEnv ivs rest (acc ++ [pair])

/-- Full preheader `(init, stride)` table for candidate list `cs`. -/
def emitPreTable (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) : List (W64 × W64) :=
  emitPreLoop invEnv ivs cs []

/-- Preheader initial PHI vector `ci` (`emit_pre` output 2). -/
def emitPreInits (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) : List W64 :=
  (emitPreTable invEnv ivs cs).map Prod.fst

/-- Preheader stride/increment vector `cs_v` (`emit_pre` output 3). -/
def emitPreStrides (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) : List W64 :=
  (emitPreTable invEnv ivs cs).map Prod.snd

/-- Evaluate one candidate's original expression in the original loop body given
    current basic IV values `ivVals` and already-evaluated prior candidate values `acc`. -/
def evalOrigCandOne (invEnv : ValEnv) (ivVals : List W64) (acc : List W64) (cd : SrCand) : W64 :=
  match cd.kind with
  | .kMul =>
    match cd.src with
    | .fromBasicIv idx => ivVals[idx]?.getD 0#64 * invEnv cd.strideVar
    | .fromParentCand _ => 0#64
  | .kAff1 =>
    match cd.src with
    | .fromBasicIv idx => ivVals[idx]?.getD 0#64 * invEnv cd.strideVar + invEnv cd.base1
    | .fromParentCand _ => 0#64
  | .kAff2 =>
    match cd.src with
    | .fromBasicIv idx =>
      (ivVals[idx]?.getD 0#64 * invEnv cd.strideVar + invEnv cd.base1) + invEnv cd.base2
    | .fromParentCand _ => 0#64
  | .kAddIv =>
    match cd.src with
    | .fromBasicIv idx => ivVals[idx]?.getD 0#64 + invEnv cd.base1
    | .fromParentCand _ => 0#64
  | .kShl =>
    let x :=
      match cd.src with
      | .fromBasicIv idx => ivVals[idx]?.getD 0#64
      | .fromParentCand pc => acc[pc]?.getD 0#64
    shl3 x
  | .kPtrShl =>
    let x :=
      match cd.src with
      | .fromBasicIv idx => ivVals[idx]?.getD 0#64
      | .fromParentCand pc => acc[pc]?.getD 0#64
    invEnv cd.base1 + shl3 x

/-- Sequentially evaluate all original candidate expressions in program order. -/
def evalOrigCandsLoop (invEnv : ValEnv) (ivVals : List W64) :
    List SrCand → List W64 → List W64
  | [], acc => acc
  | cd :: rest, acc =>
    let v := evalOrigCandOne invEnv ivVals acc cd
    evalOrigCandsLoop invEnv ivVals rest (acc ++ [v])

/-- Vector of original candidate values at the current iteration. -/
def evalOrigCands (invEnv : ValEnv) (ivVals : List W64) (cs : List SrCand) : List W64 :=
  evalOrigCandsLoop invEnv ivVals cs []

/-- Memory operation inside a loop body that uses either a loop-invariant address or
    a derived IV candidate `c` as its address/value. -/
inductive LoopBodyEffect where
  | nop : LoopBodyEffect
  | storeCandVal (addrCand : Nat) (valConst : W64) : LoopBodyEffect
  | storeCandAdd (addrCand : Nat) (delta : W64) : LoopBodyEffect
  deriving DecidableEq, Repr

/-- Apply a loop-body memory effect given the resolved candidate values `candVals`. -/
def applyBodyEffect (eff : LoopBodyEffect) (candVals : List W64) (mem : MemState) : MemState :=
  match eff with
  | .nop => mem
  | .storeCandVal addrCand v =>
    let addr := candVals[addrCand]?.getD 0#64
    fun a => if a == addr then v else mem a
  | .storeCandAdd addrCand d =>
    let addr := candVals[addrCand]?.getD 0#64
    let cur := mem addr
    fun a => if a == addr then cur + d else mem a

/-- Runtime state of the original (untransformed) loop at header entry of iteration `iter`. -/
structure OrigLoopState where
  iter   : Nat
  ivVals : List W64
  invEnv : ValEnv
  mem    : MemState

/-- Runtime state of the strength-reduced loop at header entry of iteration `iter`. -/
structure SrLoopState where
  iter       : Nat
  ivVals     : List W64
  phiVals    : List W64
  strideVals : List W64
  invEnv     : ValEnv
  mem        : MemState

/-- Initial state of the original loop upon entering the header from the preheader (`iter = 0`). -/
def initOrigLoopState (invEnv : ValEnv) (ivs : List BasicIv) (mem0 : MemState) : OrigLoopState :=
  { iter   := 0
    ivVals := ivs.map (evalIvInit invEnv)
    invEnv := invEnv
    mem    := mem0 }

/-- Initial state of the strength-reduced loop after executing `emit_pre` (`iter = 0`). -/
def initSrLoopState (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand)
    (mem0 : MemState) : SrLoopState :=
  { iter       := 0
    ivVals     := ivs.map (evalIvInit invEnv)
    phiVals    := emitPreInits invEnv ivs cs
    strideVals := emitPreStrides invEnv ivs cs
    invEnv     := invEnv
    mem        := mem0 }

/-- One iteration of the original loop: evaluate derived expressions, apply body effect,
    and advance basic IVs along the latch backedge (`iv_next = iv + step`). -/
def stepOrigLoop (ivs : List BasicIv) (cs : List SrCand) (eff : LoopBodyEffect)
    (st : OrigLoopState) : OrigLoopState :=
  let candVals := evalOrigCands st.invEnv st.ivVals cs
  let mem' := applyBodyEffect eff candVals st.mem
  let ivSteps := ivs.map (evalIvStep st.invEnv)
  let ivVals' := List.zipWith (· + ·) st.ivVals ivSteps
  { iter := st.iter + 1, ivVals := ivVals', invEnv := st.invEnv, mem := mem' }

/-- One iteration of the strength-reduced loop: read derived PHI values directly (no multiply/shift!),
    apply body effect, and advance both basic IVs and derived PHIs (`phi_next = phi + stride`). -/
def stepSrLoop (ivs : List BasicIv) (eff : LoopBodyEffect)
    (st : SrLoopState) : SrLoopState :=
  let mem' := applyBodyEffect eff st.phiVals st.mem
  let ivSteps := ivs.map (evalIvStep st.invEnv)
  let ivVals' := List.zipWith (· + ·) st.ivVals ivSteps
  let phiVals' := List.zipWith (· + ·) st.phiVals st.strideVals
  { iter := st.iter + 1
    ivVals := ivVals'
    phiVals := phiVals'
    strideVals := st.strideVals
    invEnv := st.invEnv
    mem := mem' }

/-- Execute `k` iterations of the original loop. -/
def execOrigLoop (ivs : List BasicIv) (cs : List SrCand) (eff : LoopBodyEffect) :
    Nat → OrigLoopState → OrigLoopState
  | 0, st => st
  | k + 1, st => execOrigLoop ivs cs eff k (stepOrigLoop ivs cs eff st)

/-- Execute `k` iterations of the strength-reduced loop. -/
def execSrLoop (ivs : List BasicIv) (eff : LoopBodyEffect) :
    Nat → SrLoopState → SrLoopState
  | 0, st => st
  | k + 1, st => execSrLoop ivs eff k (stepSrLoop ivs eff st)

/-! ### Pass-Level Statistics, `@cryptosafe` Gate, Fail-Closed `ir_validate` & Workspace Aggregation -/

/-- Summary statistics record mirroring `IvSrStats` (lines 26–32 of `ir_opt_iv_sr.zed`). -/
structure IvSrStats where
  mulsReduced          : Nat := 0
  addrsReduced         : Nat := 0
  shiftsReduced        : Nat := 0
  loopsTransformed     : Nat := 0
  fnsSkippedCryptosafe : Nat := 0
  deriving DecidableEq, Repr

/-- Zeroed `IvSrStats` mirroring `iv_sr_stats_zero`. -/
def ivSrStatsZero : IvSrStats := {}

/-- Additive monoid combine for `IvSrStats`. -/
def IvSrStats.add (s1 s2 : IvSrStats) : IvSrStats :=
  { mulsReduced          := s1.mulsReduced + s2.mulsReduced
    addrsReduced         := s1.addrsReduced + s2.addrsReduced
    shiftsReduced        := s1.shiftsReduced + s2.shiftsReduced
    loopsTransformed     := s1.loopsTransformed + s2.loopsTransformed
    fnsSkippedCryptosafe := s1.fnsSkippedCryptosafe + s2.fnsSkippedCryptosafe }

/-- Count statistics contributed by a single candidate list `cs` on one transformed loop,
    mirroring lines 464–474 of `ir_opt_iv_sr.zed`. -/
def statsForCands (cs : List SrCand) : IvSrStats :=
  cs.foldl (fun st cd =>
    let k := cd.kind.code
    { mulsReduced          := st.mulsReduced + if k ≤ 2 then 1 else 0
      addrsReduced         := st.addrsReduced + if k == 2 || k == 3 || k == 5 then 1 else 0
      shiftsReduced        := st.shiftsReduced + if k ≥ 4 then 1 else 0
      loopsTransformed     := st.loopsTransformed
      fnsSkippedCryptosafe := st.fnsSkippedCryptosafe })
    { loopsTransformed := 1 }

/-- Outcome of applying IV-SR to a single function with fail-closed validation,
    mirroring `optimize_iv_sr_fn` (lines 446–481). -/
structure FnPassInput where
  irf          : IrFunc
  headerPhis   : Nat
  liveIns      : Nat
  cands        : List SrCand
  rewriteFn    : IrFunc → IrFunc
  validateFn   : IrFunc → Bool

/-- Fail-closed single-function IV-SR pass mirroring `optimize_iv_sr_fn`. -/
def optimizeIvSrFn (inp : FnPassInput) : IrFunc × IvSrStats :=
  if inp.irf.cryptosafe || inp.irf.blocks.length < 2 || inp.irf.insts.isEmpty then
    (inp.irf, { fnsSkippedCryptosafe := if inp.irf.cryptosafe then 1 else 0 })
  else if loopHighRp inp.headerPhis inp.liveIns || inp.cands.isEmpty then
    (inp.irf, ivSrStatsZero)
  else
    let nxt := inp.rewriteFn inp.irf
    if inp.validateFn nxt then
      (nxt, statsForCands inp.cands)
    else
      (inp.irf, ivSrStatsZero)

/-- Fail-closed workspace IV-SR pass mirroring `optimize_iv_sr_workspace` (lines 484–499). -/
def optimizeIvSrWorkspace : List FnPassInput → List IrFunc × IvSrStats
  | [] => ([], ivSrStatsZero)
  | inp :: rest =>
    let (f1, s1) := optimizeIvSrFn inp
    let (fs, sRest) := optimizeIvSrWorkspace rest
    (f1 :: fs, s1.add sRest)

/-! ============================================================================
    Part 5: Soundness, Lockstep Bisimulation, Preservation, Progress & Master
    ============================================================================ -/

/-- Lightweight prefix-DAG well-formedness extracted from `ValidCandList`:
    every candidate references either a valid basic IV or a strictly earlier candidate `pc < c`. -/
def CandDagWf (ivs : List BasicIv) (cs : List SrCand) : Prop :=
  ∀ (c : Nat) (cd : SrCand), cs[c]? = some cd →
    match cd.src with
    | .fromBasicIv idx => idx < ivs.length
    | .fromParentCand pc => pc < c ∧ (cd.kind = .kShl ∨ cd.kind = .kPtrShl)

theorem validCandList_implies_candDagWf
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop}
    {ivs : List BasicIv} {cs : List SrCand}
    (hcs : ValidCandList irf dom lp ivs cs) :
    CandDagWf ivs cs := by
  intro c cd hcd
  exact (hcs.all_valid c cd hcd).source_valid

/-- Length invariant for `emitPreLoop`. -/
theorem emitPreLoop_length (invEnv : ValEnv) (ivs : List BasicIv)
    (cs : List SrCand) (acc : List (W64 × W64)) :
    (emitPreLoop invEnv ivs cs acc).length = acc.length + cs.length := by
  induction cs generalizing acc with
  | nil => simp [emitPreLoop]
  | cons cd rest ih =>
    simp only [emitPreLoop, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Length invariant for `emitPreTable`. -/
theorem emitPreTable_length (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) :
    (emitPreTable invEnv ivs cs).length = cs.length := by
  unfold emitPreTable
  rw [emitPreLoop_length]
  simp

/-- Length invariant for `emitPreInits`. -/
theorem emitPreInits_length (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) :
    (emitPreInits invEnv ivs cs).length = cs.length := by
  unfold emitPreInits
  rw [List.length_map, emitPreTable_length]

/-- Length invariant for `emitPreStrides`. -/
theorem emitPreStrides_length (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) :
    (emitPreStrides invEnv ivs cs).length = cs.length := by
  unfold emitPreStrides
  rw [List.length_map, emitPreTable_length]

/-- Length invariant for `evalOrigCandsLoop`. -/
theorem evalOrigCandsLoop_length (invEnv : ValEnv) (ivVals : List W64)
    (cs : List SrCand) (acc : List W64) :
    (evalOrigCandsLoop invEnv ivVals cs acc).length = acc.length + cs.length := by
  induction cs generalizing acc with
  | nil => simp [evalOrigCandsLoop]
  | cons cd rest ih =>
    simp only [evalOrigCandsLoop, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Length invariant for `evalOrigCands`. -/
theorem evalOrigCands_length (invEnv : ValEnv) (ivVals : List W64) (cs : List SrCand) :
    (evalOrigCands invEnv ivVals cs).length = cs.length := by
  unfold evalOrigCands
  rw [evalOrigCandsLoop_length]
  simp

/-- Helper: unit-step specialization in `emitPreOne` (`iv.stepConst && iv.stepVal == 1`)
    produces the exact same stride as `sv * evalIvStep invEnv iv`. -/
theorem unit_step_stride_eq (invEnv : ValEnv) (iv : BasicIv) (sv : W64) :
    (if iv.stepConst && iv.stepVal == 1 then sv else sv * evalIvStep invEnv iv) =
      sv * evalIvStep invEnv iv := by
  cases hsc : iv.stepConst with
  | false => simp
  | true =>
    by_cases h1 : iv.stepVal == 1
    · have hv : iv.stepVal = 1 := beq_iff_eq.mp h1
      simp only [evalIvStep, hsc, hv, beq_self_eq_true, Bool.and_true, ↓reduceIte]
      have h1w : w64OfInt 1 = 1#64 := rfl
      rw [h1w, w64_mul_one]
    · simp [h1]

/-- Core single-candidate algebraic soundness: for any candidate `cd` whose source
    (basic IV or prior chained candidate `pc < accPre.length`) matches its `iterVal`
    progression at iteration `k`, `evalOrigCandOne` equals `iterVal pair.1 pair.2 k`. -/
theorem evalOrigCandOne_eq_iterVal
    (invEnv : ValEnv) (ivs : List BasicIv) (ivVals : List W64) (k : Nat)
    (hiv : ∀ (idx : Nat) (iv : BasicIv), ivs[idx]? = some iv →
      ivVals[idx]? = some (iterVal (evalIvInit invEnv iv) (evalIvStep invEnv iv) k))
    (accPre : List (W64 × W64)) (accOrig : List W64)
    (hacc : ∀ (i : Nat) (p : W64 × W64), accPre[i]? = some p →
      accOrig[i]? = some (iterVal p.1 p.2 k))
    (cd : SrCand)
    (hsrc_wf : match cd.src with
               | .fromBasicIv idx => idx < ivs.length
               | .fromParentCand pc => pc < accPre.length ∧ (cd.kind = .kShl ∨ cd.kind = .kPtrShl)) :
    let pair := emitPreOne invEnv ivs accPre cd
    evalOrigCandOne invEnv ivVals accOrig cd = iterVal pair.1 pair.2 k := by
  dsimp only
  cases hkind : cd.kind <;> cases hsrc : cd.src with
  | fromBasicIv idx =>
    rw [hsrc] at hsrc_wf
    have ⟨iv, hiv_get⟩ : ∃ iv, ivs[idx]? = some iv :=
      ⟨ivs[idx]'hsrc_wf, List.getElem?_eq_getElem hsrc_wf⟩
    have hiv_val := hiv idx iv hiv_get
    simp only [emitPreOne, evalOrigCandOne, hkind, hsrc, hiv_get, hiv_val, Option.getD_some]
    first
    | (rw [unit_step_stride_eq]; exact sr_mul_equiv _ _ _ k)
    | (rw [unit_step_stride_eq]; exact sr_aff1_equiv _ _ _ _ k)
    | (rw [unit_step_stride_eq]; exact sr_aff2_equiv _ _ _ _ _ k)
    | exact sr_add_iv_equiv _ _ _ k
    | exact sr_shl3_equiv _ _ k
    | exact sr_ptr_shl3_equiv _ _ _ k
  | fromParentCand pc =>
    rw [hsrc, hkind] at hsrc_wf
    rcases hsrc_wf with ⟨hpc_lt, hkind_ok⟩
    first
    | (rcases hkind_ok with h | h <;> (cases h; done))
    | (
        have ⟨p, hp_get⟩ : ∃ p, accPre[pc]? = some p :=
          ⟨accPre[pc]'hpc_lt, List.getElem?_eq_getElem hpc_lt⟩
        have horig_get := hacc pc p hp_get
        simp only [emitPreOne, evalOrigCandOne, hkind, hsrc, hp_get, horig_get, Option.getD_some]
        first
        | exact sr_shl3_equiv p.1 p.2 k
        | exact sr_ptr_shl3_equiv (invEnv cd.base1) p.1 p.2 k
      )

/-- Inductive loop-level correspondence between `evalOrigCandsLoop` and `emitPreLoop`:
    every entry in `evalOrigCandsLoop` equals `iterVal p.1 p.2 k` of the corresponding
    preheader `(init, stride)` pair in `emitPreLoop`. -/
theorem evalOrigCandsLoop_eq_map_emitPreLoop
    (invEnv : ValEnv) (ivs : List BasicIv) (ivVals : List W64) (k : Nat)
    (hiv : ∀ (idx : Nat) (iv : BasicIv), ivs[idx]? = some iv →
      ivVals[idx]? = some (iterVal (evalIvInit invEnv iv) (evalIvStep invEnv iv) k))
    (rest : List SrCand) (accPre : List (W64 × W64)) (accOrig : List W64)
    (hacc_eq : accOrig = accPre.map (fun p => iterVal p.1 p.2 k))
    (hrest_wf : ∀ (j : Nat) (cd : SrCand), rest[j]? = some cd →
      match cd.src with
      | .fromBasicIv idx => idx < ivs.length
      | .fromParentCand pc =>
        pc < accPre.length + j ∧ (cd.kind = .kShl ∨ cd.kind = .kPtrShl)) :
    evalOrigCandsLoop invEnv ivVals rest accOrig =
      (emitPreLoop invEnv ivs rest accPre).map (fun p => iterVal p.1 p.2 k) := by
  induction rest generalizing accPre accOrig with
  | nil =>
    simp [evalOrigCandsLoop, emitPreLoop, hacc_eq]
  | cons cd tail ih =>
    simp only [evalOrigCandsLoop, emitPreLoop]
    have hcd_wf : match cd.src with
        | .fromBasicIv idx => idx < ivs.length
        | .fromParentCand pc => pc < accPre.length ∧ (cd.kind = .kShl ∨ cd.kind = .kPtrShl) := by
      have h0 := hrest_wf 0 cd rfl
      simpa using h0
    have hacc_get : ∀ (i : Nat) (p : W64 × W64), accPre[i]? = some p →
        accOrig[i]? = some (iterVal p.1 p.2 k) := by
      intro i p hp
      rw [hacc_eq, List.getElem?_map, hp]
      rfl
    have hone : evalOrigCandOne invEnv ivVals accOrig cd =
        iterVal (emitPreOne invEnv ivs accPre cd).1 (emitPreOne invEnv ivs accPre cd).2 k :=
      evalOrigCandOne_eq_iterVal invEnv ivs ivVals k hiv accPre accOrig hacc_get cd hcd_wf
    apply ih (accPre ++ [emitPreOne invEnv ivs accPre cd])
             (accOrig ++ [evalOrigCandOne invEnv ivVals accOrig cd])
    · rw [hone, hacc_eq, List.map_append, List.map_cons, List.map_nil]
    · intro j cd' hcd'
      have hj := hrest_wf (j + 1) cd' hcd'
      cases hsrc : cd'.src with
      | fromBasicIv idx =>
        rw [hsrc] at hj
        exact hj
      | fromParentCand pc =>
        rw [hsrc] at hj
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨by omega, hj.2⟩

/-- Closed-form theorem: for any DAG-valid candidate list `cs`, evaluating all original
    candidate expressions at iteration `k` produces the exact `iterVal` vector of `emitPreTable`. -/
theorem evalOrigCands_eq_map_emitPreTable
    (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) (k : Nat)
    (hdag : CandDagWf ivs cs) :
    evalOrigCands invEnv
      (ivs.map (fun iv => iterVal (evalIvInit invEnv iv) (evalIvStep invEnv iv) k)) cs =
      (emitPreTable invEnv ivs cs).map (fun p => iterVal p.1 p.2 k) := by
  unfold evalOrigCands emitPreTable
  apply evalOrigCandsLoop_eq_map_emitPreLoop invEnv ivs _ k
  · intro idx iv hiv
    rw [List.getElem?_map, hiv]
    rfl
  · rfl
  · intro j cd hcd
    have h := hdag j cd hcd
    simpa using h

/-- Helper: advancing `List.zipWith (· + ·)` on `iterVal ... k` and `step` gives `iterVal ... (k + 1)`. -/
theorem zipWith_add_iterVal_map {α : Type} (xs : List α)
    (fInit fStep : α → W64) (k : Nat) :
    List.zipWith (· + ·) (xs.map (fun x => iterVal (fInit x) (fStep x) k)) (xs.map fStep) =
      xs.map (fun x => iterVal (fInit x) (fStep x) (k + 1)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih, iterVal_succ]

/-! ### Lockstep Bisimulation Invariant (`SrSimInv`), Preservation & Progress -/

/-- Exact lockstep bisimulation relation between an original loop state `orig` and a
    strength-reduced loop state `sr` at iteration `k`. -/
structure SrSimInv
    (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) (k : Nat)
    (orig : OrigLoopState) (sr : SrLoopState) : Prop where
  iter_orig_eq  : orig.iter = k
  iter_sr_eq    : sr.iter = k
  invEnv_orig   : orig.invEnv = invEnv
  invEnv_sr     : sr.invEnv = invEnv
  ivVals_orig   : orig.ivVals = ivs.map (fun iv => iterVal (evalIvInit invEnv iv) (evalIvStep invEnv iv) k)
  ivVals_sr     : sr.ivVals = orig.ivVals
  strideVals_sr : sr.strideVals = emitPreStrides invEnv ivs cs
  phiVals_sr    : sr.phiVals = (emitPreTable invEnv ivs cs).map (fun p => iterVal p.1 p.2 k)
  mem_eq        : sr.mem = orig.mem

/-- Base case: `initOrigLoopState` and `initSrLoopState` establish `SrSimInv` at `k = 0`. -/
theorem srSimInv_init (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand) (mem0 : MemState) :
    SrSimInv invEnv ivs cs 0
      (initOrigLoopState invEnv ivs mem0)
      (initSrLoopState invEnv ivs cs mem0) := by
  refine
    { iter_orig_eq  := rfl
      iter_sr_eq    := rfl
      invEnv_orig   := rfl
      invEnv_sr     := rfl
      ivVals_orig   := by simp [initOrigLoopState]
      ivVals_sr     := rfl
      strideVals_sr := rfl
      phiVals_sr    := by
        simp only [initSrLoopState, emitPreInits]
        apply List.map_congr_left
        intro p _
        simp
      mem_eq        := rfl }

/-- Consequence of `SrSimInv`: at every iteration `k`, the strength-reduced PHI vector
    `sr.phiVals` is bit-for-bit identical to `evalOrigCands` of the original loop! -/
theorem srSimInv_phiVals_eq_evalOrigCands
    {invEnv : ValEnv} {ivs : List BasicIv} {cs : List SrCand} {k : Nat}
    {orig : OrigLoopState} {sr : SrLoopState}
    (hdag : CandDagWf ivs cs)
    (hsim : SrSimInv invEnv ivs cs k orig sr) :
    sr.phiVals = evalOrigCands orig.invEnv orig.ivVals cs := by
  rw [hsim.phiVals_sr, hsim.invEnv_orig, hsim.ivVals_orig]
  exact (evalOrigCands_eq_map_emitPreTable invEnv ivs cs k hdag).symm

/-- Inductive preservation step: one iteration of `stepOrigLoop` and `stepSrLoop`
    preserves `SrSimInv` from `k` to `k + 1`, including exact memory-state equality! -/
theorem srSimInv_step
    {invEnv : ValEnv} {ivs : List BasicIv} {cs : List SrCand} {k : Nat}
    {orig : OrigLoopState} {sr : SrLoopState}
    (eff : LoopBodyEffect)
    (hdag : CandDagWf ivs cs)
    (hsim : SrSimInv invEnv ivs cs k orig sr) :
    SrSimInv invEnv ivs cs (k + 1)
      (stepOrigLoop ivs cs eff orig)
      (stepSrLoop ivs eff sr) := by
  have hphi := srSimInv_phiVals_eq_evalOrigCands hdag hsim
  have hiv_step :
      List.zipWith (· + ·) orig.ivVals (ivs.map (evalIvStep orig.invEnv)) =
        ivs.map (fun iv => iterVal (evalIvInit invEnv iv) (evalIvStep invEnv iv) (k + 1)) := by
    rw [hsim.ivVals_orig, hsim.invEnv_orig]
    exact zipWith_add_iterVal_map ivs (evalIvInit invEnv) (evalIvStep invEnv) k
  have hphi_step :
      List.zipWith (· + ·) sr.phiVals sr.strideVals =
        (emitPreTable invEnv ivs cs).map (fun p => iterVal p.1 p.2 (k + 1)) := by
    rw [hsim.phiVals_sr, hsim.strideVals_sr]
    unfold emitPreStrides
    exact zipWith_add_iterVal_map (emitPreTable invEnv ivs cs) Prod.fst Prod.snd k
  refine
    { iter_orig_eq  := by simp [stepOrigLoop, hsim.iter_orig_eq]
      iter_sr_eq    := by simp [stepSrLoop, hsim.iter_sr_eq]
      invEnv_orig   := hsim.invEnv_orig
      invEnv_sr     := hsim.invEnv_sr
      ivVals_orig   := hiv_step
      ivVals_sr     := by
        simp only [stepSrLoop, stepOrigLoop, hsim.ivVals_sr, hsim.invEnv_sr, hsim.invEnv_orig]
      strideVals_sr := hsim.strideVals_sr
      phiVals_sr    := hphi_step
      mem_eq        := by
        simp only [stepSrLoop, stepOrigLoop, hphi, hsim.mem_eq] }

/-- Multi-iteration lockstep preservation: executing `k` iterations from any related states
    preserves `SrSimInv` from `m` to `m + k`. -/
theorem srSimInv_exec_add
    {invEnv : ValEnv} {ivs : List BasicIv} {cs : List SrCand}
    (eff : LoopBodyEffect)
    (hdag : CandDagWf ivs cs)
    (k : Nat) :
    ∀ {m : Nat} {orig : OrigLoopState} {sr : SrLoopState},
      SrSimInv invEnv ivs cs m orig sr →
      SrSimInv invEnv ivs cs (m + k)
        (execOrigLoop ivs cs eff k orig)
        (execSrLoop ivs eff k sr) := by
  induction k with
  | zero =>
    intro m orig sr hsim
    simpa [execOrigLoop, execSrLoop] using hsim
  | succ k ih =>
    intro m orig sr hsim
    simp only [execOrigLoop, execSrLoop]
    have hstep := srSimInv_step eff hdag hsim
    have hres := ih hstep
    have heq : m + 1 + k = m + (k + 1) := by omega
    rw [heq] at hres
    exact hres

/-- End-to-end multi-iteration lockstep equivalence theorem:
    after `k` iterations from initial states, original and strength-reduced loops have
    identical iteration counters, identical basic IVs, identical derived IV values
    (`sr.phiVals = evalOrigCands`), and identical memory states (`sr.mem = orig.mem`)! -/
theorem sr_multi_iter_equiv
    (invEnv : ValEnv) (ivs : List BasicIv) (cs : List SrCand)
    (eff : LoopBodyEffect) (mem0 : MemState) (k : Nat)
    (hdag : CandDagWf ivs cs) :
    let origK := execOrigLoop ivs cs eff k (initOrigLoopState invEnv ivs mem0)
    let srK   := execSrLoop ivs eff k (initSrLoopState invEnv ivs cs mem0)
    origK.iter = k ∧
    srK.iter = k ∧
    srK.ivVals = origK.ivVals ∧
    srK.phiVals = evalOrigCands origK.invEnv origK.ivVals cs ∧
    srK.mem = origK.mem := by
  have hsim0 := srSimInv_init invEnv ivs cs mem0
  have hsimK := srSimInv_exec_add eff hdag k hsim0
  simp only [Nat.zero_add] at hsimK
  exact ⟨hsimK.iter_orig_eq, hsimK.iter_sr_eq, hsimK.ivVals_sr,
         srSimInv_phiVals_eq_evalOrigCands hdag hsimK, hsimK.mem_eq⟩

/-- Progress theorem: every well-formed strength-reduced loop state steps cleanly without
    getting stuck, preserving basic-IV, PHI, and stride vector lengths and advancing `iter`. -/
theorem sr_loop_progress
    (ivs : List BasicIv) (cs : List SrCand) (eff : LoopBodyEffect) (st : SrLoopState)
    (hiv_len : st.ivVals.length = ivs.length)
    (hphi_len : st.phiVals.length = cs.length)
    (hstr_len : st.strideVals.length = cs.length) :
    let st' := stepSrLoop ivs eff st
    st'.iter = st.iter + 1 ∧
    st'.ivVals.length = ivs.length ∧
    st'.phiVals.length = cs.length ∧
    st'.strideVals.length = cs.length := by
  refine ⟨rfl, ?_, ?_, hstr_len⟩
  · simp [stepSrLoop, hiv_len]
  · simp [stepSrLoop, hphi_len, hstr_len]

/-! ### Dead-Code Fusion Drop Safety, Secret-Taint & `@cryptosafe` Preservation -/

/-- Helper: membership in `droppedOfCands` via witness candidate. -/
theorem mem_droppedOfCands_of_mem {cs : List SrCand} {cd : SrCand} {v : InstId}
    (hcd : cd ∈ cs) (hv : v ∈ droppedOfCand cd) :
    isDroppedInst cs v = true := by
  unfold isDroppedInst droppedOfCands
  rw [List.any_eq_true]
  exact ⟨v, List.mem_flatMap.mpr ⟨cd, hcd, hv⟩, beq_self_eq_true v⟩

/-- Dead-code fusion drop soundness: for every fused intermediate `x` (`fused1` of `kAff1`,
    `kAff2`, `kPtrShl`, or `fused2` of `kAff2`) in a `ValidCandList`:
    (1) `x` has zero PHI uses anywhere in `irf`, and
    (2) every instruction `u` in `irf` that uses `x` is itself dropped (`isDroppedInst cs u = true`),
    so dropping `x` cannot leave any dangling SSA reference in the rewritten function! -/
theorem dropped_fused_never_escapes
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop}
    {ivs : List BasicIv} {cs : List SrCand}
    (hcs : ValidCandList irf dom lp ivs cs)
    {c : Nat} {cd : SrCand} (hcd_get : cs[c]? = some cd)
    {x : InstId}
    (hfused : (cd.kind = .kAff1 ∧ cd.fused1 = some x) ∨
              (cd.kind = .kPtrShl ∧ cd.fused1 = some x) ∨
              (cd.kind = .kAff2 ∧ (cd.fused1 = some x ∨ cd.fused2 = some x))) :
    (∀ (u : Nat) (inst : IrInst), irf.insts[u]? = some inst → instPhiSrcUses inst x = 0) ∧
    (∀ (u : Nat) (inst : IrInst), irf.insts[u]? = some inst →
      instUsesCount inst x > 0 → isDroppedInst cs u = true) := by
  have hv := (hcs.all_valid c cd hcd_get).kind_spec
  have hcd_mem : cd ∈ cs := List.mem_of_getElem? hcd_get
  rcases hfused with ⟨hk, hf1⟩ | ⟨hk, hf1⟩ | ⟨hk, hf12⟩
  · rw [hk] at hv
    rcases hv with ⟨_, _, x0, _, _, _, _, hf1', _, _, _, _, _, _, _, _, _, huniq, _⟩
    have hxeq : x0 = x := Option.some.inj (hf1'.symm.trans hf1)
    subst hxeq
    refine ⟨huniq.no_phi_uses, ?_⟩
    intro u inst hinst huse
    have hu := (huniq.unique_user u inst hinst huse).1
    subst hu
    apply mem_droppedOfCands_of_mem hcd_mem
    simp [droppedOfCand, hk, hf1]
  · rw [hk] at hv
    rcases hv with ⟨_, x0, _, _, hf1', _, _, _, _, _, _, _, _, _, _, _, huniq, _⟩
    have hxeq : x0 = x := Option.some.inj (hf1'.symm.trans hf1)
    subst hxeq
    refine ⟨huniq.no_phi_uses, ?_⟩
    intro u inst hinst huse
    have hu := (huniq.unique_user u inst hinst huse).1
    subst hu
    apply mem_droppedOfCands_of_mem hcd_mem
    simp [droppedOfCand, hk, hf1]
  · rw [hk] at hv
    rcases hv with ⟨_, _, x0, x20, _, _, _, _, _, hf1', hf2', _, _, _, _, _, _, _, _, _, huniq1,
                    _, _, _, _, _, _, _, huniq2, _⟩
    rcases hf12 with hf1 | hf2
    · have hxeq : x0 = x := Option.some.inj (hf1'.symm.trans hf1)
      subst hxeq
      refine ⟨huniq1.no_phi_uses, ?_⟩
      intro u inst hinst huse
      have hu := (huniq1.unique_user u inst hinst huse).1
      subst hu
      apply mem_droppedOfCands_of_mem hcd_mem
      simp [droppedOfCand, hk, hf1', hf2']
    · have hxeq : x20 = x := Option.some.inj (hf2'.symm.trans hf2)
      subst hxeq
      refine ⟨huniq2.no_phi_uses, ?_⟩
      intro u inst hinst huse
      have hu := (huniq2.unique_user u inst hinst huse).1
      subst hu
      apply mem_droppedOfCands_of_mem hcd_mem
      simp [droppedOfCand, hk, hf1', hf2']

/-- Secret-taint exclusion: every candidate target in a `ValidCandList` has `secret = false`. -/
theorem validCandList_targets_nonsecret
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop}
    {ivs : List BasicIv} {cs : List SrCand}
    (hcs : ValidCandList irf dom lp ivs cs)
    {c : Nat} {cd : SrCand} (hcd : cs[c]? = some cd) :
    ∃ inst, irf.insts[cd.target]? = some inst ∧ inst.secret = false := by
  rcases (hcs.all_valid c cd hcd).target_header with ⟨inst, hget, _, _, hsec⟩
  exact ⟨inst, hget, hsec⟩

/-- `@cryptosafe` preservation: `optimizeIvSrFn` returns any `@cryptosafe` function
    byte-for-byte unchanged and records `fnsSkippedCryptosafe = 1`. -/
theorem optimizeIvSrFn_cryptosafe_unchanged (inp : FnPassInput)
    (hcs : inp.irf.cryptosafe = true) :
    optimizeIvSrFn inp = (inp.irf, { fnsSkippedCryptosafe := 1 }) := by
  simp [optimizeIvSrFn, hcs]

/-- High register-pressure skip: `optimizeIvSrFn` leaves high-RP loops unchanged. -/
theorem optimizeIvSrFn_high_rp_unchanged (inp : FnPassInput)
    (hnc : inp.irf.cryptosafe = false)
    (hrp : loopHighRp inp.headerPhis inp.liveIns = true) :
    optimizeIvSrFn inp = (inp.irf, ivSrStatsZero) := by
  unfold optimizeIvSrFn
  by_cases hshort : inp.irf.blocks.length < 2 || inp.irf.insts.isEmpty
  · simp [hnc, hshort, ivSrStatsZero]
  · simp [hnc, hshort, hrp]

/-- Fail-closed `ir_validate` gate: if `validateFn (rewriteFn irf) = false`,
    `optimizeIvSrFn` discards the rewrite and returns `(inp.irf, ivSrStatsZero)`. -/
theorem optimizeIvSrFn_fail_closed (inp : FnPassInput)
    (hnc : inp.irf.cryptosafe = false)
    (hval : inp.validateFn (inp.rewriteFn inp.irf) = false) :
    optimizeIvSrFn inp = (inp.irf, ivSrStatsZero) := by
  unfold optimizeIvSrFn
  by_cases hshort : inp.irf.blocks.length < 2 || inp.irf.insts.isEmpty
  · simp [hnc, hshort, ivSrStatsZero]
  · by_cases hskip : loopHighRp inp.headerPhis inp.liveIns || inp.cands.isEmpty
    · simp [hnc, hshort, hskip]
    · simp [hnc, hshort, hskip, hval]

/-- Whenever `optimizeIvSrFn` returns a transformed function (`loopsTransformed > 0`),
    it is guaranteed that `cryptosafe = false`, `loopHighRp = false`, `cands ≠ []`,
    and `validateFn` succeeded! -/
theorem optimizeIvSrFn_transformed_implies_guards
    (inp : FnPassInput)
    (htr : (optimizeIvSrFn inp).2.loopsTransformed > 0) :
    inp.irf.cryptosafe = false ∧
    loopHighRp inp.headerPhis inp.liveIns = false ∧
    inp.cands.isEmpty = false ∧
    inp.validateFn (inp.rewriteFn inp.irf) = true := by
  unfold optimizeIvSrFn at htr
  cases hcs : inp.irf.cryptosafe with
  | true => simp [hcs] at htr
  | false =>
    simp only [hcs, Bool.false_or] at htr
    cases hshort : (inp.irf.blocks.length < 2 || inp.irf.insts.isEmpty) with
    | true => simp [hshort] at htr
    | false =>
      simp only [hshort, Bool.false_eq_true, ↓reduceIte] at htr
      cases hrp : loopHighRp inp.headerPhis inp.liveIns with
      | true => simp [hrp, ivSrStatsZero] at htr
      | false =>
        cases hempty : inp.cands.isEmpty with
        | true => simp [hrp, hempty, ivSrStatsZero] at htr
        | false =>
          cases hval : inp.validateFn (inp.rewriteFn inp.irf) with
          | false => simp [hrp, hempty, hval, ivSrStatsZero] at htr
          | true => exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Workspace Aggregation & Stats Accounting Soundness -/

theorem optimizeIvSrWorkspace_length (inps : List FnPassInput) :
    (optimizeIvSrWorkspace inps).1.length = inps.length := by
  induction inps with
  | nil => rfl
  | cons inp rest ih =>
    simp [optimizeIvSrWorkspace, ih]

theorem statsForCands_loopsTransformed (cs : List SrCand) :
    (statsForCands cs).loopsTransformed = 1 := by
  unfold statsForCands
  suffices ∀ (xs : List SrCand) (init : IvSrStats),
      (xs.foldl (fun st cd =>
        let k := cd.kind.code
        { mulsReduced          := st.mulsReduced + if k ≤ 2 then 1 else 0
          addrsReduced         := st.addrsReduced + if k == 2 || k == 3 || k == 5 then 1 else 0
          shiftsReduced        := st.shiftsReduced + if k ≥ 4 then 1 else 0
          loopsTransformed     := st.loopsTransformed
          fnsSkippedCryptosafe := st.fnsSkippedCryptosafe }) init).loopsTransformed =
      init.loopsTransformed by
    exact this cs { loopsTransformed := 1 }
  intro xs
  induction xs with
  | nil => intro init; rfl
  | cons cd rest ih =>
    intro init
    exact ih _

theorem optimizeIvSrWorkspace_append (xs ys : List FnPassInput) :
    (optimizeIvSrWorkspace (xs ++ ys)).2 =
      (optimizeIvSrWorkspace xs).2.add (optimizeIvSrWorkspace ys).2 := by
  induction xs with
  | nil =>
    simp only [List.nil_append, optimizeIvSrWorkspace, ivSrStatsZero, IvSrStats.add, Nat.zero_add]
  | cons inp rest ih =>
    simp only [List.cons_append, optimizeIvSrWorkspace]
    rw [ih]
    cases optimizeIvSrFn inp with
    | mk f1 s1 =>
      cases optimizeIvSrWorkspace rest with
      | mk fr sr =>
        cases optimizeIvSrWorkspace ys with
        | mk fy sy =>
          cases s1; cases sr; cases sy
          simp [IvSrStats.add, Nat.add_assoc]

/-! ### Master Soundness Theorem -/

/-- Master Soundness Theorem for Low-ZIR Induction-Variable Strength Reduction (`ir_opt_iv_sr.zed`):
    Given a valid natural loop, valid basic IVs, and a valid derived candidate list `cs`:
    (1) Lockstep multi-iteration bisimulation: at every iteration `k`, original and strength-reduced
        loops produce identical basic IVs, identical derived IV values (`phiVals = evalOrigCands`),
        and identical memory states (`sr.mem = orig.mem`);
    (2) Dead-code safety: no fused intermediate dropped by `rewrite_loop` has any PHI use or
        escaping instruction use;
    (3) Signed 64-bit no-overflow exactness: whenever a derived progression's endpoints `v0` and
        `v0 + N * Δ` lie in `InI64Range`, every iteration `0 ≤ k ≤ N` agrees identically with exact
        mathematical integer arithmetic `iterInt v0 Δ k`;
    (4) Pointer/byte-offset bounds & alignment: for any aligned memory region `reg` and bounded
        element index progression, the strength-reduced `ptr_shl` PHI computes the exact byte
        address `reg.base + 8 * (idx0 + k * step)`, stays in bounds, and preserves 8-byte alignment;
    (5) Register-pressure budget: if `loopHighRp = false`, adding `cs.length ≤ 2` PHIs stays
        within `MAX_HEADER_PHIS + 2 = 12` header PHIs. -/
theorem iv_strength_reduction_stride_sound
    {irf : IrFunc} {dom : DomRel} {lp : SrLoop}
    {ivs : List BasicIv} {cs : List SrCand}
    (hcs : ValidCandList irf dom lp ivs cs)
    (invEnv : ValEnv) (eff : LoopBodyEffect) (mem0 : MemState) (k : Nat) :
    let origK := execOrigLoop ivs cs eff k (initOrigLoopState invEnv ivs mem0)
    let srK   := execSrLoop ivs eff k (initSrLoopState invEnv ivs cs mem0)
    (srK.ivVals = origK.ivVals ∧
     srK.phiVals = evalOrigCands origK.invEnv origK.ivVals cs ∧
     srK.mem = origK.mem) ∧
    (∀ (c : Nat) (cd : SrCand), cs[c]? = some cd →
      ∀ (x : InstId),
        ((cd.kind = .kAff1 ∧ cd.fused1 = some x) ∨
         (cd.kind = .kPtrShl ∧ cd.fused1 = some x) ∨
         (cd.kind = .kAff2 ∧ (cd.fused1 = some x ∨ cd.fused2 = some x))) →
        (∀ (u : Nat) (inst : IrInst), irf.insts[u]? = some inst → instPhiSrcUses inst x = 0) ∧
        (∀ (u : Nat) (inst : IrInst), irf.insts[u]? = some inst →
          instUsesCount inst x > 0 → isDroppedInst cs u = true)) ∧
    (∀ (v0 delta : Int) (N : Nat),
      k ≤ N → InI64Range v0 → InI64Range (iterInt v0 delta N) →
      (iterVal (w64OfInt v0) (w64OfInt delta) k).toInt = iterInt v0 delta k) ∧
    (∀ (reg : MemRegion) (idx0 step N : Nat),
      k ≤ N → 8 * (idx0 + N * step) + 8 ≤ reg.byteLen →
      let ptrPhi := iterVal (w64OfNat reg.base + shl3 (w64OfNat idx0)) (shl3 (w64OfNat step)) k
      ptrPhi.toNat = reg.base + 8 * (idx0 + k * step) ∧
      InBoundsWord8 reg ptrPhi ∧
      Aligned8 ptrPhi) ∧
    (∀ (headerPhis liveIns : Nat),
      loopHighRp headerPhis liveIns = false →
      headerPhis + cs.length ≤ MAX_HEADER_PHIS + MAX_DERIVED_IVS) := by
  have hdag := validCandList_implies_candDagWf hcs
  have hbisim := sr_multi_iter_equiv invEnv ivs cs eff mem0 k hdag
  refine ⟨⟨hbisim.2.2.1, hbisim.2.2.2.1, hbisim.2.2.2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro c cd hcd x hfused
    exact dropped_fused_never_escapes hcs hcd hfused
  · intro v0 delta N hk h0 hN
    exact iterVal_toInt_eq_iterInt hk h0 hN
  · intro reg idx0 step N hk hbound
    exact ptr_shl3_inbounds_and_aligned reg idx0 step N k hk hbound
  · intro headerPhis liveIns hrp
    exact (rp_budget_after_sr_bounded hrp hcs.len_le_max).1

/-! ============================================================================
    Part 6: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Loop-invariance of stride `a` is strictly necessary.
    If `a` varies across iterations (`a k = k + 1`), replacing `i_k * a_k` with
    the preheader-hoisted progression `iterVal (i0 * a 0) (a 0 * s) k` fails at `k = 1`. -/
theorem neg_ctrl_non_invariant_stride_breaks_sr :
    ¬ (∀ (i0 s : W64) (a : Nat → W64) (k : Nat),
        iterVal i0 s k * a k = iterVal (i0 * a 0) (a 0 * s) k) := by
  intro h
  have h1 := h 0#64 1#64 (fun k => w64OfNat (k + 1)) 1
  have hne : iterVal 0#64 1#64 1 * w64OfNat 2 ≠ iterVal (0#64 * w64OfNat 1) (w64OfNat 1 * 1#64) 1 := by
    decide
  exact hne h1

/-- Negative Control 2: Loop-invariance of base/offset `b` is strictly necessary for `#aff`.
    If `b` varies across iterations (`b k = k`), hoisting `b 0` into the preheader fails at `k = 1`. -/
theorem neg_ctrl_non_invariant_base_breaks_aff :
    ¬ (∀ (i0 s a : W64) (b : Nat → W64) (k : Nat),
        iterVal i0 s k * a + b k = iterVal (i0 * a + b 0) (a * s) k) := by
  intro h
  have h1 := h 0#64 1#64 4#64 (fun k => w64OfNat k) 1
  have hne : iterVal 0#64 1#64 1 * 4#64 + w64OfNat 1 ≠
             iterVal (0#64 * 4#64 + w64OfNat 0) (4#64 * 1#64) 1 := by
    decide
  exact hne h1

/-- Concrete counterexample function where fused intermediate `x = i * a` (inst 3)
    has a second external use in `ret x` (inst 5) in addition to `t = x + b` (inst 4). -/
def nonUniqueUseFunc : IrFunc :=
  { cryptosafe := false
    blocks := [{ startIdx := 0, len := 2 }, { startIdx := 2, len := 4 }]
    insts :=
      [ { op := .constI64, imm := 8 }                      -- 0: stride a
      , { op := .constI64, imm := 16 }                     -- 1: base b
      , { op := .blockParam }                              -- 2: basic IV i
      , { op := .mul, a0 := 2, a1 := 0 }                   -- 3: x = i * a
      , { op := .add, a0 := 3, a1 := 1 }                   -- 4: t = x + b
      , { op := .ret, a0 := 3 }                            -- 5: SECOND use of x!
      ]
    vblk := fun i => if i < 2 then some 0 else if i < 6 then some 1 else none }

def nonUniqueUseLoop : SrLoop :=
  { hdr := 1, pre := 0, latch := 1, inLoop := fun b => b == 1 }

/-- Negative Control 3: `find_unique_add` (`UniqueUseInLoop`) is strictly necessary.
    When `x = i * a` (inst 3) is also used by `ret x` (inst 5), `UniqueUseInLoop` fails,
    and dropping `[4, 3]` would leave surviving instruction 5 with a dangling reference to 3. -/
theorem neg_ctrl_non_unique_use_breaks_drop :
    ¬ UniqueUseInLoop nonUniqueUseFunc nonUniqueUseLoop 3 4 := by
  intro huniq
  have h5 : nonUniqueUseFunc.insts[5]? = some { op := .ret, a0 := 3 } := rfl
  have huse : instUsesCount { op := .ret, a0 := 3 } 3 > 0 := by decide
  have heq := (huniq.unique_user 5 { op := .ret, a0 := 3 } h5 huse).1
  omega

/-- Negative Control 4: `is_c3` (`imm == 3`) is strictly necessary for `#shl` / `#ptr_shl`.
    Shifting by `2` yields `* 4`, not `* 8`, breaking 8-byte word stride equivalence. -/
theorem neg_ctrl_wrong_shift_amount_breaks_ptr_shl :
    ¬ (∀ (x : W64) (sh : Nat), x <<< sh = x * PTR_STRIDE_8) := by
  intro h
  have h2 := h 1#64 2
  have hne : (1#64 : W64) <<< 2 ≠ 1#64 * PTR_STRIDE_8 := by decide
  exact hne h2

/-- Negative Control 5: Without `InI64Range` endpoint bounds, 64-bit two's-complement
    arithmetic wraps and diverges from exact mathematical integer `iterInt`. -/
theorem neg_ctrl_signed_overflow_diverges_from_exact_int :
    ¬ (∀ (v0 delta : Int) (k : Nat),
        (iterVal (w64OfInt v0) (w64OfInt delta) k).toInt = iterInt v0 delta k) := by
  intro h
  have h1 := h (2 ^ 62) (2 ^ 62) 1
  have hne : (iterVal (w64OfInt (2 ^ 62)) (w64OfInt (2 ^ 62)) 1).toInt ≠
             iterInt (2 ^ 62) (2 ^ 62) 1 := by
    decide
  exact hne h1

/-- Negative Control 6: Without `noAddrWrap` / `InU64Range` bounds, unsigned 64-bit
    pointer arithmetic wraps around `2^64` and diverges from exact byte address `base + 8 * idx`. -/
theorem neg_ctrl_unsigned_ptr_wrap_breaks_inbounds :
    ¬ (∀ (base idx0 step k : Nat),
        (iterVal (w64OfNat base + shl3 (w64OfNat idx0)) (shl3 (w64OfNat step)) k).toNat =
          base + 8 * (idx0 + k * step)) := by
  intro h
  have h1 := h (U64_MOD - 8) 0 1 1
  have hne :
      (iterVal (w64OfNat (U64_MOD - 8) + shl3 (w64OfNat 0)) (shl3 (w64OfNat 1)) 1).toNat ≠
        (U64_MOD - 8) + 8 * (0 + 1 * 1) := by
    decide
  exact hne h1

/-- Checked (trapping) signed 64-bit multiply: returns `none` on overflow, modeling `imm ≠ 0`. -/
def checkedMulI64 (x y : Int) : Option Int :=
  let p := x * y
  if I64_MIN ≤ p && p ≤ I64_MAX then some p else none

/-- Executing a 0-trip loop with a checked multiply in the body never traps (`some ()`). -/
def execZeroTripOrigChecked (_init _stride : Int) : Option Unit := some ()

/-- Hoisting a checked multiply `init * stride` into the preheader traps on overflow
    even when the loop executes 0 iterations! -/
def execZeroTripHoistedChecked (init stride : Int) : Option Unit :=
  match checkedMulI64 init stride with
  | some _ => some ()
  | none   => none

/-- Negative Control 7: The `imm == 0` (non-trapping wrapping arithmetic) guard is strictly
    necessary. Hoisting checked/trapping `init * stride` into the preheader introduces a
    spurious trap on a 0-trip loop! -/
theorem neg_ctrl_checked_trap_hoisting_unsound_zero_trip :
    ¬ (∀ (init stride : Int),
        execZeroTripHoistedChecked init stride = execZeroTripOrigChecked init stride) := by
  intro h
  have h1 := h (2 ^ 62) 4
  have hne : execZeroTripHoistedChecked (2 ^ 62) 4 ≠ execZeroTripOrigChecked (2 ^ 62) 4 := by
    decide
  exact hne h1

/-- Negative Control 8: DAG acyclicity (`pc < c`) is strictly necessary for chained candidates.
    A self-referential candidate (`fromParentCand 0` at index `0`) violates `CandDagWf`. -/
theorem neg_ctrl_cyclic_cand_chain_unsound :
    let selfCycle : SrCand := { kind := .kShl, target := 10, src := .fromParentCand 0, strideVar := 1 }
    ¬ CandDagWf [] [selfCycle] := by
  intro selfCycle hdag
  have h0 := hdag 0 selfCycle rfl
  simp only [selfCycle] at h0
  omega

/-- Negative Control 9: The register-pressure guard `loopHighRp` (`headerPhis ≤ 10`) is strictly
    necessary to stay within the `12`-PHI post-IV-SR budget when adding `MAX_DERIVED_IVS = 2` PHIs. -/
theorem neg_ctrl_high_rp_exceeds_budget :
    ¬ (∀ (headerPhis : Nat),
        headerPhis + MAX_DERIVED_IVS ≤ MAX_HEADER_PHIS + MAX_DERIVED_IVS) ∧
    loopHighRp 11 0 = true := by
  refine ⟨?_, by decide⟩
  intro h
  have h11 := h 11
  simp only [MAX_HEADER_PHIS, MAX_DERIVED_IVS] at h11
  omega

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Shared test invariant environment:
    - inst 0: `init = 0`
    - inst 1: `step = 1` (const)
    - inst 2: `rowStride = 4`
    - inst 3: `col = 2`
    - inst 4: `base = 0x1000` (4096, 8-byte aligned)
    - inst 5: `off2 = 5`
    - inst 6: `step2 = 2` (const) -/
def demoInvEnv : ValEnv
  | 0 => 0#64
  | 1 => 1#64
  | 2 => 4#64
  | 3 => 2#64
  | 4 => 4096#64
  | 5 => 5#64
  | 6 => 2#64
  | _ => 0#64

def demoZeroMem : MemState := fun _ => 0#64

def demoUnitIv : BasicIv :=
  { bp := 10, init := 0, next := 11, stepV := 1, stepVal := 1, stepConst := true }

def demoStep2Iv : BasicIv :=
  { bp := 20, init := 0, next := 21, stepV := 6, stepVal := 2, stepConst := true }

/-- Witness 1 (2D Matrix Chained `kAff1` + `kPtrShl`):
    - `c0`: `i * 4 + 2` (`kAff1` with unit-step specialization `step = 1` -> `init = 2, stride = 4`)
    - `c1`: `0x1000 + (c0 << 3)` (`kPtrShl` chaining off `fromParentCand 0` -> `init = 4112, stride = 32`)
    Verifies `emitPreTable`, `CandDagWf`, and 4-iteration lockstep memory equality! -/
def demoChainedCands : List SrCand :=
  [ { kind := .kAff1,   target := 13, fused1 := some 12, src := .fromBasicIv 0, strideVar := 2, base1 := 3 }
  , { kind := .kPtrShl, target := 15, fused1 := some 14, src := .fromParentCand 0, strideVar := 99, base1 := 4 }
  ]

theorem witness_chained_2d_emitPreTable :
    emitPreTable demoInvEnv [demoUnitIv] demoChainedCands =
      [(2#64, 4#64), (4112#64, 32#64)] := by
  decide

theorem witness_chained_2d_4iters_exact :
    let orig4 := execOrigLoop [demoUnitIv] demoChainedCands (.storeCandVal 1 77#64) 4
                   (initOrigLoopState demoInvEnv [demoUnitIv] demoZeroMem)
    let sr4   := execSrLoop [demoUnitIv] (.storeCandVal 1 77#64) 4
                   (initSrLoopState demoInvEnv [demoUnitIv] demoChainedCands demoZeroMem)
    sr4.phiVals = [18#64, 4240#64] ∧
    sr4.phiVals = evalOrigCands orig4.invEnv orig4.ivVals demoChainedCands ∧
    sr4.mem 4112#64 = 77#64 ∧
    sr4.mem 4144#64 = 77#64 ∧
    sr4.mem 4176#64 = 77#64 ∧
    sr4.mem 4208#64 = 77#64 ∧
    sr4.mem 4112#64 = orig4.mem 4112#64 ∧
    sr4.mem 4208#64 = orig4.mem 4208#64 := by
  decide

/-- Witness 2 (2-Add Affine `kAff2` with non-unit step `step = 2`):
    `((i * 4) + 2) + 5` with `i_k = 2*k` -> `init = 7, stride = 8`. -/
def demoAff2Cands : List SrCand :=
  [ { kind := .kAff2, target := 24, fused1 := some 22, fused2 := some 23,
      src := .fromBasicIv 0, strideVar := 2, base1 := 3, base2 := 5 }
  ]

theorem witness_aff2_nonunit_step_exact :
    emitPreTable demoInvEnv [demoStep2Iv] demoAff2Cands = [(7#64, 8#64)] ∧
    (execSrLoop [demoStep2Iv] .nop 5
      (initSrLoopState demoInvEnv [demoStep2Iv] demoAff2Cands demoZeroMem)).phiVals = [47#64] := by
  decide

/-- Witness 3 (1D `kAddIv` + `kShl` chained):
    - `c0`: `i + 2` (`kAddIv`, `step = 2` -> `init = 2, stride = 2`)
    - `c1`: `c0 << 3` (`kShl` chaining off `c0` -> `init = 16, stride = 16`) -/
def demoAddShlCands : List SrCand :=
  [ { kind := .kAddIv, target := 30, src := .fromBasicIv 0, base1 := 3 }
  , { kind := .kShl,   target := 31, src := .fromParentCand 0, strideVar := 99 }
  ]

theorem witness_add_iv_chained_shl_exact :
    emitPreTable demoInvEnv [demoStep2Iv] demoAddShlCands = [(2#64, 2#64), (16#64, 16#64)] ∧
    (execSrLoop [demoStep2Iv] .nop 3
      (initSrLoopState demoInvEnv [demoStep2Iv] demoAddShlCands demoZeroMem)).phiVals =
        [8#64, 64#64] := by
  decide

/-- Witness 4 (`IvSrStats` accounting & pass-level `@cryptosafe` / high-RP / `ir_validate` gates). -/
def demoDummyFunc (cs : Bool) : IrFunc :=
  { cryptosafe := cs
    blocks := [{ startIdx := 0, len := 1 }, { startIdx := 1, len := 1 }]
    insts := [{ op := .jmp, a0 := 1 }, { op := .ret, a0 := 0 }]
    vblk := fun i => if i == 0 then some 0 else if i == 1 then some 1 else none }

theorem witness_pass_gates_and_stats :
    let inpCrypto : FnPassInput :=
      { irf := demoDummyFunc true, headerPhis := 2, liveIns := 2,
        cands := demoChainedCands, rewriteFn := id, validateFn := fun _ => true }
    let inpHighRp : FnPassInput :=
      { irf := demoDummyFunc false, headerPhis := 11, liveIns := 2,
        cands := demoChainedCands, rewriteFn := id, validateFn := fun _ => true }
    let inpBadVal : FnPassInput :=
      { irf := demoDummyFunc false, headerPhis := 2, liveIns := 2,
        cands := demoChainedCands, rewriteFn := id, validateFn := fun _ => false }
    let inpGood : FnPassInput :=
      { irf := demoDummyFunc false, headerPhis := 2, liveIns := 2,
        cands := demoChainedCands, rewriteFn := id, validateFn := fun _ => true }
    (optimizeIvSrFn inpCrypto).2 = { fnsSkippedCryptosafe := 1 } ∧
    (optimizeIvSrFn inpHighRp).2 = ivSrStatsZero ∧
    (optimizeIvSrFn inpBadVal).2 = ivSrStatsZero ∧
    (optimizeIvSrFn inpGood).2 =
      { mulsReduced := 1, addrsReduced := 2, shiftsReduced := 1,
        loopsTransformed := 1, fnsSkippedCryptosafe := 0 } ∧
    (optimizeIvSrWorkspace [inpCrypto, inpHighRp, inpBadVal, inpGood]).2 =
      { mulsReduced := 1, addrsReduced := 2, shiftsReduced := 1,
        loopsTransformed := 1, fnsSkippedCryptosafe := 1 } := by
  decide

end ZedVerify.IvStrengthReductionStrideSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.shl3_eq_mul_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.shl3_eq_mul_8

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.ptr_shl3_inbounds_and_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.ptr_shl3_inbounds_and_aligned

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.iterVal_toInt_eq_iterInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.iterVal_toInt_eq_iterInt

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.evalOrigCands_eq_map_emitPreTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.evalOrigCands_eq_map_emitPreTable

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.srSimInv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.srSimInv_step

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.sr_multi_iter_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.sr_multi_iter_equiv

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.sr_loop_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.sr_loop_progress

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.dropped_fused_never_escapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.dropped_fused_never_escapes

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.optimizeIvSrFn_transformed_implies_guards' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.optimizeIvSrFn_transformed_implies_guards

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.iv_strength_reduction_stride_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.iv_strength_reduction_stride_sound

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_non_invariant_stride_breaks_sr' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_non_invariant_stride_breaks_sr

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_non_unique_use_breaks_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_non_unique_use_breaks_drop

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_signed_overflow_diverges_from_exact_int' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_signed_overflow_diverges_from_exact_int

/-- info: 'ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_checked_trap_hoisting_unsound_zero_trip' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReductionStrideSound.neg_ctrl_checked_trap_hoisting_unsound_zero_trip
