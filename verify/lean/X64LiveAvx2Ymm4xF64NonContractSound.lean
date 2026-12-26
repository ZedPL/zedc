/-!
# Soundness of Live 256-bit AVX2 `ymm` 4×`f64` Non-Contracting Loop Vectorization

Zero-trust, self-contained Lean 4.36 formalization of the live 256-bit AVX2 `ymm` 4×`f64`
loop vectorizer, non-contracting (`-ffp-contract=off`) VEX encoder/stream verifier, runtime
alias-overlap guard, `n % 4` scalar cleanup tail, `vzeroupper` ABI barrier, and `@cryptosafe`
fail-closed gates in:
- `zed/backend/x64_full/x64_avx2_noncontract_vec.zed`
- `zed/backend/x64_full/x64_avx2_nc_verify.zed`
- `zed/backend/x64_full/x64_avx2_f64_loop_vec.zed`
- `zed/backend/x64_full/x64_avx2_f64_loop_vec_helpers.zed`
- `zed/backend/x64_full/simd_avx2.zed`

## Main Results
1. **Non-Aliasing Proof Obligations** (`aliasGuardPassesBytes_iff_noForwardIntraVecAlias`,
   `vecAxpyStep_eq_4_scalar`, `vecScaleStep_eq_4_scalar`, `vecMap3Step_eq_4_scalar`):
   The runtime guard `¬(0 < outByte - srcByte ∧ outByte - srcByte < 32)` (`em_alias` /
   `alias_guard`) is sufficient and necessary for 4-wide simultaneous load/store vectorization
   to be memory-identical to sequential scalar execution, including in-place (`out = src`)
   and backward-overlap (`out < src`) cases.
2. **Strict Non-Contracting IEEE-754 Bit-Exactness** (`guardedAvx2Axpy_eq_scalar`,
   `guardedAvx2Scale_eq_scalar`, `guardedAvx2Map3_eq_scalar`, `strictAvx2Dot_eq_scalar`):
   Parametric over ANY `FloatArith` (without assuming associativity of `fadd` or equality of
   `fma` and `fadd ∘ fmul`), strict mode (`vmulpd` + `vaddpd`, plus `STRICT_DOT_LO/HI`
   left-to-right reduction) is bit-exact with the scalar loop for all `n : Nat`.
3. **Exact `n % 4` Scalar Tail Handling**: Proved for all `n : Nat` (including `n = 0`,
   `n < 4`, `n % 4 ≠ 0`) via `4 * (n / 4) + n % 4 = n`, plus a concrete negative control
   showing omitting the tail fails on `n = 5`.
4. **`vzeroupper` ABI Barrier & Zero-FMA Stream Verification**
   (`verifyAvx2NcStream_strict_no_fma`, `verifyNcLoop_dirty_requires_vzeroupper`,
   `emitKernel_strict_verified`): Every accepted stream leaves YMM upper halves clean
   (`ymmDirty = false`) at every `ret` and contains zero FMA3 opcodes (`150..159`,
   `166..175`, `182..191`) when `allowApprox = false`.
5. **Fail-Closed `@cryptosafe`, Secret-Taint, Feature, & FMA Gates** plus concrete negative
   counterexamples for every precondition (forward-overlap aliasing, dual-operand aliasing,
   FMA contraction divergence, missing scalar tail, dirty YMM across `ret`, `@cryptosafe`
   rejection).
-/

namespace X64LiveAvx2Ymm4xF64NonContractSound

/-! ### 1. Parametric IEEE-754 `f64` Arithmetic & Concrete Memory Model -/

/-- Parametric IEEE-754 `f64` arithmetic model.
    Crucially, we do NOT assume `fadd` is associative or commutative, nor that
    `fma a b c = fadd (fmul a b) c`. Any theorem proved universally over `FloatArith`
    therefore holds bit-for-bit for full IEEE-754 `binary64` (including NaNs, signed
    zeros, subnormals, infinities, and all rounding modes). -/
structure FloatArith (F : Type) where
  zero : F
  fadd : F → F → F
  fsub : F → F → F
  fmul : F → F → F
  fma  : F → F → F → F

/-- Element-indexed linear memory of 8-byte `f64` slots (`byteAddr = 8 * elemIdx`). -/
abbrev Mem (F : Type) := Int → F

def updMem {F : Type} (m : Mem F) (addr : Int) (v : F) : Mem F :=
  fun a => if a = addr then v else m a

theorem updMem_same {F : Type} (m : Mem F) (a : Int) (v : F) :
    updMem m a v a = v := by
  simp [updMem]

theorem updMem_other {F : Type} (m : Mem F) (a b : Int) (v : F) (h : b ≠ a) :
    updMem m a v b = m b := by
  simp [updMem, h]

/-- 256-bit `ymm` register holding 4 packed `f64` lanes `(lane0, lane1, lane2, lane3)`. -/
structure Ymm4 (F : Type) where
  l0 : F
  l1 : F
  l2 : F
  l3 : F

/-- `vmovupd ymm, [base + 0]` loading 4 contiguous `f64` elements. -/
def vmovupdLoad {F : Type} (m : Mem F) (base : Int) : Ymm4 F :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3)⟩

/-- `vmovupd [base + 0], ymm` storing 4 contiguous `f64` elements. -/
def vmovupdStore {F : Type} (m : Mem F) (base : Int) (v : Ymm4 F) : Mem F :=
  updMem (updMem (updMem (updMem m base v.l0) (base + 1) v.l1) (base + 2) v.l2) (base + 3) v.l3

/-- `vbroadcastsd ymm, xmm` broadcasting a scalar `f64` across all 4 lanes. -/
def vbroadcastsd {F : Type} (x : F) : Ymm4 F := ⟨x, x, x, x⟩

/-- `vmulpd ymm_dst, ymm_s1, ymm_s2` (strict lane-wise IEEE-754 multiply). -/
def vmulpd {F : Type} (fa : FloatArith F) (a b : Ymm4 F) : Ymm4 F :=
  ⟨fa.fmul a.l0 b.l0, fa.fmul a.l1 b.l1, fa.fmul a.l2 b.l2, fa.fmul a.l3 b.l3⟩

/-- `vaddpd ymm_dst, ymm_s1, ymm_s2` (strict lane-wise IEEE-754 add). -/
def vaddpd {F : Type} (fa : FloatArith F) (a b : Ymm4 F) : Ymm4 F :=
  ⟨fa.fadd a.l0 b.l0, fa.fadd a.l1 b.l1, fa.fadd a.l2 b.l2, fa.fadd a.l3 b.l3⟩

/-- `vsubpd ymm_dst, ymm_s1, ymm_s2` (strict lane-wise IEEE-754 sub). -/
def vsubpd {F : Type} (fa : FloatArith F) (a b : Ymm4 F) : Ymm4 F :=
  ⟨fa.fsub a.l0 b.l0, fa.fsub a.l1 b.l1, fa.fsub a.l2 b.l2, fa.fsub a.l3 b.l3⟩

/-- `vfmadd231pd ymm_acc, ymm_s1, ymm_s2` (contracted FMA, permitted only under `@approx`). -/
def vfmadd231pd {F : Type} (fa : FloatArith F) (acc a b : Ymm4 F) : Ymm4 F :=
  ⟨fa.fma a.l0 b.l0 acc.l0, fa.fma a.l1 b.l1 acc.l1,
   fa.fma a.l2 b.l2 acc.l2, fa.fma a.l3 b.l3 acc.l3⟩

/-- `STRICT_DOT_LO` + `STRICT_DOT_HI` from `x64_avx2_noncontract_vec.zed`:
    reduces 4 lane products into `acc` in strict left-to-right scalar order `0, 1, 2, 3`. -/
def strictDotReduce4 {F : Type} (fa : FloatArith F) (acc : F) (p : Ymm4 F) : F :=
  fa.fadd (fa.fadd (fa.fadd (fa.fadd acc p.l0) p.l1) p.l2) p.l3

/-! ### 2. Runtime Alias-Overlap Guard (`em_alias` / `alias_guard`) -/

/-- Exact byte-level runtime overlap predicate emitted by `em_alias` (`x64_avx2_f64_loop_vec.zed`)
    and `alias_guard` (`x64_avx2_noncontract_vec.zed`):
    `mov r10, out; sub r10, src; sub r10, 1; cmp r10, 31; jb scalar_fallback`.
    Returns `true` when vectorization is safe (i.e., `outByte - srcByte ∉ [1, 31]`). -/
def aliasGuardPassesBytes (outByte srcByte : Int) : Bool :=
  !decide (0 < outByte - srcByte ∧ outByte - srcByte < 32)

/-- For 8-byte aligned `f64` arrays (`outByte = 8 * outIdx`, `srcByte = 8 * srcIdx`),
    the byte-level guard is equivalent to `outIdx - srcIdx ∉ {1, 2, 3}`. -/
def noForwardIntraVecAlias (outIdx srcIdx : Int) : Prop :=
  outIdx ≠ srcIdx + 1 ∧ outIdx ≠ srcIdx + 2 ∧ outIdx ≠ srcIdx + 3

theorem aliasGuardPassesBytes_iff_noForwardIntraVecAlias (outIdx srcIdx : Int) :
    aliasGuardPassesBytes (8 * outIdx) (8 * srcIdx) = true ↔
      noForwardIntraVecAlias outIdx srcIdx := by
  unfold aliasGuardPassesBytes noForwardIntraVecAlias
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> apply h <;> omega
  · intro ⟨h1, h2, h3⟩ ⟨hlt, hgt⟩
    omega

/-- Key non-aliasing lemma: when `noForwardIntraVecAlias outIdx srcIdx` holds,
    writing `outIdx + j` cannot clobber `srcIdx + j'` for any strictly later lane `j < j'`
    within the same 4-element YMM block (`0 ≤ j < j' < 4`). -/
theorem noAlias_later_lane_ne {outIdx srcIdx j j' : Int}
    (hguard : noForwardIntraVecAlias outIdx srcIdx)
    (hj0 : 0 ≤ j) (hjj' : j < j') (hj'4 : j' < 4) :
    srcIdx + j' ≠ outIdx + j := by
  rcases hguard with ⟨h1, h2, h3⟩
  omega

/-- Corollary: exact in-place aliasing (`outIdx = srcIdx`) ALWAYS passes the guard. -/
theorem aliasGuard_allows_inplace (base : Int) :
    aliasGuardPassesBytes (8 * base) (8 * base) = true := by
  rw [aliasGuardPassesBytes_iff_noForwardIntraVecAlias]
  unfold noForwardIntraVecAlias
  omega

/-- Corollary: backward overlap (`outIdx < srcIdx`) ALWAYS passes the guard. -/
theorem aliasGuard_allows_backward_overlap (outIdx srcIdx : Int) (h : outIdx < srcIdx) :
    aliasGuardPassesBytes (8 * outIdx) (8 * srcIdx) = true := by
  rw [aliasGuardPassesBytes_iff_noForwardIntraVecAlias]
  unfold noForwardIntraVecAlias
  omega

/-- Corollary: disjoint arrays (`|outIdx - srcIdx| ≥ 4`) ALWAYS pass the guard. -/
theorem aliasGuard_allows_disjoint (outIdx srcIdx : Int)
    (h : outIdx + 4 ≤ srcIdx ∨ srcIdx + 4 ≤ outIdx) :
    aliasGuardPassesBytes (8 * outIdx) (8 * srcIdx) = true := by
  rw [aliasGuardPassesBytes_iff_noForwardIntraVecAlias]
  unfold noForwardIntraVecAlias
  omega

/-! ### 3. Scalar vs. Vectorized+Tail Operational Semantics for All 4×`f64` Kernels -/

/-- Helper: run `count` sequential scalar iterations starting at offset `off`. -/
def runScalarLoop {S : Type} (step : Int → S → S) : Nat → Int → S → S
  | 0, _, s => s
  | k + 1, off, s => runScalarLoop step k (off + 1) (step off s)

/-- Helper: run `q` vectorized 4-wide iterations starting at offset `off`. -/
def runVec4Loop {S : Type} (vstep : Int → S → S) : Nat → Int → S → S
  | 0, _, s => s
  | q + 1, off, s => runVec4Loop vstep q (off + 4) (vstep off s)

/-- Exact loop splitting theorem: running `a + b` scalar steps equals running `a` steps
    then `b` steps from `off + a`. -/
theorem runScalarLoop_add {S : Type} (step : Int → S → S) (a b : Nat) (off : Int) (s : S) :
    runScalarLoop step (a + b) off s =
      runScalarLoop step b (off + (a : Int)) (runScalarLoop step a off s) := by
  induction a generalizing off s with
  | zero => simp [runScalarLoop]
  | succ a ih =>
      have h1 : a + 1 + b = (a + b) + 1 := by omega
      rw [h1]
      simp only [runScalarLoop]
      rw [ih (off + 1) (step off s)]
      have h2 : off + 1 + (a : Int) = off + ((a + 1 : Nat) : Int) := by omega
      rw [h2]

/-- General 4-wide vectorization + `n % 4` scalar tail bisimulation theorem:
    If one 4-wide vector step `vstep off` equals 4 sequential scalar steps `step` starting
    at `off`, then for EVERY `n : Nat` (including `n = 0`, `n < 4`, and `n % 4 ≠ 0`),
    executing `n / 4` vector iterations followed by `n % 4` scalar tail iterations yields
    the EXACT same state as `n` scalar iterations. -/
theorem vec4_plus_tail_eq_scalar {S : Type}
    (step : Int → S → S) (vstep : Int → S → S)
    (h4 : ∀ (off : Int) (s : S), vstep off s = runScalarLoop step 4 off s)
    (n : Nat) (off : Int) (s : S) :
    runScalarLoop step (n % 4) (off + (4 * (n / 4) : Nat))
      (runVec4Loop vstep (n / 4) off s) =
      runScalarLoop step n off s := by
  have hvec : ∀ (q : Nat) (o : Int) (st : S),
      runVec4Loop vstep q o st = runScalarLoop step (4 * q) o st := by
    intro q
    induction q with
    | zero => intro o st; simp [runVec4Loop, runScalarLoop]
    | succ q ih =>
        intro o st
        simp only [runVec4Loop]
        rw [h4 o st, ih (o + 4)]
        have h4q : 4 * (q + 1) = 4 + 4 * q := by omega
        rw [h4q, runScalarLoop_add]
        simp
  rw [hvec (n / 4) off s, ← runScalarLoop_add]
  have hdiv : 4 * (n / 4) + n % 4 = n := by omega
  rw [hdiv]

/-! #### 3.1 Strict Non-Contracting AXPY (`out[i] = out[i] + alpha * x[i]`) -/

def scalarAxpyStep {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (i : Int) (m : Mem F) : Mem F :=
  updMem m (outB + i) (fa.fadd (m (outB + i)) (fa.fmul alpha (m (xB + i))))

/-- Vectorized strict AXPY step (`emit_scale_axpy_f64` / `emit_2p_f64` with `use_fma = false`):
    `vmovupd ymm1, [x]`; `vmulpd ymm1, ymm1, ymm2(alpha)`; `vmovupd ymm3, [out]`;
    `vaddpd ymm1, ymm3, ymm1`; `vmovupd [out], ymm1`. -/
def vecAxpyStep {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (i : Int) (m : Mem F) : Mem F :=
  let vx := vmovupdLoad m (xB + i)
  let vy := vmovupdLoad m (outB + i)
  let prod := vmulpd fa (vbroadcastsd alpha) vx
  let sum := vaddpd fa vy prod
  vmovupdStore m (outB + i) sum

/-- Complete runtime-guarded AVX2 AXPY kernel (matches `emit_2p_f64` / `emit_scale_axpy_f64`):
    checks `n < 4` or `¬aliasGuardPassesBytes`, falling back to scalar loop if needed;
    otherwise executes `n / 4` YMM iterations + `n % 4` scalar tail iterations. -/
def execGuardedAvx2Axpy {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (n : Nat) (m : Mem F) : Mem F :=
  if n < 4 || !aliasGuardPassesBytes (8 * outB) (8 * xB) then
    runScalarLoop (scalarAxpyStep fa outB xB alpha) n 0 m
  else
    let mVec := runVec4Loop (vecAxpyStep fa outB xB alpha) (n / 4) 0 m
    runScalarLoop (scalarAxpyStep fa outB xB alpha) (n % 4) (4 * (n / 4) : Nat) mVec

/-- **Theorem 1 (Non-Aliasing 4-Lane Step Soundness for Strict AXPY):**
    When `aliasGuardPassesBytes (8 * outB) (8 * xB) = true`, one 4-wide `vmulpd + vaddpd`
    vector iteration produces the EXACT same memory as 4 sequential scalar iterations. -/
theorem vecAxpyStep_eq_4_scalar {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (hguard : aliasGuardPassesBytes (8 * outB) (8 * xB) = true)
    (off : Int) (m : Mem F) :
    vecAxpyStep fa outB xB alpha off m =
      runScalarLoop (scalarAxpyStep fa outB xB alpha) 4 off m := by
  have hna : noForwardIntraVecAlias outB xB :=
    (aliasGuardPassesBytes_iff_noForwardIntraVecAlias outB xB).mp hguard
  rcases hna with ⟨h1, h2, h3⟩
  funext a
  simp only [vecAxpyStep, vmovupdLoad, vmovupdStore, vbroadcastsd, vmulpd, vaddpd,
    runScalarLoop, scalarAxpyStep, updMem]
  have ne_x1_o0 : xB + (off + 1) ≠ outB + off := by omega
  have ne_o1_o0 : outB + (off + 1) ≠ outB + off := by omega
  have ne_x2_o0 : xB + (off + 1 + 1) ≠ outB + off := by omega
  have ne_x2_o1 : xB + (off + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_o2_o0 : outB + (off + 1 + 1) ≠ outB + off := by omega
  have ne_o2_o1 : outB + (off + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_x3_o0 : xB + (off + 1 + 1 + 1) ≠ outB + off := by omega
  have ne_x3_o1 : xB + (off + 1 + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_x3_o2 : xB + (off + 1 + 1 + 1) ≠ outB + (off + 1 + 1) := by omega
  have ne_o3_o0 : outB + (off + 1 + 1 + 1) ≠ outB + off := by omega
  have ne_o3_o1 : outB + (off + 1 + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_o3_o2 : outB + (off + 1 + 1 + 1) ≠ outB + (off + 1 + 1) := by omega
  have eq_o1 : outB + off + 1 = outB + (off + 1) := by omega
  have eq_o2 : outB + off + 2 = outB + (off + 1 + 1) := by omega
  have eq_o3 : outB + off + 3 = outB + (off + 1 + 1 + 1) := by omega
  have eq_x1 : xB + off + 1 = xB + (off + 1) := by omega
  have eq_x2 : xB + off + 2 = xB + (off + 1 + 1) := by omega
  have eq_x3 : xB + off + 3 = xB + (off + 1 + 1 + 1) := by omega
  simp only [ne_x1_o0, ne_o1_o0, ne_x2_o0, ne_x2_o1, ne_o2_o0, ne_o2_o1,
    ne_x3_o0, ne_x3_o1, ne_x3_o2, ne_o3_o0, ne_o3_o1, ne_o3_o2, ↓reduceIte,
    eq_o1, eq_o2, eq_o3, eq_x1, eq_x2, eq_x3]

/-- **Theorem 2 (End-to-End Soundness of Guarded AVX2 Non-Contracting AXPY):**
    For ALL `outB, xB : Int` (even arbitrary aliasing!), ALL `alpha : F`, ALL `n : Nat`
    (including `n = 0`, `n < 4`, `n % 4 ≠ 0`), and ANY `FloatArith F`, the guarded 4-wide
    AVX2 AXPY kernel is bit-for-bit identical to sequential scalar execution. -/
theorem guardedAvx2Axpy_eq_scalar {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (n : Nat) (m : Mem F) :
    execGuardedAvx2Axpy fa outB xB alpha n m =
      runScalarLoop (scalarAxpyStep fa outB xB alpha) n 0 m := by
  unfold execGuardedAvx2Axpy
  cases hcond : (n < 4 || !aliasGuardPassesBytes (8 * outB) (8 * xB)) with
  | true => rfl
  | false =>
      have hguard : aliasGuardPassesBytes (8 * outB) (8 * xB) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.2
      have h0 := vec4_plus_tail_eq_scalar
        (scalarAxpyStep fa outB xB alpha)
        (vecAxpyStep fa outB xB alpha)
        (fun off st => vecAxpyStep_eq_4_scalar fa outB xB alpha hguard off st)
        n 0 m
      simpa using h0

/-! #### 3.2 Strict Non-Contracting Scale (`out[i] = alpha * x[i]`) -/

def scalarScaleStep {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (i : Int) (m : Mem F) : Mem F :=
  updMem m (outB + i) (fa.fmul (m (xB + i)) alpha)

def vecScaleStep {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (i : Int) (m : Mem F) : Mem F :=
  let vx := vmovupdLoad m (xB + i)
  vmovupdStore m (outB + i) (vmulpd fa vx (vbroadcastsd alpha))

def execGuardedAvx2Scale {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (n : Nat) (m : Mem F) : Mem F :=
  if n < 4 || !aliasGuardPassesBytes (8 * outB) (8 * xB) then
    runScalarLoop (scalarScaleStep fa outB xB alpha) n 0 m
  else
    let mVec := runVec4Loop (vecScaleStep fa outB xB alpha) (n / 4) 0 m
    runScalarLoop (scalarScaleStep fa outB xB alpha) (n % 4) (4 * (n / 4) : Nat) mVec

theorem vecScaleStep_eq_4_scalar {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (hguard : aliasGuardPassesBytes (8 * outB) (8 * xB) = true)
    (off : Int) (m : Mem F) :
    vecScaleStep fa outB xB alpha off m =
      runScalarLoop (scalarScaleStep fa outB xB alpha) 4 off m := by
  have hna : noForwardIntraVecAlias outB xB :=
    (aliasGuardPassesBytes_iff_noForwardIntraVecAlias outB xB).mp hguard
  rcases hna with ⟨h1, h2, h3⟩
  funext a
  simp only [vecScaleStep, vmovupdLoad, vmovupdStore, vbroadcastsd, vmulpd,
    runScalarLoop, scalarScaleStep, updMem]
  have ne_x1_o0 : xB + (off + 1) ≠ outB + off := by omega
  have ne_x2_o0 : xB + (off + 1 + 1) ≠ outB + off := by omega
  have ne_x2_o1 : xB + (off + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_x3_o0 : xB + (off + 1 + 1 + 1) ≠ outB + off := by omega
  have ne_x3_o1 : xB + (off + 1 + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_x3_o2 : xB + (off + 1 + 1 + 1) ≠ outB + (off + 1 + 1) := by omega
  have eq_o1 : outB + off + 1 = outB + (off + 1) := by omega
  have eq_o2 : outB + off + 2 = outB + (off + 1 + 1) := by omega
  have eq_o3 : outB + off + 3 = outB + (off + 1 + 1 + 1) := by omega
  have eq_x1 : xB + off + 1 = xB + (off + 1) := by omega
  have eq_x2 : xB + off + 2 = xB + (off + 1 + 1) := by omega
  have eq_x3 : xB + off + 3 = xB + (off + 1 + 1 + 1) := by omega
  simp only [ne_x1_o0, ne_x2_o0, ne_x2_o1, ne_x3_o0, ne_x3_o1, ne_x3_o2, ↓reduceIte,
    eq_o1, eq_o2, eq_o3, eq_x1, eq_x2, eq_x3]

/-- **Theorem 3 (End-to-End Soundness of Guarded AVX2 Scale):** -/
theorem guardedAvx2Scale_eq_scalar {F : Type} (fa : FloatArith F) (outB xB : Int) (alpha : F)
    (n : Nat) (m : Mem F) :
    execGuardedAvx2Scale fa outB xB alpha n m =
      runScalarLoop (scalarScaleStep fa outB xB alpha) n 0 m := by
  unfold execGuardedAvx2Scale
  cases hcond : (n < 4 || !aliasGuardPassesBytes (8 * outB) (8 * xB)) with
  | true => rfl
  | false =>
      have hguard : aliasGuardPassesBytes (8 * outB) (8 * xB) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.2
      have h0 := vec4_plus_tail_eq_scalar
        (scalarScaleStep fa outB xB alpha)
        (vecScaleStep fa outB xB alpha)
        (fun off st => vecScaleStep_eq_4_scalar fa outB xB alpha hguard off st)
        n 0 m
      simpa using h0

/-! #### 3.3 Strict Dual-Alias-Guarded 3-Pointer Map (`out[i] = a[i] op b[i]`) -/

inductive MapBinOp where
  | add | sub | mul
  deriving DecidableEq, Repr

def evalMapBinOp {F : Type} (fa : FloatArith F) : MapBinOp → F → F → F
  | .add => fa.fadd
  | .sub => fa.fsub
  | .mul => fa.fmul

def evalVecMapBinOp {F : Type} (fa : FloatArith F) : MapBinOp → Ymm4 F → Ymm4 F → Ymm4 F
  | .add => vaddpd fa
  | .sub => vsubpd fa
  | .mul => vmulpd fa

def scalarMap3Step {F : Type} (fa : FloatArith F) (op : MapBinOp) (outB aB bB : Int)
    (i : Int) (m : Mem F) : Mem F :=
  updMem m (outB + i) (evalMapBinOp fa op (m (aB + i)) (m (bB + i)))

def vecMap3Step {F : Type} (fa : FloatArith F) (op : MapBinOp) (outB aB bB : Int)
    (i : Int) (m : Mem F) : Mem F :=
  let va := vmovupdLoad m (aB + i)
  let vb := vmovupdLoad m (bB + i)
  vmovupdStore m (outB + i) (evalVecMapBinOp fa op va vb)

/-- Dual-alias-guarded 3-pointer map (`emit_map_f64_nc` / `emit_3p_map_f64`):
    guards BOTH `(out, a)` AND `(out, b)` before entering the 4-wide YMM loop. -/
def execGuardedAvx2Map3 {F : Type} (fa : FloatArith F) (op : MapBinOp) (outB aB bB : Int)
    (n : Nat) (m : Mem F) : Mem F :=
  if n < 4 || !aliasGuardPassesBytes (8 * outB) (8 * aB)
           || !aliasGuardPassesBytes (8 * outB) (8 * bB) then
    runScalarLoop (scalarMap3Step fa op outB aB bB) n 0 m
  else
    let mVec := runVec4Loop (vecMap3Step fa op outB aB bB) (n / 4) 0 m
    runScalarLoop (scalarMap3Step fa op outB aB bB) (n % 4) (4 * (n / 4) : Nat) mVec

theorem vecMap3Step_eq_4_scalar {F : Type} (fa : FloatArith F) (op : MapBinOp) (outB aB bB : Int)
    (hga : aliasGuardPassesBytes (8 * outB) (8 * aB) = true)
    (hgb : aliasGuardPassesBytes (8 * outB) (8 * bB) = true)
    (off : Int) (m : Mem F) :
    vecMap3Step fa op outB aB bB off m =
      runScalarLoop (scalarMap3Step fa op outB aB bB) 4 off m := by
  have hna : noForwardIntraVecAlias outB aB :=
    (aliasGuardPassesBytes_iff_noForwardIntraVecAlias outB aB).mp hga
  have hnb : noForwardIntraVecAlias outB bB :=
    (aliasGuardPassesBytes_iff_noForwardIntraVecAlias outB bB).mp hgb
  rcases hna with ⟨ha1, ha2, ha3⟩
  rcases hnb with ⟨hb1, hb2, hb3⟩
  funext addr
  have ne_a1_o0 : aB + (off + 1) ≠ outB + off := by omega
  have ne_a2_o0 : aB + (off + 1 + 1) ≠ outB + off := by omega
  have ne_a2_o1 : aB + (off + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_a3_o0 : aB + (off + 1 + 1 + 1) ≠ outB + off := by omega
  have ne_a3_o1 : aB + (off + 1 + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_a3_o2 : aB + (off + 1 + 1 + 1) ≠ outB + (off + 1 + 1) := by omega
  have ne_b1_o0 : bB + (off + 1) ≠ outB + off := by omega
  have ne_b2_o0 : bB + (off + 1 + 1) ≠ outB + off := by omega
  have ne_b2_o1 : bB + (off + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_b3_o0 : bB + (off + 1 + 1 + 1) ≠ outB + off := by omega
  have ne_b3_o1 : bB + (off + 1 + 1 + 1) ≠ outB + (off + 1) := by omega
  have ne_b3_o2 : bB + (off + 1 + 1 + 1) ≠ outB + (off + 1 + 1) := by omega
  have eq_o1 : outB + off + 1 = outB + (off + 1) := by omega
  have eq_o2 : outB + off + 2 = outB + (off + 1 + 1) := by omega
  have eq_o3 : outB + off + 3 = outB + (off + 1 + 1 + 1) := by omega
  have eq_a1 : aB + off + 1 = aB + (off + 1) := by omega
  have eq_a2 : aB + off + 2 = aB + (off + 1 + 1) := by omega
  have eq_a3 : aB + off + 3 = aB + (off + 1 + 1 + 1) := by omega
  have eq_b1 : bB + off + 1 = bB + (off + 1) := by omega
  have eq_b2 : bB + off + 2 = bB + (off + 1 + 1) := by omega
  have eq_b3 : bB + off + 3 = bB + (off + 1 + 1 + 1) := by omega
  cases op <;>
    simp only [vecMap3Step, evalVecMapBinOp, evalMapBinOp, vmovupdLoad, vmovupdStore,
      vaddpd, vsubpd, vmulpd, runScalarLoop, scalarMap3Step, updMem,
      ne_a1_o0, ne_a2_o0, ne_a2_o1, ne_a3_o0, ne_a3_o1, ne_a3_o2,
      ne_b1_o0, ne_b2_o0, ne_b2_o1, ne_b3_o0, ne_b3_o1, ne_b3_o2, ↓reduceIte,
      eq_o1, eq_o2, eq_o3, eq_a1, eq_a2, eq_a3, eq_b1, eq_b2, eq_b3]

/-- **Theorem 4 (End-to-End Soundness of Dual-Alias-Guarded AVX2 3-Pointer Map):** -/
theorem guardedAvx2Map3_eq_scalar {F : Type} (fa : FloatArith F) (op : MapBinOp)
    (outB aB bB : Int) (n : Nat) (m : Mem F) :
    execGuardedAvx2Map3 fa op outB aB bB n m =
      runScalarLoop (scalarMap3Step fa op outB aB bB) n 0 m := by
  unfold execGuardedAvx2Map3
  cases hcond : (n < 4 || !aliasGuardPassesBytes (8 * outB) (8 * aB)
                       || !aliasGuardPassesBytes (8 * outB) (8 * bB)) with
  | true => rfl
  | false =>
      have hga : aliasGuardPassesBytes (8 * outB) (8 * aB) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.1.2
      have hgb : aliasGuardPassesBytes (8 * outB) (8 * bB) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.2
      have h0 := vec4_plus_tail_eq_scalar
        (scalarMap3Step fa op outB aB bB)
        (vecMap3Step fa op outB aB bB)
        (fun off st => vecMap3Step_eq_4_scalar fa op outB aB bB hga hgb off st)
        n 0 m
      simpa using h0

/-! #### 3.4 Strict Non-Contracting Dot Product (`emit_dot_f64_nc`, `STRICT_DOT_LO/HI`) -/

def scalarDotStep {F : Type} (fa : FloatArith F) (aB bB : Int) (m : Mem F)
    (i : Int) (acc : F) : F :=
  fa.fadd acc (fa.fmul (m (aB + i)) (m (bB + i)))

/-- Strict non-contracting 4-wide dot product step (`x64_avx2_noncontract_vec.zed:211-225`):
    computes 4 products in parallel via `vmulpd`, then folds lanes `0, 1, 2, 3` in exact
    scalar left-to-right order via `STRICT_DOT_LO` + `STRICT_DOT_HI`.
    Zero memory writes → read-only, so aliasing between `a` and `b` is unconditionally safe! -/
def vecStrictDotStep {F : Type} (fa : FloatArith F) (aB bB : Int) (m : Mem F)
    (i : Int) (acc : F) : F :=
  let va := vmovupdLoad m (aB + i)
  let vb := vmovupdLoad m (bB + i)
  let vp := vmulpd fa va vb
  strictDotReduce4 fa acc vp

def execStrictAvx2Dot {F : Type} (fa : FloatArith F) (aB bB : Int) (m : Mem F)
    (n : Nat) : F :=
  let acc0 := fa.zero
  if n < 4 then
    runScalarLoop (scalarDotStep fa aB bB m) n 0 acc0
  else
    let accVec := runVec4Loop (vecStrictDotStep fa aB bB m) (n / 4) 0 acc0
    runScalarLoop (scalarDotStep fa aB bB m) (n % 4) (4 * (n / 4) : Nat) accVec

/-- **Theorem 5 (Bit-Exact Strict Non-Contracting Dot Product Without Associativity):**
    Even for completely non-associative IEEE-754 `fadd` and arbitrary `aB, bB` (including
    `aB = bB` self-dot or overlapping slices), `execStrictAvx2Dot` equals the scalar dot
    product bit-for-bit for ALL `n : Nat`. -/
theorem strictAvx2Dot_eq_scalar {F : Type} (fa : FloatArith F) (aB bB : Int) (m : Mem F)
    (n : Nat) :
    execStrictAvx2Dot fa aB bB m n =
      runScalarLoop (scalarDotStep fa aB bB m) n 0 fa.zero := by
  unfold execStrictAvx2Dot
  split
  · rfl
  · have hstep : ∀ (off : Int) (acc : F),
        vecStrictDotStep fa aB bB m off acc =
          runScalarLoop (scalarDotStep fa aB bB m) 4 off acc := by
      intro off acc
      simp only [vecStrictDotStep, vmovupdLoad, vmulpd, strictDotReduce4,
        runScalarLoop, scalarDotStep]
      have ea1 : aB + off + 1 = aB + (off + 1) := by omega
      have ea2 : aB + off + 2 = aB + (off + 1 + 1) := by omega
      have ea3 : aB + off + 3 = aB + (off + 1 + 1 + 1) := by omega
      have eb1 : bB + off + 1 = bB + (off + 1) := by omega
      have eb2 : bB + off + 2 = bB + (off + 1 + 1) := by omega
      have eb3 : bB + off + 3 = bB + (off + 1 + 1 + 1) := by omega
      rw [ea1, ea2, ea3, eb1, eb2, eb3]
    have h0 := vec4_plus_tail_eq_scalar
      (scalarDotStep fa aB bB m) (vecStrictDotStep fa aB bB m) hstep n 0 fa.zero
    simpa using h0

/-! ### 4. VEX Instruction Stream Verifier, Zero-FMA Policy & `vzeroupper` ABI Barrier -/

/-- Exact fail-closed error tags from `x64_avx2_nc_verify.zed` (`Avx2NcErr`). -/
inductive Avx2NcErr where
  | invalidInst
  | unsupportedFeature
  | cryptosafeViolation
  | fmaContractForbidden
  | noVectorizableLoop
  deriving DecidableEq, Repr

/-- Exact FMA3 opcode predicate from `x64_avx2_nc_verify.zed:85-87` (`is_fma3_opc`):
    covers `vfmadd*` / `vfmsub*` / `vfnmadd*` / `vfnmsub*` in VEX map `0F38` (`mp = 2`). -/
def isFma3Opc (opc : Nat) : Bool :=
  (150 ≤ opc && opc ≤ 159) || (166 ≤ opc && opc ≤ 175) || (182 ≤ opc && opc ≤ 191)

/-- Structured x86-64 / VEX-128 / VEX-256 instruction stream elements verified by
    `verify_avx2_nc_stream` (`x64_avx2_nc_verify.zed:145-212`). -/
inductive NcStreamInst where
  | gpr
  | canonNop
  | vex128Scalar (opc : Nat) (isFma : Bool)
  | vmovupdLoad
  | vmovupdStore
  | vbroadcastsd
  | vxorpdYmm
  | vaddpd
  | vsubpd
  | vmulpd
  | vfmadd231pd   -- VEX.256.66.0F38.W1 B8 (opc = 184, isFma3Opc 184 = true)
  | vex3Map0F38 (l256 : Bool) (opc : Nat)
  | vzeroupper    -- C5 F8 77
  | ret           -- C3
  deriving DecidableEq, Repr

/-- Verified stream statistics matching `Avx2NcStats` (`x64_avx2_nc_verify.zed:23-31`). -/
structure Avx2NcStats where
  vmovupdCnt        : Nat
  vaddpdCnt         : Nat
  vsubpdCnt         : Nat
  vmulpdCnt         : Nat
  fmaCnt            : Nat
  vzeroupperCnt     : Nat
  strictNoncontract : Bool
  deriving DecidableEq, Repr

structure VerifyState where
  vmovupdCnt    : Nat  := 0
  vaddpdCnt     : Nat  := 0
  vsubpdCnt     : Nat  := 0
  vmulpdCnt     : Nat  := 0
  fmaCnt        : Nat  := 0
  vzeroupperCnt : Nat  := 0
  ymmDirty      : Bool := false
  deriving DecidableEq, Repr

def isFmaInst : NcStreamInst → Bool
  | .vfmadd231pd => true
  | .vex128Scalar _ isFma => isFma
  | .vex3Map0F38 _ opc => isFma3Opc opc
  | _ => false

/-- Single-instruction step of `verify_avx2_nc_stream` (`x64_avx2_nc_verify.zed:159-198`):
    - Rejects any FMA3 instruction with `.fmaContractForbidden` when `allowFma = false`.
    - Tracks `ymmDirty`: any 256-bit `ymm` op sets `ymmDirty := true`; `vzeroupper` clears
      `ymmDirty := false`; `ret` requires `ymmDirty = false` or fails with `.invalidInst`. -/
def stepVerifyNc (allowFma : Bool) (st : VerifyState) :
    NcStreamInst → Except Avx2NcErr VerifyState
  | .gpr => .ok st
  | .canonNop => .ok st
  | .vex128Scalar _ isFma =>
      if isFma && !allowFma then .error .fmaContractForbidden
      else .ok { st with fmaCnt := st.fmaCnt + (if isFma then 1 else 0) }
  | .vmovupdLoad =>
      .ok { st with vmovupdCnt := st.vmovupdCnt + 1, ymmDirty := true }
  | .vmovupdStore =>
      .ok { st with vmovupdCnt := st.vmovupdCnt + 1, ymmDirty := true }
  | .vbroadcastsd =>
      .ok { st with ymmDirty := true }
  | .vxorpdYmm =>
      .ok { st with ymmDirty := true }
  | .vaddpd =>
      .ok { st with vaddpdCnt := st.vaddpdCnt + 1, ymmDirty := true }
  | .vsubpd =>
      .ok { st with vsubpdCnt := st.vsubpdCnt + 1, ymmDirty := true }
  | .vmulpd =>
      .ok { st with vmulpdCnt := st.vmulpdCnt + 1, ymmDirty := true }
  | .vfmadd231pd =>
      if !allowFma then .error .fmaContractForbidden
      else .ok { st with fmaCnt := st.fmaCnt + 1, ymmDirty := true }
  | .vex3Map0F38 l256 opc =>
      if isFma3Opc opc then
        if !allowFma then .error .fmaContractForbidden
        else .ok { st with fmaCnt := st.fmaCnt + 1, ymmDirty := if l256 then true else st.ymmDirty }
      else
        .ok { st with ymmDirty := if l256 then true else st.ymmDirty }
  | .vzeroupper =>
      .ok { st with vzeroupperCnt := st.vzeroupperCnt + 1, ymmDirty := false }
  | .ret =>
      if st.ymmDirty then .error .invalidInst
      else .ok st

def verifyNcLoop (allowFma : Bool) :
    List NcStreamInst → VerifyState → Except Avx2NcErr VerifyState
  | [], st => .ok st
  | ins :: rest, st =>
      match stepVerifyNc allowFma st ins with
      | .error e => .error e
      | .ok st1 => verifyNcLoop allowFma rest st1

/-- Full stream verifier modeling `verify_avx2_nc_stream` (`x64_avx2_nc_verify.zed:145-212`)
    plus the exit cleanliness check from `verify_avx2_f64_stream` (`st.dirty -> #invalidInst`). -/
def verifyAvx2NcStream (code : List NcStreamInst) (allowFma : Bool) :
    Except Avx2NcErr Avx2NcStats :=
  if code.isEmpty then
    .error .invalidInst
  else
    match verifyNcLoop allowFma code {} with
    | .error e => .error e
    | .ok sf =>
        if sf.ymmDirty then
          .error .invalidInst
        else
          .ok {
            vmovupdCnt := sf.vmovupdCnt
            vaddpdCnt := sf.vaddpdCnt
            vsubpdCnt := sf.vsubpdCnt
            vmulpdCnt := sf.vmulpdCnt
            fmaCnt := sf.fmaCnt
            vzeroupperCnt := sf.vzeroupperCnt
            strictNoncontract := sf.fmaCnt == 0
          }

/-- **Theorem 6 (Zero-FMA Soundness Under Strict Non-Contracting Mode):**
    If `verifyNcLoop false code st = .ok sf`, then NO instruction in `code` is an FMA3
    instruction and `sf.fmaCnt = st.fmaCnt`. -/
theorem verifyNcLoop_strict_no_fma (code : List NcStreamInst) (st sf : VerifyState)
    (hok : verifyNcLoop false code st = .ok sf) :
    sf.fmaCnt = st.fmaCnt ∧ ∀ ins ∈ code, isFmaInst ins = false := by
  induction code generalizing st with
  | nil =>
      simp only [verifyNcLoop, Except.ok.injEq] at hok
      subst hok
      exact ⟨rfl, by intro ins h; cases h⟩
  | cons ins rest ih =>
      simp only [verifyNcLoop] at hok
      cases hstep : stepVerifyNc false st ins with
      | error e => rw [hstep] at hok; cases hok
      | ok st1 =>
          rw [hstep] at hok
          obtain ⟨hcnt, hall⟩ := ih st1 hok
          have h1 : st1.fmaCnt = st.fmaCnt ∧ isFmaInst ins = false := by
            cases ins with
            | gpr => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | canonNop => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vex128Scalar opc isFma =>
                cases isFma
                · simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
                · simp [stepVerifyNc] at hstep
            | vmovupdLoad => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vmovupdStore => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vbroadcastsd => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vxorpdYmm => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vaddpd => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vsubpd => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vmulpd => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | vfmadd231pd => simp [stepVerifyNc] at hstep
            | vex3Map0F38 l256 opc =>
                cases hfm : isFma3Opc opc
                · simp [stepVerifyNc, hfm] at hstep; subst hstep; exact ⟨rfl, by simp [isFmaInst, hfm]⟩
                · simp [stepVerifyNc, hfm] at hstep
            | vzeroupper => simp [stepVerifyNc] at hstep; subst hstep; exact ⟨rfl, rfl⟩
            | ret =>
                cases hdy : st.ymmDirty
                · simp [stepVerifyNc, hdy] at hstep; subst hstep; exact ⟨rfl, rfl⟩
                · simp [stepVerifyNc, hdy] at hstep
          refine ⟨by omega, ?_⟩
          intro x hx
          cases hx with
          | head => exact h1.2
          | tail _ hmem => exact hall x hmem

/-- Corollary for top-level `verifyAvx2NcStream`: strict mode guarantees `fmaCnt = 0`,
    `strictNoncontract = true`, and zero FMA instructions in the stream. -/
theorem verifyAvx2NcStream_strict_no_fma (code : List NcStreamInst) (stats : Avx2NcStats)
    (hok : verifyAvx2NcStream code false = .ok stats) :
    stats.fmaCnt = 0 ∧ stats.strictNoncontract = true ∧ ∀ ins ∈ code, isFmaInst ins = false := by
  unfold verifyAvx2NcStream at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · rename_i sf hloop
      split at hok
      · cases hok
      · injection hok with heq
        subst heq
        obtain ⟨hcnt, hall⟩ := verifyNcLoop_strict_no_fma code {} sf hloop
        exact ⟨hcnt, by simp [hcnt], hall⟩

/-- Helper lemma: `vzeroupperCnt` never decreases across a single `stepVerifyNc`. -/
private theorem stepVerifyNc_vz_mono (allowFma : Bool) (st st1 : VerifyState) (ins : NcStreamInst)
    (hstep : stepVerifyNc allowFma st ins = .ok st1) :
    st.vzeroupperCnt ≤ st1.vzeroupperCnt := by
  cases ins with
  | gpr => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | canonNop => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vex128Scalar _ isFma =>
      by_cases h1 : isFma && !allowFma
      · simp [stepVerifyNc, h1] at hstep
      · simp [stepVerifyNc, h1] at hstep; subst hstep; exact Nat.le_refl _
  | vmovupdLoad => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vmovupdStore => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vbroadcastsd => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vxorpdYmm => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vaddpd => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vsubpd => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vmulpd => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_refl _
  | vfmadd231pd =>
      cases allowFma <;> simp [stepVerifyNc] at hstep
      subst hstep; exact Nat.le_refl _
  | vex3Map0F38 l256 opc =>
      cases hfm : isFma3Opc opc
      · simp [stepVerifyNc, hfm] at hstep; subst hstep; exact Nat.le_refl _
      · cases allowFma <;> simp [stepVerifyNc, hfm] at hstep
        subst hstep; exact Nat.le_refl _
  | vzeroupper => simp [stepVerifyNc] at hstep; subst hstep; exact Nat.le_succ _
  | ret =>
      cases hdy : st.ymmDirty
      · simp [stepVerifyNc, hdy] at hstep; subst hstep; exact Nat.le_refl _
      · simp [stepVerifyNc, hdy] at hstep

private theorem verifyNcLoop_vz_mono (allowFma : Bool) (code : List NcStreamInst)
    (st sf : VerifyState) (hok : verifyNcLoop allowFma code st = .ok sf) :
    st.vzeroupperCnt ≤ sf.vzeroupperCnt := by
  induction code generalizing st with
  | nil =>
      simp only [verifyNcLoop, Except.ok.injEq] at hok
      subst hok
      exact Nat.le_refl _
  | cons ins rest ih =>
      simp only [verifyNcLoop] at hok
      cases hstep : stepVerifyNc allowFma st ins with
      | error _ => rw [hstep] at hok; cases hok
      | ok st1 =>
          rw [hstep] at hok
          exact Nat.le_trans (stepVerifyNc_vz_mono allowFma st st1 ins hstep) (ih st1 hok)

/-- Helper lemma: starting from `ymmDirty = true`, any non-`vzeroupper` step either fails
    (e.g. `ret`) or keeps `ymmDirty = true`; only `vzeroupper` clears `ymmDirty` and strictly
    increments `vzeroupperCnt`. -/
private theorem stepVerifyNc_dirty_transition (allowFma : Bool) (st st1 : VerifyState)
    (ins : NcStreamInst) (hdirty : st.ymmDirty = true)
    (hstep : stepVerifyNc allowFma st ins = .ok st1) :
    (st1.ymmDirty = true ∧ st.vzeroupperCnt ≤ st1.vzeroupperCnt) ∨
      st.vzeroupperCnt < st1.vzeroupperCnt := by
  cases ins with
  | vzeroupper =>
      simp [stepVerifyNc] at hstep
      subst hstep
      exact Or.inr (Nat.lt_succ_self _)
  | ret =>
      simp [stepVerifyNc, hdirty] at hstep
  | gpr => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨hdirty, Nat.le_refl _⟩
  | canonNop => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨hdirty, Nat.le_refl _⟩
  | vex128Scalar _ isFma =>
      by_cases h1 : isFma && !allowFma
      · simp [stepVerifyNc, h1] at hstep
      · simp [stepVerifyNc, h1] at hstep; subst hstep; exact Or.inl ⟨hdirty, Nat.le_refl _⟩
  | vmovupdLoad => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vmovupdStore => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vbroadcastsd => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vxorpdYmm => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vaddpd => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vsubpd => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vmulpd => simp [stepVerifyNc] at hstep; subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vfmadd231pd =>
      cases allowFma <;> simp [stepVerifyNc] at hstep
      subst hstep; exact Or.inl ⟨rfl, Nat.le_refl _⟩
  | vex3Map0F38 l256 opc =>
      cases hfm : isFma3Opc opc
      · simp [stepVerifyNc, hfm] at hstep; subst hstep
        exact Or.inl ⟨by cases l256 <;> simp [hdirty], Nat.le_refl _⟩
      · cases allowFma <;> simp [stepVerifyNc, hfm] at hstep
        subst hstep
        exact Or.inl ⟨by cases l256 <;> simp [hdirty], Nat.le_refl _⟩

/-- **Theorem 7 (`vzeroupper` ABI Barrier Soundness):**
    If any 256-bit `ymm` instruction executes (setting `ymmDirty = true`) and the stream
    reaches `ret` or exits with `ymmDirty = false` under `verifyNcLoop`, then at least one
    `vzeroupper` instruction MUST have executed (`st.vzeroupperCnt < sf.vzeroupperCnt`). -/
theorem verifyNcLoop_dirty_requires_vzeroupper (allowFma : Bool)
    (code : List NcStreamInst) (st sf : VerifyState)
    (hdirty : st.ymmDirty = true)
    (hclean : sf.ymmDirty = false)
    (hok : verifyNcLoop allowFma code st = .ok sf) :
    st.vzeroupperCnt < sf.vzeroupperCnt := by
  induction code generalizing st with
  | nil =>
      simp only [verifyNcLoop, Except.ok.injEq] at hok
      subst hok
      rw [hdirty] at hclean
      cases hclean
  | cons ins rest ih =>
      simp only [verifyNcLoop] at hok
      cases hstep : stepVerifyNc allowFma st ins with
      | error e => rw [hstep] at hok; cases hok
      | ok st1 =>
          rw [hstep] at hok
          rcases stepVerifyNc_dirty_transition allowFma st st1 ins hdirty hstep with
            ⟨hdirty1, hle⟩ | hlt
          · exact Nat.lt_of_le_of_lt hle (ih st1 hdirty1 hok)
          · exact Nat.lt_of_lt_of_le hlt (verifyNcLoop_vz_mono allowFma rest st1 sf hok)

/-! ### 5. Full Compiler Lowering Pipeline & Fail-Closed Gates (`x64_avx2_noncontract_vec.zed`) -/

inductive Avx2NcKind where
  | mapAddF64
  | mapSubF64
  | mapMulF64
  | scaleF64
  | axpyF64
  | dotF64
  deriving DecidableEq, Repr

structure HostFeatures where
  avx2 : Bool
  fma  : Bool
  deriving DecidableEq, Repr

structure LoopMatch where
  kind       : Avx2NcKind
  strictIeee : Bool
  deriving DecidableEq, Repr

structure IrFuncModel where
  cryptosafe     : Bool
  hasSecretTaint : Bool
  hostFeatures   : HostFeatures
  matchedLoop    : Option LoopMatch
  deriving DecidableEq, Repr

structure Avx2NcOut where
  kind         : Avx2NcKind
  code         : List NcStreamInst
  usesFma      : Bool
  strictIeee   : Bool
  hostFeatures : HostFeatures
  stats        : Avx2NcStats
  deriving DecidableEq, Repr

/-- Exact instruction streams emitted by `emit_map_f64_nc`, `emit_scale_axpy_f64`,
    and `emit_dot_f64_nc` (`x64_avx2_noncontract_vec.zed:95-241`), including 32-byte
    alignment NOPs, `n % 4` scalar tail, and trailing `vzeroupper; ret`. -/
def emitKernelStream (kind : Avx2NcKind) (useFma : Bool) : List NcStreamInst :=
  match kind with
  | .mapAddF64 =>
      [.gpr, .canonNop, .vmovupdLoad, .vmovupdLoad, .vaddpd, .vmovupdStore,
       .gpr, .vex128Scalar 88 false, .gpr, .vzeroupper, .ret]
  | .mapSubF64 =>
      [.gpr, .canonNop, .vmovupdLoad, .vmovupdLoad, .vsubpd, .vmovupdStore,
       .gpr, .vex128Scalar 92 false, .gpr, .vzeroupper, .ret]
  | .mapMulF64 =>
      [.gpr, .canonNop, .vmovupdLoad, .vmovupdLoad, .vmulpd, .vmovupdStore,
       .gpr, .vex128Scalar 89 false, .gpr, .vzeroupper, .ret]
  | .scaleF64 =>
      [.vbroadcastsd, .gpr, .canonNop, .vmovupdLoad, .vmulpd, .vmovupdStore,
       .gpr, .vex128Scalar 89 false, .gpr, .vzeroupper, .ret]
  | .axpyF64 =>
      if useFma then
        [.vbroadcastsd, .gpr, .canonNop, .vmovupdLoad, .vmovupdLoad, .vfmadd231pd, .vmovupdStore,
         .gpr, .vex128Scalar 89 false, .vex128Scalar 88 false, .gpr, .vzeroupper, .ret]
      else
        [.vbroadcastsd, .gpr, .canonNop, .vmovupdLoad, .vmulpd, .vmovupdLoad, .vaddpd, .vmovupdStore,
         .gpr, .vex128Scalar 89 false, .vex128Scalar 88 false, .gpr, .vzeroupper, .ret]
  | .dotF64 =>
      if useFma then
        [.vxorpdYmm, .gpr, .canonNop, .vmovupdLoad, .vmovupdLoad, .vfmadd231pd,
         .gpr, .vex128Scalar 88 false, .gpr, .vzeroupper, .ret]
      else
        [.vxorpdYmm, .gpr, .canonNop, .vmovupdLoad, .vmovupdLoad, .vmulpd,
         .vex128Scalar 88 false, .vex128Scalar 21 false, .vex128Scalar 88 false,
         .gpr, .vex128Scalar 89 false, .vex128Scalar 88 false, .gpr, .vzeroupper, .ret]

/-- Faithful model of `emit_avx2_f64_noncontract_kernel` (`x64_avx2_noncontract_vec.zed:244-278`). -/
def emitAvx2F64NoncontractKernel (kind : Avx2NcKind) (hf : HostFeatures)
    (cryptosafe : Bool) (allowApprox : Bool) : Except Avx2NcErr Avx2NcOut :=
  if cryptosafe then
    .error .cryptosafeViolation
  else if !hf.avx2 then
    .error .unsupportedFeature
  else
    let useFma := allowApprox && hf.fma && (kind == .axpyF64 || kind == .dotF64)
    let code := emitKernelStream kind useFma
    match verifyAvx2NcStream code useFma with
    | .error ve => .error ve
    | .ok stats =>
        .ok {
          kind := kind
          code := code
          usesFma := useFma
          strictIeee := !useFma
          hostFeatures := hf
          stats := stats
        }

/-- Faithful model of `lower_avx2_f64_noncontract_loop` (`x64_avx2_noncontract_vec.zed:282-338`). -/
def lowerAvx2F64NoncontractLoop (fn : IrFuncModel) (allowApprox : Bool) :
    Except Avx2NcErr Avx2NcOut :=
  if fn.cryptosafe then
    .error .cryptosafeViolation
  else if !fn.hostFeatures.avx2 then
    .error .unsupportedFeature
  else if fn.hasSecretTaint then
    .error .cryptosafeViolation
  else
    match fn.matchedLoop with
    | none => .error .noVectorizableLoop
    | some m =>
        if !m.strictIeee && !allowApprox then
          .error .fmaContractForbidden
        else
          emitAvx2F64NoncontractKernel m.kind fn.hostFeatures false allowApprox

/-! ### 6. Fail-Closed Theorems & Positive Emitter Soundness -/

/-- **Theorem 8 (`@cryptosafe` Fail-Closed Rejection):**
    Every `@cryptosafe` function is unconditionally rejected with `.cryptosafeViolation`,
    regardless of CPU features, matched loop kind, or `@approx` flag. -/
theorem lower_cryptosafe_fail_closed (fn : IrFuncModel) (allowApprox : Bool)
    (hcs : fn.cryptosafe = true) :
    lowerAvx2F64NoncontractLoop fn allowApprox = .error .cryptosafeViolation := by
  simp [lowerAvx2F64NoncontractLoop, hcs]

/-- **Theorem 9 (`#secret` Taint Fail-Closed Rejection):**
    Any function with `#secret` taint on an AVX2 host is rejected with `.cryptosafeViolation`. -/
theorem lower_secret_taint_fail_closed (fn : IrFuncModel) (allowApprox : Bool)
    (havx : fn.hostFeatures.avx2 = true) (hsec : fn.hasSecretTaint = true) :
    lowerAvx2F64NoncontractLoop fn allowApprox = .error .cryptosafeViolation := by
  unfold lowerAvx2F64NoncontractLoop
  cases fn.cryptosafe <;> simp [havx, hsec]

/-- **Theorem 10 (Missing AVX2 Feature Fail-Closed Rejection):** -/
theorem lower_missing_avx2_fail_closed (fn : IrFuncModel) (allowApprox : Bool)
    (hcs : fn.cryptosafe = false) (hnoavx : fn.hostFeatures.avx2 = false) :
    lowerAvx2F64NoncontractLoop fn allowApprox = .error .unsupportedFeature := by
  simp [lowerAvx2F64NoncontractLoop, hcs, hnoavx]

/-- **Theorem 11 (Non-Strict Loop Rejected Without `@approx`):** -/
theorem lower_nonstrict_without_approx_rejected (fn : IrFuncModel) (m : LoopMatch)
    (hcs : fn.cryptosafe = false) (havx : fn.hostFeatures.avx2 = true)
    (hsec : fn.hasSecretTaint = false) (hm : fn.matchedLoop = some m)
    (hns : m.strictIeee = false) :
    lowerAvx2F64NoncontractLoop fn false = .error .fmaContractForbidden := by
  simp [lowerAvx2F64NoncontractLoop, hcs, havx, hsec, hm, hns]

/-- **Theorem 12 (Every Emitted Kernel Passes Strict Verification with `vzeroupper`):**
    For every kernel class `kind` and every AVX2 host, `emitAvx2F64NoncontractKernel` in
    strict mode (`allowApprox = false`) succeeds, emits zero FMA instructions, sets
    `strictIeee = true`, and includes `vzeroupper` before `ret` (`vzeroupperCnt ≥ 1`). -/
theorem emitKernel_strict_verified (kind : Avx2NcKind) (fmaBit : Bool) :
    ∃ out : Avx2NcOut,
      emitAvx2F64NoncontractKernel kind ⟨true, fmaBit⟩ false false = .ok out ∧
      out.usesFma = false ∧
      out.strictIeee = true ∧
      out.stats.fmaCnt = 0 ∧
      out.stats.strictNoncontract = true ∧
      1 ≤ out.stats.vzeroupperCnt ∧
      (∀ ins ∈ out.code, isFmaInst ins = false) := by
  cases kind <;> cases fmaBit <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, by decide,
      (verifyAvx2NcStream_strict_no_fma _ _ rfl).2.2⟩

/-- **Theorem 13 (Strict Lowering Soundness Invariant):**
    Whenever `lowerAvx2F64NoncontractLoop fn false = .ok out`, `fn` is guaranteed non-cryptosafe,
    non-secret-tainted, AVX2-capable, and `out` is strictly non-contracting with zero FMA ops
    and at least one `vzeroupper` barrier. -/
theorem lower_strict_ok_invariants (fn : IrFuncModel) (out : Avx2NcOut)
    (hok : lowerAvx2F64NoncontractLoop fn false = .ok out) :
    fn.cryptosafe = false ∧
    fn.hasSecretTaint = false ∧
    fn.hostFeatures.avx2 = true ∧
    out.usesFma = false ∧
    out.strictIeee = true ∧
    out.stats.fmaCnt = 0 ∧
    out.stats.strictNoncontract = true ∧
    1 ≤ out.stats.vzeroupperCnt ∧
    (∀ ins ∈ out.code, isFmaInst ins = false) := by
  unfold lowerAvx2F64NoncontractLoop at hok
  cases hcs : fn.cryptosafe with
  | true => simp [hcs] at hok
  | false =>
      cases havx : fn.hostFeatures.avx2 with
      | false => simp [hcs, havx] at hok
      | true =>
          cases hsec : fn.hasSecretTaint with
          | true => simp [hcs, havx, hsec] at hok
          | false =>
              cases hm : fn.matchedLoop with
              | none => simp [hcs, havx, hsec, hm] at hok
              | some m =>
                  cases hst : m.strictIeee with
                  | false => simp [hcs, havx, hsec, hm, hst] at hok
                  | true =>
                      simp only [hcs, havx, hsec, hm, hst, Bool.false_eq_true, Bool.not_true,
                        Bool.false_and, ↓reduceIte] at hok
                      cases hhf : fn.hostFeatures with
                      | mk a f =>
                          rw [hhf] at havx hok
                          simp only at havx
                          subst havx
                          obtain ⟨out', heq, h1, h2, h3, h4, h5, h6⟩ :=
                            emitKernel_strict_verified m.kind f
                          rw [heq] at hok
                          injection hok with heqo
                          subst heqo
                          exact ⟨rfl, rfl, rfl, h1, h2, h3, h4, h5, h6⟩

/-! ### 7. Concrete Negative Counterexamples (Proving Every Precondition is Necessary) -/

/-- Exact integer-scaled arithmetic (`scale = 10`, truncating toward zero via `Int.tdiv`)
    modeling double rounding (`fadd (fmul a b) c`) vs. single-rounded FMA (`fma a b c`). -/
def truncScaledArith : FloatArith Int where
  zero := 0
  fadd := fun x y => x + y
  fsub := fun x y => x - y
  fmul := fun x y => Int.tdiv (x * y) 10
  fma  := fun a b c => Int.tdiv (a * b + c * 10) 10

/-- **Counterexample 1 (FMA Contraction Diverges from Strict IEEE-754 Without `@approx`):**
    With `a = 3, b = 3, c = -1` under `truncScaledArith` (representing `0.3 * 0.3 - 0.1`):
    - Strict `vmulpd + vaddpd`: `fmul 3 3 = 0`, then `fadd 0 (-1) = -1` (double rounding).
    - Contracted `vfmadd231pd`: `fma 3 3 (-1) = Int.tdiv (-1) 10 = 0 ≠ -1` (single rounding).
    `verifyAvx2NcStream` rejects the contracted stream with `.fmaContractForbidden`. -/
theorem neg_fma_contraction_diverges_and_is_rejected :
    let strictVal := truncScaledArith.fadd (truncScaledArith.fmul 3 3) (-1)
    let fmaVal    := truncScaledArith.fma 3 3 (-1)
    strictVal ≠ fmaVal ∧
      verifyAvx2NcStream [.vmovupdLoad, .vmovupdLoad, .vfmadd231pd, .vmovupdStore, .vzeroupper, .ret] false =
        .error .fmaContractForbidden :=
  ⟨by decide, rfl⟩

/-- Exact integer arithmetic instance used for aliasing & tail counterexamples. -/
def intArith : FloatArith Int where
  zero := 0
  fadd := (· + ·)
  fsub := (· - ·)
  fmul := (· * ·)
  fma  := fun a b c => a * b + c

/-- **Counterexample 2 (Forward-Overlap Aliasing `out = src + 1` Breaks Unguarded Vectorization):**
    When `outB = 1`, `xB = 0` (`outByte - srcByte = 8 ∈ (0, 32)`):
    - `aliasGuardPassesBytes 8 0 = false` (guard catches it!).
    - Unguarded `vecScaleStep` disagrees with 4 sequential scalar iterations at slot `2`.
    - Guarded `execGuardedAvx2Scale` falls back to scalar and matches exactly. -/
theorem neg_unguarded_forward_alias_diverges :
    let m0 : Mem Int := fun i => if i = 0 then 1 else 0
    aliasGuardPassesBytes (8 * 1) (8 * 0) = false ∧
      vecScaleStep intArith 1 0 2 0 m0 2 ≠
        runScalarLoop (scalarScaleStep intArith 1 0 2) 4 0 m0 2 ∧
      execGuardedAvx2Scale intArith 1 0 2 4 m0 2 =
        runScalarLoop (scalarScaleStep intArith 1 0 2) 4 0 m0 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [guardedAvx2Scale_eq_scalar]

/-- **Counterexample 3 (Dual Alias Guard Necessary for 3-Pointer Map):**
    Even when `out` is disjoint from `a` (`outB = 1`, `aB = 100`), if `out` forward-aliases
    `b` (`bB = 0`, byte delta `8`), unguarded `vecMap3Step` diverges from scalar at slot `2`,
    while `execGuardedAvx2Map3` catches it via the second alias guard and matches scalar. -/
theorem neg_3ptr_second_operand_alias_diverges :
    let m0 : Mem Int := fun i => if i = 0 then 1 else if 100 ≤ i then 1 else 0
    aliasGuardPassesBytes (8 * 1) (8 * 100) = true ∧
      aliasGuardPassesBytes (8 * 1) (8 * 0) = false ∧
      vecMap3Step intArith .add 1 100 0 0 m0 2 ≠
        runScalarLoop (scalarMap3Step intArith .add 1 100 0) 4 0 m0 2 ∧
      execGuardedAvx2Map3 intArith .add 1 100 0 4 m0 2 =
        runScalarLoop (scalarMap3Step intArith .add 1 100 0) 4 0 m0 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [guardedAvx2Map3_eq_scalar]

/-- **Counterexample 4 (Omitting `n % 4` Scalar Tail Fails on `n = 5`):**
    For `n = 5` (`n % 4 = 1 ≠ 0`), running only `5 / 4 = 1` vector iteration without the
    scalar tail leaves slot `4` untouched (`0 ≠ 10`), whereas `execGuardedAvx2Scale` computes
    the exact scalar result on slot `4`. -/
theorem neg_missing_scalar_tail_fails_n5 :
    let m0 : Mem Int := fun i => if i = 14 then 5 else 0
    let noTail := runVec4Loop (vecScaleStep intArith 0 10 2) (5 / 4) 0 m0
    noTail 4 ≠ runScalarLoop (scalarScaleStep intArith 0 10 2) 5 0 m0 4 ∧
      execGuardedAvx2Scale intArith 0 10 2 5 m0 4 =
        runScalarLoop (scalarScaleStep intArith 0 10 2) 5 0 m0 4 := by
  refine ⟨by decide, ?_⟩
  rw [guardedAvx2Scale_eq_scalar]

/-- **Counterexample 5 (Dirty YMM Exit Without `vzeroupper` Rejected):**
    Executing `vmulpd` + `vaddpd` and returning directly via `ret` without `vzeroupper`
    is rejected by `verifyAvx2NcStream` with `.invalidInst`. -/
theorem neg_dirty_ymm_ret_without_vzeroupper_rejected :
    verifyAvx2NcStream [.vmovupdLoad, .vmulpd, .vaddpd, .vmovupdStore, .ret] false =
      .error .invalidInst :=
  rfl

/-- **Counterexample 6 (`@cryptosafe` Rejected Even on Ideal AVX2+FMA Strict Loop):** -/
theorem neg_cryptosafe_ideal_loop_rejected :
    let fn : IrFuncModel := {
      cryptosafe := true
      hasSecretTaint := false
      hostFeatures := ⟨true, true⟩
      matchedLoop := some ⟨.axpyF64, true⟩
    }
    lowerAvx2F64NoncontractLoop fn false = .error .cryptosafeViolation ∧
      lowerAvx2F64NoncontractLoop fn true = .error .cryptosafeViolation :=
  ⟨rfl, rfl⟩

/-! ### 8. Master End-to-End Soundness Theorem -/

/-- **Master Theorem (`x64_live_avx2_ymm_4xf64_noncontract_sound`):**
    Bundles all five verification obligations for live 256-bit AVX2 `ymm` 4×`f64`
    non-contracting loop vectorization:
    1. Guarded AVX2 AXPY, Scale, 3-pointer Map, and Strict Dot Product are bit-for-bit
       identical to sequential scalar execution for ALL `n : Nat` (including `n % 4 ≠ 0`)
       and ALL pointer configurations under ANY `FloatArith F`.
    2. Strict lowering (`allowApprox = false`) guarantees `usesFma = false`, `strictIeee = true`,
       zero FMA3 instructions, and `vzeroupperCnt ≥ 1` before `ret`.
    3. `@cryptosafe` functions are unconditionally rejected fail-closed with `.cryptosafeViolation`. -/
theorem x64_live_avx2_ymm_4xf64_noncontract_sound
    {F : Type} (fa : FloatArith F)
    (outB aB bB : Int) (alpha : F) (op : MapBinOp) (n : Nat) (m : Mem F)
    (fn : IrFuncModel) :
    execGuardedAvx2Axpy fa outB aB alpha n m =
      runScalarLoop (scalarAxpyStep fa outB aB alpha) n 0 m ∧
    execGuardedAvx2Scale fa outB aB alpha n m =
      runScalarLoop (scalarScaleStep fa outB aB alpha) n 0 m ∧
    execGuardedAvx2Map3 fa op outB aB bB n m =
      runScalarLoop (scalarMap3Step fa op outB aB bB) n 0 m ∧
    execStrictAvx2Dot fa aB bB m n =
      runScalarLoop (scalarDotStep fa aB bB m) n 0 fa.zero ∧
    (∀ out, lowerAvx2F64NoncontractLoop fn false = .ok out →
      out.usesFma = false ∧ out.strictIeee = true ∧
      out.stats.fmaCnt = 0 ∧ 1 ≤ out.stats.vzeroupperCnt ∧
      ∀ ins ∈ out.code, isFmaInst ins = false) ∧
    (fn.cryptosafe = true →
      ∀ allowApprox, lowerAvx2F64NoncontractLoop fn allowApprox = .error .cryptosafeViolation) := by
  refine ⟨guardedAvx2Axpy_eq_scalar fa outB aB alpha n m,
          guardedAvx2Scale_eq_scalar fa outB aB alpha n m,
          guardedAvx2Map3_eq_scalar fa op outB aB bB n m,
          strictAvx2Dot_eq_scalar fa aB bB m n,
          ?_,
          fun hcs allowApprox => lower_cryptosafe_fail_closed fn allowApprox hcs⟩
  intro out hok
  obtain ⟨_, _, _, h1, h2, h3, _, h5, h6⟩ := lower_strict_ok_invariants fn out hok
  exact ⟨h1, h2, h3, h5, h6⟩

end X64LiveAvx2Ymm4xF64NonContractSound

#print axioms X64LiveAvx2Ymm4xF64NonContractSound.aliasGuardPassesBytes_iff_noForwardIntraVecAlias
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.guardedAvx2Axpy_eq_scalar
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.guardedAvx2Scale_eq_scalar
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.guardedAvx2Map3_eq_scalar
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.strictAvx2Dot_eq_scalar
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.verifyAvx2NcStream_strict_no_fma
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.verifyNcLoop_dirty_requires_vzeroupper
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.lower_cryptosafe_fail_closed
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.lower_strict_ok_invariants
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.neg_fma_contraction_diverges_and_is_rejected
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.neg_unguarded_forward_alias_diverges
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.neg_3ptr_second_operand_alias_diverges
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.neg_missing_scalar_tail_fails_n5
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.neg_dirty_ymm_ret_without_vzeroupper_rejected
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.neg_cryptosafe_ideal_loop_rejected
#print axioms X64LiveAvx2Ymm4xF64NonContractSound.x64_live_avx2_ymm_4xf64_noncontract_sound
