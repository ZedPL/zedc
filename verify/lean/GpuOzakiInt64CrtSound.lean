/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  GPU Ozaki Scheme II Signed `int64_t` K-Loop Accumulator Non-Overflow (`K <= 2^48`),
  Signed `int32_t` Overflow Counterexample (`K = 131072`), Modular Residue Preservation,
  `INT64_MIN`-Safe Unsigned Euclidean Reduction, Pairwise-Coprime CRT Uniqueness,
  and End-to-End Ozaki II INT8 CRT Reconstruction Soundness.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GpuOzakiInt64CrtSound.lean
  Mirrors:
    - `zed/backend/gpu_full/spirv_emit.zed`
        (`spv_emit_ozaki_residue_gemm_glsl`: `int64_t acc = 0l`,
         `acc += int64_t(tileA[ly][k]) * int64_t(tileB[k][lx])`,
         `INT64_MIN`-safe unsigned Euclidean modulo)
    - `zed/backend/gpu_full/cuda_ozaki_emit.zed`
        (`zed_ozaki2_crt_gemm_f64`: INT8 CRT residue GEMM & Garner reconstruction)
    - `zed/backend/approx_quant/ozaki_ii.zed`
        (`ozaki_int8_moduli_16`, `ozaki_dot_int8_exact`, `ozaki_garner_reconstruct`)
    - `zed/backend/gpu_verify/ozaki_cert.zed`
        (`ozaki_cert_moduli_for`, `ozaki_cert_verify_table`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero warnings):

    Part 1 — Signed `int8` Slice, `int32_t`, and `int64_t` Domains & Product Bound (`|a*b| <= 16384`)
    Part 2 — K-Term Dot-Product Accumulation: `int64_t` Non-Overflow for all `K <= 2^48`
             (and every prefix `t <= K`) & Exact `int32_t` Overflow Counterexample at `K = 131072`
    Part 3 — Modular Residue Preservation (`(sum a_k*b_k) mod m = (sum (a_k mod m)*(b_k mod m)) mod m`),
             Centered Signed INT8 Slices (`[-floor(m/2), floor(m/2)]`), and `spirv_emit` Unsigned Emod
    Part 4 — Pairwise Coprimality & Chinese Remainder Theorem (CRT) Uniqueness (Modular,
             Standard `[0, M)`, and Symmetric Signed `2*|x| < M` Forms) + Non-Coprime Counterexample
    Part 5 — End-to-End Ozaki II INT64 CRT Soundness Composition, Concrete 16-Prime Table Witness,
             and Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/GpuOzakiInt64CrtSound.lean
-/

namespace ZedVerify.GpuOzakiInt64CrtSound

/-! ============================================================================
    Part 1: Signed `int8`, `int32`, and `int64` Domains & Per-Term Product Bound
    ============================================================================ -/

/-- Minimum signed 8-bit integer (`-2^7 = -128`). -/
def INT8_MIN : Int := -128

/-- Maximum signed 8-bit integer (`2^7 - 1 = 127`). -/
def INT8_MAX : Int := 127

/-- Maximum absolute magnitude of a signed 8-bit integer (`|-128| = 128`). -/
def INT8_ABS_MAX : Int := 128

/-- Maximum absolute magnitude of the product of two signed 8-bit operands (`128 * 128 = 16384`). -/
def PROD_MAX : Int := 16384

/-- Minimum signed 32-bit integer (`-2^31`). -/
def INT32_MIN : Int := -2147483648

/-- Maximum signed 32-bit integer (`2^31 - 1`). -/
def INT32_MAX : Int := 2147483647

/-- Minimum signed 64-bit integer (`-2^63`). -/
def INT64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def INT64_MAX : Int := 9223372036854775807

/-- Guaranteed safe K-loop length for signed `int64_t` accumulation (`2^48`). -/
def K_MAX_I64_SAFE : Nat := 281474976710656

/-- Tight maximum K-loop length for signed `int64_t` accumulation (`2^49 - 1`). -/
def K_MAX_I64_TIGHT : Nat := 562949953421311

/-- Minimum K-loop length at which signed `int32_t` overflows (`2^17 = 131072`). -/
def K_OVERFLOW_I32 : Nat := 131072

/-- Predicate: `x` lies in the symmetric slice interval `|x| <= 128`. -/
def inInt8Slice (x : Int) : Prop := -INT8_ABS_MAX ≤ x ∧ x ≤ INT8_ABS_MAX

/-- Predicate: `x` is a representable two's-complement signed `int8_t` (`[-128, 127]`). -/
def inSignedInt8 (x : Int) : Prop := INT8_MIN ≤ x ∧ x ≤ INT8_MAX

/-- Predicate: `x` is a representable two's-complement signed `int32_t` (`[-2^31, 2^31 - 1]`). -/
def inInt32 (x : Int) : Prop := INT32_MIN ≤ x ∧ x ≤ INT32_MAX

/-- Predicate: `x` is a representable two's-complement signed `int64_t` (`[-2^63, 2^63 - 1]`). -/
def inInt64 (x : Int) : Prop := INT64_MIN ≤ x ∧ x ≤ INT64_MAX

theorem inSignedInt8_implies_slice {x : Int} (hx : inSignedInt8 x) : inInt8Slice x := by
  unfold inSignedInt8 INT8_MIN INT8_MAX at hx
  unfold inInt8Slice INT8_ABS_MAX
  omega

theorem natAbs_le_iff_bounds (x : Int) (b : Nat) :
    x.natAbs ≤ b ↔ -(b : Int) ≤ x ∧ x ≤ (b : Int) := by
  omega

/-- Key constant identities verifying our named bounds match powers of two. -/
theorem power_of_two_identities :
    INT8_ABS_MAX = 2 ^ 7 ∧
    PROD_MAX = 2 ^ 14 ∧
    INT32_MIN = -(2 ^ 31) ∧
    INT32_MAX = 2 ^ 31 - 1 ∧
    INT64_MIN = -(2 ^ 63) ∧
    INT64_MAX = 2 ^ 63 - 1 ∧
    (K_MAX_I64_SAFE : Int) = 2 ^ 48 ∧
    (K_OVERFLOW_I32 : Int) = 2 ^ 17 := by
  decide

/-- Auxiliary product bound: if `-B <= a <= B` and `-B <= b <= B` (for `B >= 0`),
    then `-B^2 <= a * b <= B^2`. -/
theorem mul_abs_le_sq {a b B : Int}
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B) :
    -(B * B) ≤ a * b ∧ a * b ≤ B * B := by
  have h1 : (B - a) * (B - b) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : (B + a) * (B + b) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h3 : (B - a) * (B + b) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h4 : (B + a) * (B - b) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hsum1 : (B - a) * (B - b) + (B + a) * (B + b) = 2 * (B * B + a * b) := by
    have e1 : (B - a) * (B - b) = B * B - B * b - a * B + a * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : (B + a) * (B + b) = B * B + B * b + a * B + a * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    omega
  have hsum2 : (B - a) * (B + b) + (B + a) * (B - b) = 2 * (B * B - a * b) := by
    have e3 : (B - a) * (B + b) = B * B + B * b - a * B - a * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    have e4 : (B + a) * (B - b) = B * B - B * b + a * B - a * b := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    omega
  have hlow : 0 ≤ B * B + a * b := by omega
  have hhigh : 0 ≤ B * B - a * b := by omega
  exact ⟨by omega, by omega⟩

/-- Per-term product bound: for any signed `int8` operand slices `|a| <= 128` and `|b| <= 128`,
    the product satisfies `|a * b| <= 16384` (both in signed interval and `natAbs` forms). -/
theorem int8_prod_bounds {a b : Int}
    (ha : inInt8Slice a) (hb : inInt8Slice b) :
    -PROD_MAX ≤ a * b ∧ a * b ≤ PROD_MAX := by
  have h := mul_abs_le_sq ha hb
  have hsq : INT8_ABS_MAX * INT8_ABS_MAX = PROD_MAX := by decide
  rw [hsq] at h
  exact h

theorem int8_prod_natAbs_le {a b : Int}
    (ha : a.natAbs ≤ 128) (hb : b.natAbs ≤ 128) :
    (a * b).natAbs ≤ 16384 := by
  have ha' : inInt8Slice a := by unfold inInt8Slice INT8_ABS_MAX; omega
  have hb' : inInt8Slice b := by unfold inInt8Slice INT8_ABS_MAX; omega
  have h := int8_prod_bounds ha' hb'
  unfold PROD_MAX at h
  omega

/-- Tightness witness: `(-128) * (-128) = 16384` achieves `PROD_MAX` with valid signed `int8` inputs. -/
theorem int8_prod_bound_tight :
    inSignedInt8 (-128) ∧ ((-128 : Int) * (-128) = PROD_MAX) := by
  unfold inSignedInt8 INT8_MIN INT8_MAX PROD_MAX
  omega

/-! ============================================================================
    Part 2: K-Term Dot-Product Accumulation — `int64_t` Non-Overflow for `K <= 2^48`
            and Exact `int32_t` Overflow Counterexample at `K = 131072`
    ============================================================================ -/

/-- Exact arbitrary-precision `K`-term dot product `sum_{k=0}^{K-1} a(k) * b(k)`. -/
def dotSum : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k + 1, a, b => dotSum k a b + a k * b k

/-- Exact arbitrary-precision dot product over a list of `(a_k, b_k)` operand pairs. -/
def dotList : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + dotList rest

theorem dotSum_zero (a b : Nat → Int) : dotSum 0 a b = 0 := rfl

theorem dotSum_succ (k : Nat) (a b : Nat → Int) :
    dotSum (k + 1) a b = dotSum k a b + a k * b k := rfl

/-- Constant-sequence dot product evaluates to `K * (c * d)`. -/
theorem dotSum_const (K : Nat) (c d : Int) :
    dotSum K (fun _ => c) (fun _ => d) = (K : Int) * (c * d) := by
  induction K with
  | zero => simp [dotSum]
  | succ k ih =>
    rw [dotSum_succ, ih]
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]

/-- Inductive magnitude bound: accumulating `K` products of signed `int8` slices (`|a_k|, |b_k| <= 128`)
    yields `|dotSum K a b| <= K * 16384`. -/
theorem dotSum_bounds (K : Nat) (a b : Nat → Int)
    (h : ∀ k, k < K → inInt8Slice (a k) ∧ inInt8Slice (b k)) :
    -((K : Int) * PROD_MAX) ≤ dotSum K a b ∧ dotSum K a b ≤ (K : Int) * PROD_MAX := by
  induction K with
  | zero =>
    simp [dotSum]
  | succ k ih =>
    have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hcur := h k (Nat.lt_succ_self k)
    have hprod := int8_prod_bounds hcur.1 hcur.2
    rw [dotSum_succ]
    have hsucc : ((k + 1 : Nat) : Int) * PROD_MAX = (k : Int) * PROD_MAX + PROD_MAX := by
      have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hs, Int.add_mul, Int.one_mul]
    rw [hsucc]
    omega

/-- List-based magnitude bound: for any list `xs` of signed `int8` slice pairs,
    `|dotList xs| <= xs.length * 16384`. -/
theorem dotList_bounds (xs : List (Int × Int))
    (h : ∀ p ∈ xs, inInt8Slice p.1 ∧ inInt8Slice p.2) :
    -((xs.length : Int) * PROD_MAX) ≤ dotList xs ∧
      dotList xs ≤ (xs.length : Int) * PROD_MAX := by
  induction xs with
  | nil => simp [dotList]
  | cons p rest ih =>
    have hp := h p (List.mem_cons_self ..)
    have hprod := int8_prod_bounds hp.1 hp.2
    have hrest := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [dotList, List.length_cons]
    have hs : ((rest.length + 1 : Nat) : Int) * PROD_MAX =
        (rest.length : Int) * PROD_MAX + PROD_MAX := by
      have h1 : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hs]
    omega

/-- Main `int64_t` non-overflow theorem (full `K <= 2^48`):
    Accumulating `K <= 2^48` products of signed `int8` slices (`|a_k|, |b_k| <= 128`)
    NEVER overflows signed `int64_t` (`[-2^63, 2^63 - 1]`). In fact, the sum stays
    within `[-2^62, 2^62]`, leaving a 2x headroom below `INT64_MAX`. -/
theorem int64_dotSum_no_overflow (K : Nat) (a b : Nat → Int)
    (hK : K ≤ K_MAX_I64_SAFE)
    (h : ∀ k, k < K → inInt8Slice (a k) ∧ inInt8Slice (b k)) :
    inInt64 (dotSum K a b) := by
  have hb := dotSum_bounds K a b h
  unfold inInt64 INT64_MIN INT64_MAX
  unfold K_MAX_I64_SAFE at hK
  unfold PROD_MAX at hb
  omega

/-- Stronger step-by-step prefix invariant: for every `K <= 2^48` and EVERY intermediate
    iteration `t <= K` of the GPU K-loop, the running `int64_t` accumulator `dotSum t a b`
    stays strictly inside `[-2^63, 2^63 - 1]` — zero intermediate or final overflow. -/
theorem int64_dotSum_all_prefixes_no_overflow (K : Nat) (a b : Nat → Int)
    (hK : K ≤ K_MAX_I64_SAFE)
    (h : ∀ k, k < K → inInt8Slice (a k) ∧ inInt8Slice (b k)) :
    ∀ t, t ≤ K → inInt64 (dotSum t a b) := by
  intro t ht
  exact int64_dotSum_no_overflow t a b (Nat.le_trans ht hK)
    (fun k hk => h k (Nat.lt_of_lt_of_le hk ht))

/-- Tight `int64_t` non-overflow theorem: `int64_t` actually remains overflow-free
    all the way up to `K <= 2^49 - 1` (`562949953421311`). -/
theorem int64_dotSum_no_overflow_tight (K : Nat) (a b : Nat → Int)
    (hK : K ≤ K_MAX_I64_TIGHT)
    (h : ∀ k, k < K → inInt8Slice (a k) ∧ inInt8Slice (b k)) :
    inInt64 (dotSum K a b) := by
  have hb := dotSum_bounds K a b h
  unfold inInt64 INT64_MIN INT64_MAX
  unfold K_MAX_I64_TIGHT at hK
  unfold PROD_MAX at hb
  omega

/-- List version of `int64_t` non-overflow for `xs.length <= 2^48`. -/
theorem int64_dotList_no_overflow (xs : List (Int × Int))
    (hK : xs.length ≤ K_MAX_I64_SAFE)
    (h : ∀ p ∈ xs, inInt8Slice p.1 ∧ inInt8Slice p.2) :
    inInt64 (dotList xs) := by
  have hb := dotList_bounds xs h
  unfold inInt64 INT64_MIN INT64_MAX
  unfold K_MAX_I64_SAFE at hK
  unfold PROD_MAX at hb
  omega

/-- Constructive `int32_t` overflow counterexample at `K = 131072` (`2^17`):
    Taking `a_k = -128` and `b_k = -128` (valid signed `int8_t` slices) yields
    `dotSum 131072 a b = 2147483648 = 2^31 = INT32_MAX + 1`, which overflows `int32_t`,
    while remaining safely inside `int64_t`. -/
theorem int32_overflow_counterexample_at_131072 :
    ∃ a b : Nat → Int,
      (∀ k, inSignedInt8 (a k) ∧ inSignedInt8 (b k)) ∧
      (∀ k, inInt8Slice (a k) ∧ inInt8Slice (b k)) ∧
      dotSum K_OVERFLOW_I32 a b = 2147483648 ∧
      ¬ inInt32 (dotSum K_OVERFLOW_I32 a b) ∧
      inInt64 (dotSum K_OVERFLOW_I32 a b) := by
  refine ⟨fun _ => -128, fun _ => -128, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; dsimp only; unfold inSignedInt8 INT8_MIN INT8_MAX; omega
  · intro _; dsimp only; unfold inInt8Slice INT8_ABS_MAX; omega
  · rw [dotSum_const]; decide
  · rw [dotSum_const]; unfold inInt32 INT32_MIN INT32_MAX K_OVERFLOW_I32; omega
  · rw [dotSum_const]; unfold inInt64 INT64_MIN INT64_MAX K_OVERFLOW_I32; omega

/-- Tightness of the `int32_t` threshold: for all `K <= 131071` (`2^17 - 1`),
    `int32_t` accumulation does NOT overflow, proving `K = 131072` is the exact
    minimum inner dimension where `int32_t` fails. -/
theorem int32_dotSum_safe_below_131072 (K : Nat) (a b : Nat → Int)
    (hK : K < K_OVERFLOW_I32)
    (h : ∀ k, k < K → inInt8Slice (a k) ∧ inInt8Slice (b k)) :
    inInt32 (dotSum K a b) := by
  have hb := dotSum_bounds K a b h
  unfold inInt32 INT32_MIN INT32_MAX
  unfold K_OVERFLOW_I32 at hK
  unfold PROD_MAX at hb
  omega

/-- Two's-complement 32-bit signed wrapping model (`wrapInt32`). -/
def wrapInt32 (x : Int) : Int :=
  let r := (x + 2147483648) % 4294967296
  r - 2147483648

/-- Negative control: `int32_t` wrapping at `K = 131072` silently corrupts the Ozaki II
    CRT residue modulo `251` (the largest Ozaki II INT8 prime modulus). -/
theorem int32_wrapping_corrupts_ozaki_residue_mod_251 :
    let exact := dotSum K_OVERFLOW_I32 (fun _ => -128) (fun _ => -128)
    wrapInt32 exact = -2147483648 ∧
    wrapInt32 exact % 251 ≠ exact % 251 := by
  dsimp only
  rw [dotSum_const]
  decide

/-! ============================================================================
    Part 3: Modular Residue Preservation, Centered INT8 Slices,
            and `spirv_emit` Unsigned Euclidean Modulo Soundness
    ============================================================================ -/

/-- Exact modular residue preservation for `dotSum`:
    `(sum_k (a_k * b_k)) % m = (sum_k ((a_k % m) * (b_k % m))) % m`. -/
theorem dotSum_mod_preservation (K : Nat) (a b : Nat → Int) (m : Int) :
    dotSum K a b % m = dotSum K (fun k => a k % m) (fun k => b k % m) % m := by
  induction K with
  | zero =>
    simp [dotSum]
  | succ k ih =>
    rw [dotSum_succ, dotSum_succ]
    rw [Int.add_emod, ih, Int.mul_emod]
    rw [← Int.add_emod]

/-- List version of modular residue preservation:
    `(dotList xs) % m = (dotList (xs.map fun (a, b) => (a % m, b % m))) % m`. -/
theorem dotList_mod_preservation (xs : List (Int × Int)) (m : Int) :
    dotList xs % m = dotList (xs.map fun p => (p.1 % m, p.2 % m)) % m := by
  induction xs with
  | nil => simp [dotList]
  | cons p rest ih =>
    simp only [dotList, List.map_cons]
    rw [Int.add_emod, Int.mul_emod, ih]
    rw [← Int.add_emod]

/-- Generalized congruence preservation: if two pairs of operand sequences agree modulo `m`
    on every index `k < K` (for example, arbitrary integers vs. their centered signed `int8`
    residues in `[-floor(m/2), floor(m/2)]`), their dot products agree modulo `m`. -/
theorem dotSum_congr_mod (K : Nat) (a b a' b' : Nat → Int) (m : Int)
    (ha : ∀ k, k < K → a k % m = a' k % m)
    (hb : ∀ k, k < K → b k % m = b' k % m) :
    dotSum K a b % m = dotSum K a' b' % m := by
  induction K with
  | zero =>
    simp [dotSum]
  | succ k ih =>
    rw [dotSum_succ, dotSum_succ]
    have hprev := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
                     (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    have hak := ha k (Nat.lt_succ_self k)
    have hbk := hb k (Nat.lt_succ_self k)
    rw [Int.add_emod, hprev, Int.mul_emod, hak, hbk, ← Int.mul_emod, ← Int.add_emod]

/-- Centered signed residue of `x` modulo `m > 0`: maps `x % m ∈ [0, m - 1]` into
    `[-floor(m/2), floor(m/2)]`. For `2 <= m <= 255`, this always fits in signed `int8_t`. -/
def centerMod (x : Int) (m : Nat) : Int :=
  let r := x % (m : Int)
  if 2 * r > (m : Int) then r - (m : Int) else r

theorem centerMod_congr (x : Int) (m : Nat) :
    centerMod x m % (m : Int) = x % (m : Int) := by
  unfold centerMod
  dsimp only
  split
  · have hsub : (x % (m : Int) - (m : Int)) % (m : Int) = (x % (m : Int)) % (m : Int) := by
      rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    rw [hsub, Int.emod_emod]
  · rw [Int.emod_emod]

/-- For every Ozaki II modulus `2 <= m <= 255`, the centered residue `centerMod x m`
    fits in signed `int8_t` (`[-128, 127]`) and hence satisfies `|centerMod x m| <= 128`. -/
theorem centerMod_in_signed_int8 (x : Int) (m : Nat) (hm_lo : 2 ≤ m) (hm_hi : m ≤ 255) :
    inSignedInt8 (centerMod x m) := by
  unfold centerMod inSignedInt8 INT8_MIN INT8_MAX
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hr_lo : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have hr_hi : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x hm_pos
  dsimp only
  split <;> omega

theorem centerMod_in_int8_slice (x : Int) (m : Nat) (hm_lo : 2 ≤ m) (hm_hi : m ≤ 255) :
    inInt8Slice (centerMod x m) :=
  inSignedInt8_implies_slice (centerMod_in_signed_int8 x m hm_lo hm_hi)

/-- `INT64_MIN`-safe unsigned Euclidean modulo mirroring `zed/backend/gpu_full/spirv_emit.zed`:
    ```glsl
    uint64_t mag = (acc < 0l) ? (uint64_t(0) - uint64_t(acc)) : uint64_t(acc);
    uint64_t rem = mag % um;
    uint64_t out_v = (acc < 0l && rem != uint64_t(0)) ? (um - rem) : rem;
    ```
    Notice `acc.natAbs` equals `|acc|` even at `acc = INT64_MIN = -2^63` without signed negation UB. -/
def spirvUnsignedEmod (acc : Int) (m : Nat) : Nat :=
  let mag := acc.natAbs
  let rem := mag % m
  if acc < 0 && rem != 0 then m - rem else rem

/-- Soundness of `spirvUnsignedEmod`: for EVERY integer `acc` (including `INT64_MIN`) and
    every positive modulus `m > 0`, `spirvUnsignedEmod acc m` equals the mathematical
    Euclidean residue `acc % m` in `[0, m - 1]`. -/
theorem spirvUnsignedEmod_sound (acc : Int) (m : Nat) (hm : 0 < m) :
    (spirvUnsignedEmod acc m : Int) = acc % (m : Int) := by
  unfold spirvUnsignedEmod
  dsimp only
  have hrem_lt : acc.natAbs % m < m := Nat.mod_lt _ hm
  by_cases hneg : acc < 0
  · have habs : (acc.natAbs : Int) = -acc := by omega
    have hdiv : (acc.natAbs : Int) = ((acc.natAbs / m : Nat) : Int) * (m : Int) +
        ((acc.natAbs % m : Nat) : Int) := by
      have hn := Nat.div_add_mod acc.natAbs m
      have hmul : m * (acc.natAbs / m) = (acc.natAbs / m) * m := Nat.mul_comm _ _
      omega
    by_cases hrem0 : acc.natAbs % m = 0
    · have hcond : (decide (acc < 0) && (acc.natAbs % m != 0)) = false := by
        simp [hneg, hrem0]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, hrem0]
      have hacc_eq : acc = (-((acc.natAbs / m : Nat) : Int)) * (m : Int) := by
        rw [hrem0] at hdiv
        have h1 : -acc = ((acc.natAbs / m : Nat) : Int) * (m : Int) := by omega
        have h2 : (-((acc.natAbs / m : Nat) : Int)) * (m : Int) =
            -(((acc.natAbs / m : Nat) : Int) * (m : Int)) := Int.neg_mul _ _
        omega
      have hrhs : acc % (m : Int) = 0 := by
        rw [hacc_eq, Int.mul_emod_left]
      omega
    · have hcond : (decide (acc < 0) && (acc.natAbs % m != 0)) = true := by
        simp [hneg, hrem0]
      rw [hcond]
      simp only [↓reduceIte]
      have hcast : ((m - acc.natAbs % m : Nat) : Int) = (m : Int) - ((acc.natAbs % m : Nat) : Int) := by
        omega
      rw [hcast]
      have hacc_eq : acc = (-((acc.natAbs / m : Nat) : Int) - 1) * (m : Int) +
          ((m : Int) - ((acc.natAbs % m : Nat) : Int)) := by
        have h1 : (-((acc.natAbs / m : Nat) : Int) - 1) * (m : Int) =
            -(((acc.natAbs / m : Nat) : Int) * (m : Int)) - (m : Int) := by
          rw [Int.sub_mul, Int.neg_mul, Int.one_mul]
        omega
      have hlo : 0 ≤ (m : Int) - ((acc.natAbs % m : Nat) : Int) := by omega
      have hhi : (m : Int) - ((acc.natAbs % m : Nat) : Int) < (m : Int) := by omega
      have hstep1 : acc % (m : Int) =
          (((-((acc.natAbs / m : Nat) : Int) - 1) * (m : Int)) +
            ((m : Int) - ((acc.natAbs % m : Nat) : Int))) % (m : Int) :=
        congrArg (fun z => z % (m : Int)) hacc_eq
      have hrhs : acc % (m : Int) = (m : Int) - ((acc.natAbs % m : Nat) : Int) := by
        rw [hstep1, Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
        exact Int.emod_eq_of_lt hlo hhi
      exact hrhs.symm
  · have hcond : (decide (acc < 0) && (acc.natAbs % m != 0)) = false := by
      simp [hneg]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have habs : (acc.natAbs : Int) = acc := by omega
    have hrhs : acc % (m : Int) = (acc.natAbs : Int) % (m : Int) :=
      congrArg (fun z => z % (m : Int)) habs.symm
    rw [hrhs, ← Int.natCast_emod]

/-! ============================================================================
    Part 4: Pairwise Coprimality & Chinese Remainder Theorem (CRT) Uniqueness
    ============================================================================ -/

/-- Product of a list of natural-number moduli (`M = prod_{m in ms} m`). -/
def modProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * modProd ms

/-- Pairwise coprimality of a list of moduli: `gcd(m_i, m_j) = 1` for all `i < j`. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | m :: ms => (∀ m' ∈ ms, Nat.gcd m m' = 1) ∧ PairwiseCoprime ms

/-- Executable boolean decision procedure for `PairwiseCoprime`. -/
def pairwiseCoprimeBool : List Nat → Bool
  | [] => true
  | m :: ms => ms.all (fun m' => Nat.gcd m m' == 1) && pairwiseCoprimeBool ms

theorem pairwiseCoprimeBool_sound (ms : List Nat) :
    pairwiseCoprimeBool ms = true → PairwiseCoprime ms := by
  induction ms with
  | nil => intro _; trivial
  | cons m rest ih =>
    intro h
    simp only [pairwiseCoprimeBool, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih h.2⟩

theorem modProd_pos (ms : List Nat) (hpos : ∀ m ∈ ms, 0 < m) : 0 < modProd ms := by
  induction ms with
  | nil => simp [modProd]
  | cons m rest ih =>
    simp only [modProd]
    have hm : 0 < m := hpos m (List.mem_cons_self ..)
    have hr : 0 < modProd rest := ih (fun x hx => hpos x (List.mem_cons_of_mem m hx))
    exact Nat.mul_pos hm hr

/-- Euclid's lemma for coprime natural numbers: if `gcd a b = 1` and `a ∣ b * c`, then `a ∣ c`. -/
theorem coprime_dvd_of_dvd_mul_left {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

/-- If `gcd a b = 1` and `gcd a c = 1`, then `gcd a (b * c) = 1`. -/
theorem coprime_mul_right {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  have hd_a : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
  have hd_bc : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hdb : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have h1 : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a (b * c) := Nat.gcd_dvd_left _ b
    have h2 : Nat.gcd (Nat.gcd a (b * c)) b ∣ a := Nat.dvd_trans h1 hd_a
    have h3 : Nat.gcd (Nat.gcd a (b * c)) b ∣ b := Nat.gcd_dvd_right _ b
    have h4 : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b := Nat.dvd_gcd h2 h3
    rw [hb] at h4
    exact Nat.dvd_one.mp h4
  have hd_c : Nat.gcd a (b * c) ∣ c := coprime_dvd_of_dvd_mul_left hdb hd_bc
  have hd_ac : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd hd_a hd_c
  rw [hc] at hd_ac
  exact Nat.dvd_one.mp hd_ac

/-- If `gcd a b = 1`, `a ∣ n`, and `b ∣ n`, then `a * b ∣ n`. -/
theorem mul_dvd_of_coprime_nat {a b n : Nat}
    (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) : a * b ∣ n := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := by
    have hcop' : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hcop
    exact coprime_dvd_of_dvd_mul_left hcop' hb
  rcases hbk with ⟨q, rfl⟩
  exact ⟨q, by rw [Nat.mul_assoc]⟩

/-- Integer version: if `gcd a b = 1`, `(a : Int) ∣ z`, and `(b : Int) ∣ z`, then `(a * b : Int) ∣ z`. -/
theorem mul_dvd_of_coprime_int {a b : Nat} {z : Int}
    (hcop : Nat.gcd a b = 1) (ha : (a : Int) ∣ z) (hb : (b : Int) ∣ z) :
    ((a * b : Nat) : Int) ∣ z := by
  have ha_nat : a ∣ z.natAbs := Int.ofNat_dvd_left.mp ha
  have hb_nat : b ∣ z.natAbs := Int.ofNat_dvd_left.mp hb
  have hab_nat : a * b ∣ z.natAbs := mul_dvd_of_coprime_nat hcop ha_nat hb_nat
  exact Int.ofNat_dvd_left.mpr hab_nat

/-- If `m` is coprime to every element of `ms`, then `m` is coprime to `modProd ms`. -/
theorem coprime_modProd {m : Nat} {ms : List Nat}
    (h : ∀ m' ∈ ms, Nat.gcd m m' = 1) : Nat.gcd m (modProd ms) = 1 := by
  induction ms with
  | nil => simp [modProd]
  | cons m' rest ih =>
    simp only [modProd]
    have hm' : Nat.gcd m m' = 1 := h m' (List.mem_cons_self ..)
    have hrest : Nat.gcd m (modProd rest) = 1 :=
      ih (fun x hx => h x (List.mem_cons_of_mem m' hx))
    exact coprime_mul_right hm' hrest

/-- Characterization of congruence modulo `m > 0` via integer divisibility. -/
theorem int_dvd_sub_iff_emod_eq (x y : Int) (m : Nat) (hm : 0 < m) :
    (m : Int) ∣ (x - y) ↔ x % (m : Int) = y % (m : Int) := by
  have hm_pos : (0 : Int) < (m : Int) := by omega
  constructor
  · intro ⟨k, hk⟩
    have hx : x = y + (m : Int) * k := by omega
    rw [hx, Int.add_mul_emod_self_left]
  · intro hmod
    have hsub : (x - y) % (m : Int) = 0 := by
      rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hsub

/-- Divisibility form of CRT uniqueness: if `ms` are pairwise coprime and `(m : Int) ∣ z`
    for every `m ∈ ms`, then `(modProd ms : Int) ∣ z`. -/
theorem crt_dvd_of_pairwise_coprime (ms : List Nat) (z : Int)
    (hcp : PairwiseCoprime ms)
    (hdvd : ∀ m ∈ ms, (m : Int) ∣ z) :
    (modProd ms : Int) ∣ z := by
  induction ms with
  | nil =>
    simp [modProd]
  | cons m rest ih =>
    simp only [modProd]
    have hcop_prod : Nat.gcd m (modProd rest) = 1 := coprime_modProd hcp.1
    have hm_dvd : (m : Int) ∣ z := hdvd m (List.mem_cons_self ..)
    have hrest_dvd : (modProd rest : Int) ∣ z :=
      ih hcp.2 (fun x hx => hdvd x (List.mem_cons_of_mem m hx))
    exact mul_dvd_of_coprime_int hcop_prod hm_dvd hrest_dvd

/-- CRT uniqueness (modular form): if `ms` are pairwise coprime positive moduli and
    `x ≡ y (mod m)` for every `m ∈ ms`, then `x ≡ y (mod prod ms)`. -/
theorem crt_uniqueness_mod (ms : List Nat) (x y : Int)
    (hcp : PairwiseCoprime ms)
    (hpos : ∀ m ∈ ms, 0 < m)
    (hmod : ∀ m ∈ ms, x % (m : Int) = y % (m : Int)) :
    x % (modProd ms : Int) = y % (modProd ms : Int) := by
  have hprod_pos : 0 < modProd ms := modProd_pos ms hpos
  have hdvd : ∀ m ∈ ms, (m : Int) ∣ (x - y) := fun m hm =>
    (int_dvd_sub_iff_emod_eq x y m (hpos m hm)).mpr (hmod m hm)
  have hprod_dvd : (modProd ms : Int) ∣ (x - y) :=
    crt_dvd_of_pairwise_coprime ms (x - y) hcp hdvd
  exact (int_dvd_sub_iff_emod_eq x y (modProd ms) hprod_pos).mp hprod_dvd

/-- CRT uniqueness (canonical `[0, M)` form): two integers in `[0, M)` with identical
    residues modulo all pairwise coprime moduli `ms` are equal. -/
theorem crt_uniqueness_canonical (ms : List Nat) (x y : Int)
    (hcp : PairwiseCoprime ms)
    (hpos : ∀ m ∈ ms, 0 < m)
    (hx : 0 ≤ x ∧ x < (modProd ms : Int))
    (hy : 0 ≤ y ∧ y < (modProd ms : Int))
    (hmod : ∀ m ∈ ms, x % (m : Int) = y % (m : Int)) :
    x = y := by
  have h := crt_uniqueness_mod ms x y hcp hpos hmod
  rw [Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt hy.1 hy.2] at h
  exact h

/-- CRT uniqueness (symmetric signed Ozaki II form): if `2 * |x| < M` and `2 * |y| < M`
    (so `|x - y| < M`) and `x ≡ y (mod m)` for all pairwise coprime moduli `m ∈ ms`,
    then `x = y`. -/
theorem crt_uniqueness_symmetric_signed (ms : List Nat) (x y : Int)
    (hcp : PairwiseCoprime ms)
    (hpos : ∀ m ∈ ms, 0 < m)
    (hx : -(modProd ms : Int) < 2 * x ∧ 2 * x < (modProd ms : Int))
    (hy : -(modProd ms : Int) < 2 * y ∧ 2 * y < (modProd ms : Int))
    (hmod : ∀ m ∈ ms, x % (m : Int) = y % (m : Int)) :
    x = y := by
  have hdvd : (modProd ms : Int) ∣ (x - y) := by
    apply crt_dvd_of_pairwise_coprime ms (x - y) hcp
    intro m hm
    exact (int_dvd_sub_iff_emod_eq x y m (hpos m hm)).mpr (hmod m hm)
  rcases hdvd with ⟨q, hq⟩
  have hM_pos : (0 : Int) < (modProd ms : Int) := by
    have := modProd_pos ms hpos; omega
  have hdiff_lo : -(modProd ms : Int) < x - y := by omega
  have hdiff_hi : x - y < (modProd ms : Int) := by omega
  have hq0 : q = 0 := by
    by_cases hpos_q : q ≥ 1
    · have : (modProd ms : Int) * q ≥ (modProd ms : Int) * 1 :=
        Int.mul_le_mul_of_nonneg_left hpos_q (by omega)
      omega
    · by_cases hneg_q : q ≤ -1
      · have : (modProd ms : Int) * q ≤ (modProd ms : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg_q (by omega)
        omega
      · omega
  rw [hq0, Int.mul_zero] at hq
  omega

/-- Negative control: pairwise coprimality is strictly necessary for CRT uniqueness.
    For `[6, 10]` (`gcd 6 10 = 2 != 1`, product `M = 60`), `x = 0` and `y = 30` both
    lie in `[0, 60)` and have identical residues mod `6` and mod `10`, yet `0 != 30`. -/
theorem crt_non_coprime_counterexample :
    let ms := [6, 10]
    let x : Int := 0
    let y : Int := 30
    ¬ PairwiseCoprime ms ∧
    (0 ≤ x ∧ x < (modProd ms : Int)) ∧
    (0 ≤ y ∧ y < (modProd ms : Int)) ∧
    (∀ m ∈ ms, x % (m : Int) = y % (m : Int)) ∧
    x ≠ y := by
  refine ⟨?_, by decide, by decide, ?_, by decide⟩
  · intro h
    have h610 : Nat.gcd 6 10 = 1 := h.1 10 (List.mem_cons_self ..)
    exact absurd h610 (by decide)
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide

/-! ============================================================================
    Part 5: End-to-End Ozaki II INT64 CRT Soundness Composition,
            Concrete 16-Prime Table Witness, and Zero-Trust Axiom Audit
    ============================================================================ -/

/-- End-to-end GPU Ozaki II INT64 CRT Soundness Theorem:
    For any pairwise-coprime modulus table `ms` with `2 <= m <= 255`, any integer vectors
    `A, B : Nat -> Int`, any inner dimension `K <= 2^48`, and any reconstructed integer `S_hat`:
    1. Every per-modulus centered-slice `int64_t` K-loop accumulator `dotSum t a_m b_m`
       remains strictly inside `[-2^63, 2^63 - 1]` at every iteration `t <= K`.
    2. Every `spirvUnsignedEmod` residue output equals the exact dot product `(dotSum K A B) % m`.
    3. If both `dotSum K A B` and `S_hat` lie inside the symmetric CRT dynamic range
       `(-M/2, M/2)` and `S_hat` matches every per-modulus GPU output, then `S_hat = dotSum K A B`. -/
theorem ozaki_int64_crt_end_to_end_sound
    (ms : List Nat) (K : Nat) (A B : Nat → Int) (S_hat : Int)
    (hcp : PairwiseCoprime ms)
    (hm_range : ∀ m ∈ ms, 2 ≤ m ∧ m ≤ 255)
    (hK : K ≤ K_MAX_I64_SAFE)
    (hS_range : -(modProd ms : Int) < 2 * dotSum K A B ∧ 2 * dotSum K A B < (modProd ms : Int))
    (hShat_range : -(modProd ms : Int) < 2 * S_hat ∧ 2 * S_hat < (modProd ms : Int))
    (hShat_res : ∀ m ∈ ms,
      S_hat % (m : Int) =
        (spirvUnsignedEmod (dotSum K (fun k => centerMod (A k) m) (fun k => centerMod (B k) m)) m : Int)) :
    (∀ m ∈ ms, ∀ t, t ≤ K →
      inInt64 (dotSum t (fun k => centerMod (A k) m) (fun k => centerMod (B k) m))) ∧
    (∀ m ∈ ms,
      (spirvUnsignedEmod (dotSum K (fun k => centerMod (A k) m) (fun k => centerMod (B k) m)) m : Int) =
        dotSum K A B % (m : Int)) ∧
    S_hat = dotSum K A B := by
  have hpos : ∀ m ∈ ms, 0 < m := fun m hm => by have := hm_range m hm; omega
  have hno_ovf : ∀ m ∈ ms, ∀ t, t ≤ K →
      inInt64 (dotSum t (fun k => centerMod (A k) m) (fun k => centerMod (B k) m)) := by
    intro m hm
    have hmr := hm_range m hm
    exact int64_dotSum_all_prefixes_no_overflow K
      (fun k => centerMod (A k) m) (fun k => centerMod (B k) m) hK
      (fun k _ => ⟨centerMod_in_int8_slice (A k) m hmr.1 hmr.2,
                   centerMod_in_int8_slice (B k) m hmr.1 hmr.2⟩)
  have hres_eq : ∀ m ∈ ms,
      (spirvUnsignedEmod (dotSum K (fun k => centerMod (A k) m) (fun k => centerMod (B k) m)) m : Int) =
        dotSum K A B % (m : Int) := by
    intro m hm
    rw [spirvUnsignedEmod_sound _ m (hpos m hm)]
    exact dotSum_congr_mod K
      (fun k => centerMod (A k) m) (fun k => centerMod (B k) m) A B (m : Int)
      (fun k _ => centerMod_congr (A k) m)
      (fun k _ => centerMod_congr (B k) m)
  have heq : S_hat = dotSum K A B := by
    apply crt_uniqueness_symmetric_signed ms S_hat (dotSum K A B) hcp hpos hShat_range hS_range
    intro m hm
    rw [hShat_res m hm, hres_eq m hm]
  exact ⟨hno_ovf, hres_eq, heq⟩

/-- Concrete 16-prime Ozaki II INT8 CRT modulus table mirroring
    `ozaki_int8_moduli_16()` in `zed/backend/approx_quant/ozaki_ii.zed`. -/
def OZAKI_INT8_MODULI_16 : List Nat :=
  [251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167]

theorem ozaki_int8_moduli_16_valid :
    OZAKI_INT8_MODULI_16.length = 16 ∧
    PairwiseCoprime OZAKI_INT8_MODULI_16 ∧
    (∀ m ∈ OZAKI_INT8_MODULI_16, 2 ≤ m ∧ m ≤ 255) ∧
    modProd OZAKI_INT8_MODULI_16 > 2 ^ 120 := by
  refine ⟨by decide, pairwiseCoprimeBool_sound _ (by decide), ?_, by decide⟩
  intro m hm
  simp only [OZAKI_INT8_MODULI_16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Executable kernel witness verifying `spirvUnsignedEmod` on `INT64_MIN` (`-2^63`) mod `251`. -/
theorem witness_spirv_emod_int64_min :
    spirvUnsignedEmod INT64_MIN 251 = 91 ∧
    (spirvUnsignedEmod INT64_MIN 251 : Int) = INT64_MIN % 251 := by
  decide

/-! ### Zero-Trust Axiom Verification Audit (`#guard_msgs`) -/

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.int8_prod_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.int8_prod_bounds

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.int64_dotSum_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.int64_dotSum_no_overflow

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.int64_dotSum_all_prefixes_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.int64_dotSum_all_prefixes_no_overflow

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.int32_overflow_counterexample_at_131072' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.int32_overflow_counterexample_at_131072

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.dotSum_mod_preservation' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.dotSum_mod_preservation

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.spirvUnsignedEmod_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.spirvUnsignedEmod_sound

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.crt_uniqueness_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.crt_uniqueness_mod

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.crt_uniqueness_symmetric_signed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.crt_uniqueness_symmetric_signed

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.ozaki_int64_crt_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.ozaki_int64_crt_end_to_end_sound

/-- info: 'ZedVerify.GpuOzakiInt64CrtSound.ozaki_int8_moduli_16_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.GpuOzakiInt64CrtSound.ozaki_int8_moduli_16_valid

end ZedVerify.GpuOzakiInt64CrtSound
