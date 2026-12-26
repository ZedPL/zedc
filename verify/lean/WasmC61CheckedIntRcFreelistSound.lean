/-
  Wave w81 — CLAUDE_AUDIT C61/C59/C60/C63 Wasm32/WASI Runtime Soundness
  (`verify/lean/WasmC61CheckedIntRcFreelistSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero escape hatches):
  - Mirrors commit `6abe3d1f6`:
    1. `zed/selfhost/stage1_driver/wasm_rt_embed_io.zed` (`emit_chk_addsub`, `emit_chk_neg`,
       `emit_chk_mul`, `desugar_checked_int_func`),
       `zed/selfhost/stage1_driver/wasm_rt_embed_core.zed` (`emit_int_shl_rt`, `emit_i64_mul_chk`,
       `emit_int_pow_rt`, `emit_rc_ops_rt`),
       `zed/selfhost/codegen/s3_core/wasm_wat_core.zed` (`$mul`, `$shift`, `$pow`),
       `zed/selfhost/stage1_driver/wasm_bridge.zed` (`emit_block_body`: `@cryptosafe` mode selection
       and `IR[#f2i]` → `i64.trunc_f64_s`).
    2. `zed/selfhost/stage1_driver/wasm_rt_embed_alloc.zed` (`emit_size_class`, `emit_push_free_bin`,
       `emit_rt_alloc_freelist_body`, `emit_rc_drop_freelist_body`).
    3. `zed/selfhost/stage1_driver/wasm_rt_embed_alloc.zed` (`emit_str_from_bytes_rt`,
       `emit_utf8_3_branch`, `emit_utf8_4_branch`) and
       `zed/selfhost/stage1_driver/wasm_rt_embed_str.zed` (`emit_str_from_cp_body`).
  - Proves:
    * **Part 1 (C61 Checked 64-bit Signed Arithmetic, `shl`, `pow`, `f2i`, `@cryptosafe`)**:
      - Exact equivalence between two's-complement overflow trap conditions (`chkAdd`, `chkSub`,
        `chkNeg`, `chkMul`, `chkShl`, `chkPow`) and mathematical integer range `[-2^63, 2^63 - 1]`.
      - Concrete `fact(25)` soundness & negative control: `factWrap 25 = 7034535277573963776`
        (pre-C61 silent wrap), whereas `factChecked 20 = some 2432902008176640000`,
        `factChecked 21 = none`, and `factChecked 25 = none`.
      - `f2i` (`i64.trunc_f64_s`) traps on `NaN`, `±Inf`, and out-of-range floats, contrasting
        with pre-C61 `i64.trunc_sat_f64_s` silent saturation.
      - `@cryptosafe` functions preserve branch-free unchecked mode (`desugar_checked_int_func`
        is identity), while non-`@cryptosafe` functions desugar all checked ops to trap on overflow.
    * **Part 2 (C60 16-Class Size-Class Freelist RC Allocator)**:
      - `sizeClass` computes the tightest power-of-2 class in `{32, 64, ..., 1048576}` (`cls ∈ 0..15`)
        or `cls = 16` for `> 1 MiB`, and round-trips identically on `emit_push_free_bin`.
      - `rtAlloc`, `rcDup`, and `rcDrop` preserve `HeapWF` (bounds, bin-class exactness, live RC
        positivity, pairwise memory-interval disjointness, and zero-leak byte conservation).
      - Steady-state reuse theorem: allocate → drop → allocate reuses the exact same `base` address
        with zero `heapPtr` growth, contrasting with pre-C61 leak-only `rcDrop`.
      - Negative controls: double-free (`rc = 0` drop), UAF (`rc = 0` dup), negative/oversized
        allocations all trap fail-closed.
    * **Part 3 (C63 RFC 3629 UTF-8 Validation)**:
      - Bi-implication `wasmUtf8Validate bs = true ↔ Rfc3629Valid bs` (both soundness and
        completeness against canonical scalar-value encoding).
      - `strFromCpValid` matches `0 ≤ cp ∧ ValidScalar cp.toNat`.
      - Negative rejection theorems for overlong 2/3/4-byte sequences, UTF-16 surrogates
        (`U+D800..U+DFFF`), `> U+10FFFF`, truncated sequences, lone continuations, and `0xFF`,
        plus pre-C61 unconditional-acceptance counterexample.
-/

namespace ZedVerify.WasmC61CheckedIntRcFreelistSound

/-! ============================================================================
    PART 1: CHECKED 64-BIT SIGNED ARITHMETIC, SHL, POW, F2I & @cryptosafe (C61)
    ============================================================================ -/

/-- Two's-complement 64-bit signed integer lower bound (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Two's-complement 64-bit signed integer upper bound (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Two's-complement 64-bit half-modulus (`2^63`). -/
def I64_HALF : Int := 9223372036854775808

/-- Two's-complement 64-bit modulus (`2^64`). -/
def I64_MOD : Int := 18446744073709551616

/-- Predicate stating mathematical integer `x` fits in signed 64-bit two's-complement. -/
def InI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Exact two's-complement 64-bit signed wrap (`i64` arithmetic result in `[I64_MIN, I64_MAX]`). -/
def wrapI64 (x : Int) : Int :=
  if x % I64_MOD < I64_HALF then x % I64_MOD else x % I64_MOD - I64_MOD

theorem wrapI64_in_range (x : Int) : InI64 (wrapI64 x) := by
  unfold wrapI64 InI64 I64_MIN I64_MAX I64_HALF I64_MOD
  have h1 : 0 ≤ x % (18446744073709551616 : Int) := Int.emod_nonneg x (by decide)
  have h2 : x % (18446744073709551616 : Int) < 18446744073709551616 :=
    Int.emod_lt_of_pos x (by decide)
  split <;> omega

theorem wrapI64_eq_self {x : Int} (hx : InI64 x) : wrapI64 x = x := by
  unfold wrapI64 I64_HALF I64_MOD
  unfold InI64 I64_MIN I64_MAX at hx
  by_cases h0 : 0 ≤ x
  · have hm : x % (18446744073709551616 : Int) = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hm]
    split <;> omega
  · have hpos : 0 ≤ x + 18446744073709551616 := by omega
    have hlt : x + 18446744073709551616 < 18446744073709551616 := by omega
    have hm : x % (18446744073709551616 : Int) = x + 18446744073709551616 := by
      have hadd : (x + 18446744073709551616) % (18446744073709551616 : Int) =
          x % (18446744073709551616 : Int) := by simp
      rw [← hadd]
      exact Int.emod_eq_of_lt hpos hlt
    rw [hm]
    split <;> omega

theorem wrapI64_add_overflow_pos {a b : Int} (ha : InI64 a) (hb : InI64 b) (hov : I64_MAX < a + b) :
    wrapI64 (a + b) = a + b - I64_MOD ∧ wrapI64 (a + b) < 0 := by
  unfold wrapI64 I64_HALF I64_MOD
  unfold InI64 I64_MIN I64_MAX at ha hb
  unfold I64_MAX at hov
  have hm : (a + b) % (18446744073709551616 : Int) = a + b := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm]
  split <;> omega

theorem wrapI64_add_overflow_neg {a b : Int} (ha : InI64 a) (hb : InI64 b) (hov : a + b < I64_MIN) :
    wrapI64 (a + b) = a + b + I64_MOD ∧ 0 ≤ wrapI64 (a + b) := by
  unfold wrapI64 I64_HALF I64_MOD
  unfold InI64 I64_MIN I64_MAX at ha hb
  unfold I64_MIN at hov
  have hadd : (a + b + 18446744073709551616) % (18446744073709551616 : Int) =
      (a + b) % (18446744073709551616 : Int) := by simp
  have hm : (a + b) % (18446744073709551616 : Int) = a + b + 18446744073709551616 := by
    rw [← hadd]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm]
  split <;> omega

/-- Sign bit of two's-complement 64-bit integer: `true` iff negative. -/
def signNeg (x : Int) : Bool := decide (x < 0)

/-- Models `((x ^^^ y) &&& (z ^^^ w)) < 0` from `emit_chk_addsub` in `wasm_rt_embed_io.zed`.
    Since bit 63 is the sign bit in two's-complement, `(x ^^^ y) < 0` iff `signNeg x ≠ signNeg y`. -/
def signXorAndNeg (x y z w : Int) : Bool :=
  (xor (signNeg x) (signNeg y)) && (xor (signNeg z) (signNeg w))

/-- Models checked `i64.add` emitted by `emit_chk_addsub(..., is_sub = false)`. -/
def chkAdd (a b : Int) : Option Int :=
  let r := wrapI64 (a + b)
  if signXorAndNeg a r b r then none else some r

/-- Models checked `i64.sub` emitted by `emit_chk_addsub(..., is_sub = true)`. -/
def chkSub (a b : Int) : Option Int :=
  let r := wrapI64 (a - b)
  if signXorAndNeg a b a r then none else some r

/-- Models checked `i64.neg` emitted by `emit_chk_neg`. -/
def chkNeg (a : Int) : Option Int :=
  if a == I64_MIN then none else some (wrapI64 (-a))

/-- Models checked `i64.mul` emitted by `emit_chk_mul` (`wasm_rt_embed_io.zed`) and
    `emit_i64_mul_chk` (`wasm_rt_embed_core.zed`). -/
def chkMul (a b : Int) : Option Int :=
  let r := wrapI64 (a * b)
  if a != 0 then
    if a == -1 && b == I64_MIN then none
    else if Int.tdiv r a != b then none
    else some r
  else
    some r

/-- **C61 Add Soundness & Completeness**: `emit_chk_addsub(is_sub=false)` returns `some r`
    iff `a + b` fits in signed 64-bit integer range, in which case `r = a + b` exactly. -/
theorem chkAdd_sound_iff {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    (chkAdd a b = some (a + b) ∧ InI64 (a + b)) ∨ (chkAdd a b = none ∧ ¬ InI64 (a + b)) := by
  by_cases h : InI64 (a + b)
  · left
    refine ⟨?_, h⟩
    unfold chkAdd signXorAndNeg signNeg
    rw [wrapI64_eq_self h]
    cases h1 : decide (a < 0) <;> cases h2 : decide (b < 0) <;> cases h3 : decide (a + b < 0)
    all_goals simp_all [decide_eq_true_eq] <;> omega
  · right
    refine ⟨?_, h⟩
    unfold chkAdd signXorAndNeg signNeg
    unfold InI64 at h
    by_cases hhi : I64_MAX < a + b
    · have ⟨_, hrneg⟩ := wrapI64_add_overflow_pos ha hb hhi
      unfold InI64 I64_MIN I64_MAX at ha hb
      unfold I64_MAX at hhi
      have ha0 : ¬ (a < 0) := by omega
      have hb0 : ¬ (b < 0) := by omega
      simp [ha0, hb0, hrneg]
    · have hlo : a + b < I64_MIN := by omega
      have ⟨_, hrpos⟩ := wrapI64_add_overflow_neg ha hb hlo
      unfold InI64 I64_MIN I64_MAX at ha hb
      unfold I64_MIN at hlo
      have ha0 : a < 0 := by omega
      have hb0 : b < 0 := by omega
      have hr0 : ¬ (wrapI64 (a + b) < 0) := by omega
      simp [ha0, hb0, hr0]

/-- **C61 Sub Soundness & Completeness**: `emit_chk_addsub(is_sub=true)` returns `some (a - b)`
    iff `InI64 (a - b)`, and traps (`none`) iff `¬ InI64 (a - b)`. -/
theorem chkSub_sound_iff {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    (chkSub a b = some (a - b) ∧ InI64 (a - b)) ∨ (chkSub a b = none ∧ ¬ InI64 (a - b)) := by
  by_cases h : InI64 (a - b)
  · left
    refine ⟨?_, h⟩
    unfold chkSub signXorAndNeg signNeg
    rw [wrapI64_eq_self h]
    cases h1 : decide (a < 0) <;> cases h2 : decide (b < 0) <;> cases h3 : decide (a - b < 0)
    all_goals simp_all [decide_eq_true_eq] <;> omega
  · right
    refine ⟨?_, h⟩
    unfold chkSub signXorAndNeg signNeg
    unfold InI64 at h
    by_cases hhi : I64_MAX < a - b
    · unfold InI64 I64_MIN I64_MAX at ha hb
      unfold I64_MAX at hhi
      have hm : (a - b) % (18446744073709551616 : Int) = a - b := Int.emod_eq_of_lt (by omega) (by omega)
      have hrneg : wrapI64 (a - b) < 0 := by
        unfold wrapI64 I64_HALF I64_MOD; rw [hm]; split <;> omega
      have ha0 : ¬ (a < 0) := by omega
      have hb0 : b < 0 := by omega
      simp [ha0, hb0, hrneg]
    · have hlo : a - b < I64_MIN := by omega
      unfold InI64 I64_MIN I64_MAX at ha hb
      unfold I64_MIN at hlo
      have hadd : (a - b + 18446744073709551616) % (18446744073709551616 : Int) =
          (a - b) % (18446744073709551616 : Int) := by simp
      have hm : (a - b) % (18446744073709551616 : Int) = a - b + 18446744073709551616 := by
        rw [← hadd]; exact Int.emod_eq_of_lt (by omega) (by omega)
      have hrpos : ¬ (wrapI64 (a - b) < 0) := by
        unfold wrapI64 I64_HALF I64_MOD; rw [hm]; split <;> omega
      have ha0 : a < 0 := by omega
      have hb0 : ¬ (b < 0) := by omega
      simp [ha0, hb0, hrpos]

/-- **C61 Neg Soundness & Completeness**: `emit_chk_neg` traps iff `a = I64_MIN` iff `¬ InI64 (-a)`. -/
theorem chkNeg_sound_iff {a : Int} (ha : InI64 a) :
    (chkNeg a = some (-a) ∧ InI64 (-a)) ∨ (chkNeg a = none ∧ ¬ InI64 (-a)) := by
  by_cases hmin : a = I64_MIN
  · right
    subst hmin
    refine ⟨by simp [chkNeg], ?_⟩
    unfold InI64 I64_MIN I64_MAX; omega
  · left
    have hneg : InI64 (-a) := by unfold InI64 I64_MIN I64_MAX at *; omega
    refine ⟨?_, hneg⟩
    unfold chkNeg
    simp [hmin, wrapI64_eq_self hneg]

/-- Helper: `wrapI64 x ≡ x (mod 2^64)`. -/
theorem wrapI64_emod (x : Int) : wrapI64 x % I64_MOD = x % I64_MOD := by
  unfold wrapI64 I64_HALF I64_MOD
  split
  · exact Int.emod_emod x 18446744073709551616
  · have h1 : (x % (18446744073709551616 : Int) - 18446744073709551616) % (18446744073709551616 : Int) =
        (x % (18446744073709551616 : Int)) % (18446744073709551616 : Int) := by simp
    rw [h1, Int.emod_emod]

/-- Helper: if `Int.tdiv (wrapI64 (a * b)) a = b` with `a ≠ 0` and `InI64 a`, `InI64 b`,
    then `wrapI64 (a * b) = a * b` (no silent multiplication wraparound can pass the `div_s` check!). -/
theorem mul_div_check_implies_exact {a b : Int} (ha : InI64 a) (_hb : InI64 b) (ha0 : a ≠ 0)
    (hdiv : Int.tdiv (wrapI64 (a * b)) a = b) : wrapI64 (a * b) = a * b := by
  have hrem_eq : wrapI64 (a * b) = a * b + Int.tmod (wrapI64 (a * b)) a := by
    have ht := Int.mul_tdiv_add_tmod (wrapI64 (a * b)) a
    rw [hdiv] at ht
    omega
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  have hmod_abs : (Int.tmod (wrapI64 (a * b)) a).natAbs < a.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ ha_pos
  have hdvd : I64_MOD ∣ Int.tmod (wrapI64 (a * b)) a := by
    have hdiff : Int.tmod (wrapI64 (a * b)) a = wrapI64 (a * b) - a * b := by omega
    rw [hdiff]
    have h1 : (wrapI64 (a * b) - a * b) % I64_MOD = 0 := by
      rw [Int.sub_emod, wrapI64_emod]
      simp
    exact Int.dvd_of_emod_eq_zero h1
  have ha_le : a.natAbs ≤ 9223372036854775808 := by
    unfold InI64 I64_MIN I64_MAX at ha; omega
  have hrem_lt : (Int.tmod (wrapI64 (a * b)) a).natAbs < 18446744073709551616 := by omega
  have hrem_zero : Int.tmod (wrapI64 (a * b)) a = 0 := by
    rcases hdvd with ⟨k, hk⟩
    have h1 : (Int.tmod (wrapI64 (a * b)) a).natAbs = I64_MOD.natAbs * k.natAbs := by
      rw [hk, Int.natAbs_mul]
    have hmod_nat : I64_MOD.natAbs = 18446744073709551616 := by decide
    rw [hmod_nat] at h1
    have hk0 : k.natAbs = 0 := by
      by_cases hkn : k.natAbs = 0
      · exact hkn
      · have hmul := Nat.le_mul_of_pos_right 18446744073709551616 (by omega : 0 < k.natAbs)
        omega
    have hk_eq : k = 0 := Int.natAbs_eq_zero.mp hk0
    rw [hk_eq] at hk
    simpa using hk
  omega

/-- **C61 Mul Soundness & Completeness**: `emit_chk_mul` / `emit_i64_mul_chk` returns `some (a * b)`
    iff `InI64 (a * b)`, and traps (`none`) iff `¬ InI64 (a * b)`. -/
theorem chkMul_sound_iff {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    (chkMul a b = some (a * b) ∧ InI64 (a * b)) ∨ (chkMul a b = none ∧ ¬ InI64 (a * b)) := by
  by_cases ha0 : a = 0
  · left
    subst ha0
    have hz : InI64 (0 * b) := by unfold InI64 I64_MIN I64_MAX; simp
    refine ⟨?_, hz⟩
    have hw0 : wrapI64 0 = 0 := by decide
    simp [chkMul, hw0]
  · by_cases hmin : a = -1 ∧ b = I64_MIN
    · right
      rcases hmin with ⟨rfl, rfl⟩
      refine ⟨by simp [chkMul], ?_⟩
      unfold InI64 I64_MIN I64_MAX; omega
    · by_cases hfit : InI64 (a * b)
      · left
        refine ⟨?_, hfit⟩
        unfold chkMul
        rw [wrapI64_eq_self hfit]
        have hdiv : Int.tdiv (a * b) a = b := Int.mul_tdiv_cancel_left b ha0
        have hmin_b : (a == -1 && b == I64_MIN) = false := by
          cases h1 : (a == -1) <;> cases h2 : (b == I64_MIN) <;> simp_all
        simp [ha0, hmin_b, hdiv]
      · right
        refine ⟨?_, hfit⟩
        unfold chkMul
        have hmin_b : (a == -1 && b == I64_MIN) = false := by
          cases h1 : (a == -1) <;> cases h2 : (b == I64_MIN) <;> simp_all
        have hdiv_ne : Int.tdiv (wrapI64 (a * b)) a ≠ b := by
          intro hdiv
          have heq := mul_div_check_implies_exact ha hb ha0 hdiv
          have hr := wrapI64_in_range (a * b)
          rw [heq] at hr
          exact hfit hr
        simp [ha0, hmin_b, hdiv_ne]

/-- **C61 Mul `div_s` Guard Safety**: when `emit_chk_mul` reaches `i64.div_s(tmp, a)`,
    `a ≠ 0` and `¬(tmp = I64_MIN ∧ a = -1)` ALWAYS hold (no Wasm `div_s` hardware trap!). -/
theorem chkMul_div_guard_safe {a b : Int} (hb : InI64 b) (ha0 : a ≠ 0)
    (hguard : ¬ (a = -1 ∧ b = I64_MIN)) :
    a ≠ 0 ∧ ¬ (wrapI64 (a * b) = I64_MIN ∧ a = -1) := by
  refine ⟨ha0, ?_⟩
  rintro ⟨hwrap, rfl⟩
  have hnb : InI64 (-b) := by
    unfold InI64 I64_MIN I64_MAX at hb ⊢
    have hbne : b ≠ I64_MIN := fun hbmin => hguard ⟨rfl, hbmin⟩
    unfold I64_MIN at hbne
    omega
  have h1 : (-1 : Int) * b = -b := by omega
  rw [h1, wrapI64_eq_self hnb] at hwrap
  unfold I64_MIN at hwrap
  unfold InI64 I64_MIN I64_MAX at hb
  omega

/-- Pure-Init mathematical factorial. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Pre-C61 unchecked wrapping factorial (`i64.mul` without overflow check). -/
def factWrap : Nat → Int
  | 0 => 1
  | n + 1 => wrapI64 (factWrap n * Int.ofNat (n + 1))

/-- Post-C61 checked factorial using `chkMul`. -/
def factChecked : Nat → Option Int
  | 0 => some 1
  | n + 1 =>
    match factChecked n with
    | none => none
    | some acc => chkMul acc (Int.ofNat (n + 1))

/-- **C61 Negative Counterexample**: Pre-C61 unchecked `fact(25)` silently wraps to `7034535277573963776`! -/
theorem factWrap_25_silently_wraps : factWrap 25 = 7034535277573963776 := by
  have h10 : factWrap 10 = 3628800 := by decide
  have h15 : factWrap 15 = 1307674368000 := by
    rw [factWrap, factWrap, factWrap, factWrap, factWrap, h10]; decide
  have h20 : factWrap 20 = 2432902008176640000 := by
    rw [factWrap, factWrap, factWrap, factWrap, factWrap, h15]; decide
  rw [factWrap, factWrap, factWrap, factWrap, factWrap, h20]; decide

/-- **C61 Positive Boundary**: `fact(20) = 2432902008176640000` fits in `i64` and succeeds exactly. -/
theorem factChecked_20_exact : factChecked 20 = some 2432902008176640000 := by
  decide

/-- **C61 Overflow Trap at 21**: `fact(21)` is the first factorial to overflow `i64` and traps (`none`). -/
theorem factChecked_21_traps : factChecked 21 = none := by
  decide

/-- **C61 `fact(25)` Never Wraps**: Checked `fact(25)` traps (`none`) and NEVER returns `7034535277573963776`! -/
theorem factChecked_25_traps_never_wraps :
    factChecked 25 = none ∧ factChecked 25 ≠ some 7034535277573963776 := by
  decide

/-- **General Factorial Soundness**: If `factChecked n = some v`, then `v = (natFact n : Int)` and `InI64 v`. -/
theorem factChecked_sound : ∀ n v, factChecked n = some v → v = Int.ofNat (natFact n) ∧ InI64 v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp [factChecked] at hv
    subst hv
    refine ⟨rfl, ?_⟩
    unfold InI64 I64_MIN I64_MAX; omega
  | succ k ih =>
    intro v hv
    simp only [factChecked] at hv
    cases hprev : factChecked k with
    | none => simp [hprev] at hv
    | some acc =>
      simp only [hprev] at hv
      have ⟨hacc_eq, hacc_in⟩ := ih acc hprev
      by_cases hk_in : InI64 (Int.ofNat (k + 1))
      · rcases chkMul_sound_iff hacc_in hk_in with ⟨hsome, hprod_in⟩ | ⟨hnone, _⟩
        · rw [hsome] at hv
          injection hv with hv_eq
          subst hv_eq
          refine ⟨?_, hprod_in⟩
          rw [hacc_eq]
          simp only [natFact]
          simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
        · rw [hnone] at hv; cases hv
      · exfalso
        have hk21 : 21 ≤ k := by
          unfold InI64 I64_MIN I64_MAX at hk_in
          have hge : 0 ≤ Int.ofNat (k + 1) := Int.natCast_nonneg (k + 1)
          have hval : Int.ofNat (k + 1) = (k : Int) + 1 := rfl
          omega
        have hnone_ge : ∀ m, 21 ≤ m → factChecked m = none := by
          intro m hm
          induction m with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 20
            · subst hj; exact factChecked_21_traps
            · have hj21 : 21 ≤ j := by omega
              simp [factChecked, ihj hj21]
        rw [hnone_ge k hk21] at hprev
        cases hprev

/-- Exact arithmetic right shift `i64.shr_s(r, k)` for `0 ≤ k < 64`: floor division by `2^k`. -/
def i64ShrS (r : Int) (k : Nat) : Int := r / ((2 ^ k : Nat) : Int)

/-- Models checked `s1_int_shl(a, b)` from `emit_int_shl_rt` (`wasm_rt_embed_core.zed`)
    and `$shift(..., right=0)` (`wasm_wat_core.zed`). -/
def chkShl (a b : Int) : Option Int :=
  if b < 0 then none
  else if a == 0 then some 0
  else if b ≥ 64 then none
  else
    let k := b.toNat
    let r := wrapI64 (a * ((2 ^ k : Nat) : Int))
    if i64ShrS r k != a then none else some r

/-- Helper: `2^k > 0` in `Int`. -/
theorem pow2_pos_int (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) := by
  have h : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  omega

/-- Helper: `(a * 2^k) / 2^k = a` for any `a : Int` and `k : Nat`. -/
theorem int_mul_pow2_ediv (a : Int) (k : Nat) :
    (a * ((2 ^ k : Nat) : Int)) / ((2 ^ k : Nat) : Int) = a := by
  have hp := pow2_pos_int k
  exact Int.mul_ediv_cancel a (by omega)

/-- Helper: if `r = wrapI64 (a * 2^k)` with `k < 64` and `r / 2^k = a`, then `r = a * 2^k`. -/
theorem shl_shr_check_implies_exact {a : Int} {k : Nat} (hk : k < 64)
    (hshr : i64ShrS (wrapI64 (a * ((2 ^ k : Nat) : Int))) k = a) :
    wrapI64 (a * ((2 ^ k : Nat) : Int)) = a * ((2 ^ k : Nat) : Int) := by
  have hp_pos : (0 : Int) < ((2 ^ k : Nat) : Int) := pow2_pos_int k
  have hdiv_eq : wrapI64 (a * ((2 ^ k : Nat) : Int)) / ((2 ^ k : Nat) : Int) = a := hshr
  have hrem_nn : 0 ≤ wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) :=
    Int.emod_nonneg _ (by omega)
  have hrem_lt : wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) < ((2 ^ k : Nat) : Int) :=
    Int.emod_lt_of_pos _ hp_pos
  have hr_eq : wrapI64 (a * ((2 ^ k : Nat) : Int)) =
      ((2 ^ k : Nat) : Int) * a + wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) := by
    have h := Int.mul_ediv_add_emod (wrapI64 (a * ((2 ^ k : Nat) : Int))) ((2 ^ k : Nat) : Int)
    rw [hdiv_eq] at h
    omega
  have hp_lt_nat : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have hp_lt_mod : ((2 ^ k : Nat) : Int) < I64_MOD := by
    unfold I64_MOD
    have h64 : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  have hdvd : I64_MOD ∣ (wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int)) := by
    have hdiff : wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) =
        wrapI64 (a * ((2 ^ k : Nat) : Int)) - a * ((2 ^ k : Nat) : Int) := by
      have hmul : ((2 ^ k : Nat) : Int) * a = a * ((2 ^ k : Nat) : Int) := Int.mul_comm _ _
      omega
    rw [hdiff]
    have h1 : (wrapI64 (a * ((2 ^ k : Nat) : Int)) - a * ((2 ^ k : Nat) : Int)) % I64_MOD = 0 := by
      rw [Int.sub_emod, wrapI64_emod]; simp
    exact Int.dvd_of_emod_eq_zero h1
  have hrem_zero : wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    have hmod_nat : I64_MOD.natAbs = 18446744073709551616 := by decide
    have h1 : (wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int)).natAbs =
        18446744073709551616 * q.natAbs := by
      rw [hq, Int.natAbs_mul, hmod_nat]
    have hlt_abs : (wrapI64 (a * ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int)).natAbs <
        18446744073709551616 := by
      unfold I64_MOD at hp_lt_mod; omega
    have hq0 : q.natAbs = 0 := by
      by_cases hqn : q.natAbs = 0
      · exact hqn
      · have hmul := Nat.le_mul_of_pos_right 18446744073709551616 (by omega : 0 < q.natAbs)
        omega
    have hq_eq : q = 0 := Int.natAbs_eq_zero.mp hq0
    rw [hq_eq] at hq
    simpa using hq
  have hmul : ((2 ^ k : Nat) : Int) * a = a * ((2 ^ k : Nat) : Int) := Int.mul_comm _ _
  omega

/-- **C61 `shl` Soundness & Completeness**: For `InI64 a` and `b ≥ 0`, `chkShl a b` returns
    `some (a * 2^b)` iff `InI64 (a * 2^b)`, and traps (`none`) iff `¬ InI64 (a * 2^b)`. -/
theorem chkShl_sound_iff {a b : Int} (_ha : InI64 a) (hb0 : 0 ≤ b) :
    (chkShl a b = some (a * ((2 ^ b.toNat : Nat) : Int)) ∧ InI64 (a * ((2 ^ b.toNat : Nat) : Int))) ∨
    (chkShl a b = none ∧ ¬ InI64 (a * ((2 ^ b.toNat : Nat) : Int))) := by
  by_cases ha0 : a = 0
  · left
    subst ha0
    have hz : InI64 (0 * ((2 ^ b.toNat : Nat) : Int)) := by unfold InI64 I64_MIN I64_MAX; simp
    refine ⟨?_, hz⟩
    unfold chkShl
    have hnb : ¬ (b < 0) := by omega
    simp [hnb]
  · by_cases hb64 : b ≥ 64
    · right
      have hnb : ¬ (b < 0) := by omega
      refine ⟨by simp [chkShl, hnb, ha0, hb64], ?_⟩
      intro hfit
      have hk : 64 ≤ b.toNat := by omega
      have hp_nat : 2 ^ 64 ≤ 2 ^ b.toNat := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      have h64 : 2 ^ 64 = 18446744073709551616 := by decide
      unfold InI64 I64_MIN I64_MAX at hfit
      have habs : (a * ((2 ^ b.toNat : Nat) : Int)).natAbs = a.natAbs * 2 ^ b.toNat := by
        rw [Int.natAbs_mul]; simp
      have ha_pos : 1 ≤ a.natAbs := by
        have := Int.natAbs_pos.mpr ha0; omega
      have hmul := Nat.le_mul_of_pos_left (2 ^ b.toNat) (by omega : 0 < a.natAbs)
      omega
    · have hk : b.toNat < 64 := by omega
      have hnb : ¬ (b < 0) := by omega
      by_cases hfit : InI64 (a * ((2 ^ b.toNat : Nat) : Int))
      · left
        refine ⟨?_, hfit⟩
        unfold chkShl i64ShrS
        simp only [hnb, ↓reduceIte, beq_iff_eq, ha0, hb64, wrapI64_eq_self hfit, int_mul_pow2_ediv,
          bne_self_eq_false, Bool.false_eq_true]
      · right
        refine ⟨?_, hfit⟩
        unfold chkShl
        have hne : i64ShrS (wrapI64 (a * ((2 ^ b.toNat : Nat) : Int))) b.toNat ≠ a := by
          intro hshr
          have heq := shl_shr_check_implies_exact hk hshr
          have hr := wrapI64_in_range (a * ((2 ^ b.toNat : Nat) : Int))
          rw [heq] at hr
          exact hfit hr
        have hne_b : (i64ShrS (wrapI64 (a * ((2 ^ b.toNat : Nat) : Int))) b.toNat != a) = true :=
          bne_iff_ne.mpr hne
        simp only [hnb, ↓reduceIte, beq_iff_eq, ha0, hb64, hne_b]

/-- Negative & boundary tests for `chkShl`: `1 << 63` traps, `-1 << 63 = I64_MIN`, `0 << 100 = 0`, `1 << -1` traps. -/
theorem chkShl_boundary_witnesses :
    chkShl 1 62 = some 4611686018427387904 ∧
    chkShl 1 63 = none ∧
    chkShl (-1) 63 = some I64_MIN ∧
    chkShl (-1) 64 = none ∧
    chkShl 0 100 = some 0 ∧
    chkShl 1 (-1) = none := by
  decide

/-- Structurally-recursive fuel model of `emit_int_pow_rt` (`wasm_rt_embed_core.zed`),
    including the critical early exit `if exp == 0 break` BEFORE squaring `base`! -/
def chkPowLoop (acc base : Int) (exp : Nat) : Nat → Option Int
  | 0 => if exp == 0 then some acc else none
  | fuel + 1 =>
    if exp == 0 then some acc
    else
      let acc1 := if exp % 2 == 1 then chkMul acc base else some acc
      match acc1 with
      | none => none
      | some a' =>
        let e' := exp / 2
        if e' == 0 then some a'
        else
          match chkMul base base with
          | none => none
          | some b' => chkPowLoop a' b' e' fuel

/-- Models `s1_int_pow(base, exp)` from `emit_int_pow_rt` (`wasm_rt_embed_core.zed`). -/
def chkPow (base exp : Int) : Option Int :=
  if exp < 0 then none
  else chkPowLoop 1 base exp.toNat (exp.toNat + 1)

/-- Pure-Init helper: `(b * b) ^ m = b ^ (2 * m)`. -/
theorem int_sq_pow (b : Int) : ∀ m : Nat, (b * b) ^ m = b ^ (2 * m) := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [Int.pow_succ, ih, h2, Int.pow_succ, Int.pow_succ, Int.mul_assoc]

/-- Loop invariant for `chkPowLoop`: if it returns `some r`, then `r = acc * base^exp` and `InI64 r`. -/
theorem chkPowLoop_sound :
    ∀ (fuel : Nat) (acc base : Int) (exp : Nat) (r : Int),
      InI64 acc → InI64 base →
      chkPowLoop acc base exp fuel = some r →
      r = acc * base ^ exp ∧ InI64 r := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc base exp r hacc _ hres
    unfold chkPowLoop at hres
    by_cases he : exp = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte] at hres
      injection hres with hr; subst hr
      exact ⟨by simp, hacc⟩
    · have hbe : (exp == 0) = false := beq_false_of_ne he
      simp [hbe] at hres
  | succ f ih =>
    intro acc base exp r hacc hbase hres
    unfold chkPowLoop at hres
    by_cases he : exp = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte] at hres
      injection hres with hr; subst hr
      exact ⟨by simp, hacc⟩
    · have hbe : (exp == 0) = false := beq_false_of_ne he
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hres
      have hstep : ∀ a', (if exp % 2 == 1 then chkMul acc base else some acc) = some a' →
          a' = (if exp % 2 = 1 then acc * base else acc) ∧ InI64 a' := by
        intro a' ha'
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte] at ha' ⊢
          rcases chkMul_sound_iff hacc hbase with ⟨hsome, hfit⟩ | ⟨hnone, _⟩
          · rw [hsome] at ha'; injection ha' with h1; subst h1; exact ⟨rfl, hfit⟩
          · rw [hnone] at ha'; cases ha'
        · have hbeo : (exp % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hbeo, Bool.false_eq_true, ↓reduceIte, hodd] at ha' ⊢
          injection ha' with h1; subst h1; exact ⟨rfl, hacc⟩
      split at hres
      · cases hres
      · rename_i a' ha'
        have ⟨ha'_eq, ha'_in⟩ := hstep a' ha'
        by_cases he0 : exp / 2 = 0
        · have hn1 : exp = 1 := by omega
          simp only [he0, beq_self_eq_true, ↓reduceIte] at hres
          injection hres with hr_eq
          subst hr_eq
          rw [hn1] at ha'_eq ⊢
          simp only [Nat.one_mod, ↓reduceIte] at ha'_eq
          exact ⟨by rw [ha'_eq, Int.pow_one], ha'_in⟩
        · have he0b : (exp / 2 == 0) = false := beq_false_of_ne he0
          simp only [he0b, Bool.false_eq_true, ↓reduceIte] at hres
          split at hres
          · cases hres
          · rename_i b' hb'
            rcases chkMul_sound_iff hbase hbase with ⟨hsome_b, hfit_b⟩ | ⟨hnone_b, _⟩
            · rw [hsome_b] at hb'
              injection hb' with hb'_eq
              subst hb'_eq
              have ⟨hr_eq, hr_in⟩ := ih a' (base * base) (exp / 2) r ha'_in hfit_b hres
              refine ⟨?_, hr_in⟩
              rw [hr_eq, ha'_eq, int_sq_pow]
              by_cases hodd : exp % 2 = 1
              · simp only [hodd, ↓reduceIte]
                have hn_eq : exp = 2 * (exp / 2) + 1 := by omega
                have hpow_eq : base ^ exp = base ^ (2 * (exp / 2)) * base := by
                  calc base ^ exp = base ^ (2 * (exp / 2) + 1) := congrArg (base ^ ·) hn_eq
                  _ = base ^ (2 * (exp / 2)) * base := Int.pow_succ base (2 * (exp / 2))
                rw [hpow_eq, Int.mul_assoc, Int.mul_comm base (base ^ (2 * (exp / 2)))]
              · simp only [hodd, ↓reduceIte]
                have hn_eq : exp = 2 * (exp / 2) := by omega
                exact congrArg (fun k => acc * base ^ k) hn_eq.symm
            · rw [hnone_b] at hb'; cases hb'

/-- **C61 `pow` Soundness**: If `chkPow base exp = some r`, then `0 ≤ exp`, `r = base ^ exp.toNat`, and `InI64 r`. -/
theorem chkPow_sound {base exp r : Int} (hbase : InI64 base) (hres : chkPow base exp = some r) :
    0 ≤ exp ∧ r = base ^ exp.toNat ∧ InI64 r := by
  unfold chkPow at hres
  by_cases hlt : exp < 0
  · simp [hlt] at hres
  · simp only [hlt, ↓reduceIte] at hres
    have h1 : InI64 1 := by unfold InI64 I64_MIN I64_MAX; omega
    have ⟨hr_eq, hr_in⟩ := chkPowLoop_sound (exp.toNat + 1) 1 base exp.toNat r h1 hbase hres
    exact ⟨by omega, by simpa using hr_eq, hr_in⟩

/-- Concrete `chkPow` boundary witnesses (verifying no spurious overflow on `2^62` and `(-2)^63`,
    and exact trap on `2^63` and negative exponents). -/
theorem chkPow_boundary_witnesses :
    chkPow 2 62 = some 4611686018427387904 ∧
    chkPow 2 63 = none ∧
    chkPow (-2) 63 = some I64_MIN ∧
    chkPow (-2) 64 = none ∧
    chkPow 3 (-1) = none ∧
    chkPow 0 0 = some 1 := by
  decide

/-- Classification of IEEE-754 `f64` values for `IR[#f2i]` truncation (`wasm_bridge.zed`). -/
inductive F64Val where
  | nan
  | posInf
  | negInf
  | finiteTrunc (truncZ : Int)
  deriving DecidableEq, Repr

/-- Post-C61 `IR[#f2i]` lowering (`i64.trunc_f64_s`): traps on `NaN`, `±Inf`, and any float
    whose truncated integer lies outside `[I64_MIN, I64_MAX]`. -/
def f2iChecked : F64Val → Option Int
  | .nan => none
  | .posInf => none
  | .negInf => none
  | .finiteTrunc z => if I64_MIN ≤ z ∧ z ≤ I64_MAX then some z else none

/-- Pre-C61 buggy `IR[#f2i]` lowering (`i64.trunc_sat_f64_s`): silently saturates instead of trapping. -/
def f2iBuggySat : F64Val → Int
  | .nan => 0
  | .posInf => I64_MAX
  | .negInf => I64_MIN
  | .finiteTrunc z =>
    if z < I64_MIN then I64_MIN
    else if z > I64_MAX then I64_MAX
    else z

/-- **C61 `f2i` Soundness**: `f2iChecked` returns `some z` iff the input is finite with `InI64 z`. -/
theorem f2iChecked_sound_iff (x : F64Val) (z : Int) :
    f2iChecked x = some z ↔ (x = .finiteTrunc z ∧ InI64 z) := by
  cases x with
  | nan => simp [f2iChecked]
  | posInf => simp [f2iChecked]
  | negInf => simp [f2iChecked]
  | finiteTrunc w =>
    simp only [f2iChecked, InI64, F64Val.finiteTrunc.injEq]
    split
    · rename_i h
      constructor
      · intro heq; injection heq with hw; subst hw; exact ⟨rfl, h⟩
      · rintro ⟨rfl, _⟩; rfl
    · rename_i h
      constructor
      · intro hc; cases hc
      · rintro ⟨rfl, hw⟩; exact (h hw).elim

/-- **C61 `f2i` Negative Counterexamples**: `NaN`, `+Inf`, `-Inf`, and `2^63` trap under `f2iChecked`,
    whereas pre-C61 `f2iBuggySat` silently saturated them! -/
theorem f2i_negative_counterexamples :
    f2iChecked .nan = none ∧ f2iBuggySat .nan = 0 ∧
    f2iChecked .posInf = none ∧ f2iBuggySat .posInf = I64_MAX ∧
    f2iChecked .negInf = none ∧ f2iBuggySat .negInf = I64_MIN ∧
    f2iChecked (.finiteTrunc 9223372036854775808) = none ∧
    f2iBuggySat (.finiteTrunc 9223372036854775808) = I64_MAX ∧
    f2iChecked (.finiteTrunc I64_MIN) = some I64_MIN := by
  decide

/-- Models `ZIR_INT_MODE` and `desugar_checked_int_func` (`wasm_bridge.zed`, `wasm_rt_embed_io.zed`). -/
inductive ZirIntMode where
  | unchecked
  | checked
  deriving DecidableEq, Repr

inductive ZirArithOp where
  | i64Add
  | i64Sub
  | i64Neg
  | i64Mul
  | other
  deriving DecidableEq, Repr

structure ZirInst where
  op : ZirArithOp
  mode : ZirIntMode
  deriving DecidableEq, Repr

/-- Models `chk = if cx.fn.cryptosafe then ZIR_INT_MODE[#unchecked] else ZIR_INT_MODE[#checked]`. -/
def bridgeSelectIntMode (isCryptosafe : Bool) : ZirIntMode :=
  if isCryptosafe then .unchecked else .checked

/-- Models `desugar_checked_int_func` checking `has_chk` and lowering checked ops to explicit trap ops. -/
def desugarHasChecked (insts : List ZirInst) : Bool :=
  insts.any (fun ins => ins.mode == .checked)

/-- **C61 `@cryptosafe` Constant-Time Preservation**: A `@cryptosafe` function emits exclusively
    `ZIR_INT_MODE[#unchecked]` ops, so `desugar_checked_int_func` sees `has_chk = false` and leaves
    the function body completely untouched (zero data-dependent trap branches!). -/
theorem cryptosafe_skips_checked_desugar (ops : List ZirArithOp) :
    desugarHasChecked (ops.map (fun op => ⟨op, bridgeSelectIntMode true⟩)) = false := by
  induction ops with
  | nil => rfl
  | cons _ _ ih =>
    simp [desugarHasChecked, bridgeSelectIntMode] at ih ⊢

/-- **C61 Non-`@cryptosafe` Enforcement**: Any non-empty non-`@cryptosafe` arithmetic sequence has
    `has_chk = true`, forcing `desugar_checked_int_func` to emit overflow traps. -/
theorem non_cryptosafe_triggers_checked_desugar (op : ZirArithOp) (rest : List ZirArithOp) :
    desugarHasChecked ((op :: rest).map (fun o => ⟨o, bridgeSelectIntMode false⟩)) = true := by
  simp [desugarHasChecked, bridgeSelectIntMode]


/-! ============================================================================
    PART 2: 16-CLASS SIZE-CLASS FREELIST RC ALLOCATOR (C60)
    ============================================================================ -/

/-- Minimum block size (`32` bytes), header size (`24` bytes), `rodataBase` (`512`),
    max freelist class size (`1048576 = 1 MiB`), and max payload (`2147418112`). -/
def MIN_BLOCK_SZ : Nat := 32
def HDR_SZ : Nat := 24
def RODATA_BASE : Nat := 512
def MAX_BIN_SZ : Nat := 1048576
def MAX_ALLOC_PAYLOAD : Nat := 2147418112
def NUM_CLASSES : Nat := 16

/-- Exact size for class `c ∈ 0..15`: `32 * 2^c`. -/
def classSize (c : Nat) : Nat := 32 * 2 ^ c

/-- Models `emit_size_class` in `wasm_rt_embed_alloc.zed`:
    starts at `(cls = 0, sz = 32)`, doubles `sz` and increments `cls` while `sz < need ∧ cls < 16`. -/
def sizeClassLoop (need cls sz : Nat) : Nat → Nat × Nat
  | 0 => (cls, sz)
  | fuel + 1 =>
    if sz ≥ need ∨ cls ≥ 16 then (cls, sz)
    else sizeClassLoop need (cls + 1) (sz * 2) fuel

def sizeClass (need : Nat) : Nat × Nat :=
  sizeClassLoop need 0 32 16

/-- General invariant of `sizeClassLoop`. -/
theorem sizeClassLoop_spec (need : Nat) :
    ∀ fuel cls,
      cls + fuel = 16 →
      (cls > 0 → classSize (cls - 1) < need) →
      let res := sizeClassLoop need cls (classSize cls) fuel
      res.1 ≤ 16 ∧
      res.2 = classSize res.1 ∧
      (res.1 < 16 → need ≤ res.2 ∧ (res.1 > 0 → classSize (res.1 - 1) < need)) ∧
      (res.1 = 16 → MAX_BIN_SZ < need) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cls hsum hprev
    have hc : cls = 16 := by omega
    subst hc
    simp only [sizeClassLoop]
    refine ⟨Nat.le_refl 16, True.intro, fun h => (Nat.lt_irrefl 16 h).elim, fun _ => ?_⟩
    have h15 := hprev (by decide)
    simpa [classSize, MAX_BIN_SZ] using h15
  | succ f ih =>
    intro cls hsum hprev
    unfold sizeClassLoop
    by_cases hstop : classSize cls ≥ need ∨ cls ≥ 16
    · simp only [hstop, ↓reduceIte]
      have hge : need ≤ classSize cls := by omega
      exact ⟨by omega, True.intro, fun _ => ⟨hge, hprev⟩, fun h => by omega⟩
    · simp only [hstop, ↓reduceIte]
      have hlt_need : classSize cls < need := by omega
      have hmul : classSize cls * 2 = classSize (cls + 1) := by
        simp [classSize, Nat.pow_succ, Nat.mul_assoc]
      rw [hmul]
      exact ih (cls + 1) (by omega) (fun _ => by simpa using hlt_need)

/-- **C60 Size-Class Tightness Theorem**: `emit_size_class` returns `(cls, sz)` with `cls ≤ 16`,
    `sz = 32 * 2^cls`, tight fit (`cls < 16 → need ≤ sz` and minimal power-of-2), and
    `cls = 16 ↔ need > 1048576`. -/
theorem sizeClass_spec (need : Nat) :
    let res := sizeClass need
    res.1 ≤ 16 ∧
    res.2 = classSize res.1 ∧
    (res.1 < 16 → need ≤ res.2 ∧ (res.1 > 0 → classSize (res.1 - 1) < need)) ∧
    (res.1 = 16 → MAX_BIN_SZ < need) :=
  sizeClassLoop_spec need 16 0 rfl (fun h => by omega)

/-- **C60 Exact Bin Round-Trip Theorem**: For any `need ≤ 1048576`, `emit_push_free_bin` calling
    `sizeClass sz` on the allocated block's stored size `sz` recovers the EXACT same `(cls, sz)`! -/
theorem sizeClass_roundtrip {need : Nat} (hle : need ≤ MAX_BIN_SZ) :
    let res := sizeClass need
    res.1 < 16 ∧ 32 ≤ res.2 ∧ res.2 ≤ MAX_BIN_SZ ∧ sizeClass res.2 = res := by
  have hspec := sizeClass_spec need
  rcases hEq : sizeClass need with ⟨cls, sz⟩
  rw [hEq] at hspec
  simp only at hspec ⊢
  rcases hspec with ⟨hcl_le, hsz_eq, hlt_spec, h16_spec⟩
  have hcl_lt : cls < 16 := by
    by_cases hlt : cls < 16
    · exact hlt
    · have h16 : cls = 16 := by omega
      have := h16_spec h16
      omega
  have h32 : 32 ≤ sz := by
    rw [hsz_eq]; unfold classSize
    have : 1 ≤ 2 ^ cls := Nat.one_le_pow cls 2 (by decide)
    omega
  have hmax : sz ≤ MAX_BIN_SZ := by
    rw [hsz_eq]; unfold classSize MAX_BIN_SZ
    have : 2 ^ cls ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨hcl_lt, h32, hmax, ?_⟩
  have hspec2 := sizeClass_spec sz
  rcases hEq2 : sizeClass sz with ⟨cls2, sz2⟩
  rw [hEq2] at hspec2
  simp only at hspec2
  rcases hspec2 with ⟨hcl2_le, hsz2_eq, hlt2_spec, h16_2⟩
  have hcl2_lt : cls2 < 16 := by
    by_cases hlt : cls2 < 16
    · exact hlt
    · have := h16_2 (by omega)
      omega
  have ⟨hle2, hmin2⟩ := hlt2_spec hcl2_lt
  have hcls_eq : cls2 = cls := by
    by_cases he : cls2 = cls
    · exact he
    · by_cases hlt : cls2 < cls
      · have hpow : 2 ^ cls2 < 2 ^ cls := Nat.pow_lt_pow_right (by decide) hlt
        rw [hsz_eq, hsz2_eq] at hle2
        unfold classSize at hle2
        omega
      · have hpos : cls2 > 0 := by omega
        have hprev := hmin2 hpos
        have hpow : 2 ^ cls ≤ 2 ^ (cls2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [hsz_eq] at hprev
        unfold classSize at hprev
        omega
  subst hcls_eq
  have hsz_same : sz2 = sz := by rw [hsz2_eq, hsz_eq]
  subst hsz_same
  rfl

/-- A heap block managed by the Wasm32 freelist RC allocator (`[base, base + sz)`). -/
structure Block where
  base : Nat
  sz : Nat
  rc : Int
  deriving DecidableEq, Repr

/-- Two blocks have disjoint linear-memory intervals `[b1.base, b1.base + b1.sz)` and
    `[b2.base, b2.base + b2.sz)`. -/
def BlocksDisjoint (b1 b2 : Block) : Prop :=
  b1.base + b1.sz ≤ b2.base ∨ b2.base + b2.sz ≤ b1.base

theorem BlocksDisjoint.symm {b1 b2 : Block} (h : BlocksDisjoint b1 b2) : BlocksDisjoint b2 b1 := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Pairwise disjointness of a list of blocks (inductive so `whnf` never expands `allBinBlocks`). -/
inductive AllDisjoint : List Block → Prop where
  | nil : AllDisjoint []
  | cons {b : Block} {rest : List Block} :
      (∀ b' ∈ rest, BlocksDisjoint b b') → AllDisjoint rest → AllDisjoint (b :: rest)

theorem allDisjoint_cons_iff {b : Block} {rest : List Block} :
    AllDisjoint (b :: rest) ↔ (∀ b' ∈ rest, BlocksDisjoint b b') ∧ AllDisjoint rest :=
  ⟨fun h => by cases h with | cons h1 h2 => exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .cons h1 h2⟩

/-- Sum of block sizes in a list. -/
def sumSizes : List Block → Nat
  | [] => 0
  | b :: rest => b.sz + sumSizes rest

theorem sumSizes_append (xs ys : List Block) :
    sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
  induction xs with
  | nil => simp [sumSizes]
  | cons x xs ih => simp [sumSizes, ih, Nat.add_assoc]

/-- Collects all free blocks across classes `0..n-1`. -/
def allBinBlocks (bins : Nat → List Block) : Nat → List Block
  | 0 => []
  | n + 1 => allBinBlocks bins n ++ bins n

/-- State of the Wasm32 16-class freelist RC allocator (`wasm_rt_embed_alloc.zed`). -/
structure HeapState where
  heapBase : Nat
  heapPtr : Nat
  live : List Block
  bins : Nat → List Block
  largeFreedBytes : Nat

/-- **Well-Formedness Invariant (`HeapWF`)** for the 16-class freelist RC allocator:
    1. `RODATA_BASE ≤ heapBase ≤ heapPtr`
    2. Every live and free block lies in `[heapBase, heapPtr)` with `sz ≥ 32`
    3. Every live block has `rc ≥ 1`
    4. Every block in `bins c` (`c < 16`) has `sz = classSize c` and `rc = 0`
    5. Live blocks are pairwise disjoint, free-bin blocks are pairwise disjoint, and every live
       block is disjoint from every free-bin block
    6. **Zero-Leak Byte Conservation**:
       `sumSizes(live) + sumSizes(allBins) + largeFreedBytes = heapPtr - heapBase` -/
structure HeapWF (st : HeapState) : Prop where
  base_ge_rodata : RODATA_BASE ≤ st.heapBase
  base_le_ptr : st.heapBase ≤ st.heapPtr
  live_in_bounds : ∀ b ∈ st.live, st.heapBase ≤ b.base ∧ MIN_BLOCK_SZ ≤ b.sz ∧ b.base + b.sz ≤ st.heapPtr
  bins_in_bounds : ∀ b ∈ allBinBlocks st.bins NUM_CLASSES,
    st.heapBase ≤ b.base ∧ MIN_BLOCK_SZ ≤ b.sz ∧ b.base + b.sz ≤ st.heapPtr
  live_rc_pos : ∀ b ∈ st.live, 1 ≤ b.rc
  bins_exact : ∀ c, c < NUM_CLASSES → ∀ b ∈ st.bins c, b.sz = classSize c ∧ b.rc = 0
  live_disjoint : AllDisjoint st.live
  bins_disjoint : AllDisjoint (allBinBlocks st.bins NUM_CLASSES)
  cross_disjoint : ∀ x ∈ st.live, ∀ y ∈ allBinBlocks st.bins NUM_CLASSES, BlocksDisjoint x y
  zero_leak_conservation :
    sumSizes st.live + sumSizes (allBinBlocks st.bins NUM_CLASSES) + st.largeFreedBytes =
      st.heapPtr - st.heapBase

/-- Empty initial heap state at `heapBase ≥ RODATA_BASE`. -/
def HeapState.empty (base : Nat) : HeapState :=
  { heapBase := base, heapPtr := base, live := [], bins := fun _ => [], largeFreedBytes := 0 }

theorem allBinBlocks_empty (n : Nat) : allBinBlocks (fun _ => []) n = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [allBinBlocks, ih]

theorem HeapState.empty_wf {base : Nat} (hb : RODATA_BASE ≤ base) : HeapWF (HeapState.empty base) := by
  refine ⟨hb, Nat.le_refl base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hmem; simp [HeapState.empty] at hmem
  · intro b hmem; simp [HeapState.empty, allBinBlocks_empty] at hmem
  · intro b hmem; simp [HeapState.empty] at hmem
  · intro c _ b hmem; simp [HeapState.empty] at hmem
  · exact .nil
  · rw [HeapState.empty, allBinBlocks_empty]; exact .nil
  · intro x hx; simp [HeapState.empty] at hx
  · simp [HeapState.empty, allBinBlocks_empty, sumSizes]

/-- Helper: updating a single bin `c` in `bins`. -/
def updateBin (bins : Nat → List Block) (c : Nat) (xs : List Block) : Nat → List Block :=
  fun i => if i = c then xs else bins i

theorem allBinBlocks_update_prefix (bins : Nat → List Block) (c : Nat) (xs : List Block) :
    ∀ n, n ≤ c → allBinBlocks (updateBin bins c xs) n = allBinBlocks bins n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
    have hne : k ≠ c := by omega
    simp [allBinBlocks, updateBin, hne, ih (by omega)]

theorem mem_allBinBlocks_iff (bins : Nat → List Block) (b : Block) :
    ∀ n, b ∈ allBinBlocks bins n ↔ ∃ c < n, b ∈ bins c := by
  intro n
  induction n with
  | zero => simp [allBinBlocks]
  | succ k ih =>
    simp only [allBinBlocks, List.mem_append, ih]
    constructor
    · rintro (⟨c, hc, hm⟩ | hm)
      · exact ⟨c, Nat.lt_succ_of_lt hc, hm⟩
      · exact ⟨k, Nat.lt_succ_self k, hm⟩
    · rintro ⟨c, hc, hm⟩
      by_cases hck : c = k
      · subst hck; exact Or.inr hm
      · exact Or.inl ⟨c, by omega, hm⟩

/-- Helper: `AllDisjoint` is preserved under appending disjoint lists. -/
theorem allDisjoint_append_iff (xs ys : List Block) :
    AllDisjoint (xs ++ ys) ↔
      AllDisjoint xs ∧ AllDisjoint ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, BlocksDisjoint x y := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun h => ⟨.nil, h⟩, fun ⟨_, h⟩ => h⟩
  | cons x xs ih =>
    simp only [List.cons_append, allDisjoint_cons_iff, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro ⟨hxy, hxs, hys, hcross⟩
      refine ⟨⟨fun b hb => hxy b (Or.inl hb), hxs⟩, hys, ?_⟩
      intro a ha b hb
      rcases ha with rfl | ha
      · exact hxy b (Or.inr hb)
      · exact hcross a ha b hb
    · rintro ⟨⟨hx, hxs⟩, hys, hcross⟩
      refine ⟨?_, hxs, hys, fun a ha b hb => hcross a (Or.inr ha) b hb⟩
      intro b hb
      rcases hb with hb | hb
      · exact hx b hb
      · exact hcross x (Or.inl rfl) b hb

/-- Combined pairwise disjointness of `live ++ allBinBlocks` follows immediately from `HeapWF`. -/
theorem HeapWF.all_managed_disjoint {st : HeapState} (hwf : HeapWF st) :
    AllDisjoint (st.live ++ allBinBlocks st.bins NUM_CLASSES) :=
  (allDisjoint_append_iff st.live (allBinBlocks st.bins NUM_CLASSES)).mpr
    ⟨hwf.live_disjoint, hwf.bins_disjoint, hwf.cross_disjoint⟩

theorem sumSizes_allBinBlocks_pop (bins : Nat → List Block) (c : Nat) (hd : Block) (tl : List Block)
    (hbin : bins c = hd :: tl) :
    ∀ n, c < n →
      sumSizes (allBinBlocks (updateBin bins c tl) n) + hd.sz = sumSizes (allBinBlocks bins n) := by
  intro n hcn
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBinBlocks, sumSizes_append]
    by_cases hck : k = c
    · subst hck
      rw [allBinBlocks_update_prefix bins k tl k (Nat.le_refl k)]
      simp [updateBin, hbin, sumSizes]
      omega
    · have hlt : c < k := by omega
      have ihk := ih hlt
      simp only [updateBin, hck, ↓reduceIte]
      omega

theorem sumSizes_allBinBlocks_push (bins : Nat → List Block) (c : Nat) (blk : Block) :
    ∀ n, c < n →
      sumSizes (allBinBlocks (updateBin bins c (blk :: bins c)) n) =
        sumSizes (allBinBlocks bins n) + blk.sz := by
  intro n hcn
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBinBlocks, sumSizes_append]
    by_cases hck : k = c
    · subst hck
      rw [allBinBlocks_update_prefix bins k (blk :: bins k) k (Nat.le_refl k)]
      simp [updateBin, sumSizes]
      omega
    · have hlt : c < k := by omega
      have ihk := ih hlt
      simp only [updateBin, hck, ↓reduceIte]
      omega

theorem allDisjoint_allBinBlocks_pop (bins : Nat → List Block) (c : Nat) (hd : Block) (tl : List Block)
    (hbin : bins c = hd :: tl) :
    ∀ n, c < n → AllDisjoint (allBinBlocks bins n) →
      AllDisjoint (allBinBlocks (updateBin bins c tl) n) ∧
      ∀ b ∈ allBinBlocks (updateBin bins c tl) n, BlocksDisjoint hd b := by
  intro n hcn hdisj
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBinBlocks] at hdisj ⊢
    rw [allDisjoint_append_iff] at hdisj ⊢
    rcases hdisj with ⟨hpre, hlast, hcross⟩
    by_cases hck : k = c
    · subst hck
      rw [allBinBlocks_update_prefix bins k tl k (Nat.le_refl k)]
      simp only [updateBin, ↓reduceIte]
      rw [hbin] at hlast hcross
      rw [allDisjoint_cons_iff] at hlast; rcases hlast with ⟨hhd_tl, htl_disj⟩
      refine ⟨⟨hpre, htl_disj, fun x hx y hy => hcross x hx y (List.mem_cons_of_mem hd hy)⟩, ?_⟩
      intro b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact (hcross b hb hd (List.mem_cons_self ..)).symm
      · exact hhd_tl b hb
    · have hlt : c < k := by omega
      have ⟨hpre', hhd_pre⟩ := ih hlt hpre
      simp only [updateBin, hck, ↓reduceIte]
      refine ⟨⟨hpre', hlast, ?_⟩, ?_⟩
      · intro x hx y hy
        rw [mem_allBinBlocks_iff] at hx
        rcases hx with ⟨j, hj, hxj⟩
        have hx_orig : x ∈ allBinBlocks bins k := by
          rw [mem_allBinBlocks_iff]
          by_cases hjc : j = c
          · subst hjc; simp [updateBin] at hxj
            exact ⟨j, hj, by rw [hbin]; exact List.mem_cons_of_mem hd hxj⟩
          · simp [updateBin, hjc] at hxj; exact ⟨j, hj, hxj⟩
        exact hcross x hx_orig y hy
      · intro b hb
        rw [List.mem_append] at hb
        rcases hb with hb | hb
        · exact hhd_pre b hb
        · have hhd_in : hd ∈ allBinBlocks bins k := by
            rw [mem_allBinBlocks_iff]
            exact ⟨c, hlt, by rw [hbin]; exact List.mem_cons_self ..⟩
          exact hcross hd hhd_in b hb

theorem allDisjoint_allBinBlocks_push (bins : Nat → List Block) (c : Nat) (blk : Block) :
    ∀ n, c < n → AllDisjoint (allBinBlocks bins n) →
      (∀ b ∈ allBinBlocks bins n, BlocksDisjoint blk b) →
      AllDisjoint (allBinBlocks (updateBin bins c (blk :: bins c)) n) := by
  intro n hcn hdisj hfresh
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBinBlocks] at hdisj hfresh ⊢
    rw [allDisjoint_append_iff] at hdisj ⊢
    rcases hdisj with ⟨hpre, hlast, hcross⟩
    by_cases hck : k = c
    · subst hck
      rw [allBinBlocks_update_prefix bins k (blk :: bins k) k (Nat.le_refl k)]
      simp only [updateBin, ↓reduceIte]
      refine ⟨hpre, .cons (fun b hb => hfresh b (List.mem_append_right _ hb)) hlast, ?_⟩
      intro x hx y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact (hfresh x (List.mem_append_left _ hx)).symm
      · exact hcross x hx y hy
    · have hlt : c < k := by omega
      have hpre' := ih hlt hpre (fun b hb => hfresh b (List.mem_append_left _ hb))
      simp only [updateBin, hck, ↓reduceIte]
      refine ⟨hpre', hlast, ?_⟩
      intro x hx y hy
      rw [mem_allBinBlocks_iff] at hx
      rcases hx with ⟨j, hj, hxj⟩
      by_cases hjc : j = c
      · subst hjc
        simp only [updateBin, ↓reduceIte, List.mem_cons] at hxj
        rcases hxj with rfl | hxj
        · exact hfresh y (List.mem_append_right _ hy)
        · exact hcross x ((mem_allBinBlocks_iff bins x k).mpr ⟨j, hj, hxj⟩) y hy
      · simp only [updateBin, hjc, ↓reduceIte] at hxj
        exact hcross x ((mem_allBinBlocks_iff bins x k).mpr ⟨j, hj, hxj⟩) y hy

/-- Rounds payload size up to 8-byte alignment: `(nbytes + 7) & ~7`. -/
def align8 (n : Nat) : Nat := ((n + 7) / 8) * 8

/-- Models `emit_rt_alloc_freelist_body` (`wasm_rt_embed_alloc.zed`):
    - Traps (`none`) if `nbytes < 0` or `nbytes > MAX_ALLOC_PAYLOAD` (2147418112).
    - Computes `need = align8(nbytes) + 24` and `(cls, sz) = sizeClass need`.
    - If `cls < 16` and `bins cls` is non-empty, pops its head block (`rc := 1`, zero `heapPtr` growth).
    - Otherwise bumps `heapPtr` by `allocSz` (where `allocSz = if cls < 16 then sz else need`). -/
def rtAlloc (st : HeapState) (nbytes : Int) : Option (Nat × HeapState) :=
  if nbytes < 0 ∨ nbytes > (MAX_ALLOC_PAYLOAD : Int) then none
  else
    let need := align8 nbytes.toNat + HDR_SZ
    let (cls, sz) := sizeClass need
    let allocSz := if cls < NUM_CLASSES then sz else need
    if cls < NUM_CLASSES then
      match st.bins cls with
      | hd :: tl =>
        let blk : Block := { base := hd.base, sz := hd.sz, rc := 1 }
        let st' : HeapState := {
          st with
          live := blk :: st.live
          bins := updateBin st.bins cls tl
        }
        some (blk.base + HDR_SZ, st')
      | [] =>
        let blk : Block := { base := st.heapPtr, sz := allocSz, rc := 1 }
        let st' : HeapState := {
          st with
          heapPtr := st.heapPtr + allocSz
          live := blk :: st.live
        }
        some (blk.base + HDR_SZ, st')
    else
      let blk : Block := { base := st.heapPtr, sz := allocSz, rc := 1 }
      let st' : HeapState := {
        st with
        heapPtr := st.heapPtr + allocSz
        live := blk :: st.live
      }
      some (blk.base + HDR_SZ, st')

/-- **C60 Allocator Soundness (`rtAlloc_preserves_wf`)**:
    `rtAlloc` preserves every `HeapWF` invariant (bounds, bin-class exactness, live RC positivity,
    pairwise interval disjointness, and zero-leak byte conservation) on both the freelist-pop fast
    path and the bump-pointer slow path! -/
theorem rtAlloc_preserves_wf {st st' : HeapState} {nbytes : Int} {ptr : Nat}
    (hwf : HeapWF st) (halloc : rtAlloc st nbytes = some (ptr, st')) :
    HeapWF st' ∧ ∃ blk ∈ st'.live, blk.base + HDR_SZ = ptr ∧ blk.rc = 1 := by
  unfold rtAlloc at halloc
  by_cases hbad : nbytes < 0 ∨ nbytes > (MAX_ALLOC_PAYLOAD : Int)
  · simp [hbad] at halloc
  · simp only [hbad, ↓reduceIte] at halloc
    have hspec := sizeClass_spec (align8 nbytes.toNat + HDR_SZ)
    rcases hsc : sizeClass (align8 nbytes.toNat + HDR_SZ) with ⟨cls, sz⟩
    rw [hsc] at halloc hspec
    simp only at halloc hspec
    rcases hspec with ⟨hcl_le, hsz_eq, hlt_spec, h16_spec⟩
    by_cases hcls : cls < NUM_CLASSES
    · simp only [hcls, ↓reduceIte] at halloc
      cases hbin : st.bins cls with
      | cons hd tl =>
        simp only [hbin] at halloc
        injection halloc with hpair
        have hptr : hd.base + HDR_SZ = ptr := congrArg Prod.fst hpair
        have hst' : st' = { st with live := ⟨hd.base, hd.sz, 1⟩ :: st.live, bins := updateBin st.bins cls tl } :=
          (congrArg Prod.snd hpair).symm
        subst hst'
        have hhd_mem_bins : hd ∈ allBinBlocks st.bins NUM_CLASSES :=
          (mem_allBinBlocks_iff st.bins hd NUM_CLASSES).mpr ⟨cls, hcls, by rw [hbin]; exact List.mem_cons_self ..⟩
        have ⟨hhd_ge, hhd_sz, hhd_le⟩ := hwf.bins_in_bounds hd hhd_mem_bins
        have ⟨hbins'_disj, hhd_bins'_disj⟩ :=
          allDisjoint_allBinBlocks_pop st.bins cls hd tl hbin NUM_CLASSES hcls hwf.bins_disjoint
        refine ⟨?_, ⟨hd.base, hd.sz, 1⟩, List.mem_cons_self .., hptr, rfl⟩
        refine ⟨hwf.base_ge_rodata, hwf.base_le_ptr, ?_, ?_, ?_, ?_, ?_, hbins'_disj, ?_, ?_⟩
        · intro b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact ⟨hhd_ge, hhd_sz, hhd_le⟩
          · exact hwf.live_in_bounds b hb
        · intro b hb
          rw [mem_allBinBlocks_iff] at hb
          rcases hb with ⟨j, hj, hbj⟩
          by_cases hjc : j = cls
          · subst hjc; simp [updateBin] at hbj
            exact hwf.bins_in_bounds b ((mem_allBinBlocks_iff st.bins b NUM_CLASSES).mpr
              ⟨j, hj, by rw [hbin]; exact List.mem_cons_of_mem hd hbj⟩)
          · simp [updateBin, hjc] at hbj
            exact hwf.bins_in_bounds b ((mem_allBinBlocks_iff st.bins b NUM_CLASSES).mpr ⟨j, hj, hbj⟩)
        · intro b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact Int.le_refl 1
          · exact hwf.live_rc_pos b hb
        · intro c hc b hb
          by_cases hcc : c = cls
          · subst hcc; simp [updateBin] at hb
            exact hwf.bins_exact c hc b (by rw [hbin]; exact List.mem_cons_of_mem hd hb)
          · simp [updateBin, hcc] at hb
            exact hwf.bins_exact c hc b hb
        · exact .cons (fun b hb => (hwf.cross_disjoint b hb hd hhd_mem_bins).symm) hwf.live_disjoint
        · intro x hx y hy
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hhd_bins'_disj y hy
          · rw [mem_allBinBlocks_iff] at hy
            rcases hy with ⟨j, hj, hyj⟩
            by_cases hjc : j = cls
            · subst hjc; simp [updateBin] at hyj
              exact hwf.cross_disjoint x hx y ((mem_allBinBlocks_iff st.bins y NUM_CLASSES).mpr
                ⟨j, hj, by rw [hbin]; exact List.mem_cons_of_mem hd hyj⟩)
            · simp [updateBin, hjc] at hyj
              exact hwf.cross_disjoint x hx y ((mem_allBinBlocks_iff st.bins y NUM_CLASSES).mpr ⟨j, hj, hyj⟩)
        · have hpop_sum := sumSizes_allBinBlocks_pop st.bins cls hd tl hbin NUM_CLASSES hcls
          have hcons := hwf.zero_leak_conservation
          change hd.sz + sumSizes st.live + sumSizes (allBinBlocks (updateBin st.bins cls tl) NUM_CLASSES) +
              st.largeFreedBytes = st.heapPtr - st.heapBase
          generalize sumSizes (allBinBlocks (updateBin st.bins cls tl) NUM_CLASSES) = S1 at hpop_sum ⊢
          generalize sumSizes (allBinBlocks st.bins NUM_CLASSES) = S0 at hpop_sum hcons
          omega
      | nil =>
        simp only [hbin] at halloc
        injection halloc with hpair
        have hptr : st.heapPtr + HDR_SZ = ptr := congrArg Prod.fst hpair
        have hst' : st' = { st with heapPtr := st.heapPtr + sz, live := ⟨st.heapPtr, sz, 1⟩ :: st.live } :=
          (congrArg Prod.snd hpair).symm
        subst hst'
        have hsz32 : MIN_BLOCK_SZ ≤ sz := by
          rw [hsz_eq]; unfold classSize MIN_BLOCK_SZ
          have : 1 ≤ 2 ^ cls := Nat.one_le_pow cls 2 (by decide)
          omega
        refine ⟨?_, ⟨st.heapPtr, sz, 1⟩, List.mem_cons_self .., hptr, rfl⟩
        refine ⟨hwf.base_ge_rodata, Nat.le_trans hwf.base_le_ptr (Nat.le_add_right _ _), ?_, ?_, ?_,
          hwf.bins_exact, ?_, hwf.bins_disjoint, ?_, ?_⟩
        · intro b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact ⟨hwf.base_le_ptr, hsz32, Nat.le_refl _⟩
          · have ⟨h1, h2, h3⟩ := hwf.live_in_bounds b hb
            exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _)⟩
        · intro b hb
          have ⟨h1, h2, h3⟩ := hwf.bins_in_bounds b hb
          exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _)⟩
        · intro b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact Int.le_refl 1
          · exact hwf.live_rc_pos b hb
        · exact .cons (fun b hb => Or.inr (hwf.live_in_bounds b hb).2.2) hwf.live_disjoint
        · intro x hx y hy
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inr (hwf.bins_in_bounds y hy).2.2
          · exact hwf.cross_disjoint x hx y hy
        · have hcons := hwf.zero_leak_conservation
          have hle := hwf.base_le_ptr
          change sz + sumSizes st.live + sumSizes (allBinBlocks st.bins NUM_CLASSES) + st.largeFreedBytes =
            st.heapPtr + sz - st.heapBase
          generalize sumSizes (allBinBlocks st.bins NUM_CLASSES) = S0 at hcons ⊢
          omega
    · simp only [hcls, ↓reduceIte] at halloc
      injection halloc with hpair
      have hptr : st.heapPtr + HDR_SZ = ptr := congrArg Prod.fst hpair
      have hst' : st' = { st with heapPtr := st.heapPtr + (align8 nbytes.toNat + HDR_SZ),
                                  live := ⟨st.heapPtr, align8 nbytes.toNat + HDR_SZ, 1⟩ :: st.live } :=
        (congrArg Prod.snd hpair).symm
      subst hst'
      have hneed32 : MIN_BLOCK_SZ ≤ align8 nbytes.toNat + HDR_SZ := by
        have h16 := h16_spec (by unfold NUM_CLASSES at hcls; omega)
        unfold MAX_BIN_SZ MIN_BLOCK_SZ at *; omega
      refine ⟨?_, ⟨st.heapPtr, align8 nbytes.toNat + HDR_SZ, 1⟩, List.mem_cons_self .., hptr, rfl⟩
      refine ⟨hwf.base_ge_rodata, Nat.le_trans hwf.base_le_ptr (Nat.le_add_right _ _), ?_, ?_, ?_,
        hwf.bins_exact, ?_, hwf.bins_disjoint, ?_, ?_⟩
      · intro b hb
        rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨hwf.base_le_ptr, hneed32, Nat.le_refl _⟩
        · have ⟨h1, h2, h3⟩ := hwf.live_in_bounds b hb
          exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _)⟩
      · intro b hb
        have ⟨h1, h2, h3⟩ := hwf.bins_in_bounds b hb
        exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _)⟩
      · intro b hb
        rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact Int.le_refl 1
        · exact hwf.live_rc_pos b hb
      · exact .cons (fun b hb => Or.inr (hwf.live_in_bounds b hb).2.2) hwf.live_disjoint
      · intro x hx y hy
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inr (hwf.bins_in_bounds y hy).2.2
        · exact hwf.cross_disjoint x hx y hy
      · have hcons := hwf.zero_leak_conservation
        have hle := hwf.base_le_ptr
        change (align8 nbytes.toNat + HDR_SZ) + sumSizes st.live +
            sumSizes (allBinBlocks st.bins NUM_CLASSES) + st.largeFreedBytes =
          st.heapPtr + (align8 nbytes.toNat + HDR_SZ) - st.heapBase
        generalize sumSizes (allBinBlocks st.bins NUM_CLASSES) = S0 at hcons ⊢
        omega

/-- Models `s1_rc_dup(ptr)` (`wasm_rt_embed_core.zed`):
    - If `ptr < RODATA_BASE`: no-op (`some st`).
    - Otherwise looks up `base = ptr - HDR_SZ` in `live`:
      * If found with `rc ≥ 1`, increments `rc`.
      * If freed (not in `live`) or `rc ≤ 0`: **traps (`none`)** (UAF guard!). -/
def rcDupLive (base : Nat) : List Block → Option (List Block)
  | [] => none
  | b :: rest =>
    if b.base == base then
      if b.rc ≤ 0 then none else some ({ b with rc := b.rc + 1 } :: rest)
    else
      match rcDupLive base rest with
      | none => none
      | some rest' => some (b :: rest')

def rcDup (st : HeapState) (ptr : Nat) : Option HeapState :=
  if ptr < RODATA_BASE then some st
  else
    match rcDupLive (ptr - HDR_SZ) st.live with
    | none => none
    | some live' => some { st with live := live' }

/-- Helper: `rcDupLive` preserves `base` and `sz` of every block, keeps `rc ≥ 1`, and preserves `sumSizes`. -/
theorem rcDupLive_preserves (base : Nat) :
    ∀ xs xs', rcDupLive base xs = some xs' →
      sumSizes xs' = sumSizes xs ∧
      (∀ b ∈ xs', ∃ b0 ∈ xs, b.base = b0.base ∧ b.sz = b0.sz ∧ (1 ≤ b0.rc → 1 ≤ b.rc)) ∧
      (AllDisjoint xs → AllDisjoint xs') ∧
      (∀ y, (∀ x ∈ xs, BlocksDisjoint x y) → ∀ x ∈ xs', BlocksDisjoint x y) := by
  intro xs
  induction xs with
  | nil => intro xs' h; simp [rcDupLive] at h
  | cons blk rest ih =>
    intro xs' h
    unfold rcDupLive at h
    by_cases heq : blk.base = base
    · have hbe : (blk.base == base) = true := beq_iff_eq.mpr heq
      simp only [hbe, ↓reduceIte] at h
      by_cases hrc : blk.rc ≤ 0
      · simp [hrc] at h
      · simp only [hrc, ↓reduceIte] at h
        injection h with hxs'
        subst hxs'
        refine ⟨by simp [sumSizes], ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨blk, List.mem_cons_self .., rfl, rfl, fun h1 => by simp; omega⟩
          · exact ⟨x, List.mem_cons_of_mem blk hx, rfl, rfl, id⟩
        · intro hd
          rw [allDisjoint_cons_iff] at hd; rcases hd with ⟨hb_rest, hrest⟩
          exact .cons (fun x hx => hb_rest x hx) hrest
        · intro y hy x hx
          rw [List.mem_cons] at hx
          rcases hx with hxeq | hx
          · rw [hxeq]; exact hy blk (List.mem_cons_self ..)
          · exact hy x (List.mem_cons_of_mem blk hx)
    · have hbe : (blk.base == base) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : rcDupLive base rest with
      | none => simp [hrec] at h
      | some rest' =>
        simp only [hrec] at h
        injection h with hxs'
        subst hxs'
        have ⟨hsum, hmem, hdisj, hcross⟩ := ih rest' hrec
        refine ⟨by simp [sumSizes, hsum], ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with hxeq | hx
          · rw [hxeq]; exact ⟨blk, List.mem_cons_self .., rfl, rfl, id⟩
          · rcases hmem x hx with ⟨b0, hb0, h1, h2, h3⟩
            exact ⟨b0, List.mem_cons_of_mem blk hb0, h1, h2, h3⟩
        · intro hd
          rw [allDisjoint_cons_iff] at hd; rcases hd with ⟨hb_rest, hrest⟩
          exact .cons (fun x hx => (hcross blk (fun y hy => (hb_rest y hy).symm) x hx).symm) (hdisj hrest)
        · intro y hy x hx
          rw [List.mem_cons] at hx
          rcases hx with hxeq | hx
          · rw [hxeq]; exact hy blk (List.mem_cons_self ..)
          · exact hcross y (fun z hz => hy z (List.mem_cons_of_mem blk hz)) x hx

/-- **C60 `rcDup` Soundness**: `s1_rc_dup` preserves `HeapWF` (never corrupts disjointness or
    byte conservation, and traps on UAF). -/
theorem rcDup_preserves_wf {st st' : HeapState} {ptr : Nat}
    (hwf : HeapWF st) (hdup : rcDup st ptr = some st') : HeapWF st' := by
  unfold rcDup at hdup
  by_cases hro : ptr < RODATA_BASE
  · simp only [hro, ↓reduceIte] at hdup
    injection hdup with h1; subst h1; exact hwf
  · simp only [hro, ↓reduceIte] at hdup
    cases hrec : rcDupLive (ptr - HDR_SZ) st.live with
    | none => simp [hrec] at hdup
    | some live' =>
      simp only [hrec] at hdup
      injection hdup with hst'
      subst hst'
      have ⟨hsum, hmem, hdisj_live, hcross_live⟩ := rcDupLive_preserves (ptr - HDR_SZ) st.live live' hrec
      refine ⟨hwf.base_ge_rodata, hwf.base_le_ptr, ?_, hwf.bins_in_bounds, ?_, hwf.bins_exact,
        hdisj_live hwf.live_disjoint, hwf.bins_disjoint, ?_, ?_⟩
      · intro b hb
        rcases hmem b hb with ⟨b0, hb0, hb_eq, hsz_eq, _⟩
        have ⟨h1, h2, h3⟩ := hwf.live_in_bounds b0 hb0
        rw [hb_eq, hsz_eq]; exact ⟨h1, h2, h3⟩
      · intro b hb
        rcases hmem b hb with ⟨b0, hb0, _, _, hrc⟩
        exact hrc (hwf.live_rc_pos b0 hb0)
      · intro x hx y hy
        exact hcross_live y (fun z hz => hwf.cross_disjoint z hz y hy) x hx
      · have hcons := hwf.zero_leak_conservation
        change sumSizes live' + sumSizes (allBinBlocks st.bins NUM_CLASSES) + st.largeFreedBytes =
          st.heapPtr - st.heapBase
        rw [hsum]
        exact hcons

/-- Removes a block with `base` from `live` (decrementing `rc` if `> 1`, or returning the freed
    block if `rc == 1`, or trapping `none` if not found / `rc ≤ 0`). -/
inductive DropRes where
  | decremented (live' : List Block)
  | freed (blk : Block) (live' : List Block)

def rcDropLive (base : Nat) : List Block → Option DropRes
  | [] => none
  | b :: rest =>
    if b.base == base then
      if b.rc ≤ 0 then none
      else if b.rc == 1 then some (.freed { b with rc := 0 } rest)
      else some (.decremented ({ b with rc := b.rc - 1 } :: rest))
    else
      match rcDropLive base rest with
      | none => none
      | some (.decremented rest') => some (.decremented (b :: rest'))
      | some (.freed blk rest') => some (.freed blk (b :: rest'))

/-- Models `emit_rc_drop_freelist_body` (`wasm_rt_embed_alloc.zed`):
    - If `ptr < RODATA_BASE`: no-op (`some st`).
    - If `base = ptr - HDR_SZ` is not live (double-free!): **traps (`none`)**.
    - If `rc > 1`: decrements `rc`.
    - If `rc = 1`: removes from `live`, and if `32 ≤ sz ≤ 1048576` pushes onto `bins cls`
      (matching `emit_push_free_bin`), else accounts for it in `largeFreedBytes`. -/
def rcDrop (st : HeapState) (ptr : Nat) : Option HeapState :=
  if ptr < RODATA_BASE then some st
  else
    match rcDropLive (ptr - HDR_SZ) st.live with
    | none => none
    | some (.decremented live') => some { st with live := live' }
    | some (.freed blk live') =>
      if MIN_BLOCK_SZ ≤ blk.sz ∧ blk.sz ≤ MAX_BIN_SZ then
        let (cls, _) := sizeClass blk.sz
        if cls < NUM_CLASSES then
          some { st with live := live', bins := updateBin st.bins cls (blk :: st.bins cls) }
        else
          some { st with live := live', largeFreedBytes := st.largeFreedBytes + blk.sz }
      else
        some { st with live := live', largeFreedBytes := st.largeFreedBytes + blk.sz }

/-- Structural lemma for `rcDropLive`. -/
theorem rcDropLive_spec (base : Nat) :
    ∀ xs res, rcDropLive base xs = some res →
      match res with
      | .decremented xs' =>
        sumSizes xs' = sumSizes xs ∧
        (∀ b ∈ xs', ∃ b0 ∈ xs, b.base = b0.base ∧ b.sz = b0.sz ∧ (1 ≤ b0.rc → 1 ≤ b.rc)) ∧
        (AllDisjoint xs → AllDisjoint xs') ∧
        (∀ y, (∀ x ∈ xs, BlocksDisjoint x y) → ∀ x ∈ xs', BlocksDisjoint x y)
      | .freed blk xs' =>
        blk.rc = 0 ∧
        (∃ b0 ∈ xs, blk.base = b0.base ∧ blk.sz = b0.sz) ∧
        sumSizes xs' + blk.sz = sumSizes xs ∧
        (∀ b ∈ xs', b ∈ xs) ∧
        (AllDisjoint xs → AllDisjoint xs' ∧ ∀ b ∈ xs', BlocksDisjoint blk b) ∧
        (∀ y, (∀ x ∈ xs, BlocksDisjoint x y) → BlocksDisjoint blk y ∧ ∀ x ∈ xs', BlocksDisjoint x y) := by
  intro xs
  induction xs with
  | nil => intro res h; simp [rcDropLive] at h
  | cons b rest ih =>
    intro res h
    unfold rcDropLive at h
    by_cases heq : b.base = base
    · have hbe : (b.base == base) = true := beq_iff_eq.mpr heq
      simp only [hbe, ↓reduceIte] at h
      by_cases hrc0 : b.rc ≤ 0
      · simp [hrc0] at h
      · simp only [hrc0, ↓reduceIte] at h
        by_cases hrc1 : b.rc = 1
        · have hbe1 : (b.rc == 1) = true := beq_iff_eq.mpr hrc1
          simp only [hbe1, ↓reduceIte] at h
          injection h with hres; subst hres
          refine ⟨rfl, ⟨b, List.mem_cons_self .., rfl, rfl⟩, by simp [sumSizes]; omega,
            fun x hx => List.mem_cons_of_mem b hx, ?_, ?_⟩
          · intro hd; rw [allDisjoint_cons_iff] at hd; rcases hd with ⟨hb_r, hr⟩
            exact ⟨hr, fun x hx => hb_r x hx⟩
          · intro y hy
            exact ⟨hy b (List.mem_cons_self ..), fun x hx => hy x (List.mem_cons_of_mem b hx)⟩
        · have hbe1 : (b.rc == 1) = false := beq_false_of_ne hrc1
          simp only [hbe1, Bool.false_eq_true, ↓reduceIte] at h
          injection h with hres; subst hres
          refine ⟨by simp [sumSizes], ?_, ?_, ?_⟩
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨b, List.mem_cons_self .., rfl, rfl, fun _ => by simp; omega⟩
            · exact ⟨x, List.mem_cons_of_mem b hx, rfl, rfl, id⟩
          · intro hd; rw [allDisjoint_cons_iff] at hd; rcases hd with ⟨hb_r, hr⟩
            exact .cons (fun x hx => hb_r x hx) hr
          · intro y hy x hx
            rw [List.mem_cons] at hx
            rcases hx with hxeq | hx
            · rw [hxeq]; exact hy b (List.mem_cons_self ..)
            · exact hy x (List.mem_cons_of_mem b hx)
    · have hbe : (b.base == base) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : rcDropLive base rest with
      | none => simp [hrec] at h
      | some r0 =>
        have hspec := ih r0 hrec
        cases r0 with
        | decremented rest' =>
          simp only [hrec] at h
          injection h with hres; subst hres
          rcases hspec with ⟨hsum, hmem, hdisj, hcross⟩
          refine ⟨by simp [sumSizes, hsum], ?_, ?_, ?_⟩
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with hxeq | hx
            · rw [hxeq]; exact ⟨b, List.mem_cons_self .., rfl, rfl, id⟩
            · rcases hmem x hx with ⟨b0, hb0, h1, h2, h3⟩
              exact ⟨b0, List.mem_cons_of_mem b hb0, h1, h2, h3⟩
          · intro hd; rw [allDisjoint_cons_iff] at hd; rcases hd with ⟨hb_r, hr⟩
            exact .cons (fun x hx => (hcross b (fun y hy => (hb_r y hy).symm) x hx).symm) (hdisj hr)
          · intro y hy x hx
            rw [List.mem_cons] at hx
            rcases hx with hxeq | hx
            · rw [hxeq]; exact hy b (List.mem_cons_self ..)
            · exact hcross y (fun z hz => hy z (List.mem_cons_of_mem b hz)) x hx
        | freed blk rest' =>
          simp only [hrec] at h
          injection h with hres; subst hres
          rcases hspec with ⟨hrc0, ⟨b0, hb0, hb_eq, hsz_eq⟩, hsum, hsub, hdisj, hcross⟩
          refine ⟨hrc0, ⟨b0, List.mem_cons_of_mem b hb0, hb_eq, hsz_eq⟩,
            by simp [sumSizes]; omega, ?_, ?_, ?_⟩
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem b (hsub x hx)
          · intro hd
            rw [allDisjoint_cons_iff] at hd; rcases hd with ⟨hb_r, hr⟩
            have ⟨hr', hblk_r'⟩ := hdisj hr
            have ⟨hblk_b, _⟩ := hcross b (fun z hz => (hb_r z hz).symm)
            refine ⟨.cons (fun x hx => hb_r x (hsub x hx)) hr', ?_⟩
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hblk_b
            · exact hblk_r' x hx
          · intro y hy
            have ⟨hblk_y, hr'_y⟩ := hcross y (fun z hz => hy z (List.mem_cons_of_mem b hz))
            refine ⟨hblk_y, ?_⟩
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with hxeq | hx
            · rw [hxeq]; exact hy b (List.mem_cons_self ..)
            · exact hr'_y x hx

/-- **C60 `rcDrop` Soundness (`rcDrop_preserves_wf`)**:
    When every live block with `sz ≤ 1048576` has an exact power-of-2 class size (which holds for
    every block allocated by `rtAlloc`), `s1_rc_drop` preserves `HeapWF` including pairwise
    disjointness and exact zero-leak byte conservation! -/
theorem rcDrop_preserves_wf {st st' : HeapState} {ptr : Nat}
    (hwf : HeapWF st)
    (hlive_cls : ∀ b ∈ st.live, b.sz ≤ MAX_BIN_SZ → ∃ c < NUM_CLASSES, b.sz = classSize c)
    (hdrop : rcDrop st ptr = some st') : HeapWF st' := by
  unfold rcDrop at hdrop
  by_cases hro : ptr < RODATA_BASE
  · simp only [hro, ↓reduceIte] at hdrop
    injection hdrop with h1; subst h1; exact hwf
  · simp only [hro, ↓reduceIte] at hdrop
    cases hrec : rcDropLive (ptr - HDR_SZ) st.live with
    | none => simp [hrec] at hdrop
    | some res =>
      have hspec := rcDropLive_spec (ptr - HDR_SZ) st.live res hrec
      cases res with
      | decremented live' =>
        simp only [hrec] at hdrop
        injection hdrop with hst'; subst hst'
        rcases hspec with ⟨hsum, hmem, hdisj_l, hcross_l⟩
        refine ⟨hwf.base_ge_rodata, hwf.base_le_ptr, ?_, hwf.bins_in_bounds, ?_, hwf.bins_exact,
          hdisj_l hwf.live_disjoint, hwf.bins_disjoint, ?_, ?_⟩
        · intro b hb
          rcases hmem b hb with ⟨b0, hb0, h1, h2, _⟩
          have ⟨hb1, hb2, hb3⟩ := hwf.live_in_bounds b0 hb0
          rw [h1, h2]; exact ⟨hb1, hb2, hb3⟩
        · intro b hb
          rcases hmem b hb with ⟨b0, hb0, _, _, hrc⟩
          exact hrc (hwf.live_rc_pos b0 hb0)
        · intro x hx y hy
          exact hcross_l y (fun z hz => hwf.cross_disjoint z hz y hy) x hx
        · have hcons := hwf.zero_leak_conservation
          change sumSizes live' + sumSizes (allBinBlocks st.bins NUM_CLASSES) + st.largeFreedBytes =
            st.heapPtr - st.heapBase
          rw [hsum]; exact hcons
      | freed blk live' =>
        simp only [hrec] at hdrop
        rcases hspec with ⟨hblk_rc0, ⟨b0, hb0, hblk_base, hblk_sz⟩, hsum, hsub, hdisj_l, hcross_l⟩
        have ⟨hlive'_d, hblk_live'_d⟩ := hdisj_l hwf.live_disjoint
        have ⟨hb0_ge, hb0_sz, hb0_le⟩ := hwf.live_in_bounds b0 hb0
        have hblk_bounds : st.heapBase ≤ blk.base ∧ MIN_BLOCK_SZ ≤ blk.sz ∧ blk.base + blk.sz ≤ st.heapPtr := by
          rw [hblk_base, hblk_sz]; exact ⟨hb0_ge, hb0_sz, hb0_le⟩
        have hblk_bins_d : ∀ y ∈ allBinBlocks st.bins NUM_CLASSES, BlocksDisjoint blk y :=
          fun y hy => (hcross_l y (fun z hz => hwf.cross_disjoint z hz y hy)).1
        by_cases hbin_rng : MIN_BLOCK_SZ ≤ blk.sz ∧ blk.sz ≤ MAX_BIN_SZ
        · rw [ite_eq_left hbin_rng] at hdrop
          have hrt := sizeClass_roundtrip hbin_rng.2
          rcases hsc : sizeClass blk.sz with ⟨cls, sz⟩
          rw [hsc] at hdrop hrt
          simp only at hdrop hrt
          rcases hrt with ⟨hcl_lt, _, _, _⟩
          have hcl_lt' : cls < NUM_CLASSES := hcl_lt
          simp only [hcl_lt', ↓reduceIte] at hdrop
          injection hdrop with hst'; subst hst'
          have hsz_exact : blk.sz = classSize cls := by
            have ⟨c0, hc0_lt, hc0_eq⟩ := hlive_cls b0 hb0 (by rw [← hblk_sz]; exact hbin_rng.2)
            rw [← hblk_sz] at hc0_eq
            have hspec_c := sizeClass_spec blk.sz
            rw [hsc] at hspec_c
            simp only at hspec_c
            rcases hspec_c with ⟨_, hsz_c, hlt_c, _⟩
            have ⟨hle_c, hmin_c⟩ := hlt_c hcl_lt
            have hcc : cls = c0 := by
              by_cases he : cls = c0
              · exact he
              · by_cases hlt : cls < c0
                · have hpow : 2 ^ cls < 2 ^ c0 := Nat.pow_lt_pow_right (by decide) hlt
                  rw [hc0_eq, hsz_c] at hle_c; unfold classSize at hle_c; omega
                · have hprev := hmin_c (by omega)
                  have hpow : 2 ^ c0 ≤ 2 ^ (cls - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  rw [hc0_eq] at hprev; unfold classSize at hprev; omega
            rw [hcc, hc0_eq]
          refine ⟨hwf.base_ge_rodata, hwf.base_le_ptr, ?_, ?_, ?_, ?_, hlive'_d,
            allDisjoint_allBinBlocks_push st.bins cls blk NUM_CLASSES hcl_lt' hwf.bins_disjoint hblk_bins_d,
            ?_, ?_⟩
          · intro b hb; exact hwf.live_in_bounds b (hsub b hb)
          · intro b hb
            rw [mem_allBinBlocks_iff] at hb
            rcases hb with ⟨j, hj, hbj⟩
            by_cases hjc : j = cls
            · subst hjc
              simp only [updateBin, ↓reduceIte, List.mem_cons] at hbj
              rcases hbj with rfl | hbj
              · exact hblk_bounds
              · exact hwf.bins_in_bounds b ((mem_allBinBlocks_iff st.bins b NUM_CLASSES).mpr ⟨j, hj, hbj⟩)
            · simp only [updateBin, hjc, ↓reduceIte] at hbj
              exact hwf.bins_in_bounds b ((mem_allBinBlocks_iff st.bins b NUM_CLASSES).mpr ⟨j, hj, hbj⟩)
          · intro b hb; exact hwf.live_rc_pos b (hsub b hb)
          · intro c hc b hb
            by_cases hcc : c = cls
            · subst hcc
              simp only [updateBin, ↓reduceIte, List.mem_cons] at hb
              rcases hb with rfl | hb
              · exact ⟨hsz_exact, hblk_rc0⟩
              · exact hwf.bins_exact c hc b hb
            · simp only [updateBin, hcc, ↓reduceIte] at hb
              exact hwf.bins_exact c hc b hb
          · intro x hx y hy
            rw [mem_allBinBlocks_iff] at hy
            rcases hy with ⟨j, hj, hyj⟩
            by_cases hjc : j = cls
            · subst hjc
              simp only [updateBin, ↓reduceIte, List.mem_cons] at hyj
              rcases hyj with rfl | hyj
              · exact (hblk_live'_d x hx).symm
              · exact hwf.cross_disjoint x (hsub x hx) y ((mem_allBinBlocks_iff st.bins y NUM_CLASSES).mpr ⟨j, hj, hyj⟩)
            · simp only [updateBin, hjc, ↓reduceIte] at hyj
              exact hwf.cross_disjoint x (hsub x hx) y ((mem_allBinBlocks_iff st.bins y NUM_CLASSES).mpr ⟨j, hj, hyj⟩)
          · have hpush_sum := sumSizes_allBinBlocks_push st.bins cls blk NUM_CLASSES hcl_lt'
            have hcons := hwf.zero_leak_conservation
            change sumSizes live' + sumSizes (allBinBlocks (updateBin st.bins cls (blk :: st.bins cls)) NUM_CLASSES) +
                st.largeFreedBytes = st.heapPtr - st.heapBase
            generalize sumSizes (allBinBlocks (updateBin st.bins cls (blk :: st.bins cls)) NUM_CLASSES) = S1 at hpush_sum ⊢
            generalize sumSizes (allBinBlocks st.bins NUM_CLASSES) = S0 at hpush_sum hcons
            omega
        · rw [ite_eq_right hbin_rng] at hdrop
          injection hdrop with hst'; subst hst'
          refine ⟨hwf.base_ge_rodata, hwf.base_le_ptr, ?_, hwf.bins_in_bounds, ?_, hwf.bins_exact,
            hlive'_d, hwf.bins_disjoint, ?_, ?_⟩
          · intro b hb; exact hwf.live_in_bounds b (hsub b hb)
          · intro b hb; exact hwf.live_rc_pos b (hsub b hb)
          · intro x hx y hy; exact hwf.cross_disjoint x (hsub x hx) y hy
          · have hcons := hwf.zero_leak_conservation
            change sumSizes live' + sumSizes (allBinBlocks st.bins NUM_CLASSES) +
                (st.largeFreedBytes + blk.sz) = st.heapPtr - st.heapBase
            generalize sumSizes (allBinBlocks st.bins NUM_CLASSES) = S0 at hcons ⊢
            omega

/-- **C60 Steady-State Zero-Leak Reuse Theorem**: Allocating an 8-byte payload (`total_sz = 32`),
    dropping it, and allocating again reuses the EXACT same pointer (`1048`) with ZERO `heapPtr` growth! -/
theorem freelist_steady_state_zero_leak_reuse :
    let st0 := HeapState.empty 1024
    ∃ p1 st1 st2 p2 st3,
      rtAlloc st0 8 = some (p1, st1) ∧
      rcDrop st1 p1 = some st2 ∧
      rtAlloc st2 8 = some (p2, st3) ∧
      p1 = p2 ∧ st3.heapPtr = st1.heapPtr ∧ st2.live = [] := by
  have h1 : rtAlloc (HeapState.empty 1024) 8 =
      some (1048, { heapBase := 1024, heapPtr := 1056, live := [⟨1024, 32, 1⟩],
                    bins := fun _ => [], largeFreedBytes := 0 }) := by
    simp [HeapState.empty, rtAlloc, align8, HDR_SZ, MAX_ALLOC_PAYLOAD, sizeClass, sizeClassLoop, NUM_CLASSES]
  let st1 : HeapState := { heapBase := 1024, heapPtr := 1056, live := [⟨1024, 32, 1⟩],
                           bins := fun _ => [], largeFreedBytes := 0 }
  let st2 : HeapState := { heapBase := 1024, heapPtr := 1056, live := [],
                           bins := updateBin (fun _ => []) 0 [⟨1024, 32, 0⟩], largeFreedBytes := 0 }
  let st3 : HeapState := { heapBase := 1024, heapPtr := 1056, live := [⟨1024, 32, 1⟩],
                           bins := updateBin (updateBin (fun _ => []) 0 [⟨1024, 32, 0⟩]) 0 [],
                           largeFreedBytes := 0 }
  refine ⟨1048, st1, st2, 1048, st3, h1, ?_, ?_, rfl, rfl, rfl⟩
  · simp [st1, st2, rcDrop, rcDropLive, RODATA_BASE, HDR_SZ, MIN_BLOCK_SZ, MAX_BIN_SZ,
          sizeClass, sizeClassLoop, NUM_CLASSES]
  · simp [st2, st3, rtAlloc, align8, HDR_SZ, MAX_ALLOC_PAYLOAD, sizeClass, sizeClassLoop,
          NUM_CLASSES, updateBin]

/-- **C60 Negative Controls**:
    1. Negative allocation (`nbytes = -1`) traps (`none`)!
    2. Oversized allocation (`nbytes = 2147418113`) traps (`none`)!
    3. Double-free (`rcDrop` twice on the same `rc=1` pointer) traps (`none`)!
    4. Use-after-free (`rcDup` after `rcDrop` to 0) traps (`none`)! -/
theorem freelist_negative_controls :
    let st0 := HeapState.empty 1024
    rtAlloc st0 (-1) = none ∧
    rtAlloc st0 2147418113 = none ∧
    ∃ p1 st1 st2,
      rtAlloc st0 8 = some (p1, st1) ∧
      rcDrop st1 p1 = some st2 ∧
      rcDrop st2 p1 = none ∧
      rcDup st2 p1 = none := by
  refine ⟨by simp [rtAlloc, MAX_ALLOC_PAYLOAD], by simp [rtAlloc, MAX_ALLOC_PAYLOAD], ?_⟩
  rcases freelist_steady_state_zero_leak_reuse with ⟨p1, st1, st2, _, _, h1, h2, _, _, _, hlive⟩
  refine ⟨p1, st1, st2, h1, h2, ?_, ?_⟩
  · have hp : ¬ (p1 < RODATA_BASE) := by
      have : p1 = 1048 := by
        simp [HeapState.empty, rtAlloc, align8, HDR_SZ, MAX_ALLOC_PAYLOAD, sizeClass, sizeClassLoop, NUM_CLASSES] at h1
        exact h1.1.symm
      rw [this]; unfold RODATA_BASE; omega
    simp [rcDrop, hp, hlive, rcDropLive]
  · have hp : ¬ (p1 < RODATA_BASE) := by
      have : p1 = 1048 := by
        simp [HeapState.empty, rtAlloc, align8, HDR_SZ, MAX_ALLOC_PAYLOAD, sizeClass, sizeClassLoop, NUM_CLASSES] at h1
        exact h1.1.symm
      rw [this]; unfold RODATA_BASE; omega
    simp [rcDup, hp, hlive, rcDupLive]


/-! ============================================================================
    PART 3: RFC 3629 UTF-8 VALIDATION (`s1_str_from_bytes`, `s1_str_from_cp`) (C63)
    ============================================================================ -/

/-- Valid Unicode scalar value per RFC 3629: `0 ≤ cp ≤ 0x10FFFF` excluding UTF-16 surrogates
    `0xD800..0xDFFF` (`55296..57343`). -/
def ValidScalar (cp : Nat) : Prop :=
  cp ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)

/-- Canonical RFC 3629 UTF-8 encoding of a Unicode scalar value `cp`. -/
def encodeUtf8Cp (cp : Nat) : List Nat :=
  if cp ≤ 0x7F then
    [cp]
  else if cp ≤ 0x7FF then
    [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp ≤ 0xFFFF then
    [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]

/-- Independent RFC 3629 validity specification: `bs` is the concatenation of canonical UTF-8
    encodings of valid Unicode scalar values. -/
def Rfc3629Valid (bs : List Nat) : Prop :=
  ∃ cps : List Nat, (∀ cp ∈ cps, ValidScalar cp) ∧ bs = cps.flatMap encodeUtf8Cp

/-- Continuation byte predicate matching `(b &&& 192) == 128` (`0x80..0xBF`) in `wasm_rt_embed_alloc.zed`. -/
def isContByte (b : Nat) : Bool :=
  decide (128 ≤ b ∧ b ≤ 191)

/-- Models the exact byte-by-byte RFC 3629 validator emitted by `emit_str_from_bytes_rt`,
    `emit_utf8_3_branch`, and `emit_utf8_4_branch` (`wasm_rt_embed_alloc.zed`).
    Returns `true` iff the runtime returns tag `0` (valid), `false` iff tag `1` (invalid). -/
def wasmUtf8Validate : List Nat → Bool
  | [] => true
  | b0 :: rest =>
    if b0 < 128 then
      wasmUtf8Validate rest
    else if 194 ≤ b0 ∧ b0 ≤ 223 then
      match rest with
      | b1 :: rest' => if isContByte b1 then wasmUtf8Validate rest' else false
      | [] => false
    else if 224 ≤ b0 ∧ b0 ≤ 239 then
      match rest with
      | b1 :: b2 :: rest' =>
        if isContByte b1 && isContByte b2 && !(b0 == 224 && b1 < 160) && !(b0 == 237 && b1 ≥ 160) then
          wasmUtf8Validate rest'
        else false
      | _ => false
    else if 240 ≤ b0 ∧ b0 ≤ 244 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        if isContByte b1 && isContByte b2 && isContByte b3 &&
           !(b0 == 240 && b1 < 144) && !(b0 == 244 && b1 ≥ 144) then
          wasmUtf8Validate rest'
        else false
      | _ => false
    else
      false

/-- Length-bounded soundness helper (ordinary induction on `n` — pure `Init`, zero WF overhead). -/
theorem wasmUtf8Validate_sound_le :
    ∀ n bs, bs.length ≤ n → wasmUtf8Validate bs = true → Rfc3629Valid bs := by
  intro n
  induction n with
  | zero =>
    intro bs hlen _
    cases bs with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro bs hlen hval
    cases bs with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons b0 rest =>
      unfold wasmUtf8Validate at hval
      by_cases h1 : b0 < 128
      · rw [ite_eq_left h1] at hval
        have hle : rest.length ≤ k := by simp at hlen; omega
        rcases ih rest hle hval with ⟨cps, hsc, heq⟩
        refine ⟨b0 :: cps, ?_, ?_⟩
        · intro cp hcp
          rw [List.mem_cons] at hcp
          rcases hcp with rfl | hcp
          · unfold ValidScalar; omega
          · exact hsc cp hcp
        · simp only [List.flatMap_cons, encodeUtf8Cp]
          have hle7 : b0 ≤ 0x7F := by omega
          simp [hle7, heq]
      · rw [ite_eq_right h1] at hval
        by_cases h2 : 194 ≤ b0 ∧ b0 ≤ 223
        · rw [ite_eq_left h2] at hval
          cases rest with
          | nil => cases hval
          | cons b1 rest' =>
            dsimp only at hval
            split at hval
            · rename_i hc
              have hle : rest'.length ≤ k := by simp at hlen; omega
              rcases ih rest' hle hval with ⟨cps, hsc, heq⟩
              unfold isContByte at hc; rw [decide_eq_true_eq] at hc
              let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
              refine ⟨cp :: cps, ?_, ?_⟩
              · intro c hc_mem
                rw [List.mem_cons] at hc_mem
                rcases hc_mem with hceq | hc_mem
                · rw [hceq]; unfold ValidScalar; omega
                · exact hsc c hc_mem
              · simp only [List.flatMap_cons, encodeUtf8Cp]
                have hgt : ¬ (cp ≤ 0x7F) := by omega
                have hle2 : cp ≤ 0x7FF := by omega
                simp only [hgt, hle2, ↓reduceIte, List.cons_append, List.nil_append, heq]
                have hq : 0xC0 + cp / 64 = b0 := by omega
                have hr : 0x80 + cp % 64 = b1 := by omega
                rw [hq, hr]
            · cases hval
        · rw [ite_eq_right h2] at hval
          by_cases h3 : 224 ≤ b0 ∧ b0 ≤ 239
          · rw [ite_eq_left h3] at hval
            cases rest with
            | nil => cases hval
            | cons b1 rest1 =>
              cases rest1 with
              | nil => cases hval
              | cons b2 rest' =>
                dsimp only at hval
                split at hval
                · rename_i hcond
                  have hle : rest'.length ≤ k := by simp at hlen; omega
                  rcases ih rest' hle hval with ⟨cps, hsc, heq⟩
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                    decide_eq_true_eq, decide_eq_false_iff_not, isContByte] at hcond
                  rcases hcond with ⟨⟨⟨hb1, hb2⟩, hno_overlong⟩, hno_surr⟩
                  let cp := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
                  refine ⟨cp :: cps, ?_, ?_⟩
                  · intro c hc_mem
                    rw [List.mem_cons] at hc_mem
                    rcases hc_mem with hceq | hc_mem
                    · rw [hceq]; unfold ValidScalar
                      refine ⟨by omega, ?_⟩
                      intro hsur
                      rcases hno_surr with hne | hlt_s
                      · have hb0ne : b0 ≠ 237 := by intro h; simp [h] at hne
                        omega
                      · omega
                    · exact hsc c hc_mem
                  · simp only [List.flatMap_cons, encodeUtf8Cp]
                    have hgt1 : ¬ (cp ≤ 0x7F) := by
                      rcases hno_overlong with hne | hge
                      · have hb0ne : b0 ≠ 224 := by intro h; simp [h] at hne
                        omega
                      · omega
                    have hgt2 : ¬ (cp ≤ 0x7FF) := by
                      rcases hno_overlong with hne | hge
                      · have hb0ne : b0 ≠ 224 := by intro h; simp [h] at hne
                        omega
                      · omega
                    have hle3 : cp ≤ 0xFFFF := by omega
                    simp only [hgt1, hgt2, hle3, ↓reduceIte, List.cons_append, List.nil_append, heq]
                    have hq0 : 0xE0 + cp / 4096 = b0 := by omega
                    have hq1 : 0x80 + (cp / 64) % 64 = b1 := by omega
                    have hq2 : 0x80 + cp % 64 = b2 := by omega
                    rw [hq0, hq1, hq2]
                · cases hval
          · rw [ite_eq_right h3] at hval
            by_cases h4 : 240 ≤ b0 ∧ b0 ≤ 244
            · rw [ite_eq_left h4] at hval
              cases rest with
              | nil => cases hval
              | cons b1 rest1 =>
                cases rest1 with
                | nil => cases hval
                | cons b2 rest2 =>
                  cases rest2 with
                  | nil => cases hval
                  | cons b3 rest' =>
                    dsimp only at hval
                    split at hval
                    · rename_i hcond
                      have hle : rest'.length ≤ k := by simp at hlen; omega
                      rcases ih rest' hle hval with ⟨cps, hsc, heq⟩
                      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                        decide_eq_true_eq, decide_eq_false_iff_not, isContByte] at hcond
                      rcases hcond with ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hno_overlong⟩, hno_hi⟩
                      let cp := (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
                      have hgt_ffff : cp ≥ 0x10000 := by
                        rcases hno_overlong with hne | hge
                        · have hb0ne : b0 ≠ 240 := by intro h; simp [h] at hne
                          omega
                        · omega
                      refine ⟨cp :: cps, ?_, ?_⟩
                      · intro c hc_mem
                        rw [List.mem_cons] at hc_mem
                        rcases hc_mem with hceq | hc_mem
                        · rw [hceq]; unfold ValidScalar
                          have hle_max : cp ≤ 0x10FFFF := by
                            rcases hno_hi with hne | hlt_h
                            · have hb0ne : b0 ≠ 244 := by intro h; simp [h] at hne
                              omega
                            · omega
                          omega
                        · exact hsc c hc_mem
                      · simp only [List.flatMap_cons, encodeUtf8Cp]
                        have hgt1 : ¬ (cp ≤ 0x7F) := by omega
                        have hgt2 : ¬ (cp ≤ 0x7FF) := by omega
                        have hgt3 : ¬ (cp ≤ 0xFFFF) := by omega
                        simp only [hgt1, hgt2, hgt3, ↓reduceIte, List.cons_append, List.nil_append, heq]
                        have hq0 : 0xF0 + cp / 262144 = b0 := by omega
                        have hq1 : 0x80 + (cp / 4096) % 64 = b1 := by omega
                        have hq2 : 0x80 + (cp / 64) % 64 = b2 := by omega
                        have hq3 : 0x80 + cp % 64 = b3 := by omega
                        rw [hq0, hq1, hq2, hq3]
                    · cases hval
            · rw [ite_eq_right h4] at hval; cases hval

/-- **C63 UTF-8 Soundness**: Every byte sequence accepted by `emit_str_from_bytes_rt` is a valid
    RFC 3629 UTF-8 encoding of Unicode scalar values (no overlongs, no surrogates, no `> U+10FFFF`)! -/
theorem wasmUtf8Validate_sound (bs : List Nat) (hval : wasmUtf8Validate bs = true) :
    Rfc3629Valid bs :=
  wasmUtf8Validate_sound_le bs.length bs (Nat.le_refl _) hval

/-- Helper: prepending a canonical encoding of a valid scalar preserves `wasmUtf8Validate`. -/
theorem wasmUtf8Validate_encodeUtf8Cp {cp : Nat} {rest : List Nat}
    (hsc : ValidScalar cp) (hrest : wasmUtf8Validate rest = true) :
    wasmUtf8Validate (encodeUtf8Cp cp ++ rest) = true := by
  unfold ValidScalar at hsc
  unfold encodeUtf8Cp
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    unfold wasmUtf8Validate
    have : cp < 128 := by omega
    simp [this, hrest]
  · by_cases h2 : cp ≤ 0x7FF
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append]
      unfold wasmUtf8Validate isContByte
      have hb0_ge : 194 ≤ 0xC0 + cp / 64 := by omega
      have hb0_le : 0xC0 + cp / 64 ≤ 223 := by omega
      have hb0_nlt : ¬ (0xC0 + cp / 64 < 128) := by omega
      have hb1 : 128 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 191 := by omega
      simp [hb0_nlt, hb0_ge, hb0_le, hb1, hrest]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]
        unfold wasmUtf8Validate isContByte
        have hb0_n1 : ¬ (0xE0 + cp / 4096 < 128) := by omega
        have hb0_n2 : ¬ (194 ≤ 0xE0 + cp / 4096 ∧ 0xE0 + cp / 4096 ≤ 223) := by omega
        have hb0_3 : 224 ≤ 0xE0 + cp / 4096 ∧ 0xE0 + cp / 4096 ≤ 239 := by omega
        have hb1 : 128 ≤ 0x80 + cp / 64 % 64 ∧ 0x80 + cp / 64 % 64 ≤ 191 := by omega
        have hb2 : 128 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 191 := by omega
        have hno_ov : ¬ (0xE0 + cp / 4096 = 224 ∧ 0x80 + cp / 64 % 64 < 160) := by omega
        have hno_sur : ¬ (0xE0 + cp / 4096 = 237 ∧ 0x80 + cp / 64 % 64 ≥ 160) := by omega
        have hbe1 : ((0xE0 + cp / 4096 == 224) && decide (0x80 + cp / 64 % 64 < 160)) = false := by
          by_cases he : 0xE0 + cp / 4096 = 224
          · have : ¬ (0x80 + cp / 64 % 64 < 160) := fun hl => hno_ov ⟨he, hl⟩
            simp [he, this]
          · simp [beq_false_of_ne he]
        have hbe2 : ((0xE0 + cp / 4096 == 237) && decide (0x80 + cp / 64 % 64 ≥ 160)) = false := by
          by_cases he : 0xE0 + cp / 4096 = 237
          · have : ¬ (0x80 + cp / 64 % 64 ≥ 160) := fun hg => hno_sur ⟨he, hg⟩
            simp [he, this]
          · simp [beq_false_of_ne he]
        simp [hb0_n1, hb0_n2, hb0_3, hb1, hb2, hbe1, hbe2, hrest]
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]
        unfold wasmUtf8Validate isContByte
        have hb0_n1 : ¬ (0xF0 + cp / 262144 < 128) := by omega
        have hb0_n2 : ¬ (194 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 223) := by omega
        have hb0_n3 : ¬ (224 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 239) := by omega
        have hb0_4 : 240 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 244 := by omega
        have hb1 : 128 ≤ 0x80 + cp / 4096 % 64 ∧ 0x80 + cp / 4096 % 64 ≤ 191 := by omega
        have hb2 : 128 ≤ 0x80 + cp / 64 % 64 ∧ 0x80 + cp / 64 % 64 ≤ 191 := by omega
        have hb3 : 128 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 191 := by omega
        have hno_ov : ¬ (0xF0 + cp / 262144 = 240 ∧ 0x80 + cp / 4096 % 64 < 144) := by omega
        have hno_hi : ¬ (0xF0 + cp / 262144 = 244 ∧ 0x80 + cp / 4096 % 64 ≥ 144) := by omega
        have hbe1 : ((0xF0 + cp / 262144 == 240) && decide (0x80 + cp / 4096 % 64 < 144)) = false := by
          by_cases he : 0xF0 + cp / 262144 = 240
          · have : ¬ (0x80 + cp / 4096 % 64 < 144) := fun hl => hno_ov ⟨he, hl⟩
            simp [he, this]
          · simp [beq_false_of_ne he]
        have hbe2 : ((0xF0 + cp / 262144 == 244) && decide (0x80 + cp / 4096 % 64 ≥ 144)) = false := by
          by_cases he : 0xF0 + cp / 262144 = 244
          · have : ¬ (0x80 + cp / 4096 % 64 ≥ 144) := fun hg => hno_hi ⟨he, hg⟩
            simp [he, this]
          · simp [beq_false_of_ne he]
        simp [hb0_n1, hb0_n2, hb0_n3, hb0_4, hb1, hb2, hb3, hbe1, hbe2, hrest]

/-- **C63 UTF-8 Completeness**: Every RFC 3629 valid byte sequence is accepted by `emit_str_from_bytes_rt`. -/
theorem wasmUtf8Validate_complete {bs : List Nat} (h : Rfc3629Valid bs) :
    wasmUtf8Validate bs = true := by
  rcases h with ⟨cps, hsc, rfl⟩
  induction cps with
  | nil => rfl
  | cons cp rest ih =>
    simp only [List.flatMap_cons]
    exact wasmUtf8Validate_encodeUtf8Cp
      (hsc cp (List.mem_cons_self ..))
      (ih (fun c hc => hsc c (List.mem_cons_of_mem cp hc)))

/-- **C63 Exact RFC 3629 Equivalence**: `emit_str_from_bytes_rt` accepts `bs` iff `Rfc3629Valid bs`! -/
theorem wasmUtf8Validate_iff_rfc3629 (bs : List Nat) :
    wasmUtf8Validate bs = true ↔ Rfc3629Valid bs :=
  ⟨wasmUtf8Validate_sound bs, wasmUtf8Validate_complete⟩

/-- Models `emit_str_from_cp_body` (`wasm_rt_embed_str.zed`) surrogate and range guard:
    rejects `cp < 0`, `cp > 0x10FFFF`, and `55296 ≤ cp ≤ 57343` (`U+D800..U+DFFF`). -/
def strFromCpValid (cp : Int) : Bool :=
  decide (0 ≤ cp ∧ cp ≤ 0x10FFFF ∧ ¬ (55296 ≤ cp ∧ cp ≤ 57343))

theorem strFromCpValid_iff (cp : Int) :
    strFromCpValid cp = true ↔ 0 ≤ cp ∧ ValidScalar cp.toNat := by
  unfold strFromCpValid ValidScalar
  rw [decide_eq_true_eq]
  omega

/-- **C63 Concrete UTF-8 Negative Rejection Theorems**:
    Overlong 2/3/4-byte sequences, UTF-16 surrogates (`U+D800`, `U+DFFF`), `> U+10FFFF`,
    truncated sequences, lone continuation bytes, and `0xFF` are ALL rejected (`false`)! -/
theorem utf8_negative_rejections :
    wasmUtf8Validate [0xC0, 0x80] = false ∧
    wasmUtf8Validate [0xC0, 0xAF] = false ∧
    wasmUtf8Validate [0xC1, 0xBF] = false ∧
    wasmUtf8Validate [0xE0, 0x9F, 0xBF] = false ∧
    wasmUtf8Validate [0xF0, 0x8F, 0xBF, 0xBF] = false ∧
    wasmUtf8Validate [0xED, 0xA0, 0x80] = false ∧
    wasmUtf8Validate [0xED, 0xBF, 0xBF] = false ∧
    wasmUtf8Validate [0xF4, 0x90, 0x80, 0x80] = false ∧
    wasmUtf8Validate [0xC2] = false ∧
    wasmUtf8Validate [0xE2, 0x82] = false ∧
    wasmUtf8Validate [0xF0, 0x9F, 0x98] = false ∧
    wasmUtf8Validate [0x80] = false ∧
    wasmUtf8Validate [0xFF] = false ∧
    strFromCpValid 0xD800 = false ∧
    strFromCpValid 0xDFFF = false ∧
    strFromCpValid 0x110000 = false ∧
    strFromCpValid (-1) = false := by
  decide

/-- **C63 Concrete UTF-8 Positive Boundary Acceptance**:
    All valid RFC 3629 boundary scalar encodings (`U+0000`, `U+007F`, `U+0080`, `U+07FF`,
    `U+0800`, `U+D7FF`, `U+E000`, `U+FFFF`, `U+10000`, `U+10FFFF`) are accepted! -/
theorem utf8_positive_boundaries :
    wasmUtf8Validate [0x00] = true ∧
    wasmUtf8Validate [0x7F] = true ∧
    wasmUtf8Validate [0xC2, 0x80] = true ∧
    wasmUtf8Validate [0xDF, 0xBF] = true ∧
    wasmUtf8Validate [0xE0, 0xA0, 0x80] = true ∧
    wasmUtf8Validate [0xED, 0x9F, 0xBF] = true ∧
    wasmUtf8Validate [0xEE, 0x80, 0x80] = true ∧
    wasmUtf8Validate [0xEF, 0xBF, 0xBF] = true ∧
    wasmUtf8Validate [0xF0, 0x90, 0x80, 0x80] = true ∧
    wasmUtf8Validate [0xF4, 0x8F, 0xBF, 0xBF] = true := by
  decide

/-- Pre-C61 buggy `s1_str_from_bytes` accepted all byte slices unconditionally. -/
def buggyStrFromBytesAccepts (_bs : List Nat) : Bool := true

/-- **C63 Pre-C61 Counterexample**: Pre-C61 `s1_str_from_bytes` falsely accepted overlong NUL
    `[0xC0, 0x80]` and surrogate `U+D800` `[0xED, 0xA0, 0x80]`, violating RFC 3629! -/
theorem ce_c63_buggy_accepts_overlong_and_surrogate :
    buggyStrFromBytesAccepts [0xC0, 0x80] = true ∧ ¬ Rfc3629Valid [0xC0, 0x80] ∧
    buggyStrFromBytesAccepts [0xED, 0xA0, 0x80] = true ∧ ¬ Rfc3629Valid [0xED, 0xA0, 0x80] := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro h; have := wasmUtf8Validate_complete h; cases this
  · intro h; have := wasmUtf8Validate_complete h; cases this


/-! ============================================================================
    PART 4: MASTER COMBINED SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDITS
    ============================================================================ -/

/-- **Master Theorem (`c61_c59_c60_c63_wasm_runtime_sound`)**:
    Combines all three pillars of commit `6abe3d1f6`:
    1. Checked 64-bit signed arithmetic (`add`, `sub`, `neg`, `mul`, `shl`, `pow`) matches exact
       mathematical integers on `[-2^63, 2^63 - 1]` and traps on overflow (`fact(25)` traps rather
       than wrapping to `7034535277573963776`).
    2. The 16-class freelist RC allocator (`rtAlloc`, `rcDup`, `rcDrop`) preserves `HeapWF`
       (pairwise interval disjointness and zero-leak byte conservation).
    3. `s1_str_from_bytes` validates RFC 3629 UTF-8 soundly and completely. -/
theorem c61_c59_c60_c63_wasm_runtime_sound :
    (∀ a b, InI64 a → InI64 b →
      ((chkAdd a b = some (a + b) ∧ InI64 (a + b)) ∨ (chkAdd a b = none ∧ ¬ InI64 (a + b))) ∧
      ((chkSub a b = some (a - b) ∧ InI64 (a - b)) ∨ (chkSub a b = none ∧ ¬ InI64 (a - b))) ∧
      ((chkMul a b = some (a * b) ∧ InI64 (a * b)) ∨ (chkMul a b = none ∧ ¬ InI64 (a * b)))) ∧
    (factChecked 25 = none ∧ factWrap 25 = 7034535277573963776) ∧
    (∀ st st' nbytes ptr, HeapWF st → rtAlloc st nbytes = some (ptr, st') → HeapWF st') ∧
    (∀ bs, wasmUtf8Validate bs = true ↔ Rfc3629Valid bs) := by
  refine ⟨fun a b ha hb => ⟨chkAdd_sound_iff ha hb, chkSub_sound_iff ha hb, chkMul_sound_iff ha hb⟩,
    ⟨factChecked_25_traps_never_wraps.1, factWrap_25_silently_wraps⟩,
    fun _ _ _ _ hwf ha => (rtAlloc_preserves_wf hwf ha).1,
    wasmUtf8Validate_iff_rfc3629⟩

end ZedVerify.WasmC61CheckedIntRcFreelistSound

/-! Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.c61_c59_c60_c63_wasm_runtime_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.c61_c59_c60_c63_wasm_runtime_sound

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.chkMul_sound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.chkMul_sound_iff

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.chkShl_sound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.chkShl_sound_iff

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.chkPow_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.chkPow_sound

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.factChecked_25_traps_never_wraps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.factChecked_25_traps_never_wraps

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.rtAlloc_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.rtAlloc_preserves_wf

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.rcDrop_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.rcDrop_preserves_wf

/-- info: 'ZedVerify.WasmC61CheckedIntRcFreelistSound.wasmUtf8Validate_iff_rfc3629' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmC61CheckedIntRcFreelistSound.wasmUtf8Validate_iff_rfc3629
