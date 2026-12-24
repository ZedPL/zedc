/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Induction-Variable Strength Reduction Register-Pressure Cap (`cap <= 2`)
  (`zed/selfhost/stage1_driver/ir_opt_iv_sr.zed`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IvSrRegPressureCapSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Exact Integer Recurrence Algebra (`Int`) for All IV-SR Candidate Families
      - `MAX_LIVE_DERIVED_IV = 2` register-pressure cap constant
      - `BasicIvSpec`, `DerivedKind` (`mul`, `affine`, `addBase`, `shl3`), `DerivedSpec`
      - `srInit`, `srStep`, `srStateAt`, `evalAffine`
      - Exact recurrence equivalence `srStateAt_eq_affine : srStateAt iv d k = basicIvAt iv k * d.stride + d.base`
      - Exact closed-form, `mul`, `addBase`, `shl3` (`* 8`), unit-step optimization (`step = 1`),
        and affine composition soundness theorems

    Part 2 — Exact 64-Bit Two's-Complement (`BitVec 64`) Wrapping Equivalence
      - `BasicIv64`, `DerivedSpec64`, `basicIv64At`, `srState64At`
      - Exact ring distributivity and shift-left-by-3 (`<<< 3 = * 8#64`) identities over `BitVec 64`
      - `srState64At_eq_affine` and `srState64At_shl3_eq` (bit-exact even under 64-bit wraparound)
      - Signed `i64` agreement between `BitVec 64` and mathematical `Int` when values fit in `[-2^63, 2^63 - 1]`

    Part 3 — Loop SSA Operational Semantics & Capped IV-SR Lockstep Simulation (`cap <= 2`)
      - Concrete loop IR (`Candidate`, `LoopBodyOp`, `LoopSpec`), eligibility & `@cryptosafe` gating
      - Capped candidate selector `selectCands cap cands` with `length <= cap`, `cap = 2` bound,
        eligibility preservation, and deduplication
      - Multi-iteration operational semantics (`execOrigLoop` vs. `execSrLoop`) handling both
        strength-reduced candidates (first `<= 2`) and unreduced fallback candidates (`> 2`)
      - Lockstep simulation invariant `SimRel`, `init_simRel`, `step_simRel`, `exec_simRel`,
        and `ivsr_cap2_exact_equivalence`

    Part 4 — Live-Variable Register-Pressure Bounds & Spill-Freedom Guarantees
      - Header `block_param` pressure (`headerPressureAfter <= headerPressureBefore + 2`)
      - Unit-stride peak pressure (`<= orig + 2`) and general non-unit-stride peak pressure (`<= orig + 4`)
      - Fused affine dead-base elimination tightening (`base` dead after preheader hoist)
      - Spill-freedom theorem (`origPressure + 2 <= R -> unitStridePressureAfter <= R`)
      - Strict pressure improvement of `cap = 2` over `cap = 4` on `>= 3`-candidate loops
      - Monotonicity in `cap`, `@cryptosafe` zero-delta, and bundled master soundness theorem

    Part 5 — Executable/Decidable Negative-Control Counterexamples (`not ...`)
      - Dropping loop-invariance of `stride` breaks recurrence equivalence
      - Dropping loop-invariance of `base` breaks recurrence equivalence
      - Dropping constant `step` of basic IV breaks recurrence equivalence
      - Wrong `srInit` (omitting `init * stride`) breaks equivalence at iteration 0
      - Wrong `srStep` (using `stride` when `step != 1`) breaks equivalence at iteration 1
      - Dropping `cap <= 2` (uncapped or `cap = 4`) exceeds register budget `R = 12` and spills
      - Dropping `@cryptosafe` / secret filter admits secret-tainted derived IVs
      - Dropping unique preheader (alternate entry edge) breaks recurrence invariant on entry

    Part 6 — Executable Kernel-Checked Boundary Witnesses (`decide`)
      - End-to-end 4-candidate loop simulation under `cap = 2` over iterations `k = 0..10`
      - 64-bit `BitVec 64` wraparound boundary witness near `2^63 - 1` and `2^64 - 1`

    Part 7 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IvSrRegPressureCapSound.lean
-/

namespace ZedVerify.IvSrRegPressureCapSound

/-! ============================================================================
    Part 1: Constants, Induction-Variable Specs & Exact Integer Recurrence Algebra
    ============================================================================ -/

/-- Register-pressure cap on live derived induction variables per loop (`<= 2`). -/
def MAX_LIVE_DERIVED_IV : Nat := 2

/-- Legacy 4-IV cap from `ir_opt_iv_sr.zed` (`SK[#max_iv] = 4`), retained for
    comparative pressure theorems and negative controls. -/
def LEGACY_MAX_DERIVED_IV : Nat := 4

/-- Shift amount for 8-byte word indexing (`SK[#sh3] = 3`, multiplier `2^3 = 8`). -/
def WORD_SHIFT_BITS : Nat := 3

/-- Exact integer multiplier corresponding to `shl(_, 3)`. -/
def WORD_STRIDE : Int := 8

/-- Signed 64-bit minimum value `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Signed 64-bit maximum value `2^63 - 1`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Predicate that a mathematical integer fits in signed 64-bit two's complement. -/
def fitsI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Specification of a basic induction variable `i_k = init + k * step`. -/
structure BasicIvSpec where
  init : Int
  step : Int
  deriving DecidableEq, Repr

/-- Value of a basic induction variable at iteration `k`. -/
def basicIvAt (iv : BasicIvSpec) (k : Nat) : Int :=
  iv.init + (k : Int) * iv.step

/-- Zero-iteration value of a basic induction variable. -/
theorem basicIvAt_zero (iv : BasicIvSpec) :
    basicIvAt iv 0 = iv.init := by
  unfold basicIvAt
  omega

/-- Single-iteration step recurrence of a basic induction variable. -/
theorem basicIvAt_succ (iv : BasicIvSpec) (k : Nat) :
    basicIvAt iv (k + 1) = basicIvAt iv k + iv.step := by
  unfold basicIvAt
  have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [hcast, Int.add_mul, Int.one_mul]
  omega

/-- Basic IV value after `k + m` iterations equals shifting the start by `k` steps. -/
theorem basicIvAt_add (iv : BasicIvSpec) (k m : Nat) :
    basicIvAt iv (k + m) = basicIvAt iv k + (m : Int) * iv.step := by
  unfold basicIvAt
  have hcast : ((k + m : Nat) : Int) = (k : Int) + (m : Int) := by omega
  rw [hcast, Int.add_mul]
  omega

/-- Normalized affine derived induction-variable specification: `i * stride + base`. -/
structure DerivedSpec where
  stride : Int
  base   : Int
  deriving DecidableEq, Repr

/-- Direct affine evaluation `i * stride + base`. -/
def evalAffine (d : DerivedSpec) (i : Int) : Int :=
  i * d.stride + d.base

/-- The four candidate expression families recognized by `ir_opt_iv_sr.zed`:
    - `mul s`        : `i * s`
    - `affine s b`   : `i * s + b`
    - `addBase b`    : `i + b`
    - `shl3 s b`     : `(i * s + b) * 8` (byte-offset scaling by `<< 3`) -/
inductive DerivedKind where
  | mul (stride : Int)
  | affine (stride : Int) (base : Int)
  | addBase (base : Int)
  | shl3 (stride : Int) (base : Int)
  deriving DecidableEq, Repr

/-- Direct semantics of each candidate family as a function of basic IV `i`. -/
def DerivedKind.eval (k : DerivedKind) (i : Int) : Int :=
  match k with
  | .mul s      => i * s
  | .affine s b => i * s + b
  | .addBase b  => i + b
  | .shl3 s b   => (i * s + b) * WORD_STRIDE

/-- Normalizes any `DerivedKind` into its canonical `DerivedSpec`. -/
def DerivedKind.toSpec (k : DerivedKind) : DerivedSpec :=
  match k with
  | .mul s      => { stride := s, base := 0 }
  | .affine s b => { stride := s, base := b }
  | .addBase b  => { stride := 1, base := b }
  | .shl3 s b   => { stride := s * WORD_STRIDE, base := b * WORD_STRIDE }

/-- Every `DerivedKind` evaluates identically to its normalized `DerivedSpec`. -/
theorem DerivedKind.eval_eq_evalAffine (k : DerivedKind) (i : Int) :
    k.eval i = evalAffine k.toSpec i := by
  cases k with
  | mul s =>
    simp [DerivedKind.eval, DerivedKind.toSpec, evalAffine]
  | affine s b =>
    simp [DerivedKind.eval, DerivedKind.toSpec, evalAffine]
  | addBase b =>
    simp [DerivedKind.eval, DerivedKind.toSpec, evalAffine]
  | shl3 s b =>
    simp [DerivedKind.eval, DerivedKind.toSpec, evalAffine, Int.add_mul, Int.mul_assoc]

/-- Composing a `DerivedSpec` with an outer `shl 3` (`* 8`) scaling. -/
def shl3Spec (d : DerivedSpec) : DerivedSpec :=
  { stride := d.stride * WORD_STRIDE, base := d.base * WORD_STRIDE }

/-- Composing a `DerivedSpec` with an arbitrary outer affine map `x ↦ x * s2 + b2`. -/
def composeAffine (outer inner : DerivedSpec) : DerivedSpec :=
  { stride := inner.stride * outer.stride
    base   := inner.base * outer.stride + outer.base }

/-- Outer-inner composition evaluates identically to nested `evalAffine`. -/
theorem evalAffine_compose (outer inner : DerivedSpec) (i : Int) :
    evalAffine (composeAffine outer inner) i = evalAffine outer (evalAffine inner i) := by
  simp only [evalAffine, composeAffine]
  rw [Int.add_mul, Int.mul_assoc]
  omega

/-- Preheader initial value emitted by IV-SR: `iv.init * d.stride + d.base`. -/
def srInit (iv : BasicIvSpec) (d : DerivedSpec) : Int :=
  iv.init * d.stride + d.base

/-- Loop-invariant per-iteration increment emitted by IV-SR: `iv.step * d.stride`. -/
def srStep (iv : BasicIvSpec) (d : DerivedSpec) : Int :=
  iv.step * d.stride

/-- Strength-reduced loop-carried value at iteration `k`, computed purely by
    repeated addition of `srStep iv d` starting from `srInit iv d`. -/
def srStateAt (iv : BasicIvSpec) (d : DerivedSpec) : Nat → Int
  | 0     => srInit iv d
  | k + 1 => srStateAt iv d k + srStep iv d

/-- Closed-form expression for `srStateAt`: `srInit + k * srStep`. -/
theorem srStateAt_eq_closed (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat) :
    srStateAt iv d k = srInit iv d + (k : Int) * srStep iv d := by
  induction k with
  | zero =>
    simp [srStateAt]
  | succ n ih =>
    simp only [srStateAt, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Fundamental exact integer recurrence equivalence:
    For every iteration `k`, the additive strength-reduced state `srStateAt iv d k`
    equals `basicIvAt iv k * d.stride + d.base`. -/
theorem srStateAt_eq_affine (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat) :
    srStateAt iv d k = evalAffine d (basicIvAt iv k) := by
  induction k with
  | zero =>
    simp [srStateAt, srInit, evalAffine, basicIvAt]
  | succ n ih =>
    simp only [srStateAt, ih, evalAffine, basicIvAt_succ, srStep]
    rw [Int.add_mul]
    omega

/-- Exact equivalence for all four `DerivedKind` families. -/
theorem srStateAt_kind_eq (iv : BasicIvSpec) (kd : DerivedKind) (k : Nat) :
    srStateAt iv kd.toSpec k = kd.eval (basicIvAt iv k) := by
  rw [srStateAt_eq_affine, DerivedKind.eval_eq_evalAffine]

/-- Corollary for pure multiplication (`i * stride`). -/
theorem srStateAt_mul_eq (iv : BasicIvSpec) (stride : Int) (k : Nat) :
    srStateAt iv { stride := stride, base := 0 } k = basicIvAt iv k * stride := by
  have h := srStateAt_eq_affine iv { stride := stride, base := 0 } k
  simp [evalAffine] at h
  exact h

/-- Corollary for offset addition (`i + base`). -/
theorem srStateAt_addBase_eq (iv : BasicIvSpec) (base : Int) (k : Nat) :
    srStateAt iv { stride := 1, base := base } k = basicIvAt iv k + base := by
  have h := srStateAt_eq_affine iv { stride := 1, base := base } k
  simp [evalAffine] at h
  exact h

/-- Corollary for chained `shl 3` (`* 8`) on any derived IV. -/
theorem srStateAt_shl3_eq (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat) :
    srStateAt iv (shl3Spec d) k = (basicIvAt iv k * d.stride + d.base) * WORD_STRIDE := by
  rw [srStateAt_eq_affine]
  unfold evalAffine shl3Spec
  rw [Int.add_mul, Int.mul_assoc]

/-- Unit-step optimization soundness (`ir_opt_iv_sr.zed:297`):
    when `iv.step = 1`, `srStep iv d = d.stride`, avoiding a preheader multiply
    and reusing the existing `stride` register directly. -/
theorem srStep_unit_step (iv : BasicIvSpec) (d : DerivedSpec) (hstep : iv.step = 1) :
    srStep iv d = d.stride := by
  unfold srStep
  rw [hstep, Int.one_mul]

/-- Exact recurrence equivalence under unit-step optimization. -/
theorem srStateAt_unit_step_eq (init stride base : Int) (k : Nat) :
    srStateAt { init := init, step := 1 } { stride := stride, base := base } k =
      (init + (k : Int)) * stride + base := by
  rw [srStateAt_eq_affine]
  simp [evalAffine, basicIvAt]

/-- Exact recurrence equivalence for composed affine derived IVs. -/
theorem srStateAt_compose_eq (iv : BasicIvSpec) (outer inner : DerivedSpec) (k : Nat) :
    srStateAt iv (composeAffine outer inner) k =
      evalAffine outer (srStateAt iv inner k) := by
  rw [srStateAt_eq_affine, srStateAt_eq_affine, evalAffine_compose]

/-- Increment invariance: the difference between consecutive `srStateAt` values
    is always `srStep iv d`. -/
theorem srStateAt_diff (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat) :
    srStateAt iv d (k + 1) - srStateAt iv d k = srStep iv d := by
  simp only [srStateAt]
  omega

/-- Shifting a strength-reduced recurrence by `m` iterations equals adding `m * srStep`. -/
theorem srStateAt_add (iv : BasicIvSpec) (d : DerivedSpec) (k m : Nat) :
    srStateAt iv d (k + m) = srStateAt iv d k + (m : Int) * srStep iv d := by
  rw [srStateAt_eq_closed, srStateAt_eq_closed]
  have hcast : ((k + m : Nat) : Int) = (k : Int) + (m : Int) := by omega
  rw [hcast, Int.add_mul]
  omega

/-! ============================================================================
    Part 2: Exact 64-Bit Two's-Complement (`BitVec 64`) Wrapping Equivalence
    ============================================================================ -/

/-- Basic induction variable in 64-bit two's-complement Low-ZIR (`TY_I64`). -/
structure BasicIv64 where
  init : BitVec 64
  step : BitVec 64
  deriving DecidableEq, Repr

/-- Derived affine specification in 64-bit two's-complement Low-ZIR (`TY_I64`). -/
structure DerivedSpec64 where
  stride : BitVec 64
  base   : BitVec 64
  deriving DecidableEq, Repr

/-- Basic IV value in `BitVec 64` at iteration `k`. -/
def basicIv64At (iv : BasicIv64) : Nat → BitVec 64
  | 0     => iv.init
  | k + 1 => basicIv64At iv k + iv.step

/-- Direct `BitVec 64` affine evaluation `i * stride + base`. -/
def evalAffine64 (d : DerivedSpec64) (i : BitVec 64) : BitVec 64 :=
  i * d.stride + d.base

/-- Preheader initial value in `BitVec 64`. -/
def srInit64 (iv : BasicIv64) (d : DerivedSpec64) : BitVec 64 :=
  iv.init * d.stride + d.base

/-- Per-iteration increment in `BitVec 64`. -/
def srStep64 (iv : BasicIv64) (d : DerivedSpec64) : BitVec 64 :=
  iv.step * d.stride

/-- Strength-reduced `BitVec 64` state at iteration `k`. -/
def srState64At (iv : BasicIv64) (d : DerivedSpec64) : Nat → BitVec 64
  | 0     => srInit64 iv d
  | k + 1 => srState64At iv d k + srStep64 iv d

/-- Chained `shl 3` specification in `BitVec 64`. -/
def shl3Spec64 (d : DerivedSpec64) : DerivedSpec64 :=
  { stride := d.stride <<< WORD_SHIFT_BITS
    base   := d.base <<< WORD_SHIFT_BITS }

/-- Right distributivity of multiplication over addition in `BitVec 64`. -/
theorem bv64_add_mul_right (a b c : BitVec 64) :
    (a + b) * c = a * c + b * c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  have h1 : ((a.toNat + b.toNat) % 2 ^ 64 * c.toNat) % 2 ^ 64 =
      ((a.toNat + b.toNat) * c.toNat) % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (a.toNat * c.toNat % 2 ^ 64 + b.toNat * c.toNat % 2 ^ 64) % 2 ^ 64 =
      (a.toNat * c.toNat + b.toNat * c.toNat) % 2 ^ 64 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, Nat.add_mul]

/-- Associativity of addition in `BitVec 64`. -/
theorem bv64_add_assoc (a b c : BitVec 64) :
    a + b + c = a + (b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  have h1 : ((a.toNat + b.toNat) % 2 ^ 64 + c.toNat) % 2 ^ 64 =
      (a.toNat + b.toNat + c.toNat) % 2 ^ 64 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (a.toNat + (b.toNat + c.toNat) % 2 ^ 64) % 2 ^ 64 =
      (a.toNat + (b.toNat + c.toNat)) % 2 ^ 64 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, Nat.add_assoc]

/-- Commutativity of addition in `BitVec 64`. -/
theorem bv64_add_comm (a b : BitVec 64) :
    a + b = b + a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, Nat.add_comm]

/-- Associativity of multiplication in `BitVec 64`. -/
theorem bv64_mul_assoc (a b c : BitVec 64) :
    a * b * c = a * (b * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul]
  have h1 : (a.toNat * b.toNat % 2 ^ 64 * c.toNat) % 2 ^ 64 =
      (a.toNat * b.toNat * c.toNat) % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (a.toNat * (b.toNat * c.toNat % 2 ^ 64)) % 2 ^ 64 =
      (a.toNat * (b.toNat * c.toNat)) % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, h2, Nat.mul_assoc]

/-- Left shift by 3 equals multiplication by `8#64` in `BitVec 64`. -/
theorem bv64_shl3_eq_mul8 (x : BitVec 64) :
    x <<< WORD_SHIFT_BITS = x * (8 : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [WORD_SHIFT_BITS, BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-- Exact 64-bit two's-complement recurrence equivalence:
    Even when intermediate arithmetic overflows and wraps modulo `2^64`,
    `srState64At iv d k` is bit-for-bit identical to `basicIv64At iv k * d.stride + d.base`. -/
theorem srState64At_eq_affine (iv : BasicIv64) (d : DerivedSpec64) (k : Nat) :
    srState64At iv d k = evalAffine64 d (basicIv64At iv k) := by
  induction k with
  | zero =>
    rfl
  | succ n ih =>
    simp only [srState64At, ih, evalAffine64, basicIv64At, srStep64]
    rw [bv64_add_mul_right]
    rw [bv64_add_assoc, bv64_add_assoc]
    congr 1
    exact bv64_add_comm d.base (iv.step * d.stride)

/-- Exact 64-bit equivalence for `shl(_, 3)` strength reduction. -/
theorem srState64At_shl3_eq (iv : BasicIv64) (d : DerivedSpec64) (k : Nat) :
    srState64At iv (shl3Spec64 d) k = (evalAffine64 d (basicIv64At iv k)) <<< WORD_SHIFT_BITS := by
  rw [srState64At_eq_affine]
  unfold evalAffine64 shl3Spec64
  rw [bv64_shl3_eq_mul8, bv64_shl3_eq_mul8, bv64_shl3_eq_mul8]
  rw [bv64_add_mul_right, bv64_mul_assoc]

/-- Exact 64-bit unit-step optimization: `1#64 * s = s`. -/
theorem srStep64_unit_step (init stride base : BitVec 64) :
    srStep64 { init := init, step := 1 } { stride := stride, base := base } = stride := by
  unfold srStep64
  apply BitVec.eq_of_toNat_eq
  simp

/-- Homomorphism from mathematical `Int` into `BitVec 64` for `basicIvAt`. -/
def BasicIvSpec.toBv64 (iv : BasicIvSpec) : BasicIv64 :=
  { init := BitVec.ofInt 64 iv.init, step := BitVec.ofInt 64 iv.step }

/-- Homomorphism from mathematical `Int` into `BitVec 64` for `DerivedSpec`. -/
def DerivedSpec.toBv64 (d : DerivedSpec) : DerivedSpec64 :=
  { stride := BitVec.ofInt 64 d.stride, base := BitVec.ofInt 64 d.base }

/-- `BitVec.ofInt 64` preserves addition. -/
theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- `BitVec.ofInt 64` preserves multiplication. -/
theorem bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 (a * b) = BitVec.ofInt 64 a * BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofInt]
  have ha : 0 ≤ a % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg a (by decide)
  have hb : 0 ≤ b % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg b (by decide)
  rw [Int.mul_emod]
  rw [Int.toNat_emod (Int.mul_nonneg ha hb) (by decide)]
  rw [Int.toNat_mul ha hb]
  rfl

/-- The `BitVec 64` basic IV trajectory is the exact modular projection of `basicIvAt`. -/
theorem basicIv64At_eq_ofInt (iv : BasicIvSpec) (k : Nat) :
    basicIv64At iv.toBv64 k = BitVec.ofInt 64 (basicIvAt iv k) := by
  induction k with
  | zero =>
    simp [basicIv64At, BasicIvSpec.toBv64, basicIvAt]
  | succ n ih =>
    rw [basicIv64At, ih, basicIvAt_succ, bv64_ofInt_add]
    rfl

/-- The `BitVec 64` strength-reduced trajectory is the exact modular projection of `srStateAt`. -/
theorem srState64At_eq_ofInt (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat) :
    srState64At iv.toBv64 d.toBv64 k = BitVec.ofInt 64 (srStateAt iv d k) := by
  induction k with
  | zero =>
    simp [srState64At, srInit64, srStateAt, srInit, BasicIvSpec.toBv64, DerivedSpec.toBv64,
      bv64_ofInt_add, bv64_ofInt_mul]
  | succ n ih =>
    simp only [srState64At, srStateAt, srStep64, srStep]
    rw [ih]
    simp only [BasicIvSpec.toBv64, DerivedSpec.toBv64, ← bv64_ofInt_mul, ← bv64_ofInt_add]

/-- When a mathematical integer `x` fits in signed 64-bit range `[-2^63, 2^63 - 1]`,
    `BitVec.ofInt 64 x` recovers `x` exactly via `.toInt`. -/
theorem bv64_toInt_ofInt_of_fitsI64 (x : Int) (h : fitsI64 x) :
    (BitVec.ofInt 64 x).toInt = x := by
  unfold fitsI64 I64_MIN I64_MAX at h
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Signed `i64` exactness bridge: whenever the mathematical recurrence value fits in
    signed 64-bit bounds, the 64-bit strength-reduced machine value has `.toInt` equal
    to `basicIvAt iv k * d.stride + d.base`. -/
theorem srState64At_toInt_eq_affine_of_fitsI64
    (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat)
    (hfit : fitsI64 (evalAffine d (basicIvAt iv k))) :
    (srState64At iv.toBv64 d.toBv64 k).toInt = evalAffine d (basicIvAt iv k) := by
  rw [srState64At_eq_ofInt, srStateAt_eq_affine]
  exact bv64_toInt_ofInt_of_fitsI64 _ hfit

/-! ============================================================================
    Part 3: Loop SSA Operational Semantics & Capped IV-SR Lockstep Simulation
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Register environment mapping each SSA register to its exact integer value. -/
abbrev Env := Reg → Int

/-- Pointwise register environment update. -/
def envSet (env : Env) (r : Reg) (v : Int) : Env :=
  fun q => if q = r then v else env q

@[simp]
theorem envSet_same (env : Env) (r : Reg) (v : Int) :
    envSet env r v r = v := by
  simp [envSet]

@[simp]
theorem envSet_other (env : Env) (r q : Reg) (v : Int) (hne : q ≠ r) :
    envSet env r v q = env q := by
  simp [envSet, hne]

/-- A candidate derived IV site inside a natural loop body. -/
structure Candidate where
  dstReg      : Reg
  spec        : DerivedSpec
  isSecret    : Bool
  usesLoopInv : Bool
  deadBase    : Bool
  deriving DecidableEq, Repr

/-- Eligibility predicate matching `ir_opt_iv_sr.zed`:
    non-secret (`secret == 0`) and loop-invariant operands (`is_inv`). -/
def eligibleCand (c : Candidate) : Bool :=
  !c.isSecret && c.usesLoopInv

/-- Check whether `dstReg` already appears in a list of selected candidates. -/
def hasDstReg (r : Reg) (cs : List Candidate) : Bool :=
  cs.any (fun c => c.dstReg == r)

/-- Deduplicate candidates by `dstReg`, keeping the first eligible occurrence. -/
def dedupEligible : List Candidate → List Candidate → List Candidate
  | acc, []      => acc
  | acc, c :: cs =>
    if eligibleCand c && !hasDstReg c.dstReg acc then
      dedupEligible (acc ++ [c]) cs
    else
      dedupEligible acc cs

/-- Capped candidate selector: filters eligible, distinct-destination candidates and
    enforces the register-pressure cap `<= cap` (e.g. `MAX_LIVE_DERIVED_IV = 2`). -/
def selectCands (cap : Nat) (cands : List Candidate) : List Candidate :=
  (dedupEligible [] cands).take cap

/-- Function-level selector that skips `@cryptosafe` functions verbatim. -/
def selectCandsForFn (cryptosafe : Bool) (cap : Nat) (cands : List Candidate) : List Candidate :=
  if cryptosafe then [] else selectCands cap cands

/-- Helper: every element in `dedupEligible acc cs` came from `acc` or `cs`. -/
theorem mem_dedupEligible (acc cs : List Candidate) (x : Candidate)
    (h : x ∈ dedupEligible acc cs) :
    x ∈ acc ∨ x ∈ cs := by
  induction cs generalizing acc with
  | nil =>
    simp [dedupEligible] at h
    exact Or.inl h
  | cons c rest ih =>
    simp only [dedupEligible] at h
    split at h
    · cases ih (acc ++ [c]) h with
      | inl ha =>
        rw [List.mem_append, List.mem_singleton] at ha
        cases ha with
        | inl h1 => exact Or.inl h1
        | inr h2 => exact Or.inr (by simp [h2])
      | inr hr => exact Or.inr (List.mem_cons_of_mem c hr)
    · cases ih acc h with
      | inl ha => exact Or.inl ha
      | inr hr => exact Or.inr (List.mem_cons_of_mem c hr)

/-- Helper: `dedupEligible` preserves `eligibleCand` for all newly added elements. -/
theorem dedupEligible_all_eligible (acc cs : List Candidate)
    (hacc : ∀ x ∈ acc, eligibleCand x = true) :
    ∀ x ∈ dedupEligible acc cs, eligibleCand x = true := by
  induction cs generalizing acc with
  | nil =>
    simpa [dedupEligible] using hacc
  | cons c rest ih =>
    simp only [dedupEligible]
    split
    · rename_i hcond
      have hcel : eligibleCand c = true := by
        cases h1 : eligibleCand c <;> simp [h1] at hcond ⊢
      apply ih (acc ++ [c])
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      cases hx with
      | inl ha => exact hacc x ha
      | inr hc => rw [hc]; exact hcel
    · exact ih acc hacc

/-- Helper: `hasDstReg r xs = false` implies no element in `xs` has `dstReg = r`. -/
theorem hasDstReg_false_iff (r : Reg) (xs : List Candidate) :
    hasDstReg r xs = false ↔ ∀ c ∈ xs, c.dstReg ≠ r := by
  induction xs with
  | nil => simp [hasDstReg]
  | cons x rest ih =>
    simp only [hasDstReg, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      List.mem_cons]
    constructor
    · intro ⟨hne, hrest⟩ c hc
      cases hc with
      | inl heq => rw [heq]; exact hne
      | inr hm => exact (ih.mp hrest) c hm
    · intro hall
      refine ⟨hall x (Or.inl rfl), ih.mpr (fun c hc => hall c (Or.inr hc))⟩

/-- Pairwise distinctness of `dstReg` across a list of candidates. -/
def DistinctDstRegs : List Candidate → Prop
  | []      => True
  | c :: cs => (∀ x ∈ cs, x.dstReg ≠ c.dstReg) ∧ DistinctDstRegs cs

/-- Appending a fresh `dstReg` to a distinct list preserves `DistinctDstRegs`. -/
theorem distinctDstRegs_append_singleton (xs : List Candidate) (c : Candidate)
    (hxs : DistinctDstRegs xs) (hfresh : ∀ x ∈ xs, x.dstReg ≠ c.dstReg) :
    DistinctDstRegs (xs ++ [c]) := by
  induction xs with
  | nil =>
    simp [DistinctDstRegs]
  | cons y rest ih =>
    simp only [List.cons_append, DistinctDstRegs]
    refine ⟨?_, ih hxs.2 (fun x hx => hfresh x (List.mem_cons_of_mem y hx))⟩
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    cases hx with
    | inl hr => exact hxs.1 x hr
    | inr hc =>
      rw [hc]
      exact fun heq => hfresh y (List.mem_cons_self ..) heq.symm

/-- `dedupEligible` always produces pairwise distinct `dstReg`s. -/
theorem dedupEligible_distinct (acc cs : List Candidate) (hacc : DistinctDstRegs acc) :
    DistinctDstRegs (dedupEligible acc cs) := by
  induction cs generalizing acc with
  | nil =>
    simpa [dedupEligible] using hacc
  | cons c rest ih =>
    simp only [dedupEligible]
    split
    · rename_i hcond
      have hnot : hasDstReg c.dstReg acc = false := by
        cases h1 : hasDstReg c.dstReg acc <;> simp [h1] at hcond ⊢
      have hfresh : ∀ x ∈ acc, x.dstReg ≠ c.dstReg := (hasDstReg_false_iff c.dstReg acc).mp hnot
      exact ih (acc ++ [c]) (distinctDstRegs_append_singleton acc c hacc hfresh)
    · exact ih acc hacc

/-- Taking a prefix preserves `DistinctDstRegs`. -/
theorem distinctDstRegs_take (xs : List Candidate) (n : Nat) (h : DistinctDstRegs xs) :
    DistinctDstRegs (xs.take n) := by
  induction xs generalizing n with
  | nil => simp [DistinctDstRegs]
  | cons x rest ih =>
    cases n with
    | zero => simp [DistinctDstRegs]
    | succ m =>
      simp only [List.take_succ_cons, DistinctDstRegs]
      refine ⟨?_, ih m h.2⟩
      intro y hy
      exact h.1 y (List.mem_of_mem_take hy)

/-- Core cap theorem: `selectCands cap cands` never selects more than `cap` derived IVs. -/
theorem selectCands_length_le (cap : Nat) (cands : List Candidate) :
    (selectCands cap cands).length ≤ cap := by
  unfold selectCands
  exact List.length_take_le cap _

/-- Specialized cap-2 theorem: `selectCands MAX_LIVE_DERIVED_IV cands` selects `≤ 2` derived IVs. -/
theorem selectCands_cap2_le_2 (cands : List Candidate) :
    (selectCands MAX_LIVE_DERIVED_IV cands).length ≤ 2 :=
  selectCands_length_le MAX_LIVE_DERIVED_IV cands

/-- Every selected candidate is eligible (non-secret and loop-invariant). -/
theorem selectCands_all_eligible (cap : Nat) (cands : List Candidate) :
    ∀ c ∈ selectCands cap cands, eligibleCand c = true := by
  intro c hc
  unfold selectCands at hc
  have hmem := List.mem_of_mem_take hc
  exact dedupEligible_all_eligible [] cands (by simp) c hmem

/-- Every selected candidate comes from the input list `cands`. -/
theorem selectCands_mem_orig (cap : Nat) (cands : List Candidate) :
    ∀ c ∈ selectCands cap cands, c ∈ cands := by
  intro c hc
  unfold selectCands at hc
  have hmem := List.mem_of_mem_take hc
  cases mem_dedupEligible [] cands c hmem with
  | inl hnil => simp at hnil
  | inr horig => exact horig

/-- Selected candidates have pairwise distinct destination registers. -/
theorem selectCands_distinct (cap : Nat) (cands : List Candidate) :
    DistinctDstRegs (selectCands cap cands) := by
  unfold selectCands
  exact distinctDstRegs_take _ cap (dedupEligible_distinct [] cands trivial)

/-- Monotonicity of selected candidate count in the cap parameter. -/
theorem selectCands_length_mono (cap1 cap2 : Nat) (h : cap1 ≤ cap2) (cands : List Candidate) :
    (selectCands cap1 cands).length ≤ (selectCands cap2 cands).length := by
  unfold selectCands
  simp only [List.length_take]
  omega

/-- `@cryptosafe` functions select zero candidates verbatim. -/
theorem selectCandsForFn_cryptosafe (cap : Nat) (cands : List Candidate) :
    selectCandsForFn true cap cands = [] := rfl

/-- Loop body instruction: either an affine IV computation or an arbitrary pure
    accumulator update that reads the current register environment. -/
inductive BodyInstr where
  | affineDef (c : Candidate)
  | pureOp (dst : Reg) (eval : Env → Int)

/-- Find a strength-reduced register's current value in `srVals`. -/
def lookupSrVal (r : Reg) : List (Reg × Int) → Option Int
  | []            => none
  | (r', v) :: xs => if r' == r then some v else lookupSrVal r xs

/-- Execute a single body instruction in the ORIGINAL loop (computing `ivVal * stride + base`). -/
def execOrigInstr (ivReg : Reg) (env : Env) : BodyInstr → Env
  | .affineDef c     => envSet env c.dstReg (evalAffine c.spec (env ivReg))
  | .pureOp dst f    => envSet env dst (f env)

/-- Execute a single body instruction in the STRENGTH-REDUCED loop:
    if `c.dstReg` is in `srVals` (one of the `<= 2` reduced derived IVs), read its
    loop-carried `block_param` directly; otherwise compute `evalAffine` as before! -/
def execSrInstr (ivReg : Reg) (srVals : List (Reg × Int)) (env : Env) : BodyInstr → Env
  | .affineDef c =>
    match lookupSrVal c.dstReg srVals with
    | some v => envSet env c.dstReg v
    | none   => envSet env c.dstReg (evalAffine c.spec (env ivReg))
  | .pureOp dst f => envSet env dst (f env)

/-- Execute a full loop body instruction sequence in the original loop. -/
def execOrigBody (ivReg : Reg) (body : List BodyInstr) (env : Env) : Env :=
  body.foldl (execOrigInstr ivReg) env

/-- Execute a full loop body instruction sequence in the strength-reduced loop. -/
def execSrBody (ivReg : Reg) (srVals : List (Reg × Int)) (body : List BodyInstr) (env : Env) : Env :=
  body.foldl (execSrInstr ivReg srVals) env

/-- Well-formedness of a loop body relative to the basic IV register `ivReg` and
    the selected derived IV candidates:
    1. No body instruction overwrites `ivReg` (SSA header `block_param` invariant).
    2. Whenever an `.affineDef c` in `body` shares `dstReg` with a selected candidate `s`,
       it carries the exact same `DerivedSpec` (SSA single-definition invariant). -/
def BodyWf (ivReg : Reg) (selected : List Candidate) (body : List BodyInstr) : Prop :=
  (∀ ins ∈ body, match ins with
    | .affineDef c  => c.dstReg ≠ ivReg ∧ ∀ s ∈ selected, s.dstReg = c.dstReg → s.spec = c.spec
    | .pureOp dst _ => dst ≠ ivReg)

/-- Runtime state of the original loop. -/
structure OrigLoopState where
  ivVal : Int
  env   : Env

/-- Runtime state of the strength-reduced loop, carrying `selected.length <= 2`
    live derived IV values across the back-edge. -/
structure SrLoopState where
  ivVal  : Int
  srVals : List (Reg × Int)
  env    : Env

/-- Preheader initialization for the original loop. -/
def initOrigLoop (ivReg : Reg) (iv : BasicIvSpec) (baseEnv : Env) : OrigLoopState :=
  { ivVal := iv.init
    env   := envSet baseEnv ivReg iv.init }

/-- Preheader initialization for the strength-reduced loop: initializes each selected
    derived IV to `srInit iv c.spec`. -/
def initSrLoop (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (baseEnv : Env) : SrLoopState :=
  { ivVal  := iv.init
    srVals := selected.map (fun c => (c.dstReg, srInit iv c.spec))
    env    := envSet baseEnv ivReg iv.init }

/-- Latch step for the original loop: run body, then advance `ivVal` by `iv.step`. -/
def stepOrigLoop (ivReg : Reg) (iv : BasicIvSpec) (body : List BodyInstr)
    (st : OrigLoopState) : OrigLoopState :=
  let env1 := execOrigBody ivReg body (envSet st.env ivReg st.ivVal)
  let nextIv := st.ivVal + iv.step
  { ivVal := nextIv
    env   := envSet env1 ivReg nextIv }

/-- Latch update for the strength-reduced derived IVs: add `srStep iv c.spec` to each
    live derived IV in lockstep with `selected`. -/
def advanceSrVals (iv : BasicIvSpec) : List Candidate → List (Reg × Int) → List (Reg × Int)
  | c :: cs, (r, v) :: vs => (r, v + srStep iv c.spec) :: advanceSrVals iv cs vs
  | _, _                  => []

/-- Latch step for the strength-reduced loop: run body using `st.srVals`, then advance
    both `ivVal` and each live derived IV by its constant increment. -/
def stepSrLoop (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (body : List BodyInstr) (st : SrLoopState) : SrLoopState :=
  let env1 := execSrBody ivReg st.srVals body (envSet st.env ivReg st.ivVal)
  let nextIv := st.ivVal + iv.step
  { ivVal  := nextIv
    srVals := advanceSrVals iv selected st.srVals
    env    := envSet env1 ivReg nextIv }

/-- Multi-iteration execution of the original loop for `n` iterations. -/
def execOrigLoop (ivReg : Reg) (iv : BasicIvSpec) (body : List BodyInstr)
    (baseEnv : Env) : Nat → OrigLoopState
  | 0     => initOrigLoop ivReg iv baseEnv
  | n + 1 => stepOrigLoop ivReg iv body (execOrigLoop ivReg iv body baseEnv n)

/-- Multi-iteration execution of the strength-reduced loop for `n` iterations. -/
def execSrLoop (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (body : List BodyInstr) (baseEnv : Env) : Nat → SrLoopState
  | 0     => initSrLoop ivReg iv selected baseEnv
  | n + 1 => stepSrLoop ivReg iv selected body (execSrLoop ivReg iv selected body baseEnv n)

/-- Expected strength-reduced derived IV list at iteration `k`. -/
def expectedSrVals (iv : BasicIvSpec) (selected : List Candidate) (k : Nat) : List (Reg × Int) :=
  selected.map (fun c => (c.dstReg, srStateAt iv c.spec k))

/-- Advancing `expectedSrVals` at iteration `k` yields `expectedSrVals` at `k + 1`. -/
theorem advanceSrVals_expected (iv : BasicIvSpec) (selected : List Candidate) (k : Nat) :
    advanceSrVals iv selected (expectedSrVals iv selected k) =
      expectedSrVals iv selected (k + 1) := by
  induction selected with
  | nil => rfl
  | cons c cs ih =>
    simp only [expectedSrVals, List.map_cons, advanceSrVals, srStateAt]
    congr 1

/-- Lookup in `expectedSrVals` returns `some (evalAffine s.spec (basicIvAt iv k))`
    for some `s ∈ selected` with `s.dstReg = r`. -/
theorem lookupSrVal_expected_some (iv : BasicIvSpec) (selected : List Candidate)
    (k : Nat) (r : Reg) (v : Int)
    (hlook : lookupSrVal r (expectedSrVals iv selected k) = some v) :
    ∃ s ∈ selected, s.dstReg = r ∧ v = evalAffine s.spec (basicIvAt iv k) := by
  induction selected with
  | nil =>
    simp [expectedSrVals, lookupSrVal] at hlook
  | cons c cs ih =>
    simp only [expectedSrVals, List.map_cons, lookupSrVal] at hlook
    by_cases hEq : (c.dstReg == r) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hlook
      have hreg : c.dstReg = r := beq_iff_eq.mp hEq
      refine ⟨c, List.mem_cons_self .., hreg, ?_⟩
      rw [← hlook, srStateAt_eq_affine]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hlook
      obtain ⟨s, hs, hreg, hval⟩ := ih hlook
      exact ⟨s, List.mem_cons_of_mem c hs, hreg, hval⟩

/-- Single body instruction preserves register environment equality and `ivReg` value
    when `srVals = expectedSrVals iv selected k`. -/
theorem execSrInstr_eq_orig (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (k : Nat) (env : Env) (ins : BodyInstr)
    (hiv : env ivReg = basicIvAt iv k)
    (hwf : match ins with
      | .affineDef c  => c.dstReg ≠ ivReg ∧ ∀ s ∈ selected, s.dstReg = c.dstReg → s.spec = c.spec
      | .pureOp dst _ => dst ≠ ivReg) :
    execSrInstr ivReg (expectedSrVals iv selected k) env ins =
      execOrigInstr ivReg env ins ∧
    (execOrigInstr ivReg env ins) ivReg = basicIvAt iv k := by
  cases ins with
  | affineDef c =>
    rcases hwf with ⟨hne, hspec⟩
    constructor
    · simp only [execSrInstr, execOrigInstr]
      cases hlook : lookupSrVal c.dstReg (expectedSrVals iv selected k) with
      | none => rfl
      | some v =>
        obtain ⟨s, hs, hreg, hval⟩ := lookupSrVal_expected_some iv selected k c.dstReg v hlook
        have hsp := hspec s hs hreg
        rw [hval, hsp, hiv]
    · simp only [execOrigInstr]
      rw [envSet_other _ _ _ _ hne.symm, hiv]
  | pureOp dst f =>
    constructor
    · rfl
    · simp only [execOrigInstr]
      rw [envSet_other _ _ _ _ hwf.symm, hiv]

/-- Executing an entire well-formed loop body in the strength-reduced loop produces
    the EXACT same register environment as the original loop! -/
theorem execSrBody_eq_orig (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (k : Nat) (body : List BodyInstr) (env : Env)
    (hiv : env ivReg = basicIvAt iv k)
    (hwf : BodyWf ivReg selected body) :
    execSrBody ivReg (expectedSrVals iv selected k) body env =
      execOrigBody ivReg body env := by
  induction body generalizing env with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execSrBody, execOrigBody, List.foldl_cons]
    have hwf_hd := hwf ins (List.mem_cons_self ..)
    have hwf_tl : BodyWf ivReg selected rest := fun x hx => hwf x (List.mem_cons_of_mem ins hx)
    have ⟨heq, hiv'⟩ := execSrInstr_eq_orig ivReg iv selected k env ins hiv hwf_hd
    rw [heq]
    exact ih (execOrigInstr ivReg env ins) hiv' hwf_tl

/-- Lockstep simulation relation between original and strength-reduced loop states
    at iteration `k`. -/
structure SimRel (selected : List Candidate) (iv : BasicIvSpec) (k : Nat)
    (os : OrigLoopState) (ss : SrLoopState) : Prop where
  origIvEq : os.ivVal = basicIvAt iv k
  srIvEq   : ss.ivVal = basicIvAt iv k
  srValsEq : ss.srVals = expectedSrVals iv selected k
  envEq    : ∀ r : Reg, os.env r = ss.env r

/-- Preheader initialization establishes `SimRel` at iteration `0`. -/
theorem init_simRel (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (baseEnv : Env) :
    SimRel selected iv 0
      (initOrigLoop ivReg iv baseEnv)
      (initSrLoop ivReg iv selected baseEnv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [initOrigLoop, basicIvAt]
  · simp [initSrLoop, basicIvAt]
  · simp [initSrLoop, expectedSrVals, srStateAt]
  · intro r; rfl

/-- Single loop iteration preserves `SimRel` from iteration `k` to `k + 1`. -/
theorem step_simRel (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (body : List BodyInstr) (k : Nat) (os : OrigLoopState) (ss : SrLoopState)
    (hwf : BodyWf ivReg selected body)
    (hsim : SimRel selected iv k os ss) :
    SimRel selected iv (k + 1)
      (stepOrigLoop ivReg iv body os)
      (stepSrLoop ivReg iv selected body ss) := by
  have henv : os.env = ss.env := funext hsim.envEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [stepOrigLoop, hsim.origIvEq, basicIvAt_succ]
  · simp only [stepSrLoop, hsim.srIvEq, basicIvAt_succ]
  · simp only [stepSrLoop, hsim.srValsEq]
    exact advanceSrVals_expected iv selected k
  · intro r
    simp only [stepOrigLoop, stepSrLoop, hsim.origIvEq, hsim.srIvEq, hsim.srValsEq, henv]
    have hbody := execSrBody_eq_orig ivReg iv selected k body
      (envSet ss.env ivReg (basicIvAt iv k)) (by simp) hwf
    rw [hbody]

/-- Multi-iteration lockstep simulation theorem: for ANY number `n` of loop iterations,
    the strength-reduced loop maintains `SimRel` and agrees on every register. -/
theorem exec_simRel (ivReg : Reg) (iv : BasicIvSpec) (selected : List Candidate)
    (body : List BodyInstr) (baseEnv : Env)
    (hwf : BodyWf ivReg selected body) (n : Nat) :
    SimRel selected iv n
      (execOrigLoop ivReg iv body baseEnv n)
      (execSrLoop ivReg iv selected body baseEnv n) := by
  induction n with
  | zero =>
    exact init_simRel ivReg iv selected baseEnv
  | succ k ih =>
    exact step_simRel ivReg iv selected body k _ _ hwf ih

/-- End-to-end exact semantic equivalence of capped (`<= 2`) IV-SR over arbitrary iterations:
    every register in the environment (both reduced and unreduced candidates, plus all
    downstream accumulators) holds the exact same integer value after `n` iterations. -/
theorem ivsr_cap2_exact_equivalence
    (cryptosafe : Bool) (ivReg : Reg) (iv : BasicIvSpec)
    (cands : List Candidate) (body : List BodyInstr) (baseEnv : Env)
    (hwf : BodyWf ivReg (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body)
    (n : Nat) :
    ∀ r : Reg,
      (execOrigLoop ivReg iv body baseEnv n).env r =
      (execSrLoop ivReg iv (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body baseEnv n).env r :=
  (exec_simRel ivReg iv (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body baseEnv hwf n).envEq

/-- Length of live `srVals` carried across the back-edge is preserved at every iteration `n`
    and bounded by `MAX_LIVE_DERIVED_IV = 2`. -/
theorem ivsr_cap2_live_srVals_len_le_2
    (cryptosafe : Bool) (ivReg : Reg) (iv : BasicIvSpec)
    (cands : List Candidate) (body : List BodyInstr) (baseEnv : Env)
    (hwf : BodyWf ivReg (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body)
    (n : Nat) :
    (execSrLoop ivReg iv (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body baseEnv n).srVals.length ≤ 2 := by
  have hsim := exec_simRel ivReg iv (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body baseEnv hwf n
  rw [hsim.srValsEq]
  unfold expectedSrVals
  rw [List.length_map]
  unfold selectCandsForFn
  split
  · simp
  · exact selectCands_cap2_le_2 cands

/-! ============================================================================
    Part 4: Live-Variable Register-Pressure Bounds & Spill-Freedom Guarantees
    ============================================================================ -/

/-- Live-variable pressure profile of a loop before IV-SR. -/
structure PressureProfile where
  origHeaderLive : Nat
  origBodyPeak   : Nat
  regBudget      : Nat
  deriving DecidableEq, Repr

/-- Number of selected derived IVs whose `base` register becomes dead in the loop body
    after preheader fusion (`deadBase = true`). -/
def deadBaseCount (selected : List Candidate) : Nat :=
  (selected.filter (fun c => c.deadBase)).length

/-- `deadBaseCount` never exceeds `selected.length`. -/
theorem deadBaseCount_le_length (selected : List Candidate) :
    deadBaseCount selected ≤ selected.length := by
  unfold deadBaseCount
  exact List.length_filter_le _ _

/-- Header `block_param` live-variable count after IV-SR:
    each selected derived IV adds exactly 1 loop-carried `block_param` register. -/
def headerLiveAfter (p : PressureProfile) (selected : List Candidate) : Nat :=
  p.origHeaderLive + selected.length

/-- Peak live-variable pressure inside the loop body for unit-stride basic IVs (`step = 1`),
    where `srStep = stride` reuses the existing loop-invariant stride register (0 extra
    invariant registers per derived IV) and dead fused bases are released. -/
def bodyPeakAfterUnitStride (p : PressureProfile) (selected : List Candidate) : Nat :=
  p.origBodyPeak + selected.length - deadBaseCount selected

/-- Peak live-variable pressure inside the loop body for general non-unit-stride basic IVs
    (`step != 1`), where each derived IV adds 1 `block_param` and at most 1 hoisted
    `step * stride` invariant register. -/
def bodyPeakAfterGeneral (p : PressureProfile) (selected : List Candidate) : Nat :=
  p.origBodyPeak + 2 * selected.length

/-- Register spill count induced when live pressure exceeds hardware register budget `R`. -/
def spillCount (live budget : Nat) : Nat :=
  live - budget

/-- Zero spills iff live pressure fits within the register budget. -/
theorem spillCount_eq_zero_iff (live budget : Nat) :
    spillCount live budget = 0 ↔ live ≤ budget := by
  unfold spillCount
  omega

/-- Header live-variable pressure bound under `cap = 2`:
    IV-SR adds at most 2 loop-carried header registers. -/
theorem header_live_pressure_bound_cap2 (p : PressureProfile) (cryptosafe : Bool)
    (cands : List Candidate) :
    headerLiveAfter p (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) ≤
      p.origHeaderLive + 2 := by
  unfold headerLiveAfter selectCandsForFn
  split
  · simp
  · have h := selectCands_cap2_le_2 cands
    omega

/-- Unit-stride body peak pressure bound under `cap = 2`:
    peak live registers increase by at most 2 (and strictly less if fused bases die). -/
theorem unit_stride_peak_pressure_bound_cap2 (p : PressureProfile) (cryptosafe : Bool)
    (cands : List Candidate) :
    bodyPeakAfterUnitStride p (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) ≤
      p.origBodyPeak + 2 := by
  unfold bodyPeakAfterUnitStride selectCandsForFn
  split
  · simp [deadBaseCount]
  · have h := selectCands_cap2_le_2 cands
    omega

/-- Tighter unit-stride bound when every selected candidate fuses a dead `base` register:
    zero net peak register-pressure increase (`bodyPeakAfterUnitStride <= origBodyPeak`)! -/
theorem dead_base_zero_net_pressure_delta (p : PressureProfile) (selected : List Candidate)
    (hall : ∀ c ∈ selected, c.deadBase = true) :
    bodyPeakAfterUnitStride p selected ≤ p.origBodyPeak := by
  unfold bodyPeakAfterUnitStride deadBaseCount
  have hfilt : selected.filter (fun c => c.deadBase) = selected := by
    induction selected with
    | nil => rfl
    | cons x xs ih =>
      have hx : x.deadBase = true := hall x (List.mem_cons_self ..)
      have hxs : ∀ c ∈ xs, c.deadBase = true := fun c hc => hall c (List.mem_cons_of_mem x hc)
      simp [hx, ih hxs]
  rw [hfilt]
  omega

/-- General non-unit-stride body peak pressure bound under `cap = 2`:
    peak live registers increase by at most `2 * 2 = 4` (vs. `+8` under legacy `cap = 4`). -/
theorem general_peak_pressure_bound_cap2 (p : PressureProfile) (cryptosafe : Bool)
    (cands : List Candidate) :
    bodyPeakAfterGeneral p (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) ≤
      p.origBodyPeak + 4 := by
  unfold bodyPeakAfterGeneral selectCandsForFn
  split
  · simp
  · have h := selectCands_cap2_le_2 cands
    omega

/-- Spill-freedom theorem for unit-stride loops under `cap = 2`:
    whenever the loop has at least 2 free registers of headroom (`origBodyPeak + 2 <= regBudget`),
    `cap = 2` IV-SR induces ZERO register spills. -/
theorem spill_free_unit_stride_cap2 (p : PressureProfile) (cryptosafe : Bool)
    (cands : List Candidate)
    (hheadroom : p.origBodyPeak + 2 ≤ p.regBudget) :
    spillCount
      (bodyPeakAfterUnitStride p (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands))
      p.regBudget = 0 := by
  rw [spillCount_eq_zero_iff]
  have h := unit_stride_peak_pressure_bound_cap2 p cryptosafe cands
  omega

/-- Spill-freedom theorem for header `block_param` allocation under `cap = 2`. -/
theorem spill_free_header_cap2 (p : PressureProfile) (cryptosafe : Bool)
    (cands : List Candidate)
    (hheadroom : p.origHeaderLive + 2 ≤ p.regBudget) :
    spillCount
      (headerLiveAfter p (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands))
      p.regBudget = 0 := by
  rw [spillCount_eq_zero_iff]
  have h := header_live_pressure_bound_cap2 p cryptosafe cands
  omega

/-- Spill-freedom theorem for general non-unit-stride loops under `cap = 2`. -/
theorem spill_free_general_cap2 (p : PressureProfile) (cryptosafe : Bool)
    (cands : List Candidate)
    (hheadroom : p.origBodyPeak + 4 ≤ p.regBudget) :
    spillCount
      (bodyPeakAfterGeneral p (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands))
      p.regBudget = 0 := by
  rw [spillCount_eq_zero_iff]
  have h := general_peak_pressure_bound_cap2 p cryptosafe cands
  omega

/-- Monotonicity of header live pressure with respect to the cap parameter. -/
theorem header_live_mono_in_cap (p : PressureProfile) (cap1 cap2 : Nat)
    (h : cap1 ≤ cap2) (cands : List Candidate) :
    headerLiveAfter p (selectCands cap1 cands) ≤
      headerLiveAfter p (selectCands cap2 cands) := by
  unfold headerLiveAfter
  have hm := selectCands_length_mono cap1 cap2 h cands
  omega

/-- Monotonicity of general peak body pressure with respect to the cap parameter. -/
theorem general_peak_mono_in_cap (p : PressureProfile) (cap1 cap2 : Nat)
    (h : cap1 ≤ cap2) (cands : List Candidate) :
    bodyPeakAfterGeneral p (selectCands cap1 cands) ≤
      bodyPeakAfterGeneral p (selectCands cap2 cands) := by
  unfold bodyPeakAfterGeneral
  have hm := selectCands_length_mono cap1 cap2 h cands
  omega

/-- Strict improvement of `cap = 2` over legacy `cap = 4`:
    whenever a loop has `>= 3` distinct eligible candidates, `cap = 2` has strictly
    lower header live pressure than `cap = 4` (saving 1–2 loop-carried registers). -/
theorem cap2_strictly_lower_pressure_than_cap4 (p : PressureProfile) (cands : List Candidate)
    (h3 : 3 ≤ (dedupEligible [] cands).length) :
    headerLiveAfter p (selectCands MAX_LIVE_DERIVED_IV cands) <
      headerLiveAfter p (selectCands LEGACY_MAX_DERIVED_IV cands) := by
  unfold headerLiveAfter selectCands MAX_LIVE_DERIVED_IV LEGACY_MAX_DERIVED_IV
  simp only [List.length_take]
  omega

/-- `@cryptosafe` functions experience zero live-variable pressure delta. -/
theorem cryptosafe_zero_pressure_delta (p : PressureProfile) (cap : Nat) (cands : List Candidate) :
    headerLiveAfter p (selectCandsForFn true cap cands) = p.origHeaderLive ∧
    bodyPeakAfterUnitStride p (selectCandsForFn true cap cands) = p.origBodyPeak ∧
    bodyPeakAfterGeneral p (selectCandsForFn true cap cands) = p.origBodyPeak := by
  simp [selectCandsForFn, headerLiveAfter, bodyPeakAfterUnitStride, bodyPeakAfterGeneral,
    deadBaseCount]

/-- Bundled Master Soundness Theorem (`ivsr_reg_pressure_cap2_master_sound`):
    Capping IV-SR to `MAX_LIVE_DERIVED_IV = 2` simultaneously guarantees:
    1. Exact multi-iteration register equivalence (`∀ n r`) between original and reduced loops.
    2. Exact integer recurrence `i_k * stride + base` for every reduced derived IV at every step.
    3. At most 2 live derived IVs carried across the loop back-edge at every step.
    4. Header live-variable pressure bounded by `origHeaderLive + 2`.
    5. Unit-stride peak body pressure bounded by `origBodyPeak + 2` (and zero spills under headroom).
    6. General non-unit-stride peak body pressure bounded by `origBodyPeak + 4`.
    7. Every selected candidate is non-secret and loop-invariant (and `@cryptosafe` selects none). -/
theorem ivsr_reg_pressure_cap2_master_sound
    (cryptosafe : Bool) (ivReg : Reg) (iv : BasicIvSpec)
    (cands : List Candidate) (body : List BodyInstr) (baseEnv : Env)
    (p : PressureProfile)
    (hwf : BodyWf ivReg (selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands) body)
    (hheadroom : p.origBodyPeak + 2 ≤ p.regBudget) :
    let sel := selectCandsForFn cryptosafe MAX_LIVE_DERIVED_IV cands
    (∀ n r, (execOrigLoop ivReg iv body baseEnv n).env r =
            (execSrLoop ivReg iv sel body baseEnv n).env r) ∧
    (∀ c ∈ sel, ∀ k, srStateAt iv c.spec k = evalAffine c.spec (basicIvAt iv k)) ∧
    (∀ n, (execSrLoop ivReg iv sel body baseEnv n).srVals.length ≤ 2) ∧
    (headerLiveAfter p sel ≤ p.origHeaderLive + 2) ∧
    (bodyPeakAfterUnitStride p sel ≤ p.origBodyPeak + 2) ∧
    (spillCount (bodyPeakAfterUnitStride p sel) p.regBudget = 0) ∧
    (bodyPeakAfterGeneral p sel ≤ p.origBodyPeak + 4) ∧
    (∀ c ∈ sel, eligibleCand c = true) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r
    exact ivsr_cap2_exact_equivalence cryptosafe ivReg iv cands body baseEnv hwf n r
  · intro c _ k
    exact srStateAt_eq_affine iv c.spec k
  · intro n
    exact ivsr_cap2_live_srVals_len_le_2 cryptosafe ivReg iv cands body baseEnv hwf n
  · exact header_live_pressure_bound_cap2 p cryptosafe cands
  · exact unit_stride_peak_pressure_bound_cap2 p cryptosafe cands
  · exact spill_free_unit_stride_cap2 p cryptosafe cands hheadroom
  · exact general_peak_pressure_bound_cap2 p cryptosafe cands
  · intro c hc
    unfold selectCandsForFn at hc
    split at hc
    · simp at hc
    · exact selectCands_all_eligible MAX_LIVE_DERIVED_IV cands c hc

/-! ============================================================================
    Part 5: Concrete Executable/Decidable Negative-Control Counterexamples
    ============================================================================ -/

/-- Negative Control 1 (Necessity of loop-invariant `stride`):
    If `stride` varies across iterations (`stride(k) = k + 1`), hoisting a constant
    `srStep = step * stride(0)` diverges from `basicIvAt iv k * stride(k) + base` at `k = 1`. -/
theorem neg_ctrl_non_invariant_stride_diverges :
    ¬ (∀ (iv : BasicIvSpec) (strideFn : Nat → Int) (base : Int) (k : Nat),
        srStateAt iv { stride := strideFn 0, base := base } k =
          basicIvAt iv k * strideFn k + base) := by
  intro hall
  have h := hall { init := 0, step := 1 } (fun k => (k : Int) + 1) 0 1
  simp [srStateAt, srInit, srStep, basicIvAt] at h

/-- Negative Control 2 (Necessity of loop-invariant `base`):
    If `base` varies across iterations (`base(k) = k`), hoisting `srInit = init * stride + base(0)`
    diverges from `basicIvAt iv k * stride + base(k)` at `k = 1`. -/
theorem neg_ctrl_non_invariant_base_diverges :
    ¬ (∀ (iv : BasicIvSpec) (stride : Int) (baseFn : Nat → Int) (k : Nat),
        srStateAt iv { stride := stride, base := baseFn 0 } k =
          basicIvAt iv k * stride + baseFn k) := by
  intro hall
  have h := hall { init := 0, step := 1 } 4 (fun k => (k : Int)) 1
  simp [srStateAt, srInit, srStep, basicIvAt] at h

/-- Non-constant basic IV trajectory `i_{k+1} = i_k + stepFn k`. -/
def nonConstIvAt (init : Int) (stepFn : Nat → Int) : Nat → Int
  | 0     => init
  | k + 1 => nonConstIvAt init stepFn k + stepFn k

/-- Negative Control 3 (Necessity of constant basic IV `step`):
    If the basic IV increment changes per iteration (`stepFn k = k + 1`),
    a constant-increment strength-reduced counter diverges at `k = 2`. -/
theorem neg_ctrl_non_const_iv_step_diverges :
    ¬ (∀ (init : Int) (stepFn : Nat → Int) (d : DerivedSpec) (k : Nat),
        srStateAt { init := init, step := stepFn 0 } d k =
          evalAffine d (nonConstIvAt init stepFn k)) := by
  intro hall
  have h := hall 0 (fun k => (k : Int) + 1) { stride := 2, base := 0 } 2
  simp [srStateAt, srInit, srStep, evalAffine, nonConstIvAt] at h

/-- Buggy preheader initialization that forgets `iv.init * d.stride` (uses `d.base` alone). -/
def buggySrStateNoInitMul (iv : BasicIvSpec) (d : DerivedSpec) : Nat → Int
  | 0     => d.base
  | k + 1 => buggySrStateNoInitMul iv d k + srStep iv d

/-- Negative Control 4 (Necessity of exact preheader `srInit = init * stride + base`):
    Omitting `iv.init * d.stride` diverges immediately at iteration `0` whenever `init ≠ 0, stride ≠ 0`. -/
theorem neg_ctrl_wrong_srInit_diverges :
    ¬ (∀ (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat),
        buggySrStateNoInitMul iv d k = evalAffine d (basicIvAt iv k)) := by
  intro hall
  have h := hall { init := 3, step := 1 } { stride := 5, base := 7 } 0
  simp [buggySrStateNoInitMul, evalAffine, basicIvAt] at h

/-- Buggy latch update that adds `d.stride` instead of `iv.step * d.stride`. -/
def buggySrStateNoStepMul (iv : BasicIvSpec) (d : DerivedSpec) : Nat → Int
  | 0     => srInit iv d
  | k + 1 => buggySrStateNoStepMul iv d k + d.stride

/-- Negative Control 5 (Necessity of exact latch `srStep = iv.step * d.stride`):
    Using `d.stride` directly when `iv.step ≠ 1` (e.g., `step = 2, stride = 3`)
    diverges at iteration `1`. -/
theorem neg_ctrl_wrong_srStep_diverges :
    ¬ (∀ (iv : BasicIvSpec) (d : DerivedSpec) (k : Nat),
        buggySrStateNoStepMul iv d k = evalAffine d (basicIvAt iv k)) := by
  intro hall
  have h := hall { init := 0, step := 2 } { stride := 3, base := 1 } 1
  simp [buggySrStateNoStepMul, srInit, evalAffine, basicIvAt] at h

/-- Concrete 4-candidate loop workload used for register-pressure negative controls. -/
def fourEligibleCands : List Candidate :=
  [ { dstReg := 10, spec := { stride := 8,  base := 0   }, isSecret := false, usesLoopInv := true, deadBase := false }
  , { dstReg := 11, spec := { stride := 16, base := 64  }, isSecret := false, usesLoopInv := true, deadBase := false }
  , { dstReg := 12, spec := { stride := 1,  base := 128 }, isSecret := false, usesLoopInv := true, deadBase := false }
  , { dstReg := 13, spec := { stride := 24, base := 256 }, isSecret := false, usesLoopInv := true, deadBase := false }
  ]

/-- Concrete x86-64 pressure profile with 10 live registers and 12 allocatable GPRs
    (exact 2-register headroom). -/
def tightX64Profile : PressureProfile :=
  { origHeaderLive := 10, origBodyPeak := 10, regBudget := 12 }

/-- Negative Control 6 (Necessity of the `cap <= 2` register-pressure cap):
    On `tightX64Profile` (`orig = 10, budget = 12`) with 4 eligible candidates:
    - Legacy `cap = 4` exceeds the 12-GPR budget (`14 > 12`), causing 2 register spills.
    - Even `cap = 3` exceeds the 12-GPR budget (`13 > 12`), causing 1 register spill.
    - Tightened `cap = 2` stays spill-free (`12 <= 12`, 0 spills). -/
theorem neg_ctrl_dropping_cap2_causes_spills :
    spillCount (headerLiveAfter tightX64Profile (selectCands LEGACY_MAX_DERIVED_IV fourEligibleCands))
      tightX64Profile.regBudget = 2 ∧
    spillCount (headerLiveAfter tightX64Profile (selectCands 3 fourEligibleCands))
      tightX64Profile.regBudget = 1 ∧
    spillCount (headerLiveAfter tightX64Profile (selectCands MAX_LIVE_DERIVED_IV fourEligibleCands))
      tightX64Profile.regBudget = 0 := by
  decide

/-- Buggy candidate selector that drops the `!c.isSecret` / `@cryptosafe` check. -/
def buggySelectNoSecretGuard (cap : Nat) (cands : List Candidate) : List Candidate :=
  (cands.filter (fun c => c.usesLoopInv)).take cap

/-- Negative Control 7 (Necessity of the secret / `@cryptosafe` guard):
    Dropping `!c.isSecret` allows a secret-tainted candidate to be strength-reduced,
    whereas `selectCands` and `selectCandsForFn true` reject it cleanly. -/
theorem neg_ctrl_dropping_secret_guard_admits_secret :
    let secretCand : Candidate :=
      { dstReg := 20, spec := { stride := 8, base := 0 }, isSecret := true, usesLoopInv := true, deadBase := false }
    (buggySelectNoSecretGuard MAX_LIVE_DERIVED_IV [secretCand]).length = 1 ∧
    (selectCands MAX_LIVE_DERIVED_IV [secretCand]).length = 0 ∧
    (selectCandsForFn true MAX_LIVE_DERIVED_IV fourEligibleCands).length = 0 := by
  decide

/-- Negative Control 8 (Necessity of unique preheader initialization):
    If an alternate entry edge jumps into the loop header with `altInit = 5` while
    the derived IV `block_param` was initialized only for `preInit = 0`, the recurrence
    invariant breaks immediately at iteration `0` (`0 ≠ 5 * 8 + 4`). -/
theorem neg_ctrl_alternate_entry_without_preheader_init_breaks :
    let d : DerivedSpec := { stride := 8, base := 4 }
    let preIv : BasicIvSpec := { init := 0, step := 1 }
    let altIv : BasicIvSpec := { init := 5, step := 1 }
    srInit preIv d ≠ evalAffine d (basicIvAt altIv 0) := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Boundary Witnesses (`decide`)
    ============================================================================ -/

/-- Concrete 4-candidate loop body exercising all four candidate families
    (`mul`, `affine`, `addBase`, `shl3`) plus a downstream accumulator `reg 30`
    that sums all four derived values on every iteration. -/
def witnessBody : List BodyInstr :=
  [ .affineDef { dstReg := 10, spec := { stride := 8,  base := 0   }, isSecret := false, usesLoopInv := true, deadBase := false }
  , .affineDef { dstReg := 11, spec := { stride := 16, base := 64  }, isSecret := false, usesLoopInv := true, deadBase := true  }
  , .affineDef { dstReg := 12, spec := { stride := 1,  base := 128 }, isSecret := false, usesLoopInv := true, deadBase := false }
  , .affineDef { dstReg := 13, spec := { stride := 24, base := 256 }, isSecret := false, usesLoopInv := true, deadBase := false }
  , .pureOp 30 (fun e => e 30 + e 10 + e 11 + e 12 + e 13)
  ]

/-- Concrete basic IV starting at `init = 3` with non-unit `step = 2`. -/
def witnessIv : BasicIvSpec := { init := 3, step := 2 }

/-- Concrete base environment with accumulator `reg 30 = 0`. -/
def witnessBaseEnv : Env := fun _ => 0

/-- End-to-end executable witness: on a 4-candidate loop, `selectCands 2` reduces
    exactly the first 2 candidates (`reg 10`, `reg 11`), leaves `reg 12`, `reg 13`
    unreduced, produces identical register values (including accumulator `reg 30`)
    across iterations `0, 1, 2, 5, 10`, and keeps `srVals.length = 2 <= 2`. -/
theorem witness_cap2_four_cand_loop_exact :
    let sel := selectCands MAX_LIVE_DERIVED_IV fourEligibleCands
    sel.length = 2 ∧
    (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 10).srVals.length = 2 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 0).env 30 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 0).env 30 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 1).env 30 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 1).env 30 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 2).env 30 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 2).env 30 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 5).env 30 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 5).env 30 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 10).env 30 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 10).env 30 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 10).env 10 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 10).env 10 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 10).env 11 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 10).env 11 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 10).env 12 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 10).env 12 ∧
    (execOrigLoop 0 witnessIv witnessBody witnessBaseEnv 10).env 13 =
      (execSrLoop 0 witnessIv sel witnessBody witnessBaseEnv 10).env 13 := by
  decide

/-- Concrete `BitVec 64` wraparound boundary witness: even when `init` starts at
    `2^63 - 1` (`0x7FFFFFFFFFFFFFFF`) and `stride = 0xFFFFFFFFFFFFFFF9` (`-7`),
    strength reduction matches `i * stride + base` and `(i * stride + base) <<< 3`
    bit-for-bit across wraparound boundaries at iterations `0, 1, 5, 17`. -/
theorem witness_bv64_wraparound_exact :
    let iv64 : BasicIv64 := { init := BitVec.ofInt 64 I64_MAX, step := 3 }
    let d64  : DerivedSpec64 := { stride := BitVec.ofInt 64 (-7), base := BitVec.ofInt 64 I64_MIN }
    srState64At iv64 d64 0 = evalAffine64 d64 (basicIv64At iv64 0) ∧
    srState64At iv64 d64 1 = evalAffine64 d64 (basicIv64At iv64 1) ∧
    srState64At iv64 d64 5 = evalAffine64 d64 (basicIv64At iv64 5) ∧
    srState64At iv64 d64 17 = evalAffine64 d64 (basicIv64At iv64 17) ∧
    srState64At iv64 (shl3Spec64 d64) 5 = (evalAffine64 d64 (basicIv64At iv64 5)) <<< 3 ∧
    srState64At iv64 (shl3Spec64 d64) 17 = (evalAffine64 d64 (basicIv64At iv64 17)) <<< 3 := by
  decide

/-! ============================================================================
    Part 7: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.IvSrRegPressureCapSound.srStateAt_eq_affine' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.srStateAt_eq_affine

/--
info: 'ZedVerify.IvSrRegPressureCapSound.srState64At_eq_affine' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.srState64At_eq_affine

/--
info: 'ZedVerify.IvSrRegPressureCapSound.srState64At_shl3_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.srState64At_shl3_eq

/--
info: 'ZedVerify.IvSrRegPressureCapSound.srState64At_toInt_eq_affine_of_fitsI64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.srState64At_toInt_eq_affine_of_fitsI64

/--
info: 'ZedVerify.IvSrRegPressureCapSound.ivsr_cap2_exact_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.ivsr_cap2_exact_equivalence

/--
info: 'ZedVerify.IvSrRegPressureCapSound.ivsr_reg_pressure_cap2_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.ivsr_reg_pressure_cap2_master_sound

/--
info: 'ZedVerify.IvSrRegPressureCapSound.cap2_strictly_lower_pressure_than_cap4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.cap2_strictly_lower_pressure_than_cap4

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_non_invariant_stride_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_non_invariant_stride_diverges

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_non_invariant_base_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_non_invariant_base_diverges

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_non_const_iv_step_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_non_const_iv_step_diverges

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_wrong_srInit_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_wrong_srInit_diverges

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_wrong_srStep_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_wrong_srStep_diverges

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_dropping_cap2_causes_spills' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_dropping_cap2_causes_spills

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_dropping_secret_guard_admits_secret' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_dropping_secret_guard_admits_secret

/--
info: 'ZedVerify.IvSrRegPressureCapSound.neg_ctrl_alternate_entry_without_preheader_init_breaks' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.neg_ctrl_alternate_entry_without_preheader_init_breaks

/--
info: 'ZedVerify.IvSrRegPressureCapSound.witness_cap2_four_cand_loop_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.witness_cap2_four_cand_loop_exact

/--
info: 'ZedVerify.IvSrRegPressureCapSound.witness_bv64_wraparound_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvSrRegPressureCapSound.witness_bv64_wraparound_exact

end ZedVerify.IvSrRegPressureCapSound
