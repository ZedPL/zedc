/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Compile-Time Signed 64-Bit (`i64`) Constant Evaluator Exactness,
  Overflow Rejection, Negative-Accumulator Literal Parsing (`-2^63`),
  `O(1)`-Stack Worklist Machine Equivalence, SCCP `sccp_eval_i64`
  Soundness, and Arbitrary-Precision (`Int` / BigInt) Semantic Agreement

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ConstEvalOverflowExactSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/const_eval.zed`
        (`I64_MAX`, `I64_MIN`, `I64_SHIFT_BITS`, `ConstFrame`, `ConstMach`,
         `comptime_i64_ok`, `eval_const_add`, `eval_const_sub`, `eval_const_mul`,
         `eval_const_div`, `eval_const_shl`, `eval_const_pow`, `eval_const_binop`,
         `step_ce_eval`, `step_const_frame`, `eval_const_expr`)
    - `zed/selfhost/stage1_driver/types.zed`
        (`parse_int_lit_signed`, `parse_int_lit`)
    - `zed/selfhost/stage1_driver/ir_opt_sccp_eval.zed`
        (`SCCP_K`, `sccp_eval_i64`)
    - `zed/backend/x64_full/tests/lower_ops_direct_pmu_tests.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Signed 64-Bit Domain (`inI64`), `i62` Safe Domain (`inI62`),
             Checked Bounds Gate (`checkConstI64`), and Wrapping Divergence
             from Arbitrary-Precision (`Int` / BigInt) Arithmetic
    Part 2 — Multi-Radix Integer Literal Parsing (`parseIntLitSigned`) with
             Negative-Accumulator `-2^63` Exactness and Overflow Rejection
    Part 3 — Unary, Binary, Power, Shift, and Bitwise Operator Semantics:
             Checked `i64` vs. Arbitrary-Precision BigInt Exactness and
             Complete Overflow Rejection
    Part 4 — AST Constant Expressions, Recursive BigInt Semantics, Fused
             Negative-Literal Handling, and Lockstep Simulation of the
             `O(1)`-Stack Iterative Worklist Machine (`ConstMach`)
    Part 5 — Low-ZIR SCCP `sccpEvalI64` Soundness, Consistency with
             `evalConstBinop`, and Constant-Folding Rewrite Preservation
    Part 6 — Constructive Negative-Control Counterexamples (16 theorems
             proving strict necessity of every overflow, domain, and fusion guard)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ConstEvalOverflowExactSound.lean
-/

namespace ZedVerify.ConstEvalOverflowExactSound

/-! ============================================================================
    Part 1: Signed 64-Bit Domain (`inI64`), `i62` Safe Domain (`inI62`),
            Checked Bounds Gate (`checkConstI64`), and Wrapping Divergence
    ============================================================================ -/

/-- Maximum signed 64-bit integer ($2^{63} - 1$).
    Mirrors `I64_MAX` in `zed/selfhost/stage1_driver/const_eval.zed`. -/
def I64_MAX : Int := 9223372036854775807

/-- Minimum signed 64-bit integer ($-2^{63}$).
    Mirrors `0 - I64_MAX - 1` in `zed/selfhost/stage1_driver/const_eval.zed`. -/
def I64_MIN : Int := -9223372036854775808

/-- Two's-complement 64-bit modulus ($2^{64}$). -/
def I64_MOD : Int := 18446744073709551616

/-- Half-modulus ($2^{63}$). -/
def I64_HALF : Int := 9223372036854775808

/-- Bit width of a 64-bit integer shift operand (`0 ≤ b < 64`).
    Mirrors `I64_SHIFT_BITS` in `zed/selfhost/stage1_driver/const_eval.zed`. -/
def I64_SHIFT_BITS : Int := 64

/-- Safe `i62` sentinel bound ($2^{62} - 1$) used by `sccp_eval_i64` for
    overflow-free `add` and `sub`. Mirrors `SCCP_K[#safe]` in `ir_opt_sccp_eval.zed`. -/
def I62_SAFE : Int := 4611686018427387903

/-- Fail-closed compile-time constant evaluation error categories. -/
inductive EvalErr where
  | overflow
  | divByZero
  | nonPositiveMod
  | shiftOutOfRange
  | badIntLit
  | unresolvedConst
  | stackUnderflow
  | unsupportedOp
  | missingExpr
  deriving DecidableEq, Repr

/-- Evaluation outcome for both checked `i64` and BigInt reference evaluators. -/
inductive EvalRes (α : Type) where
  | ok (val : α)
  | err (e : EvalErr)
  deriving DecidableEq, Repr

/-- Propositional signed 64-bit range predicate: `-2^63 ≤ v ≤ 2^63 - 1`. -/
def inI64 (v : Int) : Prop :=
  I64_MIN ≤ v ∧ v ≤ I64_MAX

/-- Executable boolean signed 64-bit range predicate. -/
def inI64b (v : Int) : Bool :=
  decide (I64_MIN ≤ v) && decide (v ≤ I64_MAX)

/-- Propositional safe `i62` range predicate: `-(2^62 - 1) ≤ v ≤ 2^62 - 1`. -/
def inI62 (v : Int) : Prop :=
  -I62_SAFE ≤ v ∧ v ≤ I62_SAFE

/-- Executable boolean safe `i62` range predicate. -/
def inI62b (v : Int) : Bool :=
  decide (-I62_SAFE ≤ v) && decide (v ≤ I62_SAFE)

/-- Enforces signed 64-bit integer bounds `[-2^63, 2^63 - 1]` for top-level
    constant results. Mirrors `comptime_i64_ok` and checked `eval_const_*` in `const_eval.zed`. -/
def checkConstI64 (v : Int) : EvalRes Int :=
  if v < I64_MIN || v > I64_MAX then .err .overflow else .ok v

/-- Standard two's-complement 64-bit wrapping projection onto `[-2^63, 2^63 - 1]`. -/
def wrapI64 (v : Int) : Int :=
  ((v - I64_MIN) % I64_MOD) + I64_MIN

theorem i64_bounds_identities :
    I64_MIN = 0 - I64_MAX - 1 ∧
    I64_HALF = I64_MAX + 1 ∧
    I64_MIN = -I64_HALF ∧
    I64_MOD = 2 * I64_HALF ∧
    I64_MAX - I64_MIN + 1 = I64_MOD ∧
    I64_MAX = 2 * I62_SAFE + 1 := by
  decide

theorem inI64b_eq_true_iff (v : Int) : inI64b v = true ↔ inI64 v := by
  unfold inI64b inI64
  simp [Bool.and_eq_true]

theorem inI64b_eq_false_iff (v : Int) : inI64b v = false ↔ ¬ inI64 v := by
  rw [← Bool.not_eq_true, inI64b_eq_true_iff]

theorem inI62b_eq_true_iff (v : Int) : inI62b v = true ↔ inI62 v := by
  unfold inI62b inI62
  simp [Bool.and_eq_true]

theorem checkConstI64_ok_iff (v r : Int) :
    checkConstI64 v = .ok r ↔ inI64 v ∧ r = v := by
  unfold checkConstI64 inI64 I64_MIN I64_MAX
  constructor
  · intro h
    split at h
    · cases h
    · cases h
      rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
      omega
  · rintro ⟨⟨hlo, hhi⟩, rfl⟩
    have hcond : (decide (r < -9223372036854775808) || decide (r > 9223372036854775807)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [hcond]

theorem checkConstI64_err_iff (v : Int) (e : EvalErr) :
    checkConstI64 v = .err e ↔ ¬ inI64 v ∧ e = .overflow := by
  unfold checkConstI64 inI64 I64_MIN I64_MAX
  constructor
  · intro h
    split at h
    · cases h
      rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by omega, rfl⟩
    · cases h
  · rintro ⟨hnot, rfl⟩
    have hcond : (decide (v < -9223372036854775808) || decide (v > 9223372036854775807)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    simp [hcond]

theorem checkConstI64_of_inI64 {v : Int} (hv : inI64 v) :
    checkConstI64 v = .ok v :=
  (checkConstI64_ok_iff v v).2 ⟨hv, rfl⟩

theorem checkConstI64_of_not_inI64 {v : Int} (hv : ¬ inI64 v) :
    checkConstI64 v = .err .overflow :=
  (checkConstI64_err_iff v .overflow).2 ⟨hv, rfl⟩

theorem inI64_zero : inI64 0 := by unfold inI64 I64_MIN I64_MAX; omega
theorem inI64_one : inI64 1 := by unfold inI64 I64_MIN I64_MAX; omega
theorem inI64_neg_one : inI64 (-1) := by unfold inI64 I64_MIN I64_MAX; omega
theorem inI64_min : inI64 I64_MIN := by unfold inI64 I64_MIN I64_MAX; omega
theorem inI64_max : inI64 I64_MAX := by unfold inI64 I64_MIN I64_MAX; omega

theorem inI64_bool_int (b : Bool) : inI64 (if b then 1 else 0) := by
  cases b
  · exact inI64_zero
  · exact inI64_one

theorem inI64_neg_iff {v : Int} (hv : inI64 v) :
    inI64 (-v) ↔ v ≠ I64_MIN := by
  unfold inI64 I64_MIN I64_MAX at hv ⊢
  omega

theorem not_inI64_neg_min : ¬ inI64 (-I64_MIN) := by
  unfold inI64 I64_MIN I64_MAX; omega

theorem inI62_implies_inI64 {v : Int} (hv : inI62 v) : inI64 v := by
  unfold inI62 I62_SAFE at hv
  unfold inI64 I64_MIN I64_MAX
  omega

theorem inI62_add_inI64 {a b : Int} (ha : inI62 a) (hb : inI62 b) :
    inI64 (a + b) := by
  unfold inI62 I62_SAFE at ha hb
  unfold inI64 I64_MIN I64_MAX
  omega

theorem inI62_sub_inI64 {a b : Int} (ha : inI62 a) (hb : inI62 b) :
    inI64 (a - b) := by
  unfold inI62 I62_SAFE at ha hb
  unfold inI64 I64_MIN I64_MAX
  omega

theorem wrapI64_inI64 (v : Int) : inI64 (wrapI64 v) := by
  unfold wrapI64 inI64 I64_MIN I64_MAX I64_MOD
  have hmod_nonneg : 0 ≤ (v - -9223372036854775808) % 18446744073709551616 :=
    Int.emod_nonneg _ (by decide)
  have hmod_lt : (v - -9223372036854775808) % 18446744073709551616 < 18446744073709551616 :=
    Int.emod_lt_of_pos _ (by decide)
  omega

theorem wrapI64_eq_self_iff (v : Int) : wrapI64 v = v ↔ inI64 v := by
  constructor
  · intro h
    rw [← h]
    exact wrapI64_inI64 v
  · intro hv
    unfold wrapI64 I64_MIN I64_MOD
    unfold inI64 I64_MIN I64_MAX at hv
    have hnonneg : 0 ≤ v - -9223372036854775808 := by omega
    have hlt : v - -9223372036854775808 < 18446744073709551616 := by omega
    rw [Int.emod_eq_of_lt hnonneg hlt]
    omega

/-- Fundamental soundness contrast: whenever an arbitrary-precision result `v`
    escapes `[-2^63, 2^63 - 1]`, silent 64-bit two's-complement wrapping produces
    a strictly wrong value (`wrapI64 v ≠ v`), whereas `checkConstI64` rejects it
    fail-closed with `.err .overflow`. -/
theorem overflow_wrap_diverges_check_rejects {v : Int} (hv : ¬ inI64 v) :
    wrapI64 v ≠ v ∧ checkConstI64 v = .err .overflow := by
  constructor
  · intro h
    exact hv ((wrapI64_eq_self_iff v).1 h)
  · exact checkConstI64_of_not_inI64 hv

/-- Exactness duality: `checkConstI64 v = .ok v` if and only if silent wrapping
    would agree with arbitrary-precision `v`. -/
theorem checkConstI64_ok_iff_wrap_exact (v : Int) :
    checkConstI64 v = .ok v ↔ wrapI64 v = v := by
  rw [checkConstI64_ok_iff, wrapI64_eq_self_iff]
  simp

/-! ============================================================================
    Part 2: Multi-Radix Integer Literal Parsing (`parse_int_lit_signed`) with
            Negative-Accumulator `-2^63` Exactness and Overflow Rejection
    ============================================================================ -/

/-- Supported integer literal radices (`0b`, `0o`, decimal, `0x`).
    Mirrors `INT_SPEC` in `zed/selfhost/stage1_driver/types.zed`. -/
inductive Radix where
  | bin
  | oct
  | dec
  | hex
  deriving DecidableEq, Repr

/-- Numeric base of a `Radix` (`2`, `8`, `10`, or `16`). -/
def Radix.base : Radix → Int
  | .bin => 2
  | .oct => 8
  | .dec => 10
  | .hex => 16

theorem radix_base_ge_two (r : Radix) : 2 ≤ r.base := by
  cases r <;> decide

theorem radix_base_pos (r : Radix) : 0 < r.base := by
  cases r <;> decide

theorem radix_base_le_sixteen (r : Radix) : r.base ≤ 16 := by
  cases r <;> decide

/-- A single token in a raw integer literal body: either a digit value or an
    underscore visual separator (`_`). -/
inductive LitToken where
  | digit (d : Int)
  | sep
  deriving DecidableEq, Repr

/-- Raw ASCII digit decoder returning `-1` for invalid bytes. -/
def rawAsciiDigit (b : Nat) : Int :=
  if 48 ≤ b ∧ b ≤ 57 then (b - 48 : Nat)
  else if 97 ≤ b ∧ b ≤ 102 then (b - 87 : Nat)
  else if 65 ≤ b ∧ b ≤ 70 then (b - 55 : Nat)
  else -1

/-- Decodes one ASCII byte in base `r`, mirroring `decode_digit` in
    `zed/selfhost/stage1_driver/types.zed` and `lit_eval.zed`. -/
def decodeAsciiDigit (b : Nat) (r : Radix) : Option Int :=
  let d := rawAsciiDigit b
  if 0 ≤ d ∧ d < r.base then some d else none

/-- Checks whether a digit `d` is valid for radix `r` (`0 ≤ d < r.base`). -/
def validDigit (r : Radix) (d : Int) : Prop :=
  0 ≤ d ∧ d < r.base

/-- Executable digit validity check. -/
def validDigitb (r : Radix) (d : Int) : Bool :=
  decide (0 ≤ d) && decide (d < r.base)

theorem validDigitb_eq_true_iff (r : Radix) (d : Int) :
    validDigitb r d = true ↔ validDigit r d := by
  unfold validDigitb validDigit
  simp [Bool.and_eq_true]

theorem decodeAsciiDigit_valid {b : Nat} {r : Radix} {d : Int}
    (h : decodeAsciiDigit b r = some d) : validDigit r d := by
  unfold decodeAsciiDigit at h
  dsimp only at h
  by_cases hok : 0 ≤ rawAsciiDigit b ∧ rawAsciiDigit b < r.base
  · simp [hok] at h
    subst h
    exact hok
  · simp [hok] at h

/-- Strips underscore separators from a literal token list, returning the raw
    digit sequence. -/
def stripSeps : List LitToken → List Int
  | [] => []
  | .sep :: ts => stripSeps ts
  | .digit d :: ts => d :: stripSeps ts

/-- Arbitrary-precision BigInt reference evaluation of a list of digits in base `r`
    from an initial accumulator `acc`. -/
def bigIntDigitsAux (r : Radix) (acc : Int) : List Int → Option Int
  | [] => some acc
  | d :: ds =>
      if validDigitb r d then bigIntDigitsAux r (acc * r.base + d) ds
      else none

/-- Arbitrary-precision BigInt reference parser for a tokenized literal with sign flag. -/
def bigIntParseLit (r : Radix) (isNeg : Bool) (toks : List LitToken) : EvalRes Int :=
  let ds := stripSeps toks
  if ds.isEmpty then .err .badIntLit
  else
    match bigIntDigitsAux r 0 ds with
    | none => .err .badIntLit
    | some mag => .ok (if isNeg then -mag else mag)

/-- Quotient bound `I64_MAX / base` for positive accumulation.
    Mirrors `max_q = i64_max div base` in `types.zed::parse_int_lit_signed`. -/
def posMaxQ (r : Radix) : Int := I64_MAX / r.base

/-- Remainder bound `I64_MAX % base` for positive accumulation.
    Mirrors `max_r = i64_max mod base` in `types.zed::parse_int_lit_signed`. -/
def posMaxR (r : Radix) : Int := I64_MAX % r.base

/-- Negative quotient limit for `acc * base - d ≥ I64_MIN`.
    Mirrors `neg_lim_q` in `zed/selfhost/stage1_driver/types.zed` lines 338–339:
      `neg_lim_q = if d == 0 then 0 - max_q - (if max_r == base - 1 then 1 else 0)`
      `            else 0 - (i64_max - (d - 1)) div base` -/
def negLimQ (r : Radix) (d : Int) : Int :=
  if d == 0 then
    0 - posMaxQ r - (if posMaxR r == r.base - 1 then 1 else 0)
  else
    0 - (I64_MAX - (d - 1)) / r.base

/-- Key arithmetic theorem for the positive overflow guard in `parse_int_lit_signed`:
    For valid digit `0 ≤ d < base`,
    `acc * base + d ≤ I64_MAX ↔ acc < posMaxQ r ∨ (acc = posMaxQ r ∧ d ≤ posMaxR r)`. -/
theorem pos_step_guard_iff (r : Radix) {acc d : Int}
    (hd : validDigit r d) :
    acc * r.base + d ≤ I64_MAX ↔
      acc < posMaxQ r ∨ (acc = posMaxQ r ∧ d ≤ posMaxR r) := by
  unfold validDigit posMaxQ posMaxR at *
  cases r <;> (simp only [Radix.base, I64_MAX] at hd ⊢; omega)

/-- Key arithmetic theorem for the negative-accumulator overflow guard in
    `parse_int_lit_signed`:
    For valid digit `0 ≤ d < base`,
    `I64_MIN ≤ acc * base - d ↔ negLimQ r d ≤ acc`.
    Crucially, this permits `acc * base - d = -9223372036854775808 = I64_MIN`
    without ever forming `+9223372036854775808`! -/
theorem neg_step_guard_iff (r : Radix) {acc d : Int}
    (hd : validDigit r d) :
    I64_MIN ≤ acc * r.base - d ↔ negLimQ r d ≤ acc := by
  by_cases h0 : d = 0
  · subst h0
    cases r
    · have hq : negLimQ .bin 0 = -4611686018427387904 := by decide
      rw [hq]; simp only [Radix.base, I64_MIN]; omega
    · have hq : negLimQ .oct 0 = -1152921504606846976 := by decide
      rw [hq]; simp only [Radix.base, I64_MIN]; omega
    · have hq : negLimQ .dec 0 = -922337203685477580 := by decide
      rw [hq]; simp only [Radix.base, I64_MIN]; omega
    · have hq : negLimQ .hex 0 = -576460752303423488 := by decide
      rw [hq]; simp only [Radix.base, I64_MIN]; omega
  · cases r <;> (
      simp only [validDigit, Radix.base] at hd
      simp only [negLimQ, Radix.base, I64_MIN, I64_MAX, beq_iff_eq, h0, ↓reduceIte]
      omega)

/-- Iterative positive digit accumulator mirroring the `!is_neg` branch of
    `types.zed::parse_int_lit_signed`. -/
def parsePosLoop (r : Radix) (acc : Int) (digits : Nat) : List LitToken → EvalRes Int
  | [] => if digits == 0 then .err .badIntLit else .ok acc
  | .sep :: ts => parsePosLoop r acc digits ts
  | .digit d :: ts =>
      if !validDigitb r d then .err .badIntLit
      else if acc < 0 || acc > posMaxQ r || (acc == posMaxQ r && d > posMaxR r) then
        .err .badIntLit
      else
        parsePosLoop r (acc * r.base + d) (digits + 1) ts

/-- Iterative negative digit accumulator mirroring the `is_neg` branch of
    `types.zed::parse_int_lit_signed`. Accumulates negatively so `-2^63` never
    overflows intermediate signed 64-bit bounds. -/
def parseNegLoop (r : Radix) (acc : Int) (digits : Nat) : List LitToken → EvalRes Int
  | [] => if digits == 0 then .err .badIntLit else .ok acc
  | .sep :: ts => parseNegLoop r acc digits ts
  | .digit d :: ts =>
      if !validDigitb r d then .err .badIntLit
      else if acc > 0 || acc < negLimQ r d then
        .err .badIntLit
      else
        parseNegLoop r (acc * r.base - d) (digits + 1) ts

/-- Full signed 64-bit literal parser mirroring `parse_int_lit_signed`. -/
def parseIntLitSigned (r : Radix) (isNeg : Bool) (toks : List LitToken) : EvalRes Int :=
  if isNeg then parseNegLoop r 0 0 toks else parsePosLoop r 0 0 toks

/-- Helper: `acc ≤ acc * r.base + d` when `0 ≤ acc` and `0 ≤ d`. -/
theorem acc_le_step (r : Radix) {acc d : Int} (hacc : 0 ≤ acc) (hd : 0 ≤ d) :
    acc ≤ acc * r.base + d := by
  have hbase : 2 ≤ r.base := radix_base_ge_two r
  have hmul : acc * 1 ≤ acc * r.base := Int.mul_le_mul_of_nonneg_left (by omega) hacc
  omega

/-- Helper: BigInt digit accumulation is monotone in the accumulator. -/
theorem bigIntDigitsAux_ge_acc (r : Radix) {acc res : Int} {ds : List Int}
    (hacc : 0 ≤ acc) (h : bigIntDigitsAux r acc ds = some res) :
    acc ≤ res := by
  induction ds generalizing acc with
  | nil =>
      simp [bigIntDigitsAux] at h
      omega
  | cons d rest ih =>
      simp only [bigIntDigitsAux] at h
      split at h
      · rename_i hd
        rw [validDigitb_eq_true_iff] at hd
        have hstep : acc ≤ acc * r.base + d := acc_le_step r hacc hd.1
        have hrec := ih (by omega) h
        omega
      · cases h

/-- Helper: If `bigIntDigitsAux r acc ds = some res` and `acc > I64_MAX`, then `res > I64_MAX`. -/
theorem bigIntDigitsAux_overflow_persists (r : Radix) {acc res : Int} {ds : List Int}
    (hacc : I64_MAX < acc) (h : bigIntDigitsAux r acc ds = some res) :
    I64_MAX < res := by
  have hge := bigIntDigitsAux_ge_acc r (by unfold I64_MAX at hacc; omega) h
  omega

/-- Helper: Negated BigInt accumulation equals `parseNegLoop` algebraically:
    accumulating `acc' = acc * base - d` starting at `-m` yields `-(bigIntDigitsAux r m ds)`. -/
theorem bigIntDigitsAux_neg_step (r : Radix) (m d : Int) :
    (-m) * r.base - d = -(m * r.base + d) := by
  rw [Int.neg_mul]
  omega

/-- Helper: `stripSeps ts = []` iff there are no `.digit` tokens in `ts`. -/
theorem stripSeps_isEmpty_iff_zero_digits (ts : List LitToken) :
    (stripSeps ts).isEmpty = true ↔ ∀ d, LitToken.digit d ∉ ts := by
  induction ts with
  | nil => simp [stripSeps]
  | cons t rest ih =>
      cases t with
      | sep =>
          simp only [stripSeps, List.mem_cons, reduceCtorEq, false_or]
          exact ih
      | digit d =>
          simp only [stripSeps, List.isEmpty_cons, Bool.false_eq_true, false_iff]
          intro hall
          exact hall d List.mem_cons_self

/-- Complete invariant theorem for `parsePosLoop`:
    Starting from `0 ≤ acc ≤ I64_MAX` and `digits` count, `parsePosLoop r acc digits ts`
    returns `.ok v` iff `(digits > 0 ∨ ¬ (stripSeps ts).isEmpty)` AND
    `bigIntDigitsAux r acc (stripSeps ts) = some v` AND `inI64 v`! -/
theorem parsePosLoop_ok_iff (r : Radix) (ts : List LitToken) :
    ∀ (acc : Int) (digits : Nat) (v : Int),
      0 ≤ acc → acc ≤ I64_MAX →
      (parsePosLoop r acc digits ts = .ok v ↔
        (digits > 0 ∨ (stripSeps ts).isEmpty = false) ∧
        bigIntDigitsAux r acc (stripSeps ts) = some v ∧
        inI64 v) := by
  induction ts with
  | nil =>
      intro acc digits v hlo hhi
      simp only [parsePosLoop, stripSeps, List.isEmpty_nil, bigIntDigitsAux]
      constructor
      · intro h
        split at h
        · cases h
        · cases h
          rename_i hne
          simp only [beq_iff_eq] at hne
          exact ⟨Or.inl (by omega), rfl, ⟨by unfold I64_MIN; omega, hhi⟩⟩
      · rintro ⟨hdig, hval, _⟩
        cases hval
        rcases hdig with hpos | hne
        · have : (digits == 0) = false := by simp; omega
          simp [this]
        · cases hne
  | cons t rest ih =>
      intro acc digits v hlo hhi
      cases t with
      | sep =>
          simp only [parsePosLoop, stripSeps]
          exact ih acc digits v hlo hhi
      | digit d =>
          simp only [parsePosLoop, stripSeps, List.isEmpty_cons, bigIntDigitsAux]
          by_cases hd : validDigitb r d = true
          · have hdv : validDigit r d := (validDigitb_eq_true_iff r d).1 hd
            simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hstep : acc * r.base + d ≤ I64_MAX
            · have hguard : (decide (acc < 0) || decide (acc > posMaxQ r) ||
                  ((acc == posMaxQ r) && decide (d > posMaxR r))) = false := by
                have hiff := (pos_step_guard_iff r hdv).1 hstep
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                  decide_eq_false_iff_not, beq_eq_false_iff_ne]
                refine ⟨⟨by omega, ?_⟩, ?_⟩
                · rcases hiff with hlt | ⟨heq, _⟩ <;> omega
                · rcases hiff with hlt | ⟨_, hle⟩
                  · left; omega
                  · right; omega
              simp only [hguard, Bool.false_eq_true, ↓reduceIte]
              have hnew_lo : 0 ≤ acc * r.base + d := by
                have hle := acc_le_step r hlo hdv.1; omega
              rw [ih (acc * r.base + d) (digits + 1) v hnew_lo hstep]
              constructor
              · rintro ⟨_, hbig, hin⟩
                exact ⟨Or.inr trivial, hbig, hin⟩
              · rintro ⟨_, hbig, hin⟩
                exact ⟨Or.inl (by omega), hbig, hin⟩
            · have hguard : (decide (acc < 0) || decide (acc > posMaxQ r) ||
                  ((acc == posMaxQ r) && decide (d > posMaxR r))) = true := by
                have hnot : ¬ (acc < posMaxQ r ∨ (acc = posMaxQ r ∧ d ≤ posMaxR r)) := by
                  intro h; exact hstep ((pos_step_guard_iff r hdv).2 h)
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                omega
              simp only [hguard, ↓reduceIte, reduceCtorEq, false_iff]
              rintro ⟨_, hbig, hin⟩
              have hov := bigIntDigitsAux_overflow_persists r (by omega) hbig
              unfold inI64 at hin
              omega
          · have hdf : validDigitb r d = false := Bool.eq_false_iff.2 hd
            simp [hdf]

/-- Complete invariant theorem for `parseNegLoop`:
    Starting from `I64_MIN ≤ -m ≤ 0` (`m ≥ 0`), `parseNegLoop r (-m) digits ts`
    returns `.ok v` iff `(digits > 0 ∨ ¬ (stripSeps ts).isEmpty)` AND
    `∃ mag, bigIntDigitsAux r m (stripSeps ts) = some mag ∧ v = -mag ∧ inI64 v`! -/
theorem parseNegLoop_ok_iff (r : Radix) (ts : List LitToken) :
    ∀ (m : Int) (digits : Nat) (v : Int),
      0 ≤ m → I64_MIN ≤ -m →
      (parseNegLoop r (-m) digits ts = .ok v ↔
        (digits > 0 ∨ (stripSeps ts).isEmpty = false) ∧
        ∃ mag, bigIntDigitsAux r m (stripSeps ts) = some mag ∧ v = -mag ∧ inI64 v) := by
  induction ts with
  | nil =>
      intro m digits v hm hmin
      simp only [parseNegLoop, stripSeps, List.isEmpty_nil, bigIntDigitsAux]
      constructor
      · intro h
        split at h
        · cases h
        · cases h
          rename_i hne
          simp only [beq_iff_eq] at hne
          refine ⟨Or.inl (by omega), m, rfl, rfl, hmin, by unfold I64_MAX; omega⟩
      · rintro ⟨hdig, mag, hmag, rfl, _⟩
        cases hmag
        rcases hdig with hpos | hne
        · have : (digits == 0) = false := by simp; omega
          simp [this]
        · cases hne
  | cons t rest ih =>
      intro m digits v hm hmin
      cases t with
      | sep =>
          simp only [parseNegLoop, stripSeps]
          exact ih m digits v hm hmin
      | digit d =>
          simp only [parseNegLoop, stripSeps, List.isEmpty_cons, bigIntDigitsAux]
          by_cases hd : validDigitb r d = true
          · have hdv : validDigit r d := (validDigitb_eq_true_iff r d).1 hd
            simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hstep : I64_MIN ≤ (-m) * r.base - d
            · have hguard : (decide (-m > 0) || decide (-m < negLimQ r d)) = false := by
                have hlim := (neg_step_guard_iff r hdv).1 hstep
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                omega
              simp only [hguard, Bool.false_eq_true, ↓reduceIte]
              have heq : (-m) * r.base - d = -(m * r.base + d) := bigIntDigitsAux_neg_step r m d
              rw [heq]
              have hm' : 0 ≤ m * r.base + d := by
                have hle := acc_le_step r hm hdv.1; omega
              have hmin' : I64_MIN ≤ -(m * r.base + d) := by omega
              rw [ih (m * r.base + d) (digits + 1) v hm' hmin']
              constructor
              · rintro ⟨_, mag, hbig, rfl, hin⟩
                exact ⟨Or.inr trivial, mag, hbig, rfl, hin⟩
              · rintro ⟨_, mag, hbig, rfl, hin⟩
                exact ⟨Or.inl (by omega), mag, hbig, rfl, hin⟩
            · have hguard : (decide (-m > 0) || decide (-m < negLimQ r d)) = true := by
                have hnot : ¬ (negLimQ r d ≤ -m) := by
                  intro h; exact hstep ((neg_step_guard_iff r hdv).2 h)
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                omega
              simp only [hguard, ↓reduceIte, reduceCtorEq, false_iff]
              rintro ⟨_, mag, hbig, rfl, hin⟩
              have hm' : 0 ≤ m * r.base + d := by
                have hle := acc_le_step r hm hdv.1; omega
              have hge := bigIntDigitsAux_ge_acc r hm' hbig
              have heq : (-m) * r.base - d = -(m * r.base + d) := bigIntDigitsAux_neg_step r m d
              unfold inI64 at hin
              omega
          · have hdf : validDigitb r d = false := Bool.eq_false_iff.2 hd
            simp [hdf]

/-- Flagship Literal Parsing Theorem:
    `parseIntLitSigned` returns `.ok v` if and only if arbitrary-precision
    `bigIntParseLit` returns `.ok v` AND `inI64 v` holds!
    In particular, `-9223372036854775808` (`-2^63`) is accepted cleanly, while
    `+9223372036854775808` and `-9223372036854775809` are rejected. -/
theorem parseIntLitSigned_ok_iff_bigInt_inI64 (r : Radix) (isNeg : Bool)
    (toks : List LitToken) (v : Int) :
    parseIntLitSigned r isNeg toks = .ok v ↔
      bigIntParseLit r isNeg toks = .ok v ∧ inI64 v := by
  unfold parseIntLitSigned bigIntParseLit
  cases isNeg with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [parsePosLoop_ok_iff r toks 0 0 v (by omega) (by unfold I64_MAX; omega)]
      constructor
      · rintro ⟨hdig, hbig, hin⟩
        have hne : (stripSeps toks).isEmpty = false := by
          rcases hdig with hlt | hne
          · omega
          · exact hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hbig]
        exact ⟨trivial, hin⟩
      · rintro ⟨hbig, hin⟩
        split at hbig
        · cases hbig
        · rename_i hne
          have hnef : (stripSeps toks).isEmpty = false := Bool.eq_false_iff.2 hne
          cases haux : bigIntDigitsAux r 0 (stripSeps toks) with
          | none => simp [haux] at hbig
          | some mag =>
              simp only [haux, EvalRes.ok.injEq] at hbig
              subst hbig
              exact ⟨Or.inr hnef, rfl, hin⟩
  | true =>
      simp only [↓reduceIte]
      have hneg := parseNegLoop_ok_iff r toks 0 0 v (by omega) (by unfold I64_MIN; omega)
      simp only [Int.neg_zero] at hneg
      rw [hneg]
      constructor
      · rintro ⟨hdig, mag, hbig, rfl, hin⟩
        have hne : (stripSeps toks).isEmpty = false := by
          rcases hdig with hlt | hne
          · omega
          · exact hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hbig]
        exact ⟨trivial, hin⟩
      · rintro ⟨hbig, hin⟩
        split at hbig
        · cases hbig
        · rename_i hne
          have hnef : (stripSeps toks).isEmpty = false := Bool.eq_false_iff.2 hne
          cases haux : bigIntDigitsAux r 0 (stripSeps toks) with
          | none => simp [haux] at hbig
          | some mag =>
              simp only [haux, EvalRes.ok.injEq] at hbig
              subst hbig
              exact ⟨Or.inr hnef, mag, rfl, rfl, hin⟩

/-- Corollary: `parseIntLitSigned` never produces an out-of-range `i64` value. -/
theorem parseIntLitSigned_sound_inI64 {r : Radix} {isNeg : Bool} {toks : List LitToken} {v : Int}
    (h : parseIntLitSigned r isNeg toks = .ok v) :
    inI64 v :=
  ((parseIntLitSigned_ok_iff_bigInt_inI64 r isNeg toks v).1 h).2

/-- Helper: every error returned by `parsePosLoop` is `.badIntLit`. -/
theorem parsePosLoop_err_eq (r : Radix) (acc : Int) (digits : Nat)
    (ts : List LitToken) (e : EvalErr)
    (h : parsePosLoop r acc digits ts = .err e) : e = .badIntLit := by
  induction ts generalizing acc digits with
  | nil =>
      unfold parsePosLoop at h
      split at h <;> cases h; rfl
  | cons t rest ih =>
      cases t with
      | sep => exact ih acc digits h
      | digit d =>
          unfold parsePosLoop at h
          split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · exact ih _ _ h

/-- Helper: every error returned by `parseNegLoop` is `.badIntLit`. -/
theorem parseNegLoop_err_eq (r : Radix) (acc : Int) (digits : Nat)
    (ts : List LitToken) (e : EvalErr)
    (h : parseNegLoop r acc digits ts = .err e) : e = .badIntLit := by
  induction ts generalizing acc digits with
  | nil =>
      unfold parseNegLoop at h
      split at h <;> cases h; rfl
  | cons t rest ih =>
      cases t with
      | sep => exact ih acc digits h
      | digit d =>
          unfold parseNegLoop at h
          split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · exact ih _ _ h

/-- Corollary: If a valid literal's BigInt value overflows `i64`, `parseIntLitSigned`
    rejects it fail-closed with `.err .badIntLit`. -/
theorem parseIntLitSigned_rejects_overflow {r : Radix} {isNeg : Bool} {toks : List LitToken} {v : Int}
    (hbig : bigIntParseLit r isNeg toks = .ok v) (hov : ¬ inI64 v) :
    parseIntLitSigned r isNeg toks = .err .badIntLit := by
  cases h : parseIntLitSigned r isNeg toks with
  | ok w =>
      have ⟨hbig2, hin⟩ := (parseIntLitSigned_ok_iff_bigInt_inI64 r isNeg toks w).1 h
      rw [hbig] at hbig2
      cases hbig2
      exact absurd hin hov
  | err e =>
      unfold parseIntLitSigned at h
      cases isNeg with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [parsePosLoop_err_eq r 0 0 toks e h]
      | true =>
          simp only [↓reduceIte] at h
          rw [parseNegLoop_err_eq r 0 0 toks e h]

/-! ============================================================================
    Part 3: Unary, Binary, Power, Shift, and Bitwise Operator Semantics:
            Checked `i64` vs. Arbitrary-Precision BigInt Exactness and
            Complete Overflow Rejection
    ============================================================================ -/

/-- Unary operators supported in `const_eval.zed`. -/
inductive UnaryOp where
  | neg
  | not
  deriving DecidableEq, Repr

/-- Binary operators supported in `const_eval.zed::eval_const_binop`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | intDiv
  | mod
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | and
  | or
  | pow
  | unsupported
  deriving DecidableEq, Repr

/-- Built-in two-argument bit operations supported in `const_eval.zed::step_const_frame`. -/
inductive BitCallOp where
  | shl
  | shr
  | bitOr
  | bitAnd
  | bitXor
  deriving DecidableEq, Repr

/-- Arbitrary-precision integer exponentiation `a ^ n` for `n : Nat`. -/
def bigPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * bigPow a n

theorem bigPow_zero (a : Int) : bigPow a 0 = 1 := rfl

theorem bigPow_succ (a : Int) (n : Nat) : bigPow a (n + 1) = a * bigPow a n := rfl

theorem bigPow_succ_right (a : Int) (n : Nat) : bigPow a (n + 1) = bigPow a n * a := by
  induction n with
  | zero => simp [bigPow]
  | succ k ih =>
      simp only [bigPow] at ih ⊢
      rw [ih, ← Int.mul_assoc, ih]

theorem bigPow_one_base (n : Nat) : bigPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [bigPow, ih]

theorem bigPow_zero_base_pos {n : Nat} (hn : 0 < n) : bigPow 0 n = 0 := by
  cases n with
  | zero => omega
  | succ k => simp [bigPow]

theorem bigPow_natAbs (a : Int) (n : Nat) :
    (bigPow a n).natAbs = a.natAbs ^ n := by
  induction n with
  | zero => simp [bigPow]
  | succ k ih =>
      simp only [bigPow, Int.natAbs_mul, ih, Nat.pow_succ, Nat.mul_comm]

theorem bigPow_two_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Int.pow_succ]
      omega

theorem bigPow_two_ge_one (n : Nat) : (1 : Int) ≤ (2 : Int) ^ n := by
  have h := bigPow_two_pos n
  omega

/-- Unsigned 64-bit two's-complement projection `a mod 2^64` as `Nat`. -/
def toU64 (a : Int) : Nat :=
  (a % I64_MOD).toNat

/-- Signed 64-bit two's-complement decoding from `u : Nat` (`u < 2^64`). -/
def fromU64 (u : Nat) : Int :=
  if u < 9223372036854775808 then (u : Int) else (u : Int) - I64_MOD

theorem toU64_lt_mod (a : Int) : toU64 a < 18446744073709551616 := by
  unfold toU64 I64_MOD
  have hnn : 0 ≤ a % 18446744073709551616 := Int.emod_nonneg a (by decide)
  have hlt : a % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos a (by decide)
  omega

theorem fromU64_inI64 {u : Nat} (hu : u < 18446744073709551616) : inI64 (fromU64 u) := by
  unfold fromU64 inI64 I64_MIN I64_MAX I64_MOD
  split <;> omega

theorem fromU64_toU64 {a : Int} (ha : inI64 a) : fromU64 (toU64 a) = a := by
  unfold fromU64 toU64 I64_MOD
  unfold inI64 I64_MIN I64_MAX at ha
  by_cases hnn : 0 ≤ a
  · have hmod : a % 18446744073709551616 = a := Int.emod_eq_of_lt hnn (by omega)
    rw [hmod]
    have hlt : a.toNat < 9223372036854775808 := by omega
    simp [hlt]
    omega
  · have hadd : (a + 18446744073709551616) % 18446744073709551616 = a + 18446744073709551616 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hmod : a % 18446744073709551616 = a + 18446744073709551616 := by
      have h1 : (a + 18446744073709551616) % 18446744073709551616 = a % 18446744073709551616 :=
        Int.add_emod_right a 18446744073709551616
      omega
    rw [hmod]
    have hge : ¬ ((a + 18446744073709551616).toNat < 9223372036854775808) := by omega
    simp [hge]
    omega

/-- Bitwise OR on 64-bit two's-complement representation. -/
def bitOrI64 (a b : Int) : Int :=
  fromU64 (toU64 a ||| toU64 b)

/-- Bitwise AND on 64-bit two's-complement representation. -/
def bitAndI64 (a b : Int) : Int :=
  fromU64 (toU64 a &&& toU64 b)

/-- Bitwise XOR on 64-bit two's-complement representation. -/
def bitXorI64 (a b : Int) : Int :=
  fromU64 (toU64 a ^^^ toU64 b)

theorem nat_lor_lt_two_pow_64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x ||| y) < 2 ^ 64 :=
  Nat.bitwise_lt_two_pow hx hy

theorem nat_land_lt_two_pow_64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x &&& y) < 2 ^ 64 :=
  Nat.bitwise_lt_two_pow hx hy

theorem nat_xor_lt_two_pow_64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (x ^^^ y) < 2 ^ 64 :=
  Nat.bitwise_lt_two_pow hx hy

theorem bitOrI64_inI64 (a b : Int) : inI64 (bitOrI64 a b) :=
  fromU64_inI64 (nat_lor_lt_two_pow_64 (toU64_lt_mod a) (toU64_lt_mod b))

theorem bitAndI64_inI64 (a b : Int) : inI64 (bitAndI64 a b) :=
  fromU64_inI64 (nat_land_lt_two_pow_64 (toU64_lt_mod a) (toU64_lt_mod b))

theorem bitXorI64_inI64 (a b : Int) : inI64 (bitXorI64 a b) :=
  fromU64_inI64 (nat_xor_lt_two_pow_64 (toU64_lt_mod a) (toU64_lt_mod b))

theorem bitOrI64_comm (a b : Int) : bitOrI64 a b = bitOrI64 b a := by
  unfold bitOrI64
  rw [Nat.or_comm]

theorem bitAndI64_comm (a b : Int) : bitAndI64 a b = bitAndI64 b a := by
  unfold bitAndI64
  rw [Nat.and_comm]

theorem bitXorI64_comm (a b : Int) : bitXorI64 a b = bitXorI64 b a := by
  unfold bitXorI64
  rw [Nat.xor_comm]

theorem bitXorI64_self (a : Int) : bitXorI64 a a = 0 := by
  unfold bitXorI64
  rw [Nat.xor_self]
  decide

theorem bitAndI64_zero_right (a : Int) : bitAndI64 a 0 = 0 := by
  unfold bitAndI64
  have hz : toU64 0 = 0 := by decide
  rw [hz, Nat.and_zero]
  decide

theorem bitOrI64_zero_right {a : Int} (ha : inI64 a) : bitOrI64 a 0 = a := by
  unfold bitOrI64
  have hz : toU64 0 = 0 := by decide
  rw [hz, Nat.or_zero]
  exact fromU64_toU64 ha

/-- Arbitrary-precision BigInt reference semantics for unary operators. -/
def bigEvalUnary (op : UnaryOp) (v : Int) : EvalRes Int :=
  match op with
  | .neg => .ok (0 - v)
  | .not => .ok (if v == 0 then 1 else 0)

/-- Compile-time checked `i64` semantics for unary operators.
    Mirrors `#ceUnary` in `const_eval.zed` lines 241–250. -/
def evalConstUnary (op : UnaryOp) (v : Int) : EvalRes Int :=
  match op with
  | .neg => checkConstI64 (0 - v)
  | .not => .ok (if v == 0 then 1 else 0)

theorem evalConstUnary_ok_iff (op : UnaryOp) (v r : Int) :
    evalConstUnary op v = .ok r ↔ bigEvalUnary op v = .ok r ∧ inI64 r := by
  cases op with
  | neg =>
      simp only [evalConstUnary, bigEvalUnary, checkConstI64_ok_iff, EvalRes.ok.injEq]
      constructor
      · rintro ⟨hin, rfl⟩; exact ⟨rfl, hin⟩
      · rintro ⟨rfl, hin⟩; exact ⟨hin, rfl⟩
  | not =>
      simp only [evalConstUnary, bigEvalUnary, EvalRes.ok.injEq]
      constructor
      · rintro rfl
        refine ⟨rfl, ?_⟩
        by_cases h0 : (v == 0) = true
        · simp [h0]; exact inI64_one
        · simp [h0]; exact inI64_zero
      · rintro ⟨rfl, _⟩; rfl

theorem evalConstUnary_rejects_overflow (op : UnaryOp) {v r : Int}
    (hbig : bigEvalUnary op v = .ok r) (hov : ¬ inI64 r) :
    evalConstUnary op v = .err .overflow := by
  cases op with
  | neg =>
      simp only [bigEvalUnary, EvalRes.ok.injEq] at hbig
      subst hbig
      exact checkConstI64_of_not_inI64 hov
  | not =>
      simp only [bigEvalUnary, EvalRes.ok.injEq] at hbig
      subst hbig
      exfalso
      apply hov
      by_cases h0 : (v == 0) = true
      · simp [h0]; exact inI64_one
      · simp [h0]; exact inI64_zero

/-- Pre-multiply overflow-checked iterative exponentiation loop.
    Mirrors `const_eval.zed` lines 146–156 with symmetric magnitude bound
    `acc.natAbs > I64_MAX.natAbs / a.natAbs` so negative intermediates
    cannot bypass the pre-multiply guard. -/
def evalPowLoop (a acc : Int) : Nat → EvalRes Int
  | 0 => checkConstI64 acc
  | k + 1 =>
      if a ≠ 0 && decide (acc.natAbs > I64_MAX.natAbs / a.natAbs) then
        .err .overflow
      else
        evalPowLoop a (acc * a) k

/-- Un-abs'd power loop guard mirroring raw `acc > I64_MAX div |a|` without
    taking `|acc|` (retained for constructive negative control in Part 6). -/
def evalPowLoopUnabs (a acc : Int) : Nat → EvalRes Int
  | 0 => checkConstI64 acc
  | k + 1 =>
      let absA := if a < 0 then 0 - a else a
      if a ≠ 0 && decide (acc > I64_MAX / absA) then
        .err .overflow
      else
        evalPowLoopUnabs a (acc * a) k

/-- Helper: natural multiplication bound `x ≤ M / y ↔ x * y ≤ M` for `0 < y`. -/
theorem nat_le_div_iff_mul_le {x y M : Nat} (hy : 0 < y) :
    x ≤ M / y ↔ x * y ≤ M := by
  constructor
  · intro h
    have h1 : x * y ≤ (M / y) * y := Nat.mul_le_mul_right y h
    have h2 : (M / y) * y ≤ M := by
      have hdm := Nat.div_add_mod M y
      have hmul : y * (M / y) = (M / y) * y := Nat.mul_comm y (M / y)
      omega
    omega
  · intro h
    exact (Nat.le_div_iff_mul_le hy).2 h

/-- Exactness invariant for `evalPowLoop`:
    Whenever `evalPowLoop a acc rem = .ok v`, `inI64 v` AND `v = acc * bigPow a rem`,
    and every intermediate step stays strictly inside `[-I64_MAX, I64_MAX]`. -/
theorem evalPowLoop_ok_implies_bigPow (a : Int) (rem : Nat) :
    ∀ (acc v : Int), evalPowLoop a acc rem = .ok v →
      inI64 v ∧ v = acc * bigPow a rem := by
  induction rem with
  | zero =>
      intro acc v h
      simp only [evalPowLoop, checkConstI64_ok_iff] at h
      rcases h with ⟨hin, rfl⟩
      exact ⟨hin, by simp [bigPow]⟩
  | succ k ih =>
      intro acc v h
      simp only [evalPowLoop] at h
      split at h
      · cases h
      · have ⟨hin, heq⟩ := ih (acc * a) v h
        refine ⟨hin, ?_⟩
        rw [heq, bigPow_succ, Int.mul_assoc]

/-- Helper: every error returned by `evalPowLoop` is `.overflow`. -/
theorem evalPowLoop_err_eq (a : Int) (rem : Nat) :
    ∀ (acc : Int) (e : EvalErr), evalPowLoop a acc rem = .err e → e = .overflow := by
  induction rem with
  | zero =>
      intro acc e h
      simp only [evalPowLoop, checkConstI64_err_iff] at h
      exact h.2
  | succ k ih =>
      intro acc e h
      simp only [evalPowLoop] at h
      split at h
      · cases h; rfl
      · exact ih (acc * a) e h

/-- Overflow rejection completeness for `evalPowLoop`:
    If `¬ inI64 (acc * bigPow a rem)`, then `evalPowLoop a acc rem = .err .overflow`. -/
theorem evalPowLoop_rejects_overflow (a acc : Int) (rem : Nat)
    (hov : ¬ inI64 (acc * bigPow a rem)) :
    evalPowLoop a acc rem = .err .overflow := by
  cases h : evalPowLoop a acc rem with
  | ok v =>
      have ⟨hin, heq⟩ := evalPowLoop_ok_implies_bigPow a rem acc v h
      rw [← heq] at hov
      exact absurd hin hov
  | err e =>
      rw [evalPowLoop_err_eq a rem acc e h]

/-- Full acceptance characterization for `evalPowLoop` on `[-I64_MAX, I64_MAX]`:
    If `|acc * a^rem| ≤ I64_MAX` and `|acc| ≤ I64_MAX` (with `a ≠ 0` or `rem = 0`),
    then `evalPowLoop a acc rem = .ok (acc * bigPow a rem)`. -/
theorem evalPowLoop_ok_of_abs_le_max (a : Int) (rem : Nat) :
    ∀ (acc : Int),
      acc.natAbs ≤ I64_MAX.natAbs →
      (acc * bigPow a rem).natAbs ≤ I64_MAX.natAbs →
      evalPowLoop a acc rem = .ok (acc * bigPow a rem) := by
  induction rem with
  | zero =>
      intro acc hacc _
      simp only [evalPowLoop, bigPow, Int.mul_one]
      apply checkConstI64_of_inI64
      unfold I64_MAX at hacc
      unfold inI64 I64_MIN I64_MAX
      omega
  | succ k ih =>
      intro acc hacc hfin
      simp only [evalPowLoop]
      by_cases ha0 : a = 0
      · subst ha0
        have hcond : (decide ((0 : Int) ≠ 0) &&
            decide (acc.natAbs > I64_MAX.natAbs / (0 : Int).natAbs)) = false := by
          simp
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h0 : acc * 0 = 0 := Int.mul_zero acc
        have hpow : acc * bigPow 0 (k + 1) = (acc * 0) * bigPow 0 k := by
          simp [bigPow]
        rw [hpow]
        exact ih (acc * 0) (by rw [h0]; decide) (by rw [← hpow]; exact hfin)
      · have hapos : 0 < a.natAbs := Int.natAbs_pos.2 ha0
        have hpow_ge1 : 1 ≤ (bigPow a k).natAbs := by
          rw [bigPow_natAbs]
          exact Nat.one_le_pow k a.natAbs hapos
        have hstep_le : (acc * a).natAbs ≤ I64_MAX.natAbs := by
          have h1 : (acc * bigPow a (k + 1)).natAbs = (acc * a).natAbs * (bigPow a k).natAbs := by
            rw [bigPow_succ, ← Int.mul_assoc, Int.natAbs_mul]
          have h2 : (acc * a).natAbs * 1 ≤ (acc * a).natAbs * (bigPow a k).natAbs :=
            Nat.mul_le_mul_left _ hpow_ge1
          omega
        have hmul_le : acc.natAbs * a.natAbs ≤ I64_MAX.natAbs := by
          rw [← Int.natAbs_mul]; exact hstep_le
        have hle_div : acc.natAbs ≤ I64_MAX.natAbs / a.natAbs :=
          (nat_le_div_iff_mul_le hapos).2 hmul_le
        have hnotgt : ¬ (acc.natAbs > I64_MAX.natAbs / a.natAbs) := by omega
        simp only [ne_eq, ha0, not_false_eq_true, decide_true, hnotgt, decide_false,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hpow : acc * bigPow a (k + 1) = (acc * a) * bigPow a k := by
          rw [bigPow_succ, Int.mul_assoc]
        rw [hpow]
        exact ih (acc * a) hstep_le (by rw [← hpow]; exact hfin)

/-- Arbitrary-precision BigInt reference semantics for binary operators.
    Traps only on mathematically undefined operations (`divByZero`,
    `nonPositiveMod`, negative exponent, or `unsupportedOp`). -/
def bigEvalBinop (op : BinOp) (a b : Int) : EvalRes Int :=
  match op with
  | .add => .ok (a + b)
  | .sub => .ok (a - b)
  | .mul => .ok (a * b)
  | .div => if b == 0 then .err .divByZero else .ok (a / b)
  | .intDiv => if b == 0 then .err .divByZero else .ok (a / b)
  | .mod => if b ≤ 0 then .err .nonPositiveMod else .ok (a % b)
  | .eq => .ok (if a == b then 1 else 0)
  | .ne => .ok (if a != b then 1 else 0)
  | .lt => .ok (if a < b then 1 else 0)
  | .le => .ok (if a ≤ b then 1 else 0)
  | .gt => .ok (if a > b then 1 else 0)
  | .ge => .ok (if a ≥ b then 1 else 0)
  | .and => .ok (if a != 0 && b != 0 then 1 else 0)
  | .or => .ok (if a != 0 || b != 0 then 1 else 0)
  | .pow => if b < 0 then .err .overflow else .ok (bigPow a b.toNat)
  | .unsupported => .err .unsupportedOp

/-- Compile-time checked `i64` binary operator evaluator.
    Mirrors `eval_const_binop` in `zed/selfhost/stage1_driver/const_eval.zed`. -/
def evalConstBinop (op : BinOp) (a b : Int) : EvalRes Int :=
  match op with
  | .add => checkConstI64 (a + b)
  | .sub => checkConstI64 (a - b)
  | .mul => checkConstI64 (a * b)
  | .div => if b == 0 then .err .divByZero else checkConstI64 (a / b)
  | .intDiv => if b == 0 then .err .divByZero else checkConstI64 (a / b)
  | .mod => if b ≤ 0 then .err .nonPositiveMod else .ok (a % b)
  | .eq => .ok (if a == b then 1 else 0)
  | .ne => .ok (if a != b then 1 else 0)
  | .lt => .ok (if a < b then 1 else 0)
  | .le => .ok (if a ≤ b then 1 else 0)
  | .gt => .ok (if a > b then 1 else 0)
  | .ge => .ok (if a ≥ b then 1 else 0)
  | .and => .ok (if a != 0 && b != 0 then 1 else 0)
  | .or => .ok (if a != 0 || b != 0 then 1 else 0)
  | .pow =>
      if b < 0 || b > 62 then .err .overflow
      else evalPowLoop a 1 b.toNat
  | .unsupported => .err .unsupportedOp

/-- Proof that `a % b` is ALWAYS in `inI64` whenever `inI64 b` and `b > 0`,
    justifying the omission of an overflow guard on `#mod` in `const_eval.zed`! -/
theorem inI64_emod_of_pos_inI64 (a : Int) {b : Int} (hb : inI64 b) (hpos : 0 < b) :
    inI64 (a % b) := by
  unfold inI64 I64_MIN I64_MAX at hb ⊢
  have hnn : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hlt : a % b < b := Int.emod_lt_of_pos a hpos
  omega

/-- Constructive helper: for `d ≥ 1` and `L ≤ 0`, `L ≤ L / d`. -/
theorem ediv_ge_of_nonpos {L d : Int} (hL : L ≤ 0) (hd : 1 ≤ d) : L ≤ L / d := by
  have hdm : d * (L / d) + L % d = L := Int.mul_ediv_add_emod L d
  have hrem_lt : L % d < d := Int.emod_lt_of_pos L (by omega)
  by_cases hge : L ≤ L / d
  · exact hge
  · have hq : L / d ≤ L - 1 := by omega
    have hmul : d * (L / d) ≤ d * (L - 1) := Int.mul_le_mul_of_nonneg_left hq (by omega)
    have hdist : d * (L - 1) = d * L - d := by rw [Int.mul_sub, Int.mul_one]
    rw [hdist] at hmul
    have hmul2 : d * L ≤ L := by simpa [Int.one_mul] using Int.mul_le_mul_of_nonpos_right hd hL
    omega

/-- Constructive helper: for `d ≥ 1` and `U ≥ 0`, `U / d ≤ U`. -/
theorem ediv_le_of_nonneg {U d : Int} (hU : 0 ≤ U) (hd : 1 ≤ d) : U / d ≤ U := by
  have hdm : d * (U / d) + U % d = U := Int.mul_ediv_add_emod U d
  have hrem : 0 ≤ U % d := Int.emod_nonneg U (by omega)
  by_cases hle : U / d ≤ U
  · exact hle
  · have hq : U + 1 ≤ U / d := by omega
    have hmul1 : 1 * (U + 1) ≤ d * (U + 1) := Int.mul_le_mul_of_nonneg_right hd (by omega)
    have hmul2 : d * (U + 1) ≤ d * (U / d) := Int.mul_le_mul_of_nonneg_left hq (by omega)
    omega

/-- Constructive helper: for `d ≥ 2`, `-2^62 ≤ I64_MIN / d` and `I64_MAX / d ≤ 2^62 - 1`. -/
theorem ediv_i64_bounds_ge2 {d : Int} (hd : 2 ≤ d) :
    -4611686018427387904 ≤ I64_MIN / d ∧ I64_MAX / d ≤ 4611686018427387903 := by
  unfold I64_MIN I64_MAX
  constructor
  · have hdm : d * ((-9223372036854775808 : Int) / d) + (-9223372036854775808 : Int) % d =
        -9223372036854775808 := Int.mul_ediv_add_emod _ d
    have hrem_lt : (-9223372036854775808 : Int) % d < d := Int.emod_lt_of_pos _ (by omega)
    by_cases hge : -4611686018427387904 ≤ (-9223372036854775808 : Int) / d
    · exact hge
    · have hq : (-9223372036854775808 : Int) / d ≤ -4611686018427387905 := by omega
      have hmul1 : d * ((-9223372036854775808 : Int) / d) ≤ d * (-4611686018427387905) :=
        Int.mul_le_mul_of_nonneg_left hq (by omega)
      have hmul2 : d * (-4611686018427387905) ≤ 2 * (-4611686018427387905) :=
        Int.mul_le_mul_of_nonpos_right hd (by omega)
      omega
  · have hdm : d * ((9223372036854775807 : Int) / d) + (9223372036854775807 : Int) % d =
        9223372036854775807 := Int.mul_ediv_add_emod _ d
    have hrem : 0 ≤ (9223372036854775807 : Int) % d := Int.emod_nonneg _ (by omega)
    by_cases hle : (9223372036854775807 : Int) / d ≤ 4611686018427387903
    · exact hle
    · have hq : 4611686018427387904 ≤ (9223372036854775807 : Int) / d := by omega
      have hmul1 : 2 * 4611686018427387904 ≤ d * 4611686018427387904 :=
        Int.mul_le_mul_of_nonneg_right hd (by omega)
      have hmul2 : d * 4611686018427387904 ≤ d * ((9223372036854775807 : Int) / d) :=
        Int.mul_le_mul_of_nonneg_left hq (by omega)
      omega

/-- Exact division overflow characterization:
    For `inI64 a`, `inI64 b`, `b ≠ 0`:
    `a / b` overflows `i64` if and only if `a = I64_MIN ∧ b = -1`! -/
theorem inI64_ediv_iff {a b : Int} (ha : inI64 a) (hb : inI64 b) (hb0 : b ≠ 0) :
    inI64 (a / b) ↔ ¬ (a = I64_MIN ∧ b = -1) := by
  unfold inI64 I64_MIN I64_MAX at ha hb ⊢
  constructor
  · rintro ⟨_, hhi⟩ ⟨rfl, rfl⟩
    have : (-9223372036854775808 : Int) / (-1 : Int) = 9223372036854775808 := by decide
    omega
  · intro hne
    by_cases hbp : 0 < b
    · have h1 : (-9223372036854775808 : Int) / b ≤ a / b := Int.ediv_le_ediv hbp ha.1
      have h2 : a / b ≤ 9223372036854775807 / b := Int.ediv_le_ediv hbp ha.2
      have hlo := ediv_ge_of_nonpos (L := -9223372036854775808) (by omega) (by omega : 1 ≤ b)
      have hhi := ediv_le_of_nonneg (U := 9223372036854775807) (by omega) (by omega : 1 ≤ b)
      omega
    · have hbn : b < 0 := by omega
      by_cases hbm1 : b = -1
      · subst hbm1
        rw [Int.ediv_neg, Int.ediv_one]
        omega
      · have hnb : 2 ≤ -b := by omega
        rw [show b = -(-b) by omega, Int.ediv_neg]
        have hnbp : 0 < -b := by omega
        have h1 : (-9223372036854775808 : Int) / (-b) ≤ a / (-b) := Int.ediv_le_ediv hnbp ha.1
        have h2 : a / (-b) ≤ 9223372036854775807 / (-b) := Int.ediv_le_ediv hnbp ha.2
        have ⟨hlo, hhi⟩ := ediv_i64_bounds_ge2 hnb
        unfold I64_MIN at hlo; unfold I64_MAX at hhi
        omega

/-- Helper: `if p then 1 else 0` is always in `inI64` for any decidable proposition. -/
theorem inI64_ite_bool (p : Prop) [Decidable p] : inI64 (if p then 1 else 0) := by
  by_cases hp : p
  · simp [hp]; exact inI64_one
  · simp [hp]; exact inI64_zero

/-- Flagship Binary Operator Exactness Theorem:
    Whenever `evalConstBinop op a b = .ok r` (with `inI64 b`),
    `inI64 r` holds AND `bigEvalBinop op a b = .ok r`! -/
theorem evalConstBinop_ok_implies_bigEval (op : BinOp) {a b r : Int}
    (hb : inI64 b) (h : evalConstBinop op a b = .ok r) :
    inI64 r ∧ bigEvalBinop op a b = .ok r := by
  cases op <;> simp only [evalConstBinop, bigEvalBinop] at h ⊢
  · rw [checkConstI64_ok_iff] at h; rcases h with ⟨hin, rfl⟩; exact ⟨hin, rfl⟩
  · rw [checkConstI64_ok_iff] at h; rcases h with ⟨hin, rfl⟩; exact ⟨hin, rfl⟩
  · rw [checkConstI64_ok_iff] at h; rcases h with ⟨hin, rfl⟩; exact ⟨hin, rfl⟩
  · split at h
    · cases h
    · rename_i hne
      rw [checkConstI64_ok_iff] at h; rcases h with ⟨hin, rfl⟩
      simp [hne, hin]
  · split at h
    · cases h
    · rename_i hne
      rw [checkConstI64_ok_iff] at h; rcases h with ⟨hin, rfl⟩
      simp [hne, hin]
  · split at h
    · cases h
    · rename_i hgt
      cases h
      simp only [hgt, ↓reduceIte, and_true]
      exact inI64_emod_of_pos_inI64 a hb (by omega)
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · cases h; exact ⟨inI64_ite_bool _, rfl⟩
  · split at h
    · cases h
    · rename_i hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
      have ⟨hin, heq⟩ := evalPowLoop_ok_implies_bigPow a b.toNat 1 r h
      simp only [Int.one_mul] at heq
      have hge0 : ¬ (b < 0) := by omega
      rw [← heq]; simp [hge0, hin]
  · cases h

/-- Flagship Binary Operator Overflow Rejection Theorem:
    Whenever arbitrary-precision `bigEvalBinop op a b = .ok r` escapes `i64`
    (`¬ inI64 r`), `evalConstBinop op a b` fails closed with `.err .overflow`! -/
theorem evalConstBinop_rejects_overflow (op : BinOp) {a b r : Int}
    (hb : inI64 b) (hbig : bigEvalBinop op a b = .ok r) (hov : ¬ inI64 r) :
    evalConstBinop op a b = .err .overflow := by
  cases op <;> simp only [evalConstBinop, bigEvalBinop] at hbig ⊢
  · cases hbig; exact checkConstI64_of_not_inI64 hov
  · cases hbig; exact checkConstI64_of_not_inI64 hov
  · cases hbig; exact checkConstI64_of_not_inI64 hov
  · split at hbig
    · cases hbig
    · rename_i hne; cases hbig
      simp only [hne]
      exact checkConstI64_of_not_inI64 hov
  · split at hbig
    · cases hbig
    · rename_i hne; cases hbig
      simp only [hne]
      exact checkConstI64_of_not_inI64 hov
  · split at hbig
    · cases hbig
    · rename_i hgt; cases hbig
      exact absurd (inI64_emod_of_pos_inI64 a hb (by omega)) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · cases hbig; exact absurd (inI64_ite_bool _) hov
  · split at hbig
    · cases hbig
    · rename_i hge0; cases hbig
      split
      · rfl
      · apply evalPowLoop_rejects_overflow
        simpa [Int.one_mul] using hov
  · cases hbig

/-- Complete Biconditional for Non-Pow Binary Operators:
    For every `op ≠ .pow`, `evalConstBinop op a b = .ok r ↔ bigEvalBinop op a b = .ok r ∧ inI64 r`! -/
theorem evalConstBinop_nonpow_ok_iff {op : BinOp} (hnp : op ≠ .pow) {a b r : Int}
    (hb : inI64 b) :
    evalConstBinop op a b = .ok r ↔ bigEvalBinop op a b = .ok r ∧ inI64 r := by
  constructor
  · intro h
    have ⟨hin, hbig⟩ := evalConstBinop_ok_implies_bigEval op hb h
    exact ⟨hbig, hin⟩
  · rintro ⟨hbig, hin⟩
    cases op
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; subst hbig; exact checkConstI64_of_inI64 hin
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; subst hbig; exact checkConstI64_of_inI64 hin
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; subst hbig; exact checkConstI64_of_inI64 hin
    · simp only [evalConstBinop, bigEvalBinop] at hbig ⊢
      split at hbig
      · cases hbig
      · rename_i hne; cases hbig; simp [hne, checkConstI64_of_inI64 hin]
    · simp only [evalConstBinop, bigEvalBinop] at hbig ⊢
      split at hbig
      · cases hbig
      · rename_i hne; cases hbig; simp [hne, checkConstI64_of_inI64 hin]
    · simp only [evalConstBinop, bigEvalBinop] at hbig ⊢
      split at hbig
      · cases hbig
      · rename_i hgt; cases hbig; simp [hgt]
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · simp [evalConstBinop, bigEvalBinop] at hbig ⊢; exact hbig
    · exact absurd rfl hnp
    · simp [bigEvalBinop] at hbig

/-- Arbitrary-precision BigInt reference semantics for built-in bit/shift calls:
    - `shl(a, b)` for `0 ≤ b < 64`: exact mathematical `a * 2^b`
    - `shr(a, b)` for `0 ≤ b < 64`: exact arithmetic floor right shift `a / 2^b`
    - `bitOr`/`bitAnd`/`bitXor`: exact 64-bit two's-complement bitwise ops. -/
def bigEvalBitCall (op : BitCallOp) (a b : Int) : EvalRes Int :=
  match op with
  | .shl =>
      if b < 0 || b ≥ I64_SHIFT_BITS then .err .shiftOutOfRange
      else .ok (a * (2 : Int) ^ b.toNat)
  | .shr =>
      if b < 0 || b ≥ I64_SHIFT_BITS then .err .shiftOutOfRange
      else .ok (a / (2 : Int) ^ b.toNat)
  | .bitOr => .ok (bitOrI64 a b)
  | .bitAnd => .ok (bitAndI64 a b)
  | .bitXor => .ok (bitXorI64 a b)

/-- Compile-time checked `i64` evaluator for built-in bit/shift calls.
    Mirrors `#ceCall` in `const_eval.zed` lines 261–280. -/
def evalConstBitCall (op : BitCallOp) (a b : Int) : EvalRes Int :=
  match op with
  | .shl =>
      if b < 0 || b ≥ I64_SHIFT_BITS then .err .shiftOutOfRange
      else checkConstI64 (a * (2 : Int) ^ b.toNat)
  | .shr =>
      if b < 0 || b ≥ I64_SHIFT_BITS then .err .shiftOutOfRange
      else checkConstI64 (a / (2 : Int) ^ b.toNat)
  | .bitOr => checkConstI64 (bitOrI64 a b)
  | .bitAnd => checkConstI64 (bitAndI64 a b)
  | .bitXor => checkConstI64 (bitXorI64 a b)

/-- Proof that arithmetic floor right shift `a / 2^n` of an `i64` value NEVER overflows `i64`! -/
theorem inI64_shr_of_inI64 {a : Int} (ha : inI64 a) (n : Nat) :
    inI64 (a / (2 : Int) ^ n) := by
  have hd_pos : (0 : Int) < (2 : Int) ^ n := bigPow_two_pos n
  have hd_ge1 : (1 : Int) ≤ (2 : Int) ^ n := bigPow_two_ge_one n
  have h1 : I64_MIN / (2 : Int) ^ n ≤ a / (2 : Int) ^ n := Int.ediv_le_ediv hd_pos ha.1
  have h2 : a / (2 : Int) ^ n ≤ I64_MAX / (2 : Int) ^ n := Int.ediv_le_ediv hd_pos ha.2
  have hlo := ediv_ge_of_nonpos (L := I64_MIN) (by unfold I64_MIN; omega) hd_ge1
  have hhi := ediv_le_of_nonneg (U := I64_MAX) (by unfold I64_MAX; omega) hd_ge1
  unfold inI64
  omega

/-- Flagship Bit/Shift Operator Biconditional:
    `evalConstBitCall op a b = .ok r ↔ bigEvalBitCall op a b = .ok r ∧ inI64 r`! -/
theorem evalConstBitCall_ok_iff (op : BitCallOp) (a b r : Int) :
    evalConstBitCall op a b = .ok r ↔ bigEvalBitCall op a b = .ok r ∧ inI64 r := by
  cases op <;> simp only [evalConstBitCall, bigEvalBitCall]
  · split
    · simp
    · rw [checkConstI64_ok_iff]; constructor
      · rintro ⟨hin, rfl⟩; exact ⟨rfl, hin⟩
      · rintro ⟨h, hin⟩; cases h; exact ⟨hin, rfl⟩
  · split
    · simp
    · rw [checkConstI64_ok_iff]; constructor
      · rintro ⟨hin, rfl⟩; exact ⟨rfl, hin⟩
      · rintro ⟨h, hin⟩; cases h; exact ⟨hin, rfl⟩
  · rw [checkConstI64_ok_iff]; constructor
    · rintro ⟨hin, rfl⟩; exact ⟨rfl, hin⟩
    · rintro ⟨h, hin⟩; cases h; exact ⟨hin, rfl⟩
  · rw [checkConstI64_ok_iff]; constructor
    · rintro ⟨hin, rfl⟩; exact ⟨rfl, hin⟩
    · rintro ⟨h, hin⟩; cases h; exact ⟨hin, rfl⟩
  · rw [checkConstI64_ok_iff]; constructor
    · rintro ⟨hin, rfl⟩; exact ⟨rfl, hin⟩
    · rintro ⟨h, hin⟩; cases h; exact ⟨hin, rfl⟩

/-- Flagship Bit/Shift Overflow Rejection Theorem:
    If `bigEvalBitCall op a b = .ok r` and `¬ inI64 r` (e.g., `shl(1, 63) = 2^63`),
    `evalConstBitCall op a b` fails closed with `.err .overflow`! -/
theorem evalConstBitCall_rejects_overflow (op : BitCallOp) {a b r : Int}
    (hbig : bigEvalBitCall op a b = .ok r) (hov : ¬ inI64 r) :
    evalConstBitCall op a b = .err .overflow := by
  cases op <;> simp only [evalConstBitCall, bigEvalBitCall] at hbig ⊢
  · split at hbig
    · cases hbig
    · rename_i hok; cases hbig; simp [hok, checkConstI64_of_not_inI64 hov]
  · split at hbig
    · cases hbig
    · rename_i hok; cases hbig; simp [hok, checkConstI64_of_not_inI64 hov]
  · cases hbig; exact checkConstI64_of_not_inI64 hov
  · cases hbig; exact checkConstI64_of_not_inI64 hov
  · cases hbig; exact checkConstI64_of_not_inI64 hov

/-! ============================================================================
    Part 4: AST Constant Expressions, Recursive BigInt Semantics, Fused
            Negative-Literal Handling, and Lockstep Simulation of the
            `O(1)`-Stack Iterative Worklist Machine (`ConstMach`)
    ============================================================================ -/

/-- Constant identifier in the compile-time symbol table. -/
abbrev ConstId := Nat

/-- Compile-time constant environment mapping bound constant IDs to their folded
    integer values (previously validated by `eval_const_expr`). -/
abbrev ConstEnv := ConstId → Option Int

/-- Well-formedness invariant on a constant environment: every previously folded
    constant binding lies within signed 64-bit bounds `[-2^63, 2^63 - 1]`. -/
def EnvInI64 (env : ConstEnv) : Prop :=
  ∀ id v, env id = some v → inI64 v

/-- Empty constant environment. -/
def emptyConstEnv : ConstEnv := fun _ => none

/-- Extend a constant environment with a new folded binding. -/
def extendConstEnv (env : ConstEnv) (id : ConstId) (v : Int) : ConstEnv :=
  fun k => if k == id then some v else env k

theorem emptyConstEnv_inI64 : EnvInI64 emptyConstEnv := by
  intro id v h
  cases h

theorem extendConstEnv_inI64 {env : ConstEnv} {id : ConstId} {v : Int}
    (henv : EnvInI64 env) (hv : inI64 v) :
    EnvInI64 (extendConstEnv env id v) := by
  intro k w h
  unfold extendConstEnv at h
  split at h
  · cases h; exact hv
  · exact henv k w h

/-- Top-level constant expression AST mirroring `step_ce_eval` in
    `zed/selfhost/stage1_driver/const_eval.zed`. -/
inductive ConstExpr where
  | intLit (r : Radix) (toks : List LitToken)
  | boolLit (b : Bool)
  | var (id : ConstId)
  | unary (op : UnaryOp) (operand : ConstExpr)
  | binary (op : BinOp) (lhs rhs : ConstExpr)
  | bitCall (op : BitCallOp) (lhs rhs : ConstExpr)
  | missing
  | unsupported
  deriving DecidableEq, Repr

/-- Key literal-negation equivalence: parsing with `isNeg = true` in BigInt
    semantics equals parsing with `isNeg = false` followed by `0 - v`. -/
theorem bigIntParseLit_neg_eq (r : Radix) (toks : List LitToken) :
    bigIntParseLit r true toks =
      match bigIntParseLit r false toks with
      | .err e => .err e
      | .ok v => bigEvalUnary .neg v := by
  unfold bigIntParseLit bigEvalUnary
  dsimp only
  by_cases hemp : (stripSeps toks).isEmpty = true
  · simp [hemp]
  · simp only [hemp, ↓reduceIte]
    cases bigIntDigitsAux r 0 (stripSeps toks) with
    | none => rfl
    | some mag =>
        simp only [↓reduceIte, Bool.false_eq_true, Int.zero_sub]

/-- Recursive arbitrary-precision BigInt reference semantics for `ConstExpr`. -/
def bigEvalExpr (env : ConstEnv) : ConstExpr → EvalRes Int
  | .intLit r toks => bigIntParseLit r false toks
  | .boolLit b => .ok (if b then 1 else 0)
  | .var id =>
      match env id with
      | some v => .ok v
      | none => .err .unresolvedConst
  | .unary op e =>
      match bigEvalExpr env e with
      | .err err => .err err
      | .ok v => bigEvalUnary op v
  | .binary op lhs rhs =>
      match bigEvalExpr env lhs with
      | .err err => .err err
      | .ok lv =>
          match bigEvalExpr env rhs with
          | .err err => .err err
          | .ok rv => bigEvalBinop op lv rv
  | .bitCall op lhs rhs =>
      match bigEvalExpr env lhs with
      | .err err => .err err
      | .ok lv =>
          match bigEvalExpr env rhs with
          | .err err => .err err
          | .ok rv => bigEvalBitCall op lv rv
  | .missing => .err .missingExpr
  | .unsupported => .err .unsupportedOp

/-- Recursive checked-`i64` specification evaluator for `ConstExpr`, including
    the fused negative-literal path `#unary(#neg, #intLit r toks)` from
    `const_eval.zed` lines 183–187 so `-9223372036854775808` evaluates cleanly. -/
def specEvalExpr (env : ConstEnv) : ConstExpr → EvalRes Int
  | .intLit r toks => parseIntLitSigned r false toks
  | .boolLit b => .ok (if b then 1 else 0)
  | .var id =>
      match env id with
      | some v => .ok v
      | none => .err .unresolvedConst
  | .unary .neg (.intLit r toks) => parseIntLitSigned r true toks
  | .unary op e =>
      match specEvalExpr env e with
      | .err err => .err err
      | .ok v => evalConstUnary op v
  | .binary op lhs rhs =>
      match specEvalExpr env lhs with
      | .err err => .err err
      | .ok lv =>
          match specEvalExpr env rhs with
          | .err err => .err err
          | .ok rv => evalConstBinop op lv rv
  | .bitCall op lhs rhs =>
      match specEvalExpr env lhs with
      | .err err => .err err
      | .ok lv =>
          match specEvalExpr env rhs with
          | .err err => .err err
          | .ok rv => evalConstBitCall op lv rv
  | .missing => .err .missingExpr
  | .unsupported => .err .unsupportedOp

/-- Soundness of `specEvalExpr` with respect to BigInt semantics:
    Whenever `EnvInI64 env` and `specEvalExpr env e = .ok v`,
    `inI64 v` holds AND `bigEvalExpr env e = .ok v`! -/
theorem specEvalExpr_sound_bigInt {env : ConstEnv} (henv : EnvInI64 env) :
    ∀ (e : ConstExpr) (v : Int),
      specEvalExpr env e = .ok v → inI64 v ∧ bigEvalExpr env e = .ok v := by
  intro e
  induction e with
  | intLit r toks =>
      intro v h
      simp only [specEvalExpr] at h
      have ⟨hbig, hin⟩ := (parseIntLitSigned_ok_iff_bigInt_inI64 r false toks v).1 h
      exact ⟨hin, hbig⟩
  | boolLit b =>
      intro v h
      simp only [specEvalExpr, EvalRes.ok.injEq] at h
      subst h
      exact ⟨inI64_bool_int b, rfl⟩
  | var id =>
      intro v h
      simp only [specEvalExpr] at h
      cases hget : env id with
      | none => simp [hget] at h
      | some w =>
          simp only [hget, EvalRes.ok.injEq] at h
          subst h
          exact ⟨henv id w hget, by simp [bigEvalExpr, hget]⟩
  | unary op inner ih =>
      intro v h
      by_cases hnf : op = .neg ∧ ∃ r toks, inner = .intLit r toks
      · rcases hnf with ⟨rfl, r, toks, rfl⟩
        simp only [specEvalExpr] at h
        have ⟨hbig, hin⟩ := (parseIntLitSigned_ok_iff_bigInt_inI64 r true toks v).1 h
        refine ⟨hin, ?_⟩
        simp only [bigEvalExpr]
        rw [← bigIntParseLit_neg_eq]
        exact hbig
      · have hspec : specEvalExpr env (.unary op inner) =
            match specEvalExpr env inner with
            | .err err => .err err
            | .ok u => evalConstUnary op u := by
          cases op with
          | neg =>
              cases inner with
              | intLit r toks => exact absurd ⟨rfl, r, toks, rfl⟩ hnf
              | boolLit _ | var _ | unary _ _ | binary _ _ _ | bitCall _ _ _ | missing | unsupported => rfl
          | not => rfl
        rw [hspec] at h
        cases hs : specEvalExpr env inner with
        | err e => simp [hs] at h
        | ok u =>
            simp only [hs] at h
            have ⟨_, hbu⟩ := ih u hs
            have ⟨hbu', hin⟩ := (evalConstUnary_ok_iff op u v).1 h
            refine ⟨hin, ?_⟩
            unfold bigEvalExpr
            rw [hbu]
            exact hbu'
  | binary op lhs rhs ihl ihr =>
      intro v h
      simp only [specEvalExpr] at h
      cases hl : specEvalExpr env lhs with
      | err e => simp [hl] at h
      | ok lv =>
          simp only [hl] at h
          cases hr : specEvalExpr env rhs with
          | err e => simp [hr] at h
          | ok rv =>
              simp only [hr] at h
              have ⟨_, hbl⟩ := ihl lv hl
              have ⟨hinr, hbr⟩ := ihr rv hr
              have ⟨hin, hbo⟩ := evalConstBinop_ok_implies_bigEval op hinr h
              exact ⟨hin, by simp [bigEvalExpr, hbl, hbr, hbo]⟩
  | bitCall op lhs rhs ihl ihr =>
      intro v h
      simp only [specEvalExpr] at h
      cases hl : specEvalExpr env lhs with
      | err e => simp [hl] at h
      | ok lv =>
          simp only [hl] at h
          cases hr : specEvalExpr env rhs with
          | err e => simp [hr] at h
          | ok rv =>
              simp only [hr] at h
              have ⟨_, hbl⟩ := ihl lv hl
              have ⟨_, hbr⟩ := ihr rv hr
              have ⟨hbo, hin⟩ := (evalConstBitCall_ok_iff op lv rv v).1 h
              exact ⟨hin, by simp [bigEvalExpr, hbl, hbr, hbo]⟩
  | missing =>
      intro v h; simp [specEvalExpr] at h
  | unsupported =>
      intro v h; simp [specEvalExpr] at h

/-- Overflow rejection completeness for `specEvalExpr`:
    Whenever `EnvInI64 env` and arbitrary-precision `bigEvalExpr env e = .ok v`
    with `¬ inI64 v`, `specEvalExpr env e` NEVER returns `.ok _` — it fails
    closed with an error (specifically `.overflow` or `.badIntLit`)! -/
theorem specEvalExpr_err_of_bigInt_overflow {env : ConstEnv} (henv : EnvInI64 env)
    {e : ConstExpr} {v : Int}
    (hbig : bigEvalExpr env e = .ok v) (hov : ¬ inI64 v) :
    ∃ err, specEvalExpr env e = .err err := by
  cases hs : specEvalExpr env e with
  | ok w =>
      have ⟨hin, hbig2⟩ := specEvalExpr_sound_bigInt henv e w hs
      rw [hbig] at hbig2
      cases hbig2
      exact absurd hin hov
  | err err =>
      exact ⟨err, rfl⟩

/-- Worklist frame for strictly iterative constant expression evaluation (`O(1)` stack).
    Mirrors `ConstFrame` in `zed/selfhost/stage1_driver/const_eval.zed` line 116. -/
inductive ConstFrame where
  | ceEval (e : ConstExpr)
  | ceUnary (op : UnaryOp)
  | ceBin (op : BinOp)
  | ceCall (op : BitCallOp)
  deriving DecidableEq, Repr

/-- Worklist machine state with explicit frame stack `fs` and value stack `vs`
    (head of list = top of stack, matching `Array.pop`/`Array.push` LIFO order).
    Mirrors `ConstMach` in `zed/selfhost/stage1_driver/const_eval.zed` line 119. -/
structure ConstMach where
  fs : List ConstFrame
  vs : List Int
  deriving DecidableEq, Repr

/-- Expands one `.ceEval e` frame on `m`.
    Mirrors `step_ce_eval` in `zed/selfhost/stage1_driver/const_eval.zed` lines 162–230. -/
def stepCeEval (env : ConstEnv) (m : ConstMach) (e : ConstExpr) : EvalRes ConstMach :=
  match e with
  | .missing => .err .missingExpr
  | .intLit r toks =>
      match parseIntLitSigned r false toks with
      | .err err => .err err
      | .ok v => .ok { m with vs := v :: m.vs }
  | .boolLit flag =>
      .ok { m with vs := (if flag then 1 else 0) :: m.vs }
  | .var id =>
      match env id with
      | none => .err .unresolvedConst
      | some cv => .ok { m with vs := cv :: m.vs }
  | .unary .neg (.intLit r toks) =>
      match parseIntLitSigned r true toks with
      | .err err => .err err
      | .ok v => .ok { m with vs := v :: m.vs }
  | .unary op operand =>
      .ok { m with fs := .ceEval operand :: .ceUnary op :: m.fs }
  | .binary op lhs rhs =>
      .ok { m with fs := .ceEval lhs :: .ceEval rhs :: .ceBin op :: m.fs }
  | .bitCall op lhs rhs =>
      .ok { m with fs := .ceEval lhs :: .ceEval rhs :: .ceCall op :: m.fs }
  | .unsupported => .err .unsupportedOp

/-- Steps one popped `ConstFrame` on `m`.
    Mirrors `step_const_frame` in `zed/selfhost/stage1_driver/const_eval.zed` lines 233–281. -/
def stepConstFrame (env : ConstEnv) (m : ConstMach) (fr : ConstFrame) : EvalRes ConstMach :=
  match fr with
  | .ceEval e => stepCeEval env m e
  | .ceUnary op =>
      match m.vs with
      | [] => .err .stackUnderflow
      | v :: vRest =>
          match evalConstUnary op v with
          | .err err => .err err
          | .ok nv => .ok { m with vs := nv :: vRest }
  | .ceBin op =>
      match m.vs with
      | b :: a :: vRest =>
          match evalConstBinop op a b with
          | .err err => .err err
          | .ok res => .ok { m with vs := res :: vRest }
      | _ => .err .stackUnderflow
  | .ceCall op =>
      match m.vs with
      | b :: a :: vRest =>
          match evalConstBitCall op a b with
          | .err err => .err err
          | .ok res => .ok { m with vs := res :: vRest }
      | _ => .err .stackUnderflow

/-- Fuel-bounded iterative execution loop of `ConstMach`.
    Mirrors the `while mach.fs.len > 0` loop in `eval_const_expr` lines 430–443. -/
def runConstMach : Nat → ConstEnv → ConstMach → EvalRes ConstMach
  | 0, _, m => .ok m
  | fuel + 1, env, m =>
      match m.fs with
      | [] => .ok m
      | fr :: fRest =>
          match stepConstFrame env { m with fs := fRest } fr with
          | .err err => .err err
          | .ok m2 => runConstMach fuel env m2

/-- Exact number of worklist machine transitions required to completely evaluate
    expression `e` (proving `O(|e|)` linear time and zero divergence). -/
def exprSteps : ConstExpr → Nat
  | .intLit _ _ => 1
  | .boolLit _ => 1
  | .var _ => 1
  | .unary .neg (.intLit _ _) => 1
  | .unary _ operand => 1 + exprSteps operand + 1
  | .binary _ lhs rhs => 1 + exprSteps lhs + exprSteps rhs + 1
  | .bitCall _ lhs rhs => 1 + exprSteps lhs + exprSteps rhs + 1
  | .missing => 1
  | .unsupported => 1

/-- Top-level iterative constant expression evaluator mirroring `eval_const_expr`
    in `zed/selfhost/stage1_driver/const_eval.zed` lines 428–445. -/
def evalConstExpr (env : ConstEnv) (root : ConstExpr) : EvalRes Int :=
  match runConstMach (exprSteps root) env { fs := [.ceEval root], vs := [] } with
  | .err err => .err err
  | .ok m =>
      match m.vs with
      | v :: _ => .ok v
      | [] => .err .stackUnderflow

/-- Helper: `runConstMach` fuel split lemma. -/
theorem runConstMach_add (n k : Nat) (env : ConstEnv) (m : ConstMach) :
    runConstMach (n + k) env m =
      match runConstMach n env m with
      | .err err => .err err
      | .ok m' => runConstMach k env m' := by
  induction n generalizing m with
  | zero =>
      simp [runConstMach]
  | succ n' ih =>
      rw [Nat.succ_add]
      simp only [runConstMach]
      cases hfs : m.fs with
      | nil =>
          simp only []
          cases k with
          | zero => rfl
          | succ k' => simp [runConstMach, hfs]
      | cons fr fRest =>
          simp only []
          cases hst : stepConstFrame env { fs := fRest, vs := m.vs } fr with
          | err e => simp
          | ok m2 => exact ih m2

/-- Helper: single-step unfolding of `runConstMach (1 + k)`. -/
theorem runConstMach_one_step (k : Nat) (env : ConstEnv) (fr : ConstFrame)
    (fs : List ConstFrame) (vs : List Int) :
    runConstMach (1 + k) env { fs := fr :: fs, vs := vs } =
      match stepConstFrame env { fs := fs, vs := vs } fr with
      | .err err => .err err
      | .ok m2 => runConstMach k env m2 := by
  rw [Nat.add_comm]
  rfl

/-- Helper: `stepCeEval` for non-fused `.unary op operand` always pushes
    `[.ceEval operand, .ceUnary op]`. -/
theorem stepCeEval_unary_nonfused (env : ConstEnv) (m : ConstMach)
    (op : UnaryOp) (operand : ConstExpr)
    (hnf : ¬ (op = .neg ∧ ∃ r toks, operand = .intLit r toks)) :
    stepCeEval env m (.unary op operand) =
      .ok { m with fs := .ceEval operand :: .ceUnary op :: m.fs } := by
  cases op with
  | neg =>
      cases operand with
      | intLit r toks => exact absurd ⟨rfl, r, toks, rfl⟩ hnf
      | boolLit _ | var _ | unary _ _ | binary _ _ _ | bitCall _ _ _ | missing | unsupported => rfl
  | not => rfl

/-- Helper: `exprSteps` for non-fused `.unary op operand`. -/
theorem exprSteps_unary_nonfused (op : UnaryOp) (operand : ConstExpr)
    (hnf : ¬ (op = .neg ∧ ∃ r toks, operand = .intLit r toks)) :
    exprSteps (.unary op operand) = 1 + exprSteps operand + 1 := by
  cases op with
  | neg =>
      cases operand with
      | intLit r toks => exact absurd ⟨rfl, r, toks, rfl⟩ hnf
      | boolLit _ | var _ | unary _ _ | binary _ _ _ | bitCall _ _ _ | missing | unsupported => rfl
  | not => rfl

/-- Helper: `specEvalExpr` for non-fused `.unary op operand`. -/
theorem specEvalExpr_unary_nonfused (env : ConstEnv) (op : UnaryOp) (operand : ConstExpr)
    (hnf : ¬ (op = .neg ∧ ∃ r toks, operand = .intLit r toks)) :
    specEvalExpr env (.unary op operand) =
      match specEvalExpr env operand with
      | .err err => .err err
      | .ok v => evalConstUnary op v := by
  cases op with
  | neg =>
      cases operand with
      | intLit r toks => exact absurd ⟨rfl, r, toks, rfl⟩ hnf
      | boolLit _ | var _ | unary _ _ | binary _ _ _ | bitCall _ _ _ | missing | unsupported => rfl
  | not => rfl

/-- Flagship Lockstep Stack Simulation Theorem:
    Running the `O(1)`-stack iterative worklist machine `ConstMach` on
    `{ fs := .ceEval e :: fs, vs := vs }` for `exprSteps e` steps simulates
    `specEvalExpr env e` with exact stack discipline and zero stack underflow! -/
theorem runConstMach_simulates_specEval (env : ConstEnv) (e : ConstExpr) :
    ∀ (fs : List ConstFrame) (vs : List Int),
      runConstMach (exprSteps e) env { fs := .ceEval e :: fs, vs := vs } =
        match specEvalExpr env e with
        | .err err => .err err
        | .ok v => .ok { fs := fs, vs := v :: vs } := by
  induction e with
  | intLit r toks =>
      intro fs vs
      simp only [exprSteps, runConstMach, stepConstFrame, stepCeEval, specEvalExpr]
      cases parseIntLitSigned r false toks <;> rfl
  | boolLit b =>
      intro fs vs
      simp only [exprSteps, runConstMach, stepConstFrame, stepCeEval, specEvalExpr]
  | var id =>
      intro fs vs
      simp only [exprSteps, runConstMach, stepConstFrame, stepCeEval, specEvalExpr]
      cases env id <;> rfl
  | missing =>
      intro fs vs
      simp only [exprSteps, runConstMach, stepConstFrame, stepCeEval, specEvalExpr]
  | unsupported =>
      intro fs vs
      simp only [exprSteps, runConstMach, stepConstFrame, stepCeEval, specEvalExpr]
  | unary op operand ih =>
      intro fs vs
      by_cases hnf : op = .neg ∧ ∃ r toks, operand = .intLit r toks
      · rcases hnf with ⟨rfl, r, toks, rfl⟩
        simp only [exprSteps, runConstMach, stepConstFrame, stepCeEval, specEvalExpr]
        cases parseIntLitSigned r true toks <;> rfl
      · rw [exprSteps_unary_nonfused op operand hnf]
        rw [specEvalExpr_unary_nonfused env op operand hnf]
        have hstep1 : 1 + exprSteps operand + 1 = 1 + (exprSteps operand + 1) := by omega
        rw [hstep1, runConstMach_one_step]
        simp only [stepConstFrame, stepCeEval_unary_nonfused env _ op operand hnf]
        rw [runConstMach_add, ih (.ceUnary op :: fs) vs]
        cases specEvalExpr env operand with
        | err err => rfl
        | ok v =>
            simp only [runConstMach, stepConstFrame]
            cases evalConstUnary op v <;> rfl
  | binary op lhs rhs ihl ihr =>
      intro fs vs
      simp only [exprSteps, specEvalExpr]
      have hsplit : 1 + exprSteps lhs + exprSteps rhs + 1 =
          1 + (exprSteps lhs + (exprSteps rhs + 1)) := by omega
      rw [hsplit, runConstMach_one_step]
      simp only [stepConstFrame, stepCeEval]
      rw [runConstMach_add, ihl (.ceEval rhs :: .ceBin op :: fs) vs]
      cases specEvalExpr env lhs with
      | err err => rfl
      | ok lv =>
          simp only []
          rw [runConstMach_add, ihr (.ceBin op :: fs) (lv :: vs)]
          cases specEvalExpr env rhs with
          | err err => rfl
          | ok rv =>
              simp only [runConstMach, stepConstFrame]
              cases evalConstBinop op lv rv <;> rfl
  | bitCall op lhs rhs ihl ihr =>
      intro fs vs
      simp only [exprSteps, specEvalExpr]
      have hsplit : 1 + exprSteps lhs + exprSteps rhs + 1 =
          1 + (exprSteps lhs + (exprSteps rhs + 1)) := by omega
      rw [hsplit, runConstMach_one_step]
      simp only [stepConstFrame, stepCeEval]
      rw [runConstMach_add, ihl (.ceEval rhs :: .ceCall op :: fs) vs]
      cases specEvalExpr env lhs with
      | err err => rfl
      | ok lv =>
          simp only []
          rw [runConstMach_add, ihr (.ceCall op :: fs) (lv :: vs)]
          cases specEvalExpr env rhs with
          | err err => rfl
          | ok rv =>
              simp only [runConstMach, stepConstFrame]
              cases evalConstBitCall op lv rv <;> rfl

/-- Exact Equivalence Theorem: the `O(1)`-stack iterative worklist evaluator
    `evalConstExpr` agrees identically with the recursive specification `specEvalExpr`
    on ALL expressions and environments! -/
theorem evalConstExpr_eq_specEvalExpr (env : ConstEnv) (root : ConstExpr) :
    evalConstExpr env root = specEvalExpr env root := by
  unfold evalConstExpr
  rw [runConstMach_simulates_specEval env root [] []]
  cases specEvalExpr env root <;> rfl

/-- END-TO-END THEOREM 1 (Compile-Time `i64` Exactness):
    Whenever `EnvInI64 env` and the iterative worklist evaluator
    `evalConstExpr env root` succeeds with `.ok v`, the result `v` is guaranteed
    to lie within signed 64-bit bounds `[-2^63, 2^63 - 1]` AND equals the exact
    arbitrary-precision BigInt value `bigEvalExpr env root = .ok v`! -/
theorem evalConstExpr_exact_bigInt {env : ConstEnv} (henv : EnvInI64 env)
    {root : ConstExpr} {v : Int}
    (h : evalConstExpr env root = .ok v) :
    inI64 v ∧ bigEvalExpr env root = .ok v := by
  rw [evalConstExpr_eq_specEvalExpr] at h
  exact specEvalExpr_sound_bigInt henv root v h

/-- END-TO-END THEOREM 2 (Fail-Closed Overflow Rejection):
    Whenever `EnvInI64 env` and arbitrary-precision `bigEvalExpr env root = .ok v`
    escapes signed 64-bit bounds (`¬ inI64 v`), `evalConstExpr env root` ALWAYS
    rejects fail-closed with an error (never returning `.ok _` or silently wrapping)! -/
theorem evalConstExpr_rejects_bigInt_overflow {env : ConstEnv} (henv : EnvInI64 env)
    {root : ConstExpr} {v : Int}
    (hbig : bigEvalExpr env root = .ok v) (hov : ¬ inI64 v) :
    ∃ err, evalConstExpr env root = .err err := by
  rw [evalConstExpr_eq_specEvalExpr]
  exact specEvalExpr_err_of_bigInt_overflow henv hbig hov

/-- Sequential top-level constant declaration list folding:
    folds `[(id_1, e_1), ..., (id_n, e_n)]` into `ConstEnv`, failing closed on
    the first error and preserving `EnvInI64` inductively! -/
def evalConstDecls (env : ConstEnv) : List (ConstId × ConstExpr) → EvalRes ConstEnv
  | [] => .ok env
  | (id, e) :: rest =>
      match evalConstExpr env e with
      | .err err => .err err
      | .ok v => evalConstDecls (extendConstEnv env id v) rest

/-- Arbitrary-precision BigInt sequential constant declaration folding. -/
def bigEvalConstDecls (env : ConstEnv) : List (ConstId × ConstExpr) → EvalRes ConstEnv
  | [] => .ok env
  | (id, e) :: rest =>
      match bigEvalExpr env e with
      | .err err => .err err
      | .ok v => bigEvalConstDecls (extendConstEnv env id v) rest

/-- END-TO-END THEOREM 3 (Multi-Declaration Top-Level Environment Exactness):
    If `EnvInI64 env` and `evalConstDecls env decls = .ok env'`, then
    `EnvInI64 env'` AND `bigEvalConstDecls env decls = .ok env'`! -/
theorem evalConstDecls_exact_bigInt :
    ∀ (decls : List (ConstId × ConstExpr)) (env env' : ConstEnv),
      EnvInI64 env →
      evalConstDecls env decls = .ok env' →
      EnvInI64 env' ∧ bigEvalConstDecls env decls = .ok env' := by
  intro decls
  induction decls with
  | nil =>
      intro env env' henv h
      simp only [evalConstDecls, EvalRes.ok.injEq] at h
      subst h
      exact ⟨henv, rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨id, e⟩
      intro env env' henv h
      simp only [evalConstDecls] at h
      cases he : evalConstExpr env e with
      | err err => simp [he] at h
      | ok v =>
          simp only [he] at h
          have ⟨hin, hbig⟩ := evalConstExpr_exact_bigInt henv he
          have henv1 := extendConstEnv_inI64 (id := id) henv hin
          have ⟨henv', hbigRest⟩ := ih (extendConstEnv env id v) env' henv1 h
          exact ⟨henv', by simp [bigEvalConstDecls, hbig, hbigRest]⟩

/-! ============================================================================
    Part 5: Low-ZIR SCCP `sccpEvalI64` Soundness, Consistency with
            `evalConstBinop`, and Constant-Folding Rewrite Preservation
    ============================================================================ -/

/-- Pure 64-bit integer IR arithmetic opcodes handled by `sccp_eval_i64` in
    `zed/selfhost/stage1_driver/ir_opt_sccp_eval.zed`. -/
inductive SccpOp where
  | add
  | sub
  | mul
  | tdiv
  | tmod
  deriving DecidableEq, Repr

/-- Exact arbitrary-precision BigInt semantics for `SccpOp` (matching truncating
    integer division/remainder used by Low-ZIR `IR[#div]`/`IR[#mod]` and
    `sccp_eval_i64`). -/
def bigEvalSccp (op : SccpOp) (c0 c1 : Int) : Option Int :=
  match op with
  | .add => some (c0 + c1)
  | .sub => some (c0 - c1)
  | .mul => some (c0 * c1)
  | .tdiv => if c1 == 0 then none else some (Int.tdiv c0 c1)
  | .tmod => if c1 == 0 then none else some (Int.tmod c0 c1)

/-- Compile-time SCCP constant evaluator mirroring `sccp_eval_i64` in
    `zed/selfhost/stage1_driver/ir_opt_sccp_eval.zed` lines 76–98:
    - `add`/`sub`: folds only when both operands satisfy `inI62` (`|c| ≤ 2^62 - 1`)
    - `mul`: folds `0` immediately, rejects `I64_MIN`, else checks `|c0| ≤ I64_MAX / |c1|`
    - `tdiv`/`tmod`: rejects `c1 = 0`, `c0 = I64_MIN`, `c1 = I64_MIN`, then computes
      exact sign-restored truncating quotient/remainder. -/
def sccpEvalI64 (op : SccpOp) (c0 c1 : Int) : Option Int :=
  let sa := inI62b c0 && inI62b c1
  match op with
  | .add => if sa then some (c0 + c1) else none
  | .sub => if sa then some (c0 - c1) else none
  | .mul =>
      if c0 == 0 || c1 == 0 then some 0
      else if c0 == I64_MIN || c1 == I64_MIN then none
      else
        let a := if c0 < 0 then 0 - c0 else c0
        let b := if c1 < 0 then 0 - c1 else c1
        if a ≤ I64_MAX / b then some (c0 * c1) else none
  | .tdiv =>
      if c1 == 0 || c0 == I64_MIN || c1 == I64_MIN then none
      else
        let a := if c0 < 0 then 0 - c0 else c0
        let b := if c1 < 0 then 0 - c1 else c1
        let qa := a / b
        some (if (c0 < 0) != (c1 < 0) then 0 - qa else qa)
  | .tmod =>
      if c1 == 0 || c0 == I64_MIN || c1 == I64_MIN then none
      else
        let a := if c0 < 0 then 0 - c0 else c0
        let b := if c1 < 0 then 0 - c1 else c1
        let qa := a / b
        let rem := a - qa * b
        some (if c0 < 0 then 0 - rem else rem)

/-- Helper: positive integer product bound from `a ≤ M / b` (`0 < b`, `0 ≤ a`). -/
theorem int_mul_le_of_le_ediv {a b M : Int} (hb : 0 < b)
    (hle : a ≤ M / b) : a * b ≤ M := by
  have h1 : a * b ≤ (M / b) * b := Int.mul_le_mul_of_nonneg_right hle (by omega)
  have hdm : b * (M / b) + M % b = M := Int.mul_ediv_add_emod M b
  have hrem : 0 ≤ M % b := Int.emod_nonneg M (by omega)
  have hcomm : (M / b) * b = b * (M / b) := Int.mul_comm (M / b) b
  omega

/-- Helper: sign-restored division equals `Int.tdiv` for all `c0, c1` with `c1 ≠ 0`. -/
theorem signed_ediv_eq_tdiv {c0 c1 : Int} :
    (let a := if c0 < 0 then 0 - c0 else c0
     let b := if c1 < 0 then 0 - c1 else c1
     let qa := a / b
     if (c0 < 0) != (c1 < 0) then 0 - qa else qa) = Int.tdiv c0 c1 := by
  dsimp only
  by_cases h0 : c0 < 0
  · by_cases h1 : c1 < 0
    · simp only [h0, h1, ↓reduceIte, decide_true, bne_self_eq_false, Bool.false_eq_true, Int.zero_sub]
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]
    · have htf : (decide (c0 < 0) != decide (c1 < 0)) = true := by simp [h0, h1]
      rw [htf]
      simp only [h0, h1, ↓reduceIte, Int.zero_sub]
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
  · by_cases h1 : c1 < 0
    · have hft : (decide (c0 < 0) != decide (c1 < 0)) = true := by simp [h0, h1]
      rw [hft]
      simp only [h0, h1, ↓reduceIte, Int.zero_sub]
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_neg, Int.neg_neg]
    · simp only [h0, h1, ↓reduceIte, decide_false, bne_self_eq_false, Bool.false_eq_true]
      exact (Int.tdiv_eq_ediv_of_nonneg (by omega)).symm

/-- Helper: sign-restored remainder equals `Int.tmod` for all `c0, c1`. -/
theorem signed_rem_eq_tmod {c0 c1 : Int} :
    (let a := if c0 < 0 then 0 - c0 else c0
     let b := if c1 < 0 then 0 - c1 else c1
     let qa := a / b
     let rem := a - qa * b
     if c0 < 0 then 0 - rem else rem) = Int.tmod c0 c1 := by
  dsimp only
  have hrel : c1 * Int.tdiv c0 c1 + Int.tmod c0 c1 = c0 := Int.mul_tdiv_add_tmod c0 c1
  have htd := signed_ediv_eq_tdiv (c0 := c0) (c1 := c1)
  dsimp only at htd
  by_cases h0 : c0 < 0
  · by_cases h1 : c1 < 0
    · simp only [h0, h1, ↓reduceIte, decide_true, bne_self_eq_false, Bool.false_eq_true, Int.zero_sub] at htd ⊢
      rw [← htd] at hrel
      have hcomm : c1 * ((-c0) / (-c1)) = -(((-c0) / (-c1)) * (-c1)) := by
        rw [Int.mul_neg, Int.neg_neg, Int.mul_comm]
      omega
    · have htf : (decide (c0 < 0) != decide (c1 < 0)) = true := by simp [h0, h1]
      rw [htf] at htd
      simp only [h0, h1, ↓reduceIte, Int.zero_sub] at htd ⊢
      rw [← htd] at hrel
      have hcomm : c1 * -((-c0) / c1) = -(((-c0) / c1) * c1) := by
        rw [Int.mul_neg, Int.mul_comm]
      omega
  · by_cases h1 : c1 < 0
    · have hft : (decide (c0 < 0) != decide (c1 < 0)) = true := by simp [h0, h1]
      rw [hft] at htd
      simp only [h0, h1, ↓reduceIte, Int.zero_sub] at htd ⊢
      rw [← htd] at hrel
      have hcomm : c1 * -(c0 / (-c1)) = (c0 / (-c1)) * (-c1) := by
        rw [Int.mul_neg, Int.mul_comm, Int.mul_neg]
      omega
    · simp only [h0, h1, ↓reduceIte, decide_false, bne_self_eq_false, Bool.false_eq_true] at htd ⊢
      rw [← htd] at hrel
      have hcomm : c1 * (c0 / c1) = (c0 / c1) * c1 := Int.mul_comm c1 (c0 / c1)
      omega

/-- Flagship SCCP Exactness Theorem:
    Whenever `inI64 c0`, `inI64 c1`, and `sccpEvalI64 op c0 c1 = some v`,
    `inI64 v` holds AND `bigEvalSccp op c0 c1 = some v`! -/
theorem sccpEvalI64_sound_bigInt (op : SccpOp) {c0 c1 v : Int}
    (h0 : inI64 c0) (h1 : inI64 c1)
    (h : sccpEvalI64 op c0 c1 = some v) :
    inI64 v ∧ bigEvalSccp op c0 c1 = some v := by
  cases op with
  | add =>
      simp only [sccpEvalI64] at h
      split at h
      · rename_i hsa
        cases h
        simp only [Bool.and_eq_true, inI62b_eq_true_iff] at hsa
        exact ⟨inI62_add_inI64 hsa.1 hsa.2, rfl⟩
      · cases h
  | sub =>
      simp only [sccpEvalI64] at h
      split at h
      · rename_i hsa
        cases h
        simp only [Bool.and_eq_true, inI62b_eq_true_iff] at hsa
        exact ⟨inI62_sub_inI64 hsa.1 hsa.2, rfl⟩
      · cases h
  | mul =>
      simp only [sccpEvalI64] at h
      by_cases hz : (c0 == 0 || c1 == 0) = true
      · simp only [hz, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.or_eq_true, beq_iff_eq] at hz
        refine ⟨inI64_zero, ?_⟩
        rcases hz with rfl | rfl <;> simp [bigEvalSccp]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hmn : (c0 == I64_MIN || c1 == I64_MIN) = true
        · simp [hmn] at h
        · simp only [hmn, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hle : (if c0 < 0 then 0 - c0 else c0) ≤ I64_MAX / (if c1 < 0 then 0 - c1 else c1)
          · simp only [hle, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz hmn
            have h1pos : 0 < (if c1 < 0 then 0 - c1 else c1) := by split <;> omega
            have hprod := int_mul_le_of_le_ediv h1pos hle
            refine ⟨?_, rfl⟩
            unfold I64_MAX at hprod
            unfold inI64 I64_MIN I64_MAX
            by_cases hc0 : c0 < 0 <;> by_cases hc1 : c1 < 0 <;> simp only [hc0, hc1, ↓reduceIte] at hprod
            · have heq : (0 - c0) * (0 - c1) = c0 * c1 := by
                rw [Int.zero_sub, Int.zero_sub, Int.neg_mul_neg]
              have hnn : 0 ≤ c0 * c1 := by rw [← heq]; exact Int.mul_nonneg (by omega) (by omega)
              omega
            · have heq : (0 - c0) * c1 = -(c0 * c1) := by
                rw [Int.zero_sub, Int.neg_mul]
              have hnp : c0 * c1 ≤ 0 := by
                have : 0 ≤ (0 - c0) * c1 := Int.mul_nonneg (by omega) (by omega)
                omega
              omega
            · have heq : c0 * (0 - c1) = -(c0 * c1) := by
                rw [Int.zero_sub, Int.mul_neg]
              have hnp : c0 * c1 ≤ 0 := by
                have : 0 ≤ c0 * (0 - c1) := Int.mul_nonneg (by omega) (by omega)
                omega
              omega
            · have hnn : 0 ≤ c0 * c1 := Int.mul_nonneg (by omega) (by omega)
              omega
          · simp only [hle, ↓reduceIte, reduceCtorEq] at h
  | tdiv =>
      simp only [sccpEvalI64] at h
      split at h
      · cases h
      · rename_i hcond
        cases h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcond
        rcases hcond with ⟨⟨hc10, hc0min⟩, hc1min⟩
        have htd := signed_ediv_eq_tdiv (c0 := c0) (c1 := c1)
        have ha_le : (if c0 < 0 then 0 - c0 else c0) ≤ I64_MAX := by
          unfold inI64 I64_MIN I64_MAX at h0; unfold I64_MIN at hc0min; unfold I64_MAX; split <;> omega
        have hb_ge1 : 1 ≤ (if c1 < 0 then 0 - c1 else c1) := by split <;> omega
        have ha_nn : 0 ≤ (if c0 < 0 then 0 - c0 else c0) := by split <;> omega
        have hq_nn : 0 ≤ (if c0 < 0 then 0 - c0 else c0) / (if c1 < 0 then 0 - c1 else c1) :=
          Int.ediv_nonneg ha_nn (by omega)
        have hq_le : (if c0 < 0 then 0 - c0 else c0) / (if c1 < 0 then 0 - c1 else c1) ≤ I64_MAX := by
          have h1 := ediv_le_of_nonneg ha_nn hb_ge1
          omega
        refine ⟨?_, ?_⟩
        · unfold I64_MAX at hq_le; unfold inI64 I64_MIN I64_MAX
          split <;> omega
        · simp only [bigEvalSccp, beq_iff_eq, hc10, ↓reduceIte, Option.some.injEq]
          exact htd.symm
  | tmod =>
      simp only [sccpEvalI64] at h
      split at h
      · cases h
      · rename_i hcond
        cases h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcond
        rcases hcond with ⟨⟨hc10, hc0min⟩, hc1min⟩
        have htm := signed_rem_eq_tmod (c0 := c0) (c1 := c1)
        have hb_pos : 0 < (if c1 < 0 then 0 - c1 else c1) := by split <;> omega
        have hb_le : (if c1 < 0 then 0 - c1 else c1) ≤ I64_MAX := by
          unfold inI64 I64_MIN I64_MAX at h1; unfold I64_MIN at hc1min; unfold I64_MAX; split <;> omega
        have hdm := Int.mul_ediv_add_emod (if c0 < 0 then 0 - c0 else c0)
            (if c1 < 0 then 0 - c1 else c1)
        have hrem_nn : 0 ≤ (if c0 < 0 then 0 - c0 else c0) % (if c1 < 0 then 0 - c1 else c1) :=
          Int.emod_nonneg _ (by omega)
        have hrem_lt : (if c0 < 0 then 0 - c0 else c0) % (if c1 < 0 then 0 - c1 else c1) <
            (if c1 < 0 then 0 - c1 else c1) :=
          Int.emod_lt_of_pos _ hb_pos
        have hcomm : ((if c0 < 0 then 0 - c0 else c0) / (if c1 < 0 then 0 - c1 else c1)) *
            (if c1 < 0 then 0 - c1 else c1) =
            (if c1 < 0 then 0 - c1 else c1) *
            ((if c0 < 0 then 0 - c0 else c0) / (if c1 < 0 then 0 - c1 else c1)) :=
          Int.mul_comm _ _
        have hrem_eq : (if c0 < 0 then 0 - c0 else c0) -
            ((if c0 < 0 then 0 - c0 else c0) / (if c1 < 0 then 0 - c1 else c1)) *
            (if c1 < 0 then 0 - c1 else c1) =
            (if c0 < 0 then 0 - c0 else c0) % (if c1 < 0 then 0 - c1 else c1) := by
          omega
        have hrem_in : inI64 ((if c0 < 0 then 0 - c0 else c0) % (if c1 < 0 then 0 - c1 else c1)) := by
          unfold I64_MAX at hb_le; unfold inI64 I64_MIN I64_MAX; omega
        have hneg_rem_in : inI64 (0 - ((if c0 < 0 then 0 - c0 else c0) % (if c1 < 0 then 0 - c1 else c1))) := by
          unfold I64_MAX at hb_le; unfold inI64 I64_MIN I64_MAX; omega
        refine ⟨?_, ?_⟩
        · rw [hrem_eq]
          by_cases hc0n : c0 < 0
          · simpa [hc0n] using hneg_rem_in
          · simpa [hc0n] using hrem_in
        · simp only [bigEvalSccp, beq_iff_eq, hc10, ↓reduceIte, Option.some.injEq]
          exact htm.symm

/-- Cross-Pass Consistency Theorem:
    Whenever `sccpEvalI64` folds an `add`, `sub`, or `mul` on `i64` constants,
    `evalConstBinop` produces the exact same `.ok v`! -/
theorem sccpEvalI64_consistent_with_evalConstBinop {c0 c1 v : Int}
    (h0 : inI64 c0) (h1 : inI64 c1) :
    (sccpEvalI64 .add c0 c1 = some v → evalConstBinop .add c0 c1 = .ok v) ∧
    (sccpEvalI64 .sub c0 c1 = some v → evalConstBinop .sub c0 c1 = .ok v) ∧
    (sccpEvalI64 .mul c0 c1 = some v → evalConstBinop .mul c0 c1 = .ok v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have ⟨hin, hbig⟩ := sccpEvalI64_sound_bigInt .add h0 h1 h
    simp only [bigEvalSccp, Option.some.injEq] at hbig
    subst hbig
    exact checkConstI64_of_inI64 hin
  · intro h
    have ⟨hin, hbig⟩ := sccpEvalI64_sound_bigInt .sub h0 h1 h
    simp only [bigEvalSccp, Option.some.injEq] at hbig
    subst hbig
    exact checkConstI64_of_inI64 hin
  · intro h
    have ⟨hin, hbig⟩ := sccpEvalI64_sound_bigInt .mul h0 h1 h
    simp only [bigEvalSccp, Option.some.injEq] at hbig
    subst hbig
    exact checkConstI64_of_inI64 hin

/-- Lightweight Low-ZIR SSA instruction for verifying constant-folding rewrite
    preservation under exact arbitrary-precision BigInt dynamic semantics. -/
inductive IrInst where
  | constI64 (dst : Nat) (val : Int)
  | binop (dst : Nat) (op : BinOp) (src0 src1 : Nat)
  deriving DecidableEq, Repr

/-- Register file mapping virtual registers to arbitrary-precision BigInt values. -/
abbrev RegFile := Nat → Int

/-- Update one virtual register. -/
def setReg (rf : RegFile) (r : Nat) (v : Int) : RegFile :=
  fun k => if k == r then v else rf k

/-- Exact arbitrary-precision BigInt execution of a single `IrInst`. -/
def execIrInst (rf : RegFile) : IrInst → EvalRes RegFile
  | .constI64 dst val => .ok (setReg rf dst val)
  | .binop dst op s0 s1 =>
      match bigEvalBinop op (rf s0) (rf s1) with
      | .err e => .err e
      | .ok v => .ok (setReg rf dst v)

/-- Constant-folding rewrite of a single `IrInst` using `evalConstBinop` against
    a known-constant map `kmap : Nat → Option Int`. -/
def foldIrInst (kmap : Nat → Option Int) : IrInst → IrInst
  | .constI64 dst val => .constI64 dst val
  | .binop dst op s0 s1 =>
      match kmap s0, kmap s1 with
      | some a, some b =>
          match evalConstBinop op a b with
          | .ok v => .constI64 dst v
          | .err _ => .binop dst op s0 s1
      | _, _ => .binop dst op s0 s1

/-- Soundness invariant connecting static constant map `kmap` to dynamic BigInt
    register file `rf`: every statically known constant is in `i64` and matches `rf`. -/
def KMapSound (kmap : Nat → Option Int) (rf : RegFile) : Prop :=
  ∀ r v, kmap r = some v → inI64 v ∧ rf r = v

/-- END-TO-END THEOREM 4 (Constant-Folding Rewrite Preservation):
    Replacing a Low-ZIR `binop` instruction with `constI64 v` whenever
    `evalConstBinop` succeeds produces the EXACT same arbitrary-precision BigInt
    register state as executing the original instruction! -/
theorem foldIrInst_preserves_bigInt_semantics (kmap : Nat → Option Int)
    (rf : RegFile) (inst : IrInst) (hkm : KMapSound kmap rf) :
    execIrInst rf (foldIrInst kmap inst) = execIrInst rf inst := by
  cases inst with
  | constI64 dst val => rfl
  | binop dst op s0 s1 =>
      simp only [foldIrInst]
      cases hk0 : kmap s0 with
      | none => rfl
      | some a =>
          cases hk1 : kmap s1 with
          | none => rfl
          | some b =>
              cases hev : evalConstBinop op a b with
              | err _ => simp only [hev]
              | ok v =>
                  have ⟨_, hrf0⟩ := hkm s0 a hk0
                  have ⟨hin1, hrf1⟩ := hkm s1 b hk1
                  have ⟨_, hbig⟩ := evalConstBinop_ok_implies_bigEval op hin1 hev
                  simp only [hev, execIrInst, hrf0, hrf1, hbig]

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples (16 Theorems
            Proving Strict Necessity of Every Overflow, Domain & Fusion Guard)
    ============================================================================ -/

/-- Helper to convert a decimal digit list to `LitToken` list. -/
def decToks (ds : List Int) : List LitToken :=
  ds.map LitToken.digit

/-- Digits of `9223372036854775807` (`I64_MAX`). -/
def toksI64Max : List LitToken :=
  decToks [9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 7]

/-- Digits of `9223372036854775808` (`2^63 = -I64_MIN`). -/
def toksI64Half : List LitToken :=
  decToks [9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 8]

/-- Digits of `9223372036854775809` (`2^63 + 1`). -/
def toksI64HalfPlus1 : List LitToken :=
  decToks [9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 9]

/-- Hex digits of `7fff_ffff_ffff_ffff` (`I64_MAX`) with underscore separators. -/
def toksHexI64Max : List LitToken :=
  [ .digit 7, .digit 15, .digit 15, .digit 15, .sep,
    .digit 15, .digit 15, .digit 15, .digit 15, .sep,
    .digit 15, .digit 15, .digit 15, .digit 15, .sep,
    .digit 15, .digit 15, .digit 15, .digit 15 ]

/-- Hex digits of `8000_0000_0000_0000` (`2^63`) with underscore separators. -/
def toksHexI64Half : List LitToken :=
  [ .digit 8, .digit 0, .digit 0, .digit 0, .sep,
    .digit 0, .digit 0, .digit 0, .digit 0, .sep,
    .digit 0, .digit 0, .digit 0, .digit 0, .sep,
    .digit 0, .digit 0, .digit 0, .digit 0 ]

/-- Negative Control 1: `I64_MAX + 1 = 2^63` is rejected as `.overflow`, whereas
    silent two's-complement wrapping would corrupt it to `I64_MIN ≠ 2^63`. -/
theorem neg_ctrl_1_add_i64_max_plus_1_overflows :
    evalConstBinop .add I64_MAX 1 = .err .overflow ∧
    bigEvalBinop .add I64_MAX 1 = .ok I64_HALF ∧
    wrapI64 (I64_MAX + 1) = I64_MIN ∧
    wrapI64 (I64_MAX + 1) ≠ I64_HALF := by
  decide

/-- Negative Control 2: `I64_MIN - 1 = -2^63 - 1` is rejected as `.overflow`,
    whereas silent wrapping would corrupt it to `I64_MAX`. -/
theorem neg_ctrl_2_sub_i64_min_minus_1_overflows :
    evalConstBinop .sub I64_MIN 1 = .err .overflow ∧
    bigEvalBinop .sub I64_MIN 1 = .ok (-9223372036854775809) ∧
    wrapI64 (I64_MIN - 1) = I64_MAX := by
  decide

/-- Negative Control 3: Unary `-I64_MIN = 2^63` overflows `i64` and is rejected,
    whereas silent wrapping returns `I64_MIN` itself! -/
theorem neg_ctrl_3_neg_i64_min_overflows :
    evalConstUnary .neg I64_MIN = .err .overflow ∧
    bigEvalUnary .neg I64_MIN = .ok I64_HALF ∧
    wrapI64 (0 - I64_MIN) = I64_MIN := by
  decide

/-- Negative Control 4: `I64_MIN / -1 = 2^63` is the unique signed division
    overflow and is rejected as `.overflow`. -/
theorem neg_ctrl_4_div_i64_min_by_neg1_overflows :
    evalConstBinop .div I64_MIN (-1) = .err .overflow ∧
    evalConstBinop .intDiv I64_MIN (-1) = .err .overflow ∧
    bigEvalBinop .div I64_MIN (-1) = .ok I64_HALF := by
  decide

/-- Negative Control 5: `I64_MAX * 2 = 2^64 - 2` overflows `i64` and is rejected,
    whereas silent wrapping corrupts it to `-2`. -/
theorem neg_ctrl_5_mul_i64_max_times_2_overflows :
    evalConstBinop .mul I64_MAX 2 = .err .overflow ∧
    bigEvalBinop .mul I64_MAX 2 = .ok 18446744073709551614 ∧
    wrapI64 (I64_MAX * 2) = -2 := by
  decide

/-- Negative Control 6: `I64_MIN * -1 = 2^63` overflows `i64` and is rejected. -/
theorem neg_ctrl_6_mul_i64_min_times_neg1_overflows :
    evalConstBinop .mul I64_MIN (-1) = .err .overflow ∧
    bigEvalBinop .mul I64_MIN (-1) = .ok I64_HALF := by
  decide

/-- Negative Control 7: `shl(1, 63) = 2^63` overflows signed `i64` and is
    rejected fail-closed, whereas silent 64-bit left shift wraps to `I64_MIN`. -/
theorem neg_ctrl_7_shl_1_by_63_overflows :
    evalConstBitCall .shl 1 63 = .err .overflow ∧
    bigEvalBitCall .shl 1 63 = .ok I64_HALF ∧
    wrapI64 (1 * (2 : Int) ^ 63) = I64_MIN := by
  decide

/-- Negative Control 8: Shift width `64` is rejected fail-closed as `.shiftOutOfRange`. -/
theorem neg_ctrl_8_shift_width_64_rejected :
    evalConstBitCall .shl 1 64 = .err .shiftOutOfRange ∧
    evalConstBitCall .shr 1 64 = .err .shiftOutOfRange := by
  decide

/-- Negative Control 9: Negative shift width `-1` is rejected as `.shiftOutOfRange`. -/
theorem neg_ctrl_9_shift_negative_width_rejected :
    evalConstBitCall .shl 8 (-1) = .err .shiftOutOfRange ∧
    evalConstBitCall .shr 8 (-1) = .err .shiftOutOfRange := by
  decide

/-- Negative Control 10: Division by zero is rejected fail-closed as `.divByZero`. -/
theorem neg_ctrl_10_div_by_zero_rejected :
    evalConstBinop .div 42 0 = .err .divByZero ∧
    evalConstBinop .intDiv 42 0 = .err .divByZero := by
  decide

/-- Negative Control 11: Non-positive modulus (`0` or `-3`) is rejected as `.nonPositiveMod`. -/
theorem neg_ctrl_11_mod_non_positive_rejected :
    evalConstBinop .mod 42 0 = .err .nonPositiveMod ∧
    evalConstBinop .mod 42 (-3) = .err .nonPositiveMod := by
  decide

/-- Negative Control 12: Exponentiation `2^63` and negative exponent `2^(-1)`
    are both rejected fail-closed as `.overflow`. -/
theorem neg_ctrl_12_pow_overflow_and_neg_exp_rejected :
    evalConstBinop .pow 2 63 = .err .overflow ∧
    evalConstBinop .pow 2 (-1) = .err .overflow ∧
    evalConstBinop .pow 10 19 = .err .overflow := by
  decide

/-- Negative Control 13: Positive literal `9223372036854775808` (`2^63`) and hex
    `0x8000_0000_0000_0000` are rejected as `.badIntLit`. -/
theorem neg_ctrl_13_pos_lit_2_pow_63_rejected :
    parseIntLitSigned .dec false toksI64Half = .err .badIntLit ∧
    parseIntLitSigned .hex false toksHexI64Half = .err .badIntLit ∧
    bigIntParseLit .dec false toksI64Half = .ok I64_HALF := by
  decide

/-- Negative Control 14: Negative literal `-9223372036854775809` (`-2^63 - 1`)
    is rejected as `.badIntLit`, while `-9223372036854775808` (`-2^63`) succeeds! -/
theorem neg_ctrl_14_neg_lit_below_i64_min_rejected :
    parseIntLitSigned .dec true toksI64HalfPlus1 = .err .badIntLit ∧
    parseIntLitSigned .dec true toksI64Half = .ok I64_MIN ∧
    parseIntLitSigned .hex true toksHexI64Half = .ok I64_MIN := by
  decide

/-- Negative Control 15 (Strict Necessity of Fused Negative-Literal Path):
    Evaluating `-(9223372036854775808)` via the fused `.unary .neg (.intLit .dec toksI64Half)`
    succeeds with `I64_MIN`, whereas evaluating the unfused two-step equivalent
    `0 - 9223372036854775808` fails because the positive literal `9223372036854775808`
    overflows `+I64_MAX`! -/
theorem neg_ctrl_15_fused_neg_i64_min_necessary :
    evalConstExpr emptyConstEnv (.unary .neg (.intLit .dec toksI64Half)) = .ok I64_MIN ∧
    evalConstExpr emptyConstEnv
      (.binary .sub (.intLit .dec (decToks [0])) (.intLit .dec toksI64Half)) = .err .badIntLit := by
  decide

/-- Negative Control 16 (Strict Necessity of `|acc|` in Power Overflow Guard):
    For `a = -3037000500` (`a^2 > I64_MAX`) and `rem = 2` starting at `acc = 1`,
    after step 1 `acc = -3037000500 < 0`. The un-abs'd guard `acc > I64_MAX / |a|`
    falsely evaluates `-3037000500 > 3037000499` to `false` and performs the overflowing
    multiplication `(-3037000500) * (-3037000500) = 9223372037000250000 > I64_MAX`
    before `checkConstI64` catches it at exit (and on a 3rd step would wrap in native `i64`!),
    whereas `evalPowLoop` with `acc.natAbs > I64_MAX.natAbs / a.natAbs` aborts BEFORE
    the overflowing multiply! -/
theorem neg_ctrl_16_pow_unabs_guard_misses_negative_acc_step :
    let a : Int := -3037000500
    let acc1 : Int := -3037000500
    let absA : Int := 3037000500
    decide (acc1 > I64_MAX / absA) = false ∧
    decide (acc1.natAbs > I64_MAX.natAbs / a.natAbs) = true ∧
    evalPowLoop a 1 2 = .err .overflow ∧
    evalPowLoopUnabs a 1 2 = .err .overflow ∧
    inI64b (acc1 * a) = false := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Axiom Verification Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Witness 1: Boundary literal parsing across all 4 radices (`bin`, `oct`, `dec`, `hex`)
    with underscore separators and `-2^63` negative accumulation. -/
theorem witness_1_all_four_radices_boundary_literals :
    parseIntLitSigned .dec false toksI64Max = .ok I64_MAX ∧
    parseIntLitSigned .dec true toksI64Half = .ok I64_MIN ∧
    parseIntLitSigned .hex false toksHexI64Max = .ok I64_MAX ∧
    parseIntLitSigned .hex true toksHexI64Half = .ok I64_MIN ∧
    parseIntLitSigned .bin false [.digit 1, .digit 0, .sep, .digit 1, .digit 0] = .ok 10 ∧
    parseIntLitSigned .oct false [.digit 7, .digit 5, .digit 5] = .ok 493 ∧
    parseIntLitSigned .dec true [.digit 0] = .ok 0 := by
  decide

/-- Witness 2: Multi-step nested AST expression evaluated by the `O(1)`-stack
    worklist machine `evalConstExpr` matches `bigEvalExpr` identically. -/
theorem witness_2_nested_ast_worklist_matches_bigInt :
    let e : ConstExpr :=
      .binary .add
        (.binary .mul
          (.unary .neg (.intLit .dec (decToks [7])))
          (.binary .sub (.intLit .dec (decToks [1, 0, 0])) (.intLit .dec (decToks [4, 2]))))
        (.bitCall .shl (.intLit .dec (decToks [3])) (.intLit .dec (decToks [4])))
    evalConstExpr emptyConstEnv e = .ok (-358) ∧
    bigEvalExpr emptyConstEnv e = .ok (-358) := by
  decide

/-- Executable check helper for `witness_3_sequential_const_decls_exact`:
    sequential top-level declaration folding (`A = 2^62`, `B = A - 1`,
    `C = A + B = I64_MAX`, `D = -I64_MIN_LIT`, `E = D / 2 = -2^62`). -/
def checkDeclsWitness3 : Bool :=
  let decls : List (ConstId × ConstExpr) :=
    [ (0, .bitCall .shl (.intLit .dec (decToks [1])) (.intLit .dec (decToks [6, 2]))),
      (1, .binary .sub (.var 0) (.intLit .dec (decToks [1]))),
      (2, .binary .add (.var 0) (.var 1)),
      (3, .unary .neg (.intLit .dec toksI64Half)),
      (4, .binary .div (.var 3) (.intLit .dec (decToks [2]))) ]
  match evalConstDecls emptyConstEnv decls with
  | .ok env' =>
      (env' 0 == some 4611686018427387904) &&
      (env' 1 == some 4611686018427387903) &&
      (env' 2 == some I64_MAX) &&
      (env' 3 == some I64_MIN) &&
      (env' 4 == some (-4611686018427387904))
  | .err _ => false

theorem witness_3_sequential_const_decls_exact :
    checkDeclsWitness3 = true := by
  decide

/-- Witness 4: Power, shift, and bitwise boundary identities. -/
theorem witness_4_pow_shift_bitwise_boundaries :
    evalConstBinop .pow 2 62 = .ok 4611686018427387904 ∧
    evalConstBinop .pow (-2) 62 = .ok 4611686018427387904 ∧
    evalConstBinop .pow (-2) 61 = .ok (-2305843009213693952) ∧
    evalConstBinop .pow 0 0 = .ok 1 ∧
    evalConstBitCall .shl 1 62 = .ok 4611686018427387904 ∧
    evalConstBitCall .shr I64_MIN 63 = .ok (-1) ∧
    evalConstBitCall .shr I64_MAX 62 = .ok 1 ∧
    evalConstBitCall .bitXor I64_MIN I64_MAX = .ok (-1) ∧
    evalConstBitCall .bitAnd I64_MIN I64_MAX = .ok 0 ∧
    evalConstBitCall .bitOr I64_MIN I64_MAX = .ok (-1) := by
  decide

/-- Witness 5: SCCP `sccpEvalI64` positive and fail-closed boundary witnesses. -/
theorem witness_5_sccp_eval_i64_boundaries :
    sccpEvalI64 .add I62_SAFE I62_SAFE = some (I64_MAX - 1) ∧
    sccpEvalI64 .add (I62_SAFE + 1) 1 = none ∧
    sccpEvalI64 .sub (-I62_SAFE) I62_SAFE = some (I64_MIN + 2) ∧
    sccpEvalI64 .mul 3037000499 3037000499 = some 9223372030926249001 ∧
    sccpEvalI64 .mul 3037000500 3037000500 = none ∧
    sccpEvalI64 .mul I64_MIN 0 = some 0 ∧
    sccpEvalI64 .mul I64_MIN 1 = none ∧
    sccpEvalI64 .tdiv (-7) 2 = some (-3) ∧
    sccpEvalI64 .tmod (-7) 2 = some (-1) ∧
    sccpEvalI64 .tdiv I64_MIN (-1) = none := by
  decide

/-- Executable check helper for `witness_6_ir_const_fold_safe_vs_overflow`:
    constant-folding rewrite preserves exact BigInt semantics on valid `i64`
    arithmetic and leaves overflowing operations unfolded for BigInt promotion. -/
def checkIrFoldWitness6 : Bool :=
  let kmap : Nat → Option Int := fun r =>
    if r == 0 then some I64_MAX else if r == 1 then some 1 else none
  let rf : RegFile := fun r =>
    if r == 0 then I64_MAX else if r == 1 then 1 else 0
  let safeInst : IrInst := .binop 2 .sub 0 1
  let ovInst : IrInst := .binop 3 .add 0 1
  (foldIrInst kmap safeInst == .constI64 2 (I64_MAX - 1)) &&
  (foldIrInst kmap ovInst == ovInst) &&
  match execIrInst rf (foldIrInst kmap safeInst), execIrInst rf safeInst with
  | .ok rf1, .ok rf2 => rf1 2 == rf2 2
  | _, _ => false

theorem witness_6_ir_const_fold_safe_vs_overflow :
    checkIrFoldWitness6 = true := by
  decide

end ZedVerify.ConstEvalOverflowExactSound

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.overflow_wrap_diverges_check_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.overflow_wrap_diverges_check_rejects

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.parseIntLitSigned_ok_iff_bigInt_inI64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.parseIntLitSigned_ok_iff_bigInt_inI64

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.parseIntLitSigned_rejects_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.parseIntLitSigned_rejects_overflow

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.inI64_ediv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.inI64_ediv_iff

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.inI64_shr_of_inI64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.inI64_shr_of_inI64

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalPowLoop_ok_implies_bigPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalPowLoop_ok_implies_bigPow

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalPowLoop_rejects_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalPowLoop_rejects_overflow

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstBinop_ok_implies_bigEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstBinop_ok_implies_bigEval

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstBinop_rejects_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstBinop_rejects_overflow

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstBitCall_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstBitCall_ok_iff

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.runConstMach_simulates_specEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.runConstMach_simulates_specEval

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstExpr_eq_specEvalExpr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstExpr_eq_specEvalExpr

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstExpr_exact_bigInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstExpr_exact_bigInt

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstExpr_rejects_bigInt_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstExpr_rejects_bigInt_overflow

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.evalConstDecls_exact_bigInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.evalConstDecls_exact_bigInt

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.sccpEvalI64_sound_bigInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.sccpEvalI64_sound_bigInt

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.sccpEvalI64_consistent_with_evalConstBinop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.sccpEvalI64_consistent_with_evalConstBinop

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.foldIrInst_preserves_bigInt_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.foldIrInst_preserves_bigInt_semantics

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.neg_ctrl_1_add_i64_max_plus_1_overflows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.neg_ctrl_1_add_i64_max_plus_1_overflows

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.neg_ctrl_15_fused_neg_i64_min_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.neg_ctrl_15_fused_neg_i64_min_necessary

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.neg_ctrl_16_pow_unabs_guard_misses_negative_acc_step' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.neg_ctrl_16_pow_unabs_guard_misses_negative_acc_step

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.witness_1_all_four_radices_boundary_literals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.witness_1_all_four_radices_boundary_literals

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.witness_3_sequential_const_decls_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.witness_3_sequential_const_decls_exact

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.witness_5_sccp_eval_i64_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.witness_5_sccp_eval_i64_boundaries

/-- info: 'ZedVerify.ConstEvalOverflowExactSound.witness_6_ir_const_fold_safe_vs_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstEvalOverflowExactSound.witness_6_ir_const_fold_safe_vs_overflow
