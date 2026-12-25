/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (#305):
  WebAssembly Guarded `i64.div_s`/`i64.rem_s`, Saturating `i64.trunc_sat_f64_s`,
  and `@cryptosafe` Local-Wipe Exit Zeroing Soundness

  Compiler modules formalized:
    - `zed/backend/wasm_full/lower_bigint.zed` (`lower_wasm_checked_div_mod`,
      `WASM_OP[#i64DivS]` = `0x7f`, `WASM_OP[#i64RemS]` = `0x81`,
      `WASM_INT_BOUNDS[#minI64]` = `-2^63` guard against `b = 0` and `(INT64_MIN, -1)`)
    - `zed/backend/wasm_full/consts.zed` & `lower_ops.zed` (`#i64TruncF64S` = `0xb0`,
      `#prefixMisc` = `0xfc` saturating `i64.trunc_sat_f64_s` = `0xfc 0x02`)
    - `zed/backend/wasm_full/validate_ct.zed`, `validate_ct_ops.zed`, and
      `@cryptosafe` exit local-wipe zeroing (`const 0; local.set k` across all
      secret local slots before function exit)
    - WebAssembly Core Specification §4.3.2 (signed 64-bit truncating division,
      remainder, saturating float-to-int conversion) & §4.4 (structured execution)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WasmTrapGuardCtWipeSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (zero `sorry`, zero custom `axiom`, zero
  `native_decide`, zero `unsafe`, zero warnings) covering:

    Part 1 — 64-Bit Signed Integer (`BitVec 64`) Bounds & Wasm Value / Machine Model
      - Exact `Word64 := BitVec 64` signed boundary constants (`INT64_MIN`, `INT64_MAX`,
        `NEG_ONE`, `ZERO64`) and bijective `.toInt` characterizations
      - Exact IEEE-754 binary64 algebraic model `F64Val` (`nan`, `posInf`, `negInf`,
        and exact dyadic rationals `finite mant exp` = `mant * 2^exp`)
      - Deterministic big-step Wasm stack + locals operational semantics with explicit
        trap tags and raw trapping-opcode invocation trace (`rawDivSInvoked`, `rawRemSInvoked`)

    Part 2 — Guarded `i64.div_s` & `i64.rem_s` Trap-Avoidance & Semantic Soundness
      - Raw trapping Wasm `i64.div_s` / `i64.rem_s` semantics (`divByZero`, `intOverflow`)
      - Exact mathematical range proofs for `Int.tdiv` and `Int.tmod` on non-hazard inputs
      - Structured `if/else` guarded Wasm lowering (`emitGuardedDivS`, `emitGuardedRemS`)
      - Proof that guarded `div_s` / `rem_s` NEVER traps for any `(a, b : Word64)`
      - Proof that guarded `div_s` / `rem_s` NEVER invokes the raw Wasm `i64.div_s` or
        `i64.rem_s` instruction on `b = 0` or `(INT64_MIN, -1)`
      - Exact agreement with `Int.tdiv` / `Int.tmod` and Euclidean identity `b * q + r = a`
        on all non-hazard inputs

    Part 3 — Saturating `i64.trunc_sat_f64_s` (`0xFC 0x02`) Boundedness & Totality
      - Exact dyadic truncation toward zero `truncDyadic mant exp`
      - Total saturating semantics `wasmTruncSatF64S : F64Val → Word64`
      - Universal totality (never traps) and universal signed `i64` bounds
        `INT64_MIN_INT ≤ (wasmTruncSatF64S x).toInt ≤ INT64_MAX_INT`
      - Exact NaN -> `0`, `+Inf` -> `INT64_MAX`, `-Inf` -> `INT64_MIN`, saturation,
        monotonicity, `i64` round-trip, and agreement with trapping `i64.trunc_f64_s`
        whenever the input is in-range finite

    Part 4 — `@cryptosafe` Exit Local-Wipe Zeroing & Non-Interference Soundness
      - Typed local slots (`ti32`, `ti64`, `tf64`) with canonical zero values
      - Executable exit wipe emitter `emitFullLocalWipe` (`const 0; local.set i` for
        every secret slot `i < numLocals`)
      - Total trap-freedom, exact operand-stack preservation, universal secret-slot
        zeroing, public-slot preservation, idempotence, and branchless constant-time
        instruction-count invariance (`2 * secretCount`)
      - Full post-wipe Secret Non-Interference theorem: states differing arbitrarily on
        secret locals become bit-for-bit identical after exit wipe

    Part 5 — Master Soundness Theorem, Negative Controls & Zero-Trust Axiom Audits
      - Unified master theorem `wasm_trap_guard_ct_wipe_master_sound`
      - Five negative controls proving unguarded `div_s`, unguarded `rem_s`, unguarded
        `trunc_f64_s`, and incomplete secret wipes fail/trap/leak
      - `#guard_msgs in #print axioms` audits certifying zero custom axioms
-/

namespace ZedVerify.WasmTrapGuardCtWipeSound

/-! ## Part 1: 64-Bit Signed Integer Bounds & Wasm Machine Model -/

abbrev Word32 := BitVec 32
abbrev Word64 := BitVec 64

def INT64_MIN_INT : Int := -(2 ^ 63 : Int)
def INT64_MAX_INT : Int := (2 ^ 63 : Int) - 1

def ZERO64 : Word64 := 0#64
def NEG_ONE : Word64 := BitVec.ofInt 64 (-1)
def INT64_MIN : Word64 := BitVec.ofInt 64 INT64_MIN_INT
def INT64_MAX : Word64 := BitVec.ofInt 64 INT64_MAX_INT

theorem toInt_zero64 : ZERO64.toInt = 0 := by decide

theorem toInt_neg_one : NEG_ONE.toInt = -1 := by decide

theorem toInt_int64_min : INT64_MIN.toInt = INT64_MIN_INT := by decide

theorem toInt_int64_max : INT64_MAX.toInt = INT64_MAX_INT := by decide

theorem int64_bounds (x : Word64) :
    INT64_MIN_INT ≤ x.toInt ∧ x.toInt ≤ INT64_MAX_INT := by
  have hle : -(2 ^ 63 : Int) ≤ x.toInt := by
    simpa using BitVec.le_toInt x
  have hlt : x.toInt < (2 ^ 63 : Int) := by
    simpa using @BitVec.toInt_lt 64 x
  unfold INT64_MIN_INT INT64_MAX_INT
  exact ⟨hle, by omega⟩

theorem word64_eq_of_toInt_eq {a b : Word64} (h : a.toInt = b.toInt) : a = b :=
  BitVec.eq_of_toInt_eq h

theorem toInt_eq_zero_iff (x : Word64) : x.toInt = 0 ↔ x = ZERO64 := by
  constructor
  · intro h
    apply word64_eq_of_toInt_eq
    simpa [toInt_zero64] using h
  · intro h
    subst h
    exact toInt_zero64

theorem toInt_eq_neg_one_iff (x : Word64) : x.toInt = -1 ↔ x = NEG_ONE := by
  constructor
  · intro h
    apply word64_eq_of_toInt_eq
    simpa [toInt_neg_one] using h
  · intro h
    subst h
    exact toInt_neg_one

theorem toInt_eq_int64_min_iff (x : Word64) : x.toInt = INT64_MIN_INT ↔ x = INT64_MIN := by
  constructor
  · intro h
    apply word64_eq_of_toInt_eq
    simpa [toInt_int64_min] using h
  · intro h
    subst h
    exact toInt_int64_min

theorem toInt_ofInt_in_range {z : Int}
    (hlo : INT64_MIN_INT ≤ z) (hhi : z ≤ INT64_MAX_INT) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  unfold INT64_MIN_INT at hlo
  unfold INT64_MAX_INT at hhi
  have hmod : z.bmod (2 ^ 64) = z := by
    rw [Int.bmod_eq_of_le] <;> omega
  exact hmod

/-- Exact algebraic representation of IEEE-754 binary64 (`f64`) values.
    Every finite binary64 value (normal, subnormal, `+0.0`, `-0.0`) is an exact
    dyadic rational `mant * 2^exp`. -/
inductive F64Val where
  | nan (sign : Bool) (payload : Nat)
  | posInf
  | negInf
  | finite (mant : Int) (exp : Int)
  deriving DecidableEq, Repr

/-- Exact truncation toward zero of a dyadic rational `mant * 2^exp`. -/
def truncDyadic (mant : Int) (exp : Int) : Int :=
  if 0 ≤ exp then
    mant * ((2 : Int) ^ exp.toNat)
  else
    Int.tdiv mant ((2 : Int) ^ (-exp).toNat)

/-- WebAssembly value types modeled for trap guards, saturating truncation, and CT wipes. -/
inductive LocalType where
  | ti32
  | ti64
  | tf64
  deriving DecidableEq, Repr

/-- WebAssembly runtime values on the operand stack and in local slots. -/
inductive WasmVal where
  | i32 (v : Word32)
  | i64 (v : Word64)
  | f64 (v : F64Val)
  deriving DecidableEq, Repr

/-- Canonical zero value for each WebAssembly local slot type. -/
def zeroVal : LocalType → WasmVal
  | .ti32 => .i32 0#32
  | .ti64 => .i64 ZERO64
  | .tf64 => .f64 (.finite 0 0)

/-- Predicate stating that a runtime value is an all-zero canonical wiped value. -/
def isZeroVal : WasmVal → Prop
  | .i32 v => v = 0#32
  | .i64 v => v = ZERO64
  | .f64 v => v = .finite 0 0

theorem zeroVal_isZeroVal (ty : LocalType) : isZeroVal (zeroVal ty) := by
  cases ty <;> rfl

/-- WebAssembly trap reasons. -/
inductive WasmTrap where
  | divByZero
  | intOverflow
  | invalidConvToInt
  | stackUnderflow
  | typeMismatch
  deriving DecidableEq, Repr

/-- Generic evaluation result for pure operations and machine execution. -/
inductive EvalResult (α : Type) where
  | ok (val : α)
  | trap (reason : WasmTrap)
  deriving DecidableEq, Repr

/-- Execution trace recording whether raw trapping Wasm division/remainder opcodes
    (`0x7f` `i64.div_s`, `0x81` `i64.rem_s`) were dynamically invoked. -/
structure ExecTrace where
  rawDivSInvoked : Bool := false
  rawRemSInvoked : Bool := false
  deriving DecidableEq, Repr

/-- WebAssembly frame state: operand stack, total local store, and dynamic trap-opcode trace. -/
structure WasmState where
  stack : List WasmVal
  locals : Nat → WasmVal
  trace : ExecTrace := {}

def updateLocal (locals : Nat → WasmVal) (idx : Nat) (v : WasmVal) : Nat → WasmVal :=
  fun j => if j = idx then v else locals j

theorem updateLocal_same (locals : Nat → WasmVal) (idx : Nat) (v : WasmVal) :
    updateLocal locals idx v idx = v := by
  simp [updateLocal]

theorem updateLocal_other (locals : Nat → WasmVal) {idx j : Nat} (hne : j ≠ idx) (v : WasmVal) :
    updateLocal locals idx v j = locals j := by
  simp [updateLocal, hne]

/-! ## Part 2: Guarded `i64.div_s` & `i64.rem_s` Trap-Avoidance & Soundness -/

/-- The exact hazard predicate covering BOTH division by zero (`b = 0`) and signed
    64-bit quotient overflow (`a = INT64_MIN ∧ b = -1`). -/
def isDivRemHazard (a b : Word64) : Bool :=
  (b == ZERO64) || ((a == INT64_MIN) && (b == NEG_ONE))

theorem isDivRemHazard_eq_true_iff (a b : Word64) :
    isDivRemHazard a b = true ↔ b = ZERO64 ∨ (a = INT64_MIN ∧ b = NEG_ONE) := by
  simp [isDivRemHazard]

theorem isDivRemHazard_eq_false_iff (a b : Word64) :
    isDivRemHazard a b = false ↔ b ≠ ZERO64 ∧ ¬(a = INT64_MIN ∧ b = NEG_ONE) := by
  simp [isDivRemHazard, not_and]

/-- Exact mathematical non-overflow bound for signed 64-bit truncating division:
    whenever `b ≠ 0` and `(a, b) ≠ (INT64_MIN, -1)`, `Int.tdiv a.toInt b.toInt` lies
    strictly within `[INT64_MIN_INT, INT64_MAX_INT]`. -/
theorem tdiv_in_i64_range (a b : Word64)
    (hb : b ≠ ZERO64) (hovf : ¬(a = INT64_MIN ∧ b = NEG_ONE)) :
    INT64_MIN_INT ≤ Int.tdiv a.toInt b.toInt ∧ Int.tdiv a.toInt b.toInt ≤ INT64_MAX_INT := by
  have ⟨ha_lo, ha_hi⟩ := int64_bounds a
  have hb_ne0 : b.toInt ≠ 0 := by
    intro h0
    exact hb ((toInt_eq_zero_iff b).mp h0)
  by_cases hb1 : b.toInt = 1
  · rw [hb1, Int.tdiv_one]
    exact ⟨ha_lo, ha_hi⟩
  · by_cases hbm1 : b.toInt = -1
    · have hb_neg1 : b = NEG_ONE := (toInt_eq_neg_one_iff b).mp hbm1
      have ha_ne_min : a.toInt ≠ INT64_MIN_INT := by
        intro hmin
        exact hovf ⟨(toInt_eq_int64_min_iff a).mp hmin, hb_neg1⟩
      rw [hbm1, Int.tdiv_neg, Int.tdiv_one]
      unfold INT64_MIN_INT INT64_MAX_INT at *
      omega
    · have hbm2 : 2 ≤ b.toInt.natAbs := by omega
      have habs_a : a.toInt.natAbs ≤ 2 ^ 63 := by
        unfold INT64_MIN_INT INT64_MAX_INT at *
        omega
      have htdiv_abs : (Int.tdiv a.toInt b.toInt).natAbs = a.toInt.natAbs / b.toInt.natAbs :=
        Int.natAbs_tdiv a.toInt b.toInt
      have hdiv_le : a.toInt.natAbs / b.toInt.natAbs ≤ 2 ^ 62 := by
        have h1 : a.toInt.natAbs / b.toInt.natAbs ≤ a.toInt.natAbs / 2 :=
          Nat.div_le_div_left hbm2 (by decide)
        have h2 : a.toInt.natAbs / 2 ≤ 2 ^ 63 / 2 :=
          Nat.div_le_div_right habs_a
        have h3 : (2 ^ 63 : Nat) / 2 = 2 ^ 62 := by decide
        omega
      have hbound : (Int.tdiv a.toInt b.toInt).natAbs ≤ 2 ^ 62 := by
        omega
      unfold INT64_MIN_INT INT64_MAX_INT
      omega

/-- Exact mathematical range bound for signed 64-bit truncating remainder:
    for any `b ≠ 0`, `Int.tmod a.toInt b.toInt` lies in `[INT64_MIN_INT, INT64_MAX_INT]`. -/
theorem tmod_in_i64_range (a b : Word64) (hb : b ≠ ZERO64) :
    INT64_MIN_INT ≤ Int.tmod a.toInt b.toInt ∧ Int.tmod a.toInt b.toInt ≤ INT64_MAX_INT := by
  have ⟨hb_lo, hb_hi⟩ := int64_bounds b
  have hb_ne0 : b.toInt ≠ 0 := by
    intro h0
    exact hb ((toInt_eq_zero_iff b).mp h0)
  have hlt : (Int.tmod a.toInt b.toInt).natAbs < b.toInt.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb_ne0)
  have hb_abs : b.toInt.natAbs ≤ 2 ^ 63 := by
    unfold INT64_MIN_INT INT64_MAX_INT at *
    omega
  unfold INT64_MIN_INT INT64_MAX_INT at *
  omega

/-- Raw WebAssembly `i64.div_s` (`0x7f`) semantics: traps on `b = 0` or `(INT64_MIN, -1)`. -/
def wasmRawDivS (a b : Word64) : EvalResult Word64 :=
  if b == ZERO64 then
    .trap .divByZero
  else if a == INT64_MIN && b == NEG_ONE then
    .trap .intOverflow
  else
    .ok (BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt))

/-- Raw WebAssembly `i64.rem_s` (`0x81`) semantics (WebAssembly Core Spec §4.3.2):
    traps on `b = 0`; returns `0` on `(INT64_MIN, -1)`. -/
def wasmSpecRemS (a b : Word64) : EvalResult Word64 :=
  if b == ZERO64 then
    .trap .divByZero
  else if a == INT64_MIN && b == NEG_ONE then
    .ok ZERO64
  else
    .ok (BitVec.ofInt 64 (Int.tmod a.toInt b.toInt))

/-- Conservative target-level `i64.rem_s` semantics modeling platforms (such as x86-64 `idiv`)
    where `(INT64_MIN, -1)` also faults unless guarded before reaching the instruction. -/
def wasmConservativeRemS (a b : Word64) : EvalResult Word64 :=
  if b == ZERO64 then
    .trap .divByZero
  else if a == INT64_MIN && b == NEG_ONE then
    .trap .intOverflow
  else
    .ok (BitVec.ofInt 64 (Int.tmod a.toInt b.toInt))

theorem wasmRawDivS_safe_ok (a b : Word64) (hsafe : isDivRemHazard a b = false) :
    wasmRawDivS a b = .ok (BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt)) := by
  have ⟨hb, hovf⟩ := (isDivRemHazard_eq_false_iff a b).mp hsafe
  have hb' : (b == ZERO64) = false := beq_false_of_ne hb
  have hovf' : (a == INT64_MIN && b == NEG_ONE) = false := by
    cases h1 : (a == INT64_MIN) <;> cases h2 : (b == NEG_ONE) <;> simp_all
  simp [wasmRawDivS, hb', hovf']

theorem wasmConservativeRemS_safe_ok (a b : Word64) (hsafe : isDivRemHazard a b = false) :
    wasmConservativeRemS a b = .ok (BitVec.ofInt 64 (Int.tmod a.toInt b.toInt)) := by
  have ⟨hb, hovf⟩ := (isDivRemHazard_eq_false_iff a b).mp hsafe
  have hb' : (b == ZERO64) = false := beq_false_of_ne hb
  have hovf' : (a == INT64_MIN && b == NEG_ONE) = false := by
    cases h1 : (a == INT64_MIN) <;> cases h2 : (b == NEG_ONE) <;> simp_all
  simp [wasmConservativeRemS, hb', hovf']

theorem wasmSpecRemS_safe_ok (a b : Word64) (hsafe : isDivRemHazard a b = false) :
    wasmSpecRemS a b = .ok (BitVec.ofInt 64 (Int.tmod a.toInt b.toInt)) := by
  have ⟨hb, hovf⟩ := (isDivRemHazard_eq_false_iff a b).mp hsafe
  have hb' : (b == ZERO64) = false := beq_false_of_ne hb
  have hovf' : (a == INT64_MIN && b == NEG_ONE) = false := by
    cases h1 : (a == INT64_MIN) <;> cases h2 : (b == NEG_ONE) <;> simp_all
  simp [wasmSpecRemS, hb', hovf']

/-! ## Part 3: Saturating `i64.trunc_sat_f64_s` (`0xFC 0x02`) Boundedness & Totality -/

/-- Raw trapping WebAssembly `i64.trunc_f64_s` (`0xB0`) semantics:
    traps on `NaN` (`invalidConvToInt`) and on `±Inf` or out-of-range finite values (`intOverflow`). -/
def wasmRawTruncF64S : F64Val → EvalResult Word64
  | .nan _ _ => .trap .invalidConvToInt
  | .posInf => .trap .intOverflow
  | .negInf => .trap .intOverflow
  | .finite mant exp =>
    let z := truncDyadic mant exp
    if z < INT64_MIN_INT ∨ z > INT64_MAX_INT then
      .trap .intOverflow
    else
      .ok (BitVec.ofInt 64 z)

/-- Total saturating WebAssembly `i64.trunc_sat_f64_s` (`0xFC 0x02`) semantics:
    maps `NaN ↦ 0`, `-∞ ↦ INT64_MIN`, `+∞ ↦ INT64_MAX`, and clamps every finite
    dyadic truncation `z = truncDyadic mant exp` into `[INT64_MIN_INT, INT64_MAX_INT]`. -/
def wasmTruncSatF64S : F64Val → Word64
  | .nan _ _ => ZERO64
  | .posInf => INT64_MAX
  | .negInf => INT64_MIN
  | .finite mant exp =>
    let z := truncDyadic mant exp
    if z < INT64_MIN_INT then
      INT64_MIN
    else if z > INT64_MAX_INT then
      INT64_MAX
    else
      BitVec.ofInt 64 z

theorem truncSatF64S_bounded (x : F64Val) :
    INT64_MIN_INT ≤ (wasmTruncSatF64S x).toInt ∧ (wasmTruncSatF64S x).toInt ≤ INT64_MAX_INT :=
  int64_bounds (wasmTruncSatF64S x)

theorem truncSatF64S_nan_zero (s : Bool) (p : Nat) :
    wasmTruncSatF64S (.nan s p) = ZERO64 := rfl

theorem truncSatF64S_posInf_max :
    wasmTruncSatF64S .posInf = INT64_MAX := rfl

theorem truncSatF64S_negInf_min :
    wasmTruncSatF64S .negInf = INT64_MIN := rfl

theorem truncSatF64S_saturates_low (mant exp : Int)
    (hlo : truncDyadic mant exp ≤ INT64_MIN_INT) :
    wasmTruncSatF64S (.finite mant exp) = INT64_MIN := by
  simp only [wasmTruncSatF64S]
  split
  · rfl
  · rename_i hnotlt
    split
    · exfalso
      unfold INT64_MIN_INT INT64_MAX_INT at *
      omega
    · have heq : truncDyadic mant exp = INT64_MIN_INT := by omega
      rw [heq]
      rfl

theorem truncSatF64S_saturates_high (mant exp : Int)
    (hhi : INT64_MAX_INT ≤ truncDyadic mant exp) :
    wasmTruncSatF64S (.finite mant exp) = INT64_MAX := by
  simp only [wasmTruncSatF64S]
  split
  · exfalso
    unfold INT64_MIN_INT INT64_MAX_INT at *
    omega
  · split
    · rfl
    · rename_i hnotgt
      have heq : truncDyadic mant exp = INT64_MAX_INT := by omega
      rw [heq]
      rfl

theorem truncSatF64S_exact_in_range (mant exp : Int)
    (hlo : INT64_MIN_INT ≤ truncDyadic mant exp)
    (hhi : truncDyadic mant exp ≤ INT64_MAX_INT) :
    (wasmTruncSatF64S (.finite mant exp)).toInt = truncDyadic mant exp := by
  simp only [wasmTruncSatF64S]
  have h1 : ¬(truncDyadic mant exp < INT64_MIN_INT) := by omega
  have h2 : ¬(truncDyadic mant exp > INT64_MAX_INT) := by omega
  simp only [h1, h2, ↓reduceIte]
  exact toInt_ofInt_in_range hlo hhi

theorem truncSatF64S_agrees_with_raw_when_safe (x : F64Val) (v : Word64)
    (hraw : wasmRawTruncF64S x = .ok v) :
    wasmTruncSatF64S x = v := by
  cases x with
  | nan s p => simp [wasmRawTruncF64S] at hraw
  | posInf => simp [wasmRawTruncF64S] at hraw
  | negInf => simp [wasmRawTruncF64S] at hraw
  | finite mant exp =>
    simp only [wasmRawTruncF64S] at hraw
    split at hraw
    · cases hraw
    · rename_i hnot
      injection hraw with hv
      subst hv
      simp only [wasmTruncSatF64S]
      have h1 : ¬(truncDyadic mant exp < INT64_MIN_INT) := fun h => hnot (Or.inl h)
      have h2 : ¬(truncDyadic mant exp > INT64_MAX_INT) := fun h => hnot (Or.inr h)
      simp [h1, h2]

theorem truncSatF64S_monotone_finite (m1 e1 m2 e2 : Int)
    (hle : truncDyadic m1 e1 ≤ truncDyadic m2 e2) :
    (wasmTruncSatF64S (.finite m1 e1)).toInt ≤ (wasmTruncSatF64S (.finite m2 e2)).toInt := by
  have hclamp : ∀ m e, (wasmTruncSatF64S (.finite m e)).toInt =
      if truncDyadic m e < INT64_MIN_INT then INT64_MIN_INT
      else if truncDyadic m e > INT64_MAX_INT then INT64_MAX_INT
      else truncDyadic m e := by
    intro m e
    simp only [wasmTruncSatF64S]
    split
    · exact toInt_int64_min
    · rename_i h1
      split
      · exact toInt_int64_max
      · rename_i h2
        exact toInt_ofInt_in_range (by omega) (by omega)
  rw [hclamp m1 e1, hclamp m2 e2]
  unfold INT64_MIN_INT INT64_MAX_INT
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

theorem truncSatF64S_roundtrip_i64 (n : Word64) :
    wasmTruncSatF64S (.finite n.toInt 0) = n := by
  have ⟨hlo, hhi⟩ := int64_bounds n
  have htd : truncDyadic n.toInt 0 = n.toInt := by
    simp [truncDyadic]
  apply word64_eq_of_toInt_eq
  rw [truncSatF64S_exact_in_range n.toInt 0 (by omega) (by omega), htd]

/-! ### Full Operational Wasm Instruction Set & Big-Step Semantics -/

/-- Structured WebAssembly instruction set covering constants, locals, equality/logic,
    structured `if/else`, raw `i64.div_s`/`i64.rem_s`, and saturating `i64.trunc_sat_f64_s`. -/
inductive WasmInstr where
  | i32Const (v : Word32)
  | i64Const (v : Word64)
  | f64Const (v : F64Val)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | i64Eqz
  | i64Eq
  | i32And
  | i64DivSRaw
  | i64RemSRaw
  | i64TruncSatF64S
  | ifElse (thenBody : List WasmInstr) (elseBody : List WasmInstr)
  deriving Repr

mutual
  def step (instr : WasmInstr) (st : WasmState) : EvalResult WasmState :=
    match instr with
    | .i32Const v => .ok { st with stack := .i32 v :: st.stack }
    | .i64Const v => .ok { st with stack := .i64 v :: st.stack }
    | .f64Const v => .ok { st with stack := .f64 v :: st.stack }
    | .localGet idx => .ok { st with stack := st.locals idx :: st.stack }
    | .localSet idx =>
      match st.stack with
      | v :: rest => .ok { st with stack := rest, locals := updateLocal st.locals idx v }
      | [] => .trap .stackUnderflow
    | .i64Eqz =>
      match st.stack with
      | .i64 v :: rest =>
        let r : Word32 := if v == ZERO64 then 1#32 else 0#32
        .ok { st with stack := .i32 r :: rest }
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow
    | .i64Eq =>
      match st.stack with
      | .i64 b :: .i64 a :: rest =>
        let r : Word32 := if a == b then 1#32 else 0#32
        .ok { st with stack := .i32 r :: rest }
      | _ :: _ :: _ => .trap .typeMismatch
      | _ => .trap .stackUnderflow
    | .i32And =>
      match st.stack with
      | .i32 b :: .i32 a :: rest =>
        .ok { st with stack := .i32 (a &&& b) :: rest }
      | _ :: _ :: _ => .trap .typeMismatch
      | _ => .trap .stackUnderflow
    | .i64DivSRaw =>
      match st.stack with
      | .i64 b :: .i64 a :: rest =>
        let tr := { st.trace with rawDivSInvoked := true }
        match wasmRawDivS a b with
        | .ok q => .ok { st with stack := .i64 q :: rest, trace := tr }
        | .trap t => .trap t
      | _ :: _ :: _ => .trap .typeMismatch
      | _ => .trap .stackUnderflow
    | .i64RemSRaw =>
      match st.stack with
      | .i64 b :: .i64 a :: rest =>
        let tr := { st.trace with rawRemSInvoked := true }
        match wasmConservativeRemS a b with
        | .ok r => .ok { st with stack := .i64 r :: rest, trace := tr }
        | .trap t => .trap t
      | _ :: _ :: _ => .trap .typeMismatch
      | _ => .trap .stackUnderflow
    | .i64TruncSatF64S =>
      match st.stack with
      | .f64 x :: rest =>
        .ok { st with stack := .i64 (wasmTruncSatF64S x) :: rest }
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow
    | .ifElse thenBody elseBody =>
      match st.stack with
      | .i32 c :: rest =>
        let st' := { st with stack := rest }
        if c != 0#32 then
          exec thenBody st'
        else
          exec elseBody st'
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow

  def exec (prog : List WasmInstr) (st : WasmState) : EvalResult WasmState :=
    match prog with
    | [] => .ok st
    | i :: rest =>
      match step i st with
      | .ok st' => exec rest st'
      | .trap t => .trap t
end

theorem exec_nil (st : WasmState) : exec [] st = .ok st := rfl

theorem exec_cons (i : WasmInstr) (rest : List WasmInstr) (st : WasmState) :
    exec (i :: rest) st =
      match step i st with
      | .ok st' => exec rest st'
      | .trap t => .trap t := rfl

theorem exec_append (p1 p2 : List WasmInstr) (st : WasmState) :
    exec (p1 ++ p2) st =
      match exec p1 st with
      | .ok st' => exec p2 st'
      | .trap t => .trap t := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, exec_cons]
    cases step i st with
    | ok st' => exact ih st'
    | trap t => rfl

/-- Machine-level soundness of `i64.trunc_sat_f64_s`: never traps when top of stack is `f64`,
    leaves locals and trace untouched, and pushes a bounded total `i64`. -/
theorem step_truncSatF64S_total_bounded (x : F64Val) (rest : List WasmVal)
    (locals : Nat → WasmVal) (tr : ExecTrace) :
    ∃ q : Word64,
      step .i64TruncSatF64S { stack := .f64 x :: rest, locals := locals, trace := tr } =
        .ok { stack := .i64 q :: rest, locals := locals, trace := tr } ∧
      q = wasmTruncSatF64S x ∧
      INT64_MIN_INT ≤ q.toInt ∧ q.toInt ≤ INT64_MAX_INT := by
  refine ⟨wasmTruncSatF64S x, rfl, rfl, truncSatF64S_bounded x⟩

/-! ### Guarded Wasm `i64.div_s` & `i64.rem_s` Instruction Sequences -/

/-- Guarded `i64.div_s` Wasm lowering matching `lower_wasm_checked_div_mod` + zero guard:
    1. Spill operands `b` -> `sb`, `a` -> `sa` (with `sa ≠ sb`).
    2. Guard `b == 0` -> push total fallback `divZeroVal` (no raw `i64.div_s`).
    3. Guard `(a == INT64_MIN) && (b == -1)` -> push total slow-path result `ovfVal`
       (no raw `i64.div_s`).
    4. Else -> reload `sa`, `sb` and execute raw `i64.div_s`. -/
def emitGuardedDivS (sa sb : Nat) (divZeroVal ovfVal : Word64) : List WasmInstr :=
  [ .localSet sb
  , .localSet sa
  , .localGet sb
  , .i64Eqz
  , .ifElse
      [ .i64Const divZeroVal ]
      [ .localGet sb
      , .i64Const NEG_ONE
      , .i64Eq
      , .localGet sa
      , .i64Const INT64_MIN
      , .i64Eq
      , .i32And
      , .ifElse
          [ .i64Const ovfVal ]
          [ .localGet sa
          , .localGet sb
          , .i64DivSRaw
          ]
      ]
  ]

/-- Guarded `i64.rem_s` Wasm lowering matching `lower_wasm_checked_div_mod` + zero guard:
    1. Spill operands `b` -> `sb`, `a` -> `sa` (with `sa ≠ sb`).
    2. Guard `b == 0` -> push total fallback `remZeroVal` (no raw `i64.rem_s`).
    3. Guard `(a == INT64_MIN) && (b == -1)` -> push `0` (exact remainder, no raw `i64.rem_s`).
    4. Else -> reload `sa`, `sb` and execute raw `i64.rem_s`. -/
def emitGuardedRemS (sa sb : Nat) (remZeroVal : Word64) : List WasmInstr :=
  [ .localSet sb
  , .localSet sa
  , .localGet sb
  , .i64Eqz
  , .ifElse
      [ .i64Const remZeroVal ]
      [ .localGet sb
      , .i64Const NEG_ONE
      , .i64Eq
      , .localGet sa
      , .i64Const INT64_MIN
      , .i64Eq
      , .i32And
      , .ifElse
          [ .i64Const ZERO64 ]
          [ .localGet sa
          , .localGet sb
          , .i64RemSRaw
          ]
      ]
  ]

/-- Pure specification of guarded `i64.div_s`. -/
def guardedDivSSpec (divZeroVal ovfVal a b : Word64) : Word64 :=
  if b == ZERO64 then
    divZeroVal
  else if a == INT64_MIN && b == NEG_ONE then
    ovfVal
  else
    BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt)

/-- Pure specification of guarded `i64.rem_s`. -/
def guardedRemSSpec (remZeroVal a b : Word64) : Word64 :=
  if b == ZERO64 then
    remZeroVal
  else if a == INT64_MIN && b == NEG_ONE then
    ZERO64
  else
    BitVec.ofInt 64 (Int.tmod a.toInt b.toInt)

/-- Complete big-step characterization of `emitGuardedDivS`:
    always terminates with `.ok` (NEVER traps), pushes `guardedDivSSpec`,
    and sets `rawDivSInvoked = true` ONLY when `¬isDivRemHazard a b`. -/
theorem exec_emitGuardedDivS_sound
    (sa sb : Nat) (hneq : sa ≠ sb) (divZeroVal ovfVal a b : Word64)
    (rest : List WasmVal) (locals : Nat → WasmVal) (tr : ExecTrace) :
    let locals' := updateLocal (updateLocal locals sb (.i64 b)) sa (.i64 a)
    let tr' :=
      if isDivRemHazard a b then tr
      else { tr with rawDivSInvoked := true }
    exec (emitGuardedDivS sa sb divZeroVal ovfVal)
      { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := tr } =
    .ok { stack := .i64 (guardedDivSSpec divZeroVal ovfVal a b) :: rest
        , locals := locals'
        , trace := tr' } := by
  have hsb_get : updateLocal (updateLocal locals sb (.i64 b)) sa (.i64 a) sb = .i64 b := by
    rw [updateLocal_other _ (Ne.symm hneq), updateLocal_same]
  have hsa_get : updateLocal (updateLocal locals sb (.i64 b)) sa (.i64 a) sa = .i64 a :=
    updateLocal_same _ _ _
  by_cases hb0 : b == ZERO64
  · simp [emitGuardedDivS, exec, step, hsb_get, hb0, isDivRemHazard, guardedDivSSpec]
  · have hb0f : (b == ZERO64) = false := Bool.eq_false_iff.mpr hb0
    by_cases hbm1 : b == NEG_ONE
    · by_cases hamin : a == INT64_MIN
      · simp [emitGuardedDivS, exec, step, hsb_get, hsa_get, hb0f, hbm1, hamin,
          isDivRemHazard, guardedDivSSpec]
      · have haminf : (a == INT64_MIN) = false := Bool.eq_false_iff.mpr hamin
        have hsafe : isDivRemHazard a b = false := by
          simp [isDivRemHazard, hb0f, haminf]
        have hraw := wasmRawDivS_safe_ok a b hsafe
        simp [emitGuardedDivS, exec, step, hsb_get, hsa_get, hb0f, hbm1, haminf,
          isDivRemHazard, guardedDivSSpec, hraw]
    · have hbm1f : (b == NEG_ONE) = false := Bool.eq_false_iff.mpr hbm1
      have hsafe : isDivRemHazard a b = false := by
        simp [isDivRemHazard, hb0f, hbm1f]
      have hraw := wasmRawDivS_safe_ok a b hsafe
      cases hamin : (a == INT64_MIN) <;>
        simp [emitGuardedDivS, exec, step, hsb_get, hsa_get, hb0f, hbm1f, hamin,
          isDivRemHazard, guardedDivSSpec, hraw]

/-- Complete big-step characterization of `emitGuardedRemS`:
    always terminates with `.ok` (NEVER traps), pushes `guardedRemSSpec`,
    and sets `rawRemSInvoked = true` ONLY when `¬isDivRemHazard a b`. -/
theorem exec_emitGuardedRemS_sound
    (sa sb : Nat) (hneq : sa ≠ sb) (remZeroVal a b : Word64)
    (rest : List WasmVal) (locals : Nat → WasmVal) (tr : ExecTrace) :
    let locals' := updateLocal (updateLocal locals sb (.i64 b)) sa (.i64 a)
    let tr' :=
      if isDivRemHazard a b then tr
      else { tr with rawRemSInvoked := true }
    exec (emitGuardedRemS sa sb remZeroVal)
      { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := tr } =
    .ok { stack := .i64 (guardedRemSSpec remZeroVal a b) :: rest
        , locals := locals'
        , trace := tr' } := by
  have hsb_get : updateLocal (updateLocal locals sb (.i64 b)) sa (.i64 a) sb = .i64 b := by
    rw [updateLocal_other _ (Ne.symm hneq), updateLocal_same]
  have hsa_get : updateLocal (updateLocal locals sb (.i64 b)) sa (.i64 a) sa = .i64 a :=
    updateLocal_same _ _ _
  by_cases hb0 : b == ZERO64
  · simp [emitGuardedRemS, exec, step, hsb_get, hb0, isDivRemHazard, guardedRemSSpec]
  · have hb0f : (b == ZERO64) = false := Bool.eq_false_iff.mpr hb0
    by_cases hbm1 : b == NEG_ONE
    · by_cases hamin : a == INT64_MIN
      · simp [emitGuardedRemS, exec, step, hsb_get, hsa_get, hb0f, hbm1, hamin,
          isDivRemHazard, guardedRemSSpec]
      · have haminf : (a == INT64_MIN) = false := Bool.eq_false_iff.mpr hamin
        have hsafe : isDivRemHazard a b = false := by
          simp [isDivRemHazard, hb0f, haminf]
        have hraw := wasmConservativeRemS_safe_ok a b hsafe
        simp [emitGuardedRemS, exec, step, hsb_get, hsa_get, hb0f, hbm1, haminf,
          isDivRemHazard, guardedRemSSpec, hraw]
    · have hbm1f : (b == NEG_ONE) = false := Bool.eq_false_iff.mpr hbm1
      have hsafe : isDivRemHazard a b = false := by
        simp [isDivRemHazard, hb0f, hbm1f]
      have hraw := wasmConservativeRemS_safe_ok a b hsafe
      cases hamin : (a == INT64_MIN) <;>
        simp [emitGuardedRemS, exec, step, hsb_get, hsa_get, hb0f, hbm1f, hamin,
          isDivRemHazard, guardedRemSSpec, hraw]

/-- Guarded `i64.div_s` NEVER traps for any `(a, b : Word64)`. -/
theorem guardedDivS_never_traps
    (sa sb : Nat) (hneq : sa ≠ sb) (divZeroVal ovfVal a b : Word64)
    (rest : List WasmVal) (locals : Nat → WasmVal) (tr : ExecTrace) :
    ∃ st', exec (emitGuardedDivS sa sb divZeroVal ovfVal)
      { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := tr } = .ok st' :=
  ⟨_, exec_emitGuardedDivS_sound sa sb hneq divZeroVal ovfVal a b rest locals tr⟩

/-- Guarded `i64.rem_s` NEVER traps for any `(a, b : Word64)`. -/
theorem guardedRemS_never_traps
    (sa sb : Nat) (hneq : sa ≠ sb) (remZeroVal a b : Word64)
    (rest : List WasmVal) (locals : Nat → WasmVal) (tr : ExecTrace) :
    ∃ st', exec (emitGuardedRemS sa sb remZeroVal)
      { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := tr } = .ok st' :=
  ⟨_, exec_emitGuardedRemS_sound sa sb hneq remZeroVal a b rest locals tr⟩

/-- Guarded `i64.div_s` NEVER invokes raw Wasm `i64.div_s` on `b = 0` or `(INT64_MIN, -1)`. -/
theorem guardedDivS_never_invokes_raw_on_hazard
    (sa sb : Nat) (hneq : sa ≠ sb) (divZeroVal ovfVal a b : Word64)
    (rest : List WasmVal) (locals : Nat → WasmVal)
    (hhaz : b = ZERO64 ∨ (a = INT64_MIN ∧ b = NEG_ONE)) :
    ∃ st',
      exec (emitGuardedDivS sa sb divZeroVal ovfVal)
        { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := {} } = .ok st' ∧
      st'.trace.rawDivSInvoked = false := by
  have h := exec_emitGuardedDivS_sound sa sb hneq divZeroVal ovfVal a b rest locals {}
  have htrue : isDivRemHazard a b = true := (isDivRemHazard_eq_true_iff a b).mpr hhaz
  refine ⟨_, h, ?_⟩
  simp [htrue]

/-- Guarded `i64.rem_s` NEVER invokes raw Wasm `i64.rem_s` on `b = 0` or `(INT64_MIN, -1)`. -/
theorem guardedRemS_never_invokes_raw_on_hazard
    (sa sb : Nat) (hneq : sa ≠ sb) (remZeroVal a b : Word64)
    (rest : List WasmVal) (locals : Nat → WasmVal)
    (hhaz : b = ZERO64 ∨ (a = INT64_MIN ∧ b = NEG_ONE)) :
    ∃ st',
      exec (emitGuardedRemS sa sb remZeroVal)
        { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := {} } = .ok st' ∧
      st'.trace.rawRemSInvoked = false := by
  have h := exec_emitGuardedRemS_sound sa sb hneq remZeroVal a b rest locals {}
  have htrue : isDivRemHazard a b = true := (isDivRemHazard_eq_true_iff a b).mpr hhaz
  refine ⟨_, h, ?_⟩
  simp [htrue]

/-- On all non-hazard inputs, guarded `i64.div_s` computes the exact signed truncating quotient
    with zero wraparound (`toInt = Int.tdiv a.toInt b.toInt`). -/
theorem guardedDivS_exact_on_safe
    (divZeroVal ovfVal a b : Word64)
    (hb : b ≠ ZERO64) (hovf : ¬(a = INT64_MIN ∧ b = NEG_ONE)) :
    (guardedDivSSpec divZeroVal ovfVal a b).toInt = Int.tdiv a.toInt b.toInt := by
  have hb' : (b == ZERO64) = false := beq_false_of_ne hb
  have hovf' : (a == INT64_MIN && b == NEG_ONE) = false := by
    cases h1 : (a == INT64_MIN) <;> cases h2 : (b == NEG_ONE) <;> simp_all
  simp only [guardedDivSSpec, hb', hovf', Bool.false_eq_true, ↓reduceIte]
  have ⟨hlo, hhi⟩ := tdiv_in_i64_range a b hb hovf
  exact toInt_ofInt_in_range hlo hhi

/-- On all non-zero inputs (including `(INT64_MIN, -1)`), guarded `i64.rem_s` computes the exact
    signed truncating remainder (`toInt = Int.tmod a.toInt b.toInt`). -/
theorem guardedRemS_exact_on_nonzero
    (remZeroVal a b : Word64) (hb : b ≠ ZERO64) :
    (guardedRemSSpec remZeroVal a b).toInt = Int.tmod a.toInt b.toInt := by
  have hb' : (b == ZERO64) = false := beq_false_of_ne hb
  simp only [guardedRemSSpec, hb', Bool.false_eq_true, ↓reduceIte]
  by_cases hovf : (a == INT64_MIN && b == NEG_ONE) = true
  · simp only [hovf, ↓reduceIte, toInt_zero64]
    have ha : a = INT64_MIN := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hovf
      exact hovf.1
    have hb1 : b = NEG_ONE := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hovf
      exact hovf.2
    subst ha; subst hb1
    decide
  · simp only [hovf]
    have ⟨hlo, hhi⟩ := tmod_in_i64_range a b hb
    exact toInt_ofInt_in_range hlo hhi

/-- Exact truncating division-remainder Euclidean identity on guarded outputs for all safe inputs. -/
theorem guardedDivRem_euclid_on_safe
    (divZeroVal ovfVal remZeroVal a b : Word64)
    (hb : b ≠ ZERO64) (hovf : ¬(a = INT64_MIN ∧ b = NEG_ONE)) :
    b.toInt * (guardedDivSSpec divZeroVal ovfVal a b).toInt +
      (guardedRemSSpec remZeroVal a b).toInt = a.toInt := by
  rw [guardedDivS_exact_on_safe divZeroVal ovfVal a b hb hovf,
      guardedRemS_exact_on_nonzero remZeroVal a b hb]
  exact Int.mul_tdiv_add_tmod a.toInt b.toInt

/-! ## Part 4: `@cryptosafe` Local-Wipe Exit Zeroing & Non-Interference Soundness -/

/-- Constant-time predicate on Wasm instructions emitted by `@cryptosafe` exit wipes:
    strictly branchless, zero memory ops, zero trapping division/remainder ops. -/
def isCtWipeInstr : WasmInstr → Bool
  | .i32Const _ => true
  | .i64Const _ => true
  | .f64Const _ => true
  | .localSet _ => true
  | _ => false

/-- Emits the 2-instruction canonical zero wipe (`<ty>.const 0; local.set idx`) for one slot. -/
def emitSlotWipe (idx : Nat) (ty : LocalType) : List WasmInstr :=
  match ty with
  | .ti32 => [.i32Const 0#32, .localSet idx]
  | .ti64 => [.i64Const ZERO64, .localSet idx]
  | .tf64 => [.f64Const (.finite 0 0), .localSet idx]

/-- Emits the `@cryptosafe` exit wipe sequence over a list of local indices, zeroing every
    index `i` where `isSecret i = true` with `zeroVal (slotTypes i)`. -/
def emitSecretWipeForIndices
    (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) : List Nat → List WasmInstr
  | [] => []
  | i :: rest =>
    if isSecret i then
      emitSlotWipe i (slotTypes i) ++ emitSecretWipeForIndices slotTypes isSecret rest
    else
      emitSecretWipeForIndices slotTypes isSecret rest

/-- Full `@cryptosafe` function-exit local wipe over all local slots `0 ..< numLocals`. -/
def emitFullLocalWipe
    (numLocals : Nat) (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) : List WasmInstr :=
  emitSecretWipeForIndices slotTypes isSecret (List.range numLocals)

/-- Pure state transformer for wiping all secret locals in `indices`. -/
def wipeLocalsOver
    (slotTypes : Nat → LocalType) (isSecret : Nat → Bool)
    (indices : List Nat) (locals : Nat → WasmVal) : Nat → WasmVal :=
  match indices with
  | [] => locals
  | i :: rest =>
    let locals' := if isSecret i then updateLocal locals i (zeroVal (slotTypes i)) else locals
    wipeLocalsOver slotTypes isSecret rest locals'

theorem exec_emitSlotWipe (idx : Nat) (ty : LocalType) (st : WasmState) :
    exec (emitSlotWipe idx ty) st =
      .ok { st with locals := updateLocal st.locals idx (zeroVal ty) } := by
  cases ty <;> rfl

theorem exec_emitSecretWipeForIndices
    (slotTypes : Nat → LocalType) (isSecret : Nat → Bool)
    (indices : List Nat) (st : WasmState) :
    exec (emitSecretWipeForIndices slotTypes isSecret indices) st =
      .ok { st with locals := wipeLocalsOver slotTypes isSecret indices st.locals } := by
  induction indices generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [emitSecretWipeForIndices, wipeLocalsOver]
    split
    · rw [exec_append, exec_emitSlotWipe]
      exact ih { st with locals := updateLocal st.locals i (zeroVal (slotTypes i)) }
    · exact ih st

theorem wipeLocalsOver_spec
    (slotTypes : Nat → LocalType) (isSecret : Nat → Bool)
    (indices : List Nat) (locals : Nat → WasmVal) (j : Nat) :
    wipeLocalsOver slotTypes isSecret indices locals j =
      if j ∈ indices ∧ isSecret j = true then zeroVal (slotTypes j) else locals j := by
  induction indices generalizing locals with
  | nil => simp [wipeLocalsOver]
  | cons i rest ih =>
    simp only [wipeLocalsOver]
    rw [ih]
    by_cases hmem : j ∈ rest
    · by_cases hsec : isSecret j = true
      · simp [hmem, hsec]
      · have hsecf : isSecret j = false := Bool.eq_false_iff.mpr hsec
        simp only [hmem, hsecf, Bool.false_eq_true, and_false, ↓reduceIte]
        by_cases hi : isSecret i = true
        · simp only [hi, ↓reduceIte]
          have hne : j ≠ i := fun heq => by subst heq; exact hsec hi
          exact updateLocal_other locals hne _
        · simp [hi]
    · simp only [hmem, false_and, ↓reduceIte]
      by_cases hj : j = i
      · subst hj
        by_cases hi : isSecret j = true
        · simp [hi, updateLocal_same]
        · simp [hi]
      · simp only [List.mem_cons, hj, hmem, or_self, false_and, ↓reduceIte]
        by_cases hi : isSecret i = true
        · simp [hi, updateLocal_other locals hj]
        · simp [hi]

/-- Exact big-step characterization of `emitFullLocalWipe`:
    1. Never traps on any state `st`.
    2. Preserves the operand stack (`st'.stack = st.stack`) and trace (`st'.trace = st.trace`).
    3. Zeros EVERY secret local slot `j < numLocals`.
    4. Leaves EVERY non-secret or out-of-frame slot completely untouched. -/
theorem exec_emitFullLocalWipe_sound
    (numLocals : Nat) (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) (st : WasmState) :
    ∃ st',
      exec (emitFullLocalWipe numLocals slotTypes isSecret) st = .ok st' ∧
      st'.stack = st.stack ∧
      st'.trace = st.trace ∧
      (∀ j, j < numLocals → isSecret j = true →
        st'.locals j = zeroVal (slotTypes j) ∧ isZeroVal (st'.locals j)) ∧
      (∀ j, (numLocals ≤ j ∨ isSecret j = false) → st'.locals j = st.locals j) := by
  refine ⟨{ st with locals := wipeLocalsOver slotTypes isSecret (List.range numLocals) st.locals },
    exec_emitSecretWipeForIndices slotTypes isSecret (List.range numLocals) st, rfl, rfl, ?_, ?_⟩
  · intro j hlt hsec
    have hmem : j ∈ List.range numLocals := List.mem_range.mpr hlt
    have heq : wipeLocalsOver slotTypes isSecret (List.range numLocals) st.locals j =
        zeroVal (slotTypes j) := by
      rw [wipeLocalsOver_spec]
      simp [hmem, hsec]
    exact ⟨heq, by simp only [heq]; exact zeroVal_isZeroVal (slotTypes j)⟩
  · intro j hpub
    dsimp only
    rw [wipeLocalsOver_spec]
    have hnot : ¬(j ∈ List.range numLocals ∧ isSecret j = true) := by
      intro ⟨hmem, hsec⟩
      have hlt : j < numLocals := List.mem_range.mp hmem
      rcases hpub with hge | hfalse
      · omega
      · rw [hfalse] at hsec; cases hsec
    simp only [hnot, ↓reduceIte]

/-- Two Wasm states are publicly indistinguishable (`PublicEq`) if they have identical
    operand stacks, identical traces, and agree on every non-secret local slot (while
    potentially holding arbitrary differing secrets in secret local slots). -/
def PublicEq (numLocals : Nat) (isSecret : Nat → Bool) (st1 st2 : WasmState) : Prop :=
  st1.stack = st2.stack ∧
  st1.trace = st2.trace ∧
  ∀ j, (numLocals ≤ j ∨ isSecret j = false) → st1.locals j = st2.locals j

/-- `@cryptosafe` Exit Wipe Secret Non-Interference:
    for ANY two states `st1`, `st2` that agree on public state (regardless of arbitrary
    secret values in all secret slots `j < numLocals`), executing `emitFullLocalWipe`
    produces bit-for-bit IDENTICAL post-exit states (`st1' = st2'`). -/
theorem cryptosafe_exit_wipe_noninterference
    (numLocals : Nat) (slotTypes : Nat → LocalType) (isSecret : Nat → Bool)
    (st1 st2 : WasmState) (hpub : PublicEq numLocals isSecret st1 st2) :
    exec (emitFullLocalWipe numLocals slotTypes isSecret) st1 =
      exec (emitFullLocalWipe numLocals slotTypes isSecret) st2 := by
  obtain ⟨hstack, htrace, hloc⟩ := hpub
  unfold emitFullLocalWipe
  rw [exec_emitSecretWipeForIndices, exec_emitSecretWipeForIndices]
  congr 1
  cases st1 with | mk s1 l1 t1 =>
  cases st2 with | mk s2 l2 t2 =>
  simp only at hstack htrace hloc
  subst hstack
  subst htrace
  congr 1
  funext j
  rw [wipeLocalsOver_spec, wipeLocalsOver_spec]
  by_cases hcond : j ∈ List.range numLocals ∧ isSecret j = true
  · simp [hcond]
  · simp only [hcond, ↓reduceIte]
    apply hloc j
    by_cases hlt : j < numLocals
    · right
      have hmem : j ∈ List.range numLocals := List.mem_range.mpr hlt
      cases hsec : isSecret j with
      | false => rfl
      | true => exact False.elim (hcond ⟨hmem, hsec⟩)
    · left
      omega

/-- Idempotence of `@cryptosafe` exit wipe: wiping twice equals wiping once. -/
theorem cryptosafe_exit_wipe_idempotent
    (numLocals : Nat) (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) (st : WasmState) :
    exec (emitFullLocalWipe numLocals slotTypes isSecret ++
          emitFullLocalWipe numLocals slotTypes isSecret) st =
      exec (emitFullLocalWipe numLocals slotTypes isSecret) st := by
  unfold emitFullLocalWipe
  rw [exec_append, exec_emitSecretWipeForIndices]
  dsimp only
  rw [exec_emitSecretWipeForIndices]
  congr 1
  cases st with | mk s l t =>
  congr 1
  funext j
  rw [wipeLocalsOver_spec, wipeLocalsOver_spec]
  by_cases hcond : j ∈ List.range numLocals ∧ isSecret j = true
  · simp only [hcond, and_self, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]
    rw [wipeLocalsOver_spec]
    simp only [hcond, ↓reduceIte]

/-- Every instruction emitted by `emitFullLocalWipe` is strictly constant-time
    (only `const 0` and `local.set`; zero branches, zero memory ops, zero div/rem). -/
theorem emitSlotWipe_all_ct (idx : Nat) (ty : LocalType) :
    ∀ ins ∈ emitSlotWipe idx ty, isCtWipeInstr ins = true := by
  cases ty <;> intro ins hmem <;> simp [emitSlotWipe] at hmem <;> rcases hmem with rfl | rfl <;> rfl

theorem emitSecretWipeForIndices_all_ct
    (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) (indices : List Nat) :
    ∀ ins ∈ emitSecretWipeForIndices slotTypes isSecret indices, isCtWipeInstr ins = true := by
  induction indices with
  | nil => intro ins hmem; cases hmem
  | cons i rest ih =>
    intro ins hmem
    simp only [emitSecretWipeForIndices] at hmem
    split at hmem
    · rcases List.mem_append.mp hmem with h1 | h2
      · exact emitSlotWipe_all_ct i (slotTypes i) ins h1
      · exact ih ins h2
    · exact ih ins hmem

theorem emitFullLocalWipe_all_ct
    (numLocals : Nat) (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) :
    ∀ ins ∈ emitFullLocalWipe numLocals slotTypes isSecret, isCtWipeInstr ins = true :=
  emitSecretWipeForIndices_all_ct slotTypes isSecret (List.range numLocals)

/-- Constant-time length invariance: `emitFullLocalWipe` emits exactly `2 * secretCount`
    instructions, depending ONLY on the static secret-slot mask and never on runtime values. -/
theorem emitSecretWipeForIndices_length
    (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) (indices : List Nat) :
    (emitSecretWipeForIndices slotTypes isSecret indices).length =
      2 * (indices.filter isSecret).length := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [emitSecretWipeForIndices, List.filter_cons]
    cases hsec : isSecret i with
    | false =>
      simp [ih]
    | true =>
      have hslot : (emitSlotWipe i (slotTypes i)).length = 2 := by
        cases slotTypes i <;> rfl
      simp [List.length_append, hslot, ih]
      omega

theorem emitFullLocalWipe_length
    (numLocals : Nat) (slotTypes : Nat → LocalType) (isSecret : Nat → Bool) :
    (emitFullLocalWipe numLocals slotTypes isSecret).length =
      2 * ((List.range numLocals).filter isSecret).length :=
  emitSecretWipeForIndices_length slotTypes isSecret (List.range numLocals)

/-! ## Part 5: Master Soundness Theorem & Negative Controls -/

/-- Unified Master Soundness Theorem (#305):
    Bundles guarded `i64.div_s`/`i64.rem_s` trap-avoidance, saturating `i64.trunc_sat_f64_s`
    bounded totality, and `@cryptosafe` exit local-wipe zeroing + non-interference. -/
theorem wasm_trap_guard_ct_wipe_master_sound :
    (∀ sa sb, sa ≠ sb → ∀ divZeroVal ovfVal a b rest locals,
      (b = ZERO64 ∨ (a = INT64_MIN ∧ b = NEG_ONE)) →
      ∃ st',
        exec (emitGuardedDivS sa sb divZeroVal ovfVal)
          { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := {} } = .ok st' ∧
        st'.trace.rawDivSInvoked = false) ∧
    (∀ sa sb, sa ≠ sb → ∀ remZeroVal a b rest locals,
      (b = ZERO64 ∨ (a = INT64_MIN ∧ b = NEG_ONE)) →
      ∃ st',
        exec (emitGuardedRemS sa sb remZeroVal)
          { stack := .i64 b :: .i64 a :: rest, locals := locals, trace := {} } = .ok st' ∧
        st'.trace.rawRemSInvoked = false) ∧
    (∀ x : F64Val,
      INT64_MIN_INT ≤ (wasmTruncSatF64S x).toInt ∧
      (wasmTruncSatF64S x).toInt ≤ INT64_MAX_INT) ∧
    (∀ numLocals slotTypes isSecret st,
      ∃ st',
        exec (emitFullLocalWipe numLocals slotTypes isSecret) st = .ok st' ∧
        st'.stack = st.stack ∧
        (∀ j, j < numLocals → isSecret j = true →
          st'.locals j = zeroVal (slotTypes j) ∧ isZeroVal (st'.locals j))) ∧
    (∀ numLocals slotTypes isSecret st1 st2,
      PublicEq numLocals isSecret st1 st2 →
      exec (emitFullLocalWipe numLocals slotTypes isSecret) st1 =
        exec (emitFullLocalWipe numLocals slotTypes isSecret) st2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sa sb hneq dz ov a b rest locals hhaz
    exact guardedDivS_never_invokes_raw_on_hazard sa sb hneq dz ov a b rest locals hhaz
  · intro sa sb hneq rz a b rest locals hhaz
    exact guardedRemS_never_invokes_raw_on_hazard sa sb hneq rz a b rest locals hhaz
  · exact truncSatF64S_bounded
  · intro numLocals slotTypes isSecret st
    obtain ⟨st', hexec, hstack, _, hzero, _⟩ :=
      exec_emitFullLocalWipe_sound numLocals slotTypes isSecret st
    exact ⟨st', hexec, hstack, hzero⟩
  · exact cryptosafe_exit_wipe_noninterference

/-! ### Negative Controls -/

/-- Negative Control 1: Unguarded `i64.div_s` traps with `.divByZero` when `b = 0`. -/
theorem neg_ctrl_unguarded_divS_traps_on_zero (a : Word64) :
    wasmRawDivS a ZERO64 = .trap .divByZero := by
  simp [wasmRawDivS]

/-- Negative Control 2: Unguarded `i64.div_s` traps with `.intOverflow` on `(INT64_MIN, -1)`. -/
theorem neg_ctrl_unguarded_divS_traps_on_int64_min_neg_one :
    wasmRawDivS INT64_MIN NEG_ONE = .trap .intOverflow := by
  decide

/-- Negative Control 3: Unguarded `i64.rem_s` traps with `.divByZero` when `b = 0`. -/
theorem neg_ctrl_unguarded_remS_traps_on_zero (a : Word64) :
    wasmSpecRemS a ZERO64 = .trap .divByZero := by
  simp [wasmSpecRemS]

/-- Negative Control 4: Unguarded `i64.trunc_f64_s` traps on `NaN`, `+Inf`, `-Inf`, and `2^63`. -/
theorem neg_ctrl_unguarded_trunc_f64_s_traps :
    wasmRawTruncF64S (.nan false 1) = .trap .invalidConvToInt ∧
    wasmRawTruncF64S .posInf = .trap .intOverflow ∧
    wasmRawTruncF64S .negInf = .trap .intOverflow ∧
    wasmRawTruncF64S (.finite 1 63) = .trap .intOverflow := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

/-- Negative Control 5: Omitting a secret local slot `k` from the exit wipe breaks
    secret non-interference (two publicly equal states remain distinguishable after exit). -/
theorem neg_ctrl_omitted_secret_slot_leaks :
    let numLocals := 2
    let slotTypes : Nat → LocalType := fun _ => .ti64
    let isSecret : Nat → Bool := fun j => j == 0
    let buggyWipe := emitSecretWipeForIndices slotTypes isSecret [1]
    let st1 : WasmState := { stack := [], locals := fun j => if j = 0 then .i64 42#64 else .i64 0#64 }
    let st2 : WasmState := { stack := [], locals := fun j => if j = 0 then .i64 99#64 else .i64 0#64 }
    PublicEq numLocals isSecret st1 st2 ∧
      exec buggyWipe st1 ≠ exec buggyWipe st2 := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro j hpub
    rcases hpub with hge | hfalse
    · have hne : j ≠ 0 := by omega
      simp [hne]
    · have hne : j ≠ 0 := by
        intro h0
        subst h0
        simp at hfalse
      simp [hne]
  · intro heq
    simp only [emitSecretWipeForIndices] at heq
    injection heq with hst
    have hloc0 : (fun j => if j = 0 then WasmVal.i64 42#64 else WasmVal.i64 0#64) 0 =
        (fun j => if j = 0 then WasmVal.i64 99#64 else WasmVal.i64 0#64) 0 := by
      exact congrArg (fun s => s.locals 0) hst
    simp at hloc0

/-! ### Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.exec_emitGuardedDivS_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.exec_emitGuardedDivS_sound

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.exec_emitGuardedRemS_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.exec_emitGuardedRemS_sound

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.guardedDivS_never_invokes_raw_on_hazard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.guardedDivS_never_invokes_raw_on_hazard

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.guardedRemS_never_invokes_raw_on_hazard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.guardedRemS_never_invokes_raw_on_hazard

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.guardedDivRem_euclid_on_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.guardedDivRem_euclid_on_safe

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.truncSatF64S_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.truncSatF64S_bounded

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.truncSatF64S_agrees_with_raw_when_safe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.truncSatF64S_agrees_with_raw_when_safe

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.truncSatF64S_monotone_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.truncSatF64S_monotone_finite

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.exec_emitFullLocalWipe_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.exec_emitFullLocalWipe_sound

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.cryptosafe_exit_wipe_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.cryptosafe_exit_wipe_noninterference

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.wasm_trap_guard_ct_wipe_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.wasm_trap_guard_ct_wipe_master_sound

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.neg_ctrl_unguarded_divS_traps_on_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.neg_ctrl_unguarded_divS_traps_on_zero

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.neg_ctrl_unguarded_divS_traps_on_int64_min_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.neg_ctrl_unguarded_divS_traps_on_int64_min_neg_one

/-- info: 'ZedVerify.WasmTrapGuardCtWipeSound.neg_ctrl_omitted_secret_slot_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.WasmTrapGuardCtWipeSound.neg_ctrl_omitted_secret_slot_leaks

end ZedVerify.WasmTrapGuardCtWipeSound
