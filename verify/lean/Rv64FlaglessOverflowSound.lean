/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64 Flagless Checked-Arithmetic (BigInt) Overflow & Trap Predicates

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64FlaglessOverflowSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs
  only; zero proof holes, zero custom axioms, zero `native_decide`, zero `unsafe`)
  establishing exact `BitVec 64` / `Int` equivalence for all five flagless RV64
  checked-arithmetic overflow and trap predicates:

    Part 0 — Signed 64-Bit Domain (`inI64`), Constants (`INT64_MIN`, `INT64_MAX`),
             and Core `Int.bmod` / `BitVec 64` Lemmas
    Part 1 — Signed 64-Bit `add(a, b)` Flagless Overflow Check
               `(BitVec.slt (a + b) a) != (BitVec.slt b 0)`
             AND `±imm12` Constant Specialization (`addi + blt` / `addi + bge` / `0`)
    Part 2 — Signed 64-Bit `sub(a, b)` Flagless Overflow Check
               `(BitVec.slt a (a - b)) != (BitVec.slt b 0)`
    Part 3 — Signed 64-Bit `neg(a)` Flagless Overflow Check
               `BitVec.slt (a &&& (-a)) 0`  iff  `a == INT64_MIN`
    Part 4 — Signed 64-Bit `mul(a, b)` Flagless Overflow Check
               `mulh_signed(a, b) != BitVec.sshiftRight (a * b) 63`
    Part 5 — Signed 64-Bit `div(a, b)` Trap Predicate
               `b == 0 || (a == INT64_MIN && b == -1)`
             and RV64M Hardware `DIV` Divergence Soundness
    Part 6 — Unified RV64 Checked-Arithmetic Semantics & Exact BigInt Agreement
    Part 7 — Explicit Fail-Closed Negative-Control Counterexamples
    Part 8 — Kernel-Checked Boundary Witnesses (`decide`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64FlaglessOverflowSound.lean
-/

namespace ZedVerify.Rv64FlaglessOverflowSound

/-! ============================================================================
    Part 0: Signed 64-Bit Domain (`inI64`), Constants, and Core Lemmas
    ============================================================================ -/

/-- Minimum signed 64-bit integer as an `Int` ($-2^{63}$). -/
def I64_MIN_INT : Int := -9223372036854775808

/-- Maximum signed 64-bit integer as an `Int` ($2^{63} - 1$). -/
def I64_MAX_INT : Int := 9223372036854775807

/-- Half-modulus $2^{63}$ as an `Int`. -/
def I64_HALF_INT : Int := 9223372036854775808

/-- Two's-complement 64-bit modulus $2^{64}$ as an `Int`. -/
def I64_MOD_INT : Int := 18446744073709551616

/-- Minimum signed 64-bit bitvector (`0x8000_0000_0000_0000`, i.e. `-2^63`). -/
def INT64_MIN : BitVec 64 := BitVec.intMin 64

/-- Maximum signed 64-bit bitvector (`0x7fff_ffff_ffff_ffff`, i.e. `2^63 - 1`). -/
def INT64_MAX : BitVec 64 := BitVec.intMax 64

/-- Mathematical signed 64-bit representability predicate (`-2^63 ≤ z ≤ 2^63 - 1`). -/
def inI64 (z : Int) : Prop :=
  I64_MIN_INT ≤ z ∧ z ≤ I64_MAX_INT

/-- Decidable boolean version of `inI64`. -/
def inI64Bool (z : Int) : Bool :=
  decide (I64_MIN_INT ≤ z ∧ z ≤ I64_MAX_INT)

theorem inI64Bool_eq_true_iff (z : Int) :
    inI64Bool z = true ↔ inI64 z := by
  simp [inI64Bool, inI64]

theorem bv64_toInt_bounds (x : BitVec 64) :
    I64_MIN_INT ≤ x.toInt ∧ x.toInt ≤ I64_MAX_INT := by
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  simp only [I64_MIN_INT, I64_MAX_INT] at *
  omega

theorem bv64_toInt_inI64 (x : BitVec 64) : inI64 x.toInt :=
  bv64_toInt_bounds x

theorem int64_min_toInt : INT64_MIN.toInt = I64_MIN_INT := by
  decide

theorem int64_max_toInt : INT64_MAX.toInt = I64_MAX_INT := by
  decide

theorem bv64_zero_toInt : (0 : BitVec 64).toInt = 0 := by
  decide

theorem bv64_neg1_toInt : (-1 : BitVec 64).toInt = -1 := by
  decide

theorem bv64_eq_int64_min_iff (a : BitVec 64) :
    a = INT64_MIN ↔ a.toInt = I64_MIN_INT := by
  constructor
  · intro h
    rw [h, int64_min_toInt]
  · intro h
    apply BitVec.eq_of_toInt_eq
    rw [h, int64_min_toInt]

theorem bv64_eq_zero_iff (a : BitVec 64) :
    a = (0 : BitVec 64) ↔ a.toInt = 0 := by
  constructor
  · intro h
    rw [h, bv64_zero_toInt]
  · intro h
    apply BitVec.eq_of_toInt_eq
    rw [h, bv64_zero_toInt]

theorem bv64_eq_neg1_iff (a : BitVec 64) :
    a = (-1 : BitVec 64) ↔ a.toInt = -1 := by
  constructor
  · intro h
    rw [h, bv64_neg1_toInt]
  · intro h
    apply BitVec.eq_of_toInt_eq
    rw [h, bv64_neg1_toInt]

/-- Exact characterization of `Int.bmod (2^64)` when `z` is already in `[-2^63, 2^63 - 1]`. -/
theorem bmod64_of_inI64 (z : Int) (h : inI64 z) :
    z.bmod (2 ^ 64) = z := by
  simp only [inI64, I64_MIN_INT, I64_MAX_INT] at h
  unfold Int.bmod
  have h1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [h1]
  dsimp only
  split <;> omega

/-- Exact characterization of `Int.bmod (2^64)` on the low overflow band `[-2^64, -2^63 - 1]`. -/
theorem bmod64_of_underflow (z : Int)
    (hlo : -I64_MOD_INT ≤ z) (hhi : z < I64_MIN_INT) :
    z.bmod (2 ^ 64) = z + I64_MOD_INT := by
  simp only [I64_MOD_INT, I64_MIN_INT] at *
  unfold Int.bmod
  have h1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [h1]
  dsimp only
  split <;> omega

/-- Exact characterization of `Int.bmod (2^64)` on the high overflow band `[2^63, 2^64 - 1]`. -/
theorem bmod64_of_overflow (z : Int)
    (hlo : I64_HALF_INT ≤ z) (hhi : z < I64_MOD_INT) :
    z.bmod (2 ^ 64) = z - I64_MOD_INT := by
  simp only [I64_MOD_INT, I64_HALF_INT] at *
  unfold Int.bmod
  have h1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [h1]
  dsimp only
  split <;> omega

/-- General `Int.bmod (2^64)` formula in terms of Euclidean remainder `z % 2^64`. -/
theorem bmod64_eq_emod (z : Int) :
    z.bmod (2 ^ 64) =
      if z % I64_MOD_INT < I64_HALF_INT then z % I64_MOD_INT
      else z % I64_MOD_INT - I64_MOD_INT := by
  unfold Int.bmod I64_MOD_INT I64_HALF_INT
  have h1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [h1]
  dsimp only
  split <;> omega

theorem bne_bool_eq_true_iff (p q : Bool) :
    (p != q) = true ↔ (p = true ↔ q = false) := by
  cases p <;> cases q <;> decide

theorem slt_bv64_eq_true_iff (x y : BitVec 64) :
    BitVec.slt x y = true ↔ x.toInt < y.toInt :=
  BitVec.slt_iff_toInt_lt

theorem slt_bv64_eq_false_iff (x y : BitVec 64) :
    BitVec.slt x y = false ↔ y.toInt ≤ x.toInt := by
  have h := BitVec.slt_iff_toInt_lt (x := x) (y := y)
  cases hslt : BitVec.slt x y
  · simp only [hslt, Bool.false_eq_true, false_iff] at h
    constructor
    · intro _; omega
    · intro _; rfl
  · simp only [hslt, true_iff] at h
    constructor
    · intro hc; cases hc
    · intro hle; omega

/-! ============================================================================
    Part 1: Signed 64-Bit `add(a, b)` Flagless Overflow & `±imm12` Specialization
    ============================================================================ -/

/-- Mathematical signed 64-bit addition overflow predicate. -/
def addOverflows (a b : BitVec 64) : Prop :=
  ¬ inI64 (a.toInt + b.toInt)

/-- Flagless RV64 checked-addition overflow predicate:
    ```asm
    add  rd, rs1, rs2
    slt  t0, rd, rs1
    slti t1, rs2, 0
    bne  t0, t1, slow_path
    ``` -/
def rv64AddOverflow (a b : BitVec 64) : Bool :=
  (BitVec.slt (a + b) a) != (BitVec.slt b 0)

/-- Exact equivalence: flagless RV64 `add` overflow predicate fires iff
    mathematical signed 64-bit addition overflows `[-2^63, 2^63 - 1]`. -/
theorem rv64_add_overflow_iff (a b : BitVec 64) :
    rv64AddOverflow a b = true ↔ addOverflows a b := by
  unfold rv64AddOverflow addOverflows inI64
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hadd : (a + b).toInt = (a.toInt + b.toInt).bmod (2 ^ 64) := BitVec.toInt_add a b
  rw [bne_bool_eq_true_iff, slt_bv64_eq_true_iff, slt_bv64_eq_false_iff, hadd, bv64_zero_toInt]
  by_cases hunder : a.toInt + b.toInt < I64_MIN_INT
  · have hbmod := bmod64_of_underflow (a.toInt + b.toInt)
      (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *; omega) hunder
    rw [hbmod]
    simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *
    omega
  · by_cases hover : I64_HALF_INT ≤ a.toInt + b.toInt
    · have hbmod := bmod64_of_overflow (a.toInt + b.toInt) hover
        (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *; omega)
      rw [hbmod]
      simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
      omega
    · have hin : inI64 (a.toInt + b.toInt) := by
        simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
        omega
      have hbmod := bmod64_of_inI64 (a.toInt + b.toInt) hin
      rw [hbmod]
      simp only [I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
      omega

/-- Exact equivalence between `rv64AddOverflow` and Lean's `BitVec.saddOverflow`. -/
theorem rv64_add_overflow_eq_saddOverflow (a b : BitVec 64) :
    rv64AddOverflow a b = BitVec.saddOverflow a b := by
  have h1 := rv64_add_overflow_iff a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hadd : (a + b).toInt = (a.toInt + b.toInt).bmod (2 ^ 64) := BitVec.toInt_add a b
  have hmsb : ∀ x : BitVec 64, x.msb = decide (x.toInt < 0) := fun x => BitVec.msb_eq_toInt
  have h2 : BitVec.saddOverflow a b = true ↔ addOverflows a b := by
    rw [BitVec.saddOverflow_eq, hmsb a, hmsb b, hmsb (a + b), hadd]
    unfold addOverflows inI64
    by_cases hunder : a.toInt + b.toInt < I64_MIN_INT
    · have hbmod := bmod64_of_underflow (a.toInt + b.toInt)
        (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *; omega) hunder
      rw [hbmod]
      simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *
      have hna : a.toInt < 0 := by omega
      have hnb : b.toInt < 0 := by omega
      have hns : ¬ (a.toInt + b.toInt + 18446744073709551616 < 0) := by omega
      simp [hna, hnb, hns]; omega
    · by_cases hover : I64_HALF_INT ≤ a.toInt + b.toInt
      · have hbmod := bmod64_of_overflow (a.toInt + b.toInt) hover
          (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *; omega)
        rw [hbmod]
        simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
        have hpa : ¬ (a.toInt < 0) := by omega
        have hpb : ¬ (b.toInt < 0) := by omega
        have hns : a.toInt + b.toInt - 18446744073709551616 < 0 := by omega
        simp [hpa, hpb, hns]; omega
      · have hin : inI64 (a.toInt + b.toInt) := by
          simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
          omega
        have hbmod := bmod64_of_inI64 (a.toInt + b.toInt) hin
        rw [hbmod]
        simp only [I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
        by_cases hpa : a.toInt < 0 <;> by_cases hpb : b.toInt < 0 <;>
          by_cases hps : a.toInt + b.toInt < 0 <;> simp [hpa, hpb, hps] <;> omega
  cases hrv : rv64AddOverflow a b <;> cases hstd : BitVec.saddOverflow a b
  · rfl
  · exfalso
    have := h2.mp hstd
    have := h1.mpr this
    rw [hrv] at this; cases this
  · exfalso
    have := h1.mp hrv
    have := h2.mpr this
    rw [hstd] at this; cases this
  · rfl

/-- When the flagless RV64 `add` check passes (`false`), the 64-bit sum equals
    the exact arbitrary-precision BigInt sum `a.toInt + b.toInt`. -/
theorem rv64_add_no_overflow_exact (a b : BitVec 64)
    (h : rv64AddOverflow a b = false) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hnot : ¬ addOverflows a b := by
    intro ho
    have := (rv64_add_overflow_iff a b).mpr ho
    rw [h] at this; cases this
  unfold addOverflows at hnot
  have hin : inI64 (a.toInt + b.toInt) := by
    by_cases h' : inI64 (a.toInt + b.toInt)
    · exact h'
    · exact False.elim (hnot h')
  rw [BitVec.toInt_add, bmod64_of_inI64 _ hin]

/-- When the flagless RV64 `add` check triggers (`true`), the 64-bit wrapping sum
    strictly diverges from the exact BigInt sum. -/
theorem rv64_add_overflow_diverges (a b : BitVec 64)
    (h : rv64AddOverflow a b = true) :
    (a + b).toInt ≠ a.toInt + b.toInt := by
  have ho : addOverflows a b := (rv64_add_overflow_iff a b).mp h
  intro heq
  apply ho
  rw [← heq]
  exact bv64_toInt_inI64 (a + b)

/-! ### Part 1b: `±imm12` Constant Specialization (`addi + blt` / `addi + bge`) -/

/-- Sign-extension of an RV64 12-bit signed immediate (`imm12 ∈ [-2048, 2047]`)
    to 64 bits (`addi rd, rs1, imm12`). -/
def rv64SextImm12 (imm : BitVec 12) : BitVec 64 :=
  imm.signExtend 64

/-- `rv64SextImm12` preserves exact signed integer value. -/
theorem rv64SextImm12_toInt (imm : BitVec 12) :
    (rv64SextImm12 imm).toInt = imm.toInt := by
  unfold rv64SextImm12
  rw [BitVec.toInt_signExtend]
  have hlo := BitVec.le_toInt imm
  have hhi := BitVec.toInt_lt (x := imm)
  have hmin : min 64 12 = 12 := by decide
  rw [hmin]
  unfold Int.bmod
  have h1 : ((2 ^ 12 : Nat) : Int) = 4096 := by decide
  rw [h1]
  dsimp only
  split <;> omega

/-- Bounds of a 12-bit signed RV64 immediate: `-2048 ≤ imm.toInt ≤ 2047`. -/
theorem imm12_toInt_bounds (imm : BitVec 12) :
    -2048 ≤ imm.toInt ∧ imm.toInt ≤ 2047 := by
  have hlo := BitVec.le_toInt imm
  have hhi := BitVec.toInt_lt (x := imm)
  omega

/-- Flagless RV64 `addi + blt` specialization for non-negative `imm12` (`imm ≥ 0`):
    ```asm
    addi rd, rs1, +imm12
    blt  rd, rs1, slow_path   # overflow iff (a + sext(imm12)) <_s a
    ``` -/
def rv64AddiPosOverflow (a : BitVec 64) (imm : BitVec 12) : Bool :=
  BitVec.slt (a + rv64SextImm12 imm) a

/-- Flagless RV64 `addi + bge` specialization for strictly negative `imm12` (`imm < 0`):
    ```asm
    addi rd, rs1, -imm12
    bge  rd, rs1, slow_path   # overflow iff (a + sext(imm12)) ≥_s a, i.e. !slt (a + k) a
    ``` -/
def rv64AddiNegOverflow (a : BitVec 64) (imm : BitVec 12) : Bool :=
  !(BitVec.slt (a + rv64SextImm12 imm) a)

/-- Unified `±imm12` constant specialization dispatcher (`addi` + single branch):
    - `imm > 0`: `addi + blt rd, rs1, slow_path`
    - `imm < 0`: `addi + bge rd, rs1, slow_path`
    - `imm = 0`: no branch (compile-time elided; addition by 0 never overflows). -/
def rv64AddiImm12Overflow (a : BitVec 64) (imm : BitVec 12) : Bool :=
  if imm == 0 then false
  else if BitVec.slt imm 0 then rv64AddiNegOverflow a imm
  else rv64AddiPosOverflow a imm

/-- Soundness of `addi + blt` for any non-negative `imm12` (`0 ≤ imm.toInt`). -/
theorem rv64_addi_pos_overflow_iff (a : BitVec 64) (imm : BitVec 12)
    (hnonneg : 0 ≤ imm.toInt) :
    rv64AddiPosOverflow a imm = true ↔ ¬ inI64 (a.toInt + imm.toInt) := by
  have hk : (rv64SextImm12 imm).toInt = imm.toInt := rv64SextImm12_toInt imm
  have hgen := rv64_add_overflow_iff a (rv64SextImm12 imm)
  unfold rv64AddOverflow addOverflows at hgen
  have hslt0 : BitVec.slt (rv64SextImm12 imm) 0 = false := by
    rw [slt_bv64_eq_false_iff, bv64_zero_toInt, hk]
    exact hnonneg
  rw [hslt0, hk] at hgen
  simpa [rv64AddiPosOverflow] using hgen

/-- Soundness of `addi + bge` for any strictly negative `imm12` (`imm.toInt < 0`). -/
theorem rv64_addi_neg_overflow_iff (a : BitVec 64) (imm : BitVec 12)
    (hneg : imm.toInt < 0) :
    rv64AddiNegOverflow a imm = true ↔ ¬ inI64 (a.toInt + imm.toInt) := by
  have hk : (rv64SextImm12 imm).toInt = imm.toInt := rv64SextImm12_toInt imm
  have hgen := rv64_add_overflow_iff a (rv64SextImm12 imm)
  unfold rv64AddOverflow addOverflows at hgen
  have hslt0 : BitVec.slt (rv64SextImm12 imm) 0 = true := by
    rw [slt_bv64_eq_true_iff, bv64_zero_toInt, hk]
    exact hneg
  rw [hslt0, hk] at hgen
  have hnot : ∀ b : Bool, (b != true) = !b := by intro b; cases b <;> rfl
  rw [hnot] at hgen
  simpa [rv64AddiNegOverflow] using hgen

/-- Zero immediate (`addi rd, rs1, 0`) never overflows and needs no check. -/
theorem rv64_addi_zero_no_overflow (a : BitVec 64) :
    ¬ addOverflows a (rv64SextImm12 0) := by
  unfold addOverflows
  have hk : (rv64SextImm12 0).toInt = 0 := by decide
  rw [hk, Int.add_zero]
  exact fun h => h (bv64_toInt_inI64 a)

/-- Unified exact equivalence for `±imm12` specialization across all `imm : BitVec 12`. -/
theorem rv64_addi_imm12_overflow_iff (a : BitVec 64) (imm : BitVec 12) :
    rv64AddiImm12Overflow a imm = true ↔ ¬ inI64 (a.toInt + imm.toInt) := by
  unfold rv64AddiImm12Overflow
  have h0_12 : (0 : BitVec 12).toInt = 0 := by decide
  by_cases hz : imm == 0
  · simp only [hz, ↓reduceIte, Bool.false_eq_true, false_iff]
    have himm : imm = 0 := eq_of_beq hz
    subst himm
    rw [h0_12, Int.add_zero]
    exact fun h => h (bv64_toInt_inI64 a)
  · simp only [hz]
    by_cases hneg : BitVec.slt imm 0 = true
    · simp only [hneg, ↓reduceIte]
      have hlt : imm.toInt < 0 := by
        have := BitVec.slt_iff_toInt_lt (x := imm) (y := 0)
        rw [h0_12] at this
        exact this.mp hneg
      exact rv64_addi_neg_overflow_iff a imm hlt
    · simp only [hneg]
      have hge : 0 ≤ imm.toInt := by
        have := BitVec.slt_iff_toInt_lt (x := imm) (y := 0)
        rw [h0_12] at this
        cases hs : BitVec.slt imm 0
        · rw [hs] at this
          have hnl : ¬ (imm.toInt < 0) := by simpa using this
          omega
        · exact False.elim (hneg hs)
      exact rv64_addi_pos_overflow_iff a imm hge

/-- Exact equivalence between the `±imm12` specialized check and the general
    flagless `add` check `rv64AddOverflow a (rv64SextImm12 imm)`. -/
theorem rv64_addi_imm12_eq_general (a : BitVec 64) (imm : BitVec 12) :
    rv64AddiImm12Overflow a imm = rv64AddOverflow a (rv64SextImm12 imm) := by
  have h1 := rv64_addi_imm12_overflow_iff a imm
  have h2 := rv64_add_overflow_iff a (rv64SextImm12 imm)
  unfold addOverflows at h2
  rw [rv64SextImm12_toInt] at h2
  cases b1 : rv64AddiImm12Overflow a imm <;> cases b2 : rv64AddOverflow a (rv64SextImm12 imm)
  · rfl
  · exfalso; have := h1.mpr (h2.mp b2); rw [b1] at this; cases this
  · exfalso; have := h2.mpr (h1.mp b1); rw [b2] at this; cases this
  · rfl

/-- Exact BigInt agreement when the `±imm12` check passes. -/
theorem rv64_addi_imm12_no_overflow_exact (a : BitVec 64) (imm : BitVec 12)
    (h : rv64AddiImm12Overflow a imm = false) :
    (a + rv64SextImm12 imm).toInt = a.toInt + imm.toInt := by
  rw [rv64_addi_imm12_eq_general] at h
  have hex := rv64_add_no_overflow_exact a (rv64SextImm12 imm) h
  rw [rv64SextImm12_toInt] at hex
  exact hex

/-! ============================================================================
    Part 2: Signed 64-Bit `sub(a, b)` Flagless Overflow Check
    ============================================================================ -/

/-- Mathematical signed 64-bit subtraction overflow predicate. -/
def subOverflows (a b : BitVec 64) : Prop :=
  ¬ inI64 (a.toInt - b.toInt)

/-- Flagless RV64 checked-subtraction overflow predicate:
    ```asm
    sub  rd, rs1, rs2
    slt  t0, rs1, rd
    slti t1, rs2, 0
    bne  t0, t1, slow_path
    ``` -/
def rv64SubOverflow (a b : BitVec 64) : Bool :=
  (BitVec.slt a (a - b)) != (BitVec.slt b 0)

/-- Exact equivalence: flagless RV64 `sub` overflow predicate fires iff
    mathematical signed 64-bit subtraction overflows `[-2^63, 2^63 - 1]`. -/
theorem rv64_sub_overflow_iff (a b : BitVec 64) :
    rv64SubOverflow a b = true ↔ subOverflows a b := by
  unfold rv64SubOverflow subOverflows inI64
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hsub : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  rw [bne_bool_eq_true_iff, slt_bv64_eq_true_iff, slt_bv64_eq_false_iff, hsub, bv64_zero_toInt]
  by_cases hunder : a.toInt - b.toInt < I64_MIN_INT
  · have hbmod := bmod64_of_underflow (a.toInt - b.toInt)
      (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *; omega) hunder
    rw [hbmod]
    simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *
    omega
  · by_cases hover : I64_HALF_INT ≤ a.toInt - b.toInt
    · have hbmod := bmod64_of_overflow (a.toInt - b.toInt) hover
        (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *; omega)
      rw [hbmod]
      simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
      omega
    · have hin : inI64 (a.toInt - b.toInt) := by
        simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
        omega
      have hbmod := bmod64_of_inI64 (a.toInt - b.toInt) hin
      rw [hbmod]
      simp only [I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
      omega

/-- Exact equivalence between `rv64SubOverflow` and Lean's `BitVec.ssubOverflow`. -/
theorem rv64_sub_overflow_eq_ssubOverflow (a b : BitVec 64) :
    rv64SubOverflow a b = BitVec.ssubOverflow a b := by
  have h1 := rv64_sub_overflow_iff a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hsub : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have hmsb : ∀ x : BitVec 64, x.msb = decide (x.toInt < 0) := fun x => BitVec.msb_eq_toInt
  have h2 : BitVec.ssubOverflow a b = true ↔ subOverflows a b := by
    rw [BitVec.ssubOverflow_eq, hmsb a, hmsb b, hmsb (a - b), hsub]
    unfold subOverflows inI64
    by_cases hunder : a.toInt - b.toInt < I64_MIN_INT
    · have hbmod := bmod64_of_underflow (a.toInt - b.toInt)
        (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *; omega) hunder
      rw [hbmod]
      simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT] at *
      have hna : a.toInt < 0 := by omega
      have hpb : ¬ (b.toInt < 0) := by omega
      have hns : ¬ (a.toInt - b.toInt + 18446744073709551616 < 0) := by omega
      simp [hna, hpb, hns]; omega
    · by_cases hover : I64_HALF_INT ≤ a.toInt - b.toInt
      · have hbmod := bmod64_of_overflow (a.toInt - b.toInt) hover
          (by simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *; omega)
        rw [hbmod]
        simp only [I64_MOD_INT, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
        have hpa : ¬ (a.toInt < 0) := by omega
        have hnb : b.toInt < 0 := by omega
        have hns : a.toInt - b.toInt - 18446744073709551616 < 0 := by omega
        simp [hpa, hnb, hns]; omega
      · have hin : inI64 (a.toInt - b.toInt) := by
          simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
          omega
        have hbmod := bmod64_of_inI64 (a.toInt - b.toInt) hin
        rw [hbmod]
        simp only [I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
        by_cases hpa : a.toInt < 0 <;> by_cases hpb : b.toInt < 0 <;>
          by_cases hps : a.toInt - b.toInt < 0 <;> simp [hpa, hpb, hps] <;> omega
  cases hrv : rv64SubOverflow a b <;> cases hstd : BitVec.ssubOverflow a b
  · rfl
  · exfalso; have := h1.mpr (h2.mp hstd); rw [hrv] at this; cases this
  · exfalso; have := h2.mpr (h1.mp hrv); rw [hstd] at this; cases this
  · rfl

/-- When the flagless RV64 `sub` check passes (`false`), the 64-bit difference
    equals the exact arbitrary-precision BigInt difference `a.toInt - b.toInt`. -/
theorem rv64_sub_no_overflow_exact (a b : BitVec 64)
    (h : rv64SubOverflow a b = false) :
    (a - b).toInt = a.toInt - b.toInt := by
  have hnot : ¬ subOverflows a b := by
    intro ho
    have := (rv64_sub_overflow_iff a b).mpr ho
    rw [h] at this; cases this
  unfold subOverflows at hnot
  have hin : inI64 (a.toInt - b.toInt) := by
    by_cases h' : inI64 (a.toInt - b.toInt)
    · exact h'
    · exact False.elim (hnot h')
  rw [BitVec.toInt_sub, bmod64_of_inI64 _ hin]

/-- When the flagless RV64 `sub` check triggers (`true`), the 64-bit wrapping
    difference strictly diverges from the exact BigInt difference. -/
theorem rv64_sub_overflow_diverges (a b : BitVec 64)
    (h : rv64SubOverflow a b = true) :
    (a - b).toInt ≠ a.toInt - b.toInt := by
  have ho : subOverflows a b := (rv64_sub_overflow_iff a b).mp h
  intro heq
  apply ho
  rw [← heq]
  exact bv64_toInt_inI64 (a - b)

/-! ============================================================================
    Part 3: Signed 64-Bit `neg(a)` Flagless Overflow Check
    ============================================================================ -/

/-- Mathematical signed 64-bit negation overflow predicate. -/
def negOverflows (a : BitVec 64) : Prop :=
  ¬ inI64 (-a.toInt)

/-- Flagless RV64 checked-negation overflow predicate:
    ```asm
    neg  rd, rs1              # sub rd, x0, rs1
    and  t0, rs1, rd          # a &&& (-a)
    bltz t0, slow_path        # slt (a &&& (-a)) 0
    ``` -/
def rv64NegOverflow (a : BitVec 64) : Bool :=
  BitVec.slt (a &&& (-a)) 0

/-- Helper: `BitVec.slt x 0 = true ↔ x.msb = true`. -/
theorem slt_zero_iff_msb (x : BitVec 64) :
    BitVec.slt x 0 = true ↔ x.msb = true := by
  rw [slt_bv64_eq_true_iff, bv64_zero_toInt, BitVec.msb_eq_toInt]
  simp

/-- Exact equivalence: `BitVec.slt (a &&& (-a)) 0 = true` iff `a = INT64_MIN`. -/
theorem rv64_neg_overflow_iff_eq_intMin (a : BitVec 64) :
    rv64NegOverflow a = true ↔ a = INT64_MIN := by
  unfold rv64NegOverflow
  rw [slt_zero_iff_msb, BitVec.msb_and, Bool.and_eq_true,
      BitVec.msb_eq_toInt, BitVec.msb_eq_toInt,
      decide_eq_true_eq, decide_eq_true_eq,
      BitVec.toInt_neg, bv64_eq_int64_min_iff]
  have ha := bv64_toInt_bounds a
  by_cases hmin : a.toInt = I64_MIN_INT
  · rw [hmin]
    have hbmod : (-I64_MIN_INT).bmod (2 ^ 64) = I64_MIN_INT := by decide
    rw [hbmod]
    decide
  · have hin : inI64 (-a.toInt) := by
      simp only [inI64, I64_MIN_INT, I64_MAX_INT] at *
      omega
    rw [bmod64_of_inI64 (-a.toInt) hin]
    omega

/-- Boolean equality form: `BitVec.slt (a &&& (-a)) 0 = (a == INT64_MIN)`. -/
theorem rv64_neg_overflow_eq_beq_intMin (a : BitVec 64) :
    rv64NegOverflow a = (a == INT64_MIN) := by
  have h := rv64_neg_overflow_iff_eq_intMin a
  cases hrv : rv64NegOverflow a <;> cases hbeq : (a == INT64_MIN)
  · rfl
  · exfalso; have := h.mpr (eq_of_beq hbeq); rw [hrv] at this; cases this
  · exfalso; have := h.mp hrv; subst this; simp at hbeq
  · rfl

/-- Mathematical negation overflow holds iff `a = INT64_MIN`. -/
theorem neg_overflows_iff_eq_intMin (a : BitVec 64) :
    negOverflows a ↔ a = INT64_MIN := by
  unfold negOverflows inI64
  rw [bv64_eq_int64_min_iff]
  have ha := bv64_toInt_bounds a
  simp only [I64_MIN_INT, I64_MAX_INT] at *
  omega

/-- Exact equivalence: flagless RV64 `neg` overflow predicate fires iff
    mathematical signed 64-bit negation overflows `[-2^63, 2^63 - 1]`. -/
theorem rv64_neg_overflow_iff (a : BitVec 64) :
    rv64NegOverflow a = true ↔ negOverflows a := by
  rw [rv64_neg_overflow_iff_eq_intMin, neg_overflows_iff_eq_intMin]

/-- When the flagless RV64 `neg` check passes (`false`), `-a` equals the exact
    arbitrary-precision BigInt negation `-a.toInt`. -/
theorem rv64_neg_no_overflow_exact (a : BitVec 64)
    (h : rv64NegOverflow a = false) :
    (-a).toInt = -a.toInt := by
  have hnot : ¬ negOverflows a := by
    intro ho
    have := (rv64_neg_overflow_iff a).mpr ho
    rw [h] at this; cases this
  unfold negOverflows at hnot
  have hin : inI64 (-a.toInt) := by
    by_cases h' : inI64 (-a.toInt)
    · exact h'
    · exact False.elim (hnot h')
  rw [BitVec.toInt_neg, bmod64_of_inI64 _ hin]

/-- When the flagless RV64 `neg` check triggers (`true`), `-a` strictly diverges
    from `-a.toInt` (it wraps to `INT64_MIN` instead of `+2^63`). -/
theorem rv64_neg_overflow_diverges (a : BitVec 64)
    (h : rv64NegOverflow a = true) :
    (-a).toInt ≠ -a.toInt := by
  have ho : negOverflows a := (rv64_neg_overflow_iff a).mp h
  intro heq
  apply ho
  rw [← heq]
  exact bv64_toInt_inI64 (-a)

/-! ============================================================================
    Part 4: Signed 64-Bit `mul(a, b)` Flagless Overflow Check
    ============================================================================ -/

/-- Mathematical signed 64-bit multiplication overflow predicate. -/
def mulOverflows (a b : BitVec 64) : Prop :=
  ¬ inI64 (a.toInt * b.toInt)

/-- RV64M `MULH` (signed × signed high 64 bits of the 128-bit product).
    Defined directly from the 128-bit sign-extended product shifted right by 64. -/
def mulh_signed (a b : BitVec 64) : BitVec 64 :=
  ((a.signExtend 128 * b.signExtend 128).sshiftRight 64).truncate 64

/-- Alternative logical-shift formulation of RV64M `MULH` (identical on bits 64..127). -/
def mulh_signed_ushr (a b : BitVec 64) : BitVec 64 :=
  ((a.signExtend 128 * b.signExtend 128) >>> 64).truncate 64

/-- Flagless RV64M checked-multiplication overflow predicate:
    ```asm
    mul  rd, rs1, rs2          # lo = a * b
    mulh t0, rs1, rs2          # hi = mulh_signed(a, b)
    srai t1, rd, 63            # sign_ext = BitVec.sshiftRight (a * b) 63
    bne  t0, t1, slow_path     # overflow iff hi != sign_ext
    ``` -/
def rv64MulOverflow (a b : BitVec 64) : Bool :=
  mulh_signed a b != BitVec.sshiftRight (a * b) 63

/-- Sign-extension from 64 to 128 bits preserves `toInt` exactly. -/
theorem bv64_signExtend128_toInt (x : BitVec 64) :
    (x.signExtend 128).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend]
  have hmin : min 128 64 = 64 := by decide
  rw [hmin]
  exact bmod64_of_inI64 x.toInt (bv64_toInt_inI64 x)

/-- Product of two signed 64-bit integers fits strictly within `[-2^126, 2^126]`,
    never overflowing 128-bit signed arithmetic. -/
theorem bv64_mul_prod_bounds (a b : BitVec 64) :
    -85070591730234615865843651857942052864 ≤ a.toInt * b.toInt ∧
    a.toInt * b.toInt ≤ 85070591730234615865843651857942052864 := by
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  simp only [I64_MIN_INT, I64_MAX_INT] at ha hb
  have habs_a : a.toInt.natAbs ≤ 9223372036854775808 := by omega
  have habs_b : b.toInt.natAbs ≤ 9223372036854775808 := by omega
  have hmul_nat : a.toInt.natAbs * b.toInt.natAbs ≤ 9223372036854775808 * 9223372036854775808 :=
    Nat.mul_le_mul habs_a habs_b
  have hnatAbs_mul : (a.toInt * b.toInt).natAbs = a.toInt.natAbs * b.toInt.natAbs :=
    Int.natAbs_mul a.toInt b.toInt
  rw [← hnatAbs_mul] at hmul_nat
  have hsq : 9223372036854775808 * 9223372036854775808 = 85070591730234615865843651857942052864 := by
    decide
  rw [hsq] at hmul_nat
  omega

/-- Exact `Int` value of the 128-bit signed product `a.signExtend 128 * b.signExtend 128`. -/
theorem bv128_mul_toInt (a b : BitVec 64) :
    (a.signExtend 128 * b.signExtend 128).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul, bv64_signExtend128_toInt, bv64_signExtend128_toInt]
  have hp := bv64_mul_prod_bounds a b
  unfold Int.bmod
  have h1 : ((2 ^ 128 : Nat) : Int) = 340282366920938463463374607431768211456 := by decide
  rw [h1]
  dsimp only
  split <;> omega

/-- Truncating a 128-bit bitvector whose `toInt` is already in `[-2^63, 2^63 - 1]`
    preserves `toInt` exactly. -/
theorem truncate64_toInt_of_inI64 (x : BitVec 128) (hx : inI64 x.toInt) :
    (x.truncate 64).toInt = x.toInt := by
  simp only [inI64, I64_MIN_INT, I64_MAX_INT] at hx
  rw [BitVec.toInt_eq_toNat_cond, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hx_cond := BitVec.toInt_eq_toNat_cond x
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hx_lt : x.toNat < 2 ^ 128 := x.isLt
  rw [h128] at hx_cond hx_lt
  rw [h64]
  split at hx_cond <;> split <;> omega

/-- Equivalence of `mulh_signed` (arithmetic shift) and `mulh_signed_ushr` (logical shift). -/
theorem mulh_signed_eq_ushr (a b : BitVec 64) :
    mulh_signed a b = mulh_signed_ushr a b := by
  unfold mulh_signed mulh_signed_ushr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
             BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight]
  have hlt : 64 + i < 128 := by omega
  simp [hlt]
  intro _
  omega

/-- Exact `Int` value of `mulh_signed a b`: Euclidean quotient `(a.toInt * b.toInt) / 2^64`. -/
theorem mulh_signed_toInt (a b : BitVec 64) :
    (mulh_signed a b).toInt = (a.toInt * b.toInt) / I64_MOD_INT := by
  unfold mulh_signed
  have hshift : ((a.signExtend 128 * b.signExtend 128).sshiftRight 64).toInt =
      (a.toInt * b.toInt) / I64_MOD_INT := by
    rw [BitVec.toInt_sshiftRight, bv128_mul_toInt, Int.shiftRight_eq_div_pow]
    have hpow : ((2 ^ 64 : Nat) : Int) = I64_MOD_INT := by decide
    rw [hpow]
  have hp := bv64_mul_prod_bounds a b
  have hin : inI64 ((a.signExtend 128 * b.signExtend 128).sshiftRight 64).toInt := by
    rw [hshift]
    simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_MOD_INT]
    omega
  rw [truncate64_toInt_of_inI64 _ hin, hshift]

/-- Exact `Int` value of `BitVec.sshiftRight x 63`: `0` if `x.toInt ≥ 0`, `-1` if `x.toInt < 0`. -/
theorem bv64_sshiftRight63_toInt (x : BitVec 64) :
    (BitVec.sshiftRight x 63).toInt = if x.toInt < 0 then -1 else 0 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hx := bv64_toInt_bounds x
  have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
  rw [hpow]
  simp only [I64_MIN_INT, I64_MAX_INT] at hx
  split <;> omega

/-- Exact equivalence: flagless RV64M `mul` overflow predicate
    `mulh_signed(a, b) != BitVec.sshiftRight (a * b) 63` fires iff
    mathematical signed 64-bit multiplication overflows `[-2^63, 2^63 - 1]`. -/
theorem rv64_mul_overflow_iff (a b : BitVec 64) :
    rv64MulOverflow a b = true ↔ mulOverflows a b := by
  unfold rv64MulOverflow mulOverflows inI64
  have hne : (mulh_signed a b != BitVec.sshiftRight (a * b) 63) = true ↔
      mulh_signed a b ≠ BitVec.sshiftRight (a * b) 63 := by
    simp
  rw [hne]
  have heq_toInt : mulh_signed a b = BitVec.sshiftRight (a * b) 63 ↔
      (mulh_signed a b).toInt = (BitVec.sshiftRight (a * b) 63).toInt := by
    constructor
    · intro h; rw [h]
    · exact BitVec.eq_of_toInt_eq
  rw [ne_eq, heq_toInt, mulh_signed_toInt, bv64_sshiftRight63_toInt,
      BitVec.toInt_mul, bmod64_eq_emod]
  generalize a.toInt * b.toInt = p
  simp only [I64_MIN_INT, I64_MAX_INT, I64_HALF_INT, I64_MOD_INT]
  by_cases hrem : p % 18446744073709551616 < 9223372036854775808
  · simp only [hrem, ↓reduceIte]
    have hge0 : ¬ (p % 18446744073709551616 < 0) := by omega
    simp only [hge0, ↓reduceIte]
    omega
  · simp only [hrem, ↓reduceIte]
    have hlt0 : p % 18446744073709551616 - 18446744073709551616 < 0 := by omega
    simp only [hlt0, ↓reduceIte]
    omega

/-- Exact equivalence between `rv64MulOverflow` and Lean's `BitVec.smulOverflow`. -/
theorem rv64_mul_overflow_eq_smulOverflow (a b : BitVec 64) :
    rv64MulOverflow a b = BitVec.smulOverflow a b := by
  have h1 := rv64_mul_overflow_iff a b
  have h2 : BitVec.smulOverflow a b = true ↔ mulOverflows a b := by
    rw [BitVec.smulOverflow_eq]
    have h0 : decide (0 < 64) = true := by decide
    simp only [h0, Bool.true_and, Bool.or_eq_true, BitVec.slt_iff_toInt_lt]
    rw [bv128_mul_toInt, bv64_signExtend128_toInt, bv64_signExtend128_toInt]
    have hmax : (BitVec.intMax 64).toInt = I64_MAX_INT := int64_max_toInt
    have hmin : (BitVec.intMin 64).toInt = I64_MIN_INT := int64_min_toInt
    rw [hmax, hmin]
    unfold mulOverflows inI64
    simp only [I64_MIN_INT, I64_MAX_INT]
    omega
  cases hrv : rv64MulOverflow a b <;> cases hstd : BitVec.smulOverflow a b
  · rfl
  · exfalso; have := h1.mpr (h2.mp hstd); rw [hrv] at this; cases this
  · exfalso; have := h2.mpr (h1.mp hrv); rw [hstd] at this; cases this
  · rfl

/-- When the flagless RV64M `mul` check passes (`false`), `a * b` equals the
    exact arbitrary-precision BigInt product `a.toInt * b.toInt`. -/
theorem rv64_mul_no_overflow_exact (a b : BitVec 64)
    (h : rv64MulOverflow a b = false) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hnot : ¬ mulOverflows a b := by
    intro ho
    have := (rv64_mul_overflow_iff a b).mpr ho
    rw [h] at this; cases this
  unfold mulOverflows at hnot
  have hin : inI64 (a.toInt * b.toInt) := by
    by_cases h' : inI64 (a.toInt * b.toInt)
    · exact h'
    · exact False.elim (hnot h')
  rw [BitVec.toInt_mul, bmod64_of_inI64 _ hin]

/-- When the flagless RV64M `mul` check triggers (`true`), `a * b` strictly
    diverges from the exact BigInt product. -/
theorem rv64_mul_overflow_diverges (a b : BitVec 64)
    (h : rv64MulOverflow a b = true) :
    (a * b).toInt ≠ a.toInt * b.toInt := by
  have ho : mulOverflows a b := (rv64_mul_overflow_iff a b).mp h
  intro heq
  apply ho
  rw [← heq]
  exact bv64_toInt_inI64 (a * b)

/-! ============================================================================
    Part 5: Signed 64-Bit `div(a, b)` Trap Predicate & RV64M `DIV` Soundness
    ============================================================================ -/

/-- Mathematical signed 64-bit truncated division trap condition:
    either divisor is zero OR the exact truncated quotient `a.toInt.tdiv b.toInt`
    overflows `[-2^63, 2^63 - 1]`. -/
def divTraps (a b : BitVec 64) : Prop :=
  b.toInt = 0 ∨ ¬ inI64 (a.toInt.tdiv b.toInt)

/-- Flagless RV64 checked-division trap predicate:
    ```asm
    beqz rs2, div_trap              # b == 0
    li   t0, -1
    bne  rs2, t0, do_div
    li   t1, INT64_MIN
    beq  rs1, t1, div_trap          # a == INT64_MIN && b == -1
    do_div:
    div  rd, rs1, rs2
    ``` -/
def rv64DivTrap (a b : BitVec 64) : Bool :=
  (b == 0) || (a == INT64_MIN && b == (-1 : BitVec 64))

/-- RV64M hardware `DIV` instruction semantics (RISC-V Unprivileged Spec §7.2):
    - `DIV(a, 0) = -1` (all ones, never hardware-traps)
    - `DIV(INT64_MIN, -1) = INT64_MIN` (wraps silently)
    - Otherwise, exact truncated-toward-zero signed quotient `BitVec.sdiv a b`. -/
def rv64DivHw (a b : BitVec 64) : BitVec 64 :=
  if b == 0 then (-1 : BitVec 64)
  else BitVec.sdiv a b

/-- Helper: truncated division by `|b| ≥ 2` strictly halves magnitude, so
    `a.toInt.tdiv b.toInt` always fits in `[-2^62, 2^62] ⊂ inI64`. -/
theorem tdiv_inI64_of_abs_ge_two (a b : BitVec 64) (hb : 2 ≤ b.toInt.natAbs) :
    inI64 (a.toInt.tdiv b.toInt) := by
  have ha := bv64_toInt_bounds a
  simp only [inI64, I64_MIN_INT, I64_MAX_INT] at *
  have habs_a : a.toInt.natAbs ≤ 9223372036854775808 := by omega
  have hq : (a.toInt.tdiv b.toInt).natAbs = a.toInt.natAbs / b.toInt.natAbs :=
    Int.natAbs_tdiv a.toInt b.toInt
  have hle1 : a.toInt.natAbs / b.toInt.natAbs ≤ a.toInt.natAbs / 2 :=
    Nat.div_le_div_left hb (by decide)
  have hle2 : a.toInt.natAbs / 2 ≤ 4611686018427387904 := by omega
  omega

/-- Exact equivalence: flagless RV64 `div` trap predicate
    `b == 0 || (a == INT64_MIN && b == -1)` fires iff
    divisor is zero or mathematical truncated division overflows `[-2^63, 2^63 - 1]`. -/
theorem rv64_div_trap_iff (a b : BitVec 64) :
    rv64DivTrap a b = true ↔ divTraps a b := by
  unfold rv64DivTrap divTraps
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rw [bv64_eq_zero_iff, bv64_eq_int64_min_iff, bv64_eq_neg1_iff]
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  constructor
  · intro h
    rcases h with hb0 | ⟨hamin, hbm1⟩
    · exact Or.inl hb0
    · right
      rw [hamin, hbm1]
      have htd : I64_MIN_INT.tdiv (-1) = 9223372036854775808 := by decide
      rw [htd]
      simp only [inI64, I64_MIN_INT, I64_MAX_INT]
      omega
  · intro h
    rcases h with hb0 | hover
    · exact Or.inl hb0
    · right
      by_cases hb0 : b.toInt = 0
      · exfalso
        have htd : a.toInt.tdiv 0 = 0 := Int.tdiv_zero a.toInt
        rw [hb0, htd] at hover
        apply hover
        simp only [inI64, I64_MIN_INT, I64_MAX_INT]
        omega
      · by_cases hb1 : b.toInt = 1
        · exfalso
          have htd : a.toInt.tdiv 1 = a.toInt := Int.tdiv_one a.toInt
          rw [hb1, htd] at hover
          exact hover (bv64_toInt_inI64 a)
        · by_cases hbm1 : b.toInt = -1
          · refine ⟨?_, hbm1⟩
            rw [hbm1] at hover
            have htd : a.toInt.tdiv (-1) = -a.toInt := by
              rw [Int.tdiv_neg, Int.tdiv_one]
            rw [htd] at hover
            simp only [inI64, I64_MIN_INT, I64_MAX_INT] at *
            omega
          · exfalso
            have hge2 : 2 ≤ b.toInt.natAbs := by omega
            exact hover (tdiv_inI64_of_abs_ge_two a b hge2)

/-- Exact equivalence with `b == 0 || BitVec.sdivOverflow a b`. -/
theorem rv64_div_trap_eq_zero_or_sdivOverflow (a b : BitVec 64) :
    rv64DivTrap a b = ((b == 0) || BitVec.sdivOverflow a b) := by
  unfold rv64DivTrap
  rw [BitVec.sdivOverflow_eq]
  have h0 : decide (0 < 64) = true := by decide
  have hall : BitVec.allOnes 64 = (-1 : BitVec 64) := by decide
  simp only [h0, Bool.true_and, hall, INT64_MIN]
  cases h1 : (b == 0) <;> cases h2 : (a == BitVec.intMin 64) <;> cases h3 : (b == (-1 : BitVec 64))
  all_goals simp_all

/-- When the flagless RV64 `div` trap guard passes (`false`), `b.toInt ≠ 0` and
    RV64M hardware `DIV` produces the exact truncated BigInt quotient `a.toInt.tdiv b.toInt`. -/
theorem rv64_div_no_trap_exact (a b : BitVec 64)
    (h : rv64DivTrap a b = false) :
    b.toInt ≠ 0 ∧ (rv64DivHw a b).toInt = a.toInt.tdiv b.toInt := by
  have hnot : ¬ divTraps a b := by
    intro ht
    have := (rv64_div_trap_iff a b).mpr ht
    rw [h] at this; cases this
  unfold divTraps at hnot
  have hb0 : b.toInt ≠ 0 := fun hb => hnot (Or.inl hb)
  have hin : inI64 (a.toInt.tdiv b.toInt) := by
    by_cases h' : inI64 (a.toInt.tdiv b.toInt)
    · exact h'
    · exact False.elim (hnot (Or.inr h'))
  refine ⟨hb0, ?_⟩
  unfold rv64DivHw
  have hbeq : (b == 0) = false := by
    cases hb : (b == 0)
    · rfl
    · exfalso; exact hb0 ((bv64_eq_zero_iff b).mp (eq_of_beq hb))
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toInt_sdiv]
  exact bmod64_of_inI64 _ hin

/-! ============================================================================
    Part 6: Unified RV64 Checked-Arithmetic Dispatcher & BigInt Agreement
    ============================================================================ -/

/-- Checked RV64 arithmetic outcome: either a fast-path 64-bit register value
    or a branch to the BigInt/trap slow path. -/
inductive CheckedResult where
  | fast (v : BitVec 64)
  | slowPath
  deriving DecidableEq, Repr

/-- Checked RV64 `add` lowering (`add + slt + slti + bne`). -/
def checkedRv64Add (a b : BitVec 64) : CheckedResult :=
  if rv64AddOverflow a b then .slowPath else .fast (a + b)

/-- Checked RV64 `addi` (`±imm12`) lowering (`addi + blt/bge`). -/
def checkedRv64Addi (a : BitVec 64) (imm : BitVec 12) : CheckedResult :=
  if rv64AddiImm12Overflow a imm then .slowPath else .fast (a + rv64SextImm12 imm)

/-- Checked RV64 `sub` lowering (`sub + slt + slti + bne`). -/
def checkedRv64Sub (a b : BitVec 64) : CheckedResult :=
  if rv64SubOverflow a b then .slowPath else .fast (a - b)

/-- Checked RV64 `neg` lowering (`neg + and + bltz`). -/
def checkedRv64Neg (a : BitVec 64) : CheckedResult :=
  if rv64NegOverflow a then .slowPath else .fast (-a)

/-- Checked RV64M `mul` lowering (`mul + mulh + srai + bne`). -/
def checkedRv64Mul (a b : BitVec 64) : CheckedResult :=
  if rv64MulOverflow a b then .slowPath else .fast (a * b)

/-- Checked RV64M `div` lowering (`beqz + INT64_MIN div -1 guard + div`). -/
def checkedRv64Div (a b : BitVec 64) : CheckedResult :=
  if rv64DivTrap a b then .slowPath else .fast (rv64DivHw a b)

/-- Master soundness theorem for all five RV64 flagless checked-arithmetic operations:
    every fast-path result agrees with exact arbitrary-precision `Int` semantics,
    and every slow-path branch occurs iff the exact `Int` result is unrepresentable
    in `i64` (or division by zero). -/
theorem rv64_checked_arith_master_sound (a b : BitVec 64) (imm : BitVec 12) :
    (match checkedRv64Add a b with
      | .fast v => v.toInt = a.toInt + b.toInt
      | .slowPath => ¬ inI64 (a.toInt + b.toInt)) ∧
    (match checkedRv64Addi a imm with
      | .fast v => v.toInt = a.toInt + imm.toInt
      | .slowPath => ¬ inI64 (a.toInt + imm.toInt)) ∧
    (match checkedRv64Sub a b with
      | .fast v => v.toInt = a.toInt - b.toInt
      | .slowPath => ¬ inI64 (a.toInt - b.toInt)) ∧
    (match checkedRv64Neg a with
      | .fast v => v.toInt = -a.toInt
      | .slowPath => ¬ inI64 (-a.toInt)) ∧
    (match checkedRv64Mul a b with
      | .fast v => v.toInt = a.toInt * b.toInt
      | .slowPath => ¬ inI64 (a.toInt * b.toInt)) ∧
    (match checkedRv64Div a b with
      | .fast v => b.toInt ≠ 0 ∧ v.toInt = a.toInt.tdiv b.toInt
      | .slowPath => b.toInt = 0 ∨ ¬ inI64 (a.toInt.tdiv b.toInt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold checkedRv64Add
    cases h : rv64AddOverflow a b
    · exact rv64_add_no_overflow_exact a b h
    · exact (rv64_add_overflow_iff a b).mp h
  · unfold checkedRv64Addi
    cases h : rv64AddiImm12Overflow a imm
    · exact rv64_addi_imm12_no_overflow_exact a imm h
    · exact (rv64_addi_imm12_overflow_iff a imm).mp h
  · unfold checkedRv64Sub
    cases h : rv64SubOverflow a b
    · exact rv64_sub_no_overflow_exact a b h
    · exact (rv64_sub_overflow_iff a b).mp h
  · unfold checkedRv64Neg
    cases h : rv64NegOverflow a
    · exact rv64_neg_no_overflow_exact a h
    · exact (rv64_neg_overflow_iff a).mp h
  · unfold checkedRv64Mul
    cases h : rv64MulOverflow a b
    · exact rv64_mul_no_overflow_exact a b h
    · exact (rv64_mul_overflow_iff a b).mp h
  · unfold checkedRv64Div
    cases h : rv64DivTrap a b
    · exact rv64_div_no_trap_exact a b h
    · exact (rv64_div_trap_iff a b).mp h

/-! ============================================================================
    Part 7: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Negative Control 1: Using `addi + bge` (`rv64AddiNegOverflow`) when `imm12 = 0`
    is UNSOUND (falsely reports overflow on `0 + 0 = 0`). -/
theorem neg_addi_bge_zero_unsound :
    ∃ a : BitVec 64, rv64AddiNegOverflow a 0 = true ∧ inI64 (a.toInt + (0 : BitVec 12).toInt) := by
  refine ⟨0, by decide, ?_⟩
  simp only [inI64, I64_MIN_INT, I64_MAX_INT]
  decide

/-- Negative Control 2: Using `addi + blt` (`rv64AddiPosOverflow`) when `imm12 = -1`
    is UNSOUND (misses underflow on `INT64_MIN + (-1)`). -/
theorem neg_addi_blt_neg1_unsound :
    ∃ a : BitVec 64,
      rv64AddiPosOverflow a (-1 : BitVec 12) = false ∧
      ¬ inI64 (a.toInt + (-1 : BitVec 12).toInt) := by
  refine ⟨INT64_MIN, by decide, ?_⟩
  rw [int64_min_toInt]
  have h : (-1 : BitVec 12).toInt = -1 := by decide
  rw [h]
  simp only [inI64, I64_MIN_INT, I64_MAX_INT]
  omega

/-- Negative Control 3: Dropping the `slt b 0` XOR on general `add`
    (checking only `BitVec.slt (a + b) a`) is UNSOUND for negative `b`:
    on `a = 5, b = -1`, `slt (5 + (-1)) 5 = true` even though `4 ∈ i64`. -/
theorem neg_add_missing_sign_xor_unsound :
    ∃ a b : BitVec 64,
      BitVec.slt (a + b) a = true ∧ inI64 (a.toInt + b.toInt) := by
  refine ⟨5, -1, by decide, ?_⟩
  simp only [inI64, I64_MIN_INT, I64_MAX_INT]
  decide

/-- Negative Control 4: Dropping the `a == INT64_MIN && b == -1` guard on `div`
    (checking only `b == 0`) is UNSOUND: RV64M hardware `DIV(INT64_MIN, -1)`
    silently returns `INT64_MIN` instead of `+2^63`. -/
theorem neg_div_missing_intmin_guard_unsound :
    (INT64_MIN != 0) = true ∧
    ((-1 : BitVec 64) != 0) = true ∧
    (rv64DivHw INT64_MIN (-1 : BitVec 64)).toInt ≠ INT64_MIN.toInt.tdiv (-1 : BitVec 64).toInt := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- Negative Control 5: Using `BitVec.slt (-a) 0` as a `neg` overflow
    check is UNSOUND: `slt (-1) 0 = true` even though `-1 ∈ i64`. -/
theorem neg_neg_naive_slt_unsound :
    ∃ a : BitVec 64, BitVec.slt (-a) 0 = true ∧ inI64 (-a.toInt) := by
  refine ⟨1, by decide, ?_⟩
  simp only [inI64, I64_MIN_INT, I64_MAX_INT]
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Boundary Witnesses (`decide`) & Axiom Audit
    ============================================================================ -/

theorem witness_add_max_plus_1_overflows :
    rv64AddOverflow INT64_MAX 1 = true := by decide

theorem witness_add_min_plus_neg1_overflows :
    rv64AddOverflow INT64_MIN (-1) = true := by decide

theorem witness_add_min_plus_max_safe :
    rv64AddOverflow INT64_MIN INT64_MAX = false := by decide

theorem witness_addi_max_plus_1_overflows :
    rv64AddiImm12Overflow INT64_MAX (1 : BitVec 12) = true := by decide

theorem witness_addi_min_plus_neg1_overflows :
    rv64AddiImm12Overflow INT64_MIN (-1 : BitVec 12) = true := by decide

theorem witness_addi_min_plus_0_safe :
    rv64AddiImm12Overflow INT64_MIN (0 : BitVec 12) = false := by decide

theorem witness_sub_min_minus_1_overflows :
    rv64SubOverflow INT64_MIN 1 = true := by decide

theorem witness_sub_zero_minus_min_overflows :
    rv64SubOverflow 0 INT64_MIN = true := by decide

theorem witness_sub_min_minus_min_safe :
    rv64SubOverflow INT64_MIN INT64_MIN = false := by decide

theorem witness_neg_min_overflows :
    rv64NegOverflow INT64_MIN = true := by decide

theorem witness_neg_max_safe :
    rv64NegOverflow INT64_MAX = false := by decide

theorem witness_neg_zero_safe :
    rv64NegOverflow 0 = false := by decide

theorem witness_mul_min_times_neg1_overflows :
    rv64MulOverflow INT64_MIN (-1) = true := by decide

theorem witness_mul_half_times_2_overflows :
    rv64MulOverflow (BitVec.ofInt 64 4611686018427387904) 2 = true := by decide

theorem witness_mul_neg_half_times_2_safe :
    rv64MulOverflow (BitVec.ofInt 64 (-4611686018427387904)) 2 = false := by decide

theorem witness_div_by_zero_traps :
    rv64DivTrap 42 0 = true := by decide

theorem witness_div_min_by_neg1_traps :
    rv64DivTrap INT64_MIN (-1) = true := by decide

theorem witness_div_min_by_2_safe :
    rv64DivTrap INT64_MIN 2 = false := by decide

end ZedVerify.Rv64FlaglessOverflowSound

/-! ### Zero-Trust Axiom Audit -/

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_add_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_add_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_add_overflow_eq_saddOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_add_overflow_eq_saddOverflow

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_add_no_overflow_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_add_no_overflow_exact

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_pos_overflow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_pos_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_neg_overflow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_neg_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_imm12_overflow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_imm12_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_imm12_eq_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_addi_imm12_eq_general

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_sub_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_sub_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_sub_overflow_eq_ssubOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_sub_overflow_eq_ssubOverflow

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_sub_no_overflow_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_sub_no_overflow_exact

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_overflow_iff_eq_intMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_overflow_iff_eq_intMin

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_overflow_eq_beq_intMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_overflow_eq_beq_intMin

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_no_overflow_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_neg_no_overflow_exact

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.mulh_signed_eq_ushr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.mulh_signed_eq_ushr

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.mulh_signed_toInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.mulh_signed_toInt

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_mul_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_mul_overflow_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_mul_overflow_eq_smulOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_mul_overflow_eq_smulOverflow

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_mul_no_overflow_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_mul_no_overflow_exact

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_div_trap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_div_trap_iff

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_div_trap_eq_zero_or_sdivOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_div_trap_eq_zero_or_sdivOverflow

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_div_no_trap_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_div_no_trap_exact

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.rv64_checked_arith_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.rv64_checked_arith_master_sound

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.neg_addi_bge_zero_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.neg_addi_bge_zero_unsound

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.neg_addi_blt_neg1_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.neg_addi_blt_neg1_unsound

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.neg_add_missing_sign_xor_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.neg_add_missing_sign_xor_unsound

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.neg_div_missing_intmin_guard_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.neg_div_missing_intmin_guard_unsound

/--
info: 'ZedVerify.Rv64FlaglessOverflowSound.neg_neg_naive_slt_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Rv64FlaglessOverflowSound.neg_neg_naive_slt_unsound
