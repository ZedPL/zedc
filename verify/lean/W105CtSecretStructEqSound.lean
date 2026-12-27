/-!
# Constant-Time `@cryptosafe` Structural Equality over Nested Structs & Arrays (`W105CtSecretStructEqSound`)

Self-contained, zero-trust Lean 4.36.0 formalization of constant-time `@cryptosafe`
structural equality over arbitrarily nested structs and fixed-length arrays containing
`Secret` fields, proving both exact functional correctness and full microarchitectural
trace-indistinguishability (zero secret-dependent branches and zero secret-dependent
memory accesses).

## Architecture
1. **Security Lattice & Constant-Time Bitwise Primitives**
   - Two-point security lattice (`SecLevel.pub`, `SecLevel.sec`) with commutative,
     associative, idempotent join.
   - Branchless scalar difference (`ctXor64`, `ctXor8`, `ctXorBool`), OR-accumulator
     (`ctOr64`), and two's-complement zero-test bit (`ctEqBit`), with exact algebraic
     biconditionals over `UInt64` / `UInt8`.
2. **Nested Struct & Fixed-Length Array Type System, Layout & Low-Equivalence**
   - `Ty` models public and `Secret` 64-bit words, bytes, booleans, nested structs
     (`structTy`), and fixed-length arrays (`arrayTy`).
   - Static byte layout (`byteSize`) and leaf count (`leafCount`) depend only on `Ty`.
   - `HasTy` captures structural well-typedness; `LowEq` equates public leaves while
     allowing `Secret` leaves to vary arbitrarily, proved to be an equivalence relation.
3. **Microarchitectural Leakage Trace Model (Control Flow + Memory Addresses)**
   - `TraceEvent` explicitly models memory loads (`memLoad baseId offset width`),
     constant-time ALU operations (`aluXor`, `aluOr`, `aluZeroTest`), conditional
     branches (`branch taken onSecret`), and secret-indexed loads (`memLoadSecretAddr`).
   - Security predicates: `Trace.isBranchless`, `Trace.noSecretBranch`,
     `Trace.noSecretMemAccess`, plus projections `Trace.memAddresses` and `Trace.branchSeq`.
4. **Constant-Time Structural Equality (`ctDiffAt`, `ctStructEq`, `ctStructEqBit`)**
   - Traverses every struct field and every array element unconditionally in static
     declaration/index order, accumulating XOR differences via `ctOr64` and emitting
     exact byte-offset `memLoad` events for both operands.
5. **Main Soundness & Trace-Indistinguishability Theorems**
   - Functional correctness (`ctDiffAt_eq_zero_iff`, `ctStructEq_eq_true_iff`,
     `ctStructEqBit_eq_one_iff`, `ctStructEqBit_eq_zero_iff`).
   - Equivalence-relation laws (`ctStructEq_refl`, `ctStructEq_symm`, `ctStructEq_trans`).
   - Exact type-only trace determinism (`ctDiffAt_trace_eq_staticTraceAt`,
     `ctStructEq_trace_eq_staticTrace`).
   - Full trace-indistinguishability & constant-time non-interference
     (`ctStructEq_trace_indistinguishable`, `ctStructEq_lowEq_trace_eq`).
   - Zero secret-dependent branches & completely branchless execution
     (`ctStructEq_constant_time_security`).
   - Zero secret-dependent memory accesses, memory bounds safety (`ctStructEq_mem_in_bounds`),
     and exact leaf coverage (`ctStructEq_memLoad_count`).
6. **Fail-Closed `@cryptosafe` Type Gate & Negative Counterexamples**
   - `ExtTy` / `checkCryptoSafeEqTy` rejects dynamic/secret-length slices fail-closed.
   - Concrete counterexample proving that short-circuiting struct equality leaks secrets
     via both secret-dependent branches and secret-dependent memory-access traces, whereas
     `ctStructEq` is strictly trace-indistinguishable on the exact same witness.
-/

namespace W105CtSecretStructEqSound

/-! ============================================================================
    Section 1: Security Lattice & Constant-Time Bitwise Primitives
    ============================================================================ -/

/-- Two-point information-flow security lattice for `@cryptosafe` fields. -/
inductive SecLevel where
  | pub
  | sec
  deriving DecidableEq, BEq

/-- Least upper bound (taint join) on `SecLevel`. -/
def SecLevel.join : SecLevel → SecLevel → SecLevel
  | .pub, l => l
  | .sec, _ => .sec

theorem SecLevel.join_comm (a b : SecLevel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem SecLevel.join_assoc (a b c : SecLevel) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem SecLevel.join_idem (a : SecLevel) : a.join a = a := by
  cases a <;> rfl

/-- Constant-time 64-bit word XOR difference: `0` iff `a = b`. -/
def ctXor64 (a b : UInt64) : UInt64 := a ^^^ b

/-- Constant-time 64-bit difference accumulator: `0` iff both inputs are `0`. -/
def ctOr64 (a b : UInt64) : UInt64 := a ||| b

/-- Constant-time 8-bit byte XOR difference: `0` iff `a = b`. -/
def ctXor8 (a b : UInt8) : UInt8 := a ^^^ b

/-- Zero-extend an 8-bit byte difference into a 64-bit accumulator lane. -/
def ctZeroExtend8 (b : UInt8) : UInt64 := UInt64.ofNat b.toNat

/-- Canonical branchless encoding of a boolean as a 64-bit word (`false ↦ 0`, `true ↦ 1`). -/
def ctBoolWord (b : Bool) : UInt64 := if b then 1 else 0

/-- Constant-time boolean XOR difference. -/
def ctXorBool (a b : Bool) : UInt64 := ctBoolWord a ^^^ ctBoolWord b

/-- Branchless zero-test returning `1` iff `acc = 0` and `0` iff `acc ≠ 0`.
    Uses the standard two's-complement sign-bit collapse `((acc | -acc) >>> 63) ^ 1`. -/
def ctEqBit (acc : UInt64) : UInt64 :=
  (((acc ||| ((0 : UInt64) - acc)) >>> 63) ^^^ (1 : UInt64))

theorem ctXor64_eq_zero_iff (a b : UInt64) : ctXor64 a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hbv : a.toBitVec ^^^ b.toBitVec = 0#64 := by
      have := congrArg UInt64.toBitVec h
      simpa [ctXor64] using this
    apply UInt64.eq_of_toBitVec_eq
    have h1 : (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec = 0#64 ^^^ b.toBitVec := by
      rw [hbv]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
    exact h1
  · intro h
    subst h
    apply UInt64.eq_of_toBitVec_eq
    simp [ctXor64]

theorem ctOr64_eq_zero_iff (a b : UInt64) : ctOr64 a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hbv : a.toBitVec ||| b.toBitVec = 0#64 := by
      have := congrArg UInt64.toBitVec h
      simpa [ctOr64] using this
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hbit := congrArg (fun x => x.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbit
      cases ha : a.toBitVec.getLsbD i <;> simp [ha] at hbit ⊢
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hbit := congrArg (fun x => x.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbit
      cases hb : b.toBitVec.getLsbD i <;> simp [hb] at hbit ⊢
  · rintro ⟨rfl, rfl⟩
    apply UInt64.eq_of_toBitVec_eq
    simp [ctOr64]

theorem ctOr64_zero_left (a : UInt64) : ctOr64 0 a = a := by
  apply UInt64.eq_of_toBitVec_eq
  simp [ctOr64]

theorem ctOr64_zero_right (a : UInt64) : ctOr64 a 0 = a := by
  apply UInt64.eq_of_toBitVec_eq
  simp [ctOr64]

theorem ctXor8_eq_zero_iff (a b : UInt8) : ctXor8 a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hbv : a.toBitVec ^^^ b.toBitVec = 0#8 := by
      have := congrArg UInt8.toBitVec h
      simpa [ctXor8] using this
    apply UInt8.eq_of_toBitVec_eq
    have h1 : (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec = 0#8 ^^^ b.toBitVec := by
      rw [hbv]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
    exact h1
  · intro h
    subst h
    apply UInt8.eq_of_toBitVec_eq
    simp [ctXor8]

theorem ctZeroExtend8_eq_zero_iff (b : UInt8) : ctZeroExtend8 b = 0 ↔ b = 0 := by
  constructor
  · intro h
    have hnat : (ctZeroExtend8 b).toNat = 0 := congrArg UInt64.toNat h
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    have hmod : (UInt64.ofNat b.toNat).toNat = b.toNat % 2 ^ 64 := UInt64.toNat_ofNat
    have hEq0 : b.toNat = 0 := by
      unfold ctZeroExtend8 at hnat
      rw [hmod] at hnat
      omega
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact hEq0
  · intro h
    subst h
    rfl

theorem ctXorBool_eq_zero_iff (a b : Bool) : ctXorBool a b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Helper: for any nonzero 64-bit word `d`, bit 63 of `d ||| (0 - d)` is `1`,
    so right-shifting by 63 yields `1`. -/
private theorem msb_or_neg_of_ne_zero (d : UInt64) (hd : d ≠ 0) :
    ((d ||| ((0 : UInt64) - d)) >>> 63) = 1 := by
  have hd_nat : d.toNat ≠ 0 := by
    intro h0
    apply hd
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact h0
  have hd_lt : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  have hneg_bv : ((0 : UInt64) - d).toBitVec = 0#64 - d.toBitVec := rfl
  have hneg_nat : ((0 : UInt64) - d).toNat = 2 ^ 64 - d.toNat := by
    change ((0 : UInt64) - d).toBitVec.toNat = 2 ^ 64 - d.toNat
    rw [hneg_bv, BitVec.toNat_sub]
    have h0 : (0#64).toNat = 0 := rfl
    have hbv : d.toBitVec.toNat = d.toNat := rfl
    rw [h0, hbv]
    omega
  have hge : 2 ^ 63 ≤ d.toNat ∨ 2 ^ 63 ≤ ((0 : UInt64) - d).toNat := by omega
  have hbit63 : (d.toBitVec ||| ((0 : UInt64) - d).toBitVec).getLsbD 63 = true := by
    rw [BitVec.getLsbD_or]
    rcases hge with h1 | h2
    · have hb : d.toBitVec.getLsbD 63 = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : d.toBitVec.toNat / 2 ^ 63 = 1 := by
          have : d.toBitVec.toNat = d.toNat := rfl
          omega
        rw [hdiv]
        rfl
      rw [hb]
      rfl
    · have hb : ((0 : UInt64) - d).toBitVec.getLsbD 63 = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt2 : ((0 : UInt64) - d).toBitVec.toNat < 2 ^ 64 := ((0 : UInt64) - d).toBitVec.isLt
        have hdiv : ((0 : UInt64) - d).toBitVec.toNat / 2 ^ 63 = 1 := by
          have : ((0 : UInt64) - d).toBitVec.toNat = ((0 : UInt64) - d).toNat := rfl
          omega
        rw [hdiv]
        rfl
      rw [hb]
      simp
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hshift : (((d ||| ((0 : UInt64) - d)) >>> 63).toBitVec).getLsbD i =
      (d.toBitVec ||| ((0 : UInt64) - d).toBitVec).getLsbD (63 + i) := by
    have : ((d ||| ((0 : UInt64) - d)) >>> 63).toBitVec =
        (d.toBitVec ||| ((0 : UInt64) - d).toBitVec) >>> (63 : Nat) := by
      simp [UInt64.toBitVec_shiftRight]
    rw [this, BitVec.getLsbD_ushiftRight]
  rw [hshift]
  cases i with
  | zero =>
    simpa using hbit63
  | succ k =>
    have hlt_false : (d.toBitVec ||| ((0 : UInt64) - d).toBitVec).getLsbD (63 + (k + 1)) = false := by
      apply BitVec.getLsbD_of_ge
      omega
    rw [hlt_false]
    have h1 : (1 : UInt64).toBitVec = 1#64 := rfl
    rw [h1, BitVec.getLsbD_ofNat]
    have htb : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      have hdiv0 : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0]
      rfl
    simp [htb]

theorem ctEqBit_zero : ctEqBit 0 = 1 := by
  decide

theorem ctEqBit_of_ne_zero {acc : UInt64} (h : acc ≠ 0) : ctEqBit acc = 0 := by
  unfold ctEqBit
  rw [msb_or_neg_of_ne_zero acc h]
  decide

theorem ctEqBit_eq_one_iff (acc : UInt64) : ctEqBit acc = 1 ↔ acc = 0 := by
  constructor
  · intro h
    by_cases h0 : acc = 0
    · exact h0
    · rw [ctEqBit_of_ne_zero h0] at h
      exact absurd h (by decide)
  · rintro rfl
    exact ctEqBit_zero

theorem ctEqBit_eq_zero_iff (acc : UInt64) : ctEqBit acc = 0 ↔ acc ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    rw [ctEqBit_zero] at h
    exact absurd h (by decide)
  · exact ctEqBit_of_ne_zero

theorem ctEqBit_is_bit (acc : UInt64) : ctEqBit acc = 0 ∨ ctEqBit acc = 1 := by
  by_cases h0 : acc = 0
  · right; subst h0; exact ctEqBit_zero
  · left; exact ctEqBit_of_ne_zero h0

/-! ============================================================================
    Section 2: Nested Struct & Fixed-Length Array Types, Layout, Values & LowEq
    ============================================================================ -/

/-- Structural types for `@cryptosafe` values: public/secret scalar leaves,
    arbitrarily nested structs with named fields, and fixed-length arrays. -/
inductive Ty where
  | pubWord
  | secWord
  | pubByte
  | secByte
  | pubBool
  | secBool
  | structTy (fields : List (String × Ty))
  | arrayTy (elem : Ty) (len : Nat)

/-- Check whether a type contains any `Secret` field anywhere in its tree. -/
def Ty.containsSecret : Ty → Bool
  | .pubWord => false
  | .secWord => true
  | .pubByte => false
  | .secByte => true
  | .pubBool => false
  | .secBool => true
  | .structTy fields => fieldsContainSecret fields
  | .arrayTy elem len => (len > 0) && elem.containsSecret
where
  fieldsContainSecret : List (String × Ty) → Bool
    | [] => false
    | (_, t) :: rest => t.containsSecret || fieldsContainSecret rest

/-- Static byte size of a type (purely a function of `Ty`, never of runtime data). -/
def Ty.byteSize : Ty → Nat
  | .pubWord => 8
  | .secWord => 8
  | .pubByte => 1
  | .secByte => 1
  | .pubBool => 1
  | .secBool => 1
  | .structTy fields => fieldsByteSize fields
  | .arrayTy elem len => len * elem.byteSize
where
  fieldsByteSize : List (String × Ty) → Nat
    | [] => 0
    | (_, t) :: rest => t.byteSize + fieldsByteSize rest

/-- Total number of scalar leaves in a type (purely a function of `Ty`). -/
def Ty.leafCount : Ty → Nat
  | .pubWord => 1
  | .secWord => 1
  | .pubByte => 1
  | .secByte => 1
  | .pubBool => 1
  | .secBool => 1
  | .structTy fields => fieldsLeafCount fields
  | .arrayTy elem len => len * elem.leafCount
where
  fieldsLeafCount : List (String × Ty) → Nat
    | [] => 0
    | (_, t) :: rest => t.leafCount + fieldsLeafCount rest

/-- Runtime values corresponding to `Ty`. -/
inductive Val where
  | vWord (w : UInt64)
  | vByte (b : UInt8)
  | vBool (b : Bool)
  | vStruct (fields : List (String × Val))
  | vArray (elems : List Val)

mutual
  /-- Structural well-typedness relation `HasTy t v`. -/
  inductive HasTy : Ty → Val → Prop where
    | pubWord (w : UInt64) : HasTy .pubWord (.vWord w)
    | secWord (w : UInt64) : HasTy .secWord (.vWord w)
    | pubByte (b : UInt8) : HasTy .pubByte (.vByte b)
    | secByte (b : UInt8) : HasTy .secByte (.vByte b)
    | pubBool (b : Bool) : HasTy .pubBool (.vBool b)
    | secBool (b : Bool) : HasTy .secBool (.vBool b)
    | structTy {ftys : List (String × Ty)} {fvals : List (String × Val)} :
        HasFieldsTy ftys fvals → HasTy (.structTy ftys) (.vStruct fvals)
    | arrayTy {elem : Ty} {len : Nat} {elems : List Val} :
        HasArrayTy elem len elems → HasTy (.arrayTy elem len) (.vArray elems)

  /-- Field-list well-typedness for structs (exact field names and order). -/
  inductive HasFieldsTy : List (String × Ty) → List (String × Val) → Prop where
    | nil : HasFieldsTy [] []
    | cons {name : String} {t : Ty} {v : Val}
        {ftys : List (String × Ty)} {fvals : List (String × Val)} :
        HasTy t v → HasFieldsTy ftys fvals →
        HasFieldsTy ((name, t) :: ftys) ((name, v) :: fvals)

  /-- Element-list well-typedness for fixed-length arrays of exact length `len`. -/
  inductive HasArrayTy : Ty → Nat → List Val → Prop where
    | nil (elem : Ty) : HasArrayTy elem 0 []
    | cons {elem : Ty} {n : Nat} {v : Val} {vs : List Val} :
        HasTy elem v → HasArrayTy elem n vs →
        HasArrayTy elem (n + 1) (v :: vs)
end

mutual
  /-- Low-equivalence (`LowEq t v1 v2`): `v1` and `v2` have type `t`, agree on all
      public fields/elements, and may differ arbitrarily on all `Secret` leaves. -/
  inductive LowEq : Ty → Val → Val → Prop where
    | pubWord (w : UInt64) : LowEq .pubWord (.vWord w) (.vWord w)
    | secWord (w1 w2 : UInt64) : LowEq .secWord (.vWord w1) (.vWord w2)
    | pubByte (b : UInt8) : LowEq .pubByte (.vByte b) (.vByte b)
    | secByte (b1 b2 : UInt8) : LowEq .secByte (.vByte b1) (.vByte b2)
    | pubBool (b : Bool) : LowEq .pubBool (.vBool b) (.vBool b)
    | secBool (b1 b2 : Bool) : LowEq .secBool (.vBool b1) (.vBool b2)
    | structTy {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)} :
        LowEqFields ftys fv1 fv2 → LowEq (.structTy ftys) (.vStruct fv1) (.vStruct fv2)
    | arrayTy {elem : Ty} {len : Nat} {vs1 vs2 : List Val} :
        LowEqArray elem len vs1 vs2 → LowEq (.arrayTy elem len) (.vArray vs1) (.vArray vs2)

  inductive LowEqFields : List (String × Ty) → List (String × Val) → List (String × Val) → Prop where
    | nil : LowEqFields [] [] []
    | cons {name : String} {t : Ty} {v1 v2 : Val}
        {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)} :
        LowEq t v1 v2 → LowEqFields ftys fv1 fv2 →
        LowEqFields ((name, t) :: ftys) ((name, v1) :: fv1) ((name, v2) :: fv2)

  inductive LowEqArray : Ty → Nat → List Val → List Val → Prop where
    | nil (elem : Ty) : LowEqArray elem 0 [] []
    | cons {elem : Ty} {n : Nat} {v1 v2 : Val} {vs1 vs2 : List Val} :
        LowEq elem v1 v2 → LowEqArray elem n vs1 vs2 →
        LowEqArray elem (n + 1) (v1 :: vs1) (v2 :: vs2)
end

mutual
  /-- Low-equivalent values are well-typed on the left. -/
  theorem lowEq_hasTy_left {t : Ty} {v1 v2 : Val} (h : LowEq t v1 v2) : HasTy t v1 := by
    cases h with
    | pubWord w => exact .pubWord w
    | secWord w1 _ => exact .secWord w1
    | pubByte b => exact .pubByte b
    | secByte b1 _ => exact .secByte b1
    | pubBool b => exact .pubBool b
    | secBool b1 _ => exact .secBool b1
    | structTy hf => exact .structTy (lowEqFields_hasTy_left hf)
    | arrayTy ha => exact .arrayTy (lowEqArray_hasTy_left ha)

  theorem lowEqFields_hasTy_left {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)}
      (h : LowEqFields ftys fv1 fv2) : HasFieldsTy ftys fv1 := by
    cases h with
    | nil => exact .nil
    | cons h1 h2 => exact .cons (lowEq_hasTy_left h1) (lowEqFields_hasTy_left h2)

  theorem lowEqArray_hasTy_left {elem : Ty} {len : Nat} {vs1 vs2 : List Val}
      (h : LowEqArray elem len vs1 vs2) : HasArrayTy elem len vs1 := by
    cases h with
    | nil => exact .nil elem
    | cons h1 h2 => exact .cons (lowEq_hasTy_left h1) (lowEqArray_hasTy_left h2)
end

mutual
  /-- Low-equivalent values are well-typed on the right. -/
  theorem lowEq_hasTy_right {t : Ty} {v1 v2 : Val} (h : LowEq t v1 v2) : HasTy t v2 := by
    cases h with
    | pubWord w => exact .pubWord w
    | secWord _ w2 => exact .secWord w2
    | pubByte b => exact .pubByte b
    | secByte _ b2 => exact .secByte b2
    | pubBool b => exact .pubBool b
    | secBool _ b2 => exact .secBool b2
    | structTy hf => exact .structTy (lowEqFields_hasTy_right hf)
    | arrayTy ha => exact .arrayTy (lowEqArray_hasTy_right ha)

  theorem lowEqFields_hasTy_right {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)}
      (h : LowEqFields ftys fv1 fv2) : HasFieldsTy ftys fv2 := by
    cases h with
    | nil => exact .nil
    | cons h1 h2 => exact .cons (lowEq_hasTy_right h1) (lowEqFields_hasTy_right h2)

  theorem lowEqArray_hasTy_right {elem : Ty} {len : Nat} {vs1 vs2 : List Val}
      (h : LowEqArray elem len vs1 vs2) : HasArrayTy elem len vs2 := by
    cases h with
    | nil => exact .nil elem
    | cons h1 h2 => exact .cons (lowEq_hasTy_right h1) (lowEqArray_hasTy_right h2)
end

mutual
  /-- Reflexivity of `LowEq` for well-typed values. -/
  theorem lowEq_refl {t : Ty} {v : Val} (h : HasTy t v) : LowEq t v v := by
    cases h with
    | pubWord w => exact .pubWord w
    | secWord w => exact .secWord w w
    | pubByte b => exact .pubByte b
    | secByte b => exact .secByte b b
    | pubBool b => exact .pubBool b
    | secBool b => exact .secBool b b
    | structTy hf => exact .structTy (lowEqFields_refl hf)
    | arrayTy ha => exact .arrayTy (lowEqArray_refl ha)

  theorem lowEqFields_refl {ftys : List (String × Ty)} {fv : List (String × Val)}
      (h : HasFieldsTy ftys fv) : LowEqFields ftys fv fv := by
    cases h with
    | nil => exact .nil
    | cons h1 h2 => exact .cons (lowEq_refl h1) (lowEqFields_refl h2)

  theorem lowEqArray_refl {elem : Ty} {len : Nat} {vs : List Val}
      (h : HasArrayTy elem len vs) : LowEqArray elem len vs vs := by
    cases h with
    | nil => exact .nil elem
    | cons h1 h2 => exact .cons (lowEq_refl h1) (lowEqArray_refl h2)
end

mutual
  /-- Symmetry of `LowEq`. -/
  theorem lowEq_symm {t : Ty} {v1 v2 : Val} (h : LowEq t v1 v2) : LowEq t v2 v1 := by
    cases h with
    | pubWord w => exact .pubWord w
    | secWord w1 w2 => exact .secWord w2 w1
    | pubByte b => exact .pubByte b
    | secByte b1 b2 => exact .secByte b2 b1
    | pubBool b => exact .pubBool b
    | secBool b1 b2 => exact .secBool b2 b1
    | structTy hf => exact .structTy (lowEqFields_symm hf)
    | arrayTy ha => exact .arrayTy (lowEqArray_symm ha)

  theorem lowEqFields_symm {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)}
      (h : LowEqFields ftys fv1 fv2) : LowEqFields ftys fv2 fv1 := by
    cases h with
    | nil => exact .nil
    | cons h1 h2 => exact .cons (lowEq_symm h1) (lowEqFields_symm h2)

  theorem lowEqArray_symm {elem : Ty} {len : Nat} {vs1 vs2 : List Val}
      (h : LowEqArray elem len vs1 vs2) : LowEqArray elem len vs2 vs1 := by
    cases h with
    | nil => exact .nil elem
    | cons h1 h2 => exact .cons (lowEq_symm h1) (lowEqArray_symm h2)
end

mutual
  /-- Transitivity of `LowEq`. -/
  theorem lowEq_trans {t : Ty} {v1 v2 v3 : Val}
      (h12 : LowEq t v1 v2) (h23 : LowEq t v2 v3) : LowEq t v1 v3 := by
    cases h12 with
    | pubWord w =>
      cases h23 with
      | pubWord => exact .pubWord w
    | secWord w1 _ =>
      cases h23 with
      | secWord _ w3 => exact .secWord w1 w3
    | pubByte b =>
      cases h23 with
      | pubByte => exact .pubByte b
    | secByte b1 _ =>
      cases h23 with
      | secByte _ b3 => exact .secByte b1 b3
    | pubBool b =>
      cases h23 with
      | pubBool => exact .pubBool b
    | secBool b1 _ =>
      cases h23 with
      | secBool _ b3 => exact .secBool b1 b3
    | structTy hf12 =>
      cases h23 with
      | structTy hf23 => exact .structTy (lowEqFields_trans hf12 hf23)
    | arrayTy ha12 =>
      cases h23 with
      | arrayTy ha23 => exact .arrayTy (lowEqArray_trans ha12 ha23)

  theorem lowEqFields_trans {ftys : List (String × Ty)} {fv1 fv2 fv3 : List (String × Val)}
      (h12 : LowEqFields ftys fv1 fv2) (h23 : LowEqFields ftys fv2 fv3) :
      LowEqFields ftys fv1 fv3 := by
    cases h12 with
    | nil =>
      cases h23 with
      | nil => exact .nil
    | cons ha hb =>
      cases h23 with
      | cons hc hd => exact .cons (lowEq_trans ha hc) (lowEqFields_trans hb hd)

  theorem lowEqArray_trans {elem : Ty} {len : Nat} {vs1 vs2 vs3 : List Val}
      (h12 : LowEqArray elem len vs1 vs2) (h23 : LowEqArray elem len vs2 vs3) :
      LowEqArray elem len vs1 vs3 := by
    cases h12 with
    | nil =>
      cases h23 with
      | nil => exact .nil elem
    | cons ha hb =>
      cases h23 with
      | cons hc hd => exact .cons (lowEq_trans ha hc) (lowEqArray_trans hb hd)
end

/-! ============================================================================
    Section 3: Microarchitectural Leakage Trace Model (Branches + Memory)
    ============================================================================ -/

/-- Observable microarchitectural execution events tracked by the constant-time
    leakage semantics (standard PC + memory-address attacker model). -/
inductive TraceEvent where
  | memLoad (baseId : Nat) (offset : Nat) (width : Nat)
  | aluXor (width : Nat)
  | aluOr
  | aluZeroTest
  | branch (taken : Bool) (onSecret : Bool)
  | memLoadSecretAddr (offset : Nat)
  deriving DecidableEq, BEq

/-- Execution trace: ordered list of microarchitectural leakage events. -/
abbrev Trace := List TraceEvent

/-- Predicate: event executes zero branches and zero secret-indexed memory loads. -/
def TraceEvent.isBranchless : TraceEvent → Bool
  | .memLoad _ _ _ => true
  | .aluXor _ => true
  | .aluOr => true
  | .aluZeroTest => true
  | .branch _ _ => false
  | .memLoadSecretAddr _ => false

/-- A trace is completely branchless (no conditional branches or secret-indexed loads). -/
def Trace.isBranchless (tr : Trace) : Prop :=
  ∀ e ∈ tr, e.isBranchless = true

/-- A trace contains zero secret-dependent conditional branches. -/
def Trace.noSecretBranch (tr : Trace) : Prop :=
  ∀ e ∈ tr, ∀ taken : Bool, e ≠ TraceEvent.branch taken true

/-- A trace contains zero secret-dependent memory accesses. -/
def Trace.noSecretMemAccess (tr : Trace) : Prop :=
  ∀ e ∈ tr, ∀ off : Nat, e ≠ TraceEvent.memLoadSecretAddr off

/-- Extract the exact sequence of `(baseId, offset, width)` memory accesses from a trace. -/
def Trace.memAddresses : Trace → List (Nat × Nat × Nat)
  | [] => []
  | .memLoad bid off w :: rest => (bid, off, w) :: Trace.memAddresses rest
  | _ :: rest => Trace.memAddresses rest

/-- Extract the exact sequence of conditional branch outcomes from a trace. -/
def Trace.branchSeq : Trace → List Bool
  | [] => []
  | .branch taken _ :: rest => taken :: Trace.branchSeq rest
  | _ :: rest => Trace.branchSeq rest

/-- Count the number of `memLoad` events in a trace. -/
def Trace.memLoadCount : Trace → Nat
  | [] => 0
  | .memLoad _ _ _ :: rest => 1 + Trace.memLoadCount rest
  | _ :: rest => Trace.memLoadCount rest

theorem Trace.isBranchless_append {t1 t2 : Trace}
    (h1 : Trace.isBranchless t1) (h2 : Trace.isBranchless t2) :
    Trace.isBranchless (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.mp he with hm1 | hm2
  · exact h1 e hm1
  · exact h2 e hm2

theorem Trace.isBranchless_implies_noSecretBranch {tr : Trace} (h : Trace.isBranchless tr) :
    Trace.noSecretBranch tr := by
  intro e he taken hEq
  have hb := h e he
  rw [hEq] at hb
  cases hb

theorem Trace.isBranchless_implies_noSecretMemAccess {tr : Trace} (h : Trace.isBranchless tr) :
    Trace.noSecretMemAccess tr := by
  intro e he off hEq
  have hb := h e he
  rw [hEq] at hb
  cases hb

theorem Trace.isBranchless_implies_branchSeq_empty {tr : Trace} (h : Trace.isBranchless tr) :
    Trace.branchSeq tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have he : e.isBranchless = true := h e (List.mem_cons_self ..)
    have hrest : Trace.isBranchless rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases e with
    | memLoad _ _ _ => exact ih hrest
    | aluXor _ => exact ih hrest
    | aluOr => exact ih hrest
    | aluZeroTest => exact ih hrest
    | branch _ _ => cases he
    | memLoadSecretAddr _ => cases he

theorem Trace.memLoadCount_append (t1 t2 : Trace) :
    Trace.memLoadCount (t1 ++ t2) = Trace.memLoadCount t1 + Trace.memLoadCount t2 := by
  induction t1 with
  | nil => simp [Trace.memLoadCount]
  | cons e rest ih =>
    cases e <;> simp [Trace.memLoadCount, ih, Nat.add_assoc]

/-! ============================================================================
    Section 4: Constant-Time Structural Equality & Static Type-Only Reference Trace
    ============================================================================ -/

/-- Purely static microarchitectural trace emitted when comparing two objects of type `t`
    stored at base byte offsets `offL` (object `0`) and `offR` (object `1`).
    Depends EXCLUSIVELY on `(offL, offR, t)` — zero runtime values! -/
def staticTraceAt (offL offR : Nat) : Ty → Trace
  | .pubWord => [.memLoad 0 offL 8, .memLoad 1 offR 8, .aluXor 8]
  | .secWord => [.memLoad 0 offL 8, .memLoad 1 offR 8, .aluXor 8]
  | .pubByte => [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1]
  | .secByte => [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1]
  | .pubBool => [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1]
  | .secBool => [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1]
  | .structTy fields => staticTraceFields offL offR fields
  | .arrayTy elem len => staticTraceArray offL offR elem len
where
  staticTraceFields (offL offR : Nat) : List (String × Ty) → Trace
    | [] => []
    | (_, t) :: rest =>
        staticTraceAt offL offR t ++ [.aluOr] ++
        staticTraceFields (offL + t.byteSize) (offR + t.byteSize) rest
  staticTraceArray (offL offR : Nat) (elem : Ty) : Nat → Trace
    | 0 => []
    | n + 1 =>
        staticTraceAt offL offR elem ++ [.aluOr] ++
        staticTraceArray (offL + elem.byteSize) (offR + elem.byteSize) elem n

/-- Top-level static trace for `ctStructEq` on type `t`. -/
def staticTrace (t : Ty) : Trace :=
  staticTraceAt 0 0 t ++ [.aluZeroTest]

/-- Constant-time branchless structural difference evaluator with exact address trace.
    Returns `(diffWord, trace)` where `diffWord = 0` iff `v1 = v2` (for well-typed inputs). -/
def ctDiffAt (offL offR : Nat) : Ty → Val → Val → UInt64 × Trace
  | .pubWord, .vWord w1, .vWord w2 =>
      (ctXor64 w1 w2, [.memLoad 0 offL 8, .memLoad 1 offR 8, .aluXor 8])
  | .secWord, .vWord w1, .vWord w2 =>
      (ctXor64 w1 w2, [.memLoad 0 offL 8, .memLoad 1 offR 8, .aluXor 8])
  | .pubByte, .vByte b1, .vByte b2 =>
      (ctZeroExtend8 (ctXor8 b1 b2), [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1])
  | .secByte, .vByte b1, .vByte b2 =>
      (ctZeroExtend8 (ctXor8 b1 b2), [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1])
  | .pubBool, .vBool b1, .vBool b2 =>
      (ctXorBool b1 b2, [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1])
  | .secBool, .vBool b1, .vBool b2 =>
      (ctXorBool b1 b2, [.memLoad 0 offL 1, .memLoad 1 offR 1, .aluXor 1])
  | .structTy ftys, .vStruct fv1, .vStruct fv2 =>
      ctDiffFields offL offR ftys fv1 fv2
  | .arrayTy elem len, .vArray vs1, .vArray vs2 =>
      ctDiffArray offL offR elem len vs1 vs2
  | _, _, _ => (1, [])
where
  ctDiffFields (offL offR : Nat) :
      List (String × Ty) → List (String × Val) → List (String × Val) → UInt64 × Trace
    | [], [], [] => (0, [])
    | (_, t) :: ftys, (_, v1) :: fv1, (_, v2) :: fv2 =>
        let (d1, tr1) := ctDiffAt offL offR t v1 v2
        let (d2, tr2) := ctDiffFields (offL + t.byteSize) (offR + t.byteSize) ftys fv1 fv2
        (ctOr64 d1 d2, tr1 ++ [.aluOr] ++ tr2)
    | _, _, _ => (1, [])
  ctDiffArray (offL offR : Nat) (elem : Ty) :
      Nat → List Val → List Val → UInt64 × Trace
    | 0, [], [] => (0, [])
    | n + 1, v1 :: vs1, v2 :: vs2 =>
        let (d1, tr1) := ctDiffAt offL offR elem v1 v2
        let (d2, tr2) := ctDiffArray (offL + elem.byteSize) (offR + elem.byteSize) elem n vs1 vs2
        (ctOr64 d1 d2, tr1 ++ [.aluOr] ++ tr2)
    | _, _, _ => (1, [])

/-- Constant-time `@cryptosafe` structural equality returning a branchless `0`/`1` bit
    (suitable for `Secret<bool>` / `Secret<u64>` mask outputs) and its exact trace. -/
def ctStructEqBit (t : Ty) (v1 v2 : Val) : UInt64 × Trace :=
  let (acc, tr) := ctDiffAt 0 0 t v1 v2
  (ctEqBit acc, tr ++ [.aluZeroTest])

/-- Constant-time `@cryptosafe` structural equality returning a `Bool` and its exact trace. -/
def ctStructEq (t : Ty) (v1 v2 : Val) : Bool × Trace :=
  let (bit, tr) := ctStructEqBit t v1 v2
  (bit == 1, tr)

/-! ============================================================================
    Section 5: Functional Correctness & Exact Trace-Indistinguishability Proofs
    ============================================================================ -/

mutual
  /-- Theorem 1 (Functional Correctness of `ctDiffAt`):
      For any well-typed pair `(v1, v2)` of type `t` at arbitrary offsets `(offL, offR)`,
      the accumulated difference word is `0` if and only if `v1 = v2`. -/
  theorem ctDiffAt_eq_zero_iff (offL offR : Nat) {t : Ty} {v1 v2 : Val}
      (h1 : HasTy t v1) (h2 : HasTy t v2) :
      (ctDiffAt offL offR t v1 v2).1 = 0 ↔ v1 = v2 := by
    cases h1 with
    | pubWord w1 =>
      cases h2 with
      | pubWord w2 =>
        simp only [ctDiffAt, ctXor64_eq_zero_iff, Val.vWord.injEq]
    | secWord w1 =>
      cases h2 with
      | secWord w2 =>
        simp only [ctDiffAt, ctXor64_eq_zero_iff, Val.vWord.injEq]
    | pubByte b1 =>
      cases h2 with
      | pubByte b2 =>
        simp only [ctDiffAt, ctZeroExtend8_eq_zero_iff, ctXor8_eq_zero_iff, Val.vByte.injEq]
    | secByte b1 =>
      cases h2 with
      | secByte b2 =>
        simp only [ctDiffAt, ctZeroExtend8_eq_zero_iff, ctXor8_eq_zero_iff, Val.vByte.injEq]
    | pubBool b1 =>
      cases h2 with
      | pubBool b2 =>
        simp only [ctDiffAt, ctXorBool_eq_zero_iff, Val.vBool.injEq]
    | secBool b1 =>
      cases h2 with
      | secBool b2 =>
        simp only [ctDiffAt, ctXorBool_eq_zero_iff, Val.vBool.injEq]
    | structTy hf1 =>
      cases h2 with
      | structTy hf2 =>
        simp only [ctDiffAt, Val.vStruct.injEq]
        exact ctDiffFields_eq_zero_iff offL offR hf1 hf2
    | arrayTy ha1 =>
      cases h2 with
      | arrayTy ha2 =>
        simp only [ctDiffAt, Val.vArray.injEq]
        exact ctDiffArray_eq_zero_iff offL offR ha1 ha2

  theorem ctDiffFields_eq_zero_iff (offL offR : Nat)
      {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)}
      (h1 : HasFieldsTy ftys fv1) (h2 : HasFieldsTy ftys fv2) :
      (ctDiffAt.ctDiffFields offL offR ftys fv1 fv2).1 = 0 ↔ fv1 = fv2 := by
    cases h1 with
    | nil =>
      cases h2 with
      | nil => simp [ctDiffAt.ctDiffFields]
    | cons hv1 hrest1 =>
      cases h2 with
      | cons hv2 hrest2 =>
        simp only [ctDiffAt.ctDiffFields, ctOr64_eq_zero_iff]
        rw [ctDiffAt_eq_zero_iff offL offR hv1 hv2,
            ctDiffFields_eq_zero_iff (offL + _) (offR + _) hrest1 hrest2]
        simp

  theorem ctDiffArray_eq_zero_iff (offL offR : Nat)
      {elem : Ty} {len : Nat} {vs1 vs2 : List Val}
      (h1 : HasArrayTy elem len vs1) (h2 : HasArrayTy elem len vs2) :
      (ctDiffAt.ctDiffArray offL offR elem len vs1 vs2).1 = 0 ↔ vs1 = vs2 := by
    cases h1 with
    | nil =>
      cases h2 with
      | nil => simp [ctDiffAt.ctDiffArray]
    | cons hv1 hrest1 =>
      cases h2 with
      | cons hv2 hrest2 =>
        simp only [ctDiffAt.ctDiffArray, ctOr64_eq_zero_iff]
        rw [ctDiffAt_eq_zero_iff offL offR hv1 hv2,
            ctDiffArray_eq_zero_iff (offL + elem.byteSize) (offR + elem.byteSize) hrest1 hrest2]
        simp
end

/-- Theorem 2 (Constant-Time Bit Output Soundness): `ctStructEqBit` returns `1` iff `v1 = v2`. -/
theorem ctStructEqBit_eq_one_iff {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    (ctStructEqBit t v1 v2).1 = 1 ↔ v1 = v2 := by
  simp only [ctStructEqBit, ctEqBit_eq_one_iff]
  exact ctDiffAt_eq_zero_iff 0 0 h1 h2

/-- Theorem 3 (Constant-Time Bit Output Inequality Soundness): `ctStructEqBit` returns `0` iff `v1 ≠ v2`. -/
theorem ctStructEqBit_eq_zero_iff {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    (ctStructEqBit t v1 v2).1 = 0 ↔ v1 ≠ v2 := by
  simp only [ctStructEqBit, ctEqBit_eq_zero_iff, ne_eq]
  rw [ctDiffAt_eq_zero_iff 0 0 h1 h2]

/-- Theorem 4 (Top-Level Boolean Structural Equality Soundness):
    `(ctStructEq t v1 v2).1 = true ↔ v1 = v2`. -/
theorem ctStructEq_eq_true_iff {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    (ctStructEq t v1 v2).1 = true ↔ v1 = v2 := by
  simp only [ctStructEq, beq_iff_eq]
  exact ctStructEqBit_eq_one_iff h1 h2

/-- Theorem 5 (Equivalence Relation Properties of `ctStructEq`):
    Reflexivity, symmetry, and transitivity over well-typed values. -/
theorem ctStructEq_refl {t : Ty} {v : Val} (h : HasTy t v) :
    (ctStructEq t v v).1 = true :=
  (ctStructEq_eq_true_iff h h).mpr rfl

theorem ctStructEq_symm {t : Ty} {v1 v2 : Val} (h1 : HasTy t v1) (h2 : HasTy t v2) :
    (ctStructEq t v1 v2).1 = (ctStructEq t v2 v1).1 := by
  cases h : (ctStructEq t v1 v2).1 with
  | true =>
    have heq : v1 = v2 := (ctStructEq_eq_true_iff h1 h2).mp h
    subst heq
    exact (ctStructEq_refl h1).symm
  | false =>
    cases h' : (ctStructEq t v2 v1).1 with
    | false => rfl
    | true =>
      have heq : v2 = v1 := (ctStructEq_eq_true_iff h2 h1).mp h'
      subst heq
      have htrue := ctStructEq_refl h2
      rw [htrue] at h
      cases h

theorem ctStructEq_trans {t : Ty} {v1 v2 v3 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) (h3 : HasTy t v3)
    (h12 : (ctStructEq t v1 v2).1 = true) (h23 : (ctStructEq t v2 v3).1 = true) :
    (ctStructEq t v1 v3).1 = true := by
  have e12 : v1 = v2 := (ctStructEq_eq_true_iff h1 h2).mp h12
  have e23 : v2 = v3 := (ctStructEq_eq_true_iff h2 h3).mp h23
  exact (ctStructEq_eq_true_iff h1 h3).mpr (e12.trans e23)

mutual
  /-- Theorem 6 (Exact Type-Only Trace Determinism for `ctDiffAt`):
      For ALL well-typed values `v1, v2` of type `t`, the emitted microarchitectural trace
      equals the purely static `staticTraceAt offL offR t` — completely independent of both
      public and `Secret` runtime values! -/
  theorem ctDiffAt_trace_eq_staticTraceAt (offL offR : Nat) {t : Ty} {v1 v2 : Val}
      (h1 : HasTy t v1) (h2 : HasTy t v2) :
      (ctDiffAt offL offR t v1 v2).2 = staticTraceAt offL offR t := by
    cases h1 with
    | pubWord _ => cases h2 with | pubWord _ => simp [ctDiffAt, staticTraceAt]
    | secWord _ => cases h2 with | secWord _ => simp [ctDiffAt, staticTraceAt]
    | pubByte _ => cases h2 with | pubByte _ => simp [ctDiffAt, staticTraceAt]
    | secByte _ => cases h2 with | secByte _ => simp [ctDiffAt, staticTraceAt]
    | pubBool _ => cases h2 with | pubBool _ => simp [ctDiffAt, staticTraceAt]
    | secBool _ => cases h2 with | secBool _ => simp [ctDiffAt, staticTraceAt]
    | structTy hf1 =>
      cases h2 with
      | structTy hf2 =>
        simp only [ctDiffAt, staticTraceAt]
        exact ctDiffFields_trace_eq_staticTraceFields offL offR hf1 hf2
    | arrayTy ha1 =>
      cases h2 with
      | arrayTy ha2 =>
        simp only [ctDiffAt, staticTraceAt]
        exact ctDiffArray_trace_eq_staticTraceArray offL offR ha1 ha2

  theorem ctDiffFields_trace_eq_staticTraceFields (offL offR : Nat)
      {ftys : List (String × Ty)} {fv1 fv2 : List (String × Val)}
      (h1 : HasFieldsTy ftys fv1) (h2 : HasFieldsTy ftys fv2) :
      (ctDiffAt.ctDiffFields offL offR ftys fv1 fv2).2 =
        staticTraceAt.staticTraceFields offL offR ftys := by
    cases h1 with
    | nil => cases h2 with | nil => simp [ctDiffAt.ctDiffFields, staticTraceAt.staticTraceFields]
    | cons hv1 hrest1 =>
      cases h2 with
      | cons hv2 hrest2 =>
        simp only [ctDiffAt.ctDiffFields, staticTraceAt.staticTraceFields]
        rw [ctDiffAt_trace_eq_staticTraceAt offL offR hv1 hv2,
            ctDiffFields_trace_eq_staticTraceFields (offL + _) (offR + _) hrest1 hrest2]

  theorem ctDiffArray_trace_eq_staticTraceArray (offL offR : Nat)
      {elem : Ty} {len : Nat} {vs1 vs2 : List Val}
      (h1 : HasArrayTy elem len vs1) (h2 : HasArrayTy elem len vs2) :
      (ctDiffAt.ctDiffArray offL offR elem len vs1 vs2).2 =
        staticTraceAt.staticTraceArray offL offR elem len := by
    cases h1 with
    | nil => cases h2 with | nil => simp [ctDiffAt.ctDiffArray, staticTraceAt.staticTraceArray]
    | @cons _ n _ _ hv1 hrest1 =>
      cases h2 with
      | cons hv2 hrest2 =>
        simp only [ctDiffAt.ctDiffArray, staticTraceAt.staticTraceArray]
        rw [ctDiffAt_trace_eq_staticTraceAt offL offR hv1 hv2,
            ctDiffArray_trace_eq_staticTraceArray
              (offL + elem.byteSize) (offR + elem.byteSize) (len := n) hrest1 hrest2]
end

/-- Theorem 7 (Top-Level Static Trace Determinism):
    `(ctStructEq t v1 v2).2 = staticTrace t` for all well-typed `v1, v2`. -/
theorem ctStructEq_trace_eq_staticTrace {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    (ctStructEq t v1 v2).2 = staticTrace t := by
  simp only [ctStructEq, ctStructEqBit, staticTrace]
  rw [ctDiffAt_trace_eq_staticTraceAt 0 0 h1 h2]

/-- Theorem 8 (Full Trace-Indistinguishability / Constant-Time Non-Interference):
    For ANY two pairs `(v1, v2)` and `(v1', v2')` of well-typed values of type `t`,
    their complete microarchitectural traces are bit-for-bit identical. -/
theorem ctStructEq_trace_indistinguishable {t : Ty} {v1 v2 v1' v2' : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) (h1' : HasTy t v1') (h2' : HasTy t v2') :
    (ctStructEq t v1 v2).2 = (ctStructEq t v1' v2').2 := by
  rw [ctStructEq_trace_eq_staticTrace h1 h2, ctStructEq_trace_eq_staticTrace h1' h2']

/-- Theorem 9 (Low-Equivalence Trace-Indistinguishability):
    If `v1 ≈_L v1'` and `v2 ≈_L v2'` (agreeing on public fields while `Secret` fields
    vary arbitrarily), then `ctStructEq` produces identical traces, identical memory
    access sequences, identical branch sequences, and identical timing lengths. -/
theorem ctStructEq_lowEq_trace_eq {t : Ty} {v1 v2 v1' v2' : Val}
    (hL1 : LowEq t v1 v1') (hL2 : LowEq t v2 v2') :
    (ctStructEq t v1 v2).2 = (ctStructEq t v1' v2').2 ∧
    Trace.memAddresses (ctStructEq t v1 v2).2 = Trace.memAddresses (ctStructEq t v1' v2').2 ∧
    Trace.branchSeq (ctStructEq t v1 v2).2 = Trace.branchSeq (ctStructEq t v1' v2').2 ∧
    (ctStructEq t v1 v2).2.length = (ctStructEq t v1' v2').2.length := by
  have htr : (ctStructEq t v1 v2).2 = (ctStructEq t v1' v2').2 :=
    ctStructEq_trace_indistinguishable
      (lowEq_hasTy_left hL1) (lowEq_hasTy_left hL2)
      (lowEq_hasTy_right hL1) (lowEq_hasTy_right hL2)
  exact ⟨htr, congrArg Trace.memAddresses htr, congrArg Trace.branchSeq htr,
         congrArg List.length htr⟩

mutual
  /-- Theorem 10 (Branchless Execution of `staticTraceAt`):
      Every event in `staticTraceAt offL offR t` is strictly branchless. -/
  theorem staticTraceAt_isBranchless (offL offR : Nat) (t : Ty) :
      Trace.isBranchless (staticTraceAt offL offR t) := by
    cases t with
    | pubWord | secWord | pubByte | secByte | pubBool | secBool =>
      intro e he
      simp only [staticTraceAt, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
    | structTy fields =>
      simp only [staticTraceAt]
      exact staticTraceFields_isBranchless offL offR fields
    | arrayTy elem len =>
      simp only [staticTraceAt]
      exact staticTraceArray_isBranchless offL offR elem len

  theorem staticTraceFields_isBranchless (offL offR : Nat) (fields : List (String × Ty)) :
      Trace.isBranchless (staticTraceAt.staticTraceFields offL offR fields) := by
    cases fields with
    | nil =>
      intro e he
      simp only [staticTraceAt.staticTraceFields, List.not_mem_nil] at he
    | cons hd rest =>
      rcases hd with ⟨_, t⟩
      simp only [staticTraceAt.staticTraceFields]
      apply Trace.isBranchless_append
      · apply Trace.isBranchless_append
        · exact staticTraceAt_isBranchless offL offR t
        · intro e he
          simp only [List.mem_singleton] at he
          subst he; rfl
      · exact staticTraceFields_isBranchless (offL + t.byteSize) (offR + t.byteSize) rest

  theorem staticTraceArray_isBranchless (offL offR : Nat) (elem : Ty) (len : Nat) :
      Trace.isBranchless (staticTraceAt.staticTraceArray offL offR elem len) := by
    cases len with
    | zero =>
      intro e he
      simp only [staticTraceAt.staticTraceArray, List.not_mem_nil] at he
    | succ n =>
      simp only [staticTraceAt.staticTraceArray]
      apply Trace.isBranchless_append
      · apply Trace.isBranchless_append
        · exact staticTraceAt_isBranchless offL offR elem
        · intro e he
          simp only [List.mem_singleton] at he
          subst he; rfl
      · exact staticTraceArray_isBranchless
          (offL + elem.byteSize) (offR + elem.byteSize) elem n
end

/-- Theorem 11 (Zero Secret-Dependent Branches & Zero Secret-Dependent Memory Accesses):
    For any well-typed `v1, v2`, `ctStructEq t v1 v2` is completely branchless, emits
    zero secret-dependent branches, emits zero conditional branches at all (`branchSeq = []`),
    and performs zero secret-dependent memory accesses. -/
theorem ctStructEq_constant_time_security {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    Trace.isBranchless (ctStructEq t v1 v2).2 ∧
    Trace.noSecretBranch (ctStructEq t v1 v2).2 ∧
    Trace.noSecretMemAccess (ctStructEq t v1 v2).2 ∧
    Trace.branchSeq (ctStructEq t v1 v2).2 = [] := by
  rw [ctStructEq_trace_eq_staticTrace h1 h2]
  have hbl : Trace.isBranchless (staticTrace t) := by
    unfold staticTrace
    apply Trace.isBranchless_append (staticTraceAt_isBranchless 0 0 t)
    intro e he
    simp only [List.mem_singleton] at he
    subst he; rfl
  exact ⟨hbl,
         Trace.isBranchless_implies_noSecretBranch hbl,
         Trace.isBranchless_implies_noSecretMemAccess hbl,
         Trace.isBranchless_implies_branchSeq_empty hbl⟩

/-- Memory access bounds predicate: every `memLoad bid off w` lies strictly inside
    `[offL, offL + sz]` (for `bid = 0`) or `[offR, offR + sz]` (for `bid = 1`). -/
def MemInBounds (offL offR sz : Nat) (tr : Trace) : Prop :=
  ∀ bid off w, TraceEvent.memLoad bid off w ∈ tr →
    (bid = 0 ∧ offL ≤ off ∧ off + w ≤ offL + sz) ∨
    (bid = 1 ∧ offR ≤ off ∧ off + w ≤ offR + sz)

private theorem memInBounds_mono {offL offR offL' offR' sz sz' : Nat} {tr : Trace}
    (hL1 : offL' ≤ offL) (hR1 : offR' ≤ offR)
    (hL2 : offL + sz ≤ offL' + sz') (hR2 : offR + sz ≤ offR' + sz')
    (h : MemInBounds offL offR sz tr) :
    MemInBounds offL' offR' sz' tr := by
  intro bid off w hmem
  rcases h bid off w hmem with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  · left; omega
  · right; omega

private theorem memInBounds_append {offL offR sz : Nat} {t1 t2 : Trace}
    (h1 : MemInBounds offL offR sz t1) (h2 : MemInBounds offL offR sz t2) :
    MemInBounds offL offR sz (t1 ++ t2) := by
  intro bid off w hmem
  rcases List.mem_append.mp hmem with hm1 | hm2
  · exact h1 bid off w hm1
  · exact h2 bid off w hm2

mutual
  /-- Theorem 12 (Memory Access Bounds Safety of `staticTraceAt`):
      Every `memLoad` emitted for type `t` accesses only bytes within `[offL, offL + t.byteSize]`
      (operand 0) or `[offR, offR + t.byteSize]` (operand 1). -/
  theorem staticTraceAt_memInBounds (offL offR : Nat) (t : Ty) :
      MemInBounds offL offR t.byteSize (staticTraceAt offL offR t) := by
    cases t with
    | pubWord | secWord =>
      intro bid off w hmem
      simp only [staticTraceAt, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · injection h1 with hbid hoff hw; subst hbid; subst hoff; subst hw
        left; simp [Ty.byteSize]
      · injection h2 with hbid hoff hw; subst hbid; subst hoff; subst hw
        right; simp [Ty.byteSize]
      · cases h3
    | pubByte | secByte | pubBool | secBool =>
      intro bid off w hmem
      simp only [staticTraceAt, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · injection h1 with hbid hoff hw; subst hbid; subst hoff; subst hw
        left; simp [Ty.byteSize]
      · injection h2 with hbid hoff hw; subst hbid; subst hoff; subst hw
        right; simp [Ty.byteSize]
      · cases h3
    | structTy fields =>
      simp only [staticTraceAt, Ty.byteSize]
      exact staticTraceFields_memInBounds offL offR fields
    | arrayTy elem len =>
      simp only [staticTraceAt, Ty.byteSize]
      exact staticTraceArray_memInBounds offL offR elem len

  theorem staticTraceFields_memInBounds (offL offR : Nat) (fields : List (String × Ty)) :
      MemInBounds offL offR (Ty.byteSize.fieldsByteSize fields)
        (staticTraceAt.staticTraceFields offL offR fields) := by
    cases fields with
    | nil =>
      intro bid off w hmem
      simp only [staticTraceAt.staticTraceFields, List.not_mem_nil] at hmem
    | cons hd rest =>
      rcases hd with ⟨_, t⟩
      simp only [staticTraceAt.staticTraceFields, Ty.byteSize.fieldsByteSize]
      apply memInBounds_append
      · apply memInBounds_append
        · exact memInBounds_mono (Nat.le_refl _) (Nat.le_refl _)
            (by omega) (by omega) (staticTraceAt_memInBounds offL offR t)
        · intro bid off w hmem
          simp only [List.mem_singleton] at hmem
          cases hmem
      · exact memInBounds_mono (by omega) (by omega) (by omega) (by omega)
          (staticTraceFields_memInBounds (offL + t.byteSize) (offR + t.byteSize) rest)

  theorem staticTraceArray_memInBounds (offL offR : Nat) (elem : Ty) (len : Nat) :
      MemInBounds offL offR (len * elem.byteSize)
        (staticTraceAt.staticTraceArray offL offR elem len) := by
    cases len with
    | zero =>
      intro bid off w hmem
      simp only [staticTraceAt.staticTraceArray, List.not_mem_nil] at hmem
    | succ n =>
      simp only [staticTraceAt.staticTraceArray, Nat.succ_mul]
      apply memInBounds_append
      · apply memInBounds_append
        · exact memInBounds_mono (Nat.le_refl _) (Nat.le_refl _)
            (by omega) (by omega) (staticTraceAt_memInBounds offL offR elem)
        · intro bid off w hmem
          simp only [List.mem_singleton] at hmem
          cases hmem
      · exact memInBounds_mono (by omega) (by omega) (by omega) (by omega)
          (staticTraceArray_memInBounds (offL + elem.byteSize) (offR + elem.byteSize) elem n)
end

/-- Theorem 13 (Top-Level Memory Bounds Safety for `ctStructEq`):
    Every memory read performed by `ctStructEq t v1 v2` accesses bytes strictly within
    `[0, t.byteSize]` of either operand `0` or operand `1`. -/
theorem ctStructEq_mem_in_bounds {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    MemInBounds 0 0 t.byteSize (ctStructEq t v1 v2).2 := by
  rw [ctStructEq_trace_eq_staticTrace h1 h2]
  unfold staticTrace
  apply memInBounds_append (staticTraceAt_memInBounds 0 0 t)
  intro bid off w hmem
  simp only [List.mem_singleton] at hmem
  cases hmem

mutual
  /-- Theorem 14 (Full-Tree Leaf Coverage / Zero Early Exit):
      `staticTraceAt` performs exactly `2 * t.leafCount` memory loads. -/
  theorem staticTraceAt_memLoadCount (offL offR : Nat) (t : Ty) :
      Trace.memLoadCount (staticTraceAt offL offR t) = 2 * t.leafCount := by
    cases t with
    | pubWord | secWord | pubByte | secByte | pubBool | secBool =>
      simp [staticTraceAt, Ty.leafCount, Trace.memLoadCount]
    | structTy fields =>
      simp only [staticTraceAt, Ty.leafCount]
      exact staticTraceFields_memLoadCount offL offR fields
    | arrayTy elem len =>
      simp only [staticTraceAt, Ty.leafCount]
      exact staticTraceArray_memLoadCount offL offR elem len

  theorem staticTraceFields_memLoadCount (offL offR : Nat) (fields : List (String × Ty)) :
      Trace.memLoadCount (staticTraceAt.staticTraceFields offL offR fields) =
        2 * Ty.leafCount.fieldsLeafCount fields := by
    cases fields with
    | nil =>
      simp [staticTraceAt.staticTraceFields, Ty.leafCount.fieldsLeafCount, Trace.memLoadCount]
    | cons hd rest =>
      rcases hd with ⟨_, t⟩
      simp only [staticTraceAt.staticTraceFields, Ty.leafCount.fieldsLeafCount,
                 Trace.memLoadCount_append, Trace.memLoadCount]
      rw [staticTraceAt_memLoadCount offL offR t,
          staticTraceFields_memLoadCount (offL + t.byteSize) (offR + t.byteSize) rest]
      omega

  theorem staticTraceArray_memLoadCount (offL offR : Nat) (elem : Ty) (len : Nat) :
      Trace.memLoadCount (staticTraceAt.staticTraceArray offL offR elem len) =
        2 * (len * elem.leafCount) := by
    cases len with
    | zero =>
      simp [staticTraceAt.staticTraceArray, Trace.memLoadCount]
    | succ n =>
      simp only [staticTraceAt.staticTraceArray, Trace.memLoadCount_append, Trace.memLoadCount]
      rw [staticTraceAt_memLoadCount offL offR elem,
          staticTraceArray_memLoadCount (offL + elem.byteSize) (offR + elem.byteSize) elem n]
      have hmul : (n + 1) * elem.leafCount = n * elem.leafCount + elem.leafCount :=
        Nat.succ_mul n elem.leafCount
      omega
end

/-- `ctStructEq t v1 v2` performs exactly `2 * t.leafCount` memory loads — unconditionally
    reading every single scalar leaf (including every nested `Secret` field) from both operands. -/
theorem ctStructEq_memLoad_count {t : Ty} {v1 v2 : Val}
    (h1 : HasTy t v1) (h2 : HasTy t v2) :
    Trace.memLoadCount (ctStructEq t v1 v2).2 = 2 * t.leafCount := by
  rw [ctStructEq_trace_eq_staticTrace h1 h2]
  simp only [staticTrace, Trace.memLoadCount_append, Trace.memLoadCount]
  rw [staticTraceAt_memLoadCount 0 0 t]
  omega

/-! ============================================================================
    Section 6: Fail-Closed `@cryptosafe` Type Gate (Rejecting Secret-Length Slices)
    ============================================================================ -/

/-- Extended type language including potentially secret-tainted dynamic slices. -/
inductive ExtTy where
  | staticTy (t : Ty)
  | dynSlice (elem : ExtTy) (lenSec : SecLevel)
  | extStruct (fields : List (String × ExtTy))

/-- Compile-time `@cryptosafe` gate: lowers an `ExtTy` to a fixed-layout `Ty` iff it
    contains zero dynamic/secret-length slices; rejects fail-closed with `none`. -/
def checkCryptoSafeEqTy : ExtTy → Option Ty
  | .staticTy t => some t
  | .dynSlice _ _ => none
  | .extStruct fields =>
      match checkFields fields with
      | some fs => some (.structTy fs)
      | none => none
where
  checkFields : List (String × ExtTy) → Option (List (String × Ty))
    | [] => some []
    | (name, et) :: rest =>
        match checkCryptoSafeEqTy et, checkFields rest with
        | some t, some rs => some ((name, t) :: rs)
        | _, _ => none

/-- Theorem 15 (Fail-Closed Gate Soundness):
    Any `ExtTy` accepted by `checkCryptoSafeEqTy` lowers to a `Ty` whose `ctStructEq`
    satisfies both functional correctness and full trace-indistinguishability. -/
theorem checkCryptoSafeEqTy_sound {et : ExtTy} {t : Ty}
    (_hgate : checkCryptoSafeEqTy et = some t)
    {v1 v2 v1' v2' : Val} (hL1 : LowEq t v1 v1') (hL2 : LowEq t v2 v2') :
    ((ctStructEq t v1 v2).1 = true ↔ v1 = v2) ∧
    (ctStructEq t v1 v2).2 = (ctStructEq t v1' v2').2 ∧
    Trace.noSecretBranch (ctStructEq t v1 v2).2 ∧
    Trace.noSecretMemAccess (ctStructEq t v1 v2).2 := by
  have ht1 := lowEq_hasTy_left hL1
  have ht2 := lowEq_hasTy_left hL2
  have hct := ctStructEq_constant_time_security ht1 ht2
  have hind := ctStructEq_lowEq_trace_eq hL1 hL2
  exact ⟨ctStructEq_eq_true_iff ht1 ht2, hind.1, hct.2.1, hct.2.2.1⟩

/-- Theorem 16 (Fail-Closed Rejection of Secret-Length Slices):
    Any dynamic slice (including inside a nested struct) is rejected fail-closed. -/
theorem checkCryptoSafeEqTy_rejects_secret_slice (elem : ExtTy) :
    checkCryptoSafeEqTy (.dynSlice elem .sec) = none := by
  simp [checkCryptoSafeEqTy]

theorem checkCryptoSafeEqTy_rejects_struct_with_secret_slice (name : String) (elem : ExtTy) :
    checkCryptoSafeEqTy (.extStruct [(name, .dynSlice elem .sec)]) = none := by
  simp [checkCryptoSafeEqTy, checkCryptoSafeEqTy.checkFields]

/-! ============================================================================
    Section 7: Negative Controls — Short-Circuiting Equality Leaks Secrets
    ============================================================================ -/

/-- Naïve short-circuiting struct equality over two `Secret<u64>` fields:
    branches on the first field comparison and skips reading the second field on mismatch. -/
def naiveShortCircuitPairEq (a1 a2 b1 b2 : UInt64) : Bool × Trace :=
  let tr1 : Trace := [.memLoad 0 0 8, .memLoad 1 0 8, .aluXor 8]
  if a1 != b1 then
    (false, tr1 ++ [.branch true true])
  else
    let tr2 : Trace := [.memLoad 0 8 8, .memLoad 1 8 8, .aluXor 8]
    if a2 != b2 then
      (false, tr1 ++ [.branch false true] ++ tr2 ++ [.branch true true])
    else
      (true, tr1 ++ [.branch false true] ++ tr2 ++ [.branch false true])

/-- Nested struct type with a public header, a `Secret<u64>` key pair, and a `[Secret<u8>; 2]` tag. -/
def sampleKeyStructTy : Ty :=
  .structTy
    [ ("version", .pubWord)
    , ("keys", .arrayTy .secWord 2)
    , ("tag", .arrayTy .secByte 2) ]

def sampleValA : Val :=
  .vStruct
    [ ("version", .vWord 1)
    , ("keys", .vArray [.vWord 0x1111, .vWord 0x2222])
    , ("tag", .vArray [.vByte 0xAA, .vByte 0xBB]) ]

def sampleValB : Val :=
  .vStruct
    [ ("version", .vWord 1)
    , ("keys", .vArray [.vWord 0x9999, .vWord 0x2222])
    , ("tag", .vArray [.vByte 0xAA, .vByte 0xBB]) ]

theorem sampleValA_hasTy : HasTy sampleKeyStructTy sampleValA :=
  .structTy (.cons (.pubWord 1)
    (.cons (.arrayTy (.cons (.secWord 0x1111) (.cons (.secWord 0x2222) (.nil .secWord))))
      (.cons (.arrayTy (.cons (.secByte 0xAA) (.cons (.secByte 0xBB) (.nil .secByte)))) .nil)))

theorem sampleValB_hasTy : HasTy sampleKeyStructTy sampleValB :=
  .structTy (.cons (.pubWord 1)
    (.cons (.arrayTy (.cons (.secWord 0x9999) (.cons (.secWord 0x2222) (.nil .secWord))))
      (.cons (.arrayTy (.cons (.secByte 0xAA) (.cons (.secByte 0xBB) (.nil .secByte)))) .nil)))

theorem sampleValA_lowEq_sampleValB : LowEq sampleKeyStructTy sampleValA sampleValB :=
  .structTy (.cons (.pubWord 1)
    (.cons (.arrayTy (.cons (.secWord 0x1111 0x9999) (.cons (.secWord 0x2222 0x2222) (.nil .secWord))))
      (.cons (.arrayTy (.cons (.secByte 0xAA 0xAA) (.cons (.secByte 0xBB 0xBB) (.nil .secByte)))) .nil)))

/-- Theorem 17 (Negative Control — Short-Circuiting Breaks Trace-Indistinguishability):
    Comparing equal vs. first-field-differing secret pairs produces strictly different
    traces, different memory-access sequences, and different timing lengths. -/
theorem naiveShortCircuit_leaks_trace :
    (naiveShortCircuitPairEq 0x1111 0x2222 0x1111 0x2222).2 ≠
      (naiveShortCircuitPairEq 0x1111 0x2222 0x9999 0x2222).2 ∧
    Trace.memAddresses (naiveShortCircuitPairEq 0x1111 0x2222 0x1111 0x2222).2 ≠
      Trace.memAddresses (naiveShortCircuitPairEq 0x1111 0x2222 0x9999 0x2222).2 ∧
    (naiveShortCircuitPairEq 0x1111 0x2222 0x1111 0x2222).2.length ≠
      (naiveShortCircuitPairEq 0x1111 0x2222 0x9999 0x2222).2.length := by
  decide

/-- Theorem 18 (Negative Control — Short-Circuiting Emits Secret-Dependent Branches): -/
theorem naiveShortCircuit_violates_noSecretBranch :
    ¬ Trace.noSecretBranch (naiveShortCircuitPairEq 0x1111 0x2222 0x9999 0x2222).2 := by
  intro h
  have hmem : TraceEvent.branch true true ∈
      (naiveShortCircuitPairEq 0x1111 0x2222 0x9999 0x2222).2 := by
    simp [naiveShortCircuitPairEq]
  exact h _ hmem true rfl

/-- Theorem 19 (Positive Witness on Nested Struct/Array with `Secret` Fields):
    On `sampleValA` and `sampleValB` (which agree on `version` but differ in `keys[0]`),
    `ctStructEq` returns `true` for `(A, A)` and `false` for `(A, B)` while emitting
    the EXACT same trace, memory-access sequence, and load count (`2 * 5 = 10`). -/
theorem ctStructEq_sample_witness :
    (ctStructEq sampleKeyStructTy sampleValA sampleValA).1 = true ∧
    (ctStructEq sampleKeyStructTy sampleValA sampleValB).1 = false ∧
    (ctStructEq sampleKeyStructTy sampleValA sampleValA).2 =
      (ctStructEq sampleKeyStructTy sampleValA sampleValB).2 ∧
    Trace.memLoadCount (ctStructEq sampleKeyStructTy sampleValA sampleValB).2 = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ctStructEq_refl sampleValA_hasTy
  · decide
  · exact ctStructEq_trace_indistinguishable
      sampleValA_hasTy sampleValA_hasTy sampleValA_hasTy sampleValB_hasTy
  · exact ctStructEq_memLoad_count sampleValA_hasTy sampleValB_hasTy

end W105CtSecretStructEqSound
