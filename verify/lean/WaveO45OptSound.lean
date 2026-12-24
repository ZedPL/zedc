/-
  Wave O4.5 — Formal Zero-Trust Lean 4 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WaveO45OptSound.lean

  Complete zero-trust formal proofs covering all 4 Wave O4.5 compiler optimization
  passes plus explicit fail-closed negative-control counterexample theorems:

    Part 1 — Checked Bitwise & Shift Cold-Stub Fast Paths (`and`/`or`/`xor`/`sar`/`shl`)
      - Positive:
          * `checked_bitops_fast_sound`
          * `checked_sar_fast_sound`
          * `checked_shl_fast_sound`
      - Negative Control:
          * `neg_shl_1_63_fails_sar_roundtrip`

    Part 2 — Register-Preserving `IR_COLD_CALL` (`call_word` + `word_hi`)
      - Positive:
          * `cold_call_preserving_sound`
          * `cold_call_preserving_dst0_rdx_sound`
      - Negative Control:
          * `neg_cold_call_store_rax_before_save_rdx_clobbers_rdx`

    Part 3 — Induction-Variable Strength Reduction (`BitVec 64` Ring Distributivity)
      - Positive:
          * `iv_strength_reduction_ofInt_sound`
          * `iv_strength_reduction_bitvec_sound`
      - Negative Control:
          * `neg_checked_iv_sr_overflow_step_stride_unsound`

    Part 4 — Beyond-Perceus Zero-Aliasing Loop-Carried `.set()` Uniqueness
             (`ir_opt_arr_uniq`)
      - Positive:
          * `arr_uniq_inbounds_loop_sound`
          * `arr_uniq_arbitrary_loop_sound`
      - Negative Control:
          * `neg_oob_without_clear_uf_writes_stale_data0`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WaveO45OptSound.lean
-/

namespace ZedVerify.WaveO45OptSound

/-! ============================================================================
    Part 1: Checked Bitwise & Shift Cold-Stub Fast Paths
            (`and` / `or` / `xor` / `sar` / `shl`)
    ============================================================================ -/

/-- Signed 64-bit minimum: `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Signed 64-bit maximum: `2^63 - 1`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Exact signed 64-bit range predicate: `x ∈ [-2^63, 2^63 - 1]`. -/
def fitsI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Runtime integer representation: either an unboxed 64-bit signed word or a
    heap-allocated BigInt object identified by `ptr`. -/
inductive RtInt where
  | small (w : BitVec 64)
  | bigint (ptr : Nat) (val : Int)
  deriving DecidableEq, Repr

/-- Mathematical integer value of a `RtInt`. -/
def RtInt.toMathInt : RtInt → Int
  | .small w => w.toInt
  | .bigint _ v => v

/-- Exact arbitrary-precision two's-complement bitwise AND on `Int`.
    Using `Int.negSucc n = -(n + 1) = ~n`:
    - `n &&& m = n &&& m`
    - `n &&& (~m) = n ^^^ (n &&& m)`
    - `(~n) &&& (~m) = ~(n ||| m)` -/
def intAnd : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a ^^^ (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

/-- Exact arbitrary-precision two's-complement bitwise OR on `Int`. -/
def intOr : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b ^^^ (a &&& b))
  | .negSucc a, .ofNat b => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

/-- Exact arbitrary-precision two's-complement bitwise XOR on `Int`. -/
def intXor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

/-- Exact arbitrary-precision arithmetic right shift on `Int`: `x >>> s = ⌊x / 2^s⌋`. -/
def intSar (x : Int) (s : Nat) : Int :=
  x >>> s

/-- Exact arbitrary-precision arithmetic left shift on `Int`: `x * 2^s`. -/
def intShl (x : Int) (s : Nat) : Int :=
  x * (2 ^ s : Nat)

/-- Checked runtime bitwise AND: returns `.small` iff exact result fits in `i64`. -/
def checkedAnd (a b : RtInt) (allocPtr : Nat) : RtInt :=
  let r := intAnd a.toMathInt b.toMathInt
  if I64_MIN ≤ r ∧ r ≤ I64_MAX then .small (BitVec.ofInt 64 r) else .bigint allocPtr r

/-- Checked runtime bitwise OR: returns `.small` iff exact result fits in `i64`. -/
def checkedOr (a b : RtInt) (allocPtr : Nat) : RtInt :=
  let r := intOr a.toMathInt b.toMathInt
  if I64_MIN ≤ r ∧ r ≤ I64_MAX then .small (BitVec.ofInt 64 r) else .bigint allocPtr r

/-- Checked runtime bitwise XOR: returns `.small` iff exact result fits in `i64`. -/
def checkedXor (a b : RtInt) (allocPtr : Nat) : RtInt :=
  let r := intXor a.toMathInt b.toMathInt
  if I64_MIN ≤ r ∧ r ≤ I64_MAX then .small (BitVec.ofInt 64 r) else .bigint allocPtr r

/-- Checked runtime arithmetic right shift: returns `.small` iff exact result fits in `i64`. -/
def checkedSar (a : RtInt) (s : Nat) (allocPtr : Nat) : RtInt :=
  let r := intSar a.toMathInt s
  if I64_MIN ≤ r ∧ r ≤ I64_MAX then .small (BitVec.ofInt 64 r) else .bigint allocPtr r

/-- Checked runtime arithmetic left shift: returns `.small` iff exact result fits in `i64`. -/
def checkedShl (a : RtInt) (s : Nat) (allocPtr : Nat) : RtInt :=
  let r := intShl a.toMathInt s
  if I64_MIN ≤ r ∧ r ≤ I64_MAX then .small (BitVec.ofInt 64 r) else .bigint allocPtr r

/-- Fast-path checked `and`/`or`/`xor` guarded by `g_s1_bigint_active == 0`.
    Returns `some w` on the inline hardware fast path, `none` when branching to cold stub. -/
def fastAnd (bigintActive : Bool) (a b : BitVec 64) : Option (BitVec 64) :=
  if bigintActive then none else some (a &&& b)

def fastOr (bigintActive : Bool) (a b : BitVec 64) : Option (BitVec 64) :=
  if bigintActive then none else some (a ||| b)

def fastXor (bigintActive : Bool) (a b : BitVec 64) : Option (BitVec 64) :=
  if bigintActive then none else some (a ^^^ b)

/-- Fast-path checked `sar` guarded by `g_s1_bigint_active == 0` and `(uint64)shift < 63`. -/
def fastSar (bigintActive : Bool) (a shift : BitVec 64) : Option (BitVec 64) :=
  if bigintActive || !(shift.toNat < 63) then none
  else some (a.sshiftRight shift.toNat)

/-- Fast-path checked `shl` guarded by `g_s1_bigint_active == 0`, `(uint64)shift < 63`,
    and exact round-trip check `sar(shl(a, s), s) == a`. -/
def fastShl (bigintActive : Bool) (a shift : BitVec 64) : Option (BitVec 64) :=
  if bigintActive || !(shift.toNat < 63) then none
  else
    let s := shift.toNat
    let shifted := a <<< s
    if shifted.sshiftRight s == a then some shifted else none

/-- Round-trip lemma: for any `x ∈ [-2^63, 2^63 - 1]`, `(BitVec.ofInt 64 x).toInt = x`. -/
theorem bitvec64_ofInt_toInt_exact (x : Int) (hLo : I64_MIN ≤ x) (hHi : x ≤ I64_MAX) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold I64_MIN at hLo
  unfold I64_MAX at hHi
  by_cases hx : 0 ≤ x
  · have hMod : x % (2 ^ 64 : Nat) = x := Int.emod_eq_of_lt hx (by omega)
    rw [hMod]
    split <;> omega
  · have hMod : x % (2 ^ 64 : Nat) = x + (2 ^ 64 : Nat) := by
      have h1 : x % (2 ^ 64 : Nat) = (x + (2 ^ 64 : Nat)) % (2 ^ 64 : Nat) := by
        simp [Int.add_emod_right]
      rw [h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hMod]
    split <;> omega

/-- Every `BitVec 64` has signed integer value in `[I64_MIN, I64_MAX]`. -/
theorem bitvec64_toInt_fitsI64 (x : BitVec 64) : fitsI64 x.toInt := by
  unfold fitsI64 I64_MIN I64_MAX
  have hLo := x.le_toInt
  have hHi := x.toInt_lt
  omega

/-- Exact constructor decomposition of `x.toInt` by sign bit `x.msb`:
    - `x.msb = false` ⟹ `x.toInt = Int.ofNat x.toNat`
    - `x.msb = true`  ⟹ `x.toInt = Int.negSucc (~~~x).toNat` -/
theorem bitvec64_toInt_msb_false (x : BitVec 64) (h : x.msb = false) :
    x.toInt = Int.ofNat x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hLt : 2 * x.toNat < 2 ^ 64 := by
    rw [BitVec.msb_eq_decide] at h
    have h1 : ¬ (2 ^ 63 ≤ x.toNat) := by simpa using h
    omega
  simp [hLt]

theorem bitvec64_toInt_msb_true (x : BitVec 64) (h : x.msb = true) :
    x.toInt = Int.negSucc (~~~x).toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hGe : 2 ^ 63 ≤ x.toNat := by
    rw [BitVec.msb_eq_decide] at h
    simpa using h
  have hLt : x.toNat < 2 ^ 64 := x.isLt
  have hNotLt : ¬ (2 * x.toNat < 2 ^ 64) := by omega
  have hNotNat : (~~~x).toNat = 2 ^ 64 - 1 - x.toNat := by
    rw [BitVec.toNat_not]
  simp only [hNotLt, ↓reduceIte]
  rw [hNotNat]
  omega

/-- Bit-level `BitVec 64` identities connecting `intAnd`/`intOr`/`intXor` to hardware ops. -/
private theorem bv64_xor_and_not (a b : BitVec 64) : a ^^^ (a &&& ~~~b) = a &&& b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_not_and (a b : BitVec 64) : ~~~(a &&& b) = ~~~a ||| ~~~b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_not_or (a b : BitVec 64) : ~~~(a ||| b) = ~~~a &&& ~~~b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_xor_and_not_or (a b : BitVec 64) :
    ~~~b ^^^ (a &&& ~~~b) = ~~~a &&& ~~~b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_not_xor_r (a b : BitVec 64) : ~~~(a ^^^ b) = a ^^^ ~~~b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_not_xor_l (a b : BitVec 64) : ~~~(a ^^^ b) = ~~~a ^^^ b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_xor_not_not (a b : BitVec 64) : ~~~a ^^^ ~~~b = a ^^^ b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> rfl

/-- Exact equality between arbitrary-precision `intAnd` and hardware `BitVec 64` `&&&`. -/
theorem intAnd_bitvec64_exact (a b : BitVec 64) :
    intAnd a.toInt b.toInt = (a &&& b).toInt := by
  cases ha : a.msb <;> cases hb : b.msb
  · have hm : (a &&& b).msb = false := by simp [BitVec.msb_and, ha, hb]
    rw [bitvec64_toInt_msb_false a ha, bitvec64_toInt_msb_false b hb,
        bitvec64_toInt_msb_false (a &&& b) hm]
    simp [intAnd, BitVec.toNat_and]
  · have hm : (a &&& b).msb = false := by simp [BitVec.msb_and, ha, hb]
    rw [bitvec64_toInt_msb_false a ha, bitvec64_toInt_msb_true b hb,
        bitvec64_toInt_msb_false (a &&& b) hm]
    simp only [intAnd]
    have hEq := congrArg BitVec.toNat (bv64_xor_and_not a b)
    simp only [BitVec.toNat_xor, BitVec.toNat_and] at hEq
    exact congrArg Int.ofNat hEq
  · have hm : (a &&& b).msb = false := by simp [BitVec.msb_and, ha, hb]
    rw [bitvec64_toInt_msb_true a ha, bitvec64_toInt_msb_false b hb,
        bitvec64_toInt_msb_false (a &&& b) hm]
    simp only [intAnd, BitVec.toNat_and]
    have hEq := congrArg BitVec.toNat (bv64_xor_and_not b a)
    simp only [BitVec.toNat_xor, BitVec.toNat_and] at hEq
    rw [Nat.and_comm (~~~a).toNat b.toNat, Nat.and_comm a.toNat b.toNat]
    exact congrArg Int.ofNat hEq
  · have hm : (a &&& b).msb = true := by simp [BitVec.msb_and, ha, hb]
    rw [bitvec64_toInt_msb_true a ha, bitvec64_toInt_msb_true b hb,
        bitvec64_toInt_msb_true (a &&& b) hm]
    simp only [intAnd]
    have hEq := congrArg BitVec.toNat (bv64_not_and a b)
    simp only [BitVec.toNat_or] at hEq
    exact congrArg Int.negSucc hEq.symm

/-- Exact equality between arbitrary-precision `intOr` and hardware `BitVec 64` `|||`. -/
theorem intOr_bitvec64_exact (a b : BitVec 64) :
    intOr a.toInt b.toInt = (a ||| b).toInt := by
  cases ha : a.msb <;> cases hb : b.msb
  · have hm : (a ||| b).msb = false := by simp [BitVec.msb_or, ha, hb]
    rw [bitvec64_toInt_msb_false a ha, bitvec64_toInt_msb_false b hb,
        bitvec64_toInt_msb_false (a ||| b) hm]
    simp [intOr, BitVec.toNat_or]
  · have hm : (a ||| b).msb = true := by simp [BitVec.msb_or, ha, hb]
    rw [bitvec64_toInt_msb_false a ha, bitvec64_toInt_msb_true b hb,
        bitvec64_toInt_msb_true (a ||| b) hm]
    simp only [intOr]
    have h1 := congrArg BitVec.toNat (bv64_xor_and_not_or a b)
    have h2 := congrArg BitVec.toNat (bv64_not_or a b)
    simp only [BitVec.toNat_xor, BitVec.toNat_and] at h1 h2
    exact congrArg Int.negSucc (h1.trans h2.symm)
  · have hm : (a ||| b).msb = true := by simp [BitVec.msb_or, ha, hb]
    rw [bitvec64_toInt_msb_true a ha, bitvec64_toInt_msb_false b hb,
        bitvec64_toInt_msb_true (a ||| b) hm]
    simp only [intOr]
    have h1 := congrArg BitVec.toNat (bv64_xor_and_not_or b a)
    have h2 := congrArg BitVec.toNat (bv64_not_or b a)
    simp only [BitVec.toNat_xor, BitVec.toNat_and] at h1 h2
    rw [Nat.and_comm (~~~a).toNat b.toNat, BitVec.or_comm a b]
    exact congrArg Int.negSucc (h1.trans h2.symm)
  · have hm : (a ||| b).msb = true := by simp [BitVec.msb_or, ha, hb]
    rw [bitvec64_toInt_msb_true a ha, bitvec64_toInt_msb_true b hb,
        bitvec64_toInt_msb_true (a ||| b) hm]
    simp only [intOr]
    have hEq := congrArg BitVec.toNat (bv64_not_or a b)
    simp only [BitVec.toNat_and] at hEq
    exact congrArg Int.negSucc hEq.symm

/-- Exact equality between arbitrary-precision `intXor` and hardware `BitVec 64` `^^^`. -/
theorem intXor_bitvec64_exact (a b : BitVec 64) :
    intXor a.toInt b.toInt = (a ^^^ b).toInt := by
  cases ha : a.msb <;> cases hb : b.msb
  · have hm : (a ^^^ b).msb = false := by simp [BitVec.msb_xor, ha, hb]
    rw [bitvec64_toInt_msb_false a ha, bitvec64_toInt_msb_false b hb,
        bitvec64_toInt_msb_false (a ^^^ b) hm]
    simp [intXor, BitVec.toNat_xor]
  · have hm : (a ^^^ b).msb = true := by simp [BitVec.msb_xor, ha, hb]
    rw [bitvec64_toInt_msb_false a ha, bitvec64_toInt_msb_true b hb,
        bitvec64_toInt_msb_true (a ^^^ b) hm]
    simp only [intXor]
    have hEq := congrArg BitVec.toNat (bv64_not_xor_r a b)
    simp only [BitVec.toNat_xor] at hEq
    exact congrArg Int.negSucc hEq.symm
  · have hm : (a ^^^ b).msb = true := by simp [BitVec.msb_xor, ha, hb]
    rw [bitvec64_toInt_msb_true a ha, bitvec64_toInt_msb_false b hb,
        bitvec64_toInt_msb_true (a ^^^ b) hm]
    simp only [intXor]
    have hEq := congrArg BitVec.toNat (bv64_not_xor_l a b)
    simp only [BitVec.toNat_xor] at hEq
    exact congrArg Int.negSucc hEq.symm
  · have hm : (a ^^^ b).msb = false := by simp [BitVec.msb_xor, ha, hb]
    rw [bitvec64_toInt_msb_true a ha, bitvec64_toInt_msb_true b hb,
        bitvec64_toInt_msb_false (a ^^^ b) hm]
    simp only [intXor]
    have hEq := congrArg BitVec.toNat (bv64_xor_not_not a b)
    simp only [BitVec.toNat_xor] at hEq
    exact congrArg Int.ofNat hEq

/-- **Theorem 1a (Positive Soundness — Checked Bitwise `and`/`or`/`xor` Cold-Stub Fast Paths)**:
    When `g_s1_bigint_active == 0` (`bigintActive = false`), hardware `BitVec 64`
    `and`/`or`/`xor` never overflow `i64` and produce the exact arbitrary-precision `Int`
    result of `checkedAnd`/`checkedOr`/`checkedXor`. -/
theorem checked_bitops_fast_sound (a b : BitVec 64) (allocPtr : Nat) :
    (∃ r, fastAnd false a b = some r ∧
          checkedAnd (.small a) (.small b) allocPtr = .small r ∧
          r.toInt = intAnd a.toInt b.toInt) ∧
    (∃ r, fastOr false a b = some r ∧
          checkedOr (.small a) (.small b) allocPtr = .small r ∧
          r.toInt = intOr a.toInt b.toInt) ∧
    (∃ r, fastXor false a b = some r ∧
          checkedXor (.small a) (.small b) allocPtr = .small r ∧
          r.toInt = intXor a.toInt b.toInt) := by
  refine ⟨⟨a &&& b, rfl, ?_, (intAnd_bitvec64_exact a b).symm⟩,
          ⟨a ||| b, rfl, ?_, (intOr_bitvec64_exact a b).symm⟩,
          ⟨a ^^^ b, rfl, ?_, (intXor_bitvec64_exact a b).symm⟩⟩
  · have hF := bitvec64_toInt_fitsI64 (a &&& b)
    simp only [checkedAnd, RtInt.toMathInt, intAnd_bitvec64_exact, hF.1, hF.2,
               and_self, ↓reduceIte, BitVec.ofInt_toInt]
  · have hF := bitvec64_toInt_fitsI64 (a ||| b)
    simp only [checkedOr, RtInt.toMathInt, intOr_bitvec64_exact, hF.1, hF.2,
               and_self, ↓reduceIte, BitVec.ofInt_toInt]
  · have hF := bitvec64_toInt_fitsI64 (a ^^^ b)
    simp only [checkedXor, RtInt.toMathInt, intXor_bitvec64_exact, hF.1, hF.2,
               and_self, ↓reduceIte, BitVec.ofInt_toInt]

/--
info: 'ZedVerify.WaveO45OptSound.checked_bitops_fast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.checked_bitops_fast_sound

/-- **Theorem 1b (Positive Soundness — Checked `sar` Cold-Stub Fast Path)**:
    When `g_s1_bigint_active == 0` and `(uint64)shift < 63`, hardware `BitVec.sshiftRight`
    equals exact arbitrary-precision `Int` arithmetic right shift `intSar` and matches
    `checkedSar` bit-for-bit. -/
theorem checked_sar_fast_sound (a shift : BitVec 64) (allocPtr : Nat)
    (hShift : shift.toNat < 63) :
    ∃ r, fastSar false a shift = some r ∧
         checkedSar (.small a) shift.toNat allocPtr = .small r ∧
         r.toInt = intSar a.toInt shift.toNat := by
  refine ⟨a.sshiftRight shift.toNat, ?_, ?_, ?_⟩
  · simp [fastSar, hShift]
  · have hEq : intSar a.toInt shift.toNat = (a.sshiftRight shift.toNat).toInt := by
      simp [intSar, BitVec.toInt_sshiftRight]
    have hF := bitvec64_toInt_fitsI64 (a.sshiftRight shift.toNat)
    simp only [checkedSar, RtInt.toMathInt, hEq, hF.1, hF.2, and_self, ↓reduceIte,
               BitVec.ofInt_toInt]
  · simp [intSar, BitVec.toInt_sshiftRight]

/--
info: 'ZedVerify.WaveO45OptSound.checked_sar_fast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.checked_sar_fast_sound

/-- Divisibility helper: `(a <<< s).toInt` is an exact multiple of `2^s` for `s < 64`. -/
private theorem bitvec64_shl_toInt_dvd (a : BitVec 64) (s : Nat) (hs : s < 64) :
    (a <<< s).toInt % ((2 ^ s : Nat) : Int) = 0 := by
  have hDvd64 : (2 ^ s : Nat) ∣ (2 ^ 64 : Nat) := Nat.pow_dvd_pow 2 (by omega)
  have hNatDvd : (2 ^ s : Nat) ∣ (a <<< s).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 : (2 ^ s : Nat) ∣ a.toNat * 2 ^ s := Nat.dvd_mul_left _ _
    exact (Nat.dvd_mod_iff hDvd64).mpr h1
  obtain ⟨q, hq⟩ := hNatDvd
  obtain ⟨r, hr⟩ := hDvd64
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rw [hq]
    push_cast
    exact Int.mul_emod_right _ _
  · rw [hq, hr]
    have hSub : ((2 ^ s * q : Nat) : Int) - ((2 ^ s * r : Nat) : Int) =
                ((2 ^ s : Nat) : Int) * ((q : Int) - (r : Int)) := by
      push_cast
      rw [Int.mul_sub]
    rw [hSub]
    exact Int.mul_emod_right _ _

/-- **Theorem 1c (Positive Soundness — Checked `shl` Cold-Stub Fast Path)**:
    When `g_s1_bigint_active == 0`, `(uint64)shift < 63`, AND the round-trip check
    `sar(shl(a, s), s) == a` passes, then:
    1. `fastShl` succeeds with `a <<< s`,
    2. exact arbitrary-precision `a.toInt * 2^s` fits in `i64`,
    3. `(a <<< s).toInt = intShl a.toInt s`, and
    4. `checkedShl (.small a) s allocPtr = .small (a <<< s)`. -/
theorem checked_shl_fast_sound (a shift : BitVec 64) (allocPtr : Nat)
    (hShift : shift.toNat < 63)
    (hRoundtrip : (a <<< shift.toNat).sshiftRight shift.toNat = a) :
    ∃ r, fastShl false a shift = some r ∧
         checkedShl (.small a) shift.toNat allocPtr = .small r ∧
         fitsI64 (intShl a.toInt shift.toNat) ∧
         r.toInt = intShl a.toInt shift.toNat := by
  have hMod0 : (a <<< shift.toNat).toInt % ((2 ^ shift.toNat : Nat) : Int) = 0 :=
    bitvec64_shl_toInt_dvd a shift.toNat (by omega)
  have hDivMul :
      ((a <<< shift.toNat).toInt / ((2 ^ shift.toNat : Nat) : Int)) *
        ((2 ^ shift.toNat : Nat) : Int) =
      (a <<< shift.toNat).toInt := by
    have hE := Int.mul_ediv_add_emod (a <<< shift.toNat).toInt ((2 ^ shift.toNat : Nat) : Int)
    rw [hMod0, Int.add_zero, Int.mul_comm] at hE
    exact hE
  have hSarEq : (a <<< shift.toNat).toInt / ((2 ^ shift.toNat : Nat) : Int) = a.toInt := by
    have h1 : ((a <<< shift.toNat).sshiftRight shift.toNat).toInt = a.toInt :=
      congrArg BitVec.toInt hRoundtrip
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at h1
    exact h1
  have hExact : (a <<< shift.toNat).toInt = intShl a.toInt shift.toNat := by
    unfold intShl
    rw [← hSarEq, hDivMul]
  have hFits : fitsI64 (intShl a.toInt shift.toNat) := by
    rw [← hExact]
    exact bitvec64_toInt_fitsI64 (a <<< shift.toNat)
  refine ⟨a <<< shift.toNat, ?_, ?_, hFits, hExact⟩
  · simp [fastShl, hShift, hRoundtrip]
  · have hF := bitvec64_toInt_fitsI64 (a <<< shift.toNat)
    simp only [checkedShl, RtInt.toMathInt, ← hExact, hF.1, hF.2, and_self, ↓reduceIte,
               BitVec.ofInt_toInt]

/--
info: 'ZedVerify.WaveO45OptSound.checked_shl_fast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.checked_shl_fast_sound

/-- **Negative Control 1 (`neg_shl_1_63_fails_sar_roundtrip`)**:
    `shl(1, 63)` wraps in `BitVec 64` to `-2^63` (`I64_MIN`), so:
    1. `sar(shl(1, 63), 63) = -1 ≠ 1` (fails the `sar(shl(a, s), s) == a` check),
    2. `shift = 63` fails `(uint64)shift < 63`,
    3. exact arbitrary-precision `1 * 2^63 = 2^63` overflows `i64` (`¬ fitsI64`),
    4. `fastShl` returns `none`, forcing execution onto the BigInt slow path. -/
theorem neg_shl_1_63_fails_sar_roundtrip :
    let a : BitVec 64 := 1#64
    let shift : BitVec 64 := 63#64
    let wrapped : BitVec 64 := a <<< 63
    wrapped.toInt = I64_MIN ∧
    wrapped.sshiftRight 63 ≠ a ∧
    ¬ (shift.toNat < 63) ∧
    ¬ fitsI64 (intShl a.toInt 63) ∧
    fastShl false a shift = none := by
  unfold I64_MIN fitsI64 I64_MAX intShl fastShl
  decide

/--
info: 'ZedVerify.WaveO45OptSound.neg_shl_1_63_fails_sar_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.neg_shl_1_63_fails_sar_roundtrip


/-! ============================================================================
    Part 2: Register-Preserving `IR_COLD_CALL` (`call_word` + `word_hi`)
    ============================================================================ -/

/-- Full x86-64 16-register GPR file. -/
inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Full x86-64 16-register XMM file. -/
inductive Xmm where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr

/-- SysV AMD64 caller-saved GPR predicate (`rax, rcx, rdx, rsi, rdi, r8..r11`). -/
def Gpr.isCallerSaved : Gpr → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | .rbx | .rsp | .rbp | .r12 | .r13 | .r14 | .r15 => false

/-- Full machine register file (GPRs + XMMs). -/
structure RegFile where
  gpr : Gpr → BitVec 64
  xmm : Xmm → BitVec 128

/-- Update a single GPR in `RegFile`. -/
def setGpr (rf : RegFile) (r : Gpr) (v : BitVec 64) : RegFile :=
  { rf with gpr := fun r' => if r' == r then v else rf.gpr r' }

/-- Abstract SysV AMD64 callee effect:
    - clobbers all caller-saved GPRs arbitrarily via `clobberGpr`,
    - clobbers all XMMs arbitrarily via `clobberXmm`,
    - preserves all callee-saved GPRs,
    - returns two-word result `(retLo, retHi)` in `(rax, rdx)`. -/
structure CalleeEffect where
  clobberGpr : Gpr → BitVec 64
  clobberXmm : Xmm → BitVec 128
  retLo      : BitVec 64
  retHi      : BitVec 64

/-- Apply a SysV AMD64 callee call to `rf`. -/
def applyCallee (rf : RegFile) (c : CalleeEffect) : RegFile :=
  { gpr := fun r =>
      if r == .rax then c.retLo
      else if r == .rdx then c.retHi
      else if r.isCallerSaved then c.clobberGpr r
      else rf.gpr r
    xmm := c.clobberXmm }

/-- Register-preserving `IR_COLD_CALL` (`call_word` + `word_hi`) lowering:
    1. Save-all caller-saved GPRs and all XMMs (`saved := rf`).
    2. Invoke callee (clobbers caller-saved GPRs & XMMs, returns `rax = retLo`, `rdx = retHi`).
    3. `mov r11, rdx` (save `word_hi` into scratch `r11` BEFORE storing `rax -> dst0`).
    4. `store(rax -> dst0)`.
    5. `store(r11 -> dst1)`.
    6. Restore all caller-saved GPRs except `{dst0, dst1}` and all XMMs from `saved`. -/
def execColdCallPreserving (rf : RegFile) (c : CalleeEffect) (dst0 dst1 : Gpr) : RegFile :=
  let saved := rf
  let rf1 := applyCallee rf c
  let rf2 := setGpr rf1 .r11 (rf1.gpr .rdx)
  let rf3 := setGpr rf2 dst0 (rf2.gpr .rax)
  let rf4 := setGpr rf3 dst1 (rf3.gpr .r11)
  { gpr := fun r =>
      if r == dst0 || r == dst1 then rf4.gpr r
      else if r.isCallerSaved then saved.gpr r
      else rf4.gpr r
    xmm := saved.xmm }

/-- Buggy lowering that stores `rax -> dst0` BEFORE saving `rdx`, then stores `rdx -> dst1`. -/
def execColdCallBuggyNoR11Save (rf : RegFile) (c : CalleeEffect) (dst0 dst1 : Gpr) : RegFile :=
  let saved := rf
  let rf1 := applyCallee rf c
  let rf2 := setGpr rf1 dst0 (rf1.gpr .rax)
  let rf3 := setGpr rf2 dst1 (rf2.gpr .rdx)
  { gpr := fun r =>
      if r == dst0 || r == dst1 then rf3.gpr r
      else if r.isCallerSaved then saved.gpr r
      else rf3.gpr r
    xmm := saved.xmm }

/-- **Theorem 2a (Positive Soundness — Register-Preserving `IR_COLD_CALL`)**:
    For ANY initial register file `rf`, ANY SysV callee `c`, and ANY distinct destination
    registers `dst0 ≠ dst1` with `dst0 ≠ r11` (scratch `r11` is never allocated to `dst0`):
    1. `dst0` receives `c.retLo` (`rax`),
    2. `dst1` receives `c.retHi` (`rdx`),
    3. EVERY other GPR `r ∉ {dst0, dst1}` (both caller-saved and callee-saved) is
       preserved bit-for-bit (`out.gpr r = rf.gpr r`),
    4. EVERY XMM register `xmm0..xmm15` is preserved bit-for-bit (`out.xmm x = rf.xmm x`).
    This holds even when `dst0 = rdx`! -/
theorem cold_call_preserving_sound
    (rf : RegFile) (c : CalleeEffect) (dst0 dst1 : Gpr)
    (hNe : dst0 ≠ dst1) (hNotR11 : dst0 ≠ .r11) :
    let out := execColdCallPreserving rf c dst0 dst1
    out.gpr dst0 = c.retLo ∧
    out.gpr dst1 = c.retHi ∧
    (∀ r : Gpr, r ≠ dst0 → r ≠ dst1 → out.gpr r = rf.gpr r) ∧
    (∀ x : Xmm, out.xmm x = rf.xmm x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [execColdCallPreserving, setGpr, applyCallee, hNe]
  · simp [execColdCallPreserving, setGpr, applyCallee, hNotR11.symm]
  · intro r hr0 hr1
    have h0 : (r == dst0) = false := beq_false_of_ne hr0
    have h1 : (r == dst1) = false := beq_false_of_ne hr1
    simp only [execColdCallPreserving, h0, h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases hcs : r.isCallerSaved
    · have hrR11 : r ≠ .r11 := by cases r <;> simp [Gpr.isCallerSaved] at hcs <;> decide
      have hrRax : r ≠ .rax := by cases r <;> simp [Gpr.isCallerSaved] at hcs <;> decide
      have hrRdx : r ≠ .rdx := by cases r <;> simp [Gpr.isCallerSaved] at hcs <;> decide
      simp [setGpr, applyCallee, hr0, hr1, hrR11, hrRax, hrRdx, hcs]
    · rfl
  · intro x
    rfl

/--
info: 'ZedVerify.WaveO45OptSound.cold_call_preserving_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.cold_call_preserving_sound

/-- **Theorem 2b (Positive Soundness — `dst0 = rdx` Aliasing Case)**:
    Explicit specialization when `call_word`'s primary destination is `dst0 = rdx`
    (aliasing `word_hi`'s ABI return register): `dst0` still receives `retLo`, `dst1`
    still receives `retHi`, and all other GPRs + all XMMs are preserved bit-for-bit. -/
theorem cold_call_preserving_dst0_rdx_sound
    (rf : RegFile) (c : CalleeEffect) (dst1 : Gpr) (hNe : dst1 ≠ .rdx) :
    let out := execColdCallPreserving rf c .rdx dst1
    out.gpr .rdx = c.retLo ∧
    out.gpr dst1 = c.retHi ∧
    (∀ r : Gpr, r ≠ .rdx → r ≠ dst1 → out.gpr r = rf.gpr r) ∧
    (∀ x : Xmm, out.xmm x = rf.xmm x) :=
  cold_call_preserving_sound rf c .rdx dst1 hNe.symm (by decide)

/--
info: 'ZedVerify.WaveO45OptSound.cold_call_preserving_dst0_rdx_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.cold_call_preserving_dst0_rdx_sound

/-- **Negative Control 2 (`neg_cold_call_store_rax_before_save_rdx_clobbers_rdx`)**:
    Storing `rax -> dst0` before saving `rdx` when `dst0 = rdx` and `dst1 = rcx`
    clobbers `rdx` with `retLo`, so `dst1` receives `retLo` (`0x1111`) instead of
    `retHi` (`0x2222`). -/
theorem neg_cold_call_store_rax_before_save_rdx_clobbers_rdx :
    let rf : RegFile := { gpr := fun _ => 0#64, xmm := fun _ => 0#128 }
    let c : CalleeEffect := {
      clobberGpr := fun _ => 0xDEAD#64
      clobberXmm := fun _ => 0xBEEF#128
      retLo := 0x1111#64
      retHi := 0x2222#64
    }
    let out := execColdCallBuggyNoR11Save rf c .rdx .rcx
    out.gpr .rcx = 0x1111#64 ∧ out.gpr .rcx ≠ c.retHi := by
  decide

/--
info: 'ZedVerify.WaveO45OptSound.neg_cold_call_store_rax_before_save_rdx_clobbers_rdx' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.neg_cold_call_store_rax_before_save_rdx_clobbers_rdx


/-! ============================================================================
    Part 3: Induction-Variable Strength Reduction
            (`BitVec 64` Ring Distributivity)
    ============================================================================ -/

/-- Direct affine induction-variable expression at iteration `t : Nat`:
    `BitVec.ofInt 64 (base + (k0 + t * step) * stride)`. -/
def ivDirect (base k0 step stride : Int) (t : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (base + (k0 + (t : Int) * step) * stride)

/-- Strength-reduced stepped recurrence:
    - `ivStepped(0)     = BitVec.ofInt 64 base + BitVec.ofInt 64 k0 * BitVec.ofInt 64 stride`
    - `ivStepped(t + 1) = ivStepped(t) + BitVec.ofInt 64 step * BitVec.ofInt 64 stride` -/
def ivStepped (base k0 step stride : Int) : Nat → BitVec 64
  | 0 => BitVec.ofInt 64 base + BitVec.ofInt 64 k0 * BitVec.ofInt 64 stride
  | t + 1 => ivStepped base k0 step stride t + BitVec.ofInt 64 step * BitVec.ofInt 64 stride

/-- Pure `BitVec 64` stepped recurrence for hardware induction variables. -/
def ivSteppedBv (base k0 step stride : BitVec 64) : Nat → BitVec 64
  | 0 => base + k0 * stride
  | t + 1 => ivSteppedBv base k0 step stride t + step * stride

/-- **Theorem 3a (Positive Soundness — IV Strength Reduction via `BitVec.ofInt 64` Ring Homomorphism)**:
    By induction on iteration `t : Nat`, the stepped recurrence `ivStepped` equals
    `BitVec.ofInt 64 (base + (k0 + t * step) * stride)` for ALL integers `base, k0, step, stride`. -/
theorem iv_strength_reduction_ofInt_sound
    (base k0 step stride : Int) (t : Nat) :
    ivStepped base k0 step stride t = ivDirect base k0 step stride t := by
  induction t with
  | zero =>
      simp only [ivStepped, ivDirect, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      simp [BitVec.ofInt_add, BitVec.ofInt_mul]
  | succ t ih =>
      simp only [ivStepped, ivDirect] at ih ⊢
      rw [ih, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
      congr 1
      have hCast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      rw [hCast]
      simp only [Int.add_mul, Int.one_mul, Int.add_assoc]

/--
info: 'ZedVerify.WaveO45OptSound.iv_strength_reduction_ofInt_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.iv_strength_reduction_ofInt_sound

/-- **Theorem 3b (Positive Soundness — Pure `BitVec 64` Ring Distributivity)**:
    By induction on iteration `t : Nat`, for ALL 64-bit words `base, k0, step, stride : BitVec 64`,
    `ivSteppedBv base k0 step stride t = base + (k0 + BitVec.ofNat 64 t * step) * stride`. -/
theorem iv_strength_reduction_bitvec_sound
    (base k0 step stride : BitVec 64) (t : Nat) :
    ivSteppedBv base k0 step stride t =
      base + (k0 + BitVec.ofNat 64 t * step) * stride := by
  have hFromInt := iv_strength_reduction_ofInt_sound
    base.toInt k0.toInt step.toInt stride.toInt t
  have hSteppedEq : ∀ n : Nat,
      ivSteppedBv base k0 step stride n =
      ivStepped base.toInt k0.toInt step.toInt stride.toInt n := by
    intro n
    induction n with
    | zero => simp [ivSteppedBv, ivStepped, BitVec.ofInt_toInt]
    | succ n ihn => simp [ivSteppedBv, ivStepped, ihn, BitVec.ofInt_toInt]
  rw [hSteppedEq t, hFromInt]
  unfold ivDirect
  simp only [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_natCast]

/--
info: 'ZedVerify.WaveO45OptSound.iv_strength_reduction_bitvec_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.iv_strength_reduction_bitvec_sound

/-- **Negative Control 3 (`neg_checked_iv_sr_overflow_step_stride_unsound`)**:
    Checked overflowing `Int` multiplication CANNOT be strength-reduced into wrapping
    `BitVec 64` additions when intermediate `step * stride` overflows `i64`:
    for `base = 0`, `k0 = 0`, `step = 2^32`, `stride = 2^32`, `t = 1`,
    1. `step * stride = 2^64` overflows `i64` (`¬ fitsI64 (step * stride)`),
    2. exact mathematical value at `t = 1` is `2^64` (requiring a heap BigInt),
    3. wrapping `BitVec 64` recurrence `ivStepped` produces `0#64` (`.toInt = 0 ≠ 2^64`). -/
theorem neg_checked_iv_sr_overflow_step_stride_unsound :
    let base : Int := 0
    let k0 : Int := 0
    let step : Int := 2 ^ 32
    let stride : Int := 2 ^ 32
    let exactAt1 : Int := base + (k0 + (1 : Int) * step) * stride
    let srAt1 : BitVec 64 := ivStepped base k0 step stride 1
    ¬ fitsI64 (step * stride) ∧
    ¬ fitsI64 exactAt1 ∧
    srAt1 = 0#64 ∧
    srAt1.toInt ≠ exactAt1 := by
  unfold fitsI64 I64_MIN I64_MAX ivStepped
  decide

/--
info: 'ZedVerify.WaveO45OptSound.neg_checked_iv_sr_overflow_step_stride_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.neg_checked_iv_sr_overflow_step_stride_unsound


/-! ============================================================================
    Part 4: Beyond-Perceus Zero-Aliasing Loop-Carried `.set()` Uniqueness
            (`ir_opt_arr_uniq`)
    ============================================================================ -/

/-- Heap array object identifier and backing-buffer identifier. -/
abbrev ArrId := Nat
abbrev BufId := Nat

/-- Runtime array header modeled with reference count `rc`, `flat` flag,
    logical length `len`, and backing data pointer `data`. -/
structure ArrObj where
  rc   : Nat
  flat : Bool
  len  : Nat
  data : BufId
  deriving DecidableEq, Repr

/-- Heap storing array headers, backing flat buffers, and fresh allocation counters. -/
structure ArrHeap where
  objs    : ArrId → ArrObj
  bufs    : BufId → List (BitVec 64)
  nextObj : ArrId
  nextBuf : BufId

/-- Pure functional reference semantics for `.set(idx, val)`:
    - in-bounds (`idx < xs.length`): updates element `idx` to `val`,
    - out-of-bounds (`idx ≥ xs.length`): returns empty array `[]`. -/
def listSet (xs : List (BitVec 64)) (idx : Nat) (val : BitVec 64) : List (BitVec 64) :=
  if idx < xs.length then xs.set idx val else []

/-- Loop-carried state for `ir_opt_arr_uniq`:
    - `arrBp`: current loop-carried array block-parameter handle,
    - `ufBp`: loop-carried uniqueness/flatness flag (`uf_bp`),
    - `data0`, `len0`: hoisted backing buffer pointer and length from loop preheader. -/
structure LoopArrState where
  heap  : ArrHeap
  arrBp : ArrId
  ufBp  : Bool
  data0 : BufId
  len0  : Nat

/-- Read the logical element list of the current loop-carried array `st.arrBp`. -/
def LoopArrState.contents (st : LoopArrState) : List (BitVec 64) :=
  st.heap.bufs (st.heap.objs st.arrBp).data

/-- Core loop invariant maintained by `ir_opt_arr_uniq` (assuming no `dup`/escape
    touches `arr_bp` inside the loop body):
    1. Backing buffer length always matches the array header's `len`.
    2. Whenever `ufBp = true`, `arrBp` is unique (`rc = 1`), `flat = true`,
       and its `len` and `data` pointer match the preheader-hoisted `(len0, data0)`. -/
def LoopArrInv (st : LoopArrState) : Prop :=
  let a := st.heap.objs st.arrBp
  (st.heap.bufs a.data).length = a.len ∧
  (st.ufBp = true →
    a.rc = 1 ∧ a.flat = true ∧ a.len = st.len0 ∧ a.data = st.data0)

/-- Fast-path in-place write when `uf_bp = true` and `idx < len0`:
    writes directly to `data0[idx] := val` without touching `rc`, `flat`, `len`, or `arrBp`. -/
def arrSetFastInPlace (st : LoopArrState) (idx : Nat) (val : BitVec 64) : LoopArrState :=
  let newBuf := (st.heap.bufs st.data0).set idx val
  let newHeap : ArrHeap :=
    { st.heap with bufs := fun b => if b == st.data0 then newBuf else st.heap.bufs b }
  { st with heap := newHeap }

/-- Safe slow path for `.set(idx, val)`:
    - allocates a fresh array handle + fresh backing buffer with `listSet` contents
      (in particular, OOB returns a fresh `[]` with `len = 0` and fresh `data1`),
    - ALWAYS clears `uf_bp := false` so subsequent iterations cannot use stale `data0`/`len0`. -/
def arrSetSlow (st : LoopArrState) (idx : Nat) (val : BitVec 64) : LoopArrState :=
  let cur := st.contents
  let newContents := listSet cur idx val
  let oid := st.heap.nextObj
  let bid := st.heap.nextBuf
  let newObj : ArrObj := { rc := 1, flat := true, len := newContents.length, data := bid }
  let newHeap : ArrHeap := {
    objs := fun o => if o == oid then newObj else st.heap.objs o
    bufs := fun b => if b == bid then newContents else st.heap.bufs b
    nextObj := oid + 1
    nextBuf := bid + 1
  }
  { st with heap := newHeap, arrBp := oid, ufBp := false }

/-- Single optimized loop iteration of `ir_opt_arr_uniq`:
    takes the zero-aliasing in-place fast path iff `ufBp = true ∧ idx < len0`,
    otherwise executes `arrSetSlow` (which clears `ufBp := false`). -/
def arrSetOptStep (st : LoopArrState) (op : Nat × BitVec 64) : LoopArrState :=
  if st.ufBp && decide (op.1 < st.len0) then
    arrSetFastInPlace st op.1 op.2
  else
    arrSetSlow st op.1 op.2

/-- Buggy slow path that allocates a fresh `[]` on OOB WITHOUT clearing `uf_bp := false`. -/
def arrSetSlowBuggyNoClearUf (st : LoopArrState) (idx : Nat) (val : BitVec 64) : LoopArrState :=
  let s := arrSetSlow st idx val
  { s with ufBp := st.ufBp }

/-- Single loop iteration using the buggy slow path (forgets `uf_bp := false`). -/
def arrSetBuggyStep (st : LoopArrState) (op : Nat × BitVec 64) : LoopArrState :=
  if st.ufBp && decide (op.1 < st.len0) then
    arrSetFastInPlace st op.1 op.2
  else
    arrSetSlowBuggyNoClearUf st op.1 op.2

/-- Pure functional reference execution of a sequence of `.set(idx, val)` updates. -/
def runSpecOps (xs : List (BitVec 64)) (ops : List (Nat × BitVec 64)) : List (BitVec 64) :=
  ops.foldl (fun acc op => listSet acc op.1 op.2) xs

/-- Single-step lemma: an in-bounds step from `ufBp = true` preserves `LoopArrInv`,
    keeps `ufBp = true`, `arrBp`, `rc = 1`, `flat = true`, `len = len0`, `data = data0`,
    and matches `listSet`. -/
private theorem arrSetOptStep_inbounds_preserves
    (st : LoopArrState) (idx : Nat) (val : BitVec 64)
    (hInv : LoopArrInv st) (hUf : st.ufBp = true) (hIdx : idx < st.len0) :
    let st' := arrSetOptStep st (idx, val)
    LoopArrInv st' ∧
    st'.ufBp = true ∧
    st'.arrBp = st.arrBp ∧
    st'.data0 = st.data0 ∧
    st'.len0 = st.len0 ∧
    st'.contents = listSet st.contents idx val := by
  rcases hInv with ⟨hLen, hUfInv⟩
  rcases hUfInv hUf with ⟨hRc, hFlat, hLen0, hData0⟩
  have hContentsLen : (st.heap.bufs st.data0).length = st.len0 := by
    rw [← hData0, ← hLen0]
    exact hLen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · simp [arrSetOptStep, arrSetFastInPlace, hUf, hIdx, hData0, hLen0, hContentsLen]
    · intro _
      simp [arrSetOptStep, arrSetFastInPlace, hUf, hIdx, hRc, hFlat, hLen0, hData0]
  · simp [arrSetOptStep, arrSetFastInPlace, hUf, hIdx]
  · simp [arrSetOptStep, arrSetFastInPlace, hUf, hIdx]
  · simp [arrSetOptStep, arrSetFastInPlace, hUf, hIdx]
  · simp [arrSetOptStep, arrSetFastInPlace, hUf, hIdx]
  · simp [arrSetOptStep, arrSetFastInPlace, LoopArrState.contents,
          listSet, hUf, hData0, hContentsLen, hIdx]

/-- **Theorem 4a (Positive Soundness — In-Bounds Loop-Carried `.set()` Uniqueness)**:
    By induction on a sequence of in-bounds iterations `ops`, starting from `uf_bp = true`
    with `LoopArrInv st` (no `dup`/escape touching `arr_bp`):
    1. `arr_bp` stays unique (`rc == 1`), `flat == true`, same `len == len0` and
       `data == data0`, with `uf_bp = true` throughout,
    2. in-place writes preserve exact functional array semantics (`runSpecOps`). -/
theorem arr_uniq_inbounds_loop_sound
    (st : LoopArrState) (ops : List (Nat × BitVec 64))
    (hInv : LoopArrInv st) (hUf : st.ufBp = true)
    (hAllInBounds : ∀ op ∈ ops, op.1 < st.len0) :
    let stFin := ops.foldl arrSetOptStep st
    let aFin := stFin.heap.objs stFin.arrBp
    stFin.ufBp = true ∧
    aFin.rc = 1 ∧
    aFin.flat = true ∧
    aFin.len = st.len0 ∧
    aFin.data = st.data0 ∧
    stFin.contents = runSpecOps st.contents ops := by
  induction ops generalizing st with
  | nil =>
      rcases hInv with ⟨_, hUfInv⟩
      rcases hUfInv hUf with ⟨hRc, hFlat, hLen0, hData0⟩
      exact ⟨hUf, hRc, hFlat, hLen0, hData0, rfl⟩
  | cons op rest ih =>
      have hOp : op.1 < st.len0 := hAllInBounds op (List.Mem.head rest)
      have hStep := arrSetOptStep_inbounds_preserves st op.1 op.2 hInv hUf hOp
      rcases hStep with ⟨hInv1, hUf1, _, hData1, hLen1, hCont1⟩
      have hRest : ∀ p ∈ rest, p.1 < (arrSetOptStep st op).len0 := by
        intro p hp
        rw [hLen1]
        exact hAllInBounds p (List.Mem.tail op hp)
      have hIH := ih (arrSetOptStep st op) hInv1 hUf1 hRest
      rcases hIH with ⟨hUfF, hRcF, hFlatF, hLenF, hDataF, hContF⟩
      rw [hLen1] at hLenF
      rw [hData1] at hDataF
      refine ⟨hUfF, hRcF, hFlatF, hLenF, hDataF, ?_⟩
      simpa [runSpecOps, List.foldl_cons, hCont1] using hContF

/--
info: 'ZedVerify.WaveO45OptSound.arr_uniq_inbounds_loop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.arr_uniq_inbounds_loop_sound

/-- Single-step lemma for arbitrary (in-bounds or OOB) operations: `LoopArrInv` and
    exact functional semantics are always preserved. -/
private theorem arrSetOptStep_any_preserves
    (st : LoopArrState) (op : Nat × BitVec 64) (hInv : LoopArrInv st) :
    LoopArrInv (arrSetOptStep st op) ∧
    (arrSetOptStep st op).contents = listSet st.contents op.1 op.2 := by
  by_cases hFast : st.ufBp = true ∧ op.1 < st.len0
  · have hStep := arrSetOptStep_inbounds_preserves st op.1 op.2 hInv hFast.1 hFast.2
    exact ⟨hStep.1, hStep.2.2.2.2.2⟩
  · have hCond : (st.ufBp && decide (op.1 < st.len0)) = false := by
      cases hUf : st.ufBp
      · rfl
      · have hNotLt : ¬ (op.1 < st.len0) := fun h => hFast ⟨hUf, h⟩
        simp [hNotLt]
    refine ⟨?_, ?_⟩
    · constructor
      · simp [arrSetOptStep, hCond, arrSetSlow]
      · intro hContra
        simp [arrSetOptStep, hCond, arrSetSlow] at hContra
    · simp [arrSetOptStep, hCond, arrSetSlow, LoopArrState.contents]

/-- **Theorem 4b (Positive Soundness — Arbitrary Mixed In-Bounds & OOB Loops)**:
    For ANY sequence `ops` of `.set(idx, val)` iterations (including OOB iterations that
    return a fresh `[]` and clear `uf_bp := false`), `LoopArrInv` is preserved and the
    final array contents equal exact functional `runSpecOps` semantics. -/
theorem arr_uniq_arbitrary_loop_sound
    (st : LoopArrState) (ops : List (Nat × BitVec 64)) (hInv : LoopArrInv st) :
    let stFin := ops.foldl arrSetOptStep st
    LoopArrInv stFin ∧ stFin.contents = runSpecOps st.contents ops := by
  induction ops generalizing st with
  | nil => exact ⟨hInv, rfl⟩
  | cons op rest ih =>
      have hStep := arrSetOptStep_any_preserves st op hInv
      have hIH := ih (arrSetOptStep st op) hStep.1
      refine ⟨hIH.1, ?_⟩
      simpa [runSpecOps, List.foldl_cons, hStep.2] using hIH.2

/--
info: 'ZedVerify.WaveO45OptSound.arr_uniq_arbitrary_loop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.arr_uniq_arbitrary_loop_sound

/-- **Negative Control 4 (`neg_oob_without_clear_uf_writes_stale_data0`)**:
    An OOB iteration returning a fresh `[]` (`arr1`, `len = 0`, `data1 = 11`) WITHOUT
    clearing `uf_bp := false` leaves `uf_bp = true` pointing at the stale `data0 = 10`.
    On the next iteration `(idx = 0, val = 42)`, the unchecked fast path sees
    `uf_bp = true ∧ 0 < len0 = 2` and writes `42` into stale `data0 = 10` (corrupting
    the old buffer from `[1, 2]` to `[42, 2]`) while `arr1.data = 11 ≠ 10`! -/
theorem neg_oob_without_clear_uf_writes_stale_data0 :
    let initHeap : ArrHeap := {
      objs := fun o =>
        if o == 1 then { rc := 1, flat := true, len := 2, data := 10 }
        else { rc := 0, flat := false, len := 0, data := 0 }
      bufs := fun b => if b == 10 then [1#64, 2#64] else []
      nextObj := 2
      nextBuf := 11
    }
    let st0 : LoopArrState := {
      heap := initHeap, arrBp := 1, ufBp := true, data0 := 10, len0 := 2
    }
    let st1 := arrSetBuggyStep st0 (5, 99#64)   -- OOB: allocates fresh [] at data1 = 11, forgets ufBp := false
    let st2 := arrSetBuggyStep st1 (0, 42#64)   -- stale ufBp = true writes 42 into stale data0 = 10!
    st1.ufBp = true ∧
    (st1.heap.objs st1.arrBp).data = 11 ∧
    (st1.heap.objs st1.arrBp).data ≠ st0.data0 ∧
    st2.heap.bufs 10 = [42#64, 2#64] ∧
    st2.heap.bufs 10 ≠ st0.heap.bufs 10 ∧
    st2.contents = [] := by
  decide

/--
info: 'ZedVerify.WaveO45OptSound.neg_oob_without_clear_uf_writes_stale_data0' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO45OptSound.neg_oob_without_clear_uf_writes_stale_data0

end ZedVerify.WaveO45OptSound
