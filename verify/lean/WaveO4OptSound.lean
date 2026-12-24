/-
  Wave O4 Pillar 8 — Formal Zero-Trust Lean 4 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WaveO4OptSound.lean

  Complete zero-trust formal proofs covering all 5 Wave O4 compiler optimization
  pillars plus explicit fail-closed negative-control counterexample theorems:

    Part 1 — Interprocedural BigInt-Free & Safe-Interval Check Elimination
             (`ir_opt_bigint_elim` / `ir_opt_int_range`)
      - Positive:
          * `interproc_safe_interval_arith_sound`
          * `interproc_bigint_free_rc_noop`
          * `mask_u32_range_and_sha_chacha_no_overflow`
      - Negative Control:
          * `neg_shl_1_64_overflows_i64`

    Part 2 — Beyond-Perceus Dead-Owner Linear Field-Stealing (`s1_box_take_field`)
      - Positive:
          * `box_take_field_preserves_all_rc`
          * `box_take_field_preserves_child_uniqueness`
      - Negative Control:
          * `neg_take_field_double_read_reads_zero`

    Part 3 — Affine Preheader Bounds-Check Versioning & `#outOfBounds` Tag-Thread
             Soundness (`ir_opt_licm_arr`)
      - Positive:
          * `affine_preheader_bounds_elim_sound`
      - Negative Control:
          * `neg_affine_preheader_wrap_unsound`

    Part 4 — Interprocedural Raw-`f64`-Bits Parameter Propagation (`ir_opt_f64_mem`)
      - Positive:
          * `interproc_f64_bits_prop_sound`
          * `f64_bits_roundtrip_special_values`
      - Negative Control:
          * `neg_unproved_bigint_param_not_raw_movq`

    Part 5 — Exact-SSA AVX2 Auto-Dispatch Guard (`simd_avx2_match`)
      - Positive:
          * `exact_ssa_avx2_sum_sound`
      - Negative Control:
          * `neg_op_histogram_accepts_sum_squares`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WaveO4OptSound.lean
-/

namespace ZedVerify.WaveO4OptSound

/-! ============================================================================
    Part 1: Interprocedural BigInt-Free & Safe-Interval Check Elimination
            (`ir_opt_bigint_elim` / `ir_opt_int_range`)
    ============================================================================ -/

/-- Signed 64-bit minimum: `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Signed 64-bit maximum: `2^63 - 1`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Safe interval lower bound: `-2^62`. -/
def SAFE_MIN : Int := -(2 ^ 62)

/-- Safe interval upper bound: `2^62 - 1` (`4611686018427387903`). -/
def SAFE_MAX : Int := 2 ^ 62 - 1

/-- 32-bit unsigned mask upper bound: `2^32 - 1` (`4294967295`). -/
def U32_MAX : Int := 2 ^ 32 - 1

/-- Closed signed integer interval `[lo, hi]`. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Membership predicate `x ∈ [iv.lo, iv.hi]`. -/
def inInterval (x : Int) (iv : IntInterval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Safe interval predicate: `[lo, hi] ⊆ [-2^62, 2^62 - 1]`. -/
def isSafeInterval (iv : IntInterval) : Prop :=
  SAFE_MIN ≤ iv.lo ∧ iv.hi ≤ SAFE_MAX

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

/-- Checked signed 64-bit addition: stays `.small` iff exact sum fits in `i64`. -/
def checkedAdd (a b : RtInt) (allocPtr : Nat) : RtInt :=
  let s := a.toMathInt + b.toMathInt
  if I64_MIN ≤ s ∧ s ≤ I64_MAX then
    .small (BitVec.ofInt 64 s)
  else
    .bigint allocPtr s

/-- Checked signed 64-bit subtraction: stays `.small` iff exact diff fits in `i64`. -/
def checkedSub (a b : RtInt) (allocPtr : Nat) : RtInt :=
  let d := a.toMathInt - b.toMathInt
  if I64_MIN ≤ d ∧ d ≤ I64_MAX then
    .small (BitVec.ofInt 64 d)
  else
    .bigint allocPtr d

/-- Checked signed 64-bit multiplication: stays `.small` iff exact product fits in `i64`. -/
def checkedMul (a b : RtInt) (allocPtr : Nat) : RtInt :=
  let p := a.toMathInt * b.toMathInt
  if I64_MIN ≤ p ∧ p ≤ I64_MAX then
    .small (BitVec.ofInt 64 p)
  else
    .bigint allocPtr p

/-- Checked signed less-than comparison (handles both small and BigInt values). -/
def checkedCmpLt (a b : RtInt) : Bool :=
  decide (a.toMathInt < b.toMathInt)

/-- Unchecked 64-bit addition (`BitVec 64`). -/
def uncheckedAdd (a b : BitVec 64) : BitVec 64 := a + b

/-- Unchecked 64-bit subtraction (`BitVec 64`). -/
def uncheckedSub (a b : BitVec 64) : BitVec 64 := a - b

/-- Unchecked 64-bit multiplication (`BitVec 64`). -/
def uncheckedMul (a b : BitVec 64) : BitVec 64 := a * b

/-- Unchecked signed 64-bit less-than comparison (`BitVec.slt`). -/
def uncheckedCmpLt (a b : BitVec 64) : Bool := BitVec.slt a b

/-- BigInt heap refcount table mapping BigInt handle -> refcount. -/
abbrev BigIntHeap := Nat → Nat

/-- Runtime `s1_int_dup`: increments refcount only for heap BigInts; no-op on `.small`. -/
def s1IntDup (h : BigIntHeap) (v : RtInt) : BigIntHeap :=
  match v with
  | .small _ => h
  | .bigint ptr _ => fun p => if p == ptr then h p + 1 else h p

/-- Runtime `s1_int_drop`: decrements refcount only for heap BigInts; no-op on `.small`. -/
def s1IntDrop (h : BigIntHeap) (v : RtInt) : BigIntHeap :=
  match v with
  | .small _ => h
  | .bigint ptr _ => fun p => if p == ptr then h p - 1 else h p

/-- Key round-trip lemma: for any `x ∈ [-2^63, 2^63 - 1]`, `(BitVec.ofInt 64 x).toInt = x`. -/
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

/-- Helper: `BitVec.ofInt 64` is a ring homomorphism for `+`, `-`, `*`. -/
theorem bitvec64_ofInt_add (x y : Int) :
    BitVec.ofInt 64 (x + y) = BitVec.ofInt 64 x + BitVec.ofInt 64 y := by
  simp [BitVec.ofInt_add]

theorem bitvec64_ofInt_sub (x y : Int) :
    BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem bitvec64_ofInt_mul (x y : Int) :
    BitVec.ofInt 64 (x * y) = BitVec.ofInt 64 x * BitVec.ofInt 64 y := by
  simp [BitVec.ofInt_mul]

/-- **Theorem 1a (Positive Soundness — Interprocedural Safe-Interval Check Elimination)**:
    If every caller of `f` passes arguments `x ∈ iv₁`, `y ∈ iv₂` within safe intervals
    `[-2^62, 2^62 - 1]`, then:
    1. `checkedAdd` is bit-identical to `uncheckedAdd` (`BitVec 64` `+`),
    2. `checkedSub` is bit-identical to `uncheckedSub` (`BitVec 64` `-`),
    3. `checkedMul` (when product fits in `i64`, e.g., `I64_MIN ≤ x * y ≤ I64_MAX`)
       is bit-identical to `uncheckedMul` (`BitVec 64` `*`),
    4. `checkedCmpLt` is bit-identical to `uncheckedCmpLt` (`BitVec.slt`). -/
theorem interproc_safe_interval_arith_sound
    (iv₁ iv₂ : IntInterval) (x y : Int) (allocPtr : Nat)
    (hSafe₁ : isSafeInterval iv₁) (hSafe₂ : isSafeInterval iv₂)
    (hx : inInterval x iv₁) (hy : inInterval y iv₂)
    (hMulFits : fitsI64 (x * y)) :
    let bx := BitVec.ofInt 64 x
    let by_ := BitVec.ofInt 64 y
    checkedAdd (.small bx) (.small by_) allocPtr = .small (uncheckedAdd bx by_) ∧
    checkedSub (.small bx) (.small by_) allocPtr = .small (uncheckedSub bx by_) ∧
    checkedMul (.small bx) (.small by_) allocPtr = .small (uncheckedMul bx by_) ∧
    checkedCmpLt (.small bx) (.small by_) = uncheckedCmpLt bx by_ := by
  have hxFits : fitsI64 x := by
    unfold fitsI64 I64_MIN I64_MAX
    unfold isSafeInterval SAFE_MIN SAFE_MAX at hSafe₁
    unfold inInterval at hx
    omega
  have hyFits : fitsI64 y := by
    unfold fitsI64 I64_MIN I64_MAX
    unfold isSafeInterval SAFE_MIN SAFE_MAX at hSafe₂
    unfold inInterval at hy
    omega
  have hToX : (BitVec.ofInt 64 x).toInt = x :=
    bitvec64_ofInt_toInt_exact x hxFits.1 hxFits.2
  have hToY : (BitVec.ofInt 64 y).toInt = y :=
    bitvec64_ofInt_toInt_exact y hyFits.1 hyFits.2
  have hAddFits : I64_MIN ≤ x + y ∧ x + y ≤ I64_MAX := by
    unfold I64_MIN I64_MAX
    unfold isSafeInterval SAFE_MIN SAFE_MAX at hSafe₁ hSafe₂
    unfold inInterval at hx hy
    omega
  have hSubFits : I64_MIN ≤ x - y ∧ x - y ≤ I64_MAX := by
    unfold I64_MIN I64_MAX
    unfold isSafeInterval SAFE_MIN SAFE_MAX at hSafe₁ hSafe₂
    unfold inInterval at hx hy
    omega
  have hMulBounds : I64_MIN ≤ x * y ∧ x * y ≤ I64_MAX := hMulFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [checkedAdd, RtInt.toMathInt, hToX, hToY, uncheckedAdd, hAddFits, and_self,
               ↓reduceIte, bitvec64_ofInt_add]
  · simp only [checkedSub, RtInt.toMathInt, hToX, hToY, uncheckedSub, hSubFits, and_self,
               ↓reduceIte, bitvec64_ofInt_sub]
  · simp only [checkedMul, RtInt.toMathInt, hToX, hToY, uncheckedMul, hMulBounds, and_self,
               ↓reduceIte, bitvec64_ofInt_mul]
  · simp only [checkedCmpLt, RtInt.toMathInt, uncheckedCmpLt, BitVec.slt]
    rfl

/--
info: 'ZedVerify.WaveO4OptSound.interproc_safe_interval_arith_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.interproc_safe_interval_arith_sound

/-- **Theorem 1b (Positive Soundness — BigInt-Free `s1_int_dup` / `s1_int_drop` No-Op)**:
    When a function has no BigInt producers and all callers pass non-BigInt (`.small`)
    arguments, `s1_int_dup` and `s1_int_drop` on every such value are exact no-ops on
    the BigInt heap. -/
theorem interproc_bigint_free_rc_noop (h : BigIntHeap) (w : BitVec 64) :
    s1IntDup h (.small w) = h ∧ s1IntDrop h (.small w) = h := by
  exact ⟨rfl, rfl⟩

/--
info: 'ZedVerify.WaveO4OptSound.interproc_bigint_free_rc_noop' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.interproc_bigint_free_rc_noop

/-- **Theorem 1c (Positive Soundness — 32-bit Mask Range & SHA-256/ChaCha Sum Safety)**:
    For ANY 64-bit word `x : BitVec 64`, `x &&& 0xFFFFFFFF#64` always has signed `i64`
    value in `[0, 2^32 - 1]`. Consequently, summing any 5 masked 32-bit words
    (covering SHA-256 `h + S1 + ch + k + w` and ChaCha20 quarter-round sums) NEVER
    overflows `BitVec 64` signed arithmetic and stays strictly inside `[0, 2^62 - 1]`. -/
theorem mask_u32_range_and_sha_chacha_no_overflow
    (x₁ x₂ x₃ x₄ x₅ : BitVec 64) :
    let m : BitVec 64 := 0xFFFFFFFF#64
    let a₁ := x₁ &&& m
    let a₂ := x₂ &&& m
    let a₃ := x₃ &&& m
    let a₄ := x₄ &&& m
    let a₅ := x₅ &&& m
    (0 ≤ a₁.toInt ∧ a₁.toInt ≤ U32_MAX) ∧
    (0 ≤ (a₁ + a₂ + a₃ + a₄ + a₅).toInt ∧
     (a₁ + a₂ + a₃ + a₄ + a₅).toInt ≤ SAFE_MAX) ∧
    (a₁ + a₂ + a₃ + a₄ + a₅).toInt =
      a₁.toInt + a₂.toInt + a₃.toInt + a₄.toInt + a₅.toInt := by
  have hBound : ∀ z : BitVec 64,
      0 ≤ (z &&& 0xFFFFFFFF#64).toInt ∧ (z &&& 0xFFFFFFFF#64).toInt ≤ U32_MAX := by
    intro z
    have hNat : (z &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
      have hLe : (z &&& 0xFFFFFFFF#64).toNat ≤ (0xFFFFFFFF#64).toNat := by
        exact Nat.and_le_right
      have hMaskVal : (0xFFFFFFFF#64).toNat = 4294967295 := by decide
      omega
    have hToInt : (z &&& 0xFFFFFFFF#64).toInt = ((z &&& 0xFFFFFFFF#64).toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [show 2 * (z &&& 0xFFFFFFFF#64).toNat < 2 ^ 64 by omega, ↓reduceIte]
    unfold U32_MAX
    omega
  have h1 := hBound x₁
  have h2 := hBound x₂
  have h3 := hBound x₃
  have h4 := hBound x₄
  have h5 := hBound x₅
  have hSumEq :
      ((x₁ &&& 0xFFFFFFFF#64) + (x₂ &&& 0xFFFFFFFF#64) + (x₃ &&& 0xFFFFFFFF#64) +
       (x₄ &&& 0xFFFFFFFF#64) + (x₅ &&& 0xFFFFFFFF#64)).toInt =
      (x₁ &&& 0xFFFFFFFF#64).toInt + (x₂ &&& 0xFFFFFFFF#64).toInt +
      (x₃ &&& 0xFFFFFFFF#64).toInt + (x₄ &&& 0xFFFFFFFF#64).toInt +
      (x₅ &&& 0xFFFFFFFF#64).toInt := by
    have hRe : ∀ u : BitVec 64, BitVec.ofInt 64 u.toInt = u :=
      fun u => BitVec.ofInt_toInt (x := u)
    have hTot :
        (x₁ &&& 0xFFFFFFFF#64) + (x₂ &&& 0xFFFFFFFF#64) + (x₃ &&& 0xFFFFFFFF#64) +
        (x₄ &&& 0xFFFFFFFF#64) + (x₅ &&& 0xFFFFFFFF#64) =
        BitVec.ofInt 64
          ((x₁ &&& 0xFFFFFFFF#64).toInt + (x₂ &&& 0xFFFFFFFF#64).toInt +
           (x₃ &&& 0xFFFFFFFF#64).toInt + (x₄ &&& 0xFFFFFFFF#64).toInt +
           (x₅ &&& 0xFFFFFFFF#64).toInt) := by
      simp only [bitvec64_ofInt_add, hRe]
    rw [hTot]
    apply bitvec64_ofInt_toInt_exact
    · unfold I64_MIN U32_MAX at *; omega
    · unfold I64_MAX U32_MAX at *; omega
  refine ⟨h1, ?_, hSumEq⟩
  rw [hSumEq]
  unfold SAFE_MAX U32_MAX at *
  omega

/--
info: 'ZedVerify.WaveO4OptSound.mask_u32_range_and_sha_chacha_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.mask_u32_range_and_sha_chacha_no_overflow

/-- **Negative Control 1 (`neg_shl_1_64_overflows_i64`)**:
    `shl 1 64` has mathematical value `1 * 2^64 = 18446744073709551616`, which overflows
    signed 64-bit `i64` (`> I64_MAX`), whereas unchecked `BitVec 64` shift produces `0`
    (and x86-64 masked `shl` mod 64 produces `1`). Neither matches `2^64`, proving that
    stripping overflow checks on unproved `shl` is UNSOUND. -/
theorem neg_shl_1_64_overflows_i64 :
    let exactVal : Int := (1 : Int) * (2 ^ 64)
    let uncheckedBvShl : BitVec 64 := (1#64) <<< 64
    let x86MaskedShl : BitVec 64 := (1#64) <<< (64 % 64)
    ¬ fitsI64 exactVal ∧
    uncheckedBvShl.toInt ≠ exactVal ∧
    x86MaskedShl.toInt ≠ exactVal := by
  unfold fitsI64 I64_MIN I64_MAX
  decide

/--
info: 'ZedVerify.WaveO4OptSound.neg_shl_1_64_overflows_i64' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.neg_shl_1_64_overflows_i64


/-! ============================================================================
    Part 2: Beyond-Perceus Dead-Owner Linear Field-Stealing (`s1_box_take_field`)
    ============================================================================ -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Value stored in a Perceus heap box slot: either `.empty` (`0` / stolen null)
    or a reference `.obj cid` to child heap object `cid`. -/
inductive HeapVal where
  | empty
  | obj (cid : ObjId)
  deriving DecidableEq, Repr

/-- Perceus heap box: reference count `rc` and payload `slots`. -/
structure HeapBox where
  rc    : Nat
  slots : Array HeapVal
  deriving DecidableEq, Repr

/-- Perceus heap mapping every `ObjId` to its `HeapBox` (`rc = 0` means freed). -/
abbrev PerceusHeap := ObjId → HeapBox

/-- Update a single object's `rc` in the heap. -/
def setRc (h : PerceusHeap) (id : ObjId) (newRc : Nat) : PerceusHeap :=
  fun x => if x == id then { (h x) with rc := newRc } else h x

/-- Update a single object's `slots` in the heap. -/
def setSlots (h : PerceusHeap) (id : ObjId) (newSlots : Array HeapVal) : PerceusHeap :=
  fun x => if x == id then { (h x) with slots := newSlots } else h x

/-- `dup(v)`: if `v = .obj cid`, increments `rc(cid)` by `1`; no-op on `.empty`. -/
def dupVal (h : PerceusHeap) (v : HeapVal) : PerceusHeap :=
  match v with
  | .empty => h
  | .obj cid => setRc h cid ((h cid).rc + 1)

/-- Decrement `rc(cid)` by `1` for a single child slot value (saturating at `0`). -/
def decChildVal (h : PerceusHeap) (v : HeapVal) : PerceusHeap :=
  match v with
  | .empty => h
  | .obj cid => setRc h cid ((h cid).rc - 1)

/-- Decrement all non-empty children in a slot list. -/
def decChildren (h : PerceusHeap) : List HeapVal → PerceusHeap
  | [] => h
  | v :: vs => decChildren (decChildVal h v) vs

/-- Drop a box `bid`: decrements `rc(bid)` by `1`; if `rc(bid)` reaches `0`,
    decrements every non-empty child in `(h bid).slots`. -/
def dropBox (h : PerceusHeap) (bid : ObjId) : PerceusHeap :=
  let b := h bid
  let newRc := b.rc - 1
  let h1 := setRc h bid newRc
  if newRc == 0 then
    decChildren h1 b.slots.toList
  else
    h1

/-- Standard `load(box, k) + dup`: reads slot `k` and increments the child's refcount. -/
def loadAndDup (h : PerceusHeap) (bid : ObjId) (k : Nat) : HeapVal × PerceusHeap :=
  let v := (h bid).slots.getD k .empty
  (v, dupVal h v)

/-- Beyond-Perceus `s1_box_take_field(box, k)`:
    - If `rc(box) == 1` (unique owner): steals slot `k` by zeroing it to `.empty`
      with ZERO refcount traffic (`dup` elided).
    - If `rc(box) ≠ 1` (shared owner): falls back to `load + dup`. -/
def takeField (h : PerceusHeap) (bid : ObjId) (k : Nat) : HeapVal × PerceusHeap :=
  let b := h bid
  let v := b.slots.getD k .empty
  if b.rc == 1 then
    let newSlots := b.slots.setIfInBounds k .empty
    (v, setSlots h bid newSlots)
  else
    (v, dupVal h v)

/-- Count how many times `.obj id` appears in a list of `HeapVal`s. -/
def countObj (id : ObjId) : List HeapVal → Nat
  | [] => 0
  | .empty :: vs => countObj id vs
  | .obj c :: vs => (if c == id then 1 else 0) + countObj id vs

/-- Exact closed-form effect of `decChildren` on any object `id`'s refcount. -/
theorem decChildren_rc (h : PerceusHeap) (vs : List HeapVal) (id : ObjId) :
    (decChildren h vs id).rc = (h id).rc - countObj id vs := by
  induction vs generalizing h with
  | nil => simp [decChildren, countObj]
  | cons v vs ih =>
      cases v with
      | empty =>
          simp only [decChildren, decChildVal, countObj]
          exact ih h
      | obj c =>
          simp only [decChildren, decChildVal, countObj]
          rw [ih]
          simp only [setRc]
          by_cases hEq : c = id
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte]
            omega
          · have hNe1 : (id == c) = false := beq_false_of_ne (Ne.symm hEq)
            have hNe2 : (c == id) = false := beq_false_of_ne hEq
            simp only [hNe1, hNe2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

/-- Effect of replacing index `k` with `.empty` on `countObj` in a list. -/
theorem countObj_set_empty (l : List HeapVal) (k : Nat) (id : ObjId) (hk : k < l.length) :
    countObj id (l.set k .empty) + (if l[k] == .obj id then 1 else 0) = countObj id l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons v vs ih =>
      cases k with
      | zero =>
          simp only [List.set, List.getElem_cons_zero]
          cases v with
          | empty => simp [countObj]
          | obj c =>
              simp only [countObj]
              by_cases hEq : c = id
              · subst hEq; simp; omega
              · have hNe1 : (c == id) = false := beq_false_of_ne hEq
                have hNe2 : (HeapVal.obj c == HeapVal.obj id) = false := by
                  simp [hEq]
                simp [hNe1, hNe2]
      | succ k' =>
          simp only [List.set, List.getElem_cons_succ]
          have hk' : k' < vs.length := by simp at hk; omega
          have hSub := ih k' hk'
          cases v with
          | empty =>
              simp only [countObj]
              exact hSub
          | obj c =>
              simp only [countObj]
              omega

/-- **Theorem 2a (Positive Soundness — Linear Field-Stealing Preserves All Refcounts)**:
    Suppose box `bid` has slot `k < (h bid).slots.size`, `bid` does not hold
    a self-pointer (`countObj bid (h bid).slots.toList = 0`), and every child referenced
    in `(h bid).slots` has sufficient live refcount (`∀ id, countObj id (h bid).slots.toList ≤ (h id).rc`).
    Then replacing `loadAndDup h bid k` followed by `dropBox · bid` with `takeField h bid k`
    followed by `dropBox · bid`:
    1. Returns the exact same stolen value, AND
    2. Produces the exact same final `rc` for EVERY `id : ObjId` in the entire heap
       (zero leaks, zero UAF, zero double-free)! -/
theorem box_take_field_preserves_all_rc
    (h : PerceusHeap) (bid : ObjId) (k : Nat)
    (hk : k < (h bid).slots.size)
    (hNoSelf : countObj bid (h bid).slots.toList = 0)
    (hValidRc : ∀ id, countObj id (h bid).slots.toList ≤ (h id).rc) :
    let (vOrig, hOrig1) := loadAndDup h bid k
    let hOrig2 := dropBox hOrig1 bid
    let (vOpt, hOpt1) := takeField h bid k
    let hOpt2 := dropBox hOpt1 bid
    vOpt = vOrig ∧ (∀ id : ObjId, (hOpt2 id).rc = (hOrig2 id).rc) := by
  dsimp only [loadAndDup, takeField]
  by_cases hRc1 : ((h bid).rc == 1) = true
  · simp only [hRc1, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    intro id
    have hRcEq : (h bid).rc = 1 := eq_of_beq hRc1
    have hGet : (h bid).slots.getD k .empty = (h bid).slots[k] := by
      simp [Array.getD, hk]
    have hSlotMem : ∀ cid, (h bid).slots[k] = .obj cid → cid ≠ bid := by
      intro cid hEq hSame
      subst cid
      have hkList : k < (h bid).slots.toList.length := by simpa using hk
      have hCnt := countObj_set_empty (h bid).slots.toList k bid hkList
      have hElem : (h bid).slots.toList[k] = .obj bid := by simpa using hEq
      rw [hElem] at hCnt
      simp only [beq_self_eq_true, ↓reduceIte] at hCnt
      omega
    have hSetList :
        ((h bid).slots.setIfInBounds k .empty).toList =
        (h bid).slots.toList.set k .empty := by
      simp [Array.setIfInBounds, hk]
    have hOptEval :
        (dropBox (setSlots h bid ((h bid).slots.setIfInBounds k .empty)) bid id).rc =
        (if id == bid then 0 else (h id).rc) -
          countObj id ((h bid).slots.toList.set k .empty) := by
      simp only [dropBox, setSlots, beq_self_eq_true, ↓reduceIte, hRcEq]
      rw [decChildren_rc, hSetList]
      simp only [setRc]
      by_cases hId : id = bid
      · subst hId; simp
      · have hNe : (id == bid) = false := beq_false_of_ne hId
        simp [setSlots, hNe]
    rw [hOptEval, hGet]
    have hkList : k < (h bid).slots.toList.length := by simpa using hk
    have hCnt := countObj_set_empty (h bid).slots.toList k id hkList
    cases hSlot : (h bid).slots[k] with
    | empty =>
        simp only [dupVal, dropBox, hRcEq, Nat.sub_self, beq_self_eq_true, ↓reduceIte]
        rw [decChildren_rc]
        have hElem : (h bid).slots.toList[k] = .empty := by simpa using hSlot
        rw [hElem] at hCnt
        have hEmptyNe : (HeapVal.empty == HeapVal.obj id) = false := by simp
        simp only [hEmptyNe, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hCnt
        rw [hCnt]
        simp only [setRc]
        by_cases hId : id = bid
        · subst hId; simp
        · have hNe : (id == bid) = false := beq_false_of_ne hId
          simp [hNe]
    | obj cid =>
        have hCidNe : cid ≠ bid := hSlotMem cid hSlot
        have hBidNeCid : (bid == cid) = false := beq_false_of_ne (Ne.symm hCidNe)
        have hElem : (h bid).slots.toList[k] = .obj cid := by simpa using hSlot
        rw [hElem] at hCnt
        simp only [dupVal, dropBox, setRc, hBidNeCid, Bool.false_eq_true, ↓reduceIte, hRcEq,
                   Nat.sub_self, beq_self_eq_true]
        rw [decChildren_rc]
        simp only [setRc]
        by_cases hIdBid : id = bid
        · subst hIdBid
          simp only [beq_self_eq_true, ↓reduceIte]
          omega
        · have hNeBid : (id == bid) = false := beq_false_of_ne hIdBid
          simp only [hNeBid, Bool.false_eq_true, ↓reduceIte]
          by_cases hIdCid : id = cid
          · subst hIdCid
            simp only [beq_self_eq_true, ↓reduceIte] at hCnt ⊢
            have hVal := hValidRc id
            omega
          · have hNeCid : (id == cid) = false := beq_false_of_ne hIdCid
            have hNeVal : (HeapVal.obj cid == HeapVal.obj id) = false := by
              simp [Ne.symm hIdCid]
            simp only [hNeCid, Bool.false_eq_true, ↓reduceIte]
            simp only [hNeVal, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hCnt
            rw [hCnt]
  · simp only [hRc1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ => trivial⟩

/--
info: 'ZedVerify.WaveO4OptSound.box_take_field_preserves_all_rc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.box_take_field_preserves_all_rc

/-- **Theorem 2b (Positive Soundness — Strict `rc == 1` Child Uniqueness Preservation)**:
    When `rc(bid) == 1`, slot `k` holds `.obj cid` (`cid ≠ bid`), `rc(cid) == 1`, and
    `cid` does not appear in any other slot of `bid` (`countObj cid (h bid).slots.toList = 1`),
    then `takeField h bid k` preserves `(h1 cid).rc = 1` IMMEDIATELY after the steal (never
    temporarily bumping to `2` as `load + dup` does!) AND preserves `(h2 cid).rc = 1` after
    `dropBox h1 bid`. -/
theorem box_take_field_preserves_child_uniqueness
    (h : PerceusHeap) (bid cid : ObjId) (k : Nat)
    (hk : k < (h bid).slots.size)
    (hBoxUnique : (h bid).rc = 1)
    (hChildUnique : (h cid).rc = 1)
    (hSlot : (h bid).slots[k] = .obj cid)
    (hNe : cid ≠ bid)
    (hSingleOcc : countObj cid (h bid).slots.toList = 1) :
    let (v, h1) := takeField h bid k
    let h2 := dropBox h1 bid
    v = .obj cid ∧ (h1 cid).rc = 1 ∧ (h2 cid).rc = 1 := by
  have hGet : (h bid).slots.getD k .empty = .obj cid := by
    simp [Array.getD, hk, hSlot]
  have hCidNeBid : (cid == bid) = false := beq_false_of_ne hNe
  simp only [takeField, hBoxUnique, beq_self_eq_true, ↓reduceIte, hGet]
  refine ⟨trivial, ?_, ?_⟩
  · simp [setSlots, hCidNeBid, hChildUnique]
  · simp only [dropBox, setSlots, beq_self_eq_true, ↓reduceIte, hBoxUnique]
    rw [decChildren_rc]
    have hSetList :
        ((h bid).slots.setIfInBounds k .empty).toList =
        (h bid).slots.toList.set k .empty := by
      simp [Array.setIfInBounds, hk]
    rw [hSetList]
    have hkList : k < (h bid).slots.toList.length := by simpa using hk
    have hCnt := countObj_set_empty (h bid).slots.toList k cid hkList
    have hElem : (h bid).slots.toList[k] = .obj cid := by simpa using hSlot
    rw [hElem] at hCnt
    simp only [beq_self_eq_true, ↓reduceIte] at hCnt
    have hZero : countObj cid ((h bid).slots.toList.set k .empty) = 0 := by omega
    rw [hZero]
    simp [setRc, setSlots, hCidNeBid, hChildUnique]

/--
info: 'ZedVerify.WaveO4OptSound.box_take_field_preserves_child_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.box_take_field_preserves_child_uniqueness

/-- **Negative Control 2 (`neg_take_field_double_read_reads_zero`)**:
    Stealing slot `0` of a uniquely-owned box `bid = 0` (`rc = 1`) when `box[0]` is read
    a SECOND time before `drop(box)` yields `.empty` (`0`) on the second read instead of
    the original child `.obj 1`, proving our `!seen_offs.contains(off)` backward-walk
    guard is REQUIRED! -/
theorem neg_take_field_double_read_reads_zero :
    let h0 : PerceusHeap := fun id =>
      if id == 0 then { rc := 1, slots := #[.obj 1] }
      else if id == 1 then { rc := 1, slots := #[] }
      else { rc := 0, slots := #[] }
    let (firstOrig, hOrig1) := loadAndDup h0 0 0
    let secondOrig := (hOrig1 0).slots.getD 0 .empty
    let (firstSteal, hSteal1) := takeField h0 0 0
    let secondSteal := (hSteal1 0).slots.getD 0 .empty
    firstOrig = .obj 1 ∧
    secondOrig = .obj 1 ∧
    firstSteal = .obj 1 ∧
    secondSteal = .empty ∧
    secondSteal ≠ secondOrig := by
  decide

/--
info: 'ZedVerify.WaveO4OptSound.neg_take_field_double_read_reads_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.neg_take_field_double_read_reads_zero


/-! ============================================================================
    Part 3: Affine Preheader Bounds-Check Versioning & `#outOfBounds` Tag-Thread
            Soundness (`ir_opt_licm_arr`)
    ============================================================================ -/

/-- Runtime result tag for an array element access (`0` = ok, `#outOfBounds` = OOB). -/
inductive ArrTag where
  | ok
  | outOfBounds
  deriving DecidableEq, Repr

/-- Tagged result of a flat-array access. -/
structure ArrRes where
  tag : ArrTag
  val : Int
  deriving DecidableEq, Repr

/-- Checked flat-array load: checks `0 ≤ idx < arr.size`, returning `#outOfBounds`
    on violation and `.ok` with the element value when in bounds. -/
def checkedArrGet (arr : Array Int) (idx : BitVec 64) : ArrRes :=
  let i := idx.toInt
  if 0 ≤ i ∧ i < (arr.size : Int) then
    { tag := .ok, val := arr.getD i.toNat 0 }
  else
    { tag := .outOfBounds, val := 0 }

/-- Unchecked fast-path flat-array load (omits bounds check and threads tag `.ok`). -/
def uncheckedArrGet (arr : Array Int) (idx : BitVec 64) : ArrRes :=
  { tag := .ok, val := arr.getD idx.toInt.toNat 0 }

/-- **Theorem 3a (Positive Soundness — Affine Preheader Bounds-Check Elimination)**:
    For a flat array `arr` of length `L = arr.size` and affine index `base + k` over
    `k ∈ [k0, k1)` satisfying the overflow-free preheader guard:
    - `0 ≤ base + k0`,
    - `base + k1 ≤ arr.size`,
    - `base + k1 ≤ I64_MAX` (no signed 64-bit wrap),
    every iteration `k ∈ [k0, k1)` produces an in-bounds `BitVec 64` index strictly
    `< arr.size`, produces tag `.ok ≠ .outOfBounds`, and `checkedArrGet` is
    observationally identical to `uncheckedArrGet`. -/
theorem affine_preheader_bounds_elim_sound
    (arr : Array Int) (base k0 k1 k : Int)
    (hLo : 0 ≤ base + k0)
    (hHi : base + k1 ≤ (arr.size : Int))
    (hNoWrap : base + k1 ≤ I64_MAX)
    (hkLo : k0 ≤ k)
    (hkHi : k < k1) :
    let idxBv := BitVec.ofInt 64 base + BitVec.ofInt 64 k
    (0 ≤ idxBv.toInt ∧ idxBv.toInt < (arr.size : Int)) ∧
    (checkedArrGet arr idxBv).tag = .ok ∧
    (checkedArrGet arr idxBv).tag ≠ .outOfBounds ∧
    checkedArrGet arr idxBv = uncheckedArrGet arr idxBv := by
  have hBvEq : BitVec.ofInt 64 base + BitVec.ofInt 64 k = BitVec.ofInt 64 (base + k) := by
    rw [bitvec64_ofInt_add]
  have hFits : I64_MIN ≤ base + k ∧ base + k ≤ I64_MAX := by
    unfold I64_MIN I64_MAX at *
    omega
  have hToInt : (BitVec.ofInt 64 base + BitVec.ofInt 64 k).toInt = base + k := by
    rw [hBvEq]
    exact bitvec64_ofInt_toInt_exact (base + k) hFits.1 hFits.2
  have hInBounds : 0 ≤ (BitVec.ofInt 64 base + BitVec.ofInt 64 k).toInt ∧
                   (BitVec.ofInt 64 base + BitVec.ofInt 64 k).toInt < (arr.size : Int) := by
    rw [hToInt]
    omega
  refine ⟨hInBounds, ?_, ?_, ?_⟩
  · simp only [checkedArrGet, hInBounds, and_self, ↓reduceIte]
  · simp only [checkedArrGet, hInBounds, and_self, ↓reduceIte]
    decide
  · simp only [checkedArrGet, uncheckedArrGet, hInBounds, and_self, ↓reduceIte]

/--
info: 'ZedVerify.WaveO4OptSound.affine_preheader_bounds_elim_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.affine_preheader_bounds_elim_sound

/-- **Negative Control 3 (`neg_affine_preheader_wrap_unsound`)**:
    If `base + k1` wraps signed 64-bit arithmetic (`base = 2^63 - 2`, `k0 = 0`, `k1 = 4`,
    `L = 10`), the naive wrapped preheader check `(base_bv + k1_bv).toInt ≤ L` FALSELY
    SUCCEEDS (`-9223372036854775806 ≤ 10`), while at `k = 2` the index wraps to
    `-2^63 < 0`, causing `checkedArrGet` to return `.outOfBounds` while `uncheckedArrGet`
    returns `.ok` — proving an overflow-free preheader check is REQUIRED! -/
theorem neg_affine_preheader_wrap_unsound :
    let arr : Array Int := #[10, 20, 30, 40, 50, 60, 70, 80, 90, 100]
    let baseBv : BitVec 64 := BitVec.ofInt 64 (2 ^ 63 - 2)
    let k0Bv : BitVec 64 := BitVec.ofInt 64 0
    let k1Bv : BitVec 64 := BitVec.ofInt 64 4
    let kMidBv : BitVec 64 := BitVec.ofInt 64 2
    0 ≤ (baseBv + k0Bv).toInt ∧
    (baseBv + k1Bv).toInt ≤ (arr.size : Int) ∧
    (baseBv + kMidBv).toInt < 0 ∧
    (checkedArrGet arr (baseBv + kMidBv)).tag = .outOfBounds ∧
    checkedArrGet arr (baseBv + kMidBv) ≠ uncheckedArrGet arr (baseBv + kMidBv) := by
  decide

/--
info: 'ZedVerify.WaveO4OptSound.neg_affine_preheader_wrap_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.neg_affine_preheader_wrap_unsound


/-! ============================================================================
    Part 4: Interprocedural Raw-`f64`-Bits Parameter Propagation (`ir_opt_f64_mem`)
    ============================================================================ -/

/-- Exact IEEE-754 binary64 value represented by its 64-bit bit pattern
    (faithfully distinguishes `+0.0`, `-0.0`, subnormals, `±Inf`, quiet NaN,
    signaling NaN, and arbitrary NaN payloads bit-for-bit). -/
structure Ieee64 where
  bits : BitVec 64
  deriving DecidableEq, Repr

/-- Exact `f64_to_bits` (`movq xmm -> gpr`). -/
def f64ToBits (x : Ieee64) : BitVec 64 := x.bits

/-- Exact `f64_from_bits` (`movq gpr -> xmm`). -/
def f64FromBits (b : BitVec 64) : Ieee64 := ⟨b⟩

/-- Runtime parameter passing an `i64` word that may be either raw IEEE-754 bits
    or a tagged heap-BigInt sentinel handle whose payload encodes the 64-bit pattern. -/
inductive RtF64Param where
  | rawBits (b : BitVec 64)
  | bigintSentinel (handle : BitVec 64) (payloadBits : BitVec 64)
  deriving DecidableEq, Repr

/-- Checked runtime helper `s1_f64_from_bits`: unboxes a BigInt sentinel if tagged,
    otherwise performs direct `movq` (`f64FromBits`). -/
def s1F64FromBits : RtF64Param → Ieee64
  | .rawBits b => f64FromBits b
  | .bigintSentinel _ payloadBits => f64FromBits payloadBits

/-- Unchecked raw `movq` bitcast: blindly reinterprets the 64-bit register word as
    IEEE-754 bits without checking for a BigInt sentinel tag. -/
def rawMovqFromBits : RtF64Param → Ieee64
  | .rawBits b => f64FromBits b
  | .bigintSentinel handle _ => f64FromBits handle

/-- **Theorem 4a (Positive Soundness — Interprocedural Raw-`f64`-Bits Propagation)**:
    If every call site passes `f64ToBits x` (raw IEEE-754 `BitVec 64`, never a tagged
    BigInt sentinel) into parameter `p`, then:
    1. `s1F64FromBits p = rawMovqFromBits p` (safe to lower to 1-instruction `movq`),
    2. `s1F64FromBits p = f64FromBits (f64ToBits x)`,
    3. `f64FromBits (f64ToBits x) = x` bit-for-bit for ALL IEEE-754 64-bit patterns. -/
theorem interproc_f64_bits_prop_sound (x : Ieee64) :
    let p := RtF64Param.rawBits (f64ToBits x)
    s1F64FromBits p = rawMovqFromBits p ∧
    s1F64FromBits p = f64FromBits (f64ToBits x) ∧
    f64FromBits (f64ToBits x) = x := by
  exact ⟨rfl, rfl, rfl⟩

/--
info: 'ZedVerify.WaveO4OptSound.interproc_f64_bits_prop_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.interproc_f64_bits_prop_sound

/-- **Theorem 4b (Positive Soundness — Bit-Exact Round-Trip on Special IEEE-754 Values)**:
    Explicitly verifies bit-for-bit preservation of `-0.0`, minimum positive subnormal,
    `+Inf`, `-Inf`, quiet `NaN`, and signaling `NaN` bit patterns. -/
theorem f64_bits_roundtrip_special_values :
    let negZero   : Ieee64 := ⟨0x8000000000000000#64⟩
    let posZero   : Ieee64 := ⟨0x0000000000000000#64⟩
    let subnormal : Ieee64 := ⟨0x0000000000000001#64⟩
    let posInf    : Ieee64 := ⟨0x7FF0000000000000#64⟩
    let negInf    : Ieee64 := ⟨0xFFF0000000000000#64⟩
    let quietNaN  : Ieee64 := ⟨0x7FF8000000000000#64⟩
    let sigNaN    : Ieee64 := ⟨0x7FF8000000000001#64⟩
    f64FromBits (f64ToBits negZero) = negZero ∧
    f64FromBits (f64ToBits negZero) ≠ posZero ∧
    f64FromBits (f64ToBits subnormal) = subnormal ∧
    f64FromBits (f64ToBits posInf) = posInf ∧
    f64FromBits (f64ToBits negInf) = negInf ∧
    f64FromBits (f64ToBits quietNaN) = quietNaN ∧
    f64FromBits (f64ToBits sigNaN) = sigNaN ∧
    quietNaN ≠ sigNaN := by
  decide

/--
info: 'ZedVerify.WaveO4OptSound.f64_bits_roundtrip_special_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.f64_bits_roundtrip_special_values

/-- **Negative Control 4 (`neg_unproved_bigint_param_not_raw_movq`)**:
    An unproved `i64` parameter holding a BigInt sentinel handle (`0x8000000000000001#64`)
    whose BigInt payload is `1.0` (`0x3FF0000000000000#64`) decodes via `s1F64FromBits`
    to `1.0`, whereas raw `movq` (`rawMovqFromBits`) reinterprets the sentinel handle
    itself as a negative subnormal — proving interprocedural raw-bits proof is REQUIRED! -/
theorem neg_unproved_bigint_param_not_raw_movq :
    let p := RtF64Param.bigintSentinel 0x8000000000000001#64 0x3FF0000000000000#64
    s1F64FromBits p = ⟨0x3FF0000000000000#64⟩ ∧
    rawMovqFromBits p = ⟨0x8000000000000001#64⟩ ∧
    s1F64FromBits p ≠ rawMovqFromBits p := by
  decide

/--
info: 'ZedVerify.WaveO4OptSound.neg_unproved_bigint_param_not_raw_movq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.neg_unproved_bigint_param_not_raw_movq


/-! ============================================================================
    Part 5: Exact-SSA AVX2 Auto-Dispatch Guard (`simd_avx2_match`)
    ============================================================================ -/

/-- SSA virtual register ID. -/
abbrev VReg := Nat

/-- Minimal SSA loop-body IR for array reduction loops (`i64` stride = 8 bytes). -/
inductive SimdLoopOp where
  | loadElem (dst : VReg)
  | mul (dst r1 r2 : VReg)
  | add (dst r1 r2 : VReg)
  | addConst (dst r : VReg) (c : Int)
  deriving DecidableEq, Repr

/-- Count loads in a loop body. -/
def countLoads : List SimdLoopOp → Nat
  | [] => 0
  | .loadElem _ :: rest => 1 + countLoads rest
  | _ :: rest => countLoads rest

/-- Count add-like ops (`add` or `addConst`) in a loop body. -/
def countAdds : List SimdLoopOp → Nat
  | [] => 0
  | .add _ _ _ :: rest => 1 + countAdds rest
  | .addConst _ _ _ :: rest => 1 + countAdds rest
  | _ :: rest => countAdds rest

/-- Check whether the loop body contains a constant stride `8`. -/
def hasConst8 : List SimdLoopOp → Bool
  | [] => false
  | .addConst _ _ c :: rest => (c == 8) || hasConst8 rest
  | _ :: rest => hasConst8 rest

/-- Unsound op-histogram matcher: only checks `loads == 1`, `adds >= 2`, `const 8`. -/
def opHistogramMatch (body : List SimdLoopOp) : Bool :=
  (countLoads body == 1) && (countAdds body >= 2) && hasConst8 body

/-- Exact-SSA AVX2 sum-reduction matcher (`simd_avx2_match`):
    accepts ONLY the exact 3-instruction dataflow:
      `loadElem vLoad; add accOut accIn vLoad; addConst ivOut ivIn 8`
    (with `vLoad ≠ accIn` so the loaded element is added directly into `accIn`). -/
def exactSsaSumMatch (body : List SimdLoopOp) (accIn ivIn accOut ivOut : VReg) : Bool :=
  match body with
  | [.loadElem vLoad, .add aOut aIn vArg, .addConst iOut iIn c] =>
      (aOut == accOut) && (aIn == accIn) && (vArg == vLoad) &&
      (vLoad != accIn) && (iOut == ivOut) && (iIn == ivIn) && (c == 8)
  | _ => false

/-- Evaluate a single SSA loop instruction against register file `regs` and loaded element `elem`. -/
def evalSimdOp (elem : Int) (regs : VReg → Int) : SimdLoopOp → (VReg → Int)
  | .loadElem dst => fun r => if r == dst then elem else regs r
  | .mul dst r1 r2 => fun r => if r == dst then regs r1 * regs r2 else regs r
  | .add dst r1 r2 => fun r => if r == dst then regs r1 + regs r2 else regs r
  | .addConst dst r1 c => fun r => if r == dst then regs r1 + c else regs r

/-- Evaluate a list of SSA loop instructions in order. -/
def evalSimdBody (elem : Int) : List SimdLoopOp → (VReg → Int) → (VReg → Int)
  | [], regs => regs
  | op :: rest, regs => evalSimdBody elem rest (evalSimdOp elem regs op)

/-- Execute a reduction loop over `xs` starting from accumulator `acc` (in `accIn`,
    updated from `accOut` each iteration). -/
def evalReduceLoop (body : List SimdLoopOp) (accIn ivIn accOut ivOut : VReg) :
    List Int → Int → Int → Int
  | [], acc, _ => acc
  | x :: xs, acc, iv =>
      let initRegs : VReg → Int := fun r =>
        if r == accIn then acc else if r == ivIn then iv else 0
      let outRegs := evalSimdBody x body initRegs
      evalReduceLoop body accIn ivIn accOut ivOut xs (outRegs accOut) (outRegs ivOut)

/-- Reference AVX2 horizontal sum reduction `sum(xs)`. -/
def avx2Sum (xs : List Int) (init : Int) : Int :=
  xs.foldl (· + ·) init

/-- **Theorem 5a (Positive Soundness — Exact-SSA AVX2 Sum Dispatch)**:
    Whenever `exactSsaSumMatch body accIn ivIn accOut ivOut = true` and `accOut ≠ ivOut`,
    executing `evalReduceLoop` on ANY input list `xs` produces the exact same result as
    `avx2Sum xs init`. -/
theorem exact_ssa_avx2_sum_sound
    (body : List SimdLoopOp) (accIn ivIn accOut ivOut : VReg)
    (hMatch : exactSsaSumMatch body accIn ivIn accOut ivOut = true)
    (hDisj : accOut ≠ ivOut) :
    ∀ (xs : List Int) (acc iv : Int),
      evalReduceLoop body accIn ivIn accOut ivOut xs acc iv = avx2Sum xs acc := by
  cases body with
  | nil => simp [exactSsaSumMatch] at hMatch
  | cons op1 r1 =>
      cases op1 with
      | loadElem vLoad =>
          cases r1 with
          | nil => simp [exactSsaSumMatch] at hMatch
          | cons op2 r2 =>
              cases op2 with
              | add aOut aIn vArg =>
                  cases r2 with
                  | nil => simp [exactSsaSumMatch] at hMatch
                  | cons op3 r3 =>
                      cases op3 with
                      | addConst iOut iIn c =>
                          cases r3 with
                          | nil =>
                              simp only [exactSsaSumMatch, Bool.and_eq_true, beq_iff_eq,
                                         bne_iff_ne] at hMatch
                              rcases hMatch with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hVNe⟩, h4⟩, h5⟩, h6⟩
                              subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                              intro xs
                              induction xs with
                              | nil =>
                                  intro acc iv
                                  rfl
                              | cons x xs ih =>
                                  intro acc iv
                                  simp only [evalReduceLoop, evalSimdBody, evalSimdOp, avx2Sum,
                                             List.foldl]
                                  have hNe1 : (aOut == iOut) = false := beq_false_of_ne hDisj
                                  have hNe2 : (aIn == vArg) = false :=
                                    beq_false_of_ne (Ne.symm hVNe)
                                  simp only [hNe1, hNe2, beq_self_eq_true, Bool.false_eq_true,
                                             ↓reduceIte]
                                  exact ih (acc + x) _
                          | cons _ _ => simp [exactSsaSumMatch] at hMatch
                      | _ => simp [exactSsaSumMatch] at hMatch
              | _ => simp [exactSsaSumMatch] at hMatch
      | _ => simp [exactSsaSumMatch] at hMatch

/--
info: 'ZedVerify.WaveO4OptSound.exact_ssa_avx2_sum_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.exact_ssa_avx2_sum_sound

/-- **Negative Control 5 (`neg_op_histogram_accepts_sum_squares`)**:
    Op-histogram matching (`loads == 1, adds >= 2, const 8`) accepts
    `sum_squares(a, n) = sum(a[i] * a[i])` while exact SSA dataflow (`exactSsaSumMatch`)
    rejects it, and on `[2, 3]` we have `sum_squares([2, 3]) = 13 ≠ sum([2, 3]) = 5`! -/
theorem neg_op_histogram_accepts_sum_squares :
    let sumSquaresBody : List SimdLoopOp := [
      .loadElem 2,
      .mul 3 2 2,
      .add 4 0 3,
      .addConst 5 1 8
    ]
    opHistogramMatch sumSquaresBody = true ∧
    exactSsaSumMatch sumSquaresBody 0 1 4 5 = false ∧
    evalReduceLoop sumSquaresBody 0 1 4 5 [2, 3] 0 0 = 13 ∧
    avx2Sum [2, 3] 0 = 5 ∧
    evalReduceLoop sumSquaresBody 0 1 4 5 [2, 3] 0 0 ≠ avx2Sum [2, 3] 0 := by
  decide

/--
info: 'ZedVerify.WaveO4OptSound.neg_op_histogram_accepts_sum_squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO4OptSound.neg_op_histogram_accepts_sum_squares

end ZedVerify.WaveO4OptSound
