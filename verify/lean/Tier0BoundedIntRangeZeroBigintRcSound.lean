/-
  Wave 74 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Tier0BoundedIntRangeZeroBigintRcSound.lean

  Tier-0 Arbitrary-Precision `int` Range Narrowing & Zero BigInt RC Soundness:
  Formalizes Zed's Tier-0 static range narrowing pass combining interval,
  counted-loop induction, and bitmask analyses. Proves that whenever static
  analysis establishes `v ∈ [-2^62, 2^62 - 1]`, replacing checked arbitrary-
  precision BigInt operations and `s1_int_dup` / `s1_int_drop` reference-count
  operations with raw `i64` operations is:
    1. Bit-for-bit exact (identical mathematical integer result to the reference
       checked BigInt + RC machine across straight-line ops, bitmasks, selects,
       and arbitrary counted loops),
    2. Zero-overhead on proven Tier-0 regions (`checkedOps = 0`, `rcDups = 0`,
       `rcDrops = 0`, `heapAllocs = 0`),
    3. Strictly fail-closed on unbounded (`.top`) or out-of-range operands
       (automatically retaining checked BigInt ops + `s1_int_dup`/`s1_int_drop`).

  Structure:
    - Section 1: Tier-0 Signed 63-Bit Bounds `[-2^62, 2^62 - 1]`, Signed `i64`
                 Two's-Complement Wrap Model, and Single-Step Headroom Lemmas.
    - Section 2: Unified Abstract Range Domain (`AbsRange`: Interval, Loop
                 Induction, and Bitmask Analyses with `.top` Fail-Closed Lattice).
    - Section 3: Concrete IR (`FlatInstr`, `Stmt`, `Prog`), Fail-Closed Selective
                 Lowering (`lowerProg`), and Decidable Verification Predicates.
    - Section 4: Dual-World Operational Semantics (Reference Checked BigInt + RC
                 Machine vs. Lowered Tier-0 Raw `i64` Machine vs. Unsafe Raw `i64`
                 Machine for Negative Controls).
    - Section 5: Abstract Interpretation Soundness, Fail-Closed Theorems,
                 Exact Bisimulation, Zero-BigInt/Zero-RC Cost Theorem, and
                 Master Soundness Theorem.
    - Section 6: Four Positive End-to-End Witnesses & Four Constructive
                 Negative-Control Counterexample Theorems (`decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Tier0BoundedIntRangeZeroBigintRcSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Tier0BoundedIntRangeZeroBigintRcSound.lean
-/

namespace ZedVerify.Tier0BoundedIntRangeZeroBigintRcSound

/-! ## Section 1: Tier-0 Bounds `[-2^62, 2^62 - 1]` & Signed `i64` Wrap Model -/

/-- Minimum value representable in Zed's Tier-0 inline tagged `int`: `-2^62`. -/
def T0_MIN : Int := -4611686018427387904

/-- Maximum value representable in Zed's Tier-0 inline tagged `int`: `2^62 - 1`. -/
def T0_MAX : Int :=  4611686018427387903

/-- Minimum signed 64-bit two's-complement integer: `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit two's-complement integer: `2^63 - 1`. -/
def I64_MAX : Int :=  9223372036854775807

/-- Signed 64-bit modulus: `2^64`. -/
def I64_MOD : Int :=  18446744073709551616

theorem T0_MIN_eq_pow : T0_MIN = -(2 ^ 62 : Int) := by decide
theorem T0_MAX_eq_pow : T0_MAX = (2 ^ 62 : Int) - 1 := by decide
theorem I64_MIN_eq_pow : I64_MIN = -(2 ^ 63 : Int) := by decide
theorem I64_MAX_eq_pow : I64_MAX = (2 ^ 63 : Int) - 1 := by decide

/-- Mathematical predicate: `v ∈ [-2^62, 2^62 - 1]`. -/
def inTier0 (v : Int) : Prop := T0_MIN ≤ v ∧ v ≤ T0_MAX

/-- Decidable check for `v ∈ [-2^62, 2^62 - 1]`. -/
def inTier0Bool (v : Int) : Bool := decide (T0_MIN ≤ v) && decide (v ≤ T0_MAX)

/-- Mathematical predicate: `v ∈ [-2^63, 2^63 - 1]`. -/
def fitsI64 (v : Int) : Prop := I64_MIN ≤ v ∧ v ≤ I64_MAX

/-- Decidable check for `v ∈ [-2^63, 2^63 - 1]`. -/
def fitsI64Bool (v : Int) : Bool := decide (I64_MIN ≤ v) && decide (v ≤ I64_MAX)

theorem inTier0Bool_eq_true_iff (v : Int) : inTier0Bool v = true ↔ inTier0 v := by
  simp [inTier0Bool, inTier0]

theorem fitsI64Bool_eq_true_iff (v : Int) : fitsI64Bool v = true ↔ fitsI64 v := by
  simp [fitsI64Bool, fitsI64]

theorem inTier0_implies_fitsI64 {v : Int} (h : inTier0 v) : fitsI64 v := by
  unfold inTier0 fitsI64 T0_MIN T0_MAX I64_MIN I64_MAX at *
  omega

/-- Native 64-bit two's-complement wrap-around semantics. -/
def wrapI64 (v : Int) : Int := ((v - I64_MIN) % I64_MOD) + I64_MIN

theorem wrapI64_eq_self {v : Int} (h : fitsI64 v) : wrapI64 v = v := by
  unfold wrapI64 fitsI64 I64_MIN I64_MAX I64_MOD at *
  have h1 : 0 ≤ v - (-9223372036854775808) := by omega
  have h2 : v - (-9223372036854775808) < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h1 h2]
  omega

theorem wrapI64_eq_self_of_inTier0 {v : Int} (h : inTier0 v) : wrapI64 v = v :=
  wrapI64_eq_self (inTier0_implies_fitsI64 h)

/-- Tier-0 single-step headroom: adding any two Tier-0 values never overflows `i64`. -/
theorem tier0_add_fitsI64 {x y : Int} (hx : inTier0 x) (hy : inTier0 y) :
    fitsI64 (x + y) := by
  unfold inTier0 fitsI64 T0_MIN T0_MAX I64_MIN I64_MAX at *
  omega

/-- Tier-0 single-step headroom: subtracting any two Tier-0 values never overflows `i64`. -/
theorem tier0_sub_fitsI64 {x y : Int} (hx : inTier0 x) (hy : inTier0 y) :
    fitsI64 (x - y) := by
  unfold inTier0 fitsI64 T0_MIN T0_MAX I64_MIN I64_MAX at *
  omega

/-- Tier-0 single-step headroom: negating any Tier-0 value never overflows `i64`. -/
theorem tier0_neg_fitsI64 {x : Int} (hx : inTier0 x) : fitsI64 (-x) := by
  unfold inTier0 fitsI64 T0_MIN T0_MAX I64_MIN I64_MAX at *
  omega

/-- Exact integer absolute value. -/
def intAbs (v : Int) : Int := if 0 ≤ v then v else -v

/-- Exact unsigned low-`bits` bitmask extraction: `x mod 2^bits ∈ [0, 2^bits - 1]`. -/
def maskBits (x : Int) (bits : Nat) : Int := x % ((2 ^ bits : Nat) : Int)

theorem pow2_pos_int (bits : Nat) : (0 : Int) < ((2 ^ bits : Nat) : Int) := by
  have h : 0 < 2 ^ bits := Nat.pow_pos (by decide : 0 < 2)
  omega

theorem maskBits_bounds (x : Int) (bits : Nat) :
    0 ≤ maskBits x bits ∧ maskBits x bits ≤ ((2 ^ bits : Nat) : Int) - 1 := by
  unfold maskBits
  have hpos : (0 : Int) < ((2 ^ bits : Nat) : Int) := pow2_pos_int bits
  have hne : ((2 ^ bits : Nat) : Int) ≠ 0 := by omega
  have hlo : 0 ≤ x % ((2 ^ bits : Nat) : Int) := Int.emod_nonneg x hne
  have hhi : x % ((2 ^ bits : Nat) : Int) < ((2 ^ bits : Nat) : Int) := Int.emod_lt_of_pos x hpos
  omega

/-! ## Section 2: Unified Abstract Range Domain (Interval + Loop + Bitmask) -/

/-- Abstract integer range: either a closed interval `[lo, hi]` or unbounded `.top`. -/
inductive AbsRange where
  | bounded (lo hi : Int)
  | top
  deriving DecidableEq, Repr

/-- Concretization relation `γ(r)`. -/
def AbsRange.contains : AbsRange → Int → Prop
  | .bounded lo hi, v => lo ≤ v ∧ v ≤ hi
  | .top, _           => True

/-- Fail-closed Tier-0 membership gate: `.top` always returns `false`. -/
def AbsRange.fitsTier0 : AbsRange → Bool
  | .bounded lo hi => decide (lo ≤ hi) && decide (T0_MIN ≤ lo) && decide (hi ≤ T0_MAX)
  | .top           => false

theorem AbsRange.top_fitsTier0_false : AbsRange.top.fitsTier0 = false := rfl

theorem AbsRange.fitsTier0_sound {r : AbsRange} {v : Int}
    (hfit : r.fitsTier0 = true) (hmem : r.contains v) : inTier0 v := by
  cases r with
  | top => simp [AbsRange.fitsTier0] at hfit
  | bounded lo hi =>
    simp only [AbsRange.fitsTier0, Bool.and_eq_true, decide_eq_true_eq] at hfit
    simp only [AbsRange.contains] at hmem
    unfold inTier0
    omega

/-- Decidable partial order (`narrow ⊑ wide`) on `AbsRange`. -/
def AbsRange.subsumes : AbsRange → AbsRange → Bool
  | _, .top => true
  | .top, .bounded _ _ => false
  | .bounded lo1 hi1, .bounded lo2 hi2 => decide (lo2 ≤ lo1) && decide (hi1 ≤ hi2)

theorem AbsRange.subsumes_sound {r1 r2 : AbsRange} {v : Int}
    (hsub : r1.subsumes r2 = true) (hmem : r1.contains v) : r2.contains v := by
  cases r1 with
  | top =>
    cases r2 with
    | top => trivial
    | bounded lo2 hi2 => simp [AbsRange.subsumes] at hsub
  | bounded lo1 hi1 =>
    cases r2 with
    | top => trivial
    | bounded lo2 hi2 =>
      simp only [AbsRange.subsumes, Bool.and_eq_true, decide_eq_true_eq] at hsub
      simp only [AbsRange.contains] at hmem ⊢
      omega

def AbsRange.const (c : Int) : AbsRange := .bounded c c

def AbsRange.add : AbsRange → AbsRange → AbsRange
  | .bounded l1 h1, .bounded l2 h2 => .bounded (l1 + l2) (h1 + h2)
  | _, _ => .top

def AbsRange.sub : AbsRange → AbsRange → AbsRange
  | .bounded l1 h1, .bounded l2 h2 => .bounded (l1 - h2) (h1 - l2)
  | _, _ => .top

def AbsRange.neg : AbsRange → AbsRange
  | .bounded lo hi => .bounded (-hi) (-lo)
  | .top => .top

def AbsRange.abs : AbsRange → AbsRange
  | .bounded lo hi =>
    if 0 ≤ lo then .bounded lo hi
    else if hi ≤ 0 then .bounded (-hi) (-lo)
    else .bounded 0 (max (-lo) hi)
  | .top => .top

def AbsRange.minR : AbsRange → AbsRange → AbsRange
  | .bounded l1 h1, .bounded l2 h2 => .bounded (min l1 l2) (min h1 h2)
  | _, _ => .top

def AbsRange.maxR : AbsRange → AbsRange → AbsRange
  | .bounded l1 h1, .bounded l2 h2 => .bounded (max l1 l2) (max h1 h2)
  | _, _ => .top

def AbsRange.join : AbsRange → AbsRange → AbsRange
  | .bounded l1 h1, .bounded l2 h2 => .bounded (min l1 l2) (max h1 h2)
  | _, _ => .top

def AbsRange.mul : AbsRange → AbsRange → AbsRange
  | .bounded l1 h1, .bounded l2 h2 =>
    let p1 := l1 * l2
    let p2 := l1 * h2
    let p3 := h1 * l2
    let p4 := h1 * h2
    .bounded (min (min p1 p2) (min p3 p4)) (max (max p1 p2) (max p3 p4))
  | _, _ => .top

/-- Bitmask range narrowing: narrows ANY integer (even `.top`) into `[0, 2^bits - 1]`. -/
def AbsRange.bitMask (bits : Nat) : AbsRange :=
  .bounded 0 (((2 ^ bits : Nat) : Int) - 1)

/-- Loop induction variable range for `iv(k) = start + step * k`, `0 ≤ k < trips`. -/
def ivRange (start step : Int) (trips : Nat) : AbsRange :=
  match trips with
  | 0 => .bounded start start
  | n + 1 =>
    let last := start + step * Int.ofNat n
    .bounded (min start last) (max start last)

theorem AbsRange.const_sound (c : Int) : (AbsRange.const c).contains c := by
  simp [AbsRange.const, AbsRange.contains]

theorem AbsRange.add_sound {a b : AbsRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.add b).contains (x + y) := by
  cases a <;> cases b <;> simp only [AbsRange.add, AbsRange.contains] at * <;> try trivial
  omega

theorem AbsRange.sub_sound {a b : AbsRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.sub b).contains (x - y) := by
  cases a <;> cases b <;> simp only [AbsRange.sub, AbsRange.contains] at * <;> try trivial
  omega

theorem AbsRange.neg_sound {a : AbsRange} {x : Int}
    (hx : a.contains x) : a.neg.contains (-x) := by
  cases a <;> simp only [AbsRange.neg, AbsRange.contains] at * <;> try trivial
  omega

theorem AbsRange.abs_sound {a : AbsRange} {x : Int}
    (hx : a.contains x) : a.abs.contains (intAbs x) := by
  cases a with
  | top => trivial
  | bounded lo hi =>
    simp only [AbsRange.contains] at hx
    by_cases h1 : 0 ≤ lo
    · simp only [AbsRange.abs, h1, ite_true, AbsRange.contains, intAbs]
      split <;> omega
    · by_cases h2 : hi ≤ 0
      · simp only [AbsRange.abs, h1, h2, ite_false, ite_true, AbsRange.contains, intAbs]
        split <;> omega
      · simp only [AbsRange.abs, h1, h2, ite_false, AbsRange.contains, intAbs]
        split <;> omega

theorem AbsRange.minR_sound {a b : AbsRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.minR b).contains (min x y) := by
  cases a <;> cases b <;> simp only [AbsRange.minR, AbsRange.contains] at * <;> try trivial
  omega

theorem AbsRange.maxR_sound {a b : AbsRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.maxR b).contains (max x y) := by
  cases a <;> cases b <;> simp only [AbsRange.maxR, AbsRange.contains] at * <;> try trivial
  omega

theorem AbsRange.join_sound_left {a b : AbsRange} {x : Int}
    (hx : a.contains x) : (a.join b).contains x := by
  cases a <;> cases b <;> simp only [AbsRange.join, AbsRange.contains] at * <;> try trivial
  omega

theorem AbsRange.join_sound_right {a b : AbsRange} {y : Int}
    (hy : b.contains y) : (a.join b).contains y := by
  cases a <;> cases b <;> simp only [AbsRange.join, AbsRange.contains] at * <;> try trivial
  omega

private theorem mul_between_right {lo hi x c : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (lo * c) (hi * c) ≤ x * c ∧ x * c ≤ max (lo * c) (hi * c) := by
  by_cases hc : 0 ≤ c
  · have h1 := Int.mul_le_mul_of_nonneg_right hlo hc
    have h2 := Int.mul_le_mul_of_nonneg_right hhi hc
    omega
  · have hc' : c ≤ 0 := by omega
    have h1 := Int.mul_le_mul_of_nonpos_right hlo hc'
    have h2 := Int.mul_le_mul_of_nonpos_right hhi hc'
    omega

private theorem mul_between_left {c lo hi y : Int} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    min (c * lo) (c * hi) ≤ c * y ∧ c * y ≤ max (c * lo) (c * hi) := by
  have h := mul_between_right (c := c) hlo hhi
  rw [Int.mul_comm lo c, Int.mul_comm hi c, Int.mul_comm y c] at h
  exact h

theorem AbsRange.mul_sound {a b : AbsRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (a.mul b).contains (x * y) := by
  cases a <;> cases b <;> simp only [AbsRange.mul, AbsRange.contains] at * <;> try trivial
  rename_i l1 h1 l2 h2
  have hxy := mul_between_right hx.1 hx.2 (c := y)
  have hlo := mul_between_left hy.1 hy.2 (c := l1)
  have hhi := mul_between_left hy.1 hy.2 (c := h1)
  omega

theorem AbsRange.bitMask_sound (x : Int) (bits : Nat) :
    (AbsRange.bitMask bits).contains (maskBits x bits) := by
  simp only [AbsRange.bitMask, AbsRange.contains]
  exact maskBits_bounds x bits

theorem AbsRange.bitMask_fitsTier0_of_le_62 {bits : Nat} (h : bits ≤ 62) :
    (AbsRange.bitMask bits).fitsTier0 = true := by
  have hpow : 2 ^ bits ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hpos : 1 ≤ 2 ^ bits := Nat.pow_pos (by decide : 0 < 2)
  have h62 : 2 ^ 62 = 4611686018427387904 := by decide
  rw [h62] at hpow
  unfold AbsRange.bitMask AbsRange.fitsTier0 T0_MIN T0_MAX
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem AbsRange.bitMask_fitsTier0_false_of_ge_63 {bits : Nat} (h : 63 ≤ bits) :
    (AbsRange.bitMask bits).fitsTier0 = false := by
  have hpow : 2 ^ 63 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h63 : 2 ^ 63 = 9223372036854775808 := by decide
  rw [h63] at hpow
  unfold AbsRange.bitMask AbsRange.fitsTier0 T0_MIN T0_MAX
  have hfalse : decide (((2 ^ bits : Nat) : Int) - 1 ≤ 4611686018427387903) = false := by
    rw [decide_eq_false_iff_not]
    omega
  dsimp only
  rw [hfalse, Bool.and_false]

theorem ivRange_contains {start step : Int} {trips k : Nat} (hk : k < trips) :
    (ivRange start step trips).contains (start + step * Int.ofNat k) := by
  cases trips with
  | zero => omega
  | succ n =>
    simp only [ivRange, AbsRange.contains]
    have hkn : (Int.ofNat k) ≤ Int.ofNat n := Int.ofNat_le.mpr (by omega)
    have hk0 : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
    by_cases hs : 0 ≤ step
    · have h1 : step * 0 ≤ step * Int.ofNat k := Int.mul_le_mul_of_nonneg_left hk0 hs
      have h2 : step * Int.ofNat k ≤ step * Int.ofNat n := Int.mul_le_mul_of_nonneg_left hkn hs
      simp only [Int.mul_zero] at h1
      omega
    · have hs' : step ≤ 0 := by omega
      have h1 : step * Int.ofNat k ≤ step * 0 := Int.mul_le_mul_of_nonpos_left hs' hk0
      have h2 : step * Int.ofNat n ≤ step * Int.ofNat k := Int.mul_le_mul_of_nonpos_left hs' hkn
      simp only [Int.mul_zero] at h1
      omega

/-! ## Section 3: Concrete IR, Abstract Environment & Fail-Closed Selective Lowering -/

abbrev Reg := Nat

inductive UnOp where
  | neg
  | abs
  deriving DecidableEq, Repr

inductive BinOp where
  | add
  | sub
  | mul
  | min
  | max
  deriving DecidableEq, Repr

def evalUnOp : UnOp → Int → Int
  | .neg, x => -x
  | .abs, x => intAbs x

def evalBinOp : BinOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .min, x, y => min x y
  | .max, x, y => max x y

def absUnOp : UnOp → AbsRange → AbsRange
  | .neg, a => a.neg
  | .abs, a => a.abs

def absBinOp : BinOp → AbsRange → AbsRange → AbsRange
  | .add, a, b => a.add b
  | .sub, a, b => a.sub b
  | .mul, a, b => a.mul b
  | .min, a, b => a.minR b
  | .max, a, b => a.maxR b

theorem absUnOp_sound (op : UnOp) {a : AbsRange} {x : Int} (hx : a.contains x) :
    (absUnOp op a).contains (evalUnOp op x) := by
  cases op with
  | neg => exact AbsRange.neg_sound hx
  | abs => exact AbsRange.abs_sound hx

theorem absBinOp_sound (op : BinOp) {a b : AbsRange} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (absBinOp op a b).contains (evalBinOp op x y) := by
  cases op with
  | add => exact AbsRange.add_sound hx hy
  | sub => exact AbsRange.sub_sound hx hy
  | mul => exact AbsRange.mul_sound hx hy
  | min => exact AbsRange.minR_sound hx hy
  | max => exact AbsRange.maxR_sound hx hy

/-- Association-list abstract environment; unmapped registers default fail-closed to `.top`. -/
abbrev AbsEnv := List (Reg × AbsRange)

def lookupRange : AbsEnv → Reg → AbsRange
  | [], _ => .top
  | (r, rng) :: rest, q => if q == r then rng else lookupRange rest q

def updateRange (aenv : AbsEnv) (dst : Reg) (rng : AbsRange) : AbsEnv :=
  (dst, rng) :: aenv

theorem lookupRange_update_eq (aenv : AbsEnv) (dst : Reg) (rng : AbsRange) :
    lookupRange (updateRange aenv dst rng) dst = rng := by
  simp [updateRange, lookupRange]

theorem lookupRange_update_ne (aenv : AbsEnv) {dst r : Reg} (rng : AbsRange) (h : r ≠ dst) :
    lookupRange (updateRange aenv dst rng) r = lookupRange aenv r := by
  simp [updateRange, lookupRange, beq_iff_eq, h]

/-- Decidable environment subsumption (`env ⊑ inv`). -/
def AbsEnv.subsumes (env inv : AbsEnv) : Bool :=
  inv.all (fun p => (lookupRange env p.1).subsumes (lookupRange inv p.1))

/-- Semantic satisfaction: every register's integer value lies in its abstract range. -/
def EnvMatchesVal (aenv : AbsEnv) (vals : Reg → Int) : Prop :=
  ∀ r : Reg, (lookupRange aenv r).contains (vals r)

private theorem lookupRange_top_of_not_mem (inv : AbsEnv) (r : Reg)
    (h : ∀ p ∈ inv, p.1 ≠ r) : lookupRange inv r = .top := by
  induction inv with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd.1 ≠ r := h hd (List.mem_cons_self ..)
    have hbeq : (r == hd.1) = false := by
      simp [Ne.symm hne]
    simp only [lookupRange, hbeq]
    exact ih (fun p hp => h p (List.mem_cons_of_mem hd hp))

theorem AbsEnv.subsumes_sound {env inv : AbsEnv} {vals : Reg → Int}
    (hsub : env.subsumes inv = true) (hm : EnvMatchesVal env vals) :
    EnvMatchesVal inv vals := by
  intro r
  by_cases hex : ∃ p ∈ inv, p.1 = r
  · rcases hex with ⟨p, hp, hpr⟩
    simp only [AbsEnv.subsumes, List.all_eq_true] at hsub
    have hpSub := hsub p hp
    rw [hpr] at hpSub
    exact AbsRange.subsumes_sound hpSub (hm r)
  · have hnot : ∀ p ∈ inv, p.1 ≠ r := by
      intro p hp heq
      exact hex ⟨p, hp, heq⟩
    rw [lookupRange_top_of_not_mem inv r hnot]
    trivial

theorem envMatchesVal_empty (vals : Reg → Int) : EnvMatchesVal [] vals := by
  intro r
  trivial

/-- Straight-line Tier-0 IR instructions, including explicit `s1_int_dup` and `s1_int_drop`. -/
inductive FlatInstr where
  | constInt (dst : Reg) (c : Int)
  | dupInt   (dst src : Reg)
  | dropInt  (src : Reg)
  | unOp     (dst : Reg) (op : UnOp) (src : Reg)
  | binOp    (dst : Reg) (op : BinOp) (lhs rhs : Reg)
  | bitMask  (dst src : Reg) (bits : Nat)
  | selectGe (dst cL cR tSrc fSrc : Reg)
  deriving DecidableEq, Repr

/-- Top-level statements including counted induction loops with static loop invariants. -/
inductive Stmt where
  | flat        (ins : FlatInstr)
  | countedLoop (iv : Reg) (start step : Int) (trips : Nat) (inv : AbsEnv) (body : List FlatInstr)
  | ret         (src : Reg)
  deriving DecidableEq, Repr

abbrev Prog := List Stmt

/-- Codegen lowering mode chosen by the fail-closed Tier-0 range narrowing pass. -/
inductive OpMode where
  | rawI64
  | checkedBigInt
  deriving DecidableEq, Repr

structure LoweredFlatInstr where
  ins  : FlatInstr
  mode : OpMode
  deriving DecidableEq, Repr

inductive LoweredStmt where
  | flat        (li : LoweredFlatInstr)
  | countedLoop (iv : Reg) (start step : Int) (trips : Nat) (ivMode : OpMode)
                (body : List LoweredFlatInstr)
  | ret         (src : Reg)
  deriving DecidableEq, Repr

abbrev LoweredProg := List LoweredStmt

/-- Fail-closed abstract transfer + lowering mode selection for one flat instruction. -/
def lowerFlatInstr (aenv : AbsEnv) (ins : FlatInstr) : AbsEnv × LoweredFlatInstr :=
  match ins with
  | .constInt dst c =>
    let out := AbsRange.const c
    let mode := if out.fitsTier0 then .rawI64 else .checkedBigInt
    (updateRange aenv dst out, ⟨ins, mode⟩)
  | .dupInt dst src =>
    let rs := lookupRange aenv src
    let mode := if rs.fitsTier0 then .rawI64 else .checkedBigInt
    (updateRange aenv dst rs, ⟨ins, mode⟩)
  | .dropInt src =>
    let rs := lookupRange aenv src
    let mode := if rs.fitsTier0 then .rawI64 else .checkedBigInt
    (aenv, ⟨ins, mode⟩)
  | .unOp dst op src =>
    let rs := lookupRange aenv src
    let out := absUnOp op rs
    let mode := if rs.fitsTier0 && out.fitsTier0 then .rawI64 else .checkedBigInt
    (updateRange aenv dst out, ⟨ins, mode⟩)
  | .binOp dst op lhs rhs =>
    let rl := lookupRange aenv lhs
    let rr := lookupRange aenv rhs
    let out := absBinOp op rl rr
    let mode := if rl.fitsTier0 && rr.fitsTier0 && out.fitsTier0 then .rawI64 else .checkedBigInt
    (updateRange aenv dst out, ⟨ins, mode⟩)
  | .bitMask dst src bits =>
    let rs := lookupRange aenv src
    let out := AbsRange.bitMask bits
    let mode := if rs.fitsTier0 && out.fitsTier0 then .rawI64 else .checkedBigInt
    (updateRange aenv dst out, ⟨ins, mode⟩)
  | .selectGe dst cL cR tSrc fSrc =>
    let rcL := lookupRange aenv cL
    let rcR := lookupRange aenv cR
    let rt := lookupRange aenv tSrc
    let rf := lookupRange aenv fSrc
    let out := rt.join rf
    let mode :=
      if rcL.fitsTier0 && rcR.fitsTier0 && rt.fitsTier0 && rf.fitsTier0 && out.fitsTier0 then
        .rawI64
      else
        .checkedBigInt
    (updateRange aenv dst out, ⟨ins, mode⟩)

/-- Lower a flat instruction sequence sequentially while threading `AbsEnv`. -/
def lowerFlatList (aenv : AbsEnv) : List FlatInstr → AbsEnv × List LoweredFlatInstr
  | [] => (aenv, [])
  | ins :: rest =>
    let (aenv1, li) := lowerFlatInstr aenv ins
    let (aenv2, rest') := lowerFlatList aenv1 rest
    (aenv2, li :: rest')

/-- Lower a statement; counted loops verify entry and inductive preservation of `inv`
    and fail closed to `.checkedBigInt` + empty (`top`) post-state if verification fails. -/
def lowerStmt (aenv : AbsEnv) (st : Stmt) : AbsEnv × LoweredStmt :=
  match st with
  | .flat ins =>
    let (aenv', li) := lowerFlatInstr aenv ins
    (aenv', .flat li)
  | .countedLoop iv start step trips inv body =>
    let ivR := ivRange start step trips
    let loopEnv := updateRange inv iv ivR
    let (bodyOutEnv, loweredBody) := lowerFlatList loopEnv body
    if aenv.subsumes inv && bodyOutEnv.subsumes inv then
      let ivMode := if ivR.fitsTier0 then .rawI64 else .checkedBigInt
      (inv, .countedLoop iv start step trips ivMode loweredBody)
    else
      ([], .countedLoop iv start step trips .checkedBigInt
            (body.map (fun ins => ⟨ins, .checkedBigInt⟩)))
  | .ret src =>
    (aenv, .ret src)

/-- Lower an entire program under initial abstract environment `aenv`. -/
def lowerProg (aenv : AbsEnv) : Prog → LoweredProg
  | [] => []
  | st :: rest =>
    let (aenv', lst) := lowerStmt aenv st
    lst :: lowerProg aenv' rest

/-- True iff every instruction and loop induction update in `lp` narrowed to `.rawI64`. -/
def allRawI64Flat (lis : List LoweredFlatInstr) : Bool :=
  lis.all (fun li => li.mode == .rawI64)

def allRawI64Stmt : LoweredStmt → Bool
  | .flat li => li.mode == .rawI64
  | .countedLoop _ _ _ _ ivMode body => (ivMode == .rawI64) && allRawI64Flat body
  | .ret _ => true

def allRawI64Prog (lp : LoweredProg) : Bool :=
  lp.all allRawI64Stmt

/-! ## Section 4: Dual-World Operational Semantics (BigInt + RC vs. Lowered Raw `i64`) -/

/-- Runtime representation of a Tier-0 `int`: inline small int or heap-allocated BigInt. -/
inductive BigVal where
  | inlineSmall (v : Int)
  | heapBig     (v : Int)
  deriving DecidableEq, Repr

def BigVal.val : BigVal → Int
  | .inlineSmall v => v
  | .heapBig v     => v

def BigVal.box (v : Int) : BigVal :=
  if inTier0Bool v then .inlineSmall v else .heapBig v

theorem BigVal.box_val (v : Int) : (BigVal.box v).val = v := by
  unfold BigVal.box
  split <;> rfl

/-- Observable runtime cost counters for checked BigInt ops and `s1_int_dup`/`s1_int_drop`. -/
structure ExecMetrics where
  checkedOps  : Nat
  rcDups      : Nat
  rcDrops     : Nat
  heapAllocs  : Nat
  rawI64Ops   : Nat
  elidedRcOps : Nat
  deriving DecidableEq, Repr

def ExecMetrics.zero : ExecMetrics := ⟨0, 0, 0, 0, 0, 0⟩

def ZeroBigIntRcOverhead (m : ExecMetrics) : Prop :=
  m.checkedOps = 0 ∧ m.rcDups = 0 ∧ m.rcDrops = 0 ∧ m.heapAllocs = 0

theorem zeroBigIntRcOverhead_zero : ZeroBigIntRcOverhead ExecMetrics.zero := by
  simp [ZeroBigIntRcOverhead, ExecMetrics.zero]

structure ExecState where
  regs    : Reg → BigVal
  metrics : ExecMetrics

structure ExecOut where
  result  : Option Int
  metrics : ExecMetrics
  deriving DecidableEq, Repr

def regSet (regs : Reg → BigVal) (dst : Reg) (v : BigVal) : Reg → BigVal :=
  fun r => if r == dst then v else regs r

theorem regSet_eq (regs : Reg → BigVal) (dst : Reg) (v : BigVal) :
    regSet regs dst v dst = v := by
  simp [regSet]

theorem regSet_ne (regs : Reg → BigVal) {dst r : Reg} (v : BigVal) (h : r ≠ dst) :
    regSet regs dst v r = regs r := by
  simp [regSet, beq_iff_eq, h]

/-- Reference checked BigInt + `s1_int_dup`/`s1_int_drop` semantics for one flat instruction. -/
def stepBigIntFlat (st : ExecState) (ins : FlatInstr) : ExecState :=
  let m := st.metrics
  match ins with
  | .constInt dst c =>
    let allocs := if inTier0Bool c then 0 else 1
    { regs := regSet st.regs dst (BigVal.box c)
    , metrics := { m with checkedOps := m.checkedOps + 1, heapAllocs := m.heapAllocs + allocs } }
  | .dupInt dst src =>
    { regs := regSet st.regs dst (st.regs src)
    , metrics := { m with rcDups := m.rcDups + 1 } }
  | .dropInt _ =>
    { regs := st.regs
    , metrics := { m with rcDrops := m.rcDrops + 1 } }
  | .unOp dst op src =>
    let res := evalUnOp op (st.regs src).val
    let allocs := if inTier0Bool res then 0 else 1
    { regs := regSet st.regs dst (BigVal.box res)
    , metrics := { m with checkedOps := m.checkedOps + 1, heapAllocs := m.heapAllocs + allocs } }
  | .binOp dst op lhs rhs =>
    let res := evalBinOp op (st.regs lhs).val (st.regs rhs).val
    let allocs := if inTier0Bool res then 0 else 1
    { regs := regSet st.regs dst (BigVal.box res)
    , metrics := { m with checkedOps := m.checkedOps + 1, heapAllocs := m.heapAllocs + allocs } }
  | .bitMask dst src bits =>
    let res := maskBits (st.regs src).val bits
    let allocs := if inTier0Bool res then 0 else 1
    { regs := regSet st.regs dst (BigVal.box res)
    , metrics := { m with checkedOps := m.checkedOps + 1, heapAllocs := m.heapAllocs + allocs } }
  | .selectGe dst cL cR tSrc fSrc =>
    let chosen := if (st.regs cR).val ≤ (st.regs cL).val then st.regs tSrc else st.regs fSrc
    { regs := regSet st.regs dst chosen
    , metrics := { m with checkedOps := m.checkedOps + 1 } }

def execBigIntFlatList (st : ExecState) : List FlatInstr → ExecState
  | [] => st
  | ins :: rest => execBigIntFlatList (stepBigIntFlat st ins) rest

def execBigIntLoopIter (iv : Reg) (start step : Int) (body : List FlatInstr) :
    Nat → Nat → ExecState → ExecState
  | _, 0, st => st
  | k, rem + 1, st =>
    let ivVal := start + step * Int.ofNat k
    let allocs := if inTier0Bool ivVal then 0 else 1
    let st1 : ExecState :=
      { regs := regSet st.regs iv (BigVal.box ivVal)
      , metrics := { st.metrics with
          checkedOps := st.metrics.checkedOps + 1
          heapAllocs := st.metrics.heapAllocs + allocs } }
    let st2 := execBigIntFlatList st1 body
    execBigIntLoopIter iv start step body (k + 1) rem st2

def execBigIntProg (st : ExecState) : Prog → ExecOut
  | [] => ⟨none, st.metrics⟩
  | stmt :: rest =>
    match stmt with
    | .flat ins => execBigIntProg (stepBigIntFlat st ins) rest
    | .countedLoop iv start step trips _ body =>
      let st' := execBigIntLoopIter iv start step body 0 trips st
      execBigIntProg st' rest
    | .ret src => ⟨some (st.regs src).val, st.metrics⟩

def initExecState (env : Reg → Int) : ExecState :=
  { regs := fun r => BigVal.box (env r), metrics := ExecMetrics.zero }

def execBigInt (env : Reg → Int) (p : Prog) : ExecOut :=
  execBigIntProg (initExecState env) p

/-- Lowered Tier-0 machine: executes `.rawI64` instructions with native two's-complement
    `wrapI64` and zero RC ops (`s1_int_dup`/`s1_int_drop` elided), and falls back to
    `stepBigIntFlat` on `.checkedBigInt`. -/
def stepLoweredFlat (st : ExecState) (li : LoweredFlatInstr) : ExecState :=
  match li.mode with
  | .checkedBigInt => stepBigIntFlat st li.ins
  | .rawI64 =>
    let m := st.metrics
    match li.ins with
    | .constInt dst c =>
      { regs := regSet st.regs dst (.inlineSmall (wrapI64 c))
      , metrics := { m with rawI64Ops := m.rawI64Ops + 1 } }
    | .dupInt dst src =>
      { regs := regSet st.regs dst (st.regs src)
      , metrics := { m with elidedRcOps := m.elidedRcOps + 1 } }
    | .dropInt _ =>
      { regs := st.regs
      , metrics := { m with elidedRcOps := m.elidedRcOps + 1 } }
    | .unOp dst op src =>
      let res := wrapI64 (evalUnOp op (st.regs src).val)
      { regs := regSet st.regs dst (.inlineSmall res)
      , metrics := { m with rawI64Ops := m.rawI64Ops + 1 } }
    | .binOp dst op lhs rhs =>
      let res := wrapI64 (evalBinOp op (st.regs lhs).val (st.regs rhs).val)
      { regs := regSet st.regs dst (.inlineSmall res)
      , metrics := { m with rawI64Ops := m.rawI64Ops + 1 } }
    | .bitMask dst src bits =>
      let res := wrapI64 (maskBits (st.regs src).val bits)
      { regs := regSet st.regs dst (.inlineSmall res)
      , metrics := { m with rawI64Ops := m.rawI64Ops + 1 } }
    | .selectGe dst cL cR tSrc fSrc =>
      let chosen := if (st.regs cR).val ≤ (st.regs cL).val then st.regs tSrc else st.regs fSrc
      { regs := regSet st.regs dst chosen
      , metrics := { m with rawI64Ops := m.rawI64Ops + 1 } }

def execLoweredFlatList (st : ExecState) : List LoweredFlatInstr → ExecState
  | [] => st
  | li :: rest => execLoweredFlatList (stepLoweredFlat st li) rest

def execLoweredLoopIter (iv : Reg) (start step : Int) (ivMode : OpMode)
    (body : List LoweredFlatInstr) : Nat → Nat → ExecState → ExecState
  | _, 0, st => st
  | k, rem + 1, st =>
    let ivVal := start + step * Int.ofNat k
    let st1 : ExecState :=
      match ivMode with
      | .rawI64 =>
        { regs := regSet st.regs iv (.inlineSmall (wrapI64 ivVal))
        , metrics := { st.metrics with rawI64Ops := st.metrics.rawI64Ops + 1 } }
      | .checkedBigInt =>
        let allocs := if inTier0Bool ivVal then 0 else 1
        { regs := regSet st.regs iv (BigVal.box ivVal)
        , metrics := { st.metrics with
            checkedOps := st.metrics.checkedOps + 1
            heapAllocs := st.metrics.heapAllocs + allocs } }
    let st2 := execLoweredFlatList st1 body
    execLoweredLoopIter iv start step ivMode body (k + 1) rem st2

def execLoweredProg (st : ExecState) : LoweredProg → ExecOut
  | [] => ⟨none, st.metrics⟩
  | lst :: rest =>
    match lst with
    | .flat li => execLoweredProg (stepLoweredFlat st li) rest
    | .countedLoop iv start step trips ivMode body =>
      let st' := execLoweredLoopIter iv start step ivMode body 0 trips st
      execLoweredProg st' rest
    | .ret src => ⟨some (st.regs src).val, st.metrics⟩

def execLowered (env : Reg → Int) (lp : LoweredProg) : ExecOut :=
  execLoweredProg (initExecState env) lp

/-- Unsafe unchecked raw-`i64` lowering (forces `.rawI64` everywhere without range guards)
    used exclusively in negative-control counterexamples to demonstrate overflow divergence. -/
def unsafeForceRawProg : Prog → LoweredProg
  | [] => []
  | .flat ins :: rest => .flat ⟨ins, .rawI64⟩ :: unsafeForceRawProg rest
  | .countedLoop iv start step trips _ body :: rest =>
    .countedLoop iv start step trips .rawI64 (body.map (fun ins => ⟨ins, .rawI64⟩)) ::
      unsafeForceRawProg rest
  | .ret src :: rest => .ret src :: unsafeForceRawProg rest

def execUnsafeRawI64 (env : Reg → Int) (p : Prog) : ExecOut :=
  execLoweredProg { regs := fun r => .inlineSmall (wrapI64 (env r)), metrics := ExecMetrics.zero }
                  (unsafeForceRawProg p)

/-! ## Section 5: Soundness, Fail-Closedness & Zero-RC/Zero-BigInt-Check Theorems -/

/-- Value-equivalence between two concrete register files. -/
def RegsValEq (r1 r2 : Reg → BigVal) : Prop :=
  ∀ r : Reg, (r1 r).val = (r2 r).val

/-- Abstract environment agreement with a concrete `BigVal` register file. -/
def EnvMatches (aenv : AbsEnv) (regs : Reg → BigVal) : Prop :=
  EnvMatchesVal aenv (fun r => (regs r).val)

theorem envMatches_init {aenv : AbsEnv} {env : Reg → Int} (hm : EnvMatchesVal aenv env) :
    EnvMatches aenv (initExecState env).regs := by
  intro r
  simp only [initExecState, BigVal.box_val]
  exact hm r

theorem regsValEq_refl (regs : Reg → BigVal) : RegsValEq regs regs := fun _ => rfl

/-- Fail-closed theorems: unbounded (`.top`) operands NEVER narrow to `.rawI64`. -/
theorem failClosed_unbounded_binOp_lhs (aenv : AbsEnv) (dst : Reg) (op : BinOp) (lhs rhs : Reg)
    (h : lookupRange aenv lhs = .top) :
    (lowerFlatInstr aenv (.binOp dst op lhs rhs)).2.mode = .checkedBigInt := by
  simp [lowerFlatInstr, h, AbsRange.fitsTier0]

theorem failClosed_unbounded_binOp_rhs (aenv : AbsEnv) (dst : Reg) (op : BinOp) (lhs rhs : Reg)
    (h : lookupRange aenv rhs = .top) :
    (lowerFlatInstr aenv (.binOp dst op lhs rhs)).2.mode = .checkedBigInt := by
  simp [lowerFlatInstr, h, AbsRange.fitsTier0]

theorem failClosed_unbounded_unOp (aenv : AbsEnv) (dst : Reg) (op : UnOp) (src : Reg)
    (h : lookupRange aenv src = .top) :
    (lowerFlatInstr aenv (.unOp dst op src)).2.mode = .checkedBigInt := by
  simp [lowerFlatInstr, h, AbsRange.fitsTier0]

theorem failClosed_unbounded_dupInt (aenv : AbsEnv) (dst src : Reg)
    (h : lookupRange aenv src = .top) :
    (lowerFlatInstr aenv (.dupInt dst src)).2.mode = .checkedBigInt := by
  simp [lowerFlatInstr, h, AbsRange.fitsTier0]

theorem failClosed_unbounded_dropInt (aenv : AbsEnv) (src : Reg)
    (h : lookupRange aenv src = .top) :
    (lowerFlatInstr aenv (.dropInt src)).2.mode = .checkedBigInt := by
  simp [lowerFlatInstr, h, AbsRange.fitsTier0]

theorem failClosed_unbounded_bitMask (aenv : AbsEnv) (dst src : Reg) (bits : Nat)
    (h : lookupRange aenv src = .top) :
    (lowerFlatInstr aenv (.bitMask dst src bits)).2.mode = .checkedBigInt ∧
    lookupRange (lowerFlatInstr aenv (.bitMask dst src bits)).1 dst = AbsRange.bitMask bits := by
  simp [lowerFlatInstr, h, AbsRange.fitsTier0, lookupRange_update_eq]

private theorem envMatches_update {aenv : AbsEnv} {regs : Reg → BigVal}
    {dst : Reg} {rng : AbsRange} {v : BigVal}
    (hm : EnvMatches aenv regs) (hv : rng.contains v.val) :
    EnvMatches (updateRange aenv dst rng) (regSet regs dst v) := by
  unfold EnvMatches EnvMatchesVal
  intro r
  dsimp only
  by_cases hr : r = dst
  · subst hr
    rw [lookupRange_update_eq, regSet_eq]
    exact hv
  · rw [lookupRange_update_ne aenv rng hr, regSet_ne regs v hr]
    exact hm r

private theorem regsValEq_update {r1 r2 : Reg → BigVal} {dst : Reg} {v1 v2 : BigVal}
    (heq : RegsValEq r1 r2) (hv : v1.val = v2.val) :
    RegsValEq (regSet r1 dst v1) (regSet r2 dst v2) := by
  intro r
  by_cases hr : r = dst
  · subst hr
    rw [regSet_eq, regSet_eq]
    exact hv
  · rw [regSet_ne r1 v1 hr, regSet_ne r2 v2 hr]
    exact heq r

/-- Single-instruction abstract soundness + exact bisimulation for `lowerFlatInstr`. -/
theorem lowerFlatInstr_sound_and_equiv {aenv : AbsEnv} {stB stL : ExecState} (ins : FlatInstr)
    (hm : EnvMatches aenv stB.regs) (heq : RegsValEq stB.regs stL.regs) :
    let (aenv', li) := lowerFlatInstr aenv ins
    EnvMatches aenv' (stepBigIntFlat stB ins).regs ∧
    RegsValEq (stepBigIntFlat stB ins).regs (stepLoweredFlat stL li).regs := by
  cases ins with
  | constInt dst c =>
    dsimp only [lowerFlatInstr]
    have hmem : (AbsRange.const c).contains (BigVal.box c).val := by
      rw [BigVal.box_val]; exact AbsRange.const_sound c
    refine ⟨envMatches_update hm hmem, ?_⟩
    by_cases hfit : (AbsRange.const c).fitsTier0 = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      have hT0 : inTier0 c := AbsRange.fitsTier0_sound hfit (AbsRange.const_sound c)
      apply regsValEq_update heq
      rw [BigVal.box_val]
      exact (wrapI64_eq_self_of_inTier0 hT0).symm
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      exact regsValEq_update heq rfl
  | dupInt dst src =>
    dsimp only [lowerFlatInstr]
    refine ⟨envMatches_update hm (hm src), ?_⟩
    by_cases hfit : (lookupRange aenv src).fitsTier0 = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      exact regsValEq_update heq (heq src)
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      exact regsValEq_update heq (heq src)
  | dropInt src =>
    dsimp only [lowerFlatInstr]
    refine ⟨hm, ?_⟩
    by_cases hfit : (lookupRange aenv src).fitsTier0 = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      exact heq
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      exact heq
  | unOp dst op src =>
    dsimp only [lowerFlatInstr]
    have hres : (absUnOp op (lookupRange aenv src)).contains
        (evalUnOp op (stB.regs src).val) := absUnOp_sound op (hm src)
    have hbox : (absUnOp op (lookupRange aenv src)).contains
        (BigVal.box (evalUnOp op (stB.regs src).val)).val := by
      rw [BigVal.box_val]; exact hres
    refine ⟨envMatches_update hm hbox, ?_⟩
    by_cases hfit : ((lookupRange aenv src).fitsTier0 &&
        (absUnOp op (lookupRange aenv src)).fitsTier0) = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      have hOutFit : (absUnOp op (lookupRange aenv src)).fitsTier0 = true := by
        simp only [Bool.and_eq_true] at hfit; exact hfit.2
      have hT0 : inTier0 (evalUnOp op (stB.regs src).val) :=
        AbsRange.fitsTier0_sound hOutFit hres
      apply regsValEq_update heq
      rw [BigVal.box_val, ← heq src]
      exact (wrapI64_eq_self_of_inTier0 hT0).symm
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      apply regsValEq_update heq
      rw [BigVal.box_val, BigVal.box_val, heq src]
  | binOp dst op lhs rhs =>
    dsimp only [lowerFlatInstr]
    have hres : (absBinOp op (lookupRange aenv lhs) (lookupRange aenv rhs)).contains
        (evalBinOp op (stB.regs lhs).val (stB.regs rhs).val) :=
      absBinOp_sound op (hm lhs) (hm rhs)
    have hbox : (absBinOp op (lookupRange aenv lhs) (lookupRange aenv rhs)).contains
        (BigVal.box (evalBinOp op (stB.regs lhs).val (stB.regs rhs).val)).val := by
      rw [BigVal.box_val]; exact hres
    refine ⟨envMatches_update hm hbox, ?_⟩
    by_cases hfit : ((lookupRange aenv lhs).fitsTier0 && (lookupRange aenv rhs).fitsTier0 &&
        (absBinOp op (lookupRange aenv lhs) (lookupRange aenv rhs)).fitsTier0) = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      have hOutFit : (absBinOp op (lookupRange aenv lhs) (lookupRange aenv rhs)).fitsTier0 = true := by
        simp only [Bool.and_eq_true] at hfit; exact hfit.2
      have hT0 : inTier0 (evalBinOp op (stB.regs lhs).val (stB.regs rhs).val) :=
        AbsRange.fitsTier0_sound hOutFit hres
      apply regsValEq_update heq
      rw [BigVal.box_val, ← heq lhs, ← heq rhs]
      exact (wrapI64_eq_self_of_inTier0 hT0).symm
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      apply regsValEq_update heq
      rw [BigVal.box_val, BigVal.box_val, heq lhs, heq rhs]
  | bitMask dst src bits =>
    dsimp only [lowerFlatInstr]
    have hres : (AbsRange.bitMask bits).contains (maskBits (stB.regs src).val bits) :=
      AbsRange.bitMask_sound (stB.regs src).val bits
    have hbox : (AbsRange.bitMask bits).contains
        (BigVal.box (maskBits (stB.regs src).val bits)).val := by
      rw [BigVal.box_val]; exact hres
    refine ⟨envMatches_update hm hbox, ?_⟩
    by_cases hfit : ((lookupRange aenv src).fitsTier0 && (AbsRange.bitMask bits).fitsTier0) = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      have hOutFit : (AbsRange.bitMask bits).fitsTier0 = true := by
        simp only [Bool.and_eq_true] at hfit; exact hfit.2
      have hT0 : inTier0 (maskBits (stB.regs src).val bits) :=
        AbsRange.fitsTier0_sound hOutFit hres
      apply regsValEq_update heq
      rw [BigVal.box_val, ← heq src]
      exact (wrapI64_eq_self_of_inTier0 hT0).symm
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      apply regsValEq_update heq
      rw [BigVal.box_val, BigVal.box_val, heq src]
  | selectGe dst cL cR tSrc fSrc =>
    dsimp only [lowerFlatInstr]
    have hmem : ((lookupRange aenv tSrc).join (lookupRange aenv fSrc)).contains
        (if (stB.regs cR).val ≤ (stB.regs cL).val then stB.regs tSrc else stB.regs fSrc).val := by
      split
      · exact AbsRange.join_sound_left (hm tSrc)
      · exact AbsRange.join_sound_right (hm fSrc)
    refine ⟨envMatches_update hm hmem, ?_⟩
    have hch : (if (stB.regs cR).val ≤ (stB.regs cL).val then stB.regs tSrc else stB.regs fSrc).val =
               (if (stL.regs cR).val ≤ (stL.regs cL).val then stL.regs tSrc else stL.regs fSrc).val := by
      rw [heq cR, heq cL]
      split
      · exact heq tSrc
      · exact heq fSrc
    by_cases hfit : ((lookupRange aenv cL).fitsTier0 && (lookupRange aenv cR).fitsTier0 &&
        (lookupRange aenv tSrc).fitsTier0 && (lookupRange aenv fSrc).fitsTier0 &&
        ((lookupRange aenv tSrc).join (lookupRange aenv fSrc)).fitsTier0) = true
    · simp only [hfit, ite_true, stepBigIntFlat, stepLoweredFlat]
      exact regsValEq_update heq hch
    · simp only [hfit, stepBigIntFlat, stepLoweredFlat]
      exact regsValEq_update heq hch

/-- Multi-instruction soundness + bisimulation for flat instruction lists. -/
theorem lowerFlatList_sound_and_equiv (body : List FlatInstr) :
    ∀ {aenv : AbsEnv} {stB stL : ExecState},
    EnvMatches aenv stB.regs →
    RegsValEq stB.regs stL.regs →
    EnvMatches (lowerFlatList aenv body).1 (execBigIntFlatList stB body).regs ∧
    RegsValEq (execBigIntFlatList stB body).regs
              (execLoweredFlatList stL (lowerFlatList aenv body).2).regs := by
  induction body with
  | nil =>
    intro aenv stB stL hm heq
    exact ⟨hm, heq⟩
  | cons ins rest ih =>
    intro aenv stB stL hm heq
    have h1 := lowerFlatInstr_sound_and_equiv ins hm heq
    simp only [lowerFlatList, execBigIntFlatList, execLoweredFlatList]
    exact ih h1.1 h1.2

/-- Fallback checked-BigInt flat list execution preserves value equivalence. -/
private theorem execLoweredFlatList_checked_equiv (body : List FlatInstr) :
    ∀ {stB stL : ExecState},
    RegsValEq stB.regs stL.regs →
    RegsValEq (execBigIntFlatList stB body).regs
              (execLoweredFlatList stL (body.map (fun ins => ⟨ins, .checkedBigInt⟩))).regs := by
  induction body with
  | nil =>
    intro stB stL heq
    exact heq
  | cons ins rest ih =>
    intro stB stL heq
    simp only [List.map_cons, execBigIntFlatList, execLoweredFlatList, stepLoweredFlat]
    have hstep : RegsValEq (stepBigIntFlat stB ins).regs (stepBigIntFlat stL ins).regs := by
      cases ins with
      | constInt dst c =>
        simp only [stepBigIntFlat]; exact regsValEq_update heq rfl
      | dupInt dst src =>
        simp only [stepBigIntFlat]; exact regsValEq_update heq (heq src)
      | dropInt src =>
        simp only [stepBigIntFlat]; exact heq
      | unOp dst op src =>
        simp only [stepBigIntFlat]
        apply regsValEq_update heq
        rw [BigVal.box_val, BigVal.box_val, heq src]
      | binOp dst op lhs rhs =>
        simp only [stepBigIntFlat]
        apply regsValEq_update heq
        rw [BigVal.box_val, BigVal.box_val, heq lhs, heq rhs]
      | bitMask dst src bits =>
        simp only [stepBigIntFlat]
        apply regsValEq_update heq
        rw [BigVal.box_val, BigVal.box_val, heq src]
      | selectGe dst cL cR tSrc fSrc =>
        simp only [stepBigIntFlat]
        apply regsValEq_update heq
        rw [heq cR, heq cL]
        split
        · exact heq tSrc
        · exact heq fSrc
    exact ih hstep

/-- Induction lemma for a verified counted loop: preserves `inv` and value-equivalence. -/
private theorem execLoweredLoopIter_verified_equiv
    (iv : Reg) (start step : Int) (trips : Nat) (inv : AbsEnv) (body : List FlatInstr)
    (hpres : (lowerFlatList (updateRange inv iv (ivRange start step trips)) body).1.subsumes inv = true) :
    ∀ (rem k : Nat) (stB stL : ExecState),
    k + rem = trips →
    EnvMatches inv stB.regs →
    RegsValEq stB.regs stL.regs →
    let ivMode := if (ivRange start step trips).fitsTier0 then .rawI64 else .checkedBigInt
    let lbody := (lowerFlatList (updateRange inv iv (ivRange start step trips)) body).2
    EnvMatches inv (execBigIntLoopIter iv start step body k rem stB).regs ∧
    RegsValEq (execBigIntLoopIter iv start step body k rem stB).regs
              (execLoweredLoopIter iv start step ivMode lbody k rem stL).regs := by
  intro rem
  induction rem with
  | zero =>
    intro k stB stL _ hm heq
    exact ⟨hm, heq⟩
  | succ rem' ih =>
    intro k stB stL hsum hm heq
    have hk : k < trips := by omega
    let ivVal := start + step * Int.ofNat k
    have hivMem : (ivRange start step trips).contains ivVal := ivRange_contains hk
    have hivBox : (ivRange start step trips).contains (BigVal.box ivVal).val := by
      rw [BigVal.box_val]; exact hivMem
    let stB1 : ExecState :=
      { regs := regSet stB.regs iv (BigVal.box ivVal)
      , metrics := { stB.metrics with
          checkedOps := stB.metrics.checkedOps + 1
          heapAllocs := stB.metrics.heapAllocs + if inTier0Bool ivVal then 0 else 1 } }
    let ivMode := if (ivRange start step trips).fitsTier0 then OpMode.rawI64 else .checkedBigInt
    let stL1 : ExecState :=
      match ivMode with
      | .rawI64 =>
        { regs := regSet stL.regs iv (.inlineSmall (wrapI64 ivVal))
        , metrics := { stL.metrics with rawI64Ops := stL.metrics.rawI64Ops + 1 } }
      | .checkedBigInt =>
        { regs := regSet stL.regs iv (BigVal.box ivVal)
        , metrics := { stL.metrics with
            checkedOps := stL.metrics.checkedOps + 1
            heapAllocs := stL.metrics.heapAllocs + if inTier0Bool ivVal then 0 else 1 } }
    have hm1 : EnvMatches (updateRange inv iv (ivRange start step trips)) stB1.regs :=
      envMatches_update hm hivBox
    have heq1 : RegsValEq stB1.regs stL1.regs := by
      dsimp only [stB1, stL1, ivMode]
      by_cases hfit : (ivRange start step trips).fitsTier0 = true
      · simp only [hfit, ite_true]
        have hT0 : inTier0 ivVal := AbsRange.fitsTier0_sound hfit hivMem
        apply regsValEq_update heq
        rw [BigVal.box_val]
        exact (wrapI64_eq_self_of_inTier0 hT0).symm
      · simp only [hfit]
        exact regsValEq_update heq rfl
    have hbody := lowerFlatList_sound_and_equiv body hm1 heq1
    have hm2 : EnvMatches inv (execBigIntFlatList stB1 body).regs :=
      AbsEnv.subsumes_sound hpres hbody.1
    simp only [execBigIntLoopIter, execLoweredLoopIter]
    exact ih (k + 1) (execBigIntFlatList stB1 body)
      (execLoweredFlatList stL1 (lowerFlatList (updateRange inv iv (ivRange start step trips)) body).2)
      (by omega) hm2 hbody.2

/-- Induction lemma for a fail-closed (unverified) counted loop: exact value equivalence. -/
private theorem execLoweredLoopIter_fallback_equiv
    (iv : Reg) (start step : Int) (body : List FlatInstr) :
    ∀ (rem k : Nat) (stB stL : ExecState),
    RegsValEq stB.regs stL.regs →
    RegsValEq (execBigIntLoopIter iv start step body k rem stB).regs
              (execLoweredLoopIter iv start step .checkedBigInt
                (body.map (fun ins => ⟨ins, .checkedBigInt⟩)) k rem stL).regs := by
  intro rem
  induction rem with
  | zero =>
    intro k stB stL heq
    exact heq
  | succ rem' ih =>
    intro k stB stL heq
    let ivVal := start + step * Int.ofNat k
    let stB1 : ExecState :=
      { regs := regSet stB.regs iv (BigVal.box ivVal)
      , metrics := { stB.metrics with
          checkedOps := stB.metrics.checkedOps + 1
          heapAllocs := stB.metrics.heapAllocs + if inTier0Bool ivVal then 0 else 1 } }
    let stL1 : ExecState :=
      { regs := regSet stL.regs iv (BigVal.box ivVal)
      , metrics := { stL.metrics with
          checkedOps := stL.metrics.checkedOps + 1
          heapAllocs := stL.metrics.heapAllocs + if inTier0Bool ivVal then 0 else 1 } }
    have heq1 : RegsValEq stB1.regs stL1.regs := regsValEq_update heq rfl
    have heq2 := execLoweredFlatList_checked_equiv body heq1
    simp only [execBigIntLoopIter, execLoweredLoopIter]
    exact ih (k + 1) (execBigIntFlatList stB1 body)
      (execLoweredFlatList stL1 (body.map (fun ins => ⟨ins, .checkedBigInt⟩))) heq2

/-- Whole-program exactness: `lowerProg` preserves return values on ALL programs
    (both bounded Tier-0 and unbounded/fail-closed mixed programs). -/
theorem lowerProg_exact_equiv_aux (p : Prog) :
    ∀ {aenv : AbsEnv} {stB stL : ExecState},
    EnvMatches aenv stB.regs →
    RegsValEq stB.regs stL.regs →
    (execLoweredProg stL (lowerProg aenv p)).result = (execBigIntProg stB p).result := by
  induction p with
  | nil =>
    intro aenv stB stL _ _
    rfl
  | cons st rest ih =>
    intro aenv stB stL hm heq
    cases st with
    | flat ins =>
      simp only [lowerProg, lowerStmt, execLoweredProg, execBigIntProg]
      have h1 := lowerFlatInstr_sound_and_equiv ins hm heq
      exact ih h1.1 h1.2
    | countedLoop iv start step trips inv body =>
      simp only [lowerProg, lowerStmt]
      by_cases hok : (aenv.subsumes inv &&
          (lowerFlatList (updateRange inv iv (ivRange start step trips)) body).1.subsumes inv) = true
      · simp only [hok, ite_true, execLoweredProg, execBigIntProg]
        simp only [Bool.and_eq_true] at hok
        have hEntry : EnvMatches inv stB.regs := AbsEnv.subsumes_sound hok.1 hm
        have hLoop := execLoweredLoopIter_verified_equiv iv start step trips inv body hok.2
          trips 0 stB stL (by omega) hEntry heq
        exact ih hLoop.1 hLoop.2
      · simp only [hok, execLoweredProg, execBigIntProg]
        have hLoop := execLoweredLoopIter_fallback_equiv iv start step body trips 0 stB stL heq
        exact ih (envMatchesVal_empty _) hLoop
    | ret src =>
      simp only [lowerProg, lowerStmt, execLoweredProg, execBigIntProg]
      rw [heq src]

/-- Top-level whole-program semantic equivalence theorem. -/
theorem lowerProg_exact_equiv {aenv : AbsEnv} {env : Reg → Int} (p : Prog)
    (hm : EnvMatchesVal aenv env) :
    (execLowered env (lowerProg aenv p)).result = (execBigInt env p).result :=
  lowerProg_exact_equiv_aux p (envMatches_init hm) (regsValEq_refl _)

/-! ### Zero BigInt Checks & Zero `s1_int_dup`/`s1_int_drop` Overhead Theorems -/

private theorem stepLoweredFlat_zero_overhead {st : ExecState} {li : LoweredFlatInstr}
    (hz : ZeroBigIntRcOverhead st.metrics) (hraw : li.mode = .rawI64) :
    ZeroBigIntRcOverhead (stepLoweredFlat st li).metrics := by
  unfold ZeroBigIntRcOverhead at *
  unfold stepLoweredFlat
  rw [hraw]
  cases li.ins <;> simpa using hz

private theorem execLoweredFlatList_zero_overhead (lis : List LoweredFlatInstr) :
    ∀ {st : ExecState},
    ZeroBigIntRcOverhead st.metrics →
    allRawI64Flat lis = true →
    ZeroBigIntRcOverhead (execLoweredFlatList st lis).metrics := by
  induction lis with
  | nil =>
    intro st hz _
    exact hz
  | cons li rest ih =>
    intro st hz hall
    simp only [allRawI64Flat, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    exact ih (stepLoweredFlat_zero_overhead hz hall.1) hall.2

private theorem execLoweredLoopIter_zero_overhead
    (iv : Reg) (start step : Int) (body : List LoweredFlatInstr)
    (hbody : allRawI64Flat body = true) :
    ∀ (rem k : Nat) (st : ExecState),
    ZeroBigIntRcOverhead st.metrics →
    ZeroBigIntRcOverhead (execLoweredLoopIter iv start step .rawI64 body k rem st).metrics := by
  intro rem
  induction rem with
  | zero =>
    intro k st hz
    exact hz
  | succ rem' ih =>
    intro k st hz
    let st1 : ExecState :=
      { regs := regSet st.regs iv (.inlineSmall (wrapI64 (start + step * Int.ofNat k)))
      , metrics := { st.metrics with rawI64Ops := st.metrics.rawI64Ops + 1 } }
    have hz1 : ZeroBigIntRcOverhead st1.metrics := by
      unfold ZeroBigIntRcOverhead at *
      exact hz
    have hz2 : ZeroBigIntRcOverhead (execLoweredFlatList st1 body).metrics :=
      execLoweredFlatList_zero_overhead body hz1 hbody
    simp only [execLoweredLoopIter]
    exact ih (k + 1) (execLoweredFlatList st1 body) hz2

theorem execLoweredProg_zero_overhead (lp : LoweredProg) :
    ∀ {st : ExecState},
    ZeroBigIntRcOverhead st.metrics →
    allRawI64Prog lp = true →
    ZeroBigIntRcOverhead (execLoweredProg st lp).metrics := by
  induction lp with
  | nil =>
    intro st hz _
    exact hz
  | cons lst rest ih =>
    intro st hz hall
    simp only [allRawI64Prog, List.all_cons, Bool.and_eq_true] at hall
    cases lst with
    | flat li =>
      simp only [allRawI64Stmt, beq_iff_eq] at hall
      simp only [execLoweredProg]
      exact ih (stepLoweredFlat_zero_overhead hz hall.1) hall.2
    | countedLoop iv start step trips ivMode body =>
      simp only [allRawI64Stmt, Bool.and_eq_true, beq_iff_eq] at hall
      rcases hall with ⟨⟨hiv, hbody⟩, hrest⟩
      subst hiv
      simp only [execLoweredProg]
      have hzLoop := execLoweredLoopIter_zero_overhead iv start step body hbody trips 0 st hz
      exact ih hzLoop hrest
    | ret src =>
      simp only [execLoweredProg]
      exact hz

/-- Zero-overhead corollary: when `allRawI64Prog (lowerProg aenv p) = true`, execution incurs
    0 checked BigInt ops, 0 `s1_int_dup` calls, 0 `s1_int_drop` calls, and 0 BigInt heap allocs. -/
theorem allRawI64_zero_bigint_rc_overhead (env : Reg → Int) (lp : LoweredProg)
    (hall : allRawI64Prog lp = true) :
    ZeroBigIntRcOverhead (execLowered env lp).metrics :=
  execLoweredProg_zero_overhead lp zeroBigIntRcOverhead_zero hall

/-- Master Soundness Theorem: combines exact BigInt semantic equivalence and zero BigInt/RC
    overhead for all statically verified Tier-0 programs. -/
theorem master_tier0_bounded_int_range_zero_bigint_rc_sound
    {aenv : AbsEnv} {env : Reg → Int} (p : Prog)
    (hm : EnvMatchesVal aenv env)
    (hall : allRawI64Prog (lowerProg aenv p) = true) :
    (execLowered env (lowerProg aenv p)).result = (execBigInt env p).result ∧
    ZeroBigIntRcOverhead (execLowered env (lowerProg aenv p)).metrics :=
  ⟨lowerProg_exact_equiv p hm, allRawI64_zero_bigint_rc_overhead env (lowerProg aenv p) hall⟩

/-! ## Section 6: Positive Witnesses & Constructive Negative-Control Counterexamples (`decide`) -/

private def sampleEnv1 : Reg → Int
  | 0 => 1000
  | 1 => -250
  | _ => 0

private def sampleAbsEnv1 : AbsEnv :=
  [(0, .bounded 0 10000), (1, .bounded (-1000) 1000)]

/-- Witness 1 (Interval Narrowing + `s1_int_dup`/`s1_int_drop` RC Elision):
    Straight-line arithmetic with `dupInt` and `dropInt` proven inside `[-2^62, 2^62 - 1]`.
    Exact return value `1750`, with 0 checked ops, 0 `s1_int_dup`, 0 `s1_int_drop`, 0 heap allocs
    (vs. 3 checked ops, 1 `s1_int_dup`, 2 `s1_int_drop` in the BigInt baseline). -/
theorem witness1_interval_arithmetic_zero_bigint_rc :
    let prog : Prog :=
      [ .flat (.dupInt 2 0)
      , .flat (.binOp 3 .add 2 1)
      , .flat (.constInt 4 1000)
      , .flat (.binOp 5 .add 3 4)
      , .flat (.dropInt 2)
      , .flat (.dropInt 3)
      , .ret 5 ]
    let lp := lowerProg sampleAbsEnv1 prog
    let bigOut := execBigInt sampleEnv1 prog
    let lowOut := execLowered sampleEnv1 lp
    allRawI64Prog lp = true ∧
    bigOut.result = some 1750 ∧
    lowOut.result = some 1750 ∧
    bigOut.metrics = { checkedOps := 3, rcDups := 1, rcDrops := 2, heapAllocs := 0,
                       rawI64Ops := 0, elidedRcOps := 0 } ∧
    lowOut.metrics = { checkedOps := 0, rcDups := 0, rcDrops := 0, heapAllocs := 0,
                       rawI64Ops := 3, elidedRcOps := 3 } := by decide

/-- Witness 2 (Counted Loop Induction Variable + Bitmask Invariant):
    5-iteration loop with `iv ∈ [0, 4]`, `dupInt`, `dropInt`, and 8-bit mask keeping
    accumulator `r0 ∈ [0, 255]`. Sum `0 + 1 + 2 + 3 + 4 = 10` with 0 checked ops and 0 RC ops. -/
theorem witness2_counted_loop_iv_narrowing_zero_rc :
    let loopInv : AbsEnv := [(0, .bounded 0 255)]
    let prog : Prog :=
      [ .flat (.constInt 0 0)
      , .countedLoop 1 0 1 5 loopInv
          [ .dupInt 2 0
          , .binOp 3 .add 2 1
          , .bitMask 0 3 8
          , .dropInt 2
          , .dropInt 3 ]
      , .ret 0 ]
    let lp := lowerProg [] prog
    let bigOut := execBigInt (fun _ => 0) prog
    let lowOut := execLowered (fun _ => 0) lp
    allRawI64Prog lp = true ∧
    bigOut.result = some 10 ∧
    lowOut.result = some 10 ∧
    bigOut.metrics = { checkedOps := 16, rcDups := 5, rcDrops := 10, heapAllocs := 0,
                       rawI64Ops := 0, elidedRcOps := 0 } ∧
    lowOut.metrics = { checkedOps := 0, rcDups := 0, rcDrops := 0, heapAllocs := 0,
                       rawI64Ops := 16, elidedRcOps := 15 } := by decide

/-- Witness 3 (Bitmask Narrowing of an Unbounded `.top` BigInt Input):
    Input `r0 = 2^64 * 4 + 42` is unbounded (`.top`). The `bitMask r1 r0 8` instruction
    fails closed to `.checkedBigInt` (because `r0` is `.top`), but proves `r1 ∈ [0, 255]`,
    allowing downstream `dupInt`, `add`, and `dropInt` to run as raw `i64` with 0 RC ops. -/
theorem witness3_bitmask_narrows_unbounded_top_for_downstream_i64 :
    let bigInput : Int := I64_MOD * 4 + 42
    let env : Reg → Int := fun r => if r == 0 then bigInput else 0
    let prog : Prog :=
      [ .flat (.bitMask 1 0 8)
      , .flat (.dupInt 2 1)
      , .flat (.constInt 3 100)
      , .flat (.binOp 4 .add 2 3)
      , .flat (.dropInt 2)
      , .ret 4 ]
    let lp := lowerProg [] prog
    let bigOut := execBigInt env prog
    let lowOut := execLowered env lp
    bigOut.result = some 142 ∧
    lowOut.result = some 142 ∧
    lowOut.metrics = { checkedOps := 1, rcDups := 0, rcDrops := 0, heapAllocs := 0,
                       rawI64Ops := 2, elidedRcOps := 2 } := by decide

/-- Witness 4 (Mixed Unbounded + Bounded Fail-Closed Program):
    Unbounded operand `r0 = 2^65` stays `.checkedBigInt` (exact BigInt sum `2^65 + 7`),
    while independent bounded `r1 = 10` narrows to `.rawI64`, preserving exact parity. -/
theorem witness4_mixed_unbounded_and_bounded_fail_closed :
    let bigInput : Int := I64_MOD * 2
    let env : Reg → Int := fun r => if r == 0 then bigInput else 10
    let aenv : AbsEnv := [(1, .bounded 0 100)]
    let prog : Prog :=
      [ .flat (.constInt 2 7)
      , .flat (.binOp 3 .add 0 2)
      , .flat (.dupInt 4 1)
      , .flat (.dropInt 4)
      , .ret 3 ]
    let lp := lowerProg aenv prog
    let bigOut := execBigInt env prog
    let lowOut := execLowered env lp
    allRawI64Prog lp = false ∧
    bigOut.result = some (bigInput + 7) ∧
    lowOut.result = some (bigInput + 7) ∧
    lowOut.metrics.checkedOps = 1 ∧
    lowOut.metrics.elidedRcOps = 2 := by decide

/-- Negative Control CE1 (Unbounded `.top` Operand Fails Closed; Unsafe Raw `i64` Diverges):
    With `r0` unbounded (`.top`) and concrete value `2^63`, `lowerProg` fails closed
    (`allRawI64Prog = false`) and preserves exact result `2^63 + 1`. Bypassing the gate with
    `execUnsafeRawI64` silently wraps to `-2^63 + 1`, diverging from BigInt semantics. -/
theorem ce1_unbounded_top_fail_closed_unsafe_raw_diverges :
    let v2_63 : Int := 9223372036854775808
    let env : Reg → Int := fun r => if r == 0 then v2_63 else 0
    let prog : Prog :=
      [ .flat (.constInt 1 1)
      , .flat (.binOp 2 .add 0 1)
      , .ret 2 ]
    let lp := lowerProg [] prog
    allRawI64Prog lp = false ∧
    (execBigInt env prog).result = some (v2_63 + 1) ∧
    (execLowered env lp).result = some (v2_63 + 1) ∧
    (execUnsafeRawI64 env prog).result = some (I64_MIN + 1) ∧
    (execUnsafeRawI64 env prog).result ≠ (execBigInt env prog).result := by decide

/-- Negative Control CE2 (Exact Tier-0 Boundary Overflow `T0_MAX + 1 = 2^62` Fails Closed):
    Both operands `r0 = 2^62 - 1` and `r1 = 1` are individually inside `[-2^62, 2^62 - 1]`,
    but their sum `2^62` exits Tier-0. The verifier fails closed (`allRawI64Prog = false`)
    and emits `.checkedBigInt` for the `add` rather than narrowing. -/
theorem ce2_tier0_boundary_overflow_fails_closed :
    let v2_62 : Int := 4611686018427387904
    let env : Reg → Int := fun r => if r == 0 then T0_MAX else 1
    let aenv : AbsEnv := [(0, .bounded T0_MAX T0_MAX), (1, .bounded 1 1)]
    let prog : Prog :=
      [ .flat (.binOp 2 .add 0 1)
      , .ret 2 ]
    let lp := lowerProg aenv prog
    allRawI64Prog lp = false ∧
    (execBigInt env prog).result = some v2_62 ∧
    (execLowered env lp).result = some v2_62 ∧
    (execLowered env lp).metrics.checkedOps = 1 ∧
    (execLowered env lp).metrics.heapAllocs = 1 := by decide

/-- Negative Control CE3 (Tier-0 Inputs Whose Product Overflows `i64` Diverge Under Unsafe Raw):
    `x = 2^32` and `y = 2^32` are both in `[-2^62, 2^62 - 1]`, yet `x * y = 2^64` overflows
    both Tier-0 and signed `i64`. `lowerProg` fails closed and returns `2^64`, whereas
    `execUnsafeRawI64` wraps silently to `0` (`some 0 ≠ some (2^64)`). -/
theorem ce3_tier0_mul_overflow_fails_closed_unsafe_raw_wraps_zero :
    let v2_32 : Int := 4294967296
    let env : Reg → Int := fun r => if r == 0 then v2_32 else v2_32
    let aenv : AbsEnv :=
      [(0, .bounded 0 v2_32), (1, .bounded 0 v2_32)]
    let prog : Prog :=
      [ .flat (.binOp 2 .mul 0 1)
      , .ret 2 ]
    let lp := lowerProg aenv prog
    allRawI64Prog lp = false ∧
    (execBigInt env prog).result = some I64_MOD ∧
    (execLowered env lp).result = some I64_MOD ∧
    (execUnsafeRawI64 env prog).result = some 0 ∧
    (execUnsafeRawI64 env prog).result ≠ (execBigInt env prog).result := by decide

/-- Negative Control CE4 (Over-Wide Bitmask `bits = 63` Fails Closed vs. `bits = 62` Accepted):
    A 63-bit mask yields `[0, 2^63 - 1]` which exceeds `T0_MAX = 2^62 - 1`, so `fitsTier0` is
    `false` and `lowerProg` fails closed (`allRawI64Prog = false`); a 62-bit mask yields
    `[0, 2^62 - 1]` and is accepted (`allRawI64Prog = true`). -/
theorem ce4_bitmask_63_fails_closed_vs_62_accepted :
    let aenv : AbsEnv := [(0, .bounded 0 100)]
    let prog63 : Prog := [.flat (.bitMask 1 0 63), .ret 1]
    let prog62 : Prog := [.flat (.bitMask 1 0 62), .ret 1]
    (AbsRange.bitMask 63).fitsTier0 = false ∧
    (AbsRange.bitMask 62).fitsTier0 = true ∧
    allRawI64Prog (lowerProg aenv prog63) = false ∧
    allRawI64Prog (lowerProg aenv prog62) = true := by
  have h63 : (AbsRange.bitMask 63).fitsTier0 = false :=
    AbsRange.bitMask_fitsTier0_false_of_ge_63 (by decide)
  have h62 : (AbsRange.bitMask 62).fitsTier0 = true :=
    AbsRange.bitMask_fitsTier0_of_le_62 (by decide)
  refine ⟨h63, h62, ?_, ?_⟩
  · simp [lowerProg, lowerStmt, lowerFlatInstr, allRawI64Prog, allRawI64Stmt, lookupRange, h63]
  · simp only [lowerProg, lowerStmt, lowerFlatInstr, allRawI64Prog, lookupRange, h62]
    decide

end ZedVerify.Tier0BoundedIntRangeZeroBigintRcSound
