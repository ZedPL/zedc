/-
  Wave 44 — Stage 1 S40 Unified `@cryptosafe` Public-vs-Secret Lowering Soundness.
  Models `CLAUDE_AUDIT` S40 across `static_crypto.zed`, `static_crypto_iv.zed`,
  `lower_ops.zed`, and `lower_v4_loop_num_ext.zed`:
  1. All-public operands in `@cryptosafe` emit exact checked BigInt arithmetic,
     bitwise, and comparison ops (exact mathematical `Int` semantics, zero silent wrap).
  2. Any-secret operands forbid `div`/`mod`, require proven signed 64-bit bounds on
     EVERY operand (including public operands) plus result bounds for arithmetic, and
     lower to constant-time inline `i64` with zero timing leakage.
  3. Master soundness theorem + 4 constructive negative-control counterexamples.
  Standalone zero-trust Lean 4.36 proof (zero external imports, core Init only).
-/

namespace ZedVerify.Stage1S40CryptoSafePublicBigIntSound

/-! === PART 1: SIGNED 64-BIT ARITHMETIC, WRAPPING, & BITWISE HELPERS === -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def I64_MOD : Int := 18446744073709551616
def fitsI64 (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX
def fitsI64Bool (z : Int) : Bool := decide (I64_MIN ≤ z ∧ z ≤ I64_MAX)

theorem fitsI64Bool_eq_true (z : Int) : fitsI64Bool z = true ↔ fitsI64 z := by
  simp [fitsI64Bool, fitsI64]
def wrapI64 (z : Int) : Int := ((z - I64_MIN) % I64_MOD) + I64_MIN

theorem wrapI64_eq_self {z : Int} (h : fitsI64 z) : wrapI64 z = z := by
  unfold wrapI64 I64_MIN I64_MOD; rcases h with ⟨hlo, hhi⟩
  unfold I64_MIN at hlo; unfold I64_MAX at hhi
  have h0 : 0 ≤ z - -9223372036854775808 := by omega
  have h1 : z - -9223372036854775808 < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h0 h1]; omega

theorem wrapI64_fitsI64 (z : Int) : fitsI64 (wrapI64 z) := by
  unfold fitsI64 wrapI64 I64_MIN I64_MAX I64_MOD
  have hpos : (0 : Int) < 18446744073709551616 := by decide
  have hge := Int.emod_nonneg (z - -9223372036854775808) (by omega : (18446744073709551616 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos (z - -9223372036854775808) hpos
  omega
def toU64 (z : Int) : UInt64 := UInt64.ofNat (z % I64_MOD).toNat
def fromU64 (u : UInt64) : Int :=
  if (u.toNat : Int) < 9223372036854775808 then (u.toNat : Int)
  else (u.toNat : Int) - I64_MOD

theorem fromU64_fitsI64 (u : UInt64) : fitsI64 (fromU64 u) := by
  unfold fitsI64 fromU64 I64_MIN I64_MAX I64_MOD
  have hlt : u.toNat < 18446744073709551616 := u.toBitVec.isLt
  split <;> omega

/-! === PART 2: INTERVAL ABSTRACT DOMAIN & TAINT LATTICE === -/

inductive IntIv where | top | bounded (lo hi : Int) deriving DecidableEq, Repr
def IntIv.isBounded : IntIv → Bool
  | .top => false
  | .bounded lo hi => decide (I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX)
def IntIv.contains (iv : IntIv) (z : Int) : Prop :=
  match iv with | .top => True | .bounded lo hi => lo ≤ z ∧ z ≤ hi

theorem IntIv.isBounded_iff_valid_bounded (iv : IntIv) :
    iv.isBounded = true ↔
      ∃ lo hi, iv = .bounded lo hi ∧ I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX := by
  cases iv with
  | top => simp [IntIv.isBounded]
  | bounded lo hi =>
    simp only [IntIv.isBounded, decide_eq_true_eq]
    exact ⟨fun h => ⟨lo, hi, rfl, h⟩,
      fun ⟨_, _, hEq, h⟩ => by injection hEq with h1 h2; subst h1; subst h2; exact h⟩

theorem IntIv.contains_fitsI64 {iv : IntIv} {z : Int}
    (hb : iv.isBounded = true) (hc : iv.contains z) : fitsI64 z := by
  rw [IntIv.isBounded_iff_valid_bounded] at hb
  rcases hb with ⟨lo, hi, rfl, hmin, hle, hmax⟩; rcases hc with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩
def mkBoundedIv (lo hi : Int) : IntIv :=
  if I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX then .bounded lo hi else .top

inductive Taint where | pub | sec deriving DecidableEq, Repr
def Taint.join : Taint → Taint → Taint
  | .pub, .pub => .pub
  | _, _ => .sec

theorem Taint.join_pub_iff (t1 t2 : Taint) :
    Taint.join t1 t2 = .pub ↔ t1 = .pub ∧ t2 = .pub := by
  cases t1 <;> cases t2 <;> simp [Taint.join]

theorem Taint.join_sec_iff (t1 t2 : Taint) :
    Taint.join t1 t2 = .sec ↔ t1 = .sec ∨ t2 = .sec := by
  cases t1 <;> cases t2 <;> simp [Taint.join]

structure OpInfo where
  taint : Taint
  iv    : IntIv
  deriving DecidableEq, Repr

/-! === PART 3: OPERATIONS, EXACT `Int` SEMANTICS, & INTERVAL TRANSFER === -/

inductive ArithOp where | add | sub | mul | ediv | emod deriving DecidableEq, Repr
inductive BitOp   where | band | bor | bxor             deriving DecidableEq, Repr
inductive CmpOp   where | lt | le | eq | ne             deriving DecidableEq, Repr
inductive BinOp   where | arith (op : ArithOp) | bit (op : BitOp) | cmp (op : CmpOp)
  deriving DecidableEq, Repr
inductive EvalVal where | intVal (z : Int) | boolVal (b : Bool) deriving DecidableEq, Repr
def exactBit (op : BitOp) (a b : Int) : Int :=
  if fitsI64Bool a && fitsI64Bool b then
    match op with
    | .band => fromU64 (toU64 a &&& toU64 b)
    | .bor  => fromU64 (toU64 a ||| toU64 b)
    | .bxor => fromU64 (toU64 a ^^^ toU64 b)
  else
    match op with
    | .band => Int.ofNat (a.natAbs &&& b.natAbs)
    | .bor  => Int.ofNat (a.natAbs ||| b.natAbs)
    | .bxor => Int.ofNat (a.natAbs ^^^ b.natAbs)
def evalExact (op : BinOp) (a b : Int) : EvalVal :=
  match op with
  | .arith .add  => .intVal (a + b)
  | .arith .sub  => .intVal (a - b)
  | .arith .mul  => .intVal (a * b)
  | .arith .ediv => .intVal (if b = 0 then 0 else a / b)
  | .arith .emod => .intVal (if b = 0 then 0 else a % b)
  | .bit bop     => .intVal (exactBit bop a b)
  | .cmp .lt     => .boolVal (decide (a < b))
  | .cmp .le     => .boolVal (decide (a ≤ b))
  | .cmp .eq     => .boolVal (decide (a = b))
  | .cmp .ne     => .boolVal (decide (a ≠ b))
def evalInlineI64 (op : BinOp) (a b : Int) : EvalVal :=
  let a' := wrapI64 a; let b' := wrapI64 b
  match op with
  | .arith .add  => .intVal (wrapI64 (a' + b'))
  | .arith .sub  => .intVal (wrapI64 (a' - b'))
  | .arith .mul  => .intVal (wrapI64 (a' * b'))
  | .arith .ediv => .intVal (wrapI64 (if b' = 0 then 0 else a' / b'))
  | .arith .emod => .intVal (wrapI64 (if b' = 0 then 0 else a' % b'))
  | .bit .band   => .intVal (fromU64 (toU64 a' &&& toU64 b'))
  | .bit .bor    => .intVal (fromU64 (toU64 a' ||| toU64 b'))
  | .bit .bxor   => .intVal (fromU64 (toU64 a' ^^^ toU64 b'))
  | .cmp .lt     => .boolVal (decide (a' < b'))
  | .cmp .le     => .boolVal (decide (a' ≤ b'))
  | .cmp .eq     => .boolVal (decide (a' = b'))
  | .cmp .ne     => .boolVal (decide (a' ≠ b'))
def evalArithIv (op : ArithOp) (li ri : IntIv) : IntIv :=
  match li, ri with
  | .bounded l1 h1, .bounded l2 h2 =>
    if li.isBounded && ri.isBounded then
      match op with
      | .add => mkBoundedIv (l1 + l2) (h1 + h2)
      | .sub => mkBoundedIv (l1 - h2) (h1 - l2)
      | .mul => mkBoundedIv
          (min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)))
          (max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)))
      | .ediv => .top
      | .emod => .top
    else .top
  | _, _ => .top

private theorem mul_row_bounds (c : Int) {lo hi x : Int} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  by_cases h : 0 ≤ c
  · have m1 := Int.mul_le_mul_of_nonneg_left h1 h
    have m2 := Int.mul_le_mul_of_nonneg_left h2 h; omega
  · have hn : c ≤ 0 := by omega
    have m1 := Int.mul_le_mul_of_nonpos_left hn h2
    have m2 := Int.mul_le_mul_of_nonpos_left hn h1; omega

private theorem mul_in_corners {l1 h1 l2 h2 a b : Int}
    (ha1 : l1 ≤ a) (ha2 : a ≤ h1) (hb1 : l2 ≤ b) (hb2 : b ≤ h2) :
    min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ a * b ∧
    a * b ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by
  have hrow1 := mul_row_bounds l1 hb1 hb2
  have hrow2 := mul_row_bounds h1 hb1 hb2
  have hab := mul_row_bounds b ha1 ha2
  rw [Int.mul_comm b l1, Int.mul_comm b h1, Int.mul_comm b a] at hab
  omega
/-- Theorem 1: Soundness of `evalArithIv` — bounded output guarantees `fitsI64` result. -/
theorem evalArithIv_sound (op : ArithOp) (li ri : IntIv) (a b : Int)
    (ha : li.contains a) (hb : ri.contains b)
    (hres : (evalArithIv op li ri).isBounded = true) :
    match op with
    | .add => fitsI64 (a + b) | .sub => fitsI64 (a - b) | .mul => fitsI64 (a * b)
    | .ediv => False | .emod => False := by
  cases li with
  | top => simp [evalArithIv, IntIv.isBounded] at hres
  | bounded l1 h1 =>
    cases ri with
    | top => simp [evalArithIv, IntIv.isBounded] at hres
    | bounded l2 h2 =>
      rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩
      cases op with
      | ediv => simp [evalArithIv, IntIv.isBounded] at hres
      | emod => simp [evalArithIv, IntIv.isBounded] at hres
      | add =>
        simp only [evalArithIv] at hres; split at hres
        · unfold mkBoundedIv at hres; split at hres
          · rename_i hok; exact ⟨by omega, by omega⟩
          · simp [IntIv.isBounded] at hres
        · simp [IntIv.isBounded] at hres
      | sub =>
        simp only [evalArithIv] at hres; split at hres
        · unfold mkBoundedIv at hres; split at hres
          · rename_i hok; exact ⟨by omega, by omega⟩
          · simp [IntIv.isBounded] at hres
        · simp [IntIv.isBounded] at hres
      | mul =>
        simp only [evalArithIv] at hres; split at hres
        · unfold mkBoundedIv at hres; split at hres
          · rename_i hok; have hmul := mul_in_corners ha1 ha2 hb1 hb2
            exact ⟨by omega, by omega⟩
          · simp [IntIv.isBounded] at hres
        · simp [IntIv.isBounded] at hres

/-! === PART 4: SIDE-CHANNEL OBSERVATION MODEL & UNIFIED S40 LOWERING === -/
def bigintCost (z : Int) : Nat :=
  if fitsI64Bool z then 1 else 2 + (z.natAbs / 18446744073709551616)

inductive ObsTrace    where | ct | bigint (cost : Nat)                 deriving DecidableEq, Repr
inductive LoweredOp   where | checkedBigInt (op : BinOp) | constTimeI64 (op : BinOp)
  deriving DecidableEq, Repr
inductive LowerResult where | ok (inst : LoweredOp) (outTaint : Taint) | rejected
  deriving DecidableEq, Repr
def execLowered (inst : LoweredOp) (a b : Int) : EvalVal × ObsTrace :=
  match inst with
  | .checkedBigInt op =>
    let v := evalExact op a b
    let rc := match v with | .intVal z => bigintCost z | .boolVal _ => 1
    (v, .bigint (bigintCost a + bigintCost b + rc))
  | .constTimeI64 op => (evalInlineI64 op a b, .ct)
def isDivOrMod : BinOp → Bool
  | .arith .ediv => true | .arith .emod => true | _ => false
/-- Unified S40 `@cryptosafe` lowering:
    all-public -> exact `checkedBigInt`; any-secret -> reject `div`/`mod`, require
    proven `i64` bounds on BOTH operands (including public ones!) and arithmetic result. -/
def lowerOpS40 (op : BinOp) (l r : OpInfo) : LowerResult :=
  match Taint.join l.taint r.taint with
  | .pub => .ok (.checkedBigInt op) .pub
  | .sec =>
    if isDivOrMod op then .rejected
    else if !(l.iv.isBounded && r.iv.isBounded) then .rejected
    else
      match op with
      | .arith aop =>
        if (evalArithIv aop l.iv r.iv).isBounded then .ok (.constTimeI64 op) .sec
        else .rejected
      | .bit _ => .ok (.constTimeI64 op) .sec
      | .cmp _ => .ok (.constTimeI64 op) .sec

/-! === PART 5: MECHANIZED SOUNDNESS, PRESERVATION, & NONINTERFERENCE === -/
/-- Theorem 2: All-public operands emit exact `checkedBigInt` for all `Int` inputs. -/
theorem s40_all_public_emits_exact_bigint (op : BinOp) (l r : OpInfo)
    (hl : l.taint = .pub) (hr : r.taint = .pub) (a b : Int) :
    lowerOpS40 op l r = .ok (.checkedBigInt op) .pub ∧
    (execLowered (.checkedBigInt op) a b).1 = evalExact op a b := by
  simp [lowerOpS40, Taint.join, hl, hr, execLowered]
/-- Theorem 3: Any `#secret` operand forces proven `i64` bounds on BOTH operands
    (including public operands!), forbids `div`/`mod`, and emits `constTimeI64`. -/
theorem s40_any_secret_requires_all_operands_bounded (op : BinOp) (l r : OpInfo)
    (hsec : l.taint = .sec ∨ r.taint = .sec) {inst : LoweredOp} {t : Taint}
    (hok : lowerOpS40 op l r = .ok inst t) :
    inst = .constTimeI64 op ∧ t = .sec ∧ isDivOrMod op = false ∧
    l.iv.isBounded = true ∧ r.iv.isBounded = true := by
  have hj : Taint.join l.taint r.taint = .sec := (Taint.join_sec_iff _ _).2 hsec
  unfold lowerOpS40 at hok; simp only [hj] at hok
  by_cases hdm : isDivOrMod op = true
  · simp [hdm] at hok
  · have hdmF : isDivOrMod op = false := by cases h : isDivOrMod op <;> simp_all
    simp only [hdmF, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hbd : (l.iv.isBounded && r.iv.isBounded) = true
    · simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true] at hbd; rcases hbd with ⟨hlb, hrb⟩
      cases op with
      | arith _ =>
        simp only at hok; split at hok
        · injection hok with hi ht; exact ⟨hi.symm, ht.symm, hdmF, hlb, hrb⟩
        · simp at hok
      | bit _ => injection hok with hi ht; exact ⟨hi.symm, ht.symm, hdmF, hlb, hrb⟩
      | cmp _ => injection hok with hi ht; exact ⟨hi.symm, ht.symm, hdmF, hlb, hrb⟩
    · have hbdF : (l.iv.isBounded && r.iv.isBounded) = false := by
        cases h : (l.iv.isBounded && r.iv.isBounded) <;> simp_all
      simp [hbdF] at hok
/-- Theorem 4: S40-accepted `constTimeI64` preserves exact `Int` semantics. -/
theorem s40_constTime_preserves_exact_semantics (op : BinOp) (l r : OpInfo) (a b : Int)
    (ha : l.iv.contains a) (hb : r.iv.contains b) {t : Taint}
    (hok : lowerOpS40 op l r = .ok (.constTimeI64 op) t) :
    (execLowered (.constTimeI64 op) a b).1 = evalExact op a b := by
  have hsec : Taint.join l.taint r.taint = .sec := by
    unfold lowerOpS40 at hok
    cases hj : Taint.join l.taint r.taint with
    | pub => simp [hj] at hok
    | sec => rfl
  rcases s40_any_secret_requires_all_operands_bounded op l r
    ((Taint.join_sec_iff _ _).1 hsec) hok with ⟨_, _, hdmF, hlb, hrb⟩
  have hfa : fitsI64 a := IntIv.contains_fitsI64 hlb ha
  have hfb : fitsI64 b := IntIv.contains_fitsI64 hrb hb
  unfold execLowered evalInlineI64 evalExact
  simp only [wrapI64_eq_self hfa, wrapI64_eq_self hfb]
  cases op with
  | cmp cop => cases cop <;> rfl
  | bit bop =>
    have hba := (fitsI64Bool_eq_true a).2 hfa; have hbb := (fitsI64Bool_eq_true b).2 hfb
    cases bop <;> simp [exactBit, hba, hbb]
  | arith aop =>
    unfold lowerOpS40 at hok
    simp only [hsec, hdmF, Bool.false_eq_true, ↓reduceIte, hlb, hrb, Bool.and_self,
      Bool.not_true] at hok
    split at hok
    · rename_i hres
      have hfit := evalArithIv_sound aop l.iv r.iv a b ha hb hres
      cases aop with
      | add => simp [wrapI64_eq_self hfit] | sub => simp [wrapI64_eq_self hfit]
      | mul => simp [wrapI64_eq_self hfit] | ediv => exact False.elim hfit
      | emod => exact False.elim hfit
    · simp at hok
/-- Theorem 5: Constant-time noninterference for any S40-lowered secret op. -/
theorem s40_secret_constant_time_noninterference (op : BinOp) (l r : OpInfo)
    (hsec : l.taint = .sec ∨ r.taint = .sec) {inst : LoweredOp} {t : Taint}
    (hok : lowerOpS40 op l r = .ok inst t) (a1 b1 a2 b2 : Int) :
    (execLowered inst a1 b1).2 = (execLowered inst a2 b2).2 ∧
    (execLowered inst a1 b1).2 = .ct := by
  rcases s40_any_secret_requires_all_operands_bounded op l r hsec hok with ⟨rfl, _, _, _, _⟩
  simp [execLowered]
/-- Theorem 6: Taint & lowering-mode preservation. -/
theorem s40_taint_and_lowering_mode_preservation (op : BinOp) (l r : OpInfo)
    {inst : LoweredOp} {t : Taint} (hok : lowerOpS40 op l r = .ok inst t) :
    t = Taint.join l.taint r.taint ∧
    (inst = .checkedBigInt op ↔ l.taint = .pub ∧ r.taint = .pub) ∧
    (inst = .constTimeI64 op ↔ l.taint = .sec ∨ r.taint = .sec) := by
  cases hj : Taint.join l.taint r.taint with
  | pub =>
    unfold lowerOpS40 at hok; simp only [hj] at hok
    injection hok with hi ht; subst hi; subst ht
    have hpub := (Taint.join_pub_iff l.taint r.taint).1 hj
    refine ⟨rfl, ⟨fun _ => hpub, fun _ => rfl⟩, ⟨(fun h => nomatch h), fun h => ?_⟩⟩
    rcases h with h1 | h1 <;> simp [hpub.1, hpub.2] at h1
  | sec =>
    have hsec := (Taint.join_sec_iff l.taint r.taint).1 hj
    rcases s40_any_secret_requires_all_operands_bounded op l r hsec hok with ⟨rfl, rfl, _, _, _⟩
    refine ⟨rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, ⟨fun _ => hsec, fun _ => rfl⟩⟩
    rcases hsec with h1 | h1 <;> simp [h.1, h.2] at h1
/-- Theorem 7 (Master Soundness): Exact `Int` equivalence, taint preservation,
    all-operand 64-bit bounds, `div`/`mod` exclusion, and constant-time noninterference. -/
theorem master_s40_cryptosafe_public_bigint_soundness (op : BinOp) (l r : OpInfo)
    {inst : LoweredOp} {t : Taint} (hok : lowerOpS40 op l r = .ok inst t)
    (a b : Int) (ha : l.iv.contains a) (hb : r.iv.contains b) :
    (execLowered inst a b).1 = evalExact op a b ∧
    t = Taint.join l.taint r.taint ∧
    ((l.taint = .sec ∨ r.taint = .sec) →
      fitsI64 a ∧ fitsI64 b ∧ isDivOrMod op = false ∧
      ∀ a2 b2, (execLowered inst a b).2 = (execLowered inst a2 b2).2) := by
  have ⟨ht, _, _⟩ := s40_taint_and_lowering_mode_preservation op l r hok
  cases hj : Taint.join l.taint r.taint with
  | pub =>
    have hpub := (Taint.join_pub_iff _ _).1 hj
    unfold lowerOpS40 at hok; simp only [hj] at hok
    injection hok with hi _; subst hi
    refine ⟨rfl, ht.trans hj, fun hsec => ?_⟩
    rcases hsec with h1 | h1 <;> simp [hpub.1, hpub.2] at h1
  | sec =>
    have hsec := (Taint.join_sec_iff _ _).1 hj
    rcases s40_any_secret_requires_all_operands_bounded op l r hsec hok
      with ⟨rfl, _, hdmF, hlb, hrb⟩
    have hexact := s40_constTime_preserves_exact_semantics op l r a b ha hb hok
    refine ⟨hexact, ht.trans hj, fun _ => ⟨IntIv.contains_fitsI64 hlb ha,
      IntIv.contains_fitsI64 hrb hb, hdmF, fun a2 b2 =>
        (s40_secret_constant_time_noninterference op l r hsec hok a b a2 b2).1⟩⟩

/-! === PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES === -/
def lowerOpBuggyGlobalNoCheck (op : BinOp) (l r : OpInfo) : LowerResult :=
  .ok (.constTimeI64 op) (Taint.join l.taint r.taint)
def lowerOpBuggyOnlyCheckSecret (op : BinOp) (l r : OpInfo) : LowerResult :=
  match Taint.join l.taint r.taint with
  | .pub => .ok (.checkedBigInt op) .pub
  | .sec =>
    if isDivOrMod op then .rejected
    else if ((l.taint == .pub) || l.iv.isBounded) && ((r.taint == .pub) || r.iv.isBounded)
    then .ok (.constTimeI64 op) .sec else .rejected
def lowerOpBuggySecretBigInt (op : BinOp) (l r : OpInfo) : LowerResult :=
  .ok (.checkedBigInt op) (Taint.join l.taint r.taint)
/-- Negative Control 1: Global `!is_cryptosafe` wraps unbounded public `I64_MAX + 1`. -/
theorem neg_buggy_global_nocheck_wraps_public_add :
    let l : OpInfo := ⟨.pub, .top⟩; let r : OpInfo := ⟨.pub, .bounded 1 1⟩
    lowerOpBuggyGlobalNoCheck (.arith .add) l r = .ok (.constTimeI64 (.arith .add)) .pub ∧
    (execLowered (.constTimeI64 (.arith .add)) I64_MAX 1).1 ≠ evalExact (.arith .add) I64_MAX 1 ∧
    lowerOpS40 (.arith .add) l r = .ok (.checkedBigInt (.arith .add)) .pub ∧
    (execLowered (.checkedBigInt (.arith .add)) I64_MAX 1).1 = evalExact (.arith .add) I64_MAX 1 := by
  decide
/-- Negative Control 2: Skipping bounds on public operands flips mixed `secret < public`. -/
theorem neg_buggy_only_check_secret_flips_mixed_cmp :
    let l : OpInfo := ⟨.sec, .bounded 0 10⟩; let r : OpInfo := ⟨.pub, .top⟩
    let p : Int := I64_MAX + 1
    lowerOpBuggyOnlyCheckSecret (.cmp .lt) l r = .ok (.constTimeI64 (.cmp .lt)) .sec ∧
    (execLowered (.constTimeI64 (.cmp .lt)) 0 p).1 = .boolVal false ∧
    evalExact (.cmp .lt) 0 p = .boolVal true ∧
    lowerOpS40 (.cmp .lt) l r = .rejected := by
  decide
/-- Negative Control 3: Skipping bounds on public operands wraps mixed `secret + public`. -/
theorem neg_buggy_only_check_secret_wraps_mixed_add :
    let l : OpInfo := ⟨.sec, .bounded 0 10⟩; let r : OpInfo := ⟨.pub, .top⟩
    lowerOpBuggyOnlyCheckSecret (.arith .add) l r = .ok (.constTimeI64 (.arith .add)) .sec ∧
    (execLowered (.constTimeI64 (.arith .add)) 1 I64_MAX).1 = .intVal I64_MIN ∧
    evalExact (.arith .add) 1 I64_MAX = .intVal (I64_MAX + 1) ∧
    lowerOpS40 (.arith .add) l r = .rejected := by
  decide
/-- Negative Control 4: Promoting a secret op to BigInt leaks secret-dependent timing. -/
theorem neg_buggy_secret_bigint_leaks_timing :
    let l : OpInfo := ⟨.sec, .top⟩; let r : OpInfo := ⟨.pub, .bounded 1 1⟩
    lowerOpBuggySecretBigInt (.arith .add) l r = .ok (.checkedBigInt (.arith .add)) .sec ∧
    (execLowered (.checkedBigInt (.arith .add)) 0 1).2 ≠
      (execLowered (.checkedBigInt (.arith .add)) (I64_MAX + 1) 1).2 ∧
    lowerOpS40 (.arith .add) l r = .rejected := by
  decide

/-! === PART 7: ZERO-TRUST AXIOM AUDIT === -/

#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.evalArithIv_sound
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.s40_all_public_emits_exact_bigint
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.s40_any_secret_requires_all_operands_bounded
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.s40_constTime_preserves_exact_semantics
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.s40_secret_constant_time_noninterference
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.s40_taint_and_lowering_mode_preservation
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.master_s40_cryptosafe_public_bigint_soundness
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.neg_buggy_global_nocheck_wraps_public_add
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.neg_buggy_only_check_secret_flips_mixed_cmp
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.neg_buggy_only_check_secret_wraps_mixed_add
#print axioms ZedVerify.Stage1S40CryptoSafePublicBigIntSound.neg_buggy_secret_bigint_leaks_timing

end ZedVerify.Stage1S40CryptoSafePublicBigIntSound
