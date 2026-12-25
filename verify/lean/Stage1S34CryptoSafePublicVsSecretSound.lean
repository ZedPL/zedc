/-
  Wave 40 — Stage 1 S34/S32/S35 `@cryptosafe` Public vs. Secret Arithmetic,
  Primed Loop Variable Widening, & Linear-Time Compound `match` Interval Soundness.
  Models `static_crypto.zed`, `static_crypto_iv.zed`, `static_check.zed`,
  `lower_ops.zed`, `lower_ops_ext.zed`, and `cryptosafe_width*.zed`:
  1. Exact signed 64-bit `i64` arithmetic, `wrapI64`, and sound `IntIv` interval transfer.
  2. S34: public unbounded operands use checked BigInt (exact, zero secret leakage);
     secret operands require statically bounded 64-bit widths (`inlineI64`, non-interference).
  3. S32: primed loop variables without explicit range widen to `.top` instead of pinning.
  4. S35: compound `match` interval evaluation visits each arm once (`≤ astSize e`, linear time
     `2*d+1` vs. exponential `≥ 2^d` under arm-0 double evaluation).
  5. Unified master soundness theorem + 7 constructive negative-control counterexamples.
  Standalone zero-trust Lean 4.36 proof (zero external imports, standard core foundations only).
-/

namespace ZedVerify.Stage1S34CryptoSafePublicVsSecretSound

/-! ============================================================================
    PART 1: SIGNED 64-BIT ARITHMETIC, WRAPPING, & INTERVAL ABSTRACT DOMAIN
    ============================================================================ -/

/-- Signed 64-bit inline integer bounds (`-2^63`, `2^63 - 1`, and modulus `2^64`). -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def I64_MOD : Int := 18446744073709551616

/-- Proposition: integer `z` fits within inline signed 64-bit `i64`. -/
def fitsI64 (z : Int) : Prop :=
  I64_MIN ≤ z ∧ z ≤ I64_MAX

/-- Executable boolean decision for `fitsI64`. -/
def fitsI64Bool (z : Int) : Bool :=
  decide (I64_MIN ≤ z ∧ z ≤ I64_MAX)
theorem fitsI64Bool_eq_true_iff (z : Int) : fitsI64Bool z = true ↔ fitsI64 z := by
  simp [fitsI64Bool, fitsI64]
theorem fitsI64Bool_eq_false_iff (z : Int) : fitsI64Bool z = false ↔ ¬ fitsI64 z := by
  simp [fitsI64Bool, fitsI64]

/-- Exact two's-complement signed 64-bit wrapping (`Int → [-2^63, 2^63 - 1]`). -/
def wrapI64 (z : Int) : Int :=
  ((z - I64_MIN) % I64_MOD) + I64_MIN
theorem wrapI64_eq_self {z : Int} (h : fitsI64 z) : wrapI64 z = z := by
  unfold wrapI64 I64_MIN I64_MOD
  rcases h with ⟨hlo, hhi⟩
  unfold I64_MIN at hlo
  unfold I64_MAX at hhi
  have h0 : 0 ≤ z - -9223372036854775808 := by omega
  have h1 : z - -9223372036854775808 < 18446744073709551616 := by omega
  rw [Int.emod_eq_of_lt h0 h1]
  omega
theorem wrapI64_fitsI64 (z : Int) : fitsI64 (wrapI64 z) := by
  unfold fitsI64 wrapI64 I64_MIN I64_MAX I64_MOD
  have hpos : (0 : Int) < 18446744073709551616 := by decide
  have hge : 0 ≤ (z - -9223372036854775808) % 18446744073709551616 :=
    Int.emod_nonneg _ (by omega)
  have hlt : (z - -9223372036854775808) % 18446744073709551616 < 18446744073709551616 :=
    Int.emod_lt_of_pos _ hpos
  omega

/-- Abstract signed 64-bit integer interval bound (mirrors `IntBound` / `(ok, lo, hi)`). -/
inductive IntIv where
  | fin (lo hi : Int) | top
  deriving DecidableEq, Repr

/-- Returns `true` iff the interval is statically bounded within signed 64-bit `i64`. -/
def IntIv.isBounded : IntIv → Bool
  | .fin _ _ => true
  | .top     => false

/-- Structural validity invariant: every bounded interval is non-empty and lies within
    `[I64_MIN, I64_MAX]`. -/
def IntIv.isValid : IntIv → Prop
  | .fin lo hi => I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX
  | .top       => True

/-- Executable validity check for `IntIv`. -/
def IntIv.isValidBool : IntIv → Bool
  | .fin lo hi => decide (I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX)
  | .top       => true
theorem IntIv.isValidBool_eq_true_iff (iv : IntIv) : iv.isValidBool = true ↔ iv.isValid := by
  cases iv <;> simp [IntIv.isValidBool, IntIv.isValid]

/-- Concretization: integer `z` is contained in interval `iv`. -/
def IntIv.contains : IntIv → Int → Prop
  | .fin lo hi, z => lo ≤ z ∧ z ≤ hi
  | .top, _       => True

/-- Executable containment check for `IntIv`. -/
def IntIv.containsBool : IntIv → Int → Bool
  | .fin lo hi, z => decide (lo ≤ z ∧ z ≤ hi)
  | .top, _       => true
theorem IntIv.containsBool_eq_true_iff (iv : IntIv) (z : Int) :
    iv.containsBool z = true ↔ iv.contains z := by cases iv <;> simp [IntIv.containsBool, IntIv.contains]

/-- Any value contained in a valid bounded interval fits within inline signed 64-bit `i64`. -/
theorem IntIv.contains_fitsI64 {lo hi z : Int}
    (hv : (IntIv.fin lo hi).isValid)
    (hc : (IntIv.fin lo hi).contains z) :
    fitsI64 z := by
  rcases hv with ⟨hmin, _, hmax⟩; rcases hc with ⟨hlo, hhi⟩
  exact ⟨Int.le_trans hmin hlo, Int.le_trans hhi hmax⟩

/-- Constructs a singleton interval `[v, v]` if `v` fits in `i64`, else `top`. -/
def mkSingletonIv (v : Int) : IntIv :=
  if fitsI64Bool v then .fin v v else .top
theorem mkSingletonIv_valid (v : Int) : (mkSingletonIv v).isValid := by
  unfold mkSingletonIv
  cases h : fitsI64Bool v with
  | false => trivial
  | true =>
    have hf : fitsI64 v := (fitsI64Bool_eq_true_iff v).mp h
    exact ⟨hf.1, Int.le_refl v, hf.2⟩
theorem mkSingletonIv_contains (v : Int) : (mkSingletonIv v).contains v := by
  unfold mkSingletonIv
  cases fitsI64Bool v with
  | false => trivial
  | true => exact ⟨Int.le_refl v, Int.le_refl v⟩

/-- Lattice join on `IntIv` (mirrors `join_iv` in `static_crypto_iv.zed` and `ib_join`). -/
def joinIv : IntIv → IntIv → IntIv
  | .fin a0 a1, .fin b0 b1 => .fin (min a0 b0) (max a1 b1)
  | _, _                   => .top

theorem joinIv_top_left (b : IntIv) : joinIv .top b = .top := by cases b <;> rfl
theorem joinIv_top_right (a : IntIv) : joinIv a .top = .top := by cases a <;> rfl
theorem joinIv_comm (a b : IntIv) : joinIv a b = joinIv b a := by
  cases a with
  | top => cases b <;> rfl
  | fin a0 a1 => cases b with
    | top => rfl
    | fin b0 b1 => simp only [joinIv]; congr 1 <;> omega
theorem joinIv_idem (a : IntIv) : joinIv a a = a := by
  cases a with
  | top => rfl
  | fin a0 a1 => simp only [joinIv]; congr 1 <;> omega
theorem joinIv_assoc (a b c : IntIv) : joinIv (joinIv a b) c = joinIv a (joinIv b c) := by
  cases a with
  | top => cases b <;> cases c <;> rfl
  | fin a0 a1 => cases b with
    | top => cases c <;> rfl
    | fin b0 b1 => cases c with
      | top => rfl
      | fin c0 c1 => simp only [joinIv]; congr 1 <;> omega
theorem joinIv_valid {a b : IntIv} (ha : a.isValid) (hb : b.isValid) :
    (joinIv a b).isValid := by
  cases a with
  | top => trivial
  | fin a0 a1 => cases b with
    | top => trivial
    | fin b0 b1 =>
      rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
      simp only [joinIv, IntIv.isValid]; omega
theorem joinIv_contains_left {a b : IntIv} {z : Int} (hz : a.contains z) :
    (joinIv a b).contains z := by
  cases a with
  | top => trivial
  | fin a0 a1 => cases b with
    | top => trivial
    | fin b0 b1 =>
      rcases hz with ⟨hlo, hhi⟩
      simp only [joinIv, IntIv.contains]; omega
theorem joinIv_contains_right {a b : IntIv} {z : Int} (hz : b.contains z) :
    (joinIv a b).contains z := by
  rw [joinIv_comm]; exact joinIv_contains_left hz
theorem joinIv_isBounded_iff (a b : IntIv) :
    (joinIv a b).isBounded = (a.isBounded && b.isBounded) := by
  cases a <;> cases b <;> rfl

/-- Interval containment order `a ⊆ b`. -/
def ivSubset (a b : IntIv) : Prop :=
  match a, b with
  | _, .top => True
  | .top, .fin _ _ => False
  | .fin a0 a1, .fin b0 b1 => b0 ≤ a0 ∧ a1 ≤ b1
theorem ivSubset_contains {a b : IntIv} {z : Int} (hsub : ivSubset a b) (hc : a.contains z) :
    b.contains z := by
  cases a with
  | top => cases b with
    | top => trivial
    | fin _ _ => exact False.elim hsub
  | fin a0 a1 => cases b with
    | top => trivial
    | fin b0 b1 =>
      rcases hsub with ⟨h1, h2⟩; rcases hc with ⟨h3, h4⟩
      exact ⟨Int.le_trans h1 h3, Int.le_trans h4 h2⟩

/-- Binary integer arithmetic operators modeled for `@cryptosafe` width & lowering proofs. -/
inductive BinArithOp where
  | add | sub | mul | eucDiv | eucMod
  deriving DecidableEq, Repr
def BinArithOp.isDivOrMod : BinArithOp → Bool
  | .eucDiv => true
  | .eucMod => true
  | _       => false

/-- Exact mathematical arbitrary-precision integer semantics for `BinArithOp`. -/
def evalArithOp : BinArithOp → Int → Int → Int
  | .add, x, y    => x + y
  | .sub, x, y    => x - y
  | .mul, x, y    => x * y
  | .eucDiv, x, y => x / y
  | .eucMod, x, y => x % y

/-- Exact overflow-free predicate mirroring `add_i64_ok` in `static_crypto_iv.zed`. -/
def addI64Ok (a b : Int) : Bool :=
  if b > 0 then decide (a ≤ I64_MAX - b)
  else if b < 0 then decide (a ≥ I64_MIN - b)
  else true

/-- Exact overflow-free predicate mirroring `sub_i64_ok` in `static_crypto_iv.zed`. -/
def subI64Ok (a b : Int) : Bool :=
  if b > 0 then decide (a ≥ I64_MIN + b)
  else if b < 0 then decide (a ≤ I64_MAX + b)
  else true
theorem addI64Ok_iff {a b : Int} (ha : fitsI64 a) (hb : fitsI64 b) :
    addI64Ok a b = true ↔ fitsI64 (a + b) := by
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  unfold addI64Ok fitsI64; by_cases hpos : b > 0
  · simp only [hpos, ↓reduceIte, decide_eq_true_eq]; omega
  · by_cases hneg : b < 0
    · simp only [hpos, ↓reduceIte, hneg, decide_eq_true_eq]; omega
    · have hb0' : b = 0 := by omega
      subst hb0'
      simp only [hpos, ↓reduceIte, Int.add_zero]
      exact ⟨fun _ => ⟨ha0, ha1⟩, fun _ => trivial⟩
theorem subI64Ok_iff {a b : Int} (ha : fitsI64 a) (hb : fitsI64 b) :
    subI64Ok a b = true ↔ fitsI64 (a - b) := by
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  unfold subI64Ok fitsI64; by_cases hpos : b > 0
  · simp only [hpos, ↓reduceIte, decide_eq_true_eq]; omega
  · by_cases hneg : b < 0
    · simp only [hpos, ↓reduceIte, hneg, decide_eq_true_eq]; omega
    · have hb0' : b = 0 := by omega
      subst hb0'
      simp only [hpos, ↓reduceIte, Int.sub_zero]
      exact ⟨fun _ => ⟨ha0, ha1⟩, fun _ => trivial⟩
def min4 (p1 p2 p3 p4 : Int) : Int := min (min p1 p2) (min p3 p4)
def max4 (p1 p2 p3 p4 : Int) : Int := max (max p1 p2) (max p3 p4)

/-- Sound interval transfer function for binary arithmetic (`eval_bin_cs_iv`). -/
def evalBinIv (op : BinArithOp) (l r : IntIv) : IntIv :=
  match l, r with
  | .fin llo lhi, .fin rlo rhi =>
    match op with
    | .add =>
      if addI64Ok llo rlo && addI64Ok lhi rhi then .fin (llo + rlo) (lhi + rhi) else .top
    | .sub =>
      if subI64Ok llo rhi && subI64Ok lhi rlo then .fin (llo - rhi) (lhi - rlo) else .top
    | .mul =>
      let p1 := llo * rlo; let p2 := llo * rhi; let p3 := lhi * rlo; let p4 := lhi * rhi
      if fitsI64Bool p1 && fitsI64Bool p2 && fitsI64Bool p3 && fitsI64Bool p4 then
        .fin (min4 p1 p2 p3 p4) (max4 p1 p2 p3 p4)
      else .top
    | .eucDiv =>
      if decide (0 ≤ llo ∧ 0 < rlo) then .fin (llo / rhi) (lhi / rlo) else .top
    | .eucMod =>
      if decide (0 < rlo) then .fin 0 (rhi - 1) else .top
  | _, _ => .top

/-- Sound interval transfer function for unary negation (`check_cs_unary`). -/
def evalNegIv : IntIv → IntIv
  | .fin lo hi => if decide (I64_MIN < lo) then .fin (-hi) (-lo) else .top
  | .top       => .top

/-- Product monotonicity lemma: `x * y` lies between `min4` and `max4` of the four corners. -/
theorem mul_in_corners {llo lhi rlo rhi x y : Int}
    (hx0 : llo ≤ x) (hx1 : x ≤ lhi) (hy0 : rlo ≤ y) (hy1 : y ≤ rhi) :
    min4 (llo * rlo) (llo * rhi) (lhi * rlo) (lhi * rhi) ≤ x * y ∧
    x * y ≤ max4 (llo * rlo) (llo * rhi) (lhi * rlo) (lhi * rhi) := by
  have hrow_lo : min (llo * rlo) (llo * rhi) ≤ llo * y ∧
                 llo * y ≤ max (llo * rlo) (llo * rhi) := by
    by_cases h : 0 ≤ llo
    · have h1 := Int.mul_le_mul_of_nonneg_left hy0 h
      have h2 := Int.mul_le_mul_of_nonneg_left hy1 h; omega
    · have h' : llo ≤ 0 := by omega
      have h1 := Int.mul_le_mul_of_nonpos_left h' hy0
      have h2 := Int.mul_le_mul_of_nonpos_left h' hy1; omega
  have hrow_hi : min (lhi * rlo) (lhi * rhi) ≤ lhi * y ∧
                 lhi * y ≤ max (lhi * rlo) (lhi * rhi) := by
    by_cases h : 0 ≤ lhi
    · have h1 := Int.mul_le_mul_of_nonneg_left hy0 h
      have h2 := Int.mul_le_mul_of_nonneg_left hy1 h; omega
    · have h' : lhi ≤ 0 := by omega
      have h1 := Int.mul_le_mul_of_nonpos_left h' hy0
      have h2 := Int.mul_le_mul_of_nonpos_left h' hy1; omega
  have hcol : min (llo * y) (lhi * y) ≤ x * y ∧
              x * y ≤ max (llo * y) (lhi * y) := by
    by_cases h : 0 ≤ y
    · have h1 := Int.mul_le_mul_of_nonneg_right hx0 h
      have h2 := Int.mul_le_mul_of_nonneg_right hx1 h; omega
    · have h' : y ≤ 0 := by omega
      have h1 := Int.mul_le_mul_of_nonpos_right hx0 h'
      have h2 := Int.mul_le_mul_of_nonpos_right hx1 h'; omega
  unfold min4 max4; omega
theorem ediv_le_ediv_of_le_left {a b d : Int} (hab : a ≤ b) (hd : 0 < d) :
    a / d ≤ b / d := Int.ediv_le_ediv hd hab
theorem ediv_le_ediv_of_le_right {a d1 d2 : Int} (ha : 0 ≤ a) (hd1 : 0 < d1) (h12 : d1 ≤ d2) :
    a / d2 ≤ a / d1 := by
  have hd2 : 0 < d2 := Int.lt_of_lt_of_le hd1 h12
  have hmul : d1 * (a / d2) ≤ a := by
    have hq0 : 0 ≤ a / d2 := Int.ediv_nonneg ha (Int.le_of_lt hd2)
    have h1 := Int.mul_le_mul_of_nonneg_right h12 hq0
    have hrem : 0 ≤ a % d2 := Int.emod_nonneg a (by omega)
    have hdiv : d2 * (a / d2) + a % d2 = a := Int.mul_ediv_add_emod a d2
    omega
  have hle := Int.ediv_le_ediv hd1 hmul
  rw [Int.mul_ediv_cancel_left _ (by omega)] at hle
  exact hle
theorem ediv_le_self_of_nonneg_pos {a d : Int} (ha : 0 ≤ a) (hd : 0 < d) :
    a / d ≤ a := by
  have h2 := ediv_le_ediv_of_le_right ha (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ d)
  rw [Int.ediv_one] at h2; exact h2

/-- Universal validity preservation of `evalBinIv`. -/
theorem evalBinIv_valid (op : BinArithOp) {l r : IntIv}
    (hl : l.isValid) (hr : r.isValid) : (evalBinIv op l r).isValid := by
  cases l with
  | top => trivial
  | fin llo lhi =>
    cases r with
    | top => trivial
    | fin rlo rhi =>
      rcases hl with ⟨hlmin, hlle, hlmax⟩; rcases hr with ⟨hrmin, hrle, hrmax⟩
      cases op with
      | add =>
        unfold evalBinIv; by_cases h : addI64Ok llo rlo && addI64Ok lhi rhi
        · simp only [h, ↓reduceIte, IntIv.isValid]
          simp only [Bool.and_eq_true] at h
          have h1 := (addI64Ok_iff ⟨hlmin, Int.le_trans hlle hlmax⟩ ⟨hrmin, Int.le_trans hrle hrmax⟩).mp h.1
          have h2 := (addI64Ok_iff ⟨Int.le_trans hlmin hlle, hlmax⟩ ⟨Int.le_trans hrmin hrle, hrmax⟩).mp h.2
          exact ⟨h1.1, by omega, h2.2⟩
        · simp [h, IntIv.isValid]
      | sub =>
        unfold evalBinIv; by_cases h : subI64Ok llo rhi && subI64Ok lhi rlo
        · simp only [h, ↓reduceIte, IntIv.isValid]
          simp only [Bool.and_eq_true] at h
          have h1 := (subI64Ok_iff ⟨hlmin, Int.le_trans hlle hlmax⟩ ⟨Int.le_trans hrmin hrle, hrmax⟩).mp h.1
          have h2 := (subI64Ok_iff ⟨Int.le_trans hlmin hlle, hlmax⟩ ⟨hrmin, Int.le_trans hrle hrmax⟩).mp h.2
          exact ⟨h1.1, by omega, h2.2⟩
        · simp [h, IntIv.isValid]
      | mul =>
        unfold evalBinIv; dsimp only
        by_cases h : fitsI64Bool (llo * rlo) && fitsI64Bool (llo * rhi) &&
                     fitsI64Bool (lhi * rlo) && fitsI64Bool (lhi * rhi)
        · simp only [h, ↓reduceIte, IntIv.isValid]
          simp only [Bool.and_eq_true] at h
          have h1 := (fitsI64Bool_eq_true_iff _).mp h.1.1.1
          have h2 := (fitsI64Bool_eq_true_iff _).mp h.1.1.2
          have h3 := (fitsI64Bool_eq_true_iff _).mp h.1.2
          have h4 := (fitsI64Bool_eq_true_iff _).mp h.2
          rcases h1 with ⟨a1, b1⟩; rcases h2 with ⟨a2, b2⟩
          rcases h3 with ⟨a3, b3⟩; rcases h4 with ⟨a4, b4⟩
          unfold min4 max4; omega
        · simp [h, IntIv.isValid]
      | eucDiv =>
        unfold evalBinIv; by_cases h : 0 ≤ llo ∧ 0 < rlo
        · simp only [h, IntIv.isValid]
          have hq0 : 0 ≤ llo / rhi := Int.ediv_nonneg h.1 (by omega)
          have hqle1 := ediv_le_ediv_of_le_right h.1 h.2 hrle
          have hqle2 := ediv_le_ediv_of_le_left hlle h.2
          have hqmax : lhi / rlo ≤ lhi := ediv_le_self_of_nonneg_pos (by omega) h.2
          have hmin : I64_MIN ≤ 0 := by decide
          exact ⟨Int.le_trans hmin hq0, Int.le_trans hqle1 hqle2, Int.le_trans hqmax hlmax⟩
        · simp [h, IntIv.isValid]
      | eucMod =>
        unfold evalBinIv; by_cases h : 0 < rlo
        · simp only [h, decide_true, ↓reduceIte, IntIv.isValid]
          unfold I64_MIN I64_MAX at *; omega
        · simp [h, IntIv.isValid]

/-- Universal soundness of `evalBinIv`: encloses exact mathematical `evalArithOp`. -/
theorem evalBinIv_sound (op : BinArithOp) {l r : IntIv} {x y : Int}
    (hl : l.isValid) (hr : r.isValid) (hx : l.contains x) (hy : r.contains y) :
    (evalBinIv op l r).contains (evalArithOp op x y) := by
  cases l with
  | top => trivial
  | fin llo lhi =>
    cases r with
    | top => trivial
    | fin rlo rhi =>
      rcases hl with ⟨_, hlle, _⟩; rcases hr with ⟨_, hrle, _⟩
      rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
      cases op with
      | add =>
        unfold evalBinIv evalArithOp; by_cases h : addI64Ok llo rlo && addI64Ok lhi rhi
        · simp only [h, ↓reduceIte, IntIv.contains]; omega
        · simp [h, IntIv.contains]
      | sub =>
        unfold evalBinIv evalArithOp; by_cases h : subI64Ok llo rhi && subI64Ok lhi rlo
        · simp only [h, ↓reduceIte, IntIv.contains]; omega
        · simp [h, IntIv.contains]
      | mul =>
        unfold evalBinIv evalArithOp; dsimp only
        by_cases h : fitsI64Bool (llo * rlo) && fitsI64Bool (llo * rhi) &&
                     fitsI64Bool (lhi * rlo) && fitsI64Bool (lhi * rhi)
        · simp only [h, ↓reduceIte, IntIv.contains]; exact mul_in_corners hx0 hx1 hy0 hy1
        · simp [h, IntIv.contains]
      | eucDiv =>
        unfold evalBinIv evalArithOp; by_cases h : 0 ≤ llo ∧ 0 < rlo
        · simp only [h, IntIv.contains]
          have h1 := ediv_le_ediv_of_le_right h.1 (by omega) hy1
          have h2 : llo / y ≤ x / y := ediv_le_ediv_of_le_left hx0 (by omega : 0 < y)
          have h3 : x / y ≤ x / rlo := ediv_le_ediv_of_le_right (by omega : 0 ≤ x) h.2 hy0
          have h4 := ediv_le_ediv_of_le_left hx1 h.2
          exact ⟨Int.le_trans h1 h2, Int.le_trans h3 h4⟩
        · simp [h, IntIv.contains]
      | eucMod =>
        unfold evalBinIv evalArithOp; by_cases h : 0 < rlo
        · simp only [h, decide_true, ↓reduceIte, IntIv.contains]
          have hm0 : 0 ≤ x % y := Int.emod_nonneg x (by omega)
          have hm1 : x % y < y := Int.emod_lt_of_pos x (by omega)
          omega
        · simp [h, IntIv.contains]

/-- Bounded `evalBinIv` guarantees the exact result fits in signed `i64` with zero wraparound. -/
theorem evalBinIv_bounded_fitsI64 (op : BinArithOp) {l r : IntIv} {x y lo hi : Int}
    (hl : l.isValid) (hr : r.isValid) (hx : l.contains x) (hy : r.contains y)
    (hb : evalBinIv op l r = .fin lo hi) :
    fitsI64 (evalArithOp op x y) ∧ wrapI64 (evalArithOp op x y) = evalArithOp op x y := by
  have hv := evalBinIv_valid op hl hr
  have hc := evalBinIv_sound op hl hr hx hy
  rw [hb] at hv hc
  have hf := IntIv.contains_fitsI64 hv hc
  exact ⟨hf, wrapI64_eq_self hf⟩
theorem evalNegIv_valid {iv : IntIv} (hv : iv.isValid) : (evalNegIv iv).isValid := by
  cases iv with
  | top => trivial
  | fin lo hi =>
    rcases hv with ⟨hmin, hle, hmax⟩
    unfold evalNegIv; by_cases h : I64_MIN < lo
    · simp only [h, decide_true, ↓reduceIte, IntIv.isValid]; unfold I64_MIN I64_MAX at *; omega
    · simp [h, IntIv.isValid]
theorem evalNegIv_sound {iv : IntIv} {x : Int} (hc : iv.contains x) :
    (evalNegIv iv).contains (-x) := by
  cases iv with
  | top => trivial
  | fin lo hi =>
    rcases hc with ⟨hlo, hhi⟩
    unfold evalNegIv; by_cases h : I64_MIN < lo
    · simp only [h, decide_true, ↓reduceIte, IntIv.contains]; omega
    · simp [h, IntIv.contains]
theorem evalNegIv_bounded_fitsI64 {iv : IntIv} {x lo hi : Int}
    (hv : iv.isValid) (hc : iv.contains x) (hb : evalNegIv iv = .fin lo hi) :
    fitsI64 (-x) ∧ wrapI64 (-x) = -x := by
  have hv' := evalNegIv_valid hv
  have hc' := evalNegIv_sound hc
  rw [hb] at hv' hc'
  have hf := IntIv.contains_fitsI64 hv' hc'
  exact ⟨hf, wrapI64_eq_self hf⟩

/-! ============================================================================
    PART 2: S34 `@cryptosafe` TAINT LATTICE, EXPRESSIONS, CHECKER, & LOWERING
    ============================================================================ -/

/-- Information-flow security taint lattice (`#pub ⊑ #secret`). -/
inductive Taint where
  | pub | secret
  deriving DecidableEq, Repr
def Taint.join : Taint → Taint → Taint
  | .pub, .pub => .pub
  | _, _       => .secret
theorem Taint.join_comm (a b : Taint) : a.join b = b.join a := by cases a <;> cases b <;> rfl
theorem Taint.join_assoc (a b c : Taint) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem Taint.join_idem (a : Taint) : a.join a = a := by cases a <;> rfl
theorem Taint.join_eq_pub_iff (a b : Taint) : a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [Taint.join]
theorem Taint.join_eq_secret_iff (a b : Taint) : a.join b = .secret ↔ a = .secret ∨ b = .secret := by
  cases a <;> cases b <;> simp [Taint.join]
abbrev VarId := Nat

/-- Static metadata tracked per binding (mirrors `StaticTypeMeta` in `static_facets.zed`). -/
structure StaticMeta where
  taint            : Taint
  iv               : IntIv
  hasExplicitRange : Bool
  deriving DecidableEq, Repr
abbrev StaticEnv := VarId → StaticMeta
abbrev ConcreteEnv := VarId → Int

/-- Environment soundness: every variable's static interval is valid and contains its runtime value. -/
def EnvSound (senv : StaticEnv) (cenv : ConcreteEnv) : Prop :=
  ∀ x : VarId, (senv x).iv.isValid ∧ (senv x).iv.contains (cenv x)

/-- Cryptographic low-equivalence: two concrete environments agree on all public variables. -/
def LowEquiv (senv : StaticEnv) (c1 c2 : ConcreteEnv) : Prop :=
  ∀ x : VarId, (senv x).taint = .pub → c1 x = c2 x
theorem LowEquiv.refl (senv : StaticEnv) (c : ConcreteEnv) : LowEquiv senv c c := fun _ _ => rfl
theorem LowEquiv.symm {senv : StaticEnv} {c1 c2 : ConcreteEnv} (h : LowEquiv senv c1 c2) :
    LowEquiv senv c2 c1 := fun x hp => (h x hp).symm
theorem LowEquiv.trans {senv : StaticEnv} {c1 c2 c3 : ConcreteEnv}
    (h12 : LowEquiv senv c1 c2) (h23 : LowEquiv senv c2 c3) :
    LowEquiv senv c1 c3 := fun x hp => Eq.trans (h12 x hp) (h23 x hp)

/-- Expression language covering literals, variables, unary negation, binary arithmetic,
    branching `if`, and compound `match` expressions. -/
inductive CsExpr where
  | lit (z : Int)
  | var (x : VarId)
  | neg (e : CsExpr)
  | bin (op : BinArithOp) (lhs rhs : CsExpr)
  | ifExpr (cond : CsExpr) (thenB elseB : CsExpr)
  | matchExpr (sel : CsExpr) (arms : List CsExpr)
  deriving Repr

/-- Full AST node count. -/
def astSize : CsExpr → Nat
  | .lit _            => 1
  | .var _            => 1
  | .neg e            => 1 + astSize e
  | .bin _ l r        => 1 + astSize l + astSize r
  | .ifExpr c t f     => 1 + astSize c + astSize t + astSize f
  | .matchExpr s arms => 1 + astSize s + astSizeList arms
where
  astSizeList : List CsExpr → Nat
    | []      => 0
    | a :: as => astSize a + astSizeList as

/-- Interval-evaluation AST node count (subexpressions visited by `evalCsIv`). -/
def ivAstSize : CsExpr → Nat
  | .lit _            => 1
  | .var _            => 1
  | .neg e            => 1 + ivAstSize e
  | .bin _ l r        => 1 + ivAstSize l + ivAstSize r
  | .ifExpr _ t f     => 1 + ivAstSize t + ivAstSize f
  | .matchExpr _ arms => 1 + ivAstSizeList arms
where
  ivAstSizeList : List CsExpr → Nat
    | []      => 0
    | a :: as => ivAstSize a + ivAstSizeList as
theorem astSize_mem_lt {xs : List CsExpr} {a : CsExpr} (h : a ∈ xs) :
    astSize a ≤ astSize.astSizeList xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => simp [astSize.astSizeList]
    | tail _ ht => have := ih ht; simp [astSize.astSizeList]; omega
theorem ivAstSize_le_astSize : ∀ e : CsExpr, ivAstSize e ≤ astSize e := by
  intro e
  match e with
  | .lit _ => exact Nat.le_refl 1
  | .var _ => exact Nat.le_refl 1
  | .neg e1 => have h := ivAstSize_le_astSize e1; simp [ivAstSize, astSize]; omega
  | .bin _ l r =>
    have hl := ivAstSize_le_astSize l; have hr := ivAstSize_le_astSize r
    simp [ivAstSize, astSize]; omega
  | .ifExpr c t f =>
    have ht := ivAstSize_le_astSize t; have hf := ivAstSize_le_astSize f
    simp [ivAstSize, astSize]; omega
  | .matchExpr s arms =>
    have hlist : ∀ xs : List CsExpr,
        (∀ a ∈ xs, ivAstSize a ≤ astSize a) →
        ivAstSize.ivAstSizeList xs ≤ astSize.astSizeList xs := by
      intro xs hxs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons y ys ih =>
        have hy := hxs y (List.Mem.head ys)
        have hys := ih (fun a hm => hxs a (List.Mem.tail y hm))
        simp [ivAstSize.ivAstSizeList, astSize.astSizeList]; omega
    have hl := hlist arms (fun a hm => ivAstSize_le_astSize a)
    simp [ivAstSize, astSize]; omega
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize] at *; omega)

/-- Static taint inference over `CsExpr`. -/
def inferTaint (senv : StaticEnv) : CsExpr → Taint
  | .lit _            => .pub
  | .var x            => (senv x).taint
  | .neg e            => inferTaint senv e
  | .bin _ l r        => (inferTaint senv l).join (inferTaint senv r)
  | .ifExpr c t f     => ((inferTaint senv c).join (inferTaint senv t)).join (inferTaint senv f)
  | .matchExpr s arms => (inferTaint senv s).join (inferTaintList senv arms)
where
  inferTaintList (senv : StaticEnv) : List CsExpr → Taint
    | []      => .pub
    | a :: as => (inferTaint senv a).join (inferTaintList senv as)

/-- Exact mathematical reference evaluator over arbitrary-precision `Int` (structurally
    recursive so `decide` reduces concrete examples directly in the kernel). -/
def evalExact (cenv : ConcreteEnv) : CsExpr → Int
  | .lit z            => z
  | .var x            => cenv x
  | .neg e            => -(evalExact cenv e)
  | .bin op l r       => evalArithOp op (evalExact cenv l) (evalExact cenv r)
  | .ifExpr c t f     => if evalExact cenv c ≠ 0 then evalExact cenv t else evalExact cenv f
  | .matchExpr s arms =>
    match arms with
    | [] => 0
    | a0 :: rest =>
      evalExactArm cenv (a0 :: rest) ((evalExact cenv s).toNat % (a0 :: rest).length)
where
  evalExactArm (cenv : ConcreteEnv) : List CsExpr → Nat → Int
    | [], _          => 0
    | a :: _, 0      => evalExact cenv a
    | _ :: as, n + 1 => evalExactArm cenv as n

/-- Static 64-bit interval evaluator using single-visit linear-time `match` arm fold (`S35`). -/
def evalCsIv (senv : StaticEnv) : CsExpr → IntIv
  | .lit z            => mkSingletonIv z
  | .var x            => (senv x).iv
  | .neg e            => evalNegIv (evalCsIv senv e)
  | .bin op l r       => evalBinIv op (evalCsIv senv l) (evalCsIv senv r)
  | .ifExpr _ t f     => joinIv (evalCsIv senv t) (evalCsIv senv f)
  | .matchExpr _ arms =>
    match arms with
    | []         => .top
    | a0 :: rest => evalCsIvArms senv (evalCsIv senv a0) rest
where
  evalCsIvArms (senv : StaticEnv) (acc : IntIv) : List CsExpr → IntIv
    | []      => acc
    | a :: as =>
      if acc.isBounded then
        evalCsIvArms senv (joinIv acc (evalCsIv senv a)) as
      else .top
theorem evalCsIvArms_valid (senv : StaticEnv) (acc : IntIv) (arms : List CsExpr)
    (hacc : acc.isValid) (harms : ∀ a ∈ arms, (evalCsIv senv a).isValid) :
    (evalCsIv.evalCsIvArms senv acc arms).isValid := by
  induction arms generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
    unfold evalCsIv.evalCsIvArms; by_cases hb : acc.isBounded
    · simp only [hb, ↓reduceIte]
      exact ih _ (joinIv_valid hacc (harms a (List.Mem.head as)))
        (fun b hm => harms b (List.Mem.tail a hm))
    · simp [hb, IntIv.isValid]
theorem evalCsIvArms_contains_acc (senv : StaticEnv) (acc : IntIv) (arms : List CsExpr) (z : Int)
    (hz : acc.contains z) : (evalCsIv.evalCsIvArms senv acc arms).contains z := by
  induction arms generalizing acc with
  | nil => exact hz
  | cons a as ih =>
    unfold evalCsIv.evalCsIvArms; by_cases hb : acc.isBounded
    · simp only [hb, ↓reduceIte]; exact ih _ (joinIv_contains_left hz)
    · simp [hb, IntIv.contains]
theorem evalCsIvArms_contains_arm (senv : StaticEnv) (acc : IntIv) (arms : List CsExpr)
    {a : CsExpr} (hmem : a ∈ arms) {z : Int} (hz : (evalCsIv senv a).contains z) :
    (evalCsIv.evalCsIvArms senv acc arms).contains z := by
  induction arms generalizing acc with
  | nil => cases hmem
  | cons b bs ih =>
    unfold evalCsIv.evalCsIvArms; by_cases hb : acc.isBounded
    · simp only [hb, ↓reduceIte]
      cases hmem with
      | head => exact evalCsIvArms_contains_acc senv _ bs z (joinIv_contains_right hz)
      | tail _ htl => exact ih _ htl
    · simp [hb, IntIv.contains]
theorem evalExactArm_mem (cenv : ConcreteEnv) (arms : List CsExpr) (idx : Nat)
    (hlt : idx < arms.length) :
    ∃ a ∈ arms, evalExact.evalExactArm cenv arms idx = evalExact cenv a := by
  induction arms generalizing idx with
  | nil => simp at hlt
  | cons a as ih =>
    cases idx with
    | zero => exact ⟨a, List.Mem.head as, rfl⟩
    | succ n =>
      simp only [List.length_cons] at hlt
      rcases ih n (Nat.lt_of_succ_lt_succ hlt) with ⟨b, hm, heq⟩
      exact ⟨b, List.Mem.tail a hm, heq⟩

/-- Universal soundness of `evalCsIv`: valid and encloses exact `evalExact`. -/
theorem evalCsIv_sound {senv : StaticEnv} {cenv : ConcreteEnv} (hs : EnvSound senv cenv) :
    ∀ e : CsExpr, (evalCsIv senv e).isValid ∧ (evalCsIv senv e).contains (evalExact cenv e) := by
  intro e
  match e with
  | .lit z => exact ⟨mkSingletonIv_valid z, mkSingletonIv_contains z⟩
  | .var x => exact hs x
  | .neg e1 =>
    have ih := evalCsIv_sound hs e1
    exact ⟨evalNegIv_valid ih.1, evalNegIv_sound ih.2⟩
  | .bin op l r =>
    have ihl := evalCsIv_sound hs l; have ihr := evalCsIv_sound hs r
    exact ⟨evalBinIv_valid op ihl.1 ihr.1, evalBinIv_sound op ihl.1 ihr.1 ihl.2 ihr.2⟩
  | .ifExpr c t f =>
    have iht := evalCsIv_sound hs t; have ihf := evalCsIv_sound hs f
    refine ⟨joinIv_valid iht.1 ihf.1, ?_⟩
    unfold evalCsIv evalExact; split
    · exact joinIv_contains_left iht.2
    · exact joinIv_contains_right ihf.2
  | .matchExpr s arms =>
    cases arms with
    | nil => exact ⟨trivial, trivial⟩
    | cons a0 rest =>
      have hvalid_all : ∀ a ∈ (a0 :: rest), (evalCsIv senv a).isValid ∧
          (evalCsIv senv a).contains (evalExact cenv a) := fun a hm => evalCsIv_sound hs a
      have hv0 := (hvalid_all a0 (List.Mem.head rest)).1
      have hvrest : ∀ a ∈ rest, (evalCsIv senv a).isValid :=
        fun a hm => (hvalid_all a (List.Mem.tail a0 hm)).1
      refine ⟨evalCsIvArms_valid senv (evalCsIv senv a0) rest hv0 hvrest, ?_⟩
      unfold evalCsIv evalExact; dsimp only
      have hmod : (evalExact cenv s).toNat % (a0 :: rest).length < (a0 :: rest).length :=
        Nat.mod_lt _ (by simp)
      rcases evalExactArm_mem cenv (a0 :: rest) _ hmod with ⟨a, hmem, heq⟩
      rw [heq]
      have ha_c := (hvalid_all a hmem).2
      cases hmem with
      | head => exact evalCsIvArms_contains_acc senv _ rest _ ha_c
      | tail _ htl => exact evalCsIvArms_contains_arm senv _ rest htl ha_c
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize, astSize.astSizeList]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize, astSize.astSizeList] at *; omega)

/-- Public-invariance lemma: public expressions evaluate identically under `LowEquiv`. -/
theorem inferTaint_pub_invariant {senv : StaticEnv} {c1 c2 : ConcreteEnv}
    (hl : LowEquiv senv c1 c2) :
    ∀ e : CsExpr, inferTaint senv e = .pub → evalExact c1 e = evalExact c2 e := by
  intro e hp
  match e with
  | .lit _ => rfl
  | .var x => exact hl x hp
  | .neg e1 => unfold evalExact; rw [inferTaint_pub_invariant hl e1 hp]
  | .bin op l r =>
    unfold inferTaint at hp; rw [Taint.join_eq_pub_iff] at hp
    unfold evalExact; rw [inferTaint_pub_invariant hl l hp.1, inferTaint_pub_invariant hl r hp.2]
  | .ifExpr c t f =>
    unfold inferTaint at hp; rw [Taint.join_eq_pub_iff, Taint.join_eq_pub_iff] at hp
    unfold evalExact
    rw [inferTaint_pub_invariant hl c hp.1.1,
        inferTaint_pub_invariant hl t hp.1.2,
        inferTaint_pub_invariant hl f hp.2]
  | .matchExpr s [] => rfl
  | .matchExpr s (a0 :: rest) =>
    unfold inferTaint at hp; rw [Taint.join_eq_pub_iff] at hp
    have hs_eq := inferTaint_pub_invariant hl s hp.1
    unfold evalExact; dsimp only; rw [hs_eq]
    have hall : ∀ xs : List CsExpr, inferTaint.inferTaintList senv xs = .pub →
        ∀ a ∈ xs, inferTaint senv a = .pub := by
      intro xs hxs a ha
      induction xs with
      | nil => cases ha
      | cons y ys ihy =>
        unfold inferTaint.inferTaintList at hxs; rw [Taint.join_eq_pub_iff] at hxs
        cases ha with
        | head => exact hxs.1
        | tail _ ht => exact ihy hxs.2 ht
    have hdirect : ∀ (xs : List CsExpr) (idx : Nat),
        (∀ a ∈ xs, evalExact c1 a = evalExact c2 a) →
        evalExact.evalExactArm c1 xs idx = evalExact.evalExactArm c2 xs idx := by
      intro xs idx hxs
      induction xs generalizing idx with
      | nil => rfl
      | cons y ys ihy =>
        cases idx with
        | zero => exact hxs y (List.Mem.head ys)
        | succ n => exact ihy n (fun a hm => hxs a (List.Mem.tail y hm))
    apply hdirect (a0 :: rest) _
    intro a hm
    exact inferTaint_pub_invariant hl a (hall (a0 :: rest) hp.2 a hm)
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize, astSize.astSizeList]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize, astSize.astSizeList] at *; omega)

/-- Static `@cryptosafe` rejection diagnostics (mirrors `static_crypto.zed`). -/
inductive CsError where
  | secretDivMod | unboundedSecretInt | secretBranch | emptyMatch
  deriving DecidableEq, Repr

inductive CsCheckResult where
  | ok | err (e : CsError)
  deriving DecidableEq, Repr

/-- S34 `@cryptosafe` static verifier (`check_cs_binary`, `check_cs_unary`, `check_cs_if`):
    - Secret `div`/`mod` is rejected (`secretDivMod`).
    - Secret-dependent `if` condition or `match` selector is rejected (`secretBranch`).
    - Secret-tainted arithmetic REQUIRES a statically bounded 64-bit interval (`≠ .top`).
    - Public-tainted arithmetic is ALLOWED even when unbounded (routes to checked BigInt). -/
def checkCsExpr (senv : StaticEnv) : CsExpr → CsCheckResult
  | .lit _ => .ok
  | .var _ => .ok
  | .neg e =>
    match checkCsExpr senv e with
    | .err er => .err er
    | .ok =>
      if inferTaint senv e == .secret && !(evalNegIv (evalCsIv senv e)).isBounded then
        .err .unboundedSecretInt
      else .ok
  | .bin op l r =>
    match checkCsExpr senv l with
    | .err er => .err er
    | .ok =>
      match checkCsExpr senv r with
      | .err er => .err er
      | .ok =>
        let t := (inferTaint senv l).join (inferTaint senv r)
        if op.isDivOrMod && t == .secret then .err .secretDivMod
        else if t == .secret && !(evalBinIv op (evalCsIv senv l) (evalCsIv senv r)).isBounded then
          .err .unboundedSecretInt
        else .ok
  | .ifExpr c t f =>
    match checkCsExpr senv c with
    | .err er => .err er
    | .ok =>
      if inferTaint senv c == .secret then .err .secretBranch
      else match checkCsExpr senv t with
        | .err er => .err er
        | .ok => checkCsExpr senv f
  | .matchExpr s arms =>
    match checkCsExpr senv s with
    | .err er => .err er
    | .ok =>
      if inferTaint senv s == .secret then .err .secretBranch
      else match arms with
        | [] => .err .emptyMatch
        | _  => checkCsList senv arms
where
  checkCsList (senv : StaticEnv) : List CsExpr → CsCheckResult
    | []      => .ok
    | a :: as =>
      match checkCsExpr senv a with
      | .err er => .err er
      | .ok     => checkCsList senv as

/-- Arithmetic lowering mode selected by Stage 1 codegen (`lower_ops_ext.zed:155-166`). -/
inductive ArithLoweringMode where
  | inlineI64 | checkedBigInt
  deriving DecidableEq, Repr

/-- S34 lowering mode selector: bounded → `inlineI64`; unbounded public → `checkedBigInt`;
    unbounded secret inside `@cryptosafe` → `none` (fail-closed). -/
def selectLowering (inCryptosafe : Bool) (taintL taintR : Taint) (resIv : IntIv) :
    Option ArithLoweringMode :=
  if resIv.isBounded then some .inlineI64
  else if !inCryptosafe then some .checkedBigInt
  else if taintL == .pub && taintR == .pub then some .checkedBigInt
  else none
def selectUnaryLowering (inCryptosafe : Bool) (taint : Taint) (resIv : IntIv) :
    Option ArithLoweringMode :=
  if resIv.isBounded then some .inlineI64
  else if !inCryptosafe then some .checkedBigInt
  else if taint == .pub then some .checkedBigInt
  else none
theorem s34_public_unbounded_uses_checked_bigint :
    selectLowering true .pub .pub .top = some .checkedBigInt := rfl
theorem s34_secret_unbounded_refused (tL tR : Taint) (hsec : tL.join tR = .secret) :
    selectLowering true tL tR .top = none := by
  cases tL <;> cases tR <;> simp [Taint.join, selectLowering, IntIv.isBounded] at hsec ⊢
theorem s34_secret_bounded_uses_inline_i64 (tL tR : Taint) (lo hi : Int) :
    selectLowering true tL tR (.fin lo hi) = some .inlineI64 := rfl

/-- Hardware/runtime observable leakage event (side-channel model). -/
inductive ObsEvent where
  | ctOp (op : BinArithOp)
  | ctNeg
  | bigIntAlloc (op : BinArithOp) (overflowed : Bool)
  | bigIntNegAlloc (overflowed : Bool)
  | branchTaken (b : Bool)
  | matchArm (idx : Nat)
  deriving DecidableEq, Repr
abbrev Trace := List ObsEvent

/- S34 lowered machine evaluator inside `@cryptosafe` (structurally recursive via `mutual`
   so `decide` reduces concrete examples directly in the kernel). -/
mutual
  def evalS34 (senv : StaticEnv) (cenv : ConcreteEnv) : CsExpr → Option (Int × Trace)
    | .lit z => some (z, [])
    | .var x => some (cenv x, [])
    | .neg e =>
      match evalS34 senv cenv e with
      | none => none
      | some (v, tr) =>
        match selectUnaryLowering true (inferTaint senv e) (evalNegIv (evalCsIv senv e)) with
        | none => none
        | some .inlineI64 => some (wrapI64 (-v), tr ++ [.ctNeg])
        | some .checkedBigInt => some (-v, tr ++ [.bigIntNegAlloc (!fitsI64Bool (-v))])
    | .bin op l r =>
      match evalS34 senv cenv l with
      | none => none
      | some (vl, trL) =>
        match evalS34 senv cenv r with
        | none => none
        | some (vr, trR) =>
          let resIv := evalBinIv op (evalCsIv senv l) (evalCsIv senv r)
          let exactRes := evalArithOp op vl vr
          match selectLowering true (inferTaint senv l) (inferTaint senv r) resIv with
          | none => none
          | some .inlineI64 => some (wrapI64 exactRes, trL ++ trR ++ [.ctOp op])
          | some .checkedBigInt =>
            some (exactRes, trL ++ trR ++ [.bigIntAlloc op (!fitsI64Bool exactRes)])
    | .ifExpr c t f =>
      match evalS34 senv cenv c with
      | none => none
      | some (vc, trC) =>
        if decide (vc ≠ 0) then
          match evalS34 senv cenv t with
          | none => none
          | some (vt, trT) => some (vt, trC ++ [.branchTaken true] ++ trT)
        else
          match evalS34 senv cenv f with
          | none => none
          | some (vf, trF) => some (vf, trC ++ [.branchTaken false] ++ trF)
    | .matchExpr s arms =>
      match evalS34 senv cenv s with
      | none => none
      | some (vs, trS) =>
        if arms.isEmpty then none
        else
          let idx := vs.toNat % arms.length
          match evalS34Arm senv cenv arms idx with
          | none => none
          | some (va, trA) => some (va, trS ++ [.matchArm idx] ++ trA)
  def evalS34Arm (senv : StaticEnv) (cenv : ConcreteEnv) :
      List CsExpr → Nat → Option (Int × Trace)
    | [], _          => none
    | a :: _, 0      => evalS34 senv cenv a
    | _ :: as, n + 1 => evalS34Arm senv cenv as n
end
theorem checkCsList_ok_mem {senv : StaticEnv} {arms : List CsExpr}
    (hok : checkCsExpr.checkCsList senv arms = .ok) :
    ∀ a ∈ arms, checkCsExpr senv a = .ok := by
  induction arms with
  | nil => intro a h; cases h
  | cons y ys ih =>
    unfold checkCsExpr.checkCsList at hok
    cases hy : checkCsExpr senv y with
    | err er => simp [hy] at hok
    | ok =>
      simp only [hy] at hok
      intro a hm
      cases hm with
      | head => exact hy
      | tail _ ht => exact ih hok a ht

/-- **S34 Universal Exactness & Fault-Freedom Theorem (`s34_checked_no_fault_and_exact`)**:
    Every `@cryptosafe` expression accepted by `checkCsExpr` evaluates under `evalS34`
    without fault to the exact mathematical integer `evalExact cenv e`. -/
theorem s34_checked_no_fault_and_exact {senv : StaticEnv} {cenv : ConcreteEnv}
    (hs : EnvSound senv cenv) :
    ∀ e : CsExpr, checkCsExpr senv e = .ok →
      ∃ tr : Trace, evalS34 senv cenv e = some (evalExact cenv e, tr) := by
  intro e hok
  match e with
  | .lit z => exact ⟨[], rfl⟩
  | .var x => exact ⟨[], rfl⟩
  | .neg e1 =>
    unfold checkCsExpr at hok
    cases hc1 : checkCsExpr senv e1 with
    | err er => simp [hc1] at hok
    | ok =>
      simp only [hc1] at hok
      rcases s34_checked_no_fault_and_exact hs e1 hc1 with ⟨tr1, he1⟩
      unfold evalS34; rw [he1]; dsimp only
      have hiv := evalCsIv_sound hs e1
      cases hres : evalNegIv (evalCsIv senv e1) with
      | fin lo hi =>
        have hfit := evalNegIv_bounded_fitsI64 hiv.1 hiv.2 hres
        simp only [selectUnaryLowering, IntIv.isBounded, ↓reduceIte]
        exact ⟨tr1 ++ [.ctNeg], by simp [evalExact, hfit.2]⟩
      | top =>
        cases ht : inferTaint senv e1 with
        | secret => simp [ht, hres, IntIv.isBounded] at hok
        | pub =>
          simp only [selectUnaryLowering, IntIv.isBounded, beq_self_eq_true,
                     Bool.false_eq_true, ↓reduceIte, Bool.not_true]
          exact ⟨tr1 ++ [.bigIntNegAlloc (!fitsI64Bool (-evalExact cenv e1))], rfl⟩
  | .bin op l r =>
    unfold checkCsExpr at hok
    cases hcl : checkCsExpr senv l with
    | err er => simp [hcl] at hok
    | ok =>
      simp only [hcl] at hok
      cases hcr : checkCsExpr senv r with
      | err er => simp [hcr] at hok
      | ok =>
        simp only [hcr] at hok
        rcases s34_checked_no_fault_and_exact hs l hcl with ⟨trL, hel⟩
        rcases s34_checked_no_fault_and_exact hs r hcr with ⟨trR, her⟩
        unfold evalS34; rw [hel, her]; dsimp only
        have hivL := evalCsIv_sound hs l; have hivR := evalCsIv_sound hs r
        cases hres : evalBinIv op (evalCsIv senv l) (evalCsIv senv r) with
        | fin lo hi =>
          have hfit := evalBinIv_bounded_fitsI64 op hivL.1 hivR.1 hivL.2 hivR.2 hres
          simp only [selectLowering, IntIv.isBounded, ↓reduceIte]
          exact ⟨trL ++ trR ++ [.ctOp op], by simp [evalExact, hfit.2]⟩
        | top =>
          cases htL : inferTaint senv l with
          | secret =>
            simp only [htL, Taint.join, beq_self_eq_true, Bool.and_true, hres,
                       IntIv.isBounded, Bool.not_false] at hok
            split at hok <;> simp at hok
          | pub =>
            cases htR : inferTaint senv r with
            | secret =>
              simp only [htL, htR, Taint.join, beq_self_eq_true, Bool.and_true, hres,
                         IntIv.isBounded, Bool.not_false] at hok
              split at hok <;> simp at hok
            | pub =>
              simp only [selectLowering, IntIv.isBounded, beq_self_eq_true,
                         Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
              exact ⟨trL ++ trR ++ [.bigIntAlloc op (!fitsI64Bool (evalArithOp op (evalExact cenv l) (evalExact cenv r)))], rfl⟩
  | .ifExpr c t f =>
    unfold checkCsExpr at hok
    cases hcc : checkCsExpr senv c with
    | err er => simp [hcc] at hok
    | ok =>
      simp only [hcc] at hok
      by_cases hcs : inferTaint senv c == .secret
      · simp [hcs] at hok
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hok
        cases hct : checkCsExpr senv t with
        | err er => simp [hct] at hok
        | ok =>
          simp only [hct] at hok
          rcases s34_checked_no_fault_and_exact hs c hcc with ⟨trC, hec⟩
          rcases s34_checked_no_fault_and_exact hs t hct with ⟨trT, het⟩
          rcases s34_checked_no_fault_and_exact hs f hok with ⟨trF, hef⟩
          unfold evalS34 evalExact; rw [hec]; dsimp only; by_cases hnz : evalExact cenv c ≠ 0
          · exact ⟨trC ++ [.branchTaken true] ++ trT, by simp [hnz, het]⟩
          · exact ⟨trC ++ [.branchTaken false] ++ trF, by simp [hnz, hef]⟩
  | .matchExpr s [] =>
    unfold checkCsExpr at hok
    cases hcs : checkCsExpr senv s with
    | err er => simp [hcs] at hok
    | ok =>
      simp only [hcs] at hok
      by_cases hsec : inferTaint senv s == .secret <;> simp [hsec] at hok
  | .matchExpr s (a0 :: rest) =>
    unfold checkCsExpr at hok
    cases hcs : checkCsExpr senv s with
    | err er => simp [hcs] at hok
    | ok =>
      simp only [hcs] at hok
      by_cases hsec : inferTaint senv s == .secret
      · simp [hsec] at hok
      · simp only [hsec, Bool.false_eq_true, ↓reduceIte] at hok
        rcases s34_checked_no_fault_and_exact hs s hcs with ⟨trS, hes⟩
        have hall := checkCsList_ok_mem hok
        unfold evalS34 evalExact; rw [hes]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hmod : (evalExact cenv s).toNat % (a0 :: rest).length < (a0 :: rest).length :=
          Nat.mod_lt _ (by simp)
        have harm : ∀ (xs : List CsExpr) (idx : Nat), idx < xs.length →
            (∀ a ∈ xs, ∃ tr, evalS34 senv cenv a = some (evalExact cenv a, tr)) →
            ∃ trA, evalS34Arm senv cenv xs idx =
                   some (evalExact.evalExactArm cenv xs idx, trA) := by
          intro xs idx hlt hxs
          induction xs generalizing idx with
          | nil => simp at hlt
          | cons y ys ihy =>
            cases idx with
            | zero => exact hxs y (List.Mem.head ys)
            | succ n =>
              simp only [List.length_cons] at hlt
              exact ihy n (Nat.lt_of_succ_lt_succ hlt) (fun a hm => hxs a (List.Mem.tail y hm))
        rcases harm (a0 :: rest) _ hmod
          (fun a hm => s34_checked_no_fault_and_exact hs a (hall a hm)) with ⟨trA, hA⟩
        rw [hA]
        exact ⟨trS ++ [.matchArm ((evalExact cenv s).toNat % (a0 :: rest).length)] ++ trA, rfl⟩
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize, astSize.astSizeList]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize, astSize.astSizeList] at *; omega)

/-- **S34 Constant-Time / Zero-Secret-Leakage Non-Interference Theorem
    (`s34_constant_time_noninterference`)**:
    For EVERY `@cryptosafe` expression accepted by `checkCsExpr`, observable traces
    (including checked BigInt allocations on public operands) are 100% IDENTICAL across
    all `LowEquiv` concrete environments! -/
theorem s34_constant_time_noninterference {senv : StaticEnv} {c1 c2 : ConcreteEnv}
    (hs1 : EnvSound senv c1) (hs2 : EnvSound senv c2) (hl : LowEquiv senv c1 c2) :
    ∀ e : CsExpr, checkCsExpr senv e = .ok →
      (evalS34 senv c1 e).map Prod.snd = (evalS34 senv c2 e).map Prod.snd := by
  intro e hok
  match e with
  | .lit _ => rfl
  | .var _ => rfl
  | .neg e1 =>
    unfold checkCsExpr at hok
    cases hc1 : checkCsExpr senv e1 with
    | err er => simp [hc1] at hok
    | ok =>
      simp only [hc1] at hok
      rcases s34_checked_no_fault_and_exact hs1 e1 hc1 with ⟨tr1, he1⟩
      rcases s34_checked_no_fault_and_exact hs2 e1 hc1 with ⟨tr2, he2⟩
      have htr := s34_constant_time_noninterference hs1 hs2 hl e1 hc1
      rw [he1, he2] at htr; simp only [Option.map_some, Option.some.injEq] at htr
      unfold evalS34; rw [he1, he2]; dsimp only
      cases hres : evalNegIv (evalCsIv senv e1) with
      | fin lo hi =>
        simp only [selectUnaryLowering, IntIv.isBounded, ↓reduceIte, Option.map_some, htr]
      | top =>
        cases ht : inferTaint senv e1 with
        | secret => simp [ht, hres, IntIv.isBounded] at hok
        | pub =>
          have hval := inferTaint_pub_invariant hl e1 ht
          simp only [selectUnaryLowering, IntIv.isBounded, beq_self_eq_true,
                     Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.map_some, htr, hval]
  | .bin op l r =>
    unfold checkCsExpr at hok
    cases hcl : checkCsExpr senv l with
    | err er => simp [hcl] at hok
    | ok =>
      simp only [hcl] at hok
      cases hcr : checkCsExpr senv r with
      | err er => simp [hcr] at hok
      | ok =>
        simp only [hcr] at hok
        rcases s34_checked_no_fault_and_exact hs1 l hcl with ⟨trL1, hel1⟩
        rcases s34_checked_no_fault_and_exact hs2 l hcl with ⟨trL2, hel2⟩
        rcases s34_checked_no_fault_and_exact hs1 r hcr with ⟨trR1, her1⟩
        rcases s34_checked_no_fault_and_exact hs2 r hcr with ⟨trR2, her2⟩
        have htrL := s34_constant_time_noninterference hs1 hs2 hl l hcl
        have htrR := s34_constant_time_noninterference hs1 hs2 hl r hcr
        rw [hel1, hel2] at htrL; rw [her1, her2] at htrR
        simp only [Option.map_some, Option.some.injEq] at htrL htrR
        unfold evalS34; rw [hel1, hel2, her1, her2]; dsimp only
        cases hres : evalBinIv op (evalCsIv senv l) (evalCsIv senv r) with
        | fin lo hi =>
          simp only [selectLowering, IntIv.isBounded, ↓reduceIte, Option.map_some, htrL, htrR]
        | top =>
          cases htL : inferTaint senv l with
          | secret =>
            simp only [htL, Taint.join, beq_self_eq_true, Bool.and_true, hres,
                       IntIv.isBounded, Bool.not_false] at hok
            split at hok <;> simp at hok
          | pub =>
            cases htR : inferTaint senv r with
            | secret =>
              simp only [htL, htR, Taint.join, beq_self_eq_true, Bool.and_true, hres,
                         IntIv.isBounded, Bool.not_false] at hok
              split at hok <;> simp at hok
            | pub =>
              have hvalL := inferTaint_pub_invariant hl l htL
              have hvalR := inferTaint_pub_invariant hl r htR
              simp only [selectLowering, IntIv.isBounded, beq_self_eq_true,
                         Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
                         Option.map_some, htrL, htrR, hvalL, hvalR]
  | .ifExpr c t f =>
    unfold checkCsExpr at hok
    cases hcc : checkCsExpr senv c with
    | err er => simp [hcc] at hok
    | ok =>
      simp only [hcc] at hok
      cases hctaint : inferTaint senv c with
      | secret => simp [hctaint] at hok
      | pub =>
        simp only [hctaint] at hok
        have hns : (Taint.pub == Taint.secret) = false := rfl
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hok
        cases hct : checkCsExpr senv t with
        | err er => simp [hct] at hok
        | ok =>
          simp only [hct] at hok
          rcases s34_checked_no_fault_and_exact hs1 c hcc with ⟨trC1, hec1⟩
          rcases s34_checked_no_fault_and_exact hs2 c hcc with ⟨trC2, hec2⟩
          have htrC := s34_constant_time_noninterference hs1 hs2 hl c hcc
          rw [hec1, hec2] at htrC; simp only [Option.map_some, Option.some.injEq] at htrC
          have hvalC := inferTaint_pub_invariant hl c hctaint
          unfold evalS34; rw [hec1, hec2, hvalC, htrC]; dsimp only
          by_cases hnz : evalExact c2 c ≠ 0
          · rcases s34_checked_no_fault_and_exact hs1 t hct with ⟨trT1, het1⟩
            rcases s34_checked_no_fault_and_exact hs2 t hct with ⟨trT2, het2⟩
            have htrT := s34_constant_time_noninterference hs1 hs2 hl t hct
            rw [het1, het2] at htrT; simp only [Option.map_some, Option.some.injEq] at htrT
            simp [hnz, het1, het2, htrT]
          · rcases s34_checked_no_fault_and_exact hs1 f hok with ⟨trF1, hef1⟩
            rcases s34_checked_no_fault_and_exact hs2 f hok with ⟨trF2, hef2⟩
            have htrF := s34_constant_time_noninterference hs1 hs2 hl f hok
            rw [hef1, hef2] at htrF; simp only [Option.map_some, Option.some.injEq] at htrF
            simp [hnz, hef1, hef2, htrF]
  | .matchExpr s [] =>
    unfold checkCsExpr at hok
    cases hcs : checkCsExpr senv s with
    | err er => simp [hcs] at hok
    | ok =>
      simp only [hcs] at hok
      by_cases hsec : inferTaint senv s == .secret <;> simp [hsec] at hok
  | .matchExpr s (a0 :: rest) =>
    unfold checkCsExpr at hok
    cases hcs : checkCsExpr senv s with
    | err er => simp [hcs] at hok
    | ok =>
      simp only [hcs] at hok
      cases hstaint : inferTaint senv s with
      | secret => simp [hstaint] at hok
      | pub =>
        simp only [hstaint] at hok
        have hns : (Taint.pub == Taint.secret) = false := rfl
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hok
        rcases s34_checked_no_fault_and_exact hs1 s hcs with ⟨trS1, hes1⟩
        rcases s34_checked_no_fault_and_exact hs2 s hcs with ⟨trS2, hes2⟩
        have htrS := s34_constant_time_noninterference hs1 hs2 hl s hcs
        rw [hes1, hes2] at htrS; simp only [Option.map_some, Option.some.injEq] at htrS
        have hvalS := inferTaint_pub_invariant hl s hstaint
        have hall := checkCsList_ok_mem hok
        unfold evalS34; rw [hes1, hes2, hvalS, htrS]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hmod : (evalExact c2 s).toNat % (a0 :: rest).length < (a0 :: rest).length :=
          Nat.mod_lt _ (by simp)
        have harm_ni : ∀ (xs : List CsExpr) (idx : Nat), idx < xs.length →
            (∀ a ∈ xs, (evalS34 senv c1 a).map Prod.snd = (evalS34 senv c2 a).map Prod.snd ∧
                       ∃ v1 v2 tr1 tr2, evalS34 senv c1 a = some (v1, tr1) ∧
                                        evalS34 senv c2 a = some (v2, tr2)) →
            ∃ v1 v2 trA, evalS34Arm senv c1 xs idx = some (v1, trA) ∧
                         evalS34Arm senv c2 xs idx = some (v2, trA) := by
          intro xs idx hlt hxs
          induction xs generalizing idx with
          | nil => simp at hlt
          | cons y ys ihy =>
            cases idx with
            | zero =>
              rcases hxs y (List.Mem.head ys) with ⟨hni, v1, v2, tr1, tr2, h1, h2⟩
              rw [h1, h2] at hni; simp only [Option.map_some, Option.some.injEq] at hni
              rw [hni] at h1; exact ⟨v1, v2, tr2, h1, h2⟩
            | succ n =>
              simp only [List.length_cons] at hlt
              exact ihy n (Nat.lt_of_succ_lt_succ hlt) (fun a hm => hxs a (List.Mem.tail y hm))
        rcases harm_ni (a0 :: rest) _ hmod (fun a hm => by
          have hoka := hall a hm
          have hni := s34_constant_time_noninterference hs1 hs2 hl a hoka
          rcases s34_checked_no_fault_and_exact hs1 a hoka with ⟨tr1, h1⟩
          rcases s34_checked_no_fault_and_exact hs2 a hoka with ⟨tr2, h2⟩
          exact ⟨hni, evalExact c1 a, evalExact c2 a, tr1, tr2, h1, h2⟩) with ⟨v1, v2, trA, hA1, hA2⟩
        rw [hA1, hA2]; rfl
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize, astSize.astSizeList]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize, astSize.astSizeList] at *; omega)

/-! ============================================================================
    PART 3: S32 PRIMED LOOP VARIABLE WIDENING SOUNDNESS
    ============================================================================ -/

/-- Models a loop `initial` binding with optional explicit range annotation (`int with range`)
    and optional primed update (`x' = updateExpr`). -/
structure LoopInitBind where
  name          : VarId
  taint         : Taint
  explicitRange : Option IntIv
  initExpr      : CsExpr
  isPrimed      : Bool
  updateExpr    : Option CsExpr
  deriving Repr
def updateStaticEnv (senv : StaticEnv) (x : VarId) (m : StaticMeta) : StaticEnv :=
  fun y => if y == x then m else senv y
def updateConcreteEnv (cenv : ConcreteEnv) (x : VarId) (v : Int) : ConcreteEnv :=
  fun y => if y == x then v else cenv y

/-- **S32 Sound Loop-Variable Binding Rule**:
    Primed loop variables without an explicit range widen to `.top` instead of pinning to
    `evalCsIv senv initExpr`. -/
def bindLoopVarS32 (senv : StaticEnv) (b : LoopInitBind) : StaticMeta :=
  match b.explicitRange with
  | some r => { taint := b.taint, iv := r, hasExplicitRange := true }
  | none =>
    if b.isPrimed then { taint := b.taint, iv := .top, hasExplicitRange := false }
    else { taint := b.taint, iv := evalCsIv senv b.initExpr, hasExplicitRange := false }

/-- Legacy buggy pinning rule (for adversarial negative control). -/
def bindLoopVarBuggyPin (senv : StaticEnv) (b : LoopInitBind) : StaticMeta :=
  match b.explicitRange with
  | some r => { taint := b.taint, iv := r, hasExplicitRange := true }
  | none   => { taint := b.taint, iv := evalCsIv senv b.initExpr, hasExplicitRange := false }
def loopEnvS32 (senv : StaticEnv) (b : LoopInitBind) : StaticEnv :=
  updateStaticEnv senv b.name (bindLoopVarS32 senv b)
def loopEnvBuggyPin (senv : StaticEnv) (b : LoopInitBind) : StaticEnv :=
  updateStaticEnv senv b.name (bindLoopVarBuggyPin senv b)

/-- Concrete loop execution over `n` iterations. -/
def execLoopIter (cenv : ConcreteEnv) (b : LoopInitBind) : Nat → ConcreteEnv
  | 0 => updateConcreteEnv cenv b.name (evalExact cenv b.initExpr)
  | n + 1 =>
    let cur := execLoopIter cenv b n
    if b.isPrimed then
      match b.updateExpr with
      | some upd => updateConcreteEnv cur b.name (evalExact cur upd)
      | none     => cur
    else cur
def ExplicitRangePreserved (senv : StaticEnv) (b : LoopInitBind) : Prop :=
  match b.explicitRange with
  | none => True
  | some r =>
    r.isValid ∧
    ivSubset (evalCsIv senv b.initExpr) r ∧
    (b.isPrimed = true →
      match b.updateExpr with
      | none => True
      | some upd => ivSubset (evalCsIv (loopEnvS32 senv b) upd) r)
theorem s32_primed_without_range_widens_to_top (senv : StaticEnv) (b : LoopInitBind)
    (hno : b.explicitRange = none) (hprimed : b.isPrimed = true) :
    (bindLoopVarS32 senv b).iv = .top ∧ (bindLoopVarS32 senv b).hasExplicitRange = false := by
  simp [bindLoopVarS32, hno, hprimed]
theorem execLoopIter_other (cenv : ConcreteEnv) (b : LoopInitBind) (n : Nat)
    {y : VarId} (hne : y ≠ b.name) : execLoopIter cenv b n y = cenv y := by
  induction n with
  | zero =>
    unfold execLoopIter updateConcreteEnv
    simp [beq_false_of_ne hne]
  | succ k ih =>
    unfold execLoopIter; dsimp only
    cases b.isPrimed with
    | false => exact ih
    | true => cases b.updateExpr with
      | none => exact ih
      | some upd => unfold updateConcreteEnv; simp [beq_false_of_ne hne, ih]

/-- **S32 Universal Multi-Iteration Soundness Theorem (`s32_loop_invariant_sound_all_iters`)**. -/
theorem s32_loop_invariant_sound_all_iters {senv : StaticEnv} {cenv : ConcreteEnv}
    (hs : EnvSound senv cenv) (b : LoopInitBind)
    (hexp : ExplicitRangePreserved senv b) :
    ∀ n : Nat, EnvSound (loopEnvS32 senv b) (execLoopIter cenv b n) := by
  intro n
  induction n with
  | zero =>
    intro y
    unfold loopEnvS32 updateStaticEnv execLoopIter updateConcreteEnv; by_cases hy : y = b.name
    · subst hy; simp only [beq_self_eq_true, ↓reduceIte]
      have hinit := evalCsIv_sound hs b.initExpr
      unfold ExplicitRangePreserved at hexp
      cases hrg : b.explicitRange with
      | some r =>
        rw [hrg] at hexp; rcases hexp with ⟨hrv, hsub, _⟩
        simp only [bindLoopVarS32, hrg]
        exact ⟨hrv, ivSubset_contains hsub hinit.2⟩
      | none =>
        simp only [bindLoopVarS32, hrg]
        cases b.isPrimed with
        | true => exact ⟨trivial, trivial⟩
        | false => exact hinit
    · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]; exact hs y
  | succ k ih =>
    intro y
    by_cases hy : y = b.name
    · subst hy
      unfold loopEnvS32 updateStaticEnv; simp only [beq_self_eq_true, ↓reduceIte]
      unfold execLoopIter; dsimp only
      cases hp : b.isPrimed with
      | false =>
        have hcur := ih b.name; unfold loopEnvS32 updateStaticEnv at hcur; simpa [hp] using hcur
      | true =>
        cases hupd : b.updateExpr with
        | none =>
          have hcur := ih b.name; unfold loopEnvS32 updateStaticEnv at hcur; simpa [hp] using hcur
        | some upd =>
          unfold updateConcreteEnv; simp only [beq_self_eq_true, ↓reduceIte]
          unfold ExplicitRangePreserved at hexp
          cases hrg : b.explicitRange with
          | none => simp only [bindLoopVarS32, hrg, hp, ↓reduceIte]; exact ⟨trivial, trivial⟩
          | some r =>
            rw [hrg] at hexp; rcases hexp with ⟨hrv, _, hpres⟩
            have hsub := hpres hp; rw [hupd] at hsub
            have hupds := evalCsIv_sound ih upd
            simp only [bindLoopVarS32, hrg]
            exact ⟨hrv, ivSubset_contains hsub hupds.2⟩
    · rw [execLoopIter_other cenv b (k + 1) hy]
      unfold loopEnvS32 updateStaticEnv
      simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]; exact hs y

/-- **S32 Theorem 3 (`s32_secret_primed_unannotated_rejected`)**:
    Any arithmetic on an unannotated primed secret loop variable fails closed. -/
theorem s32_secret_primed_unannotated_rejected (senv : StaticEnv) (b : LoopInitBind)
    (hsec : b.taint = .secret) (hno : b.explicitRange = none) (hprimed : b.isPrimed = true)
    (op : BinArithOp) (rhs : CsExpr) (hrhs : checkCsExpr (loopEnvS32 senv b) rhs = .ok) :
    checkCsExpr (loopEnvS32 senv b) (.bin op (.var b.name) rhs) ≠ .ok := by
  have hwide := s32_primed_without_range_widens_to_top senv b hno hprimed
  unfold checkCsExpr
  have hvar : checkCsExpr (loopEnvS32 senv b) (.var b.name) = .ok := rfl
  simp only [hvar, hrhs]
  have htvar : inferTaint (loopEnvS32 senv b) (.var b.name) = .secret := by
    simp [inferTaint, loopEnvS32, updateStaticEnv, bindLoopVarS32, hno, hprimed, hsec]
  have hivvar : evalCsIv (loopEnvS32 senv b) (.var b.name) = .top := by
    simp [evalCsIv, loopEnvS32, updateStaticEnv, hwide.1]
  rw [htvar, hivvar]
  have hjoin : Taint.secret.join (inferTaint (loopEnvS32 senv b) rhs) = .secret := rfl
  have hbin : evalBinIv op .top (evalCsIv (loopEnvS32 senv b) rhs) = .top := rfl
  rw [hjoin, hbin]
  cases op <;> simp [BinArithOp.isDivOrMod, IntIv.isBounded]

/-! ============================================================================
    PART 4: S35 COMPOUND `match` INTERVAL EVALUATION (SINGLE-VISIT LINEAR TIME)
    ============================================================================ -/

/-- Cost-instrumented S35 interval evaluator returning `(interval, recursiveVisitCount)`. -/
def evalCsIvCounted (senv : StaticEnv) : CsExpr → IntIv × Nat
  | .lit z            => (mkSingletonIv z, 1)
  | .var x            => ((senv x).iv, 1)
  | .neg e            => let (iv, c) := evalCsIvCounted senv e; (evalNegIv iv, 1 + c)
  | .bin op l r       =>
    let (ivL, cL) := evalCsIvCounted senv l; let (ivR, cR) := evalCsIvCounted senv r
    (evalBinIv op ivL ivR, 1 + cL + cR)
  | .ifExpr _ t f     =>
    let (ivT, cT) := evalCsIvCounted senv t; let (ivF, cF) := evalCsIvCounted senv f
    (joinIv ivT ivF, 1 + cT + cF)
  | .matchExpr _ arms =>
    match arms with
    | []         => (.top, 1)
    | a0 :: rest =>
      let (iv0, c0) := evalCsIvCounted senv a0
      let (ivFinal, cRest) := evalCsIvArmsCounted senv iv0 rest
      (ivFinal, 1 + c0 + cRest)
where
  evalCsIvArmsCounted (senv : StaticEnv) (acc : IntIv) : List CsExpr → IntIv × Nat
    | []      => (acc, 0)
    | a :: as =>
      if acc.isBounded then
        let (ivA, cA) := evalCsIvCounted senv a
        let (ivFinal, cAs) := evalCsIvArmsCounted senv (joinIv acc ivA) as
        (ivFinal, cA + cAs)
      else (.top, 0)

/-- Per-arm visit-count recorder for a `match` expression under S35. -/
def evalMatchArmVisitCounts (senv : StaticEnv) : List CsExpr → List Nat
  | []         => []
  | a0 :: rest => 1 :: evalRestVisits senv (evalCsIv senv a0) rest
where
  evalRestVisits (senv : StaticEnv) (acc : IntIv) : List CsExpr → List Nat
    | []      => []
    | a :: as =>
      if acc.isBounded then 1 :: evalRestVisits senv (joinIv acc (evalCsIv senv a)) as
      else List.replicate (a :: as).length 0

/-- Buggy `match` evaluator mirroring pre-S35 arm-0 double-evaluation (`static_crypto_iv.zed:226-230`). -/
def evalCsIvBuggyMatch (senv : StaticEnv) : CsExpr → IntIv × Nat
  | .lit z            => (mkSingletonIv z, 1)
  | .var x            => ((senv x).iv, 1)
  | .neg e            => let (iv, c) := evalCsIvBuggyMatch senv e; (evalNegIv iv, 1 + c)
  | .bin op l r       =>
    let (ivL, cL) := evalCsIvBuggyMatch senv l; let (ivR, cR) := evalCsIvBuggyMatch senv r
    (evalBinIv op ivL ivR, 1 + cL + cR)
  | .ifExpr _ t f     =>
    let (ivT, cT) := evalCsIvBuggyMatch senv t; let (ivF, cF) := evalCsIvBuggyMatch senv f
    (joinIv ivT ivF, 1 + cT + cF)
  | .matchExpr _ arms =>
    match arms with
    | []         => (.top, 1)
    | a0 :: rest =>
      let (iv0, c0) := evalCsIvBuggyMatch senv a0
      if iv0.isBounded then
        let (_, c0_dup) := evalCsIvBuggyMatch senv a0
        let (ivFinal, cRest) := evalBuggyArms senv iv0 rest
        (ivFinal, 1 + c0 + c0_dup + cRest)
      else (.top, 1 + c0)
where
  evalBuggyArms (senv : StaticEnv) (acc : IntIv) : List CsExpr → IntIv × Nat
    | []      => (acc, 0)
    | a :: as =>
      if acc.isBounded then
        let (ivA, cA) := evalCsIvBuggyMatch senv a
        let (ivFinal, cAs) := evalBuggyArms senv (joinIv acc ivA) as
        (ivFinal, cA + cAs)
      else (.top, 0)
theorem evalCsIvCounted_fst_eq (senv : StaticEnv) :
    ∀ e : CsExpr, (evalCsIvCounted senv e).1 = evalCsIv senv e := by
  intro e
  match e with
  | .lit _ => rfl
  | .var _ => rfl
  | .neg e1 =>
    have ih := evalCsIvCounted_fst_eq senv e1; unfold evalCsIvCounted evalCsIv; dsimp only; rw [ih]
  | .bin op l r =>
    have ihl := evalCsIvCounted_fst_eq senv l; have ihr := evalCsIvCounted_fst_eq senv r
    unfold evalCsIvCounted evalCsIv; dsimp only; rw [ihl, ihr]
  | .ifExpr c t f =>
    have iht := evalCsIvCounted_fst_eq senv t; have ihf := evalCsIvCounted_fst_eq senv f
    unfold evalCsIvCounted evalCsIv; dsimp only; rw [iht, ihf]
  | .matchExpr s arms =>
    cases arms with
    | nil => rfl
    | cons a0 rest =>
      have h0 := evalCsIvCounted_fst_eq senv a0
      have harms : ∀ (xs : List CsExpr) (acc : IntIv),
          (∀ a ∈ xs, (evalCsIvCounted senv a).1 = evalCsIv senv a) →
          (evalCsIvCounted.evalCsIvArmsCounted senv acc xs).1 =
          evalCsIv.evalCsIvArms senv acc xs := by
        intro xs acc hxs
        induction xs generalizing acc with
        | nil => rfl
        | cons y ys ihy =>
          unfold evalCsIvCounted.evalCsIvArmsCounted evalCsIv.evalCsIvArms
          by_cases hb : acc.isBounded
          · simp only [hb, ↓reduceIte]
            rw [hxs y (List.Mem.head ys)]
            exact ihy _ (fun a hm => hxs a (List.Mem.tail y hm))
          · simp [hb]
      unfold evalCsIvCounted evalCsIv; dsimp only; rw [h0]
      exact harms rest (evalCsIv senv a0) (fun a hm => evalCsIvCounted_fst_eq senv a)
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize, astSize.astSizeList]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize, astSize.astSizeList] at *; omega)
theorem s35_iv_linear_time_bound (senv : StaticEnv) :
    ∀ e : CsExpr, (evalCsIvCounted senv e).2 ≤ ivAstSize e := by
  intro e
  match e with
  | .lit _ => exact Nat.le_refl 1
  | .var _ => exact Nat.le_refl 1
  | .neg e1 =>
    have ih := s35_iv_linear_time_bound senv e1; unfold evalCsIvCounted ivAstSize; dsimp only; omega
  | .bin op l r =>
    have ihl := s35_iv_linear_time_bound senv l; have ihr := s35_iv_linear_time_bound senv r
    unfold evalCsIvCounted ivAstSize; dsimp only; omega
  | .ifExpr c t f =>
    have iht := s35_iv_linear_time_bound senv t; have ihf := s35_iv_linear_time_bound senv f
    unfold evalCsIvCounted ivAstSize; dsimp only; omega
  | .matchExpr s arms =>
    cases arms with
    | nil => exact Nat.le_refl 1
    | cons a0 rest =>
      have h0 := s35_iv_linear_time_bound senv a0
      have harms : ∀ (xs : List CsExpr) (acc : IntIv),
          (∀ a ∈ xs, (evalCsIvCounted senv a).2 ≤ ivAstSize a) →
          (evalCsIvCounted.evalCsIvArmsCounted senv acc xs).2 ≤ ivAstSize.ivAstSizeList xs := by
        intro xs acc hxs
        induction xs generalizing acc with
        | nil => exact Nat.le_refl 0
        | cons y ys ihy =>
          unfold evalCsIvCounted.evalCsIvArmsCounted ivAstSize.ivAstSizeList
          by_cases hb : acc.isBounded
          · simp only [hb, ↓reduceIte]
            have hy := hxs y (List.Mem.head ys)
            have hys := ihy (joinIv acc (evalCsIvCounted senv y).1) (fun a hm => hxs a (List.Mem.tail y hm)); omega
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
      have hr := harms rest (evalCsIvCounted senv a0).1 (fun a hm => s35_iv_linear_time_bound senv a)
      unfold evalCsIvCounted ivAstSize ivAstSize.ivAstSizeList; dsimp only; omega
termination_by e => astSize e
decreasing_by
  all_goals first | (simp only [astSize, astSize.astSizeList]; omega) | (have := astSize_mem_lt ‹_›; simp only [astSize, astSize.astSizeList] at *; omega)

/-- **S35 Linear-Time Upper Bound (`s35_linear_time_upper_bound`)**: `visits ≤ astSize e`. -/
theorem s35_linear_time_upper_bound (senv : StaticEnv) (e : CsExpr) :
    (evalCsIvCounted senv e).2 ≤ astSize e :=
  Nat.le_trans (s35_iv_linear_time_bound senv e) (ivAstSize_le_astSize e)
def allArmsBounded (senv : StaticEnv) : List CsExpr → Prop
  | []      => True
  | a :: as => (evalCsIv senv a).isBounded = true ∧ allArmsBounded senv as

/-- **S35 Single-Visit Arm Theorem (`s35_match_each_arm_visited_once`)**:
    Every bounded arm in a `match` is visited **EXACTLY ONCE** (`List.replicate arms.length 1`). -/
theorem s35_match_each_arm_visited_once (senv : StaticEnv) (a0 : CsExpr) (rest : List CsExpr)
    (hb : allArmsBounded senv (a0 :: rest)) :
    evalMatchArmVisitCounts senv (a0 :: rest) = List.replicate (a0 :: rest).length 1 := by
  rcases hb with ⟨hb0, hbrest⟩
  unfold evalMatchArmVisitCounts
  simp only [List.length_cons, List.replicate_succ]
  congr 1
  have aux : ∀ (xs : List CsExpr) (acc : IntIv), acc.isBounded = true →
      allArmsBounded senv xs →
      evalMatchArmVisitCounts.evalRestVisits senv acc xs = List.replicate xs.length 1 := by
    intro xs acc hacc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons y ys ih =>
      rcases hxs with ⟨hby, hbys⟩
      unfold evalMatchArmVisitCounts.evalRestVisits
      simp only [hacc, ↓reduceIte, List.length_cons, List.replicate_succ]
      congr 1
      apply ih (joinIv acc (evalCsIv senv y))
      · rw [joinIv_isBounded_iff, hacc, hby]; rfl
      · exact hbys
  exact aux rest (evalCsIv senv a0) hb0 hbrest
theorem s35_match_bounded_exact_visits (senv : StaticEnv) (sel a0 : CsExpr) (rest : List CsExpr)
    (hb : allArmsBounded senv (a0 :: rest))
    (h0 : (evalCsIvCounted senv a0).2 = ivAstSize a0)
    (hrest : ∀ a ∈ rest, (evalCsIvCounted senv a).2 = ivAstSize a) :
    (evalCsIvCounted senv (.matchExpr sel (a0 :: rest))).2 =
      ivAstSize (.matchExpr sel (a0 :: rest)) := by
  rcases hb with ⟨hb0, hbrest⟩
  unfold evalCsIvCounted ivAstSize ivAstSize.ivAstSizeList; dsimp only
  have hacc0 : (evalCsIvCounted senv a0).1.isBounded = true := by
    rw [evalCsIvCounted_fst_eq]; exact hb0
  have aux : ∀ (xs : List CsExpr) (acc : IntIv), acc.isBounded = true →
      allArmsBounded senv xs →
      (∀ a ∈ xs, (evalCsIvCounted senv a).2 = ivAstSize a) →
      (evalCsIvCounted.evalCsIvArmsCounted senv acc xs).2 = ivAstSize.ivAstSizeList xs := by
    intro xs acc hacc hxs heq
    induction xs generalizing acc with
    | nil => rfl
    | cons y ys ih =>
      rcases hxs with ⟨hby, hbys⟩
      unfold evalCsIvCounted.evalCsIvArmsCounted ivAstSize.ivAstSizeList
      simp only [hacc, ↓reduceIte]
      rw [heq y (List.Mem.head ys)]
      have hjoin : (joinIv acc (evalCsIvCounted senv y).1).isBounded = true := by
        rw [joinIv_isBounded_iff, hacc, evalCsIvCounted_fst_eq, hby]; rfl
      rw [ih _ hjoin hbys (fun a hm => heq a (List.Mem.tail y hm))]
  rw [h0, aux rest (evalCsIvCounted senv a0).1 hacc0 hbrest hrest]; omega

/-- Family of `d`-deep left-nested compound `match` expressions (`nestedMatch d`). -/
def nestedMatch : Nat → CsExpr
  | 0     => .lit 1
  | d + 1 => .matchExpr (.lit 0) [nestedMatch d, .lit 2]
theorem nestedMatch_iv_bounded (senv : StaticEnv) (d : Nat) :
    evalCsIv senv (nestedMatch d) = if d == 0 then .fin 1 1 else .fin 1 2 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have ih' : evalCsIv senv (nestedMatch (m + 1)) = .fin 1 2 := by simpa using ih
      change evalCsIv.evalCsIvArms senv (evalCsIv senv (nestedMatch (m + 1))) [.lit 2] = .fin 1 2
      rw [ih']; rfl
theorem nestedMatch_isBounded (senv : StaticEnv) (d : Nat) :
    (evalCsIv senv (nestedMatch d)).isBounded = true := by
  rw [nestedMatch_iv_bounded]; cases d <;> rfl

/-- **S35 Linear Nested-Match Theorem (`s35_nested_match_linear`)**: exact `2 * d + 1` visits. -/
theorem s35_nested_match_linear (senv : StaticEnv) (d : Nat) :
    (evalCsIvCounted senv (nestedMatch d)).2 = 2 * d + 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    unfold nestedMatch evalCsIvCounted; dsimp only
    have hb : (evalCsIvCounted senv (nestedMatch k)).1.isBounded = true := by
      rw [evalCsIvCounted_fst_eq]; exact nestedMatch_isBounded senv k
    unfold evalCsIvCounted.evalCsIvArmsCounted; simp only [hb, ↓reduceIte]
    have hlit : evalCsIvCounted senv (.lit 2) = (.fin 2 2, 1) := rfl
    rw [hlit]; unfold evalCsIvCounted.evalCsIvArmsCounted; omega
theorem buggy_nestedMatch_bounded (senv : StaticEnv) (d : Nat) :
    (evalCsIvBuggyMatch senv (nestedMatch d)).1.isBounded = true := by
  induction d with
  | zero => rfl
  | succ k ih =>
    unfold nestedMatch evalCsIvBuggyMatch; dsimp only; simp only [ih, ↓reduceIte]
    unfold evalCsIvBuggyMatch.evalBuggyArms; simp only [ih, ↓reduceIte]
    have hlit : evalCsIvBuggyMatch senv (.lit 2) = (.fin 2 2, 1) := rfl
    rw [hlit]; unfold evalCsIvBuggyMatch.evalBuggyArms
    rw [joinIv_isBounded_iff, ih]; rfl

/-- **S35 Adversarial Exponential Blowup Theorem (`s35_buggy_nested_match_exponential`)**:
    Pre-S35 arm-0 double-evaluation takes `≥ 2^d` exponential visits. -/
theorem s35_buggy_nested_match_exponential (senv : StaticEnv) (d : Nat) :
    (evalCsIvBuggyMatch senv (nestedMatch d)).2 ≥ 2 ^ d := by
  induction d with
  | zero => unfold nestedMatch evalCsIvBuggyMatch; decide
  | succ k ih =>
    have hb := buggy_nestedMatch_bounded senv k
    unfold nestedMatch evalCsIvBuggyMatch; dsimp only; simp only [hb, ↓reduceIte]
    unfold evalCsIvBuggyMatch.evalBuggyArms; simp only [hb, ↓reduceIte]
    have hlit : evalCsIvBuggyMatch senv (.lit 2) = (.fin 2 2, 1) := rfl
    rw [hlit]; unfold evalCsIvBuggyMatch.evalBuggyArms
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega

/-! ============================================================================
    PART 5: UNIFIED MASTER THEOREM & ADVERSARIAL NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- **Unified Master Soundness Theorem (`master_s34_s32_s35_cryptosafe_soundness`)**:
    Combines S34 exactness & zero-secret-leakage non-interference, S32 all-iteration
    primed loop widening soundness, and S35 single-visit linear-time compound `match`. -/
theorem master_s34_s32_s35_cryptosafe_soundness
    {senv : StaticEnv} {c1 c2 : ConcreteEnv}
    (hs1 : EnvSound senv c1) (hs2 : EnvSound senv c2) (hl : LowEquiv senv c1 c2)
    (e : CsExpr) (hok : checkCsExpr senv e = .ok)
    (b : LoopInitBind) (hexp : ExplicitRangePreserved senv b) :
    (∃ tr1, evalS34 senv c1 e = some (evalExact c1 e, tr1)) ∧
    ((evalS34 senv c1 e).map Prod.snd = (evalS34 senv c2 e).map Prod.snd) ∧
    (∀ n : Nat, EnvSound (loopEnvS32 senv b) (execLoopIter c1 b n)) ∧
    ((evalCsIvCounted senv e).1 = evalCsIv senv e ∧ (evalCsIvCounted senv e).2 ≤ astSize e) :=
  ⟨s34_checked_no_fault_and_exact hs1 e hok,
   s34_constant_time_noninterference hs1 hs2 hl e hok,
   s32_loop_invariant_sound_all_iters hs1 b hexp,
   ⟨evalCsIvCounted_fst_eq senv e, s35_linear_time_upper_bound senv e⟩⟩

/-- Test static environment: var 0 = public unbounded, var 1 = secret unbounded,
    var 2 = secret `U32`, var 3 = secret `[0, 2^62]`. -/
def testStaticEnv : StaticEnv
  | 0 => { taint := .pub,    iv := .top,                       hasExplicitRange := false }
  | 1 => { taint := .secret, iv := .top,                       hasExplicitRange := false }
  | 2 => { taint := .secret, iv := .fin 0 4294967295,          hasExplicitRange := true  }
  | 3 => { taint := .secret, iv := .fin 0 4611686018427387904, hasExplicitRange := true  }
  | _ => { taint := .pub,    iv := .fin 0 0,                   hasExplicitRange := true  }
def testConcA : ConcreteEnv
  | 0 => I64_MAX | 1 => 1 | 2 => 100 | 3 => 4611686018427387904 | _ => 0
def testConcB : ConcreteEnv
  | 0 => I64_MAX | 1 => I64_MAX | 2 => 4294967295 | 3 => 4611686018427387904 | _ => 0
def evalBuggyPublicUnchecked (cenv : ConcreteEnv) (op : BinArithOp) (l r : CsExpr) : Int :=
  wrapI64 (evalArithOp op (evalExact cenv l) (evalExact cenv r))
def evalBuggySecretBigIntTrace (cenv : ConcreteEnv) (op : BinArithOp) (l r : CsExpr) : Trace :=
  [.bigIntAlloc op (!fitsI64Bool (evalArithOp op (evalExact cenv l) (evalExact cenv r)))]

/-- **Negative Control 1 (`neg_s34_public_unchecked_i64_wraps`)**:
    Omitting S34 public checked BigInt wraps `I64_MAX + 1` to `I64_MIN`; S34 computes exact
    `9223372036854775808` via checked BigInt with identical traces across `testConcA`/`testConcB`. -/
theorem neg_s34_public_unchecked_i64_wraps :
    let e := CsExpr.bin .add (.var 0) (.lit 1)
    evalBuggyPublicUnchecked testConcA .add (.var 0) (.lit 1) = I64_MIN ∧
    I64_MIN ≠ 9223372036854775808 ∧
    checkCsExpr testStaticEnv e = .ok ∧
    evalS34 testStaticEnv testConcA e = some (9223372036854775808, [.bigIntAlloc .add true]) ∧
    evalS34 testStaticEnv testConcB e = some (9223372036854775808, [.bigIntAlloc .add true]) := by
  decide

/-- **Negative Control 2 (`neg_s34_secret_bigint_leaks_timing`)**:
    Allowing checked BigInt fallback on unbounded secret `var 1 + 1` leaks secret values
    via differing `bigIntAlloc` traces; S34 rejects it fail-closed with `unboundedSecretInt`. -/
theorem neg_s34_secret_bigint_leaks_timing :
    let e := CsExpr.bin .add (.var 1) (.lit 1)
    evalBuggySecretBigIntTrace testConcA .add (.var 1) (.lit 1) = [.bigIntAlloc .add false] ∧
    evalBuggySecretBigIntTrace testConcB .add (.var 1) (.lit 1) = [.bigIntAlloc .add true] ∧
    evalBuggySecretBigIntTrace testConcA .add (.var 1) (.lit 1) ≠
      evalBuggySecretBigIntTrace testConcB .add (.var 1) (.lit 1) ∧
    checkCsExpr testStaticEnv e = .err .unboundedSecretInt ∧
    evalS34 testStaticEnv testConcA e = none := by
  decide

/-- **Negative Control 3 (`neg_s34_bounded_secret_ct_zero_leak`)**:
    Statically bounded secret `var 2 + 1` (`var 2 ∈ [0, 2^32 - 1]`) lowers to constant-time
    `inlineI64` (`ctOp .add`) with exact results and identical traces on `testConcA`/`testConcB`. -/
theorem neg_s34_bounded_secret_ct_zero_leak :
    let e := CsExpr.bin .add (.var 2) (.lit 1)
    checkCsExpr testStaticEnv e = .ok ∧
    evalS34 testStaticEnv testConcA e = some (101, [.ctOp .add]) ∧
    evalS34 testStaticEnv testConcB e = some (4294967296, [.ctOp .add]) ∧
    (evalS34 testStaticEnv testConcA e).map Prod.snd =
      (evalS34 testStaticEnv testConcB e).map Prod.snd := by
  decide

/-- **Negative Control 4 (`neg_s34_secret_div_rejected`)**:
    Secret `div` is rejected with `secretDivMod` even when operands are bounded. -/
theorem neg_s34_secret_div_rejected :
    checkCsExpr testStaticEnv (.bin .eucDiv (.var 2) (.lit 2)) = .err .secretDivMod := by
  decide

/-- **Negative Control 5 (`neg_s32_primed_pinning_unsound_overflow`)**:
    Buggy pinning pins unannotated primed `acc` to `[0, 0]` and falsely accepts `acc + var3`,
    which overflows `I64_MAX` at iteration 2 (`2^63`); S32 widens `acc` to `.top` and rejects! -/
theorem neg_s32_primed_pinning_unsound_overflow :
    let b : LoopInitBind := {
      name := 10, taint := .secret, explicitRange := none,
      initExpr := .lit 0, isPrimed := true,
      updateExpr := some (.bin .add (.var 10) (.var 3))
    }
    let upd := CsExpr.bin .add (.var 10) (.var 3)
    (bindLoopVarBuggyPin testStaticEnv b).iv = .fin 0 0 ∧
    checkCsExpr (loopEnvBuggyPin testStaticEnv b) upd = .ok ∧
    execLoopIter testConcA b 2 10 = 9223372036854775808 ∧
    fitsI64Bool (execLoopIter testConcA b 2 10) = false ∧
    (bindLoopVarS32 testStaticEnv b).iv = .top ∧
    checkCsExpr (loopEnvS32 testStaticEnv b) upd = .err .unboundedSecretInt := by
  decide

/-- **Negative Control 6 (`neg_s32_explicit_range_primed_preserved`)**:
    Primed secret loop variable with verified explicit range `[0, 3]` keeps `[0, 3]`,
    passes `checkCsExpr`, and stays in bounds after wraparound at iteration 5 (`5 mod 4 = 1`). -/
theorem neg_s32_explicit_range_primed_preserved :
    let b : LoopInitBind := {
      name := 10, taint := .secret, explicitRange := some (.fin 0 3),
      initExpr := .lit 0, isPrimed := true,
      updateExpr := some (.bin .eucMod (.bin .add (.var 10) (.lit 1)) (.lit 4))
    }
    (bindLoopVarS32 testStaticEnv b).iv = .fin 0 3 ∧
    checkCsExpr (loopEnvS32 testStaticEnv b) (.bin .add (.var 10) (.lit 1)) = .ok ∧
    execLoopIter testConcA b 5 10 = 1 ∧
    (IntIv.fin 0 3).containsBool (execLoopIter testConcA b 5 10) = true := by
  decide

/-- **Negative Control 7 (`neg_s35_buggy_match_exponential_vs_linear`)**:
    At depth `10`, S35 visits `21` nodes (`2 * 10 + 1`) and each arm of a 4-arm match
    exactly once (`[1, 1, 1, 1]`), while buggy arm-0 double-evaluation explodes to `3070` visits! -/
theorem neg_s35_buggy_match_exponential_vs_linear :
    (evalCsIvCounted testStaticEnv (nestedMatch 10)).1 = .fin 1 2 ∧
    (evalCsIvCounted testStaticEnv (nestedMatch 10)).2 = 21 ∧
    (evalCsIvBuggyMatch testStaticEnv (nestedMatch 10)).2 = 3070 ∧
    (evalCsIvBuggyMatch testStaticEnv (nestedMatch 10)).2 ≥ 2 ^ 10 ∧
    evalMatchArmVisitCounts testStaticEnv [.lit 1, .lit 2, .lit 3, .lit 4] = [1, 1, 1, 1] := by
  decide

/-! ============================================================================
    KERNEL FOUNDATION VERIFICATION (`#print axioms` ON ALL MASTER THEOREMS)
    ============================================================================ -/

#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.wrapI64_eq_self
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.evalBinIv_valid
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.evalBinIv_sound
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.evalBinIv_bounded_fitsI64
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.evalNegIv_bounded_fitsI64
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.evalCsIv_sound
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.inferTaint_pub_invariant
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s34_public_unbounded_uses_checked_bigint
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s34_secret_unbounded_refused
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s34_secret_bounded_uses_inline_i64
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s34_checked_no_fault_and_exact
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s34_constant_time_noninterference
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s32_primed_without_range_widens_to_top
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s32_loop_invariant_sound_all_iters
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s32_secret_primed_unannotated_rejected
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.evalCsIvCounted_fst_eq
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s35_linear_time_upper_bound
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s35_match_each_arm_visited_once
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s35_match_bounded_exact_visits
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s35_nested_match_linear
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.s35_buggy_nested_match_exponential
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.master_s34_s32_s35_cryptosafe_soundness
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s34_public_unchecked_i64_wraps
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s34_secret_bigint_leaks_timing
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s34_bounded_secret_ct_zero_leak
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s34_secret_div_rejected
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s32_primed_pinning_unsound_overflow
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s32_explicit_range_primed_preserved
#print axioms ZedVerify.Stage1S34CryptoSafePublicVsSecretSound.neg_s35_buggy_match_exponential_vs_linear

end ZedVerify.Stage1S34CryptoSafePublicVsSecretSound
