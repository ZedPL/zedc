/-
  Wave 41 — Stage 1 S32/S34 `@cryptosafe` Public Range & Secret Operand Separation Soundness.

  Formalizes and machine-checks:
  1. Two-point security lattice (`SecLabel`: `pub < sec`) and full semilattice laws.
  2. Signed 64-bit inline integer domain (`I64_MIN`, `I64_MAX`, `MAX_STEP_BND`) and sound
     interval abstract domain (`IntIv`) with exact transfer functions (`add`, `sub`, `mul`,
     `neg`, `join`) and soundness proofs.
  3. S32 primed loop-variable widening: primed loop variables without explicit range
     annotations widen to `.top` (unbounded), preventing unsound init-pinning; unbounded
     secret primed loop variables are always rejected fail-closed.
  4. S34 separation of public vs. secret operands in `@cryptosafe`:
     - Public non-secret integer bounds, range checks, loop counters (`0..=MAX_STEP_BND`),
       public array `.len`, public indexing, and public arithmetic/comparisons NEVER trigger
       secret-timing leaks and are never spuriously rejected as secret leaks.
     - Secret `div`/`mod`, secret loop guards, secret array indices, secret shift amounts,
       secret block branches, and unbounded/overflowing secret arithmetic are ALWAYS
       rejected fail-closed.
  5. Concrete operational semantics with observable timing/memory/allocation traces
     (`ObsTrace`), low-equivalence (`LowEq`), and machine-checked constant-time
     non-interference for both expressions (`cryptosafe_expr_noninterference`) and
     statements including loops and primed bindings (`cryptosafe_stmt_noninterference`).
  6. Constructive positive and negative `decide` witness theorems (zero `native_decide`,
     zero `sorry`, zero `admit`, zero custom `axiom`, zero `opaque`, zero `implemented_by`)
     plus executable `#eval` checks.

  Standalone zero-trust Lean 4.36.0 proof (zero external imports).
-/

namespace ZedVerify.Stage1S32S34CryptosafePublicRangeSound

/-! ============================================================================
    PART 1: SECURITY LATTICE (`SecLabel`)
    ============================================================================ -/

/-- Two-point confidentiality lattice: public (`pub`) below secret (`sec`). -/
inductive SecLabel where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Lattice join (least upper bound): secret taints public. -/
def SecLabel.join : SecLabel → SecLabel → SecLabel
  | .pub, .pub => .pub
  | _, _       => .sec

/-- Lattice partial order: `pub ≤ pub`, `pub ≤ sec`, `sec ≤ sec`. -/
def SecLabel.leq : SecLabel → SecLabel → Bool
  | .pub, _    => true
  | .sec, .sec => true
  | .sec, .pub => false

theorem SecLabel.join_comm (a b : SecLabel) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem SecLabel.join_assoc (a b c : SecLabel) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem SecLabel.join_idem (a : SecLabel) : a.join a = a := by
  cases a <;> rfl

theorem SecLabel.join_pub_left (a : SecLabel) : SecLabel.pub.join a = a := by
  cases a <;> rfl

theorem SecLabel.join_pub_right (a : SecLabel) : a.join .pub = a := by
  cases a <;> rfl

theorem SecLabel.join_sec_left (a : SecLabel) : SecLabel.sec.join a = .sec := by
  cases a <;> rfl

theorem SecLabel.join_sec_right (a : SecLabel) : a.join .sec = .sec := by
  cases a <;> rfl

theorem SecLabel.join_eq_pub_iff (a b : SecLabel) :
    a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLabel.join]

theorem SecLabel.join_eq_sec_iff (a b : SecLabel) :
    a.join b = .sec ↔ a = .sec ∨ b = .sec := by
  cases a <;> cases b <;> simp [SecLabel.join]

theorem SecLabel.leq_refl (a : SecLabel) : a.leq a = true := by
  cases a <;> rfl

theorem SecLabel.leq_trans {a b c : SecLabel}
    (hab : a.leq b = true) (hbc : b.leq c = true) : a.leq c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [SecLabel.leq]

theorem SecLabel.leq_antisymm {a b : SecLabel}
    (hab : a.leq b = true) (hba : b.leq a = true) : a = b := by
  cases a <;> cases b <;> simp_all [SecLabel.leq]

theorem SecLabel.join_mono {a₁ a₂ b₁ b₂ : SecLabel}
    (ha : a₁.leq a₂ = true) (hb : b₁.leq b₂ = true) :
    (a₁.join b₁).leq (a₂.join b₂) = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [SecLabel.leq, SecLabel.join]

/-! ============================================================================
    PART 2: SIGNED 64-BIT BOUNDS & INTERVAL ABSTRACT DOMAIN (`IntIv`)
    ============================================================================ -/

/-- Signed 64-bit inline integer bounds (`-2^63` and `2^63 - 1`). -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807

/-- Maximum bounded loop step constant (`2^40`, mirrors `static_crypto.zed`). -/
def MAX_STEP_BND : Int := 1099511627776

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

/-- Abstract signed 64-bit integer interval (`fin lo hi` or unbounded `top`). -/
inductive IntIv where
  | fin (lo hi : Int)
  | top
  deriving DecidableEq, Repr

/-- Returns `true` iff the interval is statically bounded within signed 64-bit `i64`. -/
def IntIv.isBounded : IntIv → Bool
  | .fin _ _ => true
  | .top     => false

/-- Structural validity invariant: bounded intervals are non-empty and within `i64`. -/
def IntIv.isValid : IntIv → Prop
  | .fin lo hi => I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX
  | .top       => True

/-- Executable validity check for `IntIv`. -/
def IntIv.isValidBool : IntIv → Bool
  | .fin lo hi => decide (I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX)
  | .top       => true

theorem IntIv.isValidBool_eq_true_iff (iv : IntIv) : iv.isValidBool = true ↔ iv.isValid := by
  cases iv with
  | fin lo hi => simp [IntIv.isValidBool, IntIv.isValid]
  | top => simp [IntIv.isValidBool, IntIv.isValid]

/-- Concretization: `z` is a member of abstract interval `iv`. -/
def IntIv.mem (z : Int) : IntIv → Prop
  | .fin lo hi => lo ≤ z ∧ z ≤ hi
  | .top       => True

theorem IntIv.mem_fitsI64 {z : Int} {iv : IntIv}
    (hv : iv.isValid) (hb : iv.isBounded = true) (hm : iv.mem z) : fitsI64 z := by
  cases iv with
  | top => simp [IntIv.isBounded] at hb
  | fin lo hi =>
    rcases hv with ⟨hmin, _, hmax⟩
    rcases hm with ⟨hlo, hhi⟩
    exact ⟨Int.le_trans hmin hlo, Int.le_trans hhi hmax⟩

/-- Smart constructor: produces `.fin lo hi` if valid within `i64`, otherwise `.top`. -/
def IntIv.mkChecked (lo hi : Int) : IntIv :=
  if decide (I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX) then .fin lo hi else .top

theorem IntIv.mkChecked_valid (lo hi : Int) : (IntIv.mkChecked lo hi).isValid := by
  unfold IntIv.mkChecked
  by_cases h : I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX
  · simp [h, IntIv.isValid]
  · simp [h, IntIv.isValid]

theorem IntIv.mkChecked_mem {lo hi z : Int} (hlo : lo ≤ z) (hhi : z ≤ hi) :
    (IntIv.mkChecked lo hi).mem z := by
  unfold IntIv.mkChecked
  by_cases h : I64_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ I64_MAX
  · simp [h, IntIv.mem, hlo, hhi]
  · simp [h, IntIv.mem]

/-- Singleton constant interval `[k, k]` (or `.top` if `k` is outside `i64`). -/
def IntIv.const (k : Int) : IntIv :=
  IntIv.mkChecked k k

theorem IntIv.const_valid (k : Int) : (IntIv.const k).isValid :=
  IntIv.mkChecked_valid k k

theorem IntIv.const_mem (k : Int) : (IntIv.const k).mem k :=
  IntIv.mkChecked_mem (Int.le_refl k) (Int.le_refl k)

/-- Public loop-step interval `0..=MAX_STEP_BND`. -/
def IntIv.loopStep : IntIv :=
  .fin 0 MAX_STEP_BND

theorem IntIv.loopStep_valid : IntIv.loopStep.isValid := by
  unfold IntIv.loopStep IntIv.isValid I64_MIN I64_MAX MAX_STEP_BND
  omega

/-- Interval join (least upper bound). -/
def IntIv.join : IntIv → IntIv → IntIv
  | .fin l₁ h₁, .fin l₂ h₂ => IntIv.mkChecked (min l₁ l₂) (max h₁ h₂)
  | _, _                   => .top

theorem IntIv.join_valid (a b : IntIv) : (a.join b).isValid := by
  cases a with
  | top => simp [IntIv.join, IntIv.isValid]
  | fin l₁ h₁ =>
    cases b with
    | top => simp [IntIv.join, IntIv.isValid]
    | fin l₂ h₂ => exact IntIv.mkChecked_valid _ _

theorem IntIv.join_mem_left {z : Int} {a b : IntIv} (ha : a.mem z) :
    (a.join b).mem z := by
  cases a with
  | top => simp [IntIv.join, IntIv.mem]
  | fin l₁ h₁ =>
    cases b with
    | top => simp [IntIv.join, IntIv.mem]
    | fin l₂ h₂ =>
      rcases ha with ⟨hl, hh⟩
      apply IntIv.mkChecked_mem
      · exact Int.le_trans (Int.min_le_left l₁ l₂) hl
      · exact Int.le_trans hh (Int.le_max_left h₁ h₂)

theorem IntIv.join_mem_right {z : Int} {a b : IntIv} (hb : b.mem z) :
    (a.join b).mem z := by
  cases a with
  | top => simp [IntIv.join, IntIv.mem]
  | fin l₁ h₁ =>
    cases b with
    | top => simp [IntIv.join, IntIv.mem]
    | fin l₂ h₂ =>
      rcases hb with ⟨hl, hh⟩
      apply IntIv.mkChecked_mem
      · exact Int.le_trans (Int.min_le_right l₁ l₂) hl
      · exact Int.le_trans hh (Int.le_max_right h₁ h₂)

/-! ============================================================================
    PART 3: SOUND INTERVAL TRANSFER FUNCTIONS FOR ARITHMETIC
    ============================================================================ -/

/-- Exact abstract addition transfer. -/
def IntIv.add : IntIv → IntIv → IntIv
  | .fin l₁ h₁, .fin l₂ h₂ => IntIv.mkChecked (l₁ + l₂) (h₁ + h₂)
  | _, _                   => .top

/-- Exact abstract subtraction transfer. -/
def IntIv.sub : IntIv → IntIv → IntIv
  | .fin l₁ h₁, .fin l₂ h₂ => IntIv.mkChecked (l₁ - h₂) (h₁ - l₂)
  | _, _                   => .top

/-- Exact abstract multiplication transfer via 4-corner envelope. -/
def IntIv.mul : IntIv → IntIv → IntIv
  | .fin l₁ h₁, .fin l₂ h₂ =>
    let p₁ := l₁ * l₂
    let p₂ := l₁ * h₂
    let p₃ := h₁ * l₂
    let p₄ := h₁ * h₂
    let lo := min (min p₁ p₂) (min p₃ p₄)
    let hi := max (max p₁ p₂) (max p₃ p₄)
    IntIv.mkChecked lo hi
  | _, _ => .top

/-- Exact abstract unary negation transfer. -/
def IntIv.neg : IntIv → IntIv
  | .fin lo hi => IntIv.mkChecked (-hi) (-lo)
  | .top       => .top

theorem IntIv.add_valid (a b : IntIv) : (a.add b).isValid := by
  cases a <;> cases b <;> first | exact IntIv.mkChecked_valid _ _ | trivial

theorem IntIv.sub_valid (a b : IntIv) : (a.sub b).isValid := by
  cases a <;> cases b <;> first | exact IntIv.mkChecked_valid _ _ | trivial

theorem IntIv.mul_valid (a b : IntIv) : (a.mul b).isValid := by
  cases a <;> cases b <;> first | exact IntIv.mkChecked_valid _ _ | trivial

theorem IntIv.neg_valid (a : IntIv) : a.neg.isValid := by
  cases a <;> first | exact IntIv.mkChecked_valid _ _ | trivial

theorem IntIv.add_sound {x y : Int} {a b : IntIv}
    (hx : a.mem x) (hy : b.mem y) : (a.add b).mem (x + y) := by
  cases a with
  | top => simp [IntIv.add, IntIv.mem]
  | fin l₁ h₁ =>
    cases b with
    | top => simp [IntIv.add, IntIv.mem]
    | fin l₂ h₂ =>
      rcases hx with ⟨hx₁, hx₂⟩
      rcases hy with ⟨hy₁, hy₂⟩
      exact IntIv.mkChecked_mem (by omega) (by omega)

theorem IntIv.sub_sound {x y : Int} {a b : IntIv}
    (hx : a.mem x) (hy : b.mem y) : (a.sub b).mem (x - y) := by
  cases a with
  | top => simp [IntIv.sub, IntIv.mem]
  | fin l₁ h₁ =>
    cases b with
    | top => simp [IntIv.sub, IntIv.mem]
    | fin l₂ h₂ =>
      rcases hx with ⟨hx₁, hx₂⟩
      rcases hy with ⟨hy₁, hy₂⟩
      exact IntIv.mkChecked_mem (by omega) (by omega)

theorem IntIv.neg_sound {x : Int} {a : IntIv} (hx : a.mem x) :
    a.neg.mem (-x) := by
  cases a with
  | top => simp [IntIv.neg, IntIv.mem]
  | fin lo hi =>
    rcases hx with ⟨hlo, hhi⟩
    exact IntIv.mkChecked_mem (by omega) (by omega)

private theorem mul_le_mul_of_nonneg_left_int {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by omega
  have hprod : 0 ≤ c * (b - a) := Int.mul_nonneg hc hdiff
  have hexp : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

private theorem mul_le_mul_of_nonpos_left_int {a b c : Int} (h : a ≤ b) (hc : c ≤ 0) :
    c * b ≤ c * a := by
  have h1 : 0 ≤ -c := by omega
  have h2 := mul_le_mul_of_nonneg_left_int h h1
  have e1 : (-c) * a = -(c * a) := Int.neg_mul c a
  have e2 : (-c) * b = -(c * b) := Int.neg_mul c b
  omega

private theorem mul_corner_bounds {l₁ h₁ l₂ h₂ x y : Int}
    (hx₁ : l₁ ≤ x) (hx₂ : x ≤ h₁) (hy₁ : l₂ ≤ y) (hy₂ : y ≤ h₂) :
    min (min (l₁ * l₂) (l₁ * h₂)) (min (h₁ * l₂) (h₁ * h₂)) ≤ x * y ∧
    x * y ≤ max (max (l₁ * l₂) (l₁ * h₂)) (max (h₁ * l₂) (h₁ * h₂)) := by
  have hx_bound : min (x * l₂) (x * h₂) ≤ x * y ∧ x * y ≤ max (x * l₂) (x * h₂) := by
    by_cases hx0 : 0 ≤ x
    · have hlo := mul_le_mul_of_nonneg_left_int hy₁ hx0
      have hhi := mul_le_mul_of_nonneg_left_int hy₂ hx0
      exact ⟨Int.le_trans (Int.min_le_left _ _) hlo, Int.le_trans hhi (Int.le_max_right _ _)⟩
    · have hx0' : x ≤ 0 := by omega
      have hlo := mul_le_mul_of_nonpos_left_int hy₂ hx0'
      have hhi := mul_le_mul_of_nonpos_left_int hy₁ hx0'
      exact ⟨Int.le_trans (Int.min_le_right _ _) hlo, Int.le_trans hhi (Int.le_max_left _ _)⟩
  have hl₂_bound : min (l₁ * l₂) (h₁ * l₂) ≤ x * l₂ ∧ x * l₂ ≤ max (l₁ * l₂) (h₁ * l₂) := by
    rw [Int.mul_comm l₁ l₂, Int.mul_comm h₁ l₂, Int.mul_comm x l₂]
    by_cases hl0 : 0 ≤ l₂
    · have hlo := mul_le_mul_of_nonneg_left_int hx₁ hl0
      have hhi := mul_le_mul_of_nonneg_left_int hx₂ hl0
      exact ⟨Int.le_trans (Int.min_le_left _ _) hlo, Int.le_trans hhi (Int.le_max_right _ _)⟩
    · have hl0' : l₂ ≤ 0 := by omega
      have hlo := mul_le_mul_of_nonpos_left_int hx₂ hl0'
      have hhi := mul_le_mul_of_nonpos_left_int hx₁ hl0'
      exact ⟨Int.le_trans (Int.min_le_right _ _) hlo, Int.le_trans hhi (Int.le_max_left _ _)⟩
  have hh₂_bound : min (l₁ * h₂) (h₁ * h₂) ≤ x * h₂ ∧ x * h₂ ≤ max (l₁ * h₂) (h₁ * h₂) := by
    rw [Int.mul_comm l₁ h₂, Int.mul_comm h₁ h₂, Int.mul_comm x h₂]
    by_cases hh0 : 0 ≤ h₂
    · have hlo := mul_le_mul_of_nonneg_left_int hx₁ hh0
      have hhi := mul_le_mul_of_nonneg_left_int hx₂ hh0
      exact ⟨Int.le_trans (Int.min_le_left _ _) hlo, Int.le_trans hhi (Int.le_max_right _ _)⟩
    · have hh0' : h₂ ≤ 0 := by omega
      have hlo := mul_le_mul_of_nonpos_left_int hx₂ hh0'
      have hhi := mul_le_mul_of_nonpos_left_int hx₁ hh0'
      exact ⟨Int.le_trans (Int.min_le_right _ _) hlo, Int.le_trans hhi (Int.le_max_left _ _)⟩
  omega

theorem IntIv.mul_sound {x y : Int} {a b : IntIv}
    (hx : a.mem x) (hy : b.mem y) : (a.mul b).mem (x * y) := by
  cases a with
  | top => simp [IntIv.mul, IntIv.mem]
  | fin l₁ h₁ =>
    cases b with
    | top => simp [IntIv.mul, IntIv.mem]
    | fin l₂ h₂ =>
      rcases hx with ⟨hx₁, hx₂⟩
      rcases hy with ⟨hy₁, hy₂⟩
      have hb := mul_corner_bounds hx₁ hx₂ hy₁ hy₂
      exact IntIv.mkChecked_mem hb.1 hb.2

/-! ============================================================================
    PART 4: STATIC METADATA, S32 PRIMED LOOP WIDENING, & AST
    ============================================================================ -/

/-- Variable identifier (indexed by `Nat` for clean decidable equality). -/
abbrev VarId := Nat

/-- Static type metadata for a variable in `@cryptosafe` (mirrors `StaticTypeMeta`). -/
structure VarMeta where
  taint            : SecLabel
  iv               : IntIv
  isPrimed         : Bool := false
  hasExplicitRange : Bool := false
  deriving DecidableEq, Repr

/-- S32 primed loop variable widening rule:
    If a loop-carried variable is primed (`isPrimed = true`) and carries NO explicit
    range annotation (`hasExplicitRange = false`), its interval MUST widen to `.top`
    rather than pinning to its initial value's interval. -/
def s32WidenLoopVar (m : VarMeta) : VarMeta :=
  if m.isPrimed && !m.hasExplicitRange then
    { m with iv := .top }
  else
    m

/-- Naive (buggy) pre-S32 init-pinning rule kept as a negative control. -/
def buggyPinInitLoopVar (m : VarMeta) : VarMeta := m

theorem s32_unannotated_primed_widens_top (m : VarMeta)
    (hp : m.isPrimed = true) (hr : m.hasExplicitRange = false) :
    (s32WidenLoopVar m).iv = .top := by
  simp [s32WidenLoopVar, hp, hr]

theorem s32_annotated_primed_preserves_iv (m : VarMeta)
    (hr : m.hasExplicitRange = true) :
    (s32WidenLoopVar m).iv = m.iv := by
  simp [s32WidenLoopVar, hr]

theorem s32_nonprimed_preserves_iv (m : VarMeta)
    (hp : m.isPrimed = false) :
    (s32WidenLoopVar m).iv = m.iv := by
  simp [s32WidenLoopVar, hp]

theorem s32_preserves_taint (m : VarMeta) :
    (s32WidenLoopVar m).taint = m.taint := by
  unfold s32WidenLoopVar
  split <;> rfl

theorem s32_widened_valid (m : VarMeta) (hv : m.iv.isValid) :
    (s32WidenLoopVar m).iv.isValid := by
  unfold s32WidenLoopVar
  split
  · trivial
  · exact hv

/-- Static environment mapping `VarId` to `VarMeta`. -/
abbrev StaticEnv := VarId → VarMeta

/-- Array metadata: array length is ALWAYS public and bounded (`0..=MAX_STEP_BND`),
    while element taint and element interval may be secret/bounded. -/
structure ArrMeta where
  elemTaint : SecLabel
  elemIv    : IntIv
  deriving DecidableEq, Repr

/-- Static array environment. -/
abbrev ArrEnv := VarId → ArrMeta

/-- Binary arithmetic operators. -/
inductive ArithOp where
  | add
  | sub
  | mul
  | div
  | mod
  deriving DecidableEq, Repr

/-- Binary comparison / range-bound operators. -/
inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving DecidableEq, Repr

/-- Bitwise shift operators. -/
inductive ShiftOp where
  | shl
  | shr
  deriving DecidableEq, Repr

/-- Core `@cryptosafe` expression AST modeling S32/S34 public vs. secret separation. -/
inductive CsExpr where
  | lit     (k : Int)
  | var     (x : VarId)
  | arrLen  (arr : VarId)
  | arrIdx  (arr : VarId) (idx : CsExpr)
  | neg     (e : CsExpr)
  | arith   (op : ArithOp) (lhs rhs : CsExpr)
  | cmp     (op : CmpOp) (lhs rhs : CsExpr)
  | shift   (op : ShiftOp) (val amt : CsExpr)
  | ifExpr  (cond thenE elseE : CsExpr) (isBlockForm : Bool)
  | ctSel   (cond thenE elseE : CsExpr)
  deriving DecidableEq, Repr

/-- Core `@cryptosafe` statement AST including loop guards and S32 primed bindings. -/
inductive CsStmt where
  | evalExpr  (e : CsExpr)
  | whileLoop (guard : CsExpr) (body : CsExpr)
  | primedLet (x : VarId) (initMeta : VarMeta) (body : CsExpr)
  deriving DecidableEq, Repr

/-- Structured diagnostic codes for fail-closed `@cryptosafe` rejection. -/
inductive CryptoErr where
  | secretDivMod
  | secretShiftAmt
  | secretIndex
  | secretBranch
  | secretLoopGuard
  | unboundedSecretInt
  | unboundedSecretNeg
  deriving DecidableEq, Repr

/-- Result of static `@cryptosafe` checking. -/
inductive CheckRes where
  | ok
  | err (code : CryptoErr)
  deriving DecidableEq, Repr

def CheckRes.isOk : CheckRes → Bool
  | .ok    => true
  | .err _ => false

/-! ============================================================================
    PART 5: STATIC TAINT & INTERVAL INFERENCE + S32/S34 CHECKER
    ============================================================================ -/

/-- Static taint inference for `CsExpr`. -/
def inferTaint (Γ : StaticEnv) (A : ArrEnv) : CsExpr → SecLabel
  | .lit _                 => .pub
  | .var x                 => (s32WidenLoopVar (Γ x)).taint
  | .arrLen _              => .pub
  | .arrIdx arr idx        => (A arr).elemTaint.join (inferTaint Γ A idx)
  | .neg e                 => inferTaint Γ A e
  | .arith _ l r           => (inferTaint Γ A l).join (inferTaint Γ A r)
  | .cmp _ l r             => (inferTaint Γ A l).join (inferTaint Γ A r)
  | .shift _ v a           => (inferTaint Γ A v).join (inferTaint Γ A a)
  | .ifExpr c t f _        => ((inferTaint Γ A c).join (inferTaint Γ A t)).join (inferTaint Γ A f)
  | .ctSel c t f           => ((inferTaint Γ A c).join (inferTaint Γ A t)).join (inferTaint Γ A f)

/-- Static 64-bit interval inference for `CsExpr` (incorporating S32 primed widening). -/
def inferIv (Γ : StaticEnv) (A : ArrEnv) : CsExpr → IntIv
  | .lit k          => IntIv.const k
  | .var x          => (s32WidenLoopVar (Γ x)).iv
  | .arrLen _       => IntIv.loopStep
  | .arrIdx arr _   => (A arr).elemIv
  | .neg e          => (inferIv Γ A e).neg
  | .arith op l r   =>
    match op with
    | .add => (inferIv Γ A l).add (inferIv Γ A r)
    | .sub => (inferIv Γ A l).sub (inferIv Γ A r)
    | .mul => (inferIv Γ A l).mul (inferIv Γ A r)
    | .div => .top
    | .mod => .top
  | .cmp _ _ _      => .fin 0 1
  | .shift _ _ _    => .top
  | .ifExpr _ t f _ => (inferIv Γ A t).join (inferIv Γ A f)
  | .ctSel _ t f    => (inferIv Γ A t).join (inferIv Γ A f)

/-- Interval validity holds for every inferred interval when `Γ` and `A` are valid. -/
def EnvValid (Γ : StaticEnv) (A : ArrEnv) : Prop :=
  (∀ x, (Γ x).iv.isValid) ∧ (∀ a, (A a).elemIv.isValid)

theorem inferIv_valid {Γ : StaticEnv} {A : ArrEnv} (hEnv : EnvValid Γ A) :
    ∀ e, (inferIv Γ A e).isValid
  | .lit k => IntIv.const_valid k
  | .var x => s32_widened_valid (Γ x) (hEnv.1 x)
  | .arrLen _ => IntIv.loopStep_valid
  | .arrIdx arr _ => hEnv.2 arr
  | .neg e => IntIv.neg_valid (inferIv Γ A e)
  | .arith op l r => by
    cases op with
    | add => exact IntIv.add_valid _ _
    | sub => exact IntIv.sub_valid _ _
    | mul => exact IntIv.mul_valid _ _
    | div => trivial
    | mod => trivial
  | .cmp _ _ _ => by
    unfold inferIv IntIv.isValid I64_MIN I64_MAX
    omega
  | .shift _ _ _ => trivial
  | .ifExpr _ t f _ => IntIv.join_valid _ _
  | .ctSel _ t f => IntIv.join_valid _ _

/-- S34 `@cryptosafe` expression checker with strict public vs. secret separation:
    - Public operands (`pub`) in comparisons, range checks, arithmetic, indexing, and
      branches NEVER trigger secret-timing violations.
    - Secret operands (`sec`) are strictly fail-closed:
      * Secret `div`/`mod` → `err .secretDivMod`
      * Secret shift amount → `err .secretShiftAmt`
      * Secret array index → `err .secretIndex`
      * Secret block-form branch → `err .secretBranch`
      * Secret arithmetic (`+`, `-`, `*`) with unbounded operands or overflowing result
        → `err .unboundedSecretInt`
      * Secret unary `-` with unbounded operand or `lo ≤ I64_MIN`
        → `err .unboundedSecretNeg`
      * `ctSel` with any secret operand requires both arms bounded in `i64`. -/
def checkExpr (Γ : StaticEnv) (A : ArrEnv) : CsExpr → CheckRes
  | .lit _ => .ok
  | .var _ => .ok
  | .arrLen _ => .ok
  | .arrIdx _ idx =>
    match checkExpr Γ A idx with
    | .err e => .err e
    | .ok =>
      if inferTaint Γ A idx == .sec then .err .secretIndex
      else .ok
  | .neg e =>
    match checkExpr Γ A e with
    | .err err => .err err
    | .ok =>
      if inferTaint Γ A e == .pub then .ok
      else
        match inferIv Γ A e with
        | .fin lo _ =>
          if decide (lo > I64_MIN) then .ok else .err .unboundedSecretNeg
        | .top => .err .unboundedSecretNeg
  | .arith op l r =>
    match checkExpr Γ A l with
    | .err e => .err e
    | .ok =>
      match checkExpr Γ A r with
      | .err e => .err e
      | .ok =>
        let lt := inferTaint Γ A l
        let rt := inferTaint Γ A r
        if lt.join rt == .pub then
          .ok
        else
          match op with
          | .div | .mod => .err .secretDivMod
          | .add | .sub | .mul =>
            let li := inferIv Γ A l
            let ri := inferIv Γ A r
            let resIv := inferIv Γ A (.arith op l r)
            if li.isBounded && ri.isBounded && resIv.isBounded then .ok
            else .err .unboundedSecretInt
  | .cmp _ l r =>
    match checkExpr Γ A l with
    | .err e => .err e
    | .ok =>
      match checkExpr Γ A r with
      | .err e => .err e
      | .ok =>
        let lt := inferTaint Γ A l
        let rt := inferTaint Γ A r
        if lt.join rt == .pub then
          .ok
        else
          if (inferIv Γ A l).isBounded && (inferIv Γ A r).isBounded then .ok
          else .err .unboundedSecretInt
  | .shift _ v a =>
    match checkExpr Γ A v with
    | .err e => .err e
    | .ok =>
      match checkExpr Γ A a with
      | .err e => .err e
      | .ok =>
        if inferTaint Γ A a == .sec then .err .secretShiftAmt
        else if inferTaint Γ A v == .sec && !(inferIv Γ A v).isBounded then
          .err .unboundedSecretInt
        else .ok
  | .ifExpr c t f isBlk =>
    match checkExpr Γ A c with
    | .err e => .err e
    | .ok =>
      match checkExpr Γ A t with
      | .err e => .err e
      | .ok =>
        match checkExpr Γ A f with
        | .err e => .err e
        | .ok =>
          if inferTaint Γ A c == .sec && isBlk then .err .secretBranch
          else if inferTaint Γ A c == .sec &&
                  (!(inferIv Γ A t).isBounded || !(inferIv Γ A f).isBounded) then
            .err .unboundedSecretInt
          else .ok
  | .ctSel c t f =>
    match checkExpr Γ A c with
    | .err e => .err e
    | .ok =>
      match checkExpr Γ A t with
      | .err e => .err e
      | .ok =>
        match checkExpr Γ A f with
        | .err e => .err e
        | .ok =>
          let allTaint :=
            ((inferTaint Γ A c).join (inferTaint Γ A t)).join (inferTaint Γ A f)
          if allTaint == .sec &&
             (!(inferIv Γ A t).isBounded || !(inferIv Γ A f).isBounded) then
            .err .unboundedSecretInt
          else .ok

/-- Environment update helper. -/
def updateEnv (Γ : StaticEnv) (x : VarId) (m : VarMeta) : StaticEnv :=
  fun y => if y == x then m else Γ y

theorem updateEnv_valid {Γ : StaticEnv} {A : ArrEnv} {x : VarId} {m : VarMeta}
    (hEnv : EnvValid Γ A) (hm : m.iv.isValid) :
    EnvValid (updateEnv Γ x m) A := by
  constructor
  · intro y
    unfold updateEnv
    by_cases hy : y == x
    · simp [hy, hm]
    · simp [hy, hEnv.1 y]
  · exact hEnv.2

/-- S32 + S34 statement checker. -/
def checkStmt (Γ : StaticEnv) (A : ArrEnv) : CsStmt → CheckRes
  | .evalExpr e => checkExpr Γ A e
  | .whileLoop guard body =>
    match checkExpr Γ A guard with
    | .err e => .err e
    | .ok =>
      if inferTaint Γ A guard == .sec then .err .secretLoopGuard
      else checkExpr Γ A body
  | .primedLet x initMeta body =>
    let widened := s32WidenLoopVar initMeta
    checkExpr (updateEnv Γ x widened) A body

/-! ============================================================================
    PART 6: KEY STATIC SEPARATION & FAIL-CLOSED REJECTION THEOREMS
    ============================================================================ -/

/-- S34 Public Comparison Separation:
    Comparing ANY two valid public expressions (including unbounded public integers or
    loop counters) is ALWAYS accepted by `checkExpr`. -/
theorem s34_public_cmp_always_ok (Γ : StaticEnv) (A : ArrEnv)
    (op : CmpOp) (l r : CsExpr)
    (hl_ok : checkExpr Γ A l = .ok) (hr_ok : checkExpr Γ A r = .ok)
    (hl_pub : inferTaint Γ A l = .pub) (hr_pub : inferTaint Γ A r = .pub) :
    checkExpr Γ A (.cmp op l r) = .ok := by
  simp [checkExpr, hl_ok, hr_ok, hl_pub, hr_pub, SecLabel.join]

/-- S34 Public Arithmetic Separation:
    Arithmetic over ANY two valid public expressions (including unbounded public `int`
    and `div`/`mod`) is ALWAYS accepted by `checkExpr`. -/
theorem s34_public_arith_always_ok (Γ : StaticEnv) (A : ArrEnv)
    (op : ArithOp) (l r : CsExpr)
    (hl_ok : checkExpr Γ A l = .ok) (hr_ok : checkExpr Γ A r = .ok)
    (hl_pub : inferTaint Γ A l = .pub) (hr_pub : inferTaint Γ A r = .pub) :
    checkExpr Γ A (.arith op l r) = .ok := by
  simp [checkExpr, hl_ok, hr_ok, hl_pub, hr_pub, SecLabel.join]

/-- S34 Public Loop Guard Separation:
    A loop guarded by any valid public condition (e.g., `i < arr.len`) with a valid body
    is ALWAYS accepted by `checkStmt`. -/
theorem s34_public_loop_guard_ok (Γ : StaticEnv) (A : ArrEnv)
    (guard body : CsExpr)
    (hg_ok : checkExpr Γ A guard = .ok) (hb_ok : checkExpr Γ A body = .ok)
    (hg_pub : inferTaint Γ A guard = .pub) :
    checkStmt Γ A (.whileLoop guard body) = .ok := by
  simp [checkStmt, hg_ok, hb_ok, hg_pub]

/-- S34 Public Array Index Separation:
    Indexing a secret array with a valid public index is ALWAYS accepted. -/
theorem s34_public_index_ok (Γ : StaticEnv) (A : ArrEnv)
    (arr : VarId) (idx : CsExpr)
    (hi_ok : checkExpr Γ A idx = .ok) (hi_pub : inferTaint Γ A idx = .pub) :
    checkExpr Γ A (.arrIdx arr idx) = .ok := by
  simp [checkExpr, hi_ok, hi_pub]

/-- S34 Fail-Closed Secret `div`:
    If either operand of `div` is secret, `checkExpr` ALWAYS rejects fail-closed. -/
theorem s34_secret_div_fail_closed (Γ : StaticEnv) (A : ArrEnv)
    (l r : CsExpr)
    (hsec : inferTaint Γ A l = .sec ∨ inferTaint Γ A r = .sec) :
    (checkExpr Γ A (.arith .div l r)).isOk = false := by
  unfold checkExpr
  cases hl : checkExpr Γ A l with
  | err _ => rfl
  | ok =>
    cases hr : checkExpr Γ A r with
    | err _ => rfl
    | ok =>
      have hj : (inferTaint Γ A l).join (inferTaint Γ A r) = .sec :=
        (SecLabel.join_eq_sec_iff _ _).mpr hsec
      simp [hj, CheckRes.isOk]

/-- S34 Fail-Closed Secret `mod`:
    If either operand of `mod` is secret, `checkExpr` ALWAYS rejects fail-closed. -/
theorem s34_secret_mod_fail_closed (Γ : StaticEnv) (A : ArrEnv)
    (l r : CsExpr)
    (hsec : inferTaint Γ A l = .sec ∨ inferTaint Γ A r = .sec) :
    (checkExpr Γ A (.arith .mod l r)).isOk = false := by
  unfold checkExpr
  cases hl : checkExpr Γ A l with
  | err _ => rfl
  | ok =>
    cases hr : checkExpr Γ A r with
    | err _ => rfl
    | ok =>
      have hj : (inferTaint Γ A l).join (inferTaint Γ A r) = .sec :=
        (SecLabel.join_eq_sec_iff _ _).mpr hsec
      simp [hj, CheckRes.isOk]

/-- S34 Fail-Closed Unbounded Secret Arithmetic:
    Any arithmetic (`+`, `-`, `*`, `div`, `mod`) involving a secret operand where either
    operand is unbounded (`.top`) is ALWAYS rejected fail-closed. -/
theorem s34_unbounded_secret_arith_fail_closed (Γ : StaticEnv) (A : ArrEnv)
    (op : ArithOp) (l r : CsExpr)
    (hsec : inferTaint Γ A l = .sec ∨ inferTaint Γ A r = .sec)
    (hunb : inferIv Γ A l = .top ∨ inferIv Γ A r = .top) :
    (checkExpr Γ A (.arith op l r)).isOk = false := by
  unfold checkExpr
  cases hl : checkExpr Γ A l with
  | err _ => rfl
  | ok =>
    cases hr : checkExpr Γ A r with
    | err _ => rfl
    | ok =>
      have hj : (inferTaint Γ A l).join (inferTaint Γ A r) = .sec :=
        (SecLabel.join_eq_sec_iff _ _).mpr hsec
      cases op with
      | div => simp [hj, CheckRes.isOk]
      | mod => simp [hj, CheckRes.isOk]
      | add | sub | mul =>
        rcases hunb with hl_top | hr_top
        · simp [hj, hl_top, IntIv.isBounded, CheckRes.isOk]
        · simp [hj, hr_top, IntIv.isBounded, CheckRes.isOk]

/-- S34 Fail-Closed Secret Loop Guard:
    Any `whileLoop` whose guard depends on a secret is ALWAYS rejected fail-closed. -/
theorem s34_secret_loop_guard_fail_closed (Γ : StaticEnv) (A : ArrEnv)
    (guard body : CsExpr) (hsec : inferTaint Γ A guard = .sec) :
    (checkStmt Γ A (.whileLoop guard body)).isOk = false := by
  cases hg : checkExpr Γ A guard with
  | err _ => simp [checkStmt, hg, CheckRes.isOk]
  | ok => simp [checkStmt, hg, hsec, CheckRes.isOk]

/-- S34 Fail-Closed Secret Array Index:
    Indexing any array with a secret expression is ALWAYS rejected fail-closed. -/
theorem s34_secret_index_fail_closed (Γ : StaticEnv) (A : ArrEnv)
    (arr : VarId) (idx : CsExpr) (hsec : inferTaint Γ A idx = .sec) :
    (checkExpr Γ A (.arrIdx arr idx)).isOk = false := by
  unfold checkExpr
  cases hi : checkExpr Γ A idx with
  | err _ => rfl
  | ok => simp [hsec, CheckRes.isOk]

/-- S34 Fail-Closed Secret Block Branch:
    A block-form `if` whose condition is secret is ALWAYS rejected fail-closed. -/
theorem s34_secret_block_branch_fail_closed (Γ : StaticEnv) (A : ArrEnv)
    (c t f : CsExpr) (hsec : inferTaint Γ A c = .sec) :
    (checkExpr Γ A (.ifExpr c t f true)).isOk = false := by
  unfold checkExpr
  cases hc : checkExpr Γ A c with
  | err _ => rfl
  | ok =>
    cases ht : checkExpr Γ A t with
    | err _ => rfl
    | ok =>
      cases hf : checkExpr Γ A f with
      | err _ => rfl
      | ok => simp [hsec, CheckRes.isOk]

/-- S32 + S34 Combined Theorem (Arithmetic):
    An unannotated primed secret loop variable (`isPrimed = true`, `hasExplicitRange = false`,
    `taint = sec`) bound via `primedLet` is ALWAYS rejected fail-closed when used in any
    binary arithmetic operation `op (var x) r`. -/
theorem s32_s34_unbounded_secret_primed_loop_arith_fail_closed
    (Γ : StaticEnv) (A : ArrEnv) (x : VarId) (m : VarMeta)
    (op : ArithOp) (r : CsExpr)
    (hsec : m.taint = .sec)
    (hp : m.isPrimed = true)
    (hr : m.hasExplicitRange = false) :
    (checkStmt Γ A (.primedLet x m (.arith op (.var x) r))).isOk = false := by
  unfold checkStmt
  let Γ' := updateEnv Γ x (s32WidenLoopVar m)
  have ht : inferTaint Γ' A (.var x) = .sec := by
    simp [Γ', inferTaint, updateEnv, s32WidenLoopVar, hp, hr, hsec]
  have hiv : inferIv Γ' A (.var x) = .top := by
    simp [Γ', inferIv, updateEnv, s32WidenLoopVar, hp, hr]
  exact s34_unbounded_secret_arith_fail_closed Γ' A op (.var x) r (Or.inl ht) (Or.inl hiv)

/-- S32 + S34 Combined Theorem (Comparison):
    An unannotated primed secret loop variable bound via `primedLet` is ALSO rejected
    fail-closed when compared against any expression `cmp op (var x) r`. -/
theorem s32_s34_unbounded_secret_primed_loop_cmp_fail_closed
    (Γ : StaticEnv) (A : ArrEnv) (x : VarId) (m : VarMeta)
    (op : CmpOp) (r : CsExpr)
    (hsec : m.taint = .sec)
    (hp : m.isPrimed = true)
    (hr : m.hasExplicitRange = false) :
    (checkStmt Γ A (.primedLet x m (.cmp op (.var x) r))).isOk = false := by
  let Γ' := updateEnv Γ x (s32WidenLoopVar m)
  cases hcr : checkExpr Γ' A r with
  | err _ => simp [checkStmt, checkExpr, Γ', hcr, CheckRes.isOk]
  | ok =>
    have ht : inferTaint Γ' A (.var x) = .sec := by
      simp [Γ', inferTaint, updateEnv, s32WidenLoopVar, hp, hr, hsec]
    have hiv : inferIv Γ' A (.var x) = .top := by
      simp [Γ', inferIv, updateEnv, s32WidenLoopVar, hp, hr]
    simp [checkStmt, checkExpr, Γ', hcr, ht, hiv, SecLabel.join, IntIv.isBounded, CheckRes.isOk]

/-! ============================================================================
    PART 7: CONCRETE SEMANTICS, TIMING OBSERVATION TRACE, & NON-INTERFERENCE
    ============================================================================ -/

/-- Concrete scalar store mapping `VarId` to exact mathematical integer `Int`. -/
abbrev ValStore := VarId → Int

/-- Concrete array store: length (bounded by `MAX_STEP_BND`) and element lookup. -/
structure ConcreteArr where
  len  : Int
  elem : Int → Int

abbrev ArrStore := VarId → ConcreteArr

/-- Observable microarchitectural / timing leakage events emitted during execution:
    - `memIdx arr i`: cache-line / memory access at index `i`
    - `branch b`: control-flow branch outcome `b`
    - `loopIter b`: loop continuation/termination branch outcome `b`
    - `divEvent a b`: variable-latency hardware division/modulo operands
    - `shiftAmt k`: variable-latency shift amount
    - `bigIntAlloc val`: variable-time heap allocation for unbounded `int` outside `i64`
    - `inlineCtOp`: constant-time fixed-latency `i64` ALU op (operand-independent!) -/
inductive ObsEvent where
  | memIdx (arr : VarId) (i : Int)
  | branch (b : Bool)
  | loopIter (b : Bool)
  | divEvent (a b : Int)
  | shiftAmt (k : Int)
  | bigIntAlloc (val : Int)
  | inlineCtOp
  deriving DecidableEq, Repr

abbrev ObsTrace := List ObsEvent

/-- Concrete binary arithmetic evaluation. -/
def evalArithOp : ArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => if b == 0 then 0 else a / b
  | .mod, a, b => if b == 0 then 0 else a % b

/-- Concrete comparison evaluation (`1` for true, `0` for false). -/
def evalCmpOp : CmpOp → Int → Int → Int
  | .lt, a, b => if decide (a < b) then 1 else 0
  | .le, a, b => if decide (a ≤ b) then 1 else 0
  | .gt, a, b => if decide (a > b) then 1 else 0
  | .ge, a, b => if decide (a ≥ b) then 1 else 0
  | .eq, a, b => if a == b then 1 else 0
  | .ne, a, b => if a != b then 1 else 0

/-- Concrete shift evaluation. -/
def evalShiftOp : ShiftOp → Int → Int → Int
  | .shl, v, a => v * (2 ^ a.toNat)
  | .shr, v, a => v / (2 ^ a.toNat)

/-- Concrete value + observable timing/memory/allocation trace evaluation of `CsExpr`. -/
def evalExpr (Γ : StaticEnv) (A : ArrEnv) (ρ : ValStore) (σ : ArrStore) :
    CsExpr → Int × ObsTrace
  | .lit k => (k, [])
  | .var x => (ρ x, [])
  | .arrLen arr => ((σ arr).len, [])
  | .arrIdx arr idx =>
    let (iv, tr) := evalExpr Γ A ρ σ idx
    ((σ arr).elem iv, tr ++ [.memIdx arr iv])
  | .neg e =>
    let (v, tr) := evalExpr Γ A ρ σ e
    let res := -v
    let ev := if fitsI64Bool v && fitsI64Bool res then .inlineCtOp else .bigIntAlloc res
    (res, tr ++ [ev])
  | .arith op l r =>
    let (lv, ltr) := evalExpr Γ A ρ σ l
    let (rv, rtr) := evalExpr Γ A ρ σ r
    let res := evalArithOp op lv rv
    let ev :=
      match op with
      | .div | .mod => .divEvent lv rv
      | .add | .sub | .mul =>
        if fitsI64Bool lv && fitsI64Bool rv && fitsI64Bool res then .inlineCtOp
        else .bigIntAlloc res
    (res, ltr ++ rtr ++ [ev])
  | .cmp op l r =>
    let (lv, ltr) := evalExpr Γ A ρ σ l
    let (rv, rtr) := evalExpr Γ A ρ σ r
    let res := evalCmpOp op lv rv
    let ev :=
      if fitsI64Bool lv && fitsI64Bool rv then .inlineCtOp
      else .bigIntAlloc (lv - rv)
    (res, ltr ++ rtr ++ [ev])
  | .shift op v a =>
    let (vv, vtr) := evalExpr Γ A ρ σ v
    let (av, atr) := evalExpr Γ A ρ σ a
    let res := evalShiftOp op vv av
    let ev := if fitsI64Bool vv then .inlineCtOp else .bigIntAlloc vv
    (res, vtr ++ atr ++ [.shiftAmt av, ev])
  | .ifExpr c t f isBlk =>
    let (cv, ctr) := evalExpr Γ A ρ σ c
    let (tv, ttr) := evalExpr Γ A ρ σ t
    let (fv, ftr) := evalExpr Γ A ρ σ f
    let condBool := cv != 0
    if isBlk || inferTaint Γ A c == .pub then
      if condBool then (tv, ctr ++ [.branch true] ++ ttr)
      else (fv, ctr ++ [.branch false] ++ ftr)
    else
      let ev := if fitsI64Bool tv && fitsI64Bool fv then .inlineCtOp else .bigIntAlloc (tv - fv)
      (if condBool then tv else fv, ctr ++ ttr ++ ftr ++ [ev])
  | .ctSel c t f =>
    let (cv, ctr) := evalExpr Γ A ρ σ c
    let (tv, ttr) := evalExpr Γ A ρ σ t
    let (fv, ftr) := evalExpr Γ A ρ σ f
    let ev := if fitsI64Bool tv && fitsI64Bool fv then .inlineCtOp else .bigIntAlloc (tv - fv)
    (if cv != 0 then tv else fv, ctr ++ ttr ++ ftr ++ [ev])

/-- Bounded-fuel concrete execution trace for `CsStmt` (including `whileLoop` iterations). -/
def evalWhileFuel (Γ : StaticEnv) (A : ArrEnv) (ρ : ValStore) (σ : ArrStore)
    (guard body : CsExpr) : Nat → ObsTrace
  | 0 => []
  | fuel + 1 =>
    let (gv, gtr) := evalExpr Γ A ρ σ guard
    if gv != 0 then
      let (_, btr) := evalExpr Γ A ρ σ body
      gtr ++ [.loopIter true] ++ btr ++ evalWhileFuel Γ A ρ σ guard body fuel
    else
      gtr ++ [.loopIter false]

/-- Concrete store update helper. -/
def updateStore (ρ : ValStore) (x : VarId) (v : Int) : ValStore :=
  fun y => if y == x then v else ρ y

/-- Concrete statement trace evaluation for `CsStmt`. -/
def evalStmt (Γ : StaticEnv) (A : ArrEnv) (ρ : ValStore) (σ : ArrStore)
    (fuel : Nat) (initVal : Int) : CsStmt → ObsTrace
  | .evalExpr e => (evalExpr Γ A ρ σ e).2
  | .whileLoop guard body => evalWhileFuel Γ A ρ σ guard body fuel
  | .primedLet x initMeta body =>
    let Γ' := updateEnv Γ x (s32WidenLoopVar initMeta)
    let ρ' := updateStore ρ x initVal
    (evalExpr Γ' A ρ' σ body).2

/-- Store conformance: every variable and array element respects its static interval
    (after S32 widening), and array lengths lie in `0..=MAX_STEP_BND`. -/
def StoreConforms (Γ : StaticEnv) (A : ArrEnv) (ρ : ValStore) (σ : ArrStore) : Prop :=
  (∀ x, (s32WidenLoopVar (Γ x)).iv.mem (ρ x)) ∧
  (∀ a, IntIv.loopStep.mem (σ a).len ∧ ∀ i, (A a).elemIv.mem ((σ a).elem i))

/-- Low-equivalence of two concrete stores with respect to static environments `(Γ, A)`:
    all `.pub` variables hold equal values, all array lengths are equal, and all `.pub`
    arrays hold equal elements at every index. Secret variables/elements may differ arbitrarily. -/
def LowEq (Γ : StaticEnv) (A : ArrEnv)
    (ρ₁ ρ₂ : ValStore) (σ₁ σ₂ : ArrStore) : Prop :=
  (∀ x, (s32WidenLoopVar (Γ x)).taint = .pub → ρ₁ x = ρ₂ x) ∧
  (∀ a, (σ₁ a).len = (σ₂ a).len) ∧
  (∀ a, (A a).elemTaint = .pub → ∀ i, (σ₁ a).elem i = (σ₂ a).elem i)

/-- Interval Soundness Theorem:
    For any conforming concrete store, `evalExpr` always produces a value inside `inferIv`. -/
theorem evalExpr_interval_sound {Γ : StaticEnv} {A : ArrEnv}
    {ρ : ValStore} {σ : ArrStore} (hConf : StoreConforms Γ A ρ σ) :
    ∀ e, (inferIv Γ A e).mem (evalExpr Γ A ρ σ e).1
  | .lit k => IntIv.const_mem k
  | .var x => hConf.1 x
  | .arrLen arr => (hConf.2 arr).1
  | .arrIdx arr idx => (hConf.2 arr).2 (evalExpr Γ A ρ σ idx).1
  | .neg e => IntIv.neg_sound (evalExpr_interval_sound hConf e)
  | .arith op l r => by
    have hl := evalExpr_interval_sound hConf l
    have hr := evalExpr_interval_sound hConf r
    cases op with
    | add => exact IntIv.add_sound hl hr
    | sub => exact IntIv.sub_sound hl hr
    | mul => exact IntIv.mul_sound hl hr
    | div => trivial
    | mod => trivial
  | .cmp op l r => by
    unfold evalExpr inferIv IntIv.mem evalCmpOp
    cases op <;> simp <;> split <;> omega
  | .shift _ _ _ => trivial
  | .ifExpr _ t f _ => by
    have ht := evalExpr_interval_sound hConf t
    have hf := evalExpr_interval_sound hConf f
    unfold evalExpr inferIv
    simp only
    split
    · split
      · exact IntIv.join_mem_left ht
      · exact IntIv.join_mem_right hf
    · split
      · exact IntIv.join_mem_left ht
      · exact IntIv.join_mem_right hf
  | .ctSel _ t f => by
    have ht := evalExpr_interval_sound hConf t
    have hf := evalExpr_interval_sound hConf f
    unfold evalExpr inferIv
    simp only
    split
    · exact IntIv.join_mem_left ht
    · exact IntIv.join_mem_right hf

/-- Helper: if `inferIv` is bounded and valid, the evaluated value fits in `i64`. -/
theorem evalExpr_fitsI64_of_bounded {Γ : StaticEnv} {A : ArrEnv}
    {ρ : ValStore} {σ : ArrStore}
    (hValid : EnvValid Γ A) (hConf : StoreConforms Γ A ρ σ)
    {e : CsExpr} (hb : (inferIv Γ A e).isBounded = true) :
    fitsI64Bool (evalExpr Γ A ρ σ e).1 = true := by
  rw [fitsI64Bool_eq_true_iff]
  exact IntIv.mem_fitsI64 (inferIv_valid hValid e) hb (evalExpr_interval_sound hConf e)

/-- Helper: if `inferIv` is `.fin lo hi` with `lo > I64_MIN`, both `v` and `-v` fit in `i64`. -/
theorem evalExpr_neg_fitsI64 {Γ : StaticEnv} {A : ArrEnv}
    {ρ : ValStore} {σ : ArrStore}
    (hValid : EnvValid Γ A) (hConf : StoreConforms Γ A ρ σ)
    {e : CsExpr} {lo hi : Int}
    (hiv : inferIv Γ A e = .fin lo hi) (hgt : lo > I64_MIN) :
    fitsI64Bool (evalExpr Γ A ρ σ e).1 = true ∧
    fitsI64Bool (-(evalExpr Γ A ρ σ e).1) = true := by
  have hmem := evalExpr_interval_sound hConf e
  have hv := inferIv_valid hValid e
  rw [hiv] at hmem hv
  rcases hv with ⟨hmin, _, hmax⟩
  rcases hmem with ⟨hlo, hhi⟩
  constructor
  · rw [fitsI64Bool_eq_true_iff]
    exact ⟨Int.le_trans hmin hlo, Int.le_trans hhi hmax⟩
  · rw [fitsI64Bool_eq_true_iff]
    unfold fitsI64 I64_MIN I64_MAX at *
    omega

/-- MASTER EXPRESSION NON-INTERFERENCE THEOREM (`cryptosafe_expr_noninterference`):
    For ANY expression `e` accepted by `checkExpr Γ A e = .ok`, and ANY two low-equivalent
    conforming concrete stores `(ρ₁, σ₁)` and `(ρ₂, σ₂)`:
    1. Their observable timing/memory/allocation traces are IDENTICAL:
       `(evalExpr Γ A ρ₁ σ₁ e).2 = (evalExpr Γ A ρ₂ σ₂ e).2`.
    2. If `inferTaint Γ A e = .pub`, their concrete result values are IDENTICAL:
       `(evalExpr Γ A ρ₁ σ₁ e).1 = (evalExpr Γ A ρ₂ σ₂ e).1`. -/
theorem cryptosafe_expr_noninterference
    {Γ : StaticEnv} {A : ArrEnv}
    {ρ₁ ρ₂ : ValStore} {σ₁ σ₂ : ArrStore}
    (hValid : EnvValid Γ A)
    (hConf₁ : StoreConforms Γ A ρ₁ σ₁)
    (hConf₂ : StoreConforms Γ A ρ₂ σ₂)
    (hLow : LowEq Γ A ρ₁ ρ₂ σ₁ σ₂) :
    ∀ e, checkExpr Γ A e = .ok →
      (evalExpr Γ A ρ₁ σ₁ e).2 = (evalExpr Γ A ρ₂ σ₂ e).2 ∧
      (inferTaint Γ A e = .pub → (evalExpr Γ A ρ₁ σ₁ e).1 = (evalExpr Γ A ρ₂ σ₂ e).1)
  | .lit _, _ => ⟨rfl, fun _ => rfl⟩
  | .var x, _ => ⟨rfl, fun hpub => hLow.1 x hpub⟩
  | .arrLen arr, _ => ⟨rfl, fun _ => hLow.2.1 arr⟩
  | .arrIdx arr idx, hok => by
    unfold checkExpr at hok
    cases hidx : checkExpr Γ A idx with
    | err _ => simp [hidx] at hok
    | ok =>
      simp [hidx] at hok
      have hidx_pub : inferTaint Γ A idx = .pub := by
        cases ht : inferTaint Γ A idx <;> simp [ht] at hok ⊢
      have ih := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow idx hidx
      have hidx_val : (evalExpr Γ A ρ₁ σ₁ idx).1 = (evalExpr Γ A ρ₂ σ₂ idx).1 := ih.2 hidx_pub
      constructor
      · simp [evalExpr, ih.1, hidx_val]
      · intro hpub
        simp [inferTaint] at hpub
        have h_elem_pub : (A arr).elemTaint = .pub :=
          ((SecLabel.join_eq_pub_iff _ _).mp hpub).1
        simp [evalExpr, hidx_val, hLow.2.2 arr h_elem_pub]
  | .neg e, hok => by
    unfold checkExpr at hok
    cases he : checkExpr Γ A e with
    | err _ => simp [he] at hok
    | ok =>
      simp [he] at hok
      have ih := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow e he
      cases ht : inferTaint Γ A e with
      | pub =>
        have hv : (evalExpr Γ A ρ₁ σ₁ e).1 = (evalExpr Γ A ρ₂ σ₂ e).1 := ih.2 ht
        constructor
        · simp [evalExpr, ih.1, hv]
        · intro _; simp [evalExpr, hv]
      | sec =>
        simp [ht] at hok
        cases hiv : inferIv Γ A e with
        | top => simp [hiv] at hok
        | fin lo hi =>
          simp [hiv] at hok
          have hf₁ := evalExpr_neg_fitsI64 hValid hConf₁ hiv hok
          have hf₂ := evalExpr_neg_fitsI64 hValid hConf₂ hiv hok
          constructor
          · simp [evalExpr, ih.1, hf₁.1, hf₁.2, hf₂.1, hf₂.2]
          · intro hpub; simp [inferTaint, ht] at hpub
  | .arith op l r, hok => by
    unfold checkExpr at hok
    cases hl : checkExpr Γ A l with
    | err _ => simp [hl] at hok
    | ok =>
      cases hr : checkExpr Γ A r with
      | err _ => simp [hl, hr] at hok
      | ok =>
        simp [hl, hr] at hok
        have ihl := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow l hl
        have ihr := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow r hr
        cases hj : (inferTaint Γ A l).join (inferTaint Γ A r) with
        | pub =>
          have ⟨hl_pub, hr_pub⟩ := (SecLabel.join_eq_pub_iff _ _).mp hj
          have hlv := ihl.2 hl_pub
          have hrv := ihr.2 hr_pub
          constructor
          · simp [evalExpr, ihl.1, ihr.1, hlv, hrv]
          · intro _; simp [evalExpr, hlv, hrv]
        | sec =>
          simp [hj] at hok
          cases op with
          | div => simp at hok
          | mod => simp at hok
          | add | sub | mul =>
            simp only [ite_eq_left_iff, reduceCtorEq, imp_false,
              Classical.not_not] at hok
            rcases hok with ⟨⟨hbl, hbr⟩, hbres⟩
            have hfl₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbl
            have hfr₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbr
            have hfl₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbl
            have hfr₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbr
            have hfres₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbres
            have hfres₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbres
            constructor
            · simp only [evalExpr] at hfres₁ hfres₂ ⊢
              simp [ihl.1, ihr.1, hfl₁, hfr₁, hfres₁, hfl₂, hfr₂, hfres₂]
            · intro hpub; simp [inferTaint, hj] at hpub
  | .cmp op l r, hok => by
    unfold checkExpr at hok
    cases hl : checkExpr Γ A l with
    | err _ => simp [hl] at hok
    | ok =>
      cases hr : checkExpr Γ A r with
      | err _ => simp [hl, hr] at hok
      | ok =>
        simp [hl, hr] at hok
        have ihl := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow l hl
        have ihr := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow r hr
        cases hj : (inferTaint Γ A l).join (inferTaint Γ A r) with
        | pub =>
          have ⟨hl_pub, hr_pub⟩ := (SecLabel.join_eq_pub_iff _ _).mp hj
          have hlv := ihl.2 hl_pub
          have hrv := ihr.2 hr_pub
          constructor
          · simp [evalExpr, ihl.1, ihr.1, hlv, hrv]
          · intro _; simp [evalExpr, hlv, hrv]
        | sec =>
          simp [hj] at hok
          rcases hok with ⟨hbl, hbr⟩
          have hfl₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbl
          have hfr₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbr
          have hfl₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbl
          have hfr₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbr
          constructor
          · simp [evalExpr, ihl.1, ihr.1, hfl₁, hfr₁, hfl₂, hfr₂]
          · intro hpub; simp [inferTaint, hj] at hpub
  | .shift op v a, hok => by
    unfold checkExpr at hok
    cases hv : checkExpr Γ A v with
    | err _ => simp [hv] at hok
    | ok =>
      cases ha : checkExpr Γ A a with
      | err _ => simp [hv, ha] at hok
      | ok =>
        simp [hv, ha] at hok
        have ihv := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow v hv
        have iha := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow a ha
        have ha_pub : inferTaint Γ A a = .pub := by
          cases hta : inferTaint Γ A a <;> simp [hta] at hok ⊢
        have hav := iha.2 ha_pub
        cases htv : inferTaint Γ A v with
        | pub =>
          have hvv := ihv.2 htv
          constructor
          · simp [evalExpr, ihv.1, iha.1, hvv, hav]
          · intro _; simp [evalExpr, hvv, hav]
        | sec =>
          simp [ha_pub, htv] at hok
          have hfv₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hok
          have hfv₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hok
          constructor
          · simp [evalExpr, ihv.1, iha.1, hav, hfv₁, hfv₂]
          · intro hpub; simp [inferTaint, htv, SecLabel.join] at hpub
  | .ifExpr c t f isBlk, hok => by
    unfold checkExpr at hok
    cases hc : checkExpr Γ A c with
    | err _ => simp [hc] at hok
    | ok =>
      cases ht : checkExpr Γ A t with
      | err _ => simp [hc, ht] at hok
      | ok =>
        cases hf : checkExpr Γ A f with
        | err _ => simp [hc, ht, hf] at hok
        | ok =>
          simp [hc, ht, hf] at hok
          have ihc := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow c hc
          have iht := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow t ht
          have ihf := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow f hf
          cases htc : inferTaint Γ A c with
          | pub =>
            have hcv := ihc.2 htc
            constructor
            · simp only [evalExpr, htc, beq_self_eq_true, Bool.or_true, ↓reduceIte,
                ihc.1, hcv, iht.1, ihf.1]
              split <;> rfl
            · intro hpub
              simp only [inferTaint, htc, SecLabel.join_pub_left] at hpub
              have ⟨htt, htf⟩ := (SecLabel.join_eq_pub_iff _ _).mp hpub
              simp only [evalExpr, htc, beq_self_eq_true, Bool.or_true, ↓reduceIte,
                hcv, iht.2 htt, ihf.2 htf]
              split <;> rfl
          | sec =>
            cases isBlk with
            | true => simp [htc] at hok
            | false =>
              simp [htc] at hok
              rcases hok with ⟨hbt, hbf⟩
              have hft₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbt
              have hff₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbf
              have hft₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbt
              have hff₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbf
              constructor
              · simp [evalExpr, htc, ihc.1, iht.1, ihf.1, hft₁, hff₁, hft₂, hff₂]
              · intro hpub; simp [inferTaint, htc, SecLabel.join] at hpub
  | .ctSel c t f, hok => by
    unfold checkExpr at hok
    cases hc : checkExpr Γ A c with
    | err _ => simp [hc] at hok
    | ok =>
      cases ht : checkExpr Γ A t with
      | err _ => simp [hc, ht] at hok
      | ok =>
        cases hf : checkExpr Γ A f with
        | err _ => simp [hc, ht, hf] at hok
        | ok =>
          simp [hc, ht, hf] at hok
          have ihc := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow c hc
          have iht := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow t ht
          have ihf := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow f hf
          cases hall : ((inferTaint Γ A c).join (inferTaint Γ A t)).join (inferTaint Γ A f) with
          | pub =>
            have ⟨hct, htf⟩ := (SecLabel.join_eq_pub_iff _ _).mp hall
            have ⟨htc, htt⟩ := (SecLabel.join_eq_pub_iff _ _).mp hct
            have hcv := ihc.2 htc
            have htv := iht.2 htt
            have hfv := ihf.2 htf
            constructor
            · simp [evalExpr, ihc.1, iht.1, ihf.1, htv, hfv]
            · intro _; simp [evalExpr, hcv, htv, hfv]
          | sec =>
            simp [hall] at hok
            rcases hok with ⟨hbt, hbf⟩
            have hft₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbt
            have hff₁ := evalExpr_fitsI64_of_bounded hValid hConf₁ hbf
            have hft₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbt
            have hff₂ := evalExpr_fitsI64_of_bounded hValid hConf₂ hbf
            constructor
            · simp [evalExpr, ihc.1, iht.1, ihf.1, hft₁, hff₁, hft₂, hff₂]
            · intro hpub; simp [inferTaint, hall] at hpub

/-- Corollary: Public range & bound comparisons NEVER trigger secret-timing leaks.
    For any two valid public expressions `l`, `r` (even unbounded public `int`),
    `cmp op l r` passes `checkExpr` AND produces identical traces and results across
    all low-equivalent concrete stores. -/
theorem public_range_comparison_never_leaks
    {Γ : StaticEnv} {A : ArrEnv}
    {ρ₁ ρ₂ : ValStore} {σ₁ σ₂ : ArrStore}
    (hValid : EnvValid Γ A)
    (hConf₁ : StoreConforms Γ A ρ₁ σ₁)
    (hConf₂ : StoreConforms Γ A ρ₂ σ₂)
    (hLow : LowEq Γ A ρ₁ ρ₂ σ₁ σ₂)
    (op : CmpOp) (l r : CsExpr)
    (hl_ok : checkExpr Γ A l = .ok) (hr_ok : checkExpr Γ A r = .ok)
    (hl_pub : inferTaint Γ A l = .pub) (hr_pub : inferTaint Γ A r = .pub) :
    checkExpr Γ A (.cmp op l r) = .ok ∧
    (evalExpr Γ A ρ₁ σ₁ (.cmp op l r)).2 = (evalExpr Γ A ρ₂ σ₂ (.cmp op l r)).2 ∧
    (evalExpr Γ A ρ₁ σ₁ (.cmp op l r)).1 = (evalExpr Γ A ρ₂ σ₂ (.cmp op l r)).1 := by
  have hok := s34_public_cmp_always_ok Γ A op l r hl_ok hr_ok hl_pub hr_pub
  have hni := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow (.cmp op l r) hok
  have hpub : inferTaint Γ A (.cmp op l r) = .pub := by
    simp [inferTaint, hl_pub, hr_pub, SecLabel.join]
  exact ⟨hok, hni.1, hni.2 hpub⟩

/-- Inductive non-interference for `whileLoop` execution under arbitrary fuel. -/
theorem evalWhileFuel_noninterference
    {Γ : StaticEnv} {A : ArrEnv}
    {ρ₁ ρ₂ : ValStore} {σ₁ σ₂ : ArrStore}
    (hValid : EnvValid Γ A)
    (hConf₁ : StoreConforms Γ A ρ₁ σ₁)
    (hConf₂ : StoreConforms Γ A ρ₂ σ₂)
    (hLow : LowEq Γ A ρ₁ ρ₂ σ₁ σ₂)
    {guard body : CsExpr}
    (hg_ok : checkExpr Γ A guard = .ok)
    (hb_ok : checkExpr Γ A body = .ok)
    (hg_pub : inferTaint Γ A guard = .pub) :
    ∀ fuel, evalWhileFuel Γ A ρ₁ σ₁ guard body fuel =
            evalWhileFuel Γ A ρ₂ σ₂ guard body fuel
  | 0 => rfl
  | fuel + 1 => by
    have ihg := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow guard hg_ok
    have ihb := cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow body hb_ok
    have hgv : (evalExpr Γ A ρ₁ σ₁ guard).1 = (evalExpr Γ A ρ₂ σ₂ guard).1 := ihg.2 hg_pub
    have ih_fuel := evalWhileFuel_noninterference hValid hConf₁ hConf₂ hLow hg_ok hb_ok hg_pub fuel
    simp [evalWhileFuel, ihg.1, ihb.1, hgv, ih_fuel]

/-- Helper: `s32WidenLoopVar` is idempotent. -/
theorem s32WidenLoopVar_idem (m : VarMeta) :
    s32WidenLoopVar (s32WidenLoopVar m) = s32WidenLoopVar m := by
  unfold s32WidenLoopVar
  by_cases h : m.isPrimed && !m.hasExplicitRange
  · simp [h]
  · simp [h]

/-- MASTER STATEMENT NON-INTERFERENCE THEOREM (`cryptosafe_stmt_noninterference`):
    For ANY statement `s` accepted by `checkStmt Γ A s = .ok`, any fuel `fuel`, and any
    two low-equivalent conforming concrete stores `(ρ₁, σ₁)` and `(ρ₂, σ₂)` (with a
    conforming `initVal` for `primedLet`), `evalStmt` produces IDENTICAL observable traces. -/
theorem cryptosafe_stmt_noninterference
    {Γ : StaticEnv} {A : ArrEnv}
    {ρ₁ ρ₂ : ValStore} {σ₁ σ₂ : ArrStore}
    (hValid : EnvValid Γ A)
    (hConf₁ : StoreConforms Γ A ρ₁ σ₁)
    (hConf₂ : StoreConforms Γ A ρ₂ σ₂)
    (hLow : LowEq Γ A ρ₁ ρ₂ σ₁ σ₂)
    (fuel : Nat) (initVal : Int) :
    ∀ s, checkStmt Γ A s = .ok →
      (∀ x m body, s = .primedLet x m body → m.iv.isValid ∧ (s32WidenLoopVar m).iv.mem initVal) →
      evalStmt Γ A ρ₁ σ₁ fuel initVal s = evalStmt Γ A ρ₂ σ₂ fuel initVal s
  | .evalExpr e, hok, _ =>
    (cryptosafe_expr_noninterference hValid hConf₁ hConf₂ hLow e hok).1
  | .whileLoop guard body, hok, _ => by
    unfold checkStmt at hok
    cases hg : checkExpr Γ A guard with
    | err _ => simp [hg] at hok
    | ok =>
      simp [hg] at hok
      have hg_pub : inferTaint Γ A guard = .pub := by
        cases ht : inferTaint Γ A guard <;> simp [ht] at hok ⊢
      simp [hg_pub] at hok
      exact evalWhileFuel_noninterference hValid hConf₁ hConf₂ hLow hg hok hg_pub fuel
  | .primedLet x m body, hok, hInit => by
    have ⟨hmValid, hmMem⟩ := hInit x m body rfl
    unfold checkStmt at hok
    unfold evalStmt
    let Γ' := updateEnv Γ x (s32WidenLoopVar m)
    have hValid' : EnvValid Γ' A := updateEnv_valid hValid (s32_widened_valid m hmValid)
    have hConf₁' : StoreConforms Γ' A (updateStore ρ₁ x initVal) σ₁ := by
      constructor
      · intro y
        unfold Γ' updateEnv updateStore
        by_cases hy : y == x
        · simp [hy, s32WidenLoopVar_idem, hmMem]
        · simp [hy, hConf₁.1 y]
      · exact hConf₁.2
    have hConf₂' : StoreConforms Γ' A (updateStore ρ₂ x initVal) σ₂ := by
      constructor
      · intro y
        unfold Γ' updateEnv updateStore
        by_cases hy : y == x
        · simp [hy, s32WidenLoopVar_idem, hmMem]
        · simp [hy, hConf₂.1 y]
      · exact hConf₂.2
    have hLow' : LowEq Γ' A (updateStore ρ₁ x initVal) (updateStore ρ₂ x initVal) σ₁ σ₂ := by
      refine ⟨?_, hLow.2.1, hLow.2.2⟩
      intro y hyPub
      unfold Γ' updateEnv at hyPub
      unfold updateStore
      by_cases hy : y == x
      · simp [hy]
      · simp [hy] at hyPub ⊢
        exact hLow.1 y hyPub
    exact (cryptosafe_expr_noninterference hValid' hConf₁' hConf₂' hLow' body hok).1

/-! ============================================================================
    PART 8: CONSTRUCTIVE NEGATIVE CONTROL — WHY BUGGY INIT-PINNING IS UNSOUND
    ============================================================================ -/

/-- A concrete primed secret loop variable initialized to `0` (`[0, 0]`) with NO explicit
    range annotation (`isPrimed = true`, `hasExplicitRange = false`). -/
def exPrimedSecretUnannotated : VarMeta :=
  { taint := .sec, iv := .fin 0 0, isPrimed := true, hasExplicitRange := false }

/-- Under the buggy pre-S32 init-pinning rule, `exPrimedSecretUnannotated` stays pinned
    to `[0, 0]`, so `x' + 1` looks bounded (`[1, 1] ⊆ i64`). -/
theorem buggy_pin_init_accepts_unannotated_primed :
    (buggyPinInitLoopVar exPrimedSecretUnannotated).iv = .fin 0 0 ∧
    ((buggyPinInitLoopVar exPrimedSecretUnannotated).iv.add (IntIv.const 1)).isBounded = true := by
  decide

/-- Under S32 widening, `exPrimedSecretUnannotated` widens to `.top` and `x' + 1` is
    rejected fail-closed with `.err .unboundedSecretInt`. -/
theorem s32_widening_rejects_unannotated_primed :
    (s32WidenLoopVar exPrimedSecretUnannotated).iv = .top ∧
    checkStmt (fun _ => { taint := .pub, iv := .top }) (fun _ => { elemTaint := .pub, elemIv := .top })
      (.primedLet 0 exPrimedSecretUnannotated (.arith .add (.var 0) (.lit 1)))
      = .err .unboundedSecretInt := by
  decide

/-- Constructive timing-leak witness if `x'` reaches `I64_MAX` on a later loop iteration:
    two secret values `v₁ = 0` and `v₂ = I64_MAX` produce DIFFERENT observable traces for
    `x' + 1` (`[inlineCtOp]` vs `[bigIntAlloc (I64_MAX + 1)]`), proving why S32 widening
    is mandatory for constant-time soundness. -/
theorem primed_overflow_timing_leak_witness :
    let Γ : StaticEnv := fun _ => { taint := .sec, iv := .top }
    let A : ArrEnv := fun _ => { elemTaint := .pub, elemIv := .top }
    let σ : ArrStore := fun _ => { len := 0, elem := fun _ => 0 }
    let ρ₁ : ValStore := fun _ => 0
    let ρ₂ : ValStore := fun _ => I64_MAX
    let e := CsExpr.arith .add (.var 0) (.lit 1)
    (evalExpr Γ A ρ₁ σ e).2 = [.inlineCtOp] ∧
    (evalExpr Γ A ρ₂ σ e).2 = [.bigIntAlloc (I64_MAX + 1)] ∧
    (evalExpr Γ A ρ₁ σ e).2 ≠ (evalExpr Γ A ρ₂ σ e).2 := by
  decide

/-! ============================================================================
    PART 9: EXECUTABLE `decide` WITNESS THEOREMS (POSITIVE & NEGATIVE CONTROLS)
    ============================================================================ -/

/-- Sample `@cryptosafe` static environment:
    - var 0: public loop counter `i ∈ [0, MAX_STEP_BND]`
    - var 1: public unbounded integer bound `n : int` (`.top`)
    - var 2: secret bounded byte `k ∈ [0, 255]`
    - var 3: secret unbounded integer `s : int` (`.top`)
    - var 4: secret bounded near-max `m ∈ [I64_MAX - 5, I64_MAX]`
    - var 5: secret primed loop variable WITH explicit range `[0, 255]`
    - var 6: secret primed loop variable WITHOUT explicit range (initialized `[0, 0]`) -/
def sampleEnv : StaticEnv
  | 0 => { taint := .pub, iv := IntIv.loopStep }
  | 1 => { taint := .pub, iv := .top }
  | 2 => { taint := .sec, iv := .fin 0 255 }
  | 3 => { taint := .sec, iv := .top }
  | 4 => { taint := .sec, iv := .fin (I64_MAX - 5) I64_MAX }
  | 5 => { taint := .sec, iv := .fin 0 255, isPrimed := true, hasExplicitRange := true }
  | 6 => { taint := .sec, iv := .fin 0 0,   isPrimed := true, hasExplicitRange := false }
  | _ => { taint := .pub, iv := .top }

/-- Sample array environment:
    - arr 0: secret byte array (`elemTaint = sec`, `elemIv = [0, 255]`)
    - arr 1: public integer array (`elemTaint = pub`, `elemIv = .top`) -/
def sampleArrEnv : ArrEnv
  | 0 => { elemTaint := .sec, elemIv := .fin 0 255 }
  | _ => { elemTaint := .pub, elemIv := .top }

-- POSITIVE WITNESS 1: Public loop counter `i < arr0.len` (even on secret array!) is OK.
theorem witness_pos_public_loop_counter_lt_arrlen :
    checkExpr sampleEnv sampleArrEnv (.cmp .lt (.var 0) (.arrLen 0)) = .ok := by
  decide

-- POSITIVE WITNESS 2: Public unbounded integer comparison `n <= i + 100` is OK.
theorem witness_pos_public_unbounded_cmp :
    checkExpr sampleEnv sampleArrEnv
      (.cmp .le (.var 1) (.arith .add (.var 0) (.lit 100))) = .ok := by
  decide

-- POSITIVE WITNESS 3: Public unbounded `div` (`n / 16`) is OK (zero secret dependency).
theorem witness_pos_public_unbounded_div :
    checkExpr sampleEnv sampleArrEnv (.arith .div (.var 1) (.lit 16)) = .ok := by
  decide

-- POSITIVE WITNESS 4: Public `while (i < arr0.len)` reading secret element `arr0[i] + k` is OK.
theorem witness_pos_public_loop_secret_bounded_body :
    checkStmt sampleEnv sampleArrEnv
      (.whileLoop
        (.cmp .lt (.var 0) (.arrLen 0))
        (.arith .add (.arrIdx 0 (.var 0)) (.var 2))) = .ok := by
  decide

-- POSITIVE WITNESS 5: Secret primed loop variable WITH explicit range `[0, 255]` in `x5 + k` is OK.
theorem witness_pos_annotated_secret_primed_add :
    checkExpr sampleEnv sampleArrEnv (.arith .add (.var 5) (.var 2)) = .ok := by
  decide

-- POSITIVE WITNESS 6: Branchless `ctSel` on secret comparison `k < 128` with bounded arms is OK.
theorem witness_pos_ct_select_secret_bounded :
    checkExpr sampleEnv sampleArrEnv
      (.ctSel (.cmp .lt (.var 2) (.lit 128)) (.var 2) (.lit 0)) = .ok := by
  decide

-- NEGATIVE WITNESS 1: Unannotated primed secret loop var `x6 + 1` is REJECTED fail-closed.
theorem witness_neg_unannotated_secret_primed_add :
    checkExpr sampleEnv sampleArrEnv (.arith .add (.var 6) (.lit 1))
      = .err .unboundedSecretInt := by
  decide

-- NEGATIVE WITNESS 2: Unbounded secret `int` arithmetic `s + 1` is REJECTED fail-closed.
theorem witness_neg_unbounded_secret_add :
    checkExpr sampleEnv sampleArrEnv (.arith .add (.var 3) (.lit 1))
      = .err .unboundedSecretInt := by
  decide

-- NEGATIVE WITNESS 3: Bounded secret `div` (`k / 3`) is REJECTED fail-closed.
theorem witness_neg_secret_div_rejected :
    checkExpr sampleEnv sampleArrEnv (.arith .div (.var 2) (.lit 3))
      = .err .secretDivMod := by
  decide

-- NEGATIVE WITNESS 4: Bounded secret `mod` (`k % 16`) is REJECTED fail-closed.
theorem witness_neg_secret_mod_rejected :
    checkExpr sampleEnv sampleArrEnv (.arith .mod (.var 2) (.lit 16))
      = .err .secretDivMod := by
  decide

-- NEGATIVE WITNESS 5: Overflowing secret arithmetic (`m + 10` where `m ∈ [I64_MAX-5, I64_MAX]`)
-- is REJECTED fail-closed.
theorem witness_neg_secret_overflow_rejected :
    checkExpr sampleEnv sampleArrEnv (.arith .add (.var 4) (.lit 10))
      = .err .unboundedSecretInt := by
  decide

-- NEGATIVE WITNESS 6: Secret loop guard (`while (k < 10)`) is REJECTED fail-closed.
theorem witness_neg_secret_loop_guard_rejected :
    checkStmt sampleEnv sampleArrEnv
      (.whileLoop (.cmp .lt (.var 2) (.lit 10)) (.lit 0))
      = .err .secretLoopGuard := by
  decide

-- NEGATIVE WITNESS 7: Secret array index (`arr0[k]`) is REJECTED fail-closed.
theorem witness_neg_secret_array_index_rejected :
    checkExpr sampleEnv sampleArrEnv (.arrIdx 0 (.var 2))
      = .err .secretIndex := by
  decide

-- NEGATIVE WITNESS 8: Secret shift amount (`k << k`) is REJECTED fail-closed.
theorem witness_neg_secret_shift_amt_rejected :
    checkExpr sampleEnv sampleArrEnv (.shift .shl (.var 2) (.var 2))
      = .err .secretShiftAmt := by
  decide

-- NEGATIVE WITNESS 9: Secret block-form `if` is REJECTED fail-closed.
theorem witness_neg_secret_block_if_rejected :
    checkExpr sampleEnv sampleArrEnv
      (.ifExpr (.cmp .lt (.var 2) (.lit 128)) (.lit 1) (.lit 0) true)
      = .err .secretBranch := by
  decide

-- NEGATIVE WITNESS 10: Secret unary negation on `[I64_MIN, 0]` is REJECTED fail-closed.
theorem witness_neg_secret_neg_i64min_rejected :
    let Γ : StaticEnv := fun _ => { taint := .sec, iv := .fin I64_MIN 0 }
    checkExpr Γ sampleArrEnv (.neg (.var 0)) = .err .unboundedSecretNeg := by
  decide

/-! ============================================================================
    PART 10: EXECUTABLE `#eval` SMOKE CHECKS
    ============================================================================ -/

#eval checkExpr sampleEnv sampleArrEnv (.cmp .lt (.var 0) (.arrLen 0))
#eval checkStmt sampleEnv sampleArrEnv
        (.whileLoop (.cmp .lt (.var 0) (.arrLen 0)) (.arith .add (.arrIdx 0 (.var 0)) (.var 2)))
#eval checkExpr sampleEnv sampleArrEnv (.arith .add (.var 6) (.lit 1))
#eval checkExpr sampleEnv sampleArrEnv (.arith .div (.var 2) (.lit 3))
#eval checkStmt sampleEnv sampleArrEnv (.whileLoop (.cmp .lt (.var 2) (.lit 10)) (.lit 0))

end ZedVerify.Stage1S32S34CryptosafePublicRangeSound
