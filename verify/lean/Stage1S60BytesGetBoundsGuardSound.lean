/-
  Wave 60 — Stage 1 `CLAUDE_AUDIT S60` Parts A & B: Negated Branch Range
  Narrowing, Loop Record-Field Range Narrowing, and `Bytes.get(i)` Bounds-Guarded
  Totality vs. Unguarded `#outOfBounds` Rejection Soundness
  (`verify/lean/Stage1S60BytesGetBoundsGuardSound.lean`).

  NOTE ON SCOPE:
  This file is a formal soundness proof about a self-contained Lean 4 model of
  the Zed Stage 1 compiler invariant/pass (`CLAUDE_AUDIT S60` Parts A & B across
  `zed/selfhost/stage1_driver/lower_call.zed`, `lower_rt.zed`, `lower_rt_str.zed`,
  and the Stage 1 range-refinement / bounds-guard checker). It uses pure Lean 4
  `Init` only (zero Mathlib or external dependencies, zero extra axioms).

  Formalized components:
  1. Extended-endpoint integer range lattice (`Bound`, `Range`, `I64_MIN`, `I64_MAX`)
     supporting unbounded (`int[0..]`, `(-∞, -1]`) and finite (`int[0..=I64_MAX]`)
     intervals, meet (`inter`), join (`join`), subtyping (`subrange`), and
     decidable emptiness (`isEmpty`).
  2. Part A — Negated branch range narrowing:
     - Comparison operators (`<`, `<=`, `>`, `>=`, `==`, `!=`) with exact involutive
       negation (`CmpOp.negate`), structured boolean guards (`Guard`) with De Morgan
       negation (`Guard.negate`), and sound `then`/`else` interval refinement.
     - Interval arithmetic for `-n`, `0 - n`, and `c - n` under `n < 0`, `n >= 0`,
       and `n <= c`: proves `int[0..]` acceptance while proving that finite
       `int[0..=I64_MAX]` MUST reject `0 - n` under `n < 0` due to the `-I64_MIN`
       (`9223372036854775808 = I64_MAX + 1`) overflow boundary.
     - Unreachable call-site constant pruning (`f(5)` / `f(-5)` dead branch
       elimination) and fail-closed `E_TYPE_MISMATCH` rejection for unnegated `u(n)`
       under `n < 0`.
  3. Part A/B Bridge — Loop index & record-field range narrowing:
     - Operational semantics of Zed `loop i { initial .f = ...; while g; f' = ... }`
       over record states (`ConcreteState`), inductive preservation of loop-carried
       record-field lower bounds across arbitrary `t : Nat` iterations, join
       soundness for conditional (`if`/`match`) field updates, and simultaneous
       narrowing of loop index `i` and record fields under `while` guards.
  4. Part B — `Bytes.get(i)` / `Bytes.byte_at(i)` / `bs[i]` bounds-guarded totality
     vs. unguarded `#outOfBounds` rejection:
     - Concrete byte-buffer operational semantics (`BytesBuf`, `evalBytesChecked`,
       `evalBytesUnchecked`) and `lower_str_bytes_method` `idx_total` dispatch.
     - Soundness of `indexProvenInBounds`: guarded loops, two-sided `if` guards,
       and refined `int[0..=N]` + upper-bound guards discharge totality (`idx_total
       = true`) so unchecked lowering agrees identically with checked semantics and
       never traps with `#outOfBounds`.
     - Fail-closed rejection of completely unguarded and half-guarded (`i < bs.len`
       only or `i >= 0` only) `Bytes.get` / `Bytes.byte_at` accesses, with concrete
       out-of-bounds counterexamples.
  5. End-to-end Part A + Part B composition (negated branch non-negativity feeding
     a `Bytes.get` upper-bound guard) plus executable `decide` witnesses and
     counterexamples mirroring the Stage 1 S60 regression suite.
-/

namespace ZedVerify.Stage1S60BytesGetBoundsGuardSound

/-! ## 1. Signed 64-Bit Integer Constants and Extended-Endpoint Range Lattice -/

/-- Minimum signed 64-bit integer: `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer: `2^63 - 1`. -/
def I64_MAX : Int := 9223372036854775807

/-- Membership predicate for signed 64-bit integers. -/
def InI64 (z : Int) : Prop := I64_MIN ≤ z ∧ z ≤ I64_MAX

/-- Extended integer endpoint supporting unbounded refinement types (`int[0..]`). -/
inductive Bound where
  | negInf
  | fin (v : Int)
  | posInf
  deriving DecidableEq, Repr

/-- Lower-bound satisfaction: `b ≤ z`. -/
def Bound.leInt : Bound → Int → Prop
  | .negInf, _ => True
  | .fin a,  z => a ≤ z
  | .posInf, _ => False

/-- Upper-bound satisfaction: `z ≤ b`. -/
def Bound.geInt : Bound → Int → Prop
  | .negInf, _ => False
  | .fin b,  z => z ≤ b
  | .posInf, _ => True

/-- Total order on extended bounds (`a ≤ b`). -/
def Bound.le : Bound → Bound → Bool
  | .negInf, _       => true
  | .fin _,  .negInf => false
  | .fin a,  .fin b  => decide (a ≤ b)
  | .fin _,  .posInf => true
  | .posInf, .posInf => true
  | .posInf, _       => false

/-- Maximum of two extended bounds (used for lower-bound intersection). -/
def Bound.max : Bound → Bound → Bound
  | .negInf, b       => b
  | a,       .negInf => a
  | .posInf, _       => .posInf
  | _,       .posInf => .posInf
  | .fin a,  .fin b  => .fin (if a ≤ b then b else a)

/-- Minimum of two extended bounds (used for upper-bound intersection). -/
def Bound.min : Bound → Bound → Bound
  | .posInf, b       => b
  | a,       .posInf => a
  | .negInf, _       => .negInf
  | _,       .negInf => .negInf
  | .fin a,  .fin b  => .fin (if a ≤ b then a else b)

/-- Negation of an extended bound (`-(-∞) = +∞`, `-(+∞) = -∞`, `-(fin v) = fin (-v)`). -/
def Bound.neg : Bound → Bound
  | .negInf => .posInf
  | .fin v  => .fin (-v)
  | .posInf => .negInf

/-- Adding an integer constant to an extended bound. -/
def Bound.addConst (c : Int) : Bound → Bound
  | .negInf => .negInf
  | .fin v  => .fin (c + v)
  | .posInf => .posInf

/-- Closed extended integer range `[lo, hi]`. Represents `⊥` whenever `lo > hi`. -/
structure Range where
  lo : Bound
  hi : Bound
  deriving DecidableEq, Repr

/-- Concrete integer membership in a `Range`. -/
def Range.mem (r : Range) (z : Int) : Prop :=
  r.lo.leInt z ∧ r.hi.geInt z

/-- Decidable emptiness check (`¬ (lo ≤ hi)`). -/
def Range.isEmpty (r : Range) : Bool :=
  !(Bound.le r.lo r.hi)

/-- Canonical empty range `⊥`. -/
def Range.empty : Range := ⟨.posInf, .negInf⟩

/-- Unconstrained mathematical integer range `(-∞, +∞)`. -/
def Range.top : Range := ⟨.negInf, .posInf⟩

/-- Signed 64-bit integer range `[I64_MIN, I64_MAX]`. -/
def Range.i64 : Range := ⟨.fin I64_MIN, .fin I64_MAX⟩

/-- Unbounded non-negative range `int[0..]`. -/
def Range.nonNeg : Range := ⟨.fin 0, .posInf⟩

/-- Finite non-negative i64 range `int[0..=I64_MAX]`. -/
def Range.nonNegI64 : Range := ⟨.fin 0, .fin I64_MAX⟩

/-- Finite closed range `int[a..=b]`. -/
def Range.closed (a b : Int) : Range := ⟨.fin a, .fin b⟩

/-- Singleton constant range `[k, k]`. -/
def Range.const (k : Int) : Range := ⟨.fin k, .fin k⟩

/-- Lattice meet (intersection) of two ranges. -/
def Range.inter (r1 r2 : Range) : Range :=
  ⟨Bound.max r1.lo r2.lo, Bound.min r1.hi r2.hi⟩

/-- Lattice join (convex hull) of two ranges, handling empty operands precisely. -/
def Range.join (r1 r2 : Range) : Range :=
  if r1.isEmpty then r2
  else if r2.isEmpty then r1
  else ⟨Bound.min r1.lo r2.lo, Bound.max r1.hi r2.hi⟩

/-- Decidable subrange check `r1 ⊆ r2` (`⊥` is a subrange of every range). -/
def Range.subrange (r1 r2 : Range) : Bool :=
  if r1.isEmpty then true
  else Bound.le r2.lo r1.lo && Bound.le r1.hi r2.hi

/-- Decidable check that a range guarantees non-negativity (`0 ≤ z` for all `z ∈ r`). -/
def Range.isNonNeg (r : Range) : Bool :=
  r.subrange Range.nonNeg

/-! ### 1.1 Fundamental Lattice Soundness Lemmas -/

theorem bound_le_refl (b : Bound) : Bound.le b b = true := by
  cases b with
  | negInf => rfl
  | posInf => rfl
  | fin v  => simp [Bound.le]

theorem bound_le_posInf (b : Bound) : Bound.le b .posInf = true := by
  cases b <;> rfl

theorem bound_negInf_le (b : Bound) : Bound.le .negInf b = true := by
  cases b <;> rfl

theorem bound_le_trans {a b c : Bound}
    (h1 : Bound.le a b = true) (h2 : Bound.le b c = true) :
    Bound.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [Bound.le] at h1 h2 ⊢
  omega

theorem bound_leInt_mono {a b : Bound} {z : Int}
    (hle : Bound.le a b = true) (hb : b.leInt z) : a.leInt z := by
  cases a <;> cases b <;> simp [Bound.le, Bound.leInt] at hle hb ⊢
  omega

theorem bound_geInt_mono {a b : Bound} {z : Int}
    (hle : Bound.le a b = true) (ha : a.geInt z) : b.geInt z := by
  cases a <;> cases b <;> simp [Bound.le, Bound.geInt] at hle ha ⊢
  omega

theorem bound_le_of_leInt_geInt {a b : Bound} {z : Int}
    (ha : a.leInt z) (hb : b.geInt z) : Bound.le a b = true := by
  cases a <;> cases b <;> simp [Bound.le, Bound.leInt, Bound.geInt] at ha hb ⊢
  omega

theorem bound_max_leInt_iff (a b : Bound) (z : Int) :
    (Bound.max a b).leInt z ↔ a.leInt z ∧ b.leInt z := by
  cases a <;> cases b <;> simp [Bound.max, Bound.leInt]
  rename_i x y
  split <;> omega

theorem bound_min_geInt_iff (a b : Bound) (z : Int) :
    (Bound.min a b).geInt z ↔ a.geInt z ∧ b.geInt z := by
  cases a <;> cases b <;> simp [Bound.min, Bound.geInt]
  rename_i x y
  split <;> omega

theorem bound_min_le_left (a b : Bound) : Bound.le (Bound.min a b) a = true := by
  cases a <;> cases b <;> simp [Bound.min, Bound.le]
  rename_i x y
  split <;> omega

theorem bound_min_le_right (a b : Bound) : Bound.le (Bound.min a b) b = true := by
  cases a <;> cases b <;> simp [Bound.min, Bound.le]
  rename_i x y
  split <;> omega

theorem bound_le_max_left (a b : Bound) : Bound.le a (Bound.max a b) = true := by
  cases a <;> cases b <;> simp [Bound.max, Bound.le]
  rename_i x y
  split <;> omega

theorem bound_le_max_right (a b : Bound) : Bound.le b (Bound.max a b) = true := by
  cases a <;> cases b <;> simp [Bound.max, Bound.le]
  rename_i x y
  split <;> omega

/-- An empty range contains no integers. -/
theorem range_isEmpty_sound {r : Range} (he : r.isEmpty = true) (z : Int) :
    ¬ r.mem z := by
  intro ⟨hlo, hhi⟩
  have hle : Bound.le r.lo r.hi = true := bound_le_of_leInt_geInt hlo hhi
  simp [Range.isEmpty, hle] at he

/-- Any inhabited range is non-empty. -/
theorem range_not_isEmpty_of_mem {r : Range} {z : Int} (hm : r.mem z) :
    r.isEmpty = false := by
  cases he : r.isEmpty with
  | false => rfl
  | true  => exact False.elim (range_isEmpty_sound he z hm)

/-- Exact characterization of `Range.inter` membership. -/
theorem range_inter_mem_iff (r1 r2 : Range) (z : Int) :
    (r1.inter r2).mem z ↔ r1.mem z ∧ r2.mem z := by
  simp only [Range.inter, Range.mem, bound_max_leInt_iff, bound_min_geInt_iff]
  constructor
  · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  · intro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Soundness of `Range.join` on the left operand. -/
theorem range_join_mem_left {r1 r2 : Range} {z : Int} (hm : r1.mem z) :
    (r1.join r2).mem z := by
  have he1 : r1.isEmpty = false := range_not_isEmpty_of_mem hm
  unfold Range.join
  rw [he1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases he2 : r2.isEmpty with
  | true  => exact hm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨bound_leInt_mono (bound_min_le_left r1.lo r2.lo) hm.1,
           bound_geInt_mono (bound_le_max_left r1.hi r2.hi) hm.2⟩

/-- Soundness of `Range.join` on the right operand. -/
theorem range_join_mem_right {r1 r2 : Range} {z : Int} (hm : r2.mem z) :
    (r1.join r2).mem z := by
  have he2 : r2.isEmpty = false := range_not_isEmpty_of_mem hm
  unfold Range.join
  cases he1 : r1.isEmpty with
  | true  => exact hm
  | false =>
    rw [he2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨bound_leInt_mono (bound_min_le_right r1.lo r2.lo) hm.1,
           bound_geInt_mono (bound_le_max_right r1.hi r2.hi) hm.2⟩

/-- Soundness of `Range.subrange`: `r1 ⊆ r2` preserves all concrete members. -/
theorem range_subrange_sound {r1 r2 : Range} {z : Int}
    (hsub : r1.subrange r2 = true) (hm : r1.mem z) : r2.mem z := by
  have he : r1.isEmpty = false := range_not_isEmpty_of_mem hm
  simp only [Range.subrange, he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsub
  exact ⟨bound_leInt_mono hsub.1 hm.1, bound_geInt_mono hsub.2 hm.2⟩

/-- Reflexivity of `Range.subrange`. -/
theorem range_subrange_refl (r : Range) : r.subrange r = true := by
  unfold Range.subrange
  cases r.isEmpty with
  | true  => rfl
  | false => simp [bound_le_refl]

/-- Transitivity of `Range.subrange`. -/
theorem range_subrange_trans {r1 r2 r3 : Range}
    (h12 : r1.subrange r2 = true) (h23 : r2.subrange r3 = true) :
    r1.subrange r3 = true := by
  unfold Range.subrange at h12 h23 ⊢
  cases he1 : r1.isEmpty with
  | true  => rfl
  | false =>
    simp only [he1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h12 ⊢
    cases he2 : r2.isEmpty with
    | true =>
      have h1le : Bound.le r1.lo r1.hi = true := by
        simp [Range.isEmpty] at he1
        exact he1
      have h2le : Bound.le r2.lo r2.hi = true :=
        bound_le_trans h12.1 (bound_le_trans h1le h12.2)
      simp [Range.isEmpty, h2le] at he2
    | false =>
      simp only [he2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h23
      exact ⟨bound_le_trans h23.1 h12.1, bound_le_trans h12.2 h23.2⟩

/-- `Range.isNonNeg` guarantees `0 ≤ z` for every member `z`. -/
theorem range_isNonNeg_sound {r : Range} {z : Int}
    (hnn : r.isNonNeg = true) (hm : r.mem z) : 0 ≤ z :=
  (range_subrange_sound hnn hm).1

/-- `Range.isNonNeg` simplifies directly to `r.isEmpty || Bound.le (.fin 0) r.lo`. -/
theorem range_isNonNeg_of_lo {r : Range} (hlo : Bound.le (.fin 0) r.lo = true) :
    r.isNonNeg = true := by
  unfold Range.isNonNeg Range.subrange
  cases r.isEmpty with
  | true  => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Range.nonNeg, Bool.and_eq_true]
    exact ⟨hlo, bound_le_posInf r.hi⟩

/-- `Range.const k` contains `z` iff `z = k`. -/
theorem range_const_mem_iff (k z : Int) : (Range.const k).mem z ↔ z = k := by
  simp [Range.const, Range.mem, Bound.leInt, Bound.geInt]
  omega

/-- `Range.i64` membership is identical to `InI64`. -/
theorem range_i64_mem_iff (z : Int) : Range.i64.mem z ↔ InI64 z := by
  rfl

/-! ## 2. Part A — Negated Branch Range Narrowing, Subtraction, and Dead-Branch Pruning -/

/-- Comparison operators supported in Stage 1 branch and loop guards. -/
inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  deriving DecidableEq, Repr

/-- Exact boolean negation of a comparison operator (used on `else` branches). -/
def CmpOp.negate : CmpOp → CmpOp
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

/-- Concrete evaluation of a comparison operator on two integers. -/
def CmpOp.eval : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

/-- `CmpOp.negate` is an involution. -/
theorem cmpOp_negate_involutive (op : CmpOp) : op.negate.negate = op := by
  cases op <;> rfl

/-- `CmpOp.negate` is exact with respect to boolean negation of `CmpOp.eval`. -/
theorem cmpOp_eval_negate (op : CmpOp) (a b : Int) :
    op.negate.eval a b = !(op.eval a b) := by
  cases op with
  | lt =>
    by_cases h : a < b
    · have hge : ¬ (a ≥ b) := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hge]
    · have hge : a ≥ b := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hge]
  | le =>
    by_cases h : a ≤ b
    · have hgt : ¬ (a > b) := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hgt]
    · have hgt : a > b := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hgt]
  | gt =>
    by_cases h : a > b
    · have hle : ¬ (a ≤ b) := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hle]
    · have hle : a ≤ b := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hle]
  | ge =>
    by_cases h : a ≥ b
    · have hlt : ¬ (a < b) := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hlt]
    · have hlt : a < b := by omega
      simp [CmpOp.negate, CmpOp.eval, h, hlt]
  | eq =>
    by_cases h : a = b
    · simp [CmpOp.negate, CmpOp.eval, h]
    · simp [CmpOp.negate, CmpOp.eval, h]
  | ne =>
    by_cases h : a = b
    · simp [CmpOp.negate, CmpOp.eval, h]
    · simp [CmpOp.negate, CmpOp.eval, h]

/-- Helper for `!= k` refinement on the lower endpoint. -/
def narrowNeLo (r : Range) (k : Int) : Range :=
  match r.lo with
  | .fin a => if a == k then { lo := .fin (k + 1), hi := r.hi } else r
  | _      => r

/-- Helper for `!= k` refinement on the upper endpoint. -/
def narrowNeHi (r : Range) (k : Int) : Range :=
  match r.hi with
  | .fin b => if b == k then { lo := r.lo, hi := .fin (k - 1) } else r
  | _      => r

/-- Narrow an integer range `r` by the atomic fact `x <op> k`. -/
def narrowRange (r : Range) (op : CmpOp) (k : Int) : Range :=
  match op with
  | .lt => r.inter ⟨.negInf, .fin (k - 1)⟩
  | .le => r.inter ⟨.negInf, .fin k⟩
  | .gt => r.inter ⟨.fin (k + 1), .posInf⟩
  | .ge => r.inter ⟨.fin k, .posInf⟩
  | .eq => r.inter (Range.const k)
  | .ne => narrowNeHi (narrowNeLo r k) k

theorem narrowNeLo_sound {r : Range} {k z : Int} (hm : r.mem z) (hne : z ≠ k) :
    (narrowNeLo r k).mem z := by
  unfold narrowNeLo
  cases hlo : r.lo with
  | negInf => exact hm
  | posInf => exact hm
  | fin a =>
    dsimp only
    by_cases hak : a = k
    · subst hak
      simp only [beq_self_eq_true, ↓reduceIte]
      have hza : a ≤ z := by
        have h1 := hm.1
        rw [hlo] at h1
        exact h1
      exact ⟨by simp [Bound.leInt]; omega, hm.2⟩
    · simp only [beq_false_of_ne hak, Bool.false_eq_true, ↓reduceIte]
      exact hm

theorem narrowNeHi_sound {r : Range} {k z : Int} (hm : r.mem z) (hne : z ≠ k) :
    (narrowNeHi r k).mem z := by
  unfold narrowNeHi
  cases hhi : r.hi with
  | negInf => exact hm
  | posInf => exact hm
  | fin b =>
    dsimp only
    by_cases hbk : b = k
    · subst hbk
      simp only [beq_self_eq_true, ↓reduceIte]
      have hzb : z ≤ b := by
        have h2 := hm.2
        rw [hhi] at h2
        exact h2
      exact ⟨hm.1, by simp [Bound.geInt]; omega⟩
    · simp only [beq_false_of_ne hbk, Bool.false_eq_true, ↓reduceIte]
      exact hm

theorem narrowNeLo_subrange (r : Range) (k : Int) :
    (narrowNeLo r k).subrange r = true := by
  unfold narrowNeLo
  cases hlo : r.lo with
  | negInf => exact range_subrange_refl r
  | posInf => exact range_subrange_refl r
  | fin a =>
    dsimp only
    by_cases hak : a = k
    · subst hak
      simp only [beq_self_eq_true, ↓reduceIte]
      unfold Range.subrange
      cases ({ lo := Bound.fin (a + 1), hi := r.hi } : Range).isEmpty with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        exact ⟨by rw [hlo]; simp [Bound.le]; omega, bound_le_refl r.hi⟩
    · simp only [beq_false_of_ne hak, Bool.false_eq_true, ↓reduceIte]
      exact range_subrange_refl r

theorem narrowNeHi_subrange (r : Range) (k : Int) :
    (narrowNeHi r k).subrange r = true := by
  unfold narrowNeHi
  cases hhi : r.hi with
  | negInf => exact range_subrange_refl r
  | posInf => exact range_subrange_refl r
  | fin b =>
    dsimp only
    by_cases hbk : b = k
    · subst hbk
      simp only [beq_self_eq_true, ↓reduceIte]
      unfold Range.subrange
      cases ({ lo := r.lo, hi := Bound.fin (b - 1) } : Range).isEmpty with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        exact ⟨bound_le_refl r.lo, by rw [hhi]; simp [Bound.le]; omega⟩
    · simp only [beq_false_of_ne hbk, Bool.false_eq_true, ↓reduceIte]
      exact range_subrange_refl r

/-- Soundness of `narrowRange` on the `then` branch (`op.eval z k = true`). -/
theorem narrowRange_sound {r : Range} {op : CmpOp} {k z : Int}
    (hm : r.mem z) (hcmp : op.eval z k = true) :
    (narrowRange r op k).mem z := by
  cases op with
  | lt =>
    rw [narrowRange, range_inter_mem_iff]
    simp [CmpOp.eval] at hcmp
    exact ⟨hm, trivial, by simp [Bound.geInt]; omega⟩
  | le =>
    rw [narrowRange, range_inter_mem_iff]
    simp [CmpOp.eval] at hcmp
    exact ⟨hm, trivial, by simp [Bound.geInt]; omega⟩
  | gt =>
    rw [narrowRange, range_inter_mem_iff]
    simp [CmpOp.eval] at hcmp
    exact ⟨hm, by simp [Bound.leInt]; omega, trivial⟩
  | ge =>
    rw [narrowRange, range_inter_mem_iff]
    simp [CmpOp.eval] at hcmp
    exact ⟨hm, by simp [Bound.leInt]; omega, trivial⟩
  | eq =>
    rw [narrowRange, range_inter_mem_iff]
    simp [CmpOp.eval] at hcmp
    exact ⟨hm, (range_const_mem_iff k z).2 hcmp⟩
  | ne =>
    simp [CmpOp.eval] at hcmp
    exact narrowNeHi_sound (narrowNeLo_sound hm hcmp) hcmp

/-- Soundness of negated `else`-branch narrowing (`op.eval z k = false`). -/
theorem narrowRange_else_sound {r : Range} {op : CmpOp} {k z : Int}
    (hm : r.mem z) (hcmp : op.eval z k = false) :
    (narrowRange r op.negate k).mem z := by
  have hneg : op.negate.eval z k = true := by
    rw [cmpOp_eval_negate, hcmp]
    rfl
  exact narrowRange_sound hm hneg

/-- `narrowRange` always produces a subrange of the original range `r`. -/
theorem narrowRange_subrange (r : Range) (op : CmpOp) (k : Int) :
    (narrowRange r op k).subrange r = true := by
  cases op with
  | lt =>
    unfold Range.subrange
    cases (narrowRange r .lt k).isEmpty with
    | true  => rfl
    | false => simp [narrowRange, Range.inter, bound_le_max_left, bound_min_le_left]
  | le =>
    unfold Range.subrange
    cases (narrowRange r .le k).isEmpty with
    | true  => rfl
    | false => simp [narrowRange, Range.inter, bound_le_max_left, bound_min_le_left]
  | gt =>
    unfold Range.subrange
    cases (narrowRange r .gt k).isEmpty with
    | true  => rfl
    | false => simp [narrowRange, Range.inter, bound_le_max_left, bound_min_le_left]
  | ge =>
    unfold Range.subrange
    cases (narrowRange r .ge k).isEmpty with
    | true  => rfl
    | false => simp [narrowRange, Range.inter, bound_le_max_left, bound_min_le_left]
  | eq =>
    unfold Range.subrange
    cases (narrowRange r .eq k).isEmpty with
    | true  => rfl
    | false => simp [narrowRange, Range.inter, bound_le_max_left, bound_min_le_left]
  | ne =>
    exact range_subrange_trans (narrowNeHi_subrange (narrowNeLo r k) k) (narrowNeLo_subrange r k)

/-! ### 2.1 Interval Arithmetic for `-n`, `0 - n`, and `c - n` (CLAUDE_AUDIT S60 Part A) -/

/-- Exact interval negation: `-[lo, hi] = [-hi, -lo]`, preserving `⊥`. -/
def negRange (r : Range) : Range :=
  if r.isEmpty then Range.empty
  else ⟨Bound.neg r.hi, Bound.neg r.lo⟩

/-- Exact constant subtraction: `c - [lo, hi] = [c - hi, c - lo]`, preserving `⊥`. -/
def constSubRange (c : Int) (r : Range) : Range :=
  if r.isEmpty then Range.empty
  else ⟨Bound.addConst c (Bound.neg r.hi), Bound.addConst c (Bound.neg r.lo)⟩

/-- Exact interval addition by a constant: `[lo, hi] + c = [lo + c, hi + c]`. -/
def addConstRange (r : Range) (c : Int) : Range :=
  if r.isEmpty then Range.empty
  else ⟨Bound.addConst c r.lo, Bound.addConst c r.hi⟩

/-- Exact interval `max(r, c)` for S60 auxiliary checks (`max(n, 0)` always `≥ 0`). -/
def maxConstRange (r : Range) (c : Int) : Range :=
  if r.isEmpty then Range.empty
  else ⟨Bound.max r.lo (.fin c), Bound.max r.hi (.fin c)⟩

/-- Soundness of `negRange`: if `z ∈ r`, then `-z ∈ negRange r`. -/
theorem negRange_sound {r : Range} {z : Int} (hm : r.mem z) :
    (negRange r).mem (-z) := by
  have he : r.isEmpty = false := range_not_isEmpty_of_mem hm
  obtain ⟨hlo, hhi⟩ := hm
  simp only [negRange, he, Bool.false_eq_true, ↓reduceIte, Range.mem]
  constructor
  · cases hr : r.hi with
    | negInf => rw [hr] at hhi; exact False.elim hhi
    | posInf => trivial
    | fin b  =>
      rw [hr] at hhi
      simp only [Bound.geInt] at hhi
      simp only [Bound.neg, Bound.leInt]
      omega
  · cases hr : r.lo with
    | negInf => trivial
    | posInf => rw [hr] at hlo; exact False.elim hlo
    | fin a  =>
      rw [hr] at hlo
      simp only [Bound.leInt] at hlo
      simp only [Bound.neg, Bound.geInt]
      omega

/-- Soundness of `constSubRange`: if `z ∈ r`, then `c - z ∈ constSubRange c r`. -/
theorem constSubRange_sound {r : Range} {z : Int} (c : Int) (hm : r.mem z) :
    (constSubRange c r).mem (c - z) := by
  have he : r.isEmpty = false := range_not_isEmpty_of_mem hm
  obtain ⟨hlo, hhi⟩ := hm
  simp only [constSubRange, he, Bool.false_eq_true, ↓reduceIte, Range.mem]
  constructor
  · cases hr : r.hi with
    | negInf => rw [hr] at hhi; exact False.elim hhi
    | posInf => trivial
    | fin b  =>
      rw [hr] at hhi
      simp only [Bound.geInt] at hhi
      simp only [Bound.neg, Bound.addConst, Bound.leInt]
      omega
  · cases hr : r.lo with
    | negInf => trivial
    | posInf => rw [hr] at hlo; exact False.elim hlo
    | fin a  =>
      rw [hr] at hlo
      simp only [Bound.leInt] at hlo
      simp only [Bound.neg, Bound.addConst, Bound.geInt]
      omega

/-- `0 - r` produces the exact same interval as `-r`. -/
theorem constSubRange_zero_eq_negRange (r : Range) :
    constSubRange 0 r = negRange r := by
  unfold constSubRange negRange
  cases r.isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases r.lo <;> cases r.hi <;> simp [Bound.neg, Bound.addConst]

/-- Soundness of `addConstRange`: if `z ∈ r`, then `z + c ∈ addConstRange r c`. -/
theorem addConstRange_sound {r : Range} {z : Int} (c : Int) (hm : r.mem z) :
    (addConstRange r c).mem (z + c) := by
  have he : r.isEmpty = false := range_not_isEmpty_of_mem hm
  obtain ⟨hlo, hhi⟩ := hm
  simp only [addConstRange, he, Bool.false_eq_true, ↓reduceIte, Range.mem]
  constructor
  · cases hr : r.lo with
    | negInf => trivial
    | posInf => rw [hr] at hlo; exact False.elim hlo
    | fin a  =>
      rw [hr] at hlo
      simp only [Bound.leInt] at hlo
      simp only [Bound.addConst, Bound.leInt]
      omega
  · cases hr : r.hi with
    | negInf => rw [hr] at hhi; exact False.elim hhi
    | posInf => trivial
    | fin b  =>
      rw [hr] at hhi
      simp only [Bound.geInt] at hhi
      simp only [Bound.addConst, Bound.geInt]
      omega

/-- Soundness of `maxConstRange`: `max(z, c) ∈ maxConstRange r c`. -/
theorem maxConstRange_sound {r : Range} {z : Int} (c : Int) (hm : r.mem z) :
    (maxConstRange r c).mem (if z ≤ c then c else z) := by
  have he : r.isEmpty = false := range_not_isEmpty_of_mem hm
  simp only [maxConstRange, he, Bool.false_eq_true, ↓reduceIte, Range.mem]
  constructor
  · rw [bound_max_leInt_iff]
    split
    · rename_i hzc
      refine ⟨?_, by simp [Bound.leInt]⟩
      cases hlo : r.lo with
      | negInf => trivial
      | posInf => exact False.elim (by simpa [Range.mem, hlo, Bound.leInt] using hm.1)
      | fin a =>
        have hza : a ≤ z := by simpa [Range.mem, hlo, Bound.leInt] using hm.1
        simp [Bound.leInt]; omega
    · rename_i hzc
      exact ⟨hm.1, by simp [Bound.leInt]; omega⟩
  · split
    · exact bound_geInt_mono (bound_le_max_right r.hi (.fin c)) (by simp [Bound.geInt])
    · exact bound_geInt_mono (bound_le_max_left r.hi (.fin c)) hm.2

/-! ### 2.2 S60 Part A Key Theorems: Negated Branches & `I64_MIN` Overflow Safety -/

/-- **S60 Part A (Core Theorem 1)**: Under `n < 0`, both `-n` and `0 - n` are
    statically proven to satisfy `int[0..]` (unbounded non-negative). -/
theorem s60a_neg_under_lt_zero_is_nonNeg (r : Range) :
    (negRange (narrowRange r .lt 0)).isNonNeg = true ∧
    (constSubRange 0 (narrowRange r .lt 0)).isNonNeg = true := by
  rw [constSubRange_zero_eq_negRange]
  suffices h : (negRange (narrowRange r .lt 0)).isNonNeg = true from ⟨h, h⟩
  unfold negRange
  cases (narrowRange r .lt 0).isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply range_isNonNeg_of_lo
    simp only [narrowRange, Range.inter]
    cases r.hi with
    | negInf => rfl
    | posInf => decide
    | fin b  =>
      simp only [Bound.min, Bound.neg]
      split <;> simp [Bound.le] <;> omega

/-- **S60 Part A (Core Theorem 2)**: Under `n <= c`, `k - n` is statically
    proven to satisfy `int[0..]` whenever `c ≤ k`. -/
theorem s60a_constSub_under_le_is_nonNeg (r : Range) (c k : Int) (hck : c ≤ k) :
    (constSubRange k (narrowRange r .le c)).isNonNeg = true := by
  unfold constSubRange
  cases (narrowRange r .le c).isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply range_isNonNeg_of_lo
    simp only [narrowRange, Range.inter]
    cases r.hi with
    | negInf => rfl
    | posInf => simp [Bound.min, Bound.neg, Bound.addConst, Bound.le]; omega
    | fin b  =>
      simp only [Bound.min, Bound.neg, Bound.addConst]
      split <;> simp [Bound.le] <;> omega

/-- **S60 Part A (Core Theorem 3 — `else` Branch of `if n >= 0`)**:
    In `if n >= 0 then u(n) else u(-n)`:
    - the `then` branch narrows `n` to `int[0..]`, and
    - the negated `else` branch narrows `n` to `n < 0`, so `-n` satisfies `int[0..]`. -/
theorem s60a_if_ge_zero_both_branches_nonNeg (r : Range) :
    (narrowRange r .ge 0).isNonNeg = true ∧
    (negRange (narrowRange r (CmpOp.ge.negate) 0)).isNonNeg = true := by
  constructor
  · apply range_isNonNeg_of_lo
    simp only [narrowRange, Range.inter]
    cases r.lo with
    | negInf => decide
    | posInf => rfl
    | fin a  =>
      simp only [Bound.max]
      split <;> simp [Bound.le] <;> omega
  · exact (s60a_neg_under_lt_zero_is_nonNeg r).1

/-- **S60 Part A (Core Theorem 4 — `I64_MIN` Overflow Rejection)**:
    For `n : int` (`Range.i64 = [I64_MIN, I64_MAX]`), under `n < 0`, `0 - n` has
    upper bound `-I64_MIN = 9223372036854775808 = I64_MAX + 1`. Therefore it does
    **NOT** satisfy finite `int[0..=I64_MAX]` (`Range.nonNegI64`), and must be
    rejected with `E_TYPE_MISMATCH`. -/
theorem s60a_i64_min_overflow_rejected :
    (constSubRange 0 (narrowRange Range.i64 .lt 0)).subrange Range.nonNegI64 = false ∧
    (negRange (narrowRange Range.i64 .lt 0)).subrange Range.nonNegI64 = false ∧
    (0 - I64_MIN > I64_MAX) := by
  decide

/-- **S60 Part A (Core Theorem 5 — Unreachable Call-Site Constant Pruning)**:
    For a call-site constant `Range.const k`, narrowing by `op c` yields `isEmpty = true`
    if and only if `op.eval k c = false`. Thus dead-branch pruning on specialized
    local functions (`f(5)` / `f(-5)`) is both sound and complete. -/
theorem s60a_unreachable_const_pruning_iff (k c : Int) (op : CmpOp) :
    (narrowRange (Range.const k) op c).isEmpty = true ↔ op.eval k c = false := by
  constructor
  · intro he
    cases h : op.eval k c with
    | false => rfl
    | true =>
      have hm : (narrowRange (Range.const k) op c).mem k :=
        narrowRange_sound ((range_const_mem_iff k k).2 rfl) h
      exact False.elim (range_isEmpty_sound he k hm)
  · intro hf
    cases op with
    | lt =>
      simp [CmpOp.eval] at hf
      simp [narrowRange, Range.const, Range.inter, Range.isEmpty, Bound.max, Bound.min, Bound.le]
      split <;> omega
    | le =>
      simp [CmpOp.eval] at hf
      simp [narrowRange, Range.const, Range.inter, Range.isEmpty, Bound.max, Bound.min, Bound.le]
      split <;> omega
    | gt =>
      simp [CmpOp.eval] at hf
      simp [narrowRange, Range.const, Range.inter, Range.isEmpty, Bound.max, Bound.min, Bound.le]
      split <;> omega
    | ge =>
      simp [CmpOp.eval] at hf
      simp [narrowRange, Range.const, Range.inter, Range.isEmpty, Bound.max, Bound.min, Bound.le]
      split <;> omega
    | eq =>
      simp [CmpOp.eval] at hf
      simp [narrowRange, Range.const, Range.inter, Range.isEmpty, Bound.max, Bound.min, Bound.le]
      split <;> omega
    | ne =>
      simp [CmpOp.eval] at hf
      subst hf
      simp [narrowRange, narrowNeLo, narrowNeHi, Range.const, Range.isEmpty, Bound.le]
      omega

/-- **S60 Part A (Core Theorem 6 — Unsafe Unnegated `u(n)` Rejected)**:
    Under `n < 0`, passing unnegated `n` to `u(n: int[0..])` fails the subrange
    check whenever `r` contains any negative integer (such as `Range.i64` or `Range.top`). -/
theorem s60a_unsafe_unnegated_under_lt_zero_rejected {r : Range} {z : Int}
    (hm : r.mem z) (hz : z < 0) :
    (narrowRange r .lt 0).isNonNeg = false := by
  cases h : (narrowRange r .lt 0).isNonNeg with
  | false => rfl
  | true =>
    have hm' : (narrowRange r .lt 0).mem z :=
      narrowRange_sound hm (by simp [CmpOp.eval]; omega)
    have hge : 0 ≤ z := range_isNonNeg_sound h hm'
    omega

/-! ## 3. Structured Guards, Environment Narrowing, and Loop Record-Field Narrowing -/

abbrev VarId := Nat
abbrev FieldId := Nat
abbrev BufId := Nat

/-- Symbolic upper-bound relation `var < buf.len` (or `field < buf.len`). -/
structure UpperRel where
  targetIsField : Bool
  targetId      : Nat
  bufId         : BufId
  deriving DecidableEq, Repr

/-- Concrete runtime state: scalar variables, record fields, and byte buffer lengths. -/
structure ConcreteState where
  vars    : VarId → Int
  fields  : FieldId → Int
  bufLens : BufId → Nat

/-- Structured boolean guard AST covering `if` and `while` conditions in Stage 1:
    variable/field constant comparisons, buffer-length comparisons, conjunctions,
    disjunctions, boolean flags, and negations. -/
inductive Guard where
  | varCmpConst   (v : VarId) (op : CmpOp) (k : Int)
  | fieldCmpConst (f : FieldId) (op : CmpOp) (k : Int)
  | varLtLen      (v : VarId) (b : BufId)
  | fieldLtLen    (f : FieldId) (b : BufId)
  | flag          (f : FieldId)
  | and           (g1 g2 : Guard)
  | or            (g1 g2 : Guard)
  | not           (g : Guard)
  deriving DecidableEq, Repr

/-- Concrete evaluation of a `Guard` in a `ConcreteState`. -/
def Guard.eval (σ : ConcreteState) : Guard → Bool
  | .varCmpConst v op k   => op.eval (σ.vars v) k
  | .fieldCmpConst f op k => op.eval (σ.fields f) k
  | .varLtLen v b         => decide (σ.vars v < (σ.bufLens b : Int))
  | .fieldLtLen f b       => decide (σ.fields f < (σ.bufLens b : Int))
  | .flag f               => decide (σ.fields f ≠ 0)
  | .and g1 g2            => g1.eval σ && g2.eval σ
  | .or g1 g2             => g1.eval σ || g2.eval σ
  | .not g                => !(g.eval σ)

/-- Syntactic De Morgan guard negation (pushes `!` down to atomic predicates so
    `else` branches refine ranges and upper bounds directly). -/
def Guard.negate : Guard → Guard
  | .varCmpConst v op k   => .varCmpConst v op.negate k
  | .fieldCmpConst f op k => .fieldCmpConst f op.negate k
  | .varLtLen v b         => .not (.varLtLen v b)
  | .fieldLtLen f b       => .not (.fieldLtLen f b)
  | .flag f               => .not (.flag f)
  | .and g1 g2            => .or g1.negate g2.negate
  | .or g1 g2             => .and g1.negate g2.negate
  | .not g                => g

/-- `Guard.negate` is exact with respect to concrete boolean negation. -/
theorem guard_eval_negate (σ : ConcreteState) (g : Guard) :
    g.negate.eval σ = !(g.eval σ) := by
  induction g with
  | varCmpConst v op k =>
    simp [Guard.negate, Guard.eval, cmpOp_eval_negate]
  | fieldCmpConst f op k =>
    simp [Guard.negate, Guard.eval, cmpOp_eval_negate]
  | varLtLen v b =>
    simp [Guard.negate, Guard.eval]
  | fieldLtLen f b =>
    simp [Guard.negate, Guard.eval]
  | flag f =>
    simp [Guard.negate, Guard.eval]
  | and g1 g2 ih1 ih2 =>
    simp [Guard.negate, Guard.eval, ih1, ih2, Bool.not_and]
  | or g1 g2 ih1 ih2 =>
    simp [Guard.negate, Guard.eval, ih1, ih2, Bool.not_or]
  | not g _ =>
    simp [Guard.negate, Guard.eval]

/-- Abstract environment tracking variable ranges, record-field ranges, and
    proven `x < buf.len` upper-bound facts. -/
structure AbsEnv where
  varRanges   : VarId → Range
  fieldRanges : FieldId → Range
  upperFacts  : List UpperRel

/-- Update a variable's abstract range. -/
def AbsEnv.setVar (e : AbsEnv) (v : VarId) (r : Range) : AbsEnv :=
  { e with varRanges := fun x => if x == v then r else e.varRanges x }

/-- Update a record field's abstract range. -/
def AbsEnv.setField (e : AbsEnv) (f : FieldId) (r : Range) : AbsEnv :=
  { e with fieldRanges := fun x => if x == f then r else e.fieldRanges x }

/-- Record a proven `target < buf.len` relation. -/
def AbsEnv.addUpper (e : AbsEnv) (u : UpperRel) : AbsEnv :=
  { e with upperFacts := u :: e.upperFacts }

/-- Decidable lookup of an `UpperRel` in a list of proven upper-bound facts. -/
def upperRelIn (u : UpperRel) : List UpperRel → Bool
  | []      => false
  | x :: xs => if x == u then true else upperRelIn u xs

/-- Concrete satisfaction of a single `UpperRel`. -/
def UpperRel.holds (σ : ConcreteState) (u : UpperRel) : Prop :=
  if u.targetIsField then
    σ.fields u.targetId < (σ.bufLens u.bufId : Int)
  else
    σ.vars u.targetId < (σ.bufLens u.bufId : Int)

/-- Concrete satisfaction of an entire `AbsEnv`. -/
def AbsEnv.satisfies (e : AbsEnv) (σ : ConcreteState) : Prop :=
  (∀ v, (e.varRanges v).mem (σ.vars v)) ∧
  (∀ f, (e.fieldRanges f).mem (σ.fields f)) ∧
  (∀ u, upperRelIn u e.upperFacts = true → u.holds σ)

/-- Narrow an `AbsEnv` by assuming a `Guard` evaluates to `true`.
    Handles conjunctions recursively, variable/field comparisons, and `x < bs.len`
    facts; `or`/`not`/`flag` conservatively preserve `e` (after pushing `not` via
    `Guard.negate` for `else` branches). -/
def narrowEnv (e : AbsEnv) : Guard → AbsEnv
  | .varCmpConst v op k   => e.setVar v (narrowRange (e.varRanges v) op k)
  | .fieldCmpConst f op k => e.setField f (narrowRange (e.fieldRanges f) op k)
  | .varLtLen v b         => e.addUpper ⟨false, v, b⟩
  | .fieldLtLen f b       => e.addUpper ⟨true, f, b⟩
  | .flag _               => e
  | .and g1 g2            => narrowEnv (narrowEnv e g1) g2
  | .or _ _               => e
  | .not _                => e

/-- Narrow an `AbsEnv` for the `else` branch of `g` by first applying De Morgan
    `Guard.negate`. -/
def narrowEnvElse (e : AbsEnv) (g : Guard) : AbsEnv :=
  narrowEnv e g.negate

/-- Soundness of `narrowEnv`: if `σ` satisfies `e` and `g.eval σ = true`, then
    `σ` satisfies `narrowEnv e g`. -/
theorem narrowEnv_sound {e : AbsEnv} {σ : ConcreteState} {g : Guard}
    (hsat : e.satisfies σ) (hg : g.eval σ = true) :
    (narrowEnv e g).satisfies σ := by
  induction g generalizing e with
  | varCmpConst v op k =>
    refine ⟨?_, hsat.2.1, hsat.2.2⟩
    intro x
    simp only [narrowEnv, AbsEnv.setVar]
    by_cases hxv : x = v
    · subst hxv
      simp only [beq_self_eq_true, ↓reduceIte]
      exact narrowRange_sound (hsat.1 x) hg
    · simp only [beq_false_of_ne hxv, Bool.false_eq_true, ↓reduceIte]
      exact hsat.1 x
  | fieldCmpConst f op k =>
    refine ⟨hsat.1, ?_, hsat.2.2⟩
    intro x
    simp only [narrowEnv, AbsEnv.setField]
    by_cases hxf : x = f
    · subst hxf
      simp only [beq_self_eq_true, ↓reduceIte]
      exact narrowRange_sound (hsat.2.1 x) hg
    · simp only [beq_false_of_ne hxf, Bool.false_eq_true, ↓reduceIte]
      exact hsat.2.1 x
  | varLtLen v b =>
    refine ⟨hsat.1, hsat.2.1, ?_⟩
    intro u hu
    simp only [narrowEnv, AbsEnv.addUpper, upperRelIn] at hu
    by_cases heq : ({ targetIsField := false, targetId := v, bufId := b } : UpperRel) = u
    · subst heq
      simp only [UpperRel.holds, Bool.false_eq_true, ↓reduceIte]
      simp [Guard.eval] at hg
      exact hg
    · have hbeq : (({ targetIsField := false, targetId := v, bufId := b } : UpperRel) == u) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hu
      exact hsat.2.2 u hu
  | fieldLtLen f b =>
    refine ⟨hsat.1, hsat.2.1, ?_⟩
    intro u hu
    simp only [narrowEnv, AbsEnv.addUpper, upperRelIn] at hu
    by_cases heq : ({ targetIsField := true, targetId := f, bufId := b } : UpperRel) = u
    · subst heq
      simp only [UpperRel.holds, ↓reduceIte]
      simp [Guard.eval] at hg
      exact hg
    · have hbeq : (({ targetIsField := true, targetId := f, bufId := b } : UpperRel) == u) = false :=
        beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hu
      exact hsat.2.2 u hu
  | flag _ =>
    exact hsat
  | and g1 g2 ih1 ih2 =>
    simp only [Guard.eval, Bool.and_eq_true] at hg
    exact ih2 (ih1 hsat hg.1) hg.2
  | or _ _ =>
    exact hsat
  | not _ =>
    exact hsat

/-- Soundness of `narrowEnvElse` on the `else` branch (`g.eval σ = false`). -/
theorem narrowEnvElse_sound {e : AbsEnv} {σ : ConcreteState} {g : Guard}
    (hsat : e.satisfies σ) (hg : g.eval σ = false) :
    (narrowEnvElse e g).satisfies σ := by
  have hneg : g.negate.eval σ = true := by
    rw [guard_eval_negate, hg]
    rfl
  exact narrowEnv_sound hsat hneg

/-! ### 3.1 Loop Index & Record-Field Range Narrowing Across Arbitrary Iterations -/

/-- Loop-carried record-field update expression model:
    supports identity, constant, `+ c` increment (e.g. `pos' = pos + 1`),
    and conditional branch update (`if g then u1 else u2`). -/
inductive FieldUpdate where
  | keep   (f : FieldId)
  | const  (k : Int)
  | addC   (f : FieldId) (c : Int)
  | ite    (cond : Guard) (tBranch fBranch : FieldUpdate)
  deriving DecidableEq, Repr

/-- Concrete evaluation of a `FieldUpdate`. -/
def FieldUpdate.eval (σ : ConcreteState) : FieldUpdate → Int
  | .keep f       => σ.fields f
  | .const k      => k
  | .addC f c     => σ.fields f + c
  | .ite g u1 u2  => if g.eval σ then u1.eval σ else u2.eval σ

/-- Abstract range transfer for a `FieldUpdate` under an `AbsEnv`, using
    branch-narrowed environments for `ite` arms and joining both arms. -/
def FieldUpdate.absEval (e : AbsEnv) : FieldUpdate → Range
  | .keep f      => e.fieldRanges f
  | .const k     => Range.const k
  | .addC f c    => addConstRange (e.fieldRanges f) c
  | .ite g u1 u2 =>
    let r1 := u1.absEval (narrowEnv e g)
    let r2 := u2.absEval (narrowEnvElse e g)
    r1.join r2

/-- Soundness of `FieldUpdate.absEval`: concrete update result lies in the
    abstract range. -/
theorem fieldUpdate_absEval_sound {e : AbsEnv} {σ : ConcreteState}
    (u : FieldUpdate) (hsat : e.satisfies σ) :
    (u.absEval e).mem (u.eval σ) := by
  induction u generalizing e with
  | keep f =>
    exact hsat.2.1 f
  | const k =>
    exact (range_const_mem_iff k k).2 rfl
  | addC f c =>
    exact addConstRange_sound c (hsat.2.1 f)
  | ite g u1 u2 ih1 ih2 =>
    simp only [FieldUpdate.eval, FieldUpdate.absEval]
    cases hg : g.eval σ with
    | true =>
      simp only [↓reduceIte]
      exact range_join_mem_left (ih1 (narrowEnv_sound hsat hg))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact range_join_mem_right (ih2 (narrowEnvElse_sound hsat hg))

/-- A single-field tracked Zed `loop i { initial .f = init; while guard; f' = upd; }`
    specification for formal loop-invariant induction. -/
structure LoopSpec where
  idxVar     : VarId
  fieldId    : FieldId
  initVal    : Int
  whileGuard : Guard
  fieldUpd   : FieldUpdate

/-- One concrete iteration of `LoopSpec` (increments `idxVar` by 1 and updates `fieldId`). -/
def LoopSpec.stepState (ls : LoopSpec) (σ : ConcreteState) : ConcreteState :=
  { vars    := fun v => if v == ls.idxVar then σ.vars ls.idxVar + 1 else σ.vars v
    fields  := fun f => if f == ls.fieldId then ls.fieldUpd.eval σ else σ.fields f
    bufLens := σ.bufLens }

/-- Initial concrete state at loop entry (`i = 0`, `.f = initVal`). -/
def LoopSpec.initState (ls : LoopSpec) (base : ConcreteState) : ConcreteState :=
  { vars    := fun v => if v == ls.idxVar then 0 else base.vars v
    fields  := fun f => if f == ls.fieldId then ls.initVal else base.fields f
    bufLens := base.bufLens }

/-- Run `t` iterations of `LoopSpec` while `whileGuard` continues to hold.
    Returns `some σ_t` if the loop reaches iteration `t` with `whileGuard`
    holding on every prior step `0 .. t-1`, or `none` if it exited earlier. -/
def LoopSpec.runIter (ls : LoopSpec) (base : ConcreteState) : Nat → Option ConcreteState
  | 0     => some (ls.initState base)
  | t + 1 =>
    match ls.runIter base t with
    | none   => none
    | some σ => if ls.whileGuard.eval σ then some (ls.stepState σ) else none

/-- Abstract loop-header environment checking that a candidate invariant range `invF`
    for `fieldId` is:
    1. established by `initVal` (`invF.mem initVal`), and
    2. preserved by `fieldUpd` under the `while`-narrowed body environment. -/
def LoopSpec.checkFieldInvariant (ls : LoopSpec) (baseEnv : AbsEnv) (invF : Range) : Bool :=
  let hdrEnv := (baseEnv.setVar ls.idxVar Range.nonNeg).setField ls.fieldId invF
  let bodyEnv := narrowEnv hdrEnv ls.whileGuard
  (Range.const ls.initVal).subrange invF &&
  (ls.fieldUpd.absEval bodyEnv).subrange invF

/-- **Inductive Loop-Carried Record-Field Invariant Soundness**:
    For every iteration `t : Nat` reached by `ls.runIter base t = some σ`,
    the loop header environment `(baseEnv.setVar idxVar nonNeg).setField fieldId invF`
    is satisfied by `σ`. -/
theorem loopSpec_invariant_sound
    (ls : LoopSpec) (baseEnv : AbsEnv) (base : ConcreteState) (invF : Range)
    (hbase : baseEnv.satisfies base)
    (hinv : ls.checkFieldInvariant baseEnv invF = true)
    (hupperNoIdx : ∀ u, upperRelIn u baseEnv.upperFacts = true →
      (u.targetIsField = false → u.targetId ≠ ls.idxVar) ∧
      (u.targetIsField = true  → u.targetId ≠ ls.fieldId)) :
    ∀ t σ, ls.runIter base t = some σ →
      ((baseEnv.setVar ls.idxVar Range.nonNeg).setField ls.fieldId invF).satisfies σ := by
  unfold LoopSpec.checkFieldInvariant at hinv
  simp only [Bool.and_eq_true] at hinv
  obtain ⟨hInitSub, hStepSub⟩ := hinv
  intro t
  induction t with
  | zero =>
    intro σ hrun
    simp only [LoopSpec.runIter, Option.some.injEq] at hrun
    subst hrun
    refine ⟨?_, ?_, ?_⟩
    · intro v
      simp only [AbsEnv.setField, AbsEnv.setVar, LoopSpec.initState]
      by_cases hv : v = ls.idxVar
      · subst hv
        simp only [beq_self_eq_true, ↓reduceIte, Range.nonNeg, Range.mem, Bound.leInt, Bound.geInt]
        exact ⟨by omega, trivial⟩
      · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte]
        exact hbase.1 v
    · intro f
      simp only [AbsEnv.setField, AbsEnv.setVar, LoopSpec.initState]
      by_cases hf : f = ls.fieldId
      · subst hf
        simp only [beq_self_eq_true, ↓reduceIte]
        exact range_subrange_sound hInitSub ((range_const_mem_iff ls.initVal ls.initVal).2 rfl)
      · simp only [beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte]
        exact hbase.2.1 f
    · intro u hu
      have hholds := hbase.2.2 u hu
      have hdisj := hupperNoIdx u hu
      unfold UpperRel.holds at hholds ⊢
      cases htf : u.targetIsField with
      | false =>
        simp only [htf, Bool.false_eq_true, ↓reduceIte] at hholds ⊢
        simp only [LoopSpec.initState]
        have hne : u.targetId ≠ ls.idxVar := hdisj.1 htf
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hholds
      | true =>
        simp only [htf, ↓reduceIte] at hholds ⊢
        simp only [LoopSpec.initState]
        have hne : u.targetId ≠ ls.fieldId := hdisj.2 htf
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hholds
  | succ t ih =>
    intro σ' hrun
    simp only [LoopSpec.runIter] at hrun
    cases hprev : ls.runIter base t with
    | none => simp [hprev] at hrun
    | some σ =>
      simp only [hprev] at hrun
      cases hguard : ls.whileGuard.eval σ with
      | false => simp [hguard] at hrun
      | true =>
        simp only [hguard, ↓reduceIte, Option.some.injEq] at hrun
        subst hrun
        have hsatHdr := ih σ hprev
        have hsatBody := narrowEnv_sound hsatHdr hguard
        refine ⟨?_, ?_, ?_⟩
        · intro v
          simp only [AbsEnv.setField, AbsEnv.setVar, LoopSpec.stepState]
          by_cases hv : v = ls.idxVar
          · subst hv
            simp only [beq_self_eq_true, ↓reduceIte, Range.nonNeg, Range.mem, Bound.leInt, Bound.geInt]
            have hi : 0 ≤ σ.vars ls.idxVar := by
              have h0 := hsatHdr.1 ls.idxVar
              simp only [AbsEnv.setField, AbsEnv.setVar, beq_self_eq_true, ↓reduceIte,
                         Range.nonNeg, Range.mem, Bound.leInt] at h0
              exact h0.1
            exact ⟨by omega, trivial⟩
          · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte]
            have h0 := hsatHdr.1 v
            simp only [AbsEnv.setField, AbsEnv.setVar, beq_false_of_ne hv,
                       Bool.false_eq_true, ↓reduceIte] at h0
            exact h0
        · intro f
          simp only [AbsEnv.setField, AbsEnv.setVar, LoopSpec.stepState]
          by_cases hf : f = ls.fieldId
          · subst hf
            simp only [beq_self_eq_true, ↓reduceIte]
            have hupd := fieldUpdate_absEval_sound ls.fieldUpd hsatBody
            exact range_subrange_sound hStepSub hupd
          · simp only [beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte]
            have h0 := hsatHdr.2.1 f
            simp only [AbsEnv.setField, beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte] at h0
            exact h0
        · intro u hu
          have hholds := hsatHdr.2.2 u hu
          have hdisj := hupperNoIdx u hu
          unfold UpperRel.holds at hholds ⊢
          cases htf : u.targetIsField with
          | false =>
            simp only [htf, Bool.false_eq_true, ↓reduceIte] at hholds ⊢
            simp only [LoopSpec.stepState]
            have hne : u.targetId ≠ ls.idxVar := hdisj.1 htf
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            exact hholds
          | true =>
            simp only [htf, ↓reduceIte] at hholds ⊢
            simp only [LoopSpec.stepState]
            have hne : u.targetId ≠ ls.fieldId := hdisj.2 htf
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            exact hholds

/-- **Loop Body Narrowing Corollary**: Whenever `loopSpec_invariant_sound` holds
    and the loop enters the body at iteration `t` (`whileGuard.eval σ = true`),
    the concrete state `σ` satisfies the full `while`-narrowed body environment
    `narrowEnv hdrEnv whileGuard`. -/
theorem loopSpec_body_narrowed_sound
    (ls : LoopSpec) (baseEnv : AbsEnv) (base : ConcreteState) (invF : Range)
    (hbase : baseEnv.satisfies base)
    (hinv : ls.checkFieldInvariant baseEnv invF = true)
    (hupperNoIdx : ∀ u, upperRelIn u baseEnv.upperFacts = true →
      (u.targetIsField = false → u.targetId ≠ ls.idxVar) ∧
      (u.targetIsField = true  → u.targetId ≠ ls.fieldId))
    {t : Nat} {σ : ConcreteState}
    (hrun : ls.runIter base t = some σ)
    (hguard : ls.whileGuard.eval σ = true) :
    (narrowEnv ((baseEnv.setVar ls.idxVar Range.nonNeg).setField ls.fieldId invF)
      ls.whileGuard).satisfies σ :=
  narrowEnv_sound (loopSpec_invariant_sound ls baseEnv base invF hbase hinv hupperNoIdx t σ hrun) hguard

/-! ## 4. Part B — `Bytes.get(i)` Bounds-Guarded Totality vs. `#outOfBounds` Rejection -/

/-- Concrete `Bytes` buffer represented as a list of byte values (`0..255`). -/
structure BytesBuf where
  data : List Nat
  deriving DecidableEq, Repr

/-- Length of a `Bytes` buffer. -/
def BytesBuf.len (bs : BytesBuf) : Nat := bs.data.length

/-- Every element of a valid `BytesBuf` is a byte (`< 256`). -/
def BytesBuf.valid (bs : BytesBuf) : Prop :=
  ∀ b, b ∈ bs.data → b < 256

/-- Total indexing on `List Nat` with fallback `0` (used only after bounds proof). -/
def listGetD : List Nat → Nat → Nat
  | [],      _     => 0
  | x :: _,  0     => x
  | _ :: xs, n + 1 => listGetD xs n

/-- Checked indexing on `List Nat` returning `Option Nat`. -/
def listGetOpt : List Nat → Nat → Option Nat
  | [],      _     => none
  | x :: _,  0     => some x
  | _ :: xs, n + 1 => listGetOpt xs n

theorem listGetOpt_eq_some_listGetD (xs : List Nat) (n : Nat) (h : n < xs.length) :
    listGetOpt xs n = some (listGetD xs n) := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [listGetOpt, listGetD]
      exact ih k (by simp at h; omega)

theorem listGetOpt_eq_none_of_ge (xs : List Nat) (n : Nat) (h : xs.length ≤ n) :
    listGetOpt xs n = none := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ k =>
      simp only [listGetOpt]
      exact ih k (by simp at h; omega)

theorem listGetD_mem (xs : List Nat) (n : Nat) (h : n < xs.length) :
    listGetD xs n ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => exact List.Mem.head xs
    | succ k => exact List.Mem.tail x (ih k (by simp at h; omega))

/-- Runtime result of a checked `Bytes` index access (`int | #outOfBounds`). -/
inductive BytesResult where
  | ok (byteVal : Nat)
  | errOutOfBounds
  deriving DecidableEq, Repr

/-- Checked `Bytes` access semantics (`idx_total = false`):
    returns `.ok b` iff `0 ≤ i ∧ i < bs.len`, else `.errOutOfBounds`. -/
def evalBytesChecked (bs : BytesBuf) (i : Int) : BytesResult :=
  if 0 ≤ i ∧ i < (bs.len : Int) then
    match listGetOpt bs.data i.toNat with
    | some b => .ok b
    | none   => .errOutOfBounds
  else
    .errOutOfBounds

/-- Unchecked total `Bytes` access semantics (`idx_total = true`):
    reads the byte directly without wrapping in `int | #outOfBounds`. -/
def evalBytesUnchecked (bs : BytesBuf) (i : Int) : Nat :=
  listGetD bs.data i.toNat

/-- Whenever `0 ≤ i ∧ i < bs.len`, checked and unchecked `Bytes` reads agree
    exactly and never return `#outOfBounds`. -/
theorem evalBytesChecked_eq_unchecked_of_inBounds
    (bs : BytesBuf) (i : Int) (hlo : 0 ≤ i) (hhi : i < (bs.len : Int)) :
    evalBytesChecked bs i = .ok (evalBytesUnchecked bs i) := by
  have hnat : i.toNat < bs.data.length := by
    unfold BytesBuf.len at hhi
    omega
  simp only [evalBytesChecked, hlo, hhi, and_self, ↓reduceIte, evalBytesUnchecked]
  rw [listGetOpt_eq_some_listGetD bs.data i.toNat hnat]

/-- Whenever `i < 0`, checked `Bytes` access returns `.errOutOfBounds`. -/
theorem evalBytesChecked_neg_oob (bs : BytesBuf) (i : Int) (hneg : i < 0) :
    evalBytesChecked bs i = .errOutOfBounds := by
  unfold evalBytesChecked
  have hnot : ¬ (0 ≤ i ∧ i < (bs.len : Int)) := by omega
  simp only [hnot, ↓reduceIte]

/-- Whenever `bs.len ≤ i`, checked `Bytes` access returns `.errOutOfBounds`. -/
theorem evalBytesChecked_ge_len_oob (bs : BytesBuf) (i : Int) (hge : (bs.len : Int) ≤ i) :
    evalBytesChecked bs i = .errOutOfBounds := by
  unfold evalBytesChecked
  have hnot : ¬ (0 ≤ i ∧ i < (bs.len : Int)) := by omega
  simp only [hnot, ↓reduceIte]

/-- Valid `BytesBuf` reads always produce a byte in `[0, 255]`. -/
theorem evalBytesUnchecked_lt_256
    (bs : BytesBuf) (i : Int) (hval : bs.valid)
    (hlo : 0 ≤ i) (hhi : i < (bs.len : Int)) :
    evalBytesUnchecked bs i < 256 := by
  have hnat : i.toNat < bs.data.length := by
    unfold BytesBuf.len at hhi
    omega
  exact hval (listGetD bs.data i.toNat) (listGetD_mem bs.data i.toNat hnat)

/-! ### 4.1 Stage 1 Static Bounds-Guard Checker & `lower_str_bytes_method` Model -/

/-- Index source: either a scalar variable (`i`) or a loop record field (`state.pos`). -/
inductive IndexExpr where
  | var   (v : VarId)
  | field (f : FieldId)
  deriving DecidableEq, Repr

/-- Concrete evaluation of an `IndexExpr`. -/
def IndexExpr.eval (σ : ConcreteState) : IndexExpr → Int
  | .var v   => σ.vars v
  | .field f => σ.fields f

/-- Stage 1 `Bytes` / `Str` indexing methods covered by S60 Part B. -/
inductive BytesMethod where
  | get
  | byteAt
  | indexOp
  deriving DecidableEq, Repr

/-- Lowered value representation matching `lower_str_bytes_method` in
    `zed/selfhost/stage1_driver/lower_rt_str.zed`. -/
inductive LoweredByteKind where
  | uncheckedByteVal   -- `idx_total = true`: total `int` (no `#outOfBounds` tag)
  | checkedByteUnion   -- `idx_total = false`: `int | #outOfBounds` union
  deriving DecidableEq, Repr

/-- Model of `lower_str_bytes_method` (`lower_rt_str.zed:312`):
    honors `idx_total` for `Bytes.get`, `Bytes.byte_at`, and `bs[i]`, while
    `Str.get` is not a byte-total method (`isBytes = false`, `method = .get`). -/
def lowerStrBytesMethod (isBytes : Bool) (method : BytesMethod) (idxTotal : Bool) :
    LoweredByteKind :=
  if idxTotal && (method == .byteAt || method == .indexOp || (isBytes && method == .get)) then
    .uncheckedByteVal
  else
    .checkedByteUnion

/-- Stage 1 static bounds-guard discharge check (`indexProvenInBounds`):
    returns `true` iff BOTH:
    1. the index's abstract range is statically non-negative (`0 ≤ idx`), AND
    2. the upper-bound fact `idx < buf.len` is recorded in `env.upperFacts`. -/
def indexProvenInBounds (e : AbsEnv) (idx : IndexExpr) (b : BufId) : Bool :=
  match idx with
  | .var v =>
    (e.varRanges v).isNonNeg && upperRelIn ⟨false, v, b⟩ e.upperFacts
  | .field f =>
    (e.fieldRanges f).isNonNeg && upperRelIn ⟨true, f, b⟩ e.upperFacts

/-- Result of Stage 1 checking a `Bytes` index access in a non-failing (`-> int`)
    function context (where unhandled `#outOfBounds` must be rejected). -/
inductive CheckBytesResult where
  | acceptedTotal (kind : LoweredByteKind)
  | rejectedOutOfBounds
  deriving DecidableEq, Repr

/-- Stage 1 check-and-lower pipeline for `Bytes` indexing in a total (`-> int`) context:
    - If `indexProvenInBounds` discharges totality (`idx_total = true`), accepts
      and lowers via `lowerStrBytesMethod true method true` (`.uncheckedByteVal`).
    - Otherwise, fails closed with `.rejectedOutOfBounds` (`#outOfBounds` error). -/
def checkAndLowerBytesTotal (e : AbsEnv) (idx : IndexExpr) (b : BufId) (m : BytesMethod) :
    CheckBytesResult :=
  let idxTotal := indexProvenInBounds e idx b
  if idxTotal then
    .acceptedTotal (lowerStrBytesMethod true m true)
  else
    .rejectedOutOfBounds

/-! ### 4.2 Main Part B Soundness & Fail-Closed Theorems -/

/-- **S60 Part B (Main Theorem 1 — Static Bounds-Guard Discharge Soundness)**:
    Whenever `indexProvenInBounds e idx b = true` and `σ` satisfies `e`, the
    concrete index `idx.eval σ` is strictly within `[0, σ.bufLens b)`. -/
theorem indexProvenInBounds_sound
    {e : AbsEnv} {σ : ConcreteState} {idx : IndexExpr} {b : BufId}
    (hsat : e.satisfies σ)
    (hproven : indexProvenInBounds e idx b = true) :
    0 ≤ idx.eval σ ∧ idx.eval σ < (σ.bufLens b : Int) := by
  cases idx with
  | var v =>
    simp only [indexProvenInBounds, Bool.and_eq_true] at hproven
    have hlo : 0 ≤ σ.vars v := range_isNonNeg_sound hproven.1 (hsat.1 v)
    have hhi : σ.vars v < (σ.bufLens b : Int) := by
      have hu := hsat.2.2 ⟨false, v, b⟩ hproven.2
      simpa [UpperRel.holds] using hu
    exact ⟨hlo, hhi⟩
  | field f =>
    simp only [indexProvenInBounds, Bool.and_eq_true] at hproven
    have hlo : 0 ≤ σ.fields f := range_isNonNeg_sound hproven.1 (hsat.2.1 f)
    have hhi : σ.fields f < (σ.bufLens b : Int) := by
      have hu := hsat.2.2 ⟨true, f, b⟩ hproven.2
      simpa [UpperRel.holds] using hu
    exact ⟨hlo, hhi⟩

/-- **S60 Part B (Main Theorem 2 — Guarded `Bytes.get` / `byte_at` / `bs[i]` Totality)**:
    Whenever Stage 1 accepts a `Bytes` access as total (`checkAndLowerBytesTotal =
    .acceptedTotal k`), then:
    1. It lowers to `.uncheckedByteVal` (honoring `idx_total = true`),
    2. For every concrete state `σ` satisfying `e` and buffer `bs` with `bs.len = σ.bufLens b`,
       checked semantics equals `.ok (evalBytesUnchecked bs (idx.eval σ))`, and
    3. If `bs.valid`, the returned byte is in `[0, 255]`. -/
theorem checkAndLowerBytesTotal_sound
    {e : AbsEnv} {σ : ConcreteState} {idx : IndexExpr} {b : BufId} {m : BytesMethod}
    {k : LoweredByteKind} {bs : BytesBuf}
    (hchk : checkAndLowerBytesTotal e idx b m = .acceptedTotal k)
    (hsat : e.satisfies σ)
    (hlen : bs.len = σ.bufLens b) :
    k = .uncheckedByteVal ∧
    evalBytesChecked bs (idx.eval σ) = .ok (evalBytesUnchecked bs (idx.eval σ)) ∧
    (bs.valid → evalBytesUnchecked bs (idx.eval σ) < 256) := by
  unfold checkAndLowerBytesTotal at hchk
  cases hp : indexProvenInBounds e idx b with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, ↓reduceIte, CheckBytesResult.acceptedTotal.injEq] at hchk
    have hk : k = .uncheckedByteVal := by
      rw [← hchk]
      cases m <;> rfl
    have hbnd := indexProvenInBounds_sound hsat hp
    rw [← hlen] at hbnd
    refine ⟨hk, evalBytesChecked_eq_unchecked_of_inBounds bs (idx.eval σ) hbnd.1 hbnd.2, ?_⟩
    intro hval
    exact evalBytesUnchecked_lt_256 bs (idx.eval σ) hval hbnd.1 hbnd.2

/-- **S60 Part B (Main Theorem 3 — `lower_str_bytes_method` `idx_total` Parity)**:
    For `isBytes = true`, `Bytes.get`, `Bytes.byte_at`, and `bs[i]` all lower to
    `.uncheckedByteVal` when `idx_total = true` and `.checkedByteUnion` when
    `idx_total = false`. -/
theorem lowerStrBytesMethod_bytes_parity (m : BytesMethod) :
    lowerStrBytesMethod true m true = .uncheckedByteVal ∧
    lowerStrBytesMethod true m false = .checkedByteUnion := by
  cases m <;> simp [lowerStrBytesMethod]

/-- **S60 Part B (Main Theorem 4 — Two-Sided `if i >= 0 && i < bs.len` Guard)**:
    Even for an unconstrained parameter `i : int` (`Range.i64`), narrowing by
    `i >= 0 && i < bs.len` discharges `indexProvenInBounds` and accepts `Bytes.get` /
    `Bytes.byte_at` / `bs[i]` as total. -/
theorem s60b_two_sided_if_guard_accepted
    (e : AbsEnv) (v : VarId) (b : BufId) (m : BytesMethod) :
    let e' := narrowEnv e (.and (.varCmpConst v .ge 0) (.varLtLen v b))
    checkAndLowerBytesTotal e' (.var v) b m = .acceptedTotal .uncheckedByteVal := by
  intro e'
  have hnn : (e'.varRanges v).isNonNeg = true := by
    simp only [e', narrowEnv, AbsEnv.addUpper, AbsEnv.setVar, beq_self_eq_true, ↓reduceIte]
    exact (s60a_if_ge_zero_both_branches_nonNeg (e.varRanges v)).1
  have hup : upperRelIn ⟨false, v, b⟩ e'.upperFacts = true := by
    simp [e', narrowEnv, AbsEnv.addUpper, upperRelIn]
  unfold checkAndLowerBytesTotal
  have hp : indexProvenInBounds e' (.var v) b = true := by
    simp [indexProvenInBounds, hnn, hup]
  rw [hp]
  simp only [↓reduceIte]
  cases m <;> rfl

/-- **S60 Part B (Main Theorem 5 — Refined Parameter `i: int[0..=N]` + `i < bs.len`)**:
    If `i` already has a non-negative range (such as `int[0..=100]` or `int[0..]`),
    a single upper-bound guard `i < bs.len` suffices to discharge totality. -/
theorem s60b_refined_param_upper_guard_accepted
    (e : AbsEnv) (v : VarId) (b : BufId) (m : BytesMethod)
    (hnn : (e.varRanges v).isNonNeg = true) :
    let e' := narrowEnv e (.varLtLen v b)
    checkAndLowerBytesTotal e' (.var v) b m = .acceptedTotal .uncheckedByteVal := by
  intro e'
  have hp : indexProvenInBounds e' (.var v) b = true := by
    simp [e', narrowEnv, AbsEnv.addUpper, indexProvenInBounds, hnn, upperRelIn]
  unfold checkAndLowerBytesTotal
  rw [hp]
  simp only [↓reduceIte]
  cases m <;> rfl

/-- **S60 Part B (Main Theorem 6 — Guarded Loop Index `loop i { while i < bs.len && !k }`)**:
    In a Zed `loop i` with `while i < bs.len && !k`, the loop index `i` starts at
    `0` (`Range.nonNeg`) and is narrowed by `i < bs.len` inside the body, so
    `bs.byte_at(i)`, `bs.get(i)`, and `bs[i]` are all statically total and never
    trap with `#outOfBounds` on any iteration `t : Nat`. -/
theorem s60b_loop_index_guarded_total
    (e : AbsEnv) (iVar : VarId) (flagF : FieldId) (b : BufId) (m : BytesMethod) :
    let hdrEnv := e.setVar iVar Range.nonNeg
    let bodyEnv := narrowEnv hdrEnv (.and (.varLtLen iVar b) (.not (.flag flagF)))
    checkAndLowerBytesTotal bodyEnv (.var iVar) b m = .acceptedTotal .uncheckedByteVal := by
  intro hdrEnv bodyEnv
  have hp : indexProvenInBounds bodyEnv (.var iVar) b = true := by
    simp [bodyEnv, hdrEnv, narrowEnv, AbsEnv.setVar, AbsEnv.addUpper,
          indexProvenInBounds, Range.isNonNeg, Range.subrange, Range.isEmpty,
          Range.nonNeg, Bound.le, upperRelIn]
  unfold checkAndLowerBytesTotal
  rw [hp]
  simp only [↓reduceIte]
  cases m <;> rfl

/-- **S60 Part B (Main Theorem 7 — Loop Record-Field Guarded `Bytes.get(state.pos)`)**:
    In a Zed `loop` whose record field `.pos` starts at `0`, increments via
    `pos' = pos + 1`, and guards the loop body with `while pos < bs.len && !done`,
    Stage 1 proves `pos ∈ int[0..]` inductively across all iterations `t`, narrows
    `pos < bs.len` in the body, accepts `bs.get(pos)` as total, and guarantees
    checked/unchecked equivalence on every iteration `t : Nat`! -/
theorem s60b_loop_record_field_guarded_total
    (baseEnv : AbsEnv) (base : ConcreteState)
    (iVar : VarId) (posF doneF : FieldId) (b : BufId) (m : BytesMethod)
    (bs : BytesBuf)
    (hbase : baseEnv.satisfies base)
    (hlen : bs.len = base.bufLens b)
    (hupperNoIdx : ∀ u, upperRelIn u baseEnv.upperFacts = true →
      (u.targetIsField = false → u.targetId ≠ iVar) ∧
      (u.targetIsField = true  → u.targetId ≠ posF)) :
    let ls : LoopSpec :=
      { idxVar     := iVar
        fieldId    := posF
        initVal    := 0
        whileGuard := .and (.fieldLtLen posF b) (.not (.flag doneF))
        fieldUpd   := .addC posF 1 }
    let hdrEnv := (baseEnv.setVar iVar Range.nonNeg).setField posF Range.nonNeg
    let bodyEnv := narrowEnv hdrEnv ls.whileGuard
    ls.checkFieldInvariant baseEnv Range.nonNeg = true ∧
    checkAndLowerBytesTotal bodyEnv (.field posF) b m = .acceptedTotal .uncheckedByteVal ∧
    (∀ t σ, ls.runIter base t = some σ → ls.whileGuard.eval σ = true →
      evalBytesChecked bs (σ.fields posF) = .ok (evalBytesUnchecked bs (σ.fields posF))) := by
  intro ls hdrEnv bodyEnv
  have hinv : ls.checkFieldInvariant baseEnv Range.nonNeg = true := by
    simp [ls, LoopSpec.checkFieldInvariant, narrowEnv, AbsEnv.setVar, AbsEnv.setField,
          AbsEnv.addUpper, FieldUpdate.absEval, addConstRange, Range.const, Range.nonNeg,
          Range.subrange, Range.isEmpty, Bound.le, Bound.addConst]
  have hchk : checkAndLowerBytesTotal bodyEnv (.field posF) b m = .acceptedTotal .uncheckedByteVal := by
    have hp : indexProvenInBounds bodyEnv (.field posF) b = true := by
      simp [bodyEnv, hdrEnv, ls, narrowEnv, AbsEnv.setField, AbsEnv.addUpper,
            indexProvenInBounds, Range.isNonNeg, Range.subrange, Range.isEmpty,
            Range.nonNeg, Bound.le, upperRelIn]
    unfold checkAndLowerBytesTotal
    rw [hp]
    simp only [↓reduceIte]
    cases m <;> rfl
  refine ⟨hinv, hchk, ?_⟩
  intro t σ hrun hguard
  have hsatBody := loopSpec_body_narrowed_sound ls baseEnv base Range.nonNeg
    hbase hinv hupperNoIdx hrun hguard
  have hbufEq : σ.bufLens b = base.bufLens b := by
    clear hsatBody hguard
    induction t generalizing σ with
    | zero =>
      simp only [LoopSpec.runIter, Option.some.injEq] at hrun
      subst hrun; rfl
    | succ t ih =>
      simp only [LoopSpec.runIter] at hrun
      cases hprev : ls.runIter base t with
      | none => simp [hprev] at hrun
      | some σ0 =>
        simp only [hprev] at hrun
        cases hg0 : ls.whileGuard.eval σ0 with
        | false => simp [hg0] at hrun
        | true =>
          simp only [hg0, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact ih σ0 hprev
  have hres := checkAndLowerBytesTotal_sound hchk hsatBody (hlen.trans hbufEq.symm)
  exact hres.2.1

/-! ### 4.3 Fail-Closed Rejection of Unguarded and Half-Guarded `Bytes.get` / `byte_at` -/

/-- Default unconstrained environment (`i : int`, empty `upperFacts`). -/
def emptyEnv : AbsEnv :=
  { varRanges   := fun _ => Range.i64
    fieldRanges := fun _ => Range.i64
    upperFacts  := [] }

/-- **S60 Part B (Fail-Closed Rejection 1 — Completely Unguarded `bs.get(i)` / `bs.byte_at(i)`)**:
    With no guards on `i : int`, Stage 1 rejects with `.rejectedOutOfBounds`. -/
theorem s60b_unguarded_rejected (v : VarId) (b : BufId) (m : BytesMethod) :
    checkAndLowerBytesTotal emptyEnv (.var v) b m = .rejectedOutOfBounds := by
  simp [checkAndLowerBytesTotal, indexProvenInBounds, emptyEnv, upperRelIn]

/-- **S60 Part B (Fail-Closed Rejection 2 — Half-Guarded Upper-Only `if i < bs.len`)**:
    Guarding ONLY `i < bs.len` without proving `0 ≤ i` MUST be rejected with
    `.rejectedOutOfBounds` because `i = -1` satisfies `i < bs.len` yet traps! -/
theorem s60b_half_guarded_upper_only_rejected (v : VarId) (b : BufId) (m : BytesMethod) :
    let eHalf := narrowEnv emptyEnv (.varLtLen v b)
    checkAndLowerBytesTotal eHalf (.var v) b m = .rejectedOutOfBounds ∧
    (∃ bs : BytesBuf, ∃ i : Int,
      i < (bs.len : Int) ∧ evalBytesChecked bs i = .errOutOfBounds) := by
  constructor
  · simp [checkAndLowerBytesTotal, indexProvenInBounds, narrowEnv, emptyEnv,
          AbsEnv.addUpper, Range.isNonNeg, Range.subrange, Range.isEmpty,
          Range.i64, Range.nonNeg, I64_MIN, I64_MAX, Bound.le]
  · refine ⟨⟨[65]⟩, -1, by decide, ?_⟩
    exact evalBytesChecked_neg_oob ⟨[65]⟩ (-1) (by omega)

/-- **S60 Part B (Fail-Closed Rejection 3 — Half-Guarded Lower-Only `if i >= 0`)**:
    Guarding ONLY `i >= 0` without proving `i < bs.len` MUST be rejected with
    `.rejectedOutOfBounds` because `i = bs.len` satisfies `0 ≤ i` yet traps! -/
theorem s60b_half_guarded_lower_only_rejected (v : VarId) (b : BufId) (m : BytesMethod) :
    let eHalf := narrowEnv emptyEnv (.varCmpConst v .ge 0)
    checkAndLowerBytesTotal eHalf (.var v) b m = .rejectedOutOfBounds ∧
    (∃ bs : BytesBuf, ∃ i : Int,
      0 ≤ i ∧ evalBytesChecked bs i = .errOutOfBounds) := by
  constructor
  · simp [checkAndLowerBytesTotal, indexProvenInBounds, narrowEnv, emptyEnv,
          AbsEnv.setVar, upperRelIn]
  · refine ⟨⟨[65]⟩, 1, by omega, ?_⟩
    exact evalBytesChecked_ge_len_oob ⟨[65]⟩ 1 (by decide)

/-! ## 5. End-to-End Part A + Part B Composition -/

/-- **End-to-End S60 Theorem (Part A Negated-Branch Non-Negativity -> Part B
    `Bytes.get` Totality)**:
    Consider:
    ```zed
    f(bs: Bytes, n: int) -> int {
        idx = if n < 0 then 0 - n else n;
        if idx < bs.len then bs.get(idx) else 0
    }
    ```
    1. Part A proves `idx` has range `rIdx = join (0 - (i64 ∩ (-∞, -1])) (i64 ∩ [0, +∞))`
       which contains `absN` for every `n ∈ InI64` and is statically non-negative.
    2. Part B narrows `idx < bs.len` on that non-negative range and discharges
       `checkAndLowerBytesTotal = .acceptedTotal .uncheckedByteVal`.
    3. For every `n ∈ InI64` and `bs : BytesBuf`, whenever `absN < bs.len`,
       `evalBytesChecked bs absN = .ok (evalBytesUnchecked bs absN)`. -/
theorem s60_end_to_end_neg_branch_into_bytes_get_total
    (idxVar : VarId) (b : BufId) (m : BytesMethod) (bs : BytesBuf) (n : Int)
    (hn : InI64 n) :
    let rThen := constSubRange 0 (narrowRange Range.i64 .lt 0)
    let rElse := narrowRange Range.i64 (CmpOp.lt.negate) 0
    let rIdx  := rThen.join rElse
    let e1    := emptyEnv.setVar idxVar rIdx
    let e2    := narrowEnv e1 (.varLtLen idxVar b)
    let absN  := if n < 0 then 0 - n else n
    rIdx.mem absN ∧
    rIdx.isNonNeg = true ∧
    checkAndLowerBytesTotal e2 (.var idxVar) b m = .acceptedTotal .uncheckedByteVal ∧
    (absN < (bs.len : Int) →
      evalBytesChecked bs absN = .ok (evalBytesUnchecked bs absN)) := by
  intro rThen rElse rIdx e1 e2 absN
  have hmem : rIdx.mem absN := by
    dsimp only [rIdx, rThen, rElse, absN]
    by_cases hlt : n < 0
    · simp only [hlt, ↓reduceIte]
      have h1 : (narrowRange Range.i64 .lt 0).mem n :=
        narrowRange_sound hn (by simp [CmpOp.eval, hlt])
      exact range_join_mem_left (constSubRange_sound 0 h1)
    · simp only [hlt, ↓reduceIte]
      have h2 : (narrowRange Range.i64 CmpOp.lt.negate 0).mem n :=
        narrowRange_else_sound hn (by simp [CmpOp.eval, hlt])
      exact range_join_mem_right h2
  have hnn : rIdx.isNonNeg = true := by
    decide
  have hchk : checkAndLowerBytesTotal e2 (.var idxVar) b m = .acceptedTotal .uncheckedByteVal := by
    apply s60b_refined_param_upper_guard_accepted e1 idxVar b m
    simp [e1, AbsEnv.setVar, hnn]
  refine ⟨hmem, hnn, hchk, ?_⟩
  intro hlt
  have hlo : 0 ≤ absN := range_isNonNeg_sound hnn hmem
  exact evalBytesChecked_eq_unchecked_of_inBounds bs absN hlo hlt

/-! ## 6. Executable `decide` Witnesses & Counterexamples (Stage 1 S60 Suite) -/

/-- Witness 1 (Part A): `0 - n`, `-n`, and `10 - n` under `n < 0` / `n <= 5`
    satisfy `int[0..]`, while `0 - n` fails finite `int[0..=I64_MAX]`. -/
theorem witness_s60a_neg_and_sub_ranges :
    (constSubRange 0 (narrowRange Range.i64 .lt 0)).isNonNeg = true ∧
    (negRange (narrowRange Range.i64 .lt 0)).isNonNeg = true ∧
    (constSubRange 10 (narrowRange Range.i64 .le 5)).isNonNeg = true ∧
    (narrowRange Range.i64 .ge 0).isNonNeg = true ∧
    (constSubRange 0 (narrowRange Range.i64 .lt 0)).subrange Range.nonNegI64 = false := by
  decide

/-- Witness 2 (Part A): Unreachable call-site constant pruning (`f(5)` and `f(-5)`):
    - For `n = 5`, the `n < 0` branch is empty (`isEmpty = true`) and `n >= 0` is `[5, 5]`.
    - For `n = -5`, the `n < 0` branch is `[-5, -5]` (`0 - n = [5, 5]`) and `n >= 0` is empty. -/
theorem witness_s60a_unreachable_const_pruning :
    (narrowRange (Range.const 5) .lt 0).isEmpty = true ∧
    (narrowRange (Range.const 5) .ge 0) = Range.const 5 ∧
    (narrowRange (Range.const (-5)) .lt 0) = Range.const (-5) ∧
    (constSubRange 0 (narrowRange (Range.const (-5)) .lt 0)) = Range.const 5 ∧
    (narrowRange (Range.const (-5)) .ge 0).isEmpty = true := by
  decide

/-- Counterexample 1 (Part A): Unsafe `u(n)` under `n < 0` is rejected (`isNonNeg = false`),
    and `0 - I64_MIN` exceeds `I64_MAX`. -/
theorem refutation_s60a_unsafe_unnegated_and_i64_min :
    (narrowRange Range.i64 .lt 0).isNonNeg = false ∧
    (constSubRange 0 (narrowRange Range.i64 .lt 0)).hi = .fin 9223372036854775808 ∧
    (constSubRange 0 (narrowRange Range.i64 .lt 0)).subrange Range.nonNegI64 = false := by
  decide

/-- Witness 3 (Part B): `lower_str_bytes_method` honors `idx_total` for `Bytes.get`,
    `Bytes.byte_at`, and `bs[i]`, while `Str.get` stays checked even when `idx_total = true`. -/
theorem witness_s60b_lower_str_bytes_method :
    lowerStrBytesMethod true .get true = .uncheckedByteVal ∧
    lowerStrBytesMethod true .get false = .checkedByteUnion ∧
    lowerStrBytesMethod true .byteAt true = .uncheckedByteVal ∧
    lowerStrBytesMethod true .byteAt false = .checkedByteUnion ∧
    lowerStrBytesMethod true .indexOp true = .uncheckedByteVal ∧
    lowerStrBytesMethod true .indexOp false = .checkedByteUnion ∧
    lowerStrBytesMethod false .get true = .checkedByteUnion ∧
    lowerStrBytesMethod false .byteAt true = .uncheckedByteVal := by
  decide

/-- Witness 4 (Part B): Guarded `if i >= 0 && i < bs.len`, refined `i: int[0..=100]`
    + `if i < bs.len`, and loop index `while i < bs.len && !k` all accept as total. -/
theorem witness_s60b_guarded_cases_accepted :
    let eAt0 := narrowEnv emptyEnv (.and (.varCmpConst 0 .ge 0) (.varLtLen 0 0))
    let eAt1 := narrowEnv (emptyEnv.setVar 0 (Range.closed 0 100)) (.varLtLen 0 0)
    let eLoop := narrowEnv (emptyEnv.setVar 0 Range.nonNeg)
      (.and (.varLtLen 0 0) (.not (.flag 0)))
    checkAndLowerBytesTotal eAt0 (.var 0) 0 .byteAt = .acceptedTotal .uncheckedByteVal ∧
    checkAndLowerBytesTotal eAt1 (.var 0) 0 .byteAt = .acceptedTotal .uncheckedByteVal ∧
    checkAndLowerBytesTotal eLoop (.var 0) 0 .get = .acceptedTotal .uncheckedByteVal ∧
    checkAndLowerBytesTotal eLoop (.var 0) 0 .indexOp = .acceptedTotal .uncheckedByteVal := by
  decide

/-- Witness 5 (Part B): Loop record-field invariant (`pos = 0`, `pos' = pos + 1`,
    `while pos < bs.len && !k`) passes `checkFieldInvariant` and accepts `bs.get(pos)`. -/
theorem witness_s60b_loop_record_field_accepted :
    let ls : LoopSpec :=
      { idxVar     := 0
        fieldId    := 0
        initVal    := 0
        whileGuard := .and (.fieldLtLen 0 0) (.not (.flag 1))
        fieldUpd   := .addC 0 1 }
    let hdrEnv := (emptyEnv.setVar 0 Range.nonNeg).setField 0 Range.nonNeg
    let bodyEnv := narrowEnv hdrEnv ls.whileGuard
    ls.checkFieldInvariant emptyEnv Range.nonNeg = true ∧
    checkAndLowerBytesTotal bodyEnv (.field 0) 0 .get = .acceptedTotal .uncheckedByteVal := by
  decide

/-- Counterexample 2 (Part B): Unguarded and half-guarded (`i < bs.len` only or
    `i >= 0` only) `Bytes.get` / `Bytes.byte_at` accesses are rejected with `#outOfBounds`,
    and concrete out-of-bounds reads evaluate to `.errOutOfBounds`. -/
theorem refutation_s60b_unguarded_and_half_guarded_rejected :
    let eHalfHi := narrowEnv emptyEnv (.varLtLen 0 0)
    let eHalfLo := narrowEnv emptyEnv (.varCmpConst 0 .ge 0)
    checkAndLowerBytesTotal emptyEnv (.var 0) 0 .get = .rejectedOutOfBounds ∧
    checkAndLowerBytesTotal eHalfHi (.var 0) 0 .get = .rejectedOutOfBounds ∧
    checkAndLowerBytesTotal emptyEnv (.var 0) 0 .byteAt = .rejectedOutOfBounds ∧
    checkAndLowerBytesTotal eHalfHi (.var 0) 0 .byteAt = .rejectedOutOfBounds ∧
    checkAndLowerBytesTotal eHalfLo (.var 0) 0 .get = .rejectedOutOfBounds ∧
    evalBytesChecked ⟨[13]⟩ (-1) = .errOutOfBounds ∧
    evalBytesChecked ⟨[13]⟩ 1 = .errOutOfBounds ∧
    evalBytesChecked ⟨[13]⟩ 0 = .ok 13 := by
  decide

end ZedVerify.Stage1S60BytesGetBoundsGuardSound
