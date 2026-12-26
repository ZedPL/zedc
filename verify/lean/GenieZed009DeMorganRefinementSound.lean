/-
  Wave 66 — Zero-Trust Soundness of De Morgan Complement Propagation for Interval Refinement
  Narrowing (`!(a >= lo && a <= hi) <-> (a < lo || a > hi)`), with Unicode Scalar Value
  Specialization (`U+0000..U+D7FF ∪ U+E000..U+10FFFF`, ZED-009)
  (`verify/lean/GenieZed009DeMorganRefinementSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero
  `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):
  models closed intervals and finite-union `RangeSet`s, recursive De Morgan Negation Normal Form
  (`pushNot`), flow-sensitive branch narrowing (`narrowBranch`), exact interval-complement
  subtraction, ZED-009 Unicode scalar refinement soundness, and executable counterexample
  refutations (`CE1`–`CE7`).
-/

namespace ZedVerify.GenieZed009DeMorganRefinementSound

/-! ## 1. Closed Intervals, Comparison Operators & Multi-Interval `RangeSet` Domain -/
abbrev Var := Nat
abbrev Env := Var → Int
inductive CmpOp where | lt | le | gt | ge | eq | ne deriving DecidableEq, Repr
def evalCmp : CmpOp → Int → Int → Bool
  | .lt, a, k => decide (a < k) | .le, a, k => decide (a ≤ k)
  | .gt, a, k => decide (a > k) | .ge, a, k => decide (a ≥ k)
  | .eq, a, k => decide (a = k) | .ne, a, k => decide (a ≠ k)
def negCmp : CmpOp → CmpOp
  | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le | .eq => .ne | .ne => .eq
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr
def Interval.contains (iv : Interval) (x : Int) : Bool := decide (iv.lo ≤ x ∧ x ≤ iv.hi)
def Interval.isEmpty (iv : Interval) : Bool := decide (iv.hi < iv.lo)
def Interval.inter (a b : Interval) : Option Interval :=
  let lo := max a.lo b.lo; let hi := min a.hi b.hi
  if lo ≤ hi then some ⟨lo, hi⟩ else none
/-- Subtract closed interval `excl` from `iv`, returning 0, 1, or 2 closed intervals. -/
def Interval.subInterval (iv excl : Interval) : List Interval :=
  if iv.hi < iv.lo then []
  else if excl.hi < excl.lo then [iv]
  else if excl.hi < iv.lo ∨ iv.hi < excl.lo then [iv]
  else
    let left  := if iv.lo < excl.lo then [⟨iv.lo, excl.lo - 1⟩] else []
    let right := if excl.hi < iv.hi then [⟨excl.hi + 1, iv.hi⟩] else []
    left ++ right
def Interval.narrow (r : Interval) (op : CmpOp) (k : Int) : List Interval :=
  match op with
  | .lt => let hi := min r.hi (k - 1); if r.lo ≤ hi then [⟨r.lo, hi⟩] else []
  | .le => let hi := min r.hi k;       if r.lo ≤ hi then [⟨r.lo, hi⟩] else []
  | .gt => let lo := max r.lo (k + 1); if lo ≤ r.hi then [⟨lo, r.hi⟩] else []
  | .ge => let lo := max r.lo k;       if lo ≤ r.hi then [⟨lo, r.hi⟩] else []
  | .eq => match r.inter ⟨k, k⟩ with | some iv => [iv] | none => []
  | .ne => r.subInterval ⟨k, k⟩
abbrev RangeSet := List Interval
def rsContains (rs : RangeSet) (x : Int) : Bool := rs.any (·.contains x)
def rsIsEmpty (rs : RangeSet) : Bool := rs.all Interval.isEmpty
def rsUnion (a b : RangeSet) : RangeSet := a ++ b
def rsExclude (rs : RangeSet) (excl : Interval) : RangeSet := rs.flatMap (·.subInterval excl)
def rsNarrow (rs : RangeSet) (op : CmpOp) (k : Int) : RangeSet := rs.flatMap (·.narrow op k)
/-- Exact decidable subset check: `sub ⊆ sup` iff `sub \ sup = ∅`. -/
def rsSubsumes (sub sup : RangeSet) : Bool := rsIsEmpty (sup.foldl rsExclude sub)
private theorem bool_eq_of_iff {b1 b2 : Bool} (h : b1 = true ↔ b2 = true) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp_all
theorem Interval.isEmpty_iff (iv : Interval) :
    iv.isEmpty = true ↔ ∀ x, iv.contains x = false := by
  simp only [Interval.isEmpty, Interval.contains, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h x ⟨_, _⟩; omega
  · intro h
    by_cases hle : iv.lo ≤ iv.hi
    · exfalso; exact h iv.lo ⟨Int.le_refl _, hle⟩
    · omega
theorem Interval.inter_contains (a b : Interval) (x : Int) :
    (match a.inter b with | some c => c.contains x | none => false) =
      (a.contains x && b.contains x) := by
  unfold Interval.inter; dsimp only
  by_cases h : max a.lo b.lo ≤ min a.hi b.hi <;> simp only [h, ↓reduceIte] <;>
  · apply bool_eq_of_iff
    simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true]
    constructor <;> (intro hp; first | contradiction | omega)
theorem Interval.subInterval_contains (iv excl : Interval) (x : Int) :
    rsContains (iv.subInterval excl) x = (iv.contains x && !(excl.contains x)) := by
  unfold Interval.subInterval rsContains
  by_cases h1 : iv.hi < iv.lo
  · simp only [h1, ↓reduceIte, List.any_nil]; apply bool_eq_of_iff
    simp only [Interval.contains, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.false_eq_true]
    constructor <;> (intro hp; first | contradiction | omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : excl.hi < excl.lo
    · simp only [h2, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]; apply bool_eq_of_iff
      simp only [Interval.contains, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      constructor <;> (intro hp; first | contradiction | omega)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : excl.hi < iv.lo ∨ iv.hi < excl.lo
      · simp only [h3, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
        apply bool_eq_of_iff
        simp only [Interval.contains, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not]
        constructor <;> (intro hp; first | contradiction | omega)
      · simp only [h3, ↓reduceIte]
        by_cases hl : iv.lo < excl.lo <;> by_cases hr : excl.hi < iv.hi <;>
        · simp only [hl, hr, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
            List.any_cons, List.any_nil, Bool.or_false]
          apply bool_eq_of_iff
          simp only [Interval.contains, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true]
          constructor <;> (intro hp; first | contradiction | omega)
theorem Interval.narrow_contains (r : Interval) (op : CmpOp) (k x : Int) :
    rsContains (r.narrow op k) x = (r.contains x && evalCmp op x k) := by
  cases op with
  | lt | le | gt | ge =>
    unfold Interval.narrow rsContains; dsimp only; split <;>
    · simp only [List.any_cons, List.any_nil, Bool.or_false]
      apply bool_eq_of_iff
      simp only [Interval.contains, evalCmp, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true]
      constructor <;> (intro hp; first | contradiction | omega)
  | eq =>
    unfold Interval.narrow rsContains
    have hm := Interval.inter_contains r ⟨k, k⟩ x
    cases hi : r.inter ⟨k, k⟩ with
    | none =>
      rw [hi] at hm; simp only [List.any_nil]; apply bool_eq_of_iff
      have hff : (r.contains x && Interval.contains ⟨k, k⟩ x) = false := hm.symm
      simp only [Bool.and_eq_false_iff, Interval.contains, decide_eq_false_iff_not] at hff
      simp only [Bool.false_eq_true, Bool.and_eq_true, Interval.contains, evalCmp,
        decide_eq_true_eq, false_iff, not_and]
      intro hrc hxk; rcases hff with h | h <;> omega
    | some iv =>
      rw [hi] at hm; simp only [List.any_cons, List.any_nil, Bool.or_false, hm]
      apply bool_eq_of_iff
      simp only [Bool.and_eq_true, Interval.contains, evalCmp, decide_eq_true_eq]
      constructor <;> intro hp <;> omega
  | ne =>
    unfold Interval.narrow; rw [Interval.subInterval_contains]; apply bool_eq_of_iff
    simp only [Bool.and_eq_true, Bool.not_eq_true', Interval.contains, evalCmp, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor <;> intro hp <;> omega
theorem rsContains_union (a b : RangeSet) (x : Int) :
    rsContains (rsUnion a b) x = (rsContains a x || rsContains b x) := by
  simp [rsUnion, rsContains, List.any_append]
theorem rsIsEmpty_iff (rs : RangeSet) :
    rsIsEmpty rs = true ↔ ∀ x, rsContains rs x = false := by
  induction rs with
  | nil => simp [rsIsEmpty, rsContains]
  | cons iv rest ih =>
    simp only [rsIsEmpty, rsContains, List.all_cons, List.any_cons, Bool.and_eq_true,
      Bool.or_eq_false_iff, Interval.isEmpty_iff]
    change (∀ x, iv.contains x = false) ∧ rsIsEmpty rest = true ↔ _
    rw [ih]
    exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩
theorem rsContains_exclude (rs : RangeSet) (excl : Interval) (x : Int) :
    rsContains (rsExclude rs excl) x = (rsContains rs x && !(excl.contains x)) := by
  induction rs with
  | nil => simp [rsExclude, rsContains]
  | cons r rest ih =>
    simp only [rsExclude, rsContains, List.flatMap_cons, List.any_append, List.any_cons]
    change (rsContains (r.subInterval excl) x || rsContains (rsExclude rest excl) x) =
      ((r.contains x || rsContains rest x) && !(excl.contains x))
    rw [Interval.subInterval_contains, ih]
    cases r.contains x <;> cases rsContains rest x <;> cases excl.contains x <;> rfl
theorem rsContains_narrow (rs : RangeSet) (op : CmpOp) (k x : Int) :
    rsContains (rsNarrow rs op k) x = (rsContains rs x && evalCmp op x k) := by
  induction rs with
  | nil => simp [rsNarrow, rsContains]
  | cons r rest ih =>
    simp only [rsNarrow, rsContains, List.flatMap_cons, List.any_append, List.any_cons]
    change (rsContains (r.narrow op k) x || rsContains (rsNarrow rest op k) x) =
      ((r.contains x || rsContains rest x) && evalCmp op x k)
    rw [Interval.narrow_contains, ih]
    cases r.contains x <;> cases rsContains rest x <;> cases evalCmp op x k <;> rfl
theorem rsSubsumes_iff (sub sup : RangeSet) :
    rsSubsumes sub sup = true ↔ ∀ x, rsContains sub x = true → rsContains sup x = true := by
  have hfold : ∀ (s a : RangeSet) (x : Int),
      rsContains (s.foldl rsExclude a) x = (rsContains a x && !(rsContains s x)) := by
    intro s; induction s with
    | nil => intro a x; simp [rsContains]
    | cons iv rest ih =>
      intro a x; simp only [List.foldl_cons]
      rw [ih (rsExclude a iv) x, rsContains_exclude]
      change _ = (rsContains a x && !(iv.contains x || rsContains rest x))
      cases rsContains a x <;> cases iv.contains x <;> cases rsContains rest x <;> rfl
  unfold rsSubsumes; rw [rsIsEmpty_iff]
  constructor
  · intro h x hsub; have hf := h x; rw [hfold] at hf
    cases hsup : rsContains sup x
    · simp [hsub, hsup] at hf
    · rfl
  · intro h x; rw [hfold]; cases hsub : rsContains sub x
    · rfl
    · simp [h x hsub]

/-! ## 2. Guard AST, Core ZED-009 De Morgan Complement Laws & NNF Push-Down -/
theorem evalCmp_negCmp (op : CmpOp) (a k : Int) :
    evalCmp (negCmp op) a k = !(evalCmp op a k) := by
  apply bool_eq_of_iff
  cases op <;> simp only [negCmp, evalCmp, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] <;> constructor <;> intro h <;> omega
/-- Theorem 1 (ZED-009 Core De Morgan Complement Law — Executable Bool Form):
    `!(a >= lo && a <= hi) = (a < lo || a > hi)` for all integers `a`, `lo`, `hi`. -/
theorem demorgan_interval_complement_bool (a lo hi : Int) :
    (!(decide (a ≥ lo) && decide (a ≤ hi))) = (decide (a < lo) || decide (a > hi)) := by
  apply bool_eq_of_iff
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor <;> intro h <;> omega
/-- Theorem 2 (ZED-009 Core De Morgan Complement Law — Propositional Form):
    `¬(lo ≤ a ∧ a ≤ hi) ↔ (a < lo ∨ a > hi)`. -/
theorem demorgan_interval_complement_prop (a lo hi : Int) :
    ¬(lo ≤ a ∧ a ≤ hi) ↔ (a < lo ∨ a > hi) := by
  constructor
  · intro h; by_cases hlt : a < lo
    · exact Or.inl hlt
    · exact Or.inr (by omega)
  · intro h ⟨_, _⟩; rcases h with hlt | hgt <;> omega
/-- Theorem 3 (Half-Open & Open Interval De Morgan Variants). -/
theorem demorgan_interval_variants (a lo hi : Int) :
    ((!(decide (a ≥ lo) && decide (a < hi))) = (decide (a < lo) || decide (a ≥ hi))) ∧
    ((!(decide (a > lo) && decide (a ≤ hi))) = (decide (a ≤ lo) || decide (a > hi))) ∧
    ((!(decide (a > lo) && decide (a < hi))) = (decide (a ≤ lo) || decide (a ≥ hi))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply bool_eq_of_iff
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor <;> intro h <;> omega
inductive GuardExpr where
  | lit (b : Bool) | cmp (op : CmpOp) (v : Var) (k : Int)
  | not (g : GuardExpr) | and (g1 g2 : GuardExpr) | or (g1 g2 : GuardExpr)
  deriving DecidableEq, Repr
def evalGuard : GuardExpr → Env → Bool
  | .lit b, _        => b
  | .cmp op v k, env => evalCmp op (env v) k
  | .not g, env      => !(evalGuard g env)
  | .and g1 g2, env  => evalGuard g1 env && evalGuard g2 env
  | .or g1 g2, env   => evalGuard g1 env || evalGuard g2 env
/-- Recursive De Morgan negation push-down into Negation Normal Form (NNF). -/
def pushNot (neg : Bool) : GuardExpr → GuardExpr
  | .lit b      => .lit (if neg then !b else b)
  | .cmp op v k => .cmp (if neg then negCmp op else op) v k
  | .not g      => pushNot (!neg) g
  | .and g1 g2  => if neg then .or (pushNot true g1) (pushNot true g2)
                   else .and (pushNot false g1) (pushNot false g2)
  | .or g1 g2   => if neg then .and (pushNot true g1) (pushNot true g2)
                   else .or (pushNot false g1) (pushNot false g2)
/-- Theorem 4 (Soundness of Recursive De Morgan NNF Push-Down). -/
theorem evalGuard_pushNot (g : GuardExpr) (env : Env) :
    ∀ neg : Bool, evalGuard (pushNot neg g) env =
      if neg then !(evalGuard g env) else evalGuard g env := by
  induction g with
  | lit b => intro neg; cases neg <;> rfl
  | cmp op v k => intro neg; cases neg <;> simp [pushNot, evalGuard, evalCmp_negCmp]
  | not g ih => intro neg; cases neg <;> simp [pushNot, evalGuard, ih]
  | and g1 g2 ih1 ih2 =>
    intro neg; cases neg
    · simp [pushNot, evalGuard, ih1 false, ih2 false]
    · simp [pushNot, evalGuard, ih1 true, ih2 true, Bool.not_and]
  | or g1 g2 ih1 ih2 =>
    intro neg; cases neg
    · simp [pushNot, evalGuard, ih1 false, ih2 false]
    · simp [pushNot, evalGuard, ih1 true, ih2 true, Bool.not_or]

/-! ## 3. Flow-Sensitive Interval Narrowing & Master Soundness -/
abbrev RefineEnv := Var → RangeSet
def RefineEnv.models (renv : RefineEnv) (env : Env) : Prop :=
  ∀ v, rsContains (renv v) (env v) = true
def RefineEnv.update (renv : RefineEnv) (v : Var) (rs : RangeSet) : RefineEnv :=
  fun w => if w = v then rs else renv w
def RefineEnv.join (r1 r2 : RefineEnv) : RefineEnv := fun v => rsUnion (r1 v) (r2 v)
def narrowNNF (renv : RefineEnv) : GuardExpr → RefineEnv
  | .lit true   => renv
  | .lit false  => fun _ => []
  | .cmp op v k => renv.update v (rsNarrow (renv v) op k)
  | .and g1 g2  => narrowNNF (narrowNNF renv g1) g2
  | .or g1 g2   => RefineEnv.join (narrowNNF renv g1) (narrowNNF renv g2)
  | .not _      => renv
/-- ZED-009 Flow-Sensitive Branch Narrowing: push negation via De Morgan, then narrow NNF. -/
def narrowBranch (renv : RefineEnv) (g : GuardExpr) (branch : Bool) : RefineEnv :=
  narrowNNF renv (pushNot (!branch) g)
private theorem narrowNNF_sound (g : GuardExpr) :
    ∀ (renv : RefineEnv) (env : Env),
      renv.models env → evalGuard g env = true → (narrowNNF renv g).models env := by
  induction g with
  | lit b =>
    intro renv env hm hg; cases b
    · simp [evalGuard] at hg
    · exact hm
  | cmp op v k =>
    intro renv env hm hg w; simp only [narrowNNF, RefineEnv.update]
    by_cases hw : w = v
    · subst hw; have hcmp : evalCmp op (env w) k = true := hg
      simp only [↓reduceIte, rsContains_narrow, hm w, hcmp]; rfl
    · simp only [hw, ↓reduceIte]; exact hm w
  | not _ => intro renv env hm _; exact hm
  | and g1 g2 ih1 ih2 =>
    intro renv env hm hg; simp only [evalGuard, Bool.and_eq_true] at hg
    exact ih2 _ env (ih1 renv env hm hg.1) hg.2
  | or g1 g2 ih1 ih2 =>
    intro renv env hm hg w
    simp only [evalGuard, Bool.or_eq_true] at hg
    simp only [narrowNNF, RefineEnv.join, rsContains_union, Bool.or_eq_true]
    cases hg with
    | inl h1 => exact Or.inl (ih1 renv env hm h1 w)
    | inr h2 => exact Or.inr (ih2 renv env hm h2 w)
/-- Theorem 5 (Master Soundness of ZED-009 De Morgan Branch Narrowing). -/
theorem narrowBranch_sound (renv : RefineEnv) (env : Env) (g : GuardExpr) (branch : Bool)
    (hm : renv.models env) (heval : evalGuard g env = branch) :
    (narrowBranch renv g branch).models env := by
  unfold narrowBranch; apply narrowNNF_sound _ renv env hm
  rw [evalGuard_pushNot, heval]; cases branch <;> rfl
/-- Theorem 6 (Exact Complement Narrowing for `!(v >= lo && v <= hi)`):
    De Morgan narrowing on the `true` branch of `!(v >= lo && v <= hi)` (equivalently the `false`
    branch of `v >= lo && v <= hi`) matches exact interval subtraction `rsExclude _ [lo, hi]`. -/
theorem narrowBranch_demorgan_interval_exact (renv : RefineEnv) (v : Var) (lo hi x : Int) :
    let gIn := GuardExpr.and (.cmp .ge v lo) (.cmp .le v hi)
    rsContains (narrowBranch renv (.not gIn) true v) x =
      (rsContains (renv v) x && (decide (x < lo) || decide (x > hi))) ∧
    rsContains (narrowBranch renv gIn false v) x =
      rsContains (rsExclude (renv v) ⟨lo, hi⟩) x := by
  dsimp only
  have h1 : rsContains (narrowBranch renv (.not (.and (.cmp .ge v lo) (.cmp .le v hi))) true v) x =
      (rsContains (renv v) x && (decide (x < lo) || decide (x > hi))) := by
    simp only [narrowBranch, pushNot, Bool.not_true, Bool.not_false, ↓reduceIte, negCmp, narrowNNF,
      RefineEnv.join, RefineEnv.update, rsContains_union, rsContains_narrow, evalCmp]
    cases rsContains (renv v) x <;> cases decide (x < lo) <;> cases decide (x > hi) <;> rfl
  have h2 : rsContains (narrowBranch renv (.and (.cmp .ge v lo) (.cmp .le v hi)) false v) x =
      rsContains (rsExclude (renv v) ⟨lo, hi⟩) x := by
    simp only [narrowBranch, pushNot, Bool.not_false, ↓reduceIte, negCmp, narrowNNF, RefineEnv.join,
      RefineEnv.update, rsContains_union, rsContains_narrow, evalCmp, rsContains_exclude]
    apply bool_eq_of_iff
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Interval.contains,
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (⟨hr, hlt⟩ | ⟨hr, hgt⟩) <;> exact ⟨hr, by omega⟩
    · rintro ⟨hr, hnot⟩; by_cases hlt : x < lo
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr ⟨hr, by omega⟩
  exact ⟨h1, h2⟩

/-! ## 4. ZED-009 Unicode Scalar Value Refinement Specialization -/
def UNICODE_MIN  : Int := 0x0000
def SURROGATE_LO : Int := 0xD800
def SURROGATE_HI : Int := 0xDFFF
def UNICODE_MAX  : Int := 0x10FFFF
def i32Range : RangeSet := [⟨-(2 ^ 31 : Int), (2 ^ 31 : Int) - 1⟩]
def unicodeCodePointRange : RangeSet := [⟨UNICODE_MIN, UNICODE_MAX⟩]
def unicodeScalarRange : RangeSet :=
  [⟨UNICODE_MIN, SURROGATE_LO - 1⟩, ⟨SURROGATE_HI + 1, UNICODE_MAX⟩]
def isUnicodeScalar (cp : Int) : Prop :=
  (UNICODE_MIN ≤ cp ∧ cp ≤ SURROGATE_LO - 1) ∨ (SURROGATE_HI + 1 ≤ cp ∧ cp ≤ UNICODE_MAX)
def zed009SurrogateGuard (v : Var) : GuardExpr :=
  .and (.cmp .ge v SURROGATE_LO) (.cmp .le v SURROGATE_HI)
def zed009ScalarGuard (v : Var) : GuardExpr :=
  .and (.and (.cmp .ge v UNICODE_MIN) (.cmp .le v UNICODE_MAX)) (.not (zed009SurrogateGuard v))
/-- Theorem 7 (ZED-009 Unicode Scalar Refinement Exactness from `i32`). -/
theorem zed009_unicode_scalar_narrowing_exact (v : Var) :
    let narrowed := narrowBranch (fun _ => i32Range) (zed009ScalarGuard v) true v
    narrowed = unicodeScalarRange ∧ rsSubsumes narrowed unicodeScalarRange = true ∧
    rsSubsumes unicodeScalarRange narrowed = true ∧
    (∀ cp : Int, rsContains narrowed cp = true ↔ isUnicodeScalar cp) := by
  have heq : narrowBranch (fun _ => i32Range) (zed009ScalarGuard v) true v = unicodeScalarRange := by
    simp only [narrowBranch, zed009ScalarGuard, zed009SurrogateGuard, pushNot, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, negCmp, narrowNNF, RefineEnv.join,
      RefineEnv.update]
    decide
  refine ⟨heq, by rw [heq]; decide, by rw [heq]; decide, ?_⟩
  intro cp; rw [heq]
  simp only [unicodeScalarRange, rsContains, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Interval.contains, decide_eq_true_eq, isUnicodeScalar]
/-- Theorem 8 (ZED-009 Early-Return `if (cp >= 0xD800 && cp <= 0xDFFF) return` Else-Branch). -/
theorem zed009_early_return_else_branch_sound (v : Var) :
    let narrowed := narrowBranch (fun _ => unicodeCodePointRange) (zed009SurrogateGuard v) false v
    narrowed = unicodeScalarRange ∧
    (∀ cp : Int, SURROGATE_LO ≤ cp → cp ≤ SURROGATE_HI → rsContains narrowed cp = false) := by
  have heq : narrowBranch (fun _ => unicodeCodePointRange) (zed009SurrogateGuard v) false v =
      unicodeScalarRange := by
    simp only [narrowBranch, zed009SurrogateGuard, pushNot, Bool.not_false, ↓reduceIte, negCmp,
      narrowNNF, RefineEnv.join, RefineEnv.update]
    decide
  refine ⟨heq, ?_⟩
  intro cp hlo hhi; rw [heq]
  simp only [unicodeScalarRange, rsContains, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff, Interval.contains, decide_eq_false_iff_not,
    UNICODE_MIN, SURROGATE_LO, SURROGATE_HI, UNICODE_MAX] at hlo hhi ⊢
  omega

/-! ## 5. Executable Counterexample & Refutation Theorems (`CE1`–`CE7`) -/
def buggyPushNotKeepAnd (neg : Bool) : GuardExpr → GuardExpr
  | .lit b      => .lit (if neg then !b else b)
  | .cmp op v k => .cmp (if neg then negCmp op else op) v k
  | .not g      => buggyPushNotKeepAnd (!neg) g
  | .and g1 g2  => .and (buggyPushNotKeepAnd neg g1) (buggyPushNotKeepAnd neg g2)
  | .or g1 g2   => .or (buggyPushNotKeepAnd neg g1) (buggyPushNotKeepAnd neg g2)
def buggyNegCmpNonStrict : CmpOp → CmpOp
  | .lt => .gt | .ge => .le | .le => .ge | .gt => .lt | .eq => .ne | .ne => .eq
def buggyConvexHull : RangeSet → RangeSet
  | []      => []
  | r :: rs => [⟨rs.foldl (fun a iv => min a iv.lo) r.lo, rs.foldl (fun a iv => max a iv.hi) r.hi⟩]
/-- CE1: Forgetting De Morgan's `&& -> ||` flip empties the narrowed set, rejecting `'A'` & `'😀'`. -/
theorem ce1_buggy_demorgan_keep_and_empties_valid_scalars :
    let buggy := narrowNNF (fun _ => unicodeCodePointRange)
      (buggyPushNotKeepAnd true (zed009SurrogateGuard 0)) 0
    buggy = [] ∧ rsContains buggy 0x0041 = false ∧ rsContains buggy 0x1F600 = false ∧
    evalGuard (.not (zed009SurrogateGuard 0)) (fun _ => 0x0041) = true := by decide
/-- CE2: Non-strict negation (`!(a >= lo)` -> `a <= lo`) leaks surrogate bounds `0xD800`/`0xDFFF`. -/
theorem ce2_buggy_nonstrict_negation_leaks_surrogate_bounds :
    let buggyGuard := GuardExpr.or (.cmp (buggyNegCmpNonStrict .ge) 0 SURROGATE_LO)
                                   (.cmp (buggyNegCmpNonStrict .le) 0 SURROGATE_HI)
    let buggy := narrowNNF (fun _ => unicodeCodePointRange) buggyGuard 0
    rsContains buggy SURROGATE_LO = true ∧ rsContains buggy SURROGATE_HI = true ∧
    rsSubsumes buggy unicodeScalarRange = false := by decide
/-- CE3: Single convex-hull join erases the surrogate hole and falsely admits `0xD800`. -/
theorem ce3_buggy_convex_hull_erases_surrogate_hole :
    let hull := buggyConvexHull unicodeScalarRange
    hull = unicodeCodePointRange ∧ rsContains hull SURROGATE_LO = true ∧
    rsSubsumes hull unicodeScalarRange = false := by decide
/-- CE4: Degenerate/inverted bounds (`lo = 10 > hi = 5`) satisfy De Morgan vacuously for `a = 7`. -/
theorem ce4_inverted_bounds_demorgan_vacuously_true :
    (!(decide ((7 : Int) ≥ 10) && decide ((7 : Int) ≤ 5))) = true ∧
    (decide ((7 : Int) < 10) || decide ((7 : Int) > 5)) = true ∧
    rsContains (Interval.subInterval ⟨0, 20⟩ ⟨10, 5⟩) 7 = true := by decide
/-- CE5: Skipping negation push-down leaves `not` un-narrowed, leaking surrogates. -/
theorem ce5_missing_not_pushdown_fails_scalar_refinement :
    let unnarrowed := narrowNNF (fun _ => unicodeCodePointRange) (.not (zed009SurrogateGuard 0)) 0
    rsContains unnarrowed SURROGATE_LO = true ∧
    rsSubsumes unnarrowed unicodeScalarRange = false := by decide
/-- CE6: Surrogate guard alone on `i32` without `[0, 0x10FFFF]` admits `-1` and `0x110000`. -/
theorem ce6_surrogate_guard_alone_admits_out_of_bounds :
    let onlySurr := narrowBranch (fun _ => i32Range) (.not (zed009SurrogateGuard 0)) true 0
    rsContains onlySurr (-1) = true ∧ rsContains onlySurr (UNICODE_MAX + 1) = true ∧
    rsSubsumes onlySurr unicodeScalarRange = false := by decide
/-- CE7: Exact boundary witness across all 10 critical Unicode codepoint boundaries. -/
theorem ce7_unicode_scalar_boundary_witness :
    let narrowed := narrowBranch (fun _ => i32Range) (zed009ScalarGuard 0) true 0
    rsContains narrowed (-1) = false ∧ rsContains narrowed 0x0000 = true ∧
    rsContains narrowed 0xD7FF = true ∧ rsContains narrowed 0xD800 = false ∧
    rsContains narrowed 0xDBFF = false ∧ rsContains narrowed 0xDC00 = false ∧
    rsContains narrowed 0xDFFF = false ∧ rsContains narrowed 0xE000 = true ∧
    rsContains narrowed 0x10FFFF = true ∧ rsContains narrowed 0x110000 = false := by decide

end ZedVerify.GenieZed009DeMorganRefinementSound
