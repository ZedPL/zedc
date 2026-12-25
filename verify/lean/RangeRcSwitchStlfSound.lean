/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v19a Integer-Range Guard / Loop Bounds Elision, Switch Jump-Table & Binary-Dispatch Lowering,
  and Store-to-Load Forwarding (STLF) with Perceus RC Safety

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RangeRcSwitchStlfSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_int_range.zed (`optimize_int_checks_fn_seeded`, `@cryptosafe`, fail-closed)
    - zed/selfhost/stage1_driver/ir_opt_int_range_guards.zed (`collect_guards`, `query_guard`, `eval_guarded_op`,
      `eval_static_scmp`, `phi_is_nonneg_acc`, `IR_INT_RC_GUARD` stripping)
    - zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed (`find_loop_guard`, `match_step_leaf`, `refine_co_ivs`)
    - zed/backend/x64_full/x64_switch_opt.zed (`match_eq_branch`, `sort_cases`, `walk_chain`, `optimize_switch_tree_mode`)
    - zed/backend/x64_full/x64_switch_tail_helpers.zed (`build_dense_inner`, `build_sparse_tree`, `sw_build_chain_nodes`)
    - zed/backend/x64_full/stlf.zed (`is_valid_stlf_width`, `byte_ranges_overlap`, `bases_may_alias`,
      `store_conflicts_entry`, `stlf_record_store`, `stlf_lookup_load`, `x64_stlf_analyze_stream`,
      `x64_stlf_analyze_ir_ra`, `stlf_find_opt_fwds`, `x64_stlf_optimize_ir`)
    - zed/backend/x64_full/rc_verify.zed (Perceus RC-balance conservation)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) covering:

    Part 1 — SmallInt (`i62`) Carrier, Closed Interval Lattice, Branch-Guard Narrowing &
             Counted-Loop / Co-IV Bounds Elision
    Part 2 — Perceus Reference-Counted Heap, SmallInt/BigInt Runtime Tagging &
             `IR_INT_RC_GUARD` (`s1_int_dup`/`s1_int_drop`) Elision Safety
    Part 3 — Switch Jump-Table (Unsigned Range-Guard) & Balanced Binary-Dispatch
             Decision-Tree Lowering Soundness
    Part 4 — Exact-Width Straight-Line Store-to-Load Forwarding (STLF) with Alias Separation,
             FIFO Bounded Table, Register Clobber Pruning & Perceus RC-Barrier Safety
    Part 5 — Unified v19a Three-Stage Pipeline Composition, `@cryptosafe` Identity,
             Fail-Closed Validator Gate & Master Soundness Theorem
    Part 6 — Constructive Negative-Control Counterexample Theorems (Strict Guard Necessity)
    Part 7 — Executable Finite-State Kernel Witnesses (`rfl` / `decide`)
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RangeRcSwitchStlfSound.lean
-/

namespace ZedVerify.RangeRcSwitchStlfSound

/-! ============================================================================
    Part 1: SmallInt (`i62`) Carrier, Closed Interval Lattice, Branch-Guard
            Narrowing & Counted-Loop / Co-IV Bounds Elision
    ============================================================================ -/

/-- Exact maximum signed SmallInt (`i62`) value: `2^62 - 1` (`BI_K[#safe]`). -/
def BI_SAFE_MAX : Int := 4611686018427387903

/-- Exact minimum signed SmallInt (`i62`) value: `-(2^62 - 1)`. -/
def BI_SAFE_MIN : Int := -BI_SAFE_MAX

/-- Maximum shift-left base bound in `eval_loc_arith` (`1048576 = 2^20`). -/
def SHL_BASE_MAX : Int := 1048576

/-- Maximum shift-left exponent bound in `eval_loc_arith` (`16`). -/
def SHL_EXP_MAX : Int := 16

/-- Maximum dense switch key magnitude (`SW_H_K[#dense_lim] = 1048576`). -/
def SWITCH_DENSE_LIM : Int := 1048576

/-- Predicate: integer `x` fits inside the unboxed SmallInt (`i62`) range. -/
def inSafeI62 (x : Int) : Prop :=
  BI_SAFE_MIN ≤ x ∧ x ≤ BI_SAFE_MAX

/-- Decidable boolean check matching `in_safe_i62(lo, hi)` in `ir_opt_bigint_elim_facts.zed`. -/
def inSafeI62RangeBool (lo hi : Int) : Bool :=
  decide (BI_SAFE_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ BI_SAFE_MAX)

/-- Decidable point check for `inSafeI62`. -/
def inSafeI62Bool (x : Int) : Bool :=
  decide (BI_SAFE_MIN ≤ x ∧ x ≤ BI_SAFE_MAX)

theorem inSafeI62Bool_iff (x : Int) :
    inSafeI62Bool x = true ↔ inSafeI62 x := by
  simp [inSafeI62Bool, inSafeI62]

theorem inSafeI62RangeBool_iff (lo hi : Int) :
    inSafeI62RangeBool lo hi = true ↔ (BI_SAFE_MIN ≤ lo ∧ lo ≤ hi ∧ hi ≤ BI_SAFE_MAX) := by
  simp [inSafeI62RangeBool]

theorem inSafeI62_of_range {lo hi x : Int}
    (hr : inSafeI62RangeBool lo hi = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    inSafeI62 x := by
  rw [inSafeI62RangeBool_iff] at hr
  exact ⟨Int.le_trans hr.1 hlo, Int.le_trans hhi hr.2.2⟩

theorem inSafeI62_zero : inSafeI62 0 := by
  refine ⟨by decide, by decide⟩

theorem inSafeI62_neg {x : Int} (hx : inSafeI62 x) : inSafeI62 (-x) := by
  rcases hx with ⟨hlo, hhi⟩
  unfold inSafeI62 BI_SAFE_MIN at *
  omega

/-- Closed integer interval abstract domain mirroring `FullRange` (`known`, `lo`, `hi`). -/
inductive Interval where
  | bot : Interval
  | bounded (lo hi : Int) : Interval
  | top : Interval
  deriving DecidableEq, Repr

/-- Concretization `γ(iv) ⊆ ℤ`. -/
def Interval.mem (x : Int) : Interval → Prop
  | .bot => False
  | .bounded lo hi => lo ≤ x ∧ x ≤ hi
  | .top => True

/-- Soundness predicate for bounded interval well-formedness (`lo ≤ hi`). -/
def Interval.wf : Interval → Prop
  | .bot => True
  | .bounded lo hi => lo ≤ hi
  | .top => True

/-- Predicate: every concrete member of `iv` is guaranteed to be a SmallInt (`i62`). -/
def Interval.isSafeI62 : Interval → Bool
  | .bot => true
  | .bounded lo hi => inSafeI62RangeBool lo hi
  | .top => false

theorem Interval.mem_safeI62 {iv : Interval} {x : Int}
    (hs : iv.isSafeI62 = true) (hm : iv.mem x) : inSafeI62 x := by
  cases iv with
  | bot => exact False.elim hm
  | top => simp [Interval.isSafeI62] at hs
  | bounded lo hi =>
    simp [Interval.isSafeI62] at hs
    exact inSafeI62_of_range hs hm.1 hm.2

/-- Partial order on `Interval`. -/
def Interval.le : Interval → Interval → Prop
  | .bot, _ => True
  | _, .top => True
  | .bounded l1 h1, .bounded l2 h2 => l2 ≤ l1 ∧ h1 ≤ h2
  | _, _ => False

theorem Interval.le_sound {a b : Interval} {x : Int}
    (hle : a.le b) (hm : a.mem x) : b.mem x := by
  cases a <;> cases b <;> simp [Interval.le, Interval.mem] at hle hm ⊢
  omega

/-- Lattice join (CFG phi merge). -/
def Interval.join : Interval → Interval → Interval
  | .bot, b => b
  | a, .bot => a
  | .top, _ => .top
  | _, .top => .top
  | .bounded l1 h1, .bounded l2 h2 => .bounded (min l1 l2) (max h1 h2)

/-- Lattice meet (dominating branch-guard narrowing). -/
def Interval.meet : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, b => b
  | a, .top => a
  | .bounded l1 h1, .bounded l2 h2 =>
    let lo := max l1 l2
    let hi := min h1 h2
    if lo ≤ hi then .bounded lo hi else .bot

theorem Interval.mem_join_left {a b : Interval} {x : Int}
    (hm : a.mem x) : (a.join b).mem x := by
  cases a with
  | bot => exact False.elim hm
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact hm
    | top => trivial
    | bounded l2 h2 =>
      exact ⟨Int.le_trans (Int.min_le_left l1 l2) hm.1, Int.le_trans hm.2 (Int.le_max_left h1 h2)⟩

theorem Interval.mem_join_right {a b : Interval} {x : Int}
    (hm : b.mem x) : (a.join b).mem x := by
  cases a with
  | bot => exact hm
  | top => cases b <;> trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim hm
    | top => trivial
    | bounded l2 h2 =>
      exact ⟨Int.le_trans (Int.min_le_right l1 l2) hm.1, Int.le_trans hm.2 (Int.le_max_right h1 h2)⟩

theorem Interval.mem_meet_iff (a b : Interval) (x : Int) :
    (a.meet b).mem x ↔ a.mem x ∧ b.mem x := by
  cases a <;> cases b <;> simp [Interval.meet, Interval.mem]
  rename_i l1 h1 l2 h2
  by_cases h : max l1 l2 ≤ min h1 h2
  · simp only [h, ↓reduceIte]
    constructor
    · intro ⟨hlo, hhi⟩
      exact ⟨⟨Int.le_trans (Int.le_max_left l1 l2) hlo, Int.le_trans hhi (Int.min_le_left h1 h2)⟩,
             ⟨Int.le_trans (Int.le_max_right l1 l2) hlo, Int.le_trans hhi (Int.min_le_right h1 h2)⟩⟩
    · intro ⟨⟨h1l, h1h⟩, ⟨h2l, h2h⟩⟩
      exact ⟨Int.max_le.mpr ⟨h1l, h2l⟩, Int.le_min.mpr ⟨h1h, h2h⟩⟩
  · simp only [h, ↓reduceIte]
    constructor
    · exact False.elim
    · intro ⟨⟨h1l, h1h⟩, ⟨h2l, h2h⟩⟩
      exact h (Int.le_trans (Int.max_le.mpr ⟨h1l, h2l⟩) (Int.le_min.mpr ⟨h1h, h2h⟩))

theorem Interval.meet_safe_left {a b : Interval}
    (ha : a.isSafeI62 = true) : (a.meet b).isSafeI62 = true := by
  cases a <;> cases b <;> simp [Interval.meet, Interval.isSafeI62] at ha ⊢
  · rename_i l1 h1 l2 h2
    by_cases h : max l1 l2 ≤ min h1 h2
    · simp only [h, ↓reduceIte, inSafeI62RangeBool_iff] at ha ⊢
      exact ⟨Int.le_trans ha.1 (Int.le_max_left l1 l2), trivial,
             Int.le_trans (Int.min_le_left h1 h2) ha.2.2⟩
    · simp [h]
  · exact ha

/-- Singleton constant interval. -/
def constIv (c : Int) : Interval := .bounded c c

theorem constIv_sound (c : Int) : (constIv c).mem c := by
  simp [constIv, Interval.mem]

/-- Sound abstract negation. -/
def negIv : Interval → Interval
  | .bot => .bot
  | .top => .top
  | .bounded lo hi => .bounded (-hi) (-lo)

theorem negIv_sound {iv : Interval} {x : Int}
    (hm : iv.mem x) : (negIv iv).mem (-x) := by
  cases iv <;> simp [negIv, Interval.mem] at hm ⊢
  omega

/-- Sound abstract addition. -/
def addIv : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded l1 h1, .bounded l2 h2 => .bounded (l1 + l2) (h1 + h2)
  | _, _ => .top

theorem addIv_sound {a b : Interval} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (addIv a b).mem (x + y) := by
  cases a <;> cases b <;> simp [addIv, Interval.mem] at hx hy ⊢
  omega

/-- Sound abstract subtraction. -/
def subIv : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded l1 h1, .bounded l2 h2 => .bounded (l1 - h2) (h1 - l2)
  | _, _ => .top

theorem subIv_sound {a b : Interval} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (subIv a b).mem (x - y) := by
  cases a <;> cases b <;> simp [subIv, Interval.mem] at hx hy ⊢
  omega

/-- Helper: multiplying an inequality by a non-positive integer reverses the inequality. -/
theorem mul_le_mul_nonpos_left {a b c : Int} (hab : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have hnc : 0 ≤ -c := by omega
  have h := Int.mul_le_mul_of_nonneg_left hab hnc
  rw [Int.neg_mul, Int.neg_mul] at h
  omega

/-- Helper: multiplying on the right by a non-positive integer reverses the inequality. -/
theorem mul_le_mul_nonpos_right {a b c : Int} (hab : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  have hnc : 0 ≤ -c := by omega
  have h := Int.mul_le_mul_of_nonneg_right hab hnc
  rw [Int.mul_neg, Int.mul_neg] at h
  omega

/-- Helper: signed product of two bounded integers lies between the 4 corner products. -/
theorem mul_between_corners {l1 h1 l2 h2 x y : Int}
    (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y) (hy2 : y ≤ h2) :
    min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ x * y ∧
    x * y ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by
  have hlin_y : min (x * l2) (x * h2) ≤ x * y ∧ x * y ≤ max (x * l2) (x * h2) := by
    by_cases hxn : 0 ≤ x
    · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hxn),
             Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hxn) (Int.le_max_right _ _)⟩
    · have hxn' : x ≤ 0 := by omega
      exact ⟨Int.le_trans (Int.min_le_right _ _) (mul_le_mul_nonpos_left hy2 hxn'),
             Int.le_trans (mul_le_mul_nonpos_left hy1 hxn') (Int.le_max_left _ _)⟩
  have hlin_l2 : min (l1 * l2) (h1 * l2) ≤ x * l2 ∧ x * l2 ≤ max (l1 * l2) (h1 * l2) := by
    by_cases hl : 0 ≤ l2
    · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right hx1 hl),
             Int.le_trans (Int.mul_le_mul_of_nonneg_right hx2 hl) (Int.le_max_right _ _)⟩
    · have hl' : l2 ≤ 0 := by omega
      exact ⟨Int.le_trans (Int.min_le_right _ _) (mul_le_mul_nonpos_right hx2 hl'),
             Int.le_trans (mul_le_mul_nonpos_right hx1 hl') (Int.le_max_left _ _)⟩
  have hlin_h2 : min (l1 * h2) (h1 * h2) ≤ x * h2 ∧ x * h2 ≤ max (l1 * h2) (h1 * h2) := by
    by_cases hh : 0 ≤ h2
    · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right hx1 hh),
             Int.le_trans (Int.mul_le_mul_of_nonneg_right hx2 hh) (Int.le_max_right _ _)⟩
    · have hh' : h2 ≤ 0 := by omega
      exact ⟨Int.le_trans (Int.min_le_right _ _) (mul_le_mul_nonpos_right hx2 hh'),
             Int.le_trans (mul_le_mul_nonpos_right hx1 hh') (Int.le_max_left _ _)⟩
  have hlo_l2 : min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ min (l1 * l2) (h1 * l2) :=
    Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _),
                    Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)⟩
  have hlo_h2 : min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ min (l1 * h2) (h1 * h2) :=
    Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _),
                    Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)⟩
  have hhi_l2 : max (l1 * l2) (h1 * l2) ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) :=
    Int.max_le.mpr ⟨Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _),
                    Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)⟩
  have hhi_h2 : max (l1 * h2) (h1 * h2) ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) :=
    Int.max_le.mpr ⟨Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _),
                    Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)⟩
  exact ⟨Int.le_trans (Int.le_min.mpr ⟨Int.le_trans hlo_l2 hlin_l2.1, Int.le_trans hlo_h2 hlin_h2.1⟩) hlin_y.1,
         Int.le_trans hlin_y.2 (Int.max_le.mpr ⟨Int.le_trans hlin_l2.2 hhi_l2, Int.le_trans hlin_h2.2 hhi_h2⟩)⟩

/-- Sound abstract multiplication (exact 4-corner hull matching `eval_guarded_op` in `ir_opt_int_range_guards.zed`). -/
def mulIv : Interval → Interval → Interval
  | .bot, _ => .bot
  | _, .bot => .bot
  | .bounded l1 h1, .bounded l2 h2 =>
    let p0 := l1 * l2
    let p1 := l1 * h2
    let p2 := h1 * l2
    let p3 := h1 * h2
    .bounded (min (min p0 p1) (min p2 p3)) (max (max p0 p1) (max p2 p3))
  | _, _ => .top

theorem mulIv_sound {a b : Interval} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (mulIv a b).mem (x * y) := by
  cases a with
  | bot => exact False.elim hx
  | top => cases b with
    | bot => exact False.elim hy
    | top => trivial
    | bounded _ _ => trivial
  | bounded l1 h1 =>
    cases b with
    | bot => exact False.elim hy
    | top => trivial
    | bounded l2 h2 =>
      exact mul_between_corners hx.1 hx.2 hy.1 hy.2

theorem addIv_safeI62 {a b : Interval} {x y : Int}
    (hs : (addIv a b).isSafeI62 = true) (hx : a.mem x) (hy : b.mem y) :
    inSafeI62 (x + y) :=
  Interval.mem_safeI62 hs (addIv_sound hx hy)

theorem subIv_safeI62 {a b : Interval} {x y : Int}
    (hs : (subIv a b).isSafeI62 = true) (hx : a.mem x) (hy : b.mem y) :
    inSafeI62 (x - y) :=
  Interval.mem_safeI62 hs (subIv_sound hx hy)

theorem mulIv_safeI62 {a b : Interval} {x y : Int}
    (hs : (mulIv a b).isSafeI62 = true) (hx : a.mem x) (hy : b.mem y) :
    inSafeI62 (x * y) :=
  Interval.mem_safeI62 hs (mulIv_sound hx hy)

/-- Guard kinds matching `GK = { #u_b -> 1, #s_lo -> 2, #s_hi -> 3 }` in `ir_opt_int_range_guards.zed`. -/
inductive GuardKind where
  | uBelow (bnd : Int) : GuardKind
  | sLo (bnd : Int) : GuardKind
  | sHi (bnd : Int) : GuardKind
  deriving DecidableEq, Repr

/-- Concrete semantics of a dominating branch guard holding on value `x`. -/
def GuardKind.holds (x : Int) : GuardKind → Prop
  | .uBelow bnd => 0 ≤ x ∧ x ≤ bnd
  | .sLo bnd => bnd ≤ x
  | .sHi bnd => x ≤ bnd

/-- Interval narrowing by a single guard (matching `query_guard` in `ir_opt_int_range_guards.zed`). -/
def narrowByGuard (iv : Interval) (g : GuardKind) : Interval :=
  match g with
  | .uBelow bnd => iv.meet (.bounded 0 bnd)
  | .sLo bnd =>
    match iv with
    | .bot => .bot
    | .top => .bounded bnd BI_SAFE_MAX
    | .bounded lo hi =>
      let nlo := max lo bnd
      if nlo ≤ hi then .bounded nlo hi else .bot
  | .sHi bnd =>
    match iv with
    | .bot => .bot
    | .top => .bounded BI_SAFE_MIN bnd
    | .bounded lo hi =>
      let nhi := min hi bnd
      if lo ≤ nhi then .bounded lo nhi else .bot

/-- Soundness of single-guard narrowing (when `x` is already in `i62` if `iv = top`). -/
theorem narrowByGuard_sound {iv : Interval} {g : GuardKind} {x : Int}
    (hm : iv.mem x) (hg : g.holds x) (hs : iv = .top → inSafeI62 x) :
    (narrowByGuard iv g).mem x := by
  cases g with
  | uBelow bnd =>
    rw [narrowByGuard, Interval.mem_meet_iff]
    exact ⟨hm, hg⟩
  | sLo bnd =>
    cases iv with
    | bot => exact False.elim hm
    | top =>
      have hi := hs rfl
      simp [narrowByGuard, Interval.mem, GuardKind.holds] at hg hi ⊢
      exact ⟨hg, hi.2⟩
    | bounded lo hi =>
      simp [narrowByGuard, Interval.mem, GuardKind.holds] at hm hg ⊢
      have hle : max lo bnd ≤ hi := by omega
      simp only [hle, ↓reduceIte]
      omega
  | sHi bnd =>
    cases iv with
    | bot => exact False.elim hm
    | top =>
      have hi := hs rfl
      simp [narrowByGuard, Interval.mem, GuardKind.holds] at hg hi ⊢
      exact ⟨hi.1, hg⟩
    | bounded lo hi =>
      simp [narrowByGuard, Interval.mem, GuardKind.holds] at hm hg ⊢
      have hle : lo ≤ min hi bnd := by omega
      simp only [hle, ↓reduceIte]
      omega

/-- Apply a list of dominating guards sequentially. -/
def applyGuards (iv : Interval) : List GuardKind → Interval
  | [] => iv
  | g :: gs => applyGuards (narrowByGuard iv g) gs

/-- Soundness of applying a list of guards all holding on `x`. -/
theorem applyGuards_sound (gs : List GuardKind) {iv : Interval} {x : Int}
    (hm : iv.mem x) (hgs : ∀ g ∈ gs, g.holds x) (hs : inSafeI62 x) :
    (applyGuards iv gs).mem x := by
  induction gs generalizing iv with
  | nil => exact hm
  | cons g rest ih =>
    simp only [applyGuards]
    apply ih
    · exact narrowByGuard_sound hm (hgs g (List.Mem.head _)) (fun _ => hs)
    · intro g' hg'
      exact hgs g' (List.Mem.tail _ hg')

/-- Signed comparison ops folded by `eval_static_scmp` in `ir_opt_int_range_guards.zed`. -/
inductive StaticCmpOp where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Concrete boolean semantics of signed comparison. -/
def evalCmpConcrete (op : StaticCmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)

/-- Static interval comparison folder (`eval_static_scmp` in `ir_opt_int_range_guards.zed`). -/
def evalStaticScmp (op : StaticCmpOp) (la ha lb hb : Int) : Option Bool :=
  match op with
  | .ge => if la ≥ hb then some true else if ha < lb then some false else none
  | .gt => if la > hb then some true else if ha ≤ lb then some false else none
  | .lt => if ha < lb then some true else if la ≥ hb then some false else none
  | .le => if ha ≤ lb then some true else if la > hb then some false else none

/-- Soundness of `evalStaticScmp`: whenever it folds to `some r`, concrete comparison equals `r`. -/
theorem evalStaticScmp_sound (op : StaticCmpOp) {la ha lb hb a b : Int} {r : Bool}
    (haM : la ≤ a ∧ a ≤ ha) (hbM : lb ≤ b ∧ b ≤ hb)
    (heq : evalStaticScmp op la ha lb hb = some r) :
    evalCmpConcrete op a b = r := by
  cases op <;> simp only [evalStaticScmp, evalCmpConcrete] at heq ⊢
  · split at heq
    · cases heq; simp; omega
    · split at heq
      · cases heq; simp [decide_eq_false_iff_not]; omega
      · cases heq
  · split at heq
    · cases heq; simp; omega
    · split at heq
      · cases heq; simp [decide_eq_false_iff_not]; omega
      · cases heq
  · split at heq
    · cases heq; simp; omega
    · split at heq
      · cases heq; simp [decide_eq_false_iff_not]; omega
      · cases heq
  · split at heq
    · cases heq; simp; omega
    · split at heq
      · cases heq; simp [decide_eq_false_iff_not]; omega
      · cases heq

/-- Counted loop induction variable specification (`i` starting at `init`, stepping by `step > 0` while `i < limit`). -/
structure CountedLoopSpec where
  init : Int
  step : Int
  limit : Int
  hstep : 0 < step
  hinit_nonneg : 0 ≤ init

/-- Value of primary IV after `k` iterations. -/
def CountedLoopSpec.ivAt (spec : CountedLoopSpec) (k : Nat) : Int :=
  spec.init + (k : Int) * spec.step

/-- Counted-loop body invariant: whenever the loop header guard `ivAt k < limit` holds,
    `init ≤ ivAt k < limit` and `0 ≤ ivAt k`. -/
theorem countedLoop_body_bounds (spec : CountedLoopSpec) (k : Nat)
    (hguard : spec.ivAt k < spec.limit) :
    spec.init ≤ spec.ivAt k ∧ spec.ivAt k < spec.limit ∧ 0 ≤ spec.ivAt k := by
  have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hmul : 0 ≤ (k : Int) * spec.step := Int.mul_nonneg hk (Int.le_of_lt spec.hstep)
  have h1 : spec.init ≤ spec.ivAt k := by
    unfold CountedLoopSpec.ivAt; omega
  have h2 : 0 ≤ spec.ivAt k := Int.le_trans spec.hinit_nonneg h1
  exact ⟨h1, hguard, h2⟩

/-- Co-IV step bound matching `refine_co_ivs` in `ir_opt_int_range_loops.zed`:
    if `q` starts in `[ql, qh]` and each iteration adds `δ ∈ [sl, sh]`, then after `k` steps
    `q_k ∈ [ql + k * sl, qh + k * sh]` (and for `k ≤ trips` with `sl ≤ 0 ≤ sh`, stays in
    `[ql + trips * sl, qh + trips * sh]`). -/
def coIvStep (q0 : Int) (deltas : List Int) : Int :=
  deltas.foldl (· + ·) q0

theorem coIvStep_bounds (deltas : List Int) (q0 ql qh sl sh : Int)
    (hq : ql ≤ q0 ∧ q0 ≤ qh)
    (hd : ∀ d ∈ deltas, sl ≤ d ∧ d ≤ sh) :
    ql + (deltas.length : Int) * sl ≤ coIvStep q0 deltas ∧
    coIvStep q0 deltas ≤ qh + (deltas.length : Int) * sh := by
  induction deltas generalizing q0 ql qh with
  | nil =>
    simp [coIvStep]
    exact hq
  | cons d ds ih =>
    simp only [coIvStep, List.foldl_cons, List.length_cons]
    have hd0 := hd d (List.Mem.head _)
    have hrest : ∀ d' ∈ ds, sl ≤ d' ∧ d' ≤ sh := fun d' h' => hd d' (List.Mem.tail _ h')
    have hnext := ih (q0 + d) (ql + sl) (qh + sh) ⟨by omega, by omega⟩ hrest
    unfold coIvStep at hnext
    have hlen : ((ds.length + 1 : Nat) : Int) = (ds.length : Int) + 1 := by omega
    rw [hlen]
    have hmul1 : ((ds.length : Int) + 1) * sl = (ds.length : Int) * sl + sl := by
      rw [Int.add_mul, Int.one_mul]
    have hmul2 : ((ds.length : Int) + 1) * sh = (ds.length : Int) * sh + sh := by
      rw [Int.add_mul, Int.one_mul]
    omega

/-- Non-negative accumulator invariant matching `phi_is_nonneg_acc` in `ir_opt_int_range_guards.zed`:
    starting from `acc0 ≥ 0`, repeated `acc' = acc * m + addend` with `m ≥ 0` and `addend ≥ 0`
    preserves `acc ≥ 0`. -/
def nonnegAccRun (acc0 : Int) (steps : List (Int × Int)) : Int :=
  steps.foldl (fun a p => a * p.1 + p.2) acc0

theorem nonnegAccRun_nonneg (steps : List (Int × Int)) (acc0 : Int)
    (h0 : 0 ≤ acc0) (hsteps : ∀ p ∈ steps, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    0 ≤ nonnegAccRun acc0 steps := by
  induction steps generalizing acc0 with
  | nil => exact h0
  | cons p ps ih =>
    simp only [nonnegAccRun, List.foldl_cons]
    have hp := hsteps p (List.Mem.head _)
    have hmul : 0 ≤ acc0 * p.1 := Int.mul_nonneg h0 hp.1
    exact ih (acc0 * p.1 + p.2) (by omega) (fun q hq => hsteps q (List.Mem.tail _ hq))

/-- 2D row-major affine index `r * cols + c`. -/
def rowMajorIdx (r cols c : Int) : Int := r * cols + c

/-- 2D row-major bounds elision theorem: `0 ≤ r < rows ∧ 0 ≤ c < cols → 0 ≤ r * cols + c < rows * cols`. -/
theorem rowMajorIdx_in_bounds {r c rows cols : Int}
    (hr0 : 0 ≤ r) (hr1 : r < rows) (hc0 : 0 ≤ c) (hc1 : c < cols) :
    0 ≤ rowMajorIdx r cols c ∧ rowMajorIdx r cols c < rows * cols := by
  unfold rowMajorIdx
  have hcols0 : 0 ≤ cols := by omega
  have h1 : 0 ≤ r * cols := Int.mul_nonneg hr0 hcols0
  have h2 : (r + 1) * cols ≤ rows * cols := Int.mul_le_mul_of_nonneg_right (by omega) hcols0
  have h3 : (r + 1) * cols = r * cols + cols := by rw [Int.add_mul, Int.one_mul]
  omega

/-- 2D row-major index fits in `i62` whenever `rows * cols ≤ BI_SAFE_MAX`. -/
theorem rowMajorIdx_safeI62 {r c rows cols : Int}
    (hr0 : 0 ≤ r) (hr1 : r < rows) (hc0 : 0 ≤ c) (hc1 : c < cols)
    (hprod : rows * cols ≤ BI_SAFE_MAX) :
    inSafeI62 (rowMajorIdx r cols c) := by
  have hb := rowMajorIdx_in_bounds hr0 hr1 hc0 hc1
  unfold inSafeI62 BI_SAFE_MIN BI_SAFE_MAX at *
  omega


/-! ============================================================================
    Part 2: Perceus Reference-Counted Heap, SmallInt/BigInt Runtime Tagging &
            `IR_INT_RC_GUARD` (`s1_int_dup`/`s1_int_drop`) Elision Safety
    ============================================================================ -/

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- Runtime tagged value: unboxed SmallInt (`i62`), heap-allocated BigInt, or general heap object. -/
inductive RtVal where
  | smallInt (n : Int) : RtVal
  | bigInt (addr : Addr) (n : Int) : RtVal
  | heapObj (addr : Addr) (tag : Nat) : RtVal
  deriving DecidableEq, Repr

/-- Extract integer payload when the value is an integer. -/
def RtVal.intVal : RtVal → Option Int
  | .smallInt n => some n
  | .bigInt _ n => some n
  | .heapObj _ _ => none

/-- Predicate: value is an unboxed SmallInt (`i62`). -/
def RtVal.isSmallInt : RtVal → Bool
  | .smallInt _ => true
  | _ => false

/-- Predicate: value owns a heap reference at address `a`. -/
def RtVal.heapAddr : RtVal → Option Addr
  | .smallInt _ => none
  | .bigInt a _ => some a
  | .heapObj a _ => some a

/-- Well-formedness of runtime integer representation:
    every `.smallInt n` satisfies `inSafeI62 n`, and every `.bigInt _ n` lies outside `i62`
    (canonical ZedC SmallInt/BigInt representation invariant). -/
def RtVal.wf : RtVal → Prop
  | .smallInt n => inSafeI62 n
  | .bigInt _ n => ¬ inSafeI62 n
  | .heapObj _ _ => True

/-- Canonical corollary: a well-formed integer value whose numeric payload satisfies `inSafeI62`
    MUST be an unboxed `.smallInt` (never a heap-allocated `.bigInt`). -/
theorem RtVal.wf_safeI62_is_smallInt {v : RtVal} {n : Int}
    (hwf : v.wf) (hval : v.intVal = some n) (hsafe : inSafeI62 n) :
    v = .smallInt n := by
  cases v with
  | smallInt m =>
    simp [RtVal.intVal] at hval
    subst hval
    rfl
  | bigInt a m =>
    simp [RtVal.intVal] at hval
    subst hval
    exact False.elim (hwf hsafe)
  | heapObj a t =>
    simp [RtVal.intVal] at hval

/-- Perceus reference-count heap mapping `Addr → Nat` (`0` means freed / unallocated). -/
abbrev RcHeap := Addr → Nat

/-- Empty Perceus RC heap (all addresses unallocated / refcount 0). -/
def rcHeapEmpty : RcHeap := fun _ => 0

/-- Read refcount of address `a`. -/
def rcGet (h : RcHeap) (a : Addr) : Nat := h a

/-- Update refcount of address `a`. -/
def rcSet (h : RcHeap) (a : Addr) (c : Nat) : RcHeap :=
  fun x => if x == a then c else h x

/-- Increment refcount of address `a`. -/
def rcInc (h : RcHeap) (a : Addr) : RcHeap :=
  rcSet h a (h a + 1)

/-- Decrement refcount of address `a` (saturating at 0). -/
def rcDec (h : RcHeap) (a : Addr) : RcHeap :=
  rcSet h a (h a - 1)

/-- Total reference count summed over addresses `[0, bound)`. -/
def rcTotal (h : RcHeap) : Nat → Nat
  | 0 => 0
  | n + 1 => rcTotal h n + h n

theorem rcGet_set_same (h : RcHeap) (a : Addr) (c : Nat) :
    rcGet (rcSet h a c) a = c := by
  simp [rcGet, rcSet]

theorem rcGet_set_other (h : RcHeap) (a b : Addr) (c : Nat) (hne : b ≠ a) :
    rcGet (rcSet h a c) b = rcGet h b := by
  simp [rcGet, rcSet, hne]

theorem rcInc_rcDec_cancel (h : RcHeap) (a : Addr) :
    rcDec (rcInc h a) a = h := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    simp [rcDec, rcInc, rcSet]
  · simp [rcDec, rcInc, rcSet, hxa]

theorem rcDec_rcInc_cancel (h : RcHeap) (a : Addr) (hpos : 0 < h a) :
    rcInc (rcDec h a) a = h := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    simp [rcDec, rcInc, rcSet]
    omega
  · simp [rcDec, rcInc, rcSet, hxa]

theorem rcTotal_set_lt (h : RcHeap) (a c : Nat) :
    ∀ bound, a < bound → rcTotal (rcSet h a c) bound + h a = rcTotal h bound + c := by
  intro bound
  induction bound with
  | zero => intro hlt; omega
  | succ n ih =>
    intro hlt
    simp only [rcTotal]
    by_cases hna : n = a
    · subst hna
      have hsame : ∀ k, k ≤ n → rcTotal (rcSet h n c) k = rcTotal h k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [rcTotal]
          have hmn : m ≠ n := by omega
          simp [rcSet, hmn, ihm (by omega)]
      rw [hsame n (Nat.le_refl n)]
      simp [rcSet]
      omega
    · have ha : a < n := by omega
      have hih := ih ha
      have hne : n ≠ a := hna
      simp [rcSet, hne]
      omega

theorem rcTotal_inc (h : RcHeap) (a bound : Nat) (hlt : a < bound) :
    rcTotal (rcInc h a) bound = rcTotal h bound + 1 := by
  have ht := rcTotal_set_lt h a (h a + 1) bound hlt
  unfold rcInc
  omega

theorem rcTotal_dec (h : RcHeap) (a bound : Nat) (hlt : a < bound) (hpos : 0 < h a) :
    rcTotal (rcDec h a) bound + 1 = rcTotal h bound := by
  have ht := rcTotal_set_lt h a (h a - 1) bound hlt
  unfold rcDec
  omega

/-- Runtime `s1_int_dup` / general Perceus `rc_dup` operation on a tagged `RtVal`. -/
def rcDupVal (h : RcHeap) : RtVal → RcHeap
  | .smallInt _ => h
  | .bigInt a _ => rcInc h a
  | .heapObj a _ => rcInc h a

/-- Runtime `s1_int_drop` / general Perceus `rc_drop` operation on a tagged `RtVal`. -/
def rcDropVal (h : RcHeap) : RtVal → RcHeap
  | .smallInt _ => h
  | .bigInt a _ => rcDec h a
  | .heapObj a _ => rcDec h a

theorem rcDupVal_smallInt_noop (h : RcHeap) (n : Int) :
    rcDupVal h (.smallInt n) = h := rfl

theorem rcDropVal_smallInt_noop (h : RcHeap) (n : Int) :
    rcDropVal h (.smallInt n) = h := rfl

theorem rcDup_rcDrop_cancel_val (h : RcHeap) (v : RtVal) :
    rcDropVal (rcDupVal h v) v = h := by
  cases v with
  | smallInt _ => rfl
  | bigInt a _ => exact rcInc_rcDec_cancel h a
  | heapObj a _ => exact rcInc_rcDec_cancel h a

/-- Main RC-Guard Elision Soundness Theorem (`IR_INT_RC_GUARD` stripping in `narrow_block_ops`):
    if a well-formed integer value `v` lies in a proved `i62`-safe interval `iv`,
    then both `s1_int_dup(v)` and `s1_int_drop(v)` are exact no-ops on `RcHeap`,
    so stripping them preserves both exact heap state and total refcount! -/
theorem elide_int_rc_guard_sound {h : RcHeap} {iv : Interval} {v : RtVal} {n : Int}
    (hwf : v.wf) (hval : v.intVal = some n) (hmem : iv.mem n) (hsafe : iv.isSafeI62 = true) :
    rcDupVal h v = h ∧ rcDropVal h v = h := by
  have h62 : inSafeI62 n := Interval.mem_safeI62 hsafe hmem
  have hsm : v = .smallInt n := RtVal.wf_safeI62_is_smallInt hwf hval h62
  subst hsm
  exact ⟨rfl, rfl⟩

/-- Perceus RC-guard stripping also preserves `rcTotal` identically over any bound. -/
theorem elide_int_rc_guard_preserves_rcTotal {h : RcHeap} {iv : Interval} {v : RtVal} {n : Int}
    (bound : Nat) (hwf : v.wf) (hval : v.intVal = some n)
    (hmem : iv.mem n) (hsafe : iv.isSafeI62 = true) :
    rcTotal (rcDupVal h v) bound = rcTotal h bound ∧
    rcTotal (rcDropVal h v) bound = rcTotal h bound := by
  have ⟨h1, h2⟩ := elide_int_rc_guard_sound (h := h) hwf hval hmem hsafe
  rw [h1, h2]
  exact ⟨rfl, rfl⟩



/-! ============================================================================
    Part 3: Switch Jump-Table (Unsigned Range-Guard) & Balanced Binary-Dispatch
            Decision-Tree Lowering Soundness
    ============================================================================ -/

/-- A single integer equality switch arm `(key, target_block)`. -/
structure SwitchCase where
  key : Int
  target : Nat
  deriving DecidableEq, Repr

/-- Linear equality dispatch chain semantics (mirrors the unoptimized `IR[#cmp]` + `IR[#br_if]` chain
    walked by `walk_chain` in `x64_switch_opt.zed`). -/
def evalLinearSwitch : List SwitchCase → Nat → Int → Nat
  | [], defTgt, _ => defTgt
  | c :: cs, defTgt, x => if x == c.key then c.target else evalLinearSwitch cs defTgt x

/-- Pairwise distinct switch case keys (enforced by `!wk.dup` via `sk.contains(mi.key)` in `walk_chain`). -/
def KeysDistinct : List SwitchCase → Prop
  | [] => True
  | c :: cs => (∀ c' ∈ cs, c'.key ≠ c.key) ∧ KeysDistinct cs

/-- Strictly ascending switch case keys (output of `sort_cases` on distinct-key chains). -/
def KeysStrictlySorted : List SwitchCase → Prop
  | [] => True
  | c :: cs => (∀ c' ∈ cs, c.key < c'.key) ∧ KeysStrictlySorted cs

theorem KeysStrictlySorted.toDistinct {cs : List SwitchCase}
    (hs : KeysStrictlySorted cs) : KeysDistinct cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    rcases hs with ⟨hlt, hrest⟩
    refine ⟨?_, ih hrest⟩
    intro c' hc' heq
    have := hlt c' hc'
    omega

theorem evalLinearSwitch_append (cs1 cs2 : List SwitchCase) (defTgt : Nat) (x : Int) :
    evalLinearSwitch (cs1 ++ cs2) defTgt x =
      evalLinearSwitch cs1 (evalLinearSwitch cs2 defTgt x) x := by
  induction cs1 with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, evalLinearSwitch]
    split
    · rfl
    · exact ih

theorem evalLinearSwitch_not_mem {cs : List SwitchCase} {defTgt : Nat} {x : Int}
    (hnone : ∀ c ∈ cs, c.key ≠ x) :
    evalLinearSwitch cs defTgt x = defTgt := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalLinearSwitch]
    have hne : x ≠ c.key := fun h => hnone c (List.Mem.head _) h.symm
    have hbeq : (x == c.key) = false := beq_false_of_ne hne
    rw [hbeq]
    exact ih (fun c' hc' => hnone c' (List.Mem.tail _ hc'))

theorem evalLinearSwitch_eq_of_mem_distinct {cs : List SwitchCase} {defTgt : Nat}
    {c : SwitchCase} (hdist : KeysDistinct cs) (hmem : c ∈ cs) :
    evalLinearSwitch cs defTgt c.key = c.target := by
  induction cs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hdist with ⟨hne, htl⟩
    simp only [evalLinearSwitch]
    cases hmem with
    | head =>
      simp
    | tail _ hmem_tl =>
      have hk : c.key ≠ hd.key := hne c hmem_tl
      have hbeq : (c.key == hd.key) = false := beq_false_of_ne hk
      rw [hbeq]
      exact ih htl hmem_tl

/-- Sorting distinct-key switch arms (`sort_cases` in `x64_switch_opt.zed`) preserves
    linear dispatch semantics for every scrutinee `x : Int`. -/
theorem evalLinearSwitch_perm_distinct {cs1 cs2 : List SwitchCase} {defTgt : Nat}
    (hd1 : KeysDistinct cs1) (hd2 : KeysDistinct cs2)
    (hequiv : ∀ c, c ∈ cs1 ↔ c ∈ cs2) (x : Int) :
    evalLinearSwitch cs1 defTgt x = evalLinearSwitch cs2 defTgt x := by
  by_cases hex : ∃ c ∈ cs1, c.key = x
  · rcases hex with ⟨c, hmem1, hkx⟩
    have hmem2 : c ∈ cs2 := (hequiv c).mp hmem1
    rw [← hkx]
    rw [evalLinearSwitch_eq_of_mem_distinct hd1 hmem1]
    rw [evalLinearSwitch_eq_of_mem_distinct hd2 hmem2]
  · have hnone1 : ∀ c ∈ cs1, c.key ≠ x := fun c hm hk => hex ⟨c, hm, hk⟩
    have hnone2 : ∀ c ∈ cs2, c.key ≠ x := fun c hm hk => hex ⟨c, (hequiv c).mpr hm, hk⟩
    rw [evalLinearSwitch_not_mem hnone1, evalLinearSwitch_not_mem hnone2]

/-- Construct contiguous switch cases `[lo, lo+1, ..., lo+targets.length-1]`. -/
def mkContigCases (lo : Int) : List Nat → List SwitchCase
  | [] => []
  | t :: ts => { key := lo, target := t } :: mkContigCases (lo + 1) ts

theorem mkContigCases_length (lo : Int) (ts : List Nat) :
    (mkContigCases lo ts).length = ts.length := by
  induction ts generalizing lo with
  | nil => rfl
  | cons _ rest ih => simp [mkContigCases, ih]

theorem mkContigCases_mem_bounds {lo : Int} {ts : List Nat} {c : SwitchCase}
    (hm : c ∈ mkContigCases lo ts) :
    lo ≤ c.key ∧ c.key < lo + (ts.length : Int) := by
  induction ts generalizing lo with
  | nil => cases hm
  | cons t rest ih =>
    simp only [mkContigCases, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · simp only [List.length_cons]
      omega
    · have hb := ih hrest
      simp only [List.length_cons]
      omega

theorem mkContigCases_strictlySorted (lo : Int) (ts : List Nat) :
    KeysStrictlySorted (mkContigCases lo ts) := by
  induction ts generalizing lo with
  | nil => trivial
  | cons t rest ih =>
    refine ⟨?_, ih (lo + 1)⟩
    intro c' hc'
    have hb := mkContigCases_mem_bounds hc'
    simp only
    omega

/-- Dense jump-table descriptor (matching `dsub`, `dlo`, and `CC[#b]` unsigned range guard
    in `sw_build_chain_nodes`). -/
structure DenseJumpTable where
  lo : Int
  targets : List Nat
  defaultTarget : Nat
  deriving DecidableEq, Repr

/-- Denotational semantics of dense jump-table lookup with unsigned range guard `0 ≤ x - lo < len`. -/
def evalDenseJumpTable (dt : DenseJumpTable) (x : Int) : Nat :=
  let diff := x - dt.lo
  if 0 ≤ diff ∧ diff < (dt.targets.length : Int) then
    dt.targets.getD diff.toNat dt.defaultTarget
  else
    dt.defaultTarget

/-- Exact unsigned range-guard equivalence: `0 ≤ x - lo ∧ x - lo < len ↔ lo ≤ x ∧ x < lo + len`. -/
theorem dense_range_guard_iff (lo x : Int) (len : Nat) :
    (0 ≤ x - lo ∧ x - lo < (len : Int)) ↔ (lo ≤ x ∧ x < lo + (len : Int)) := by
  omega

/-- Main Dense Jump-Table Soundness Theorem:
    for ANY contiguous target list `targets` starting at `lo` and ANY scrutinee `x : Int`,
    `evalDenseJumpTable` produces the exact same target as the unoptimized linear switch chain. -/
theorem evalDenseJumpTable_eq_linear (lo : Int) (targets : List Nat) (defTgt : Nat) (x : Int) :
    evalDenseJumpTable { lo := lo, targets := targets, defaultTarget := defTgt } x =
      evalLinearSwitch (mkContigCases lo targets) defTgt x := by
  induction targets generalizing lo with
  | nil =>
    simp [evalDenseJumpTable, mkContigCases, evalLinearSwitch]
  | cons t rest ih =>
    simp only [evalDenseJumpTable, mkContigCases, evalLinearSwitch, List.length_cons]
    by_cases hEq : x = lo
    · subst hEq
      simp
    · have hbeq : (x == lo) = false := beq_false_of_ne hEq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih (lo + 1)
      simp only [evalDenseJumpTable] at hih
      rw [← hih]
      by_cases hIn : 0 ≤ x - lo ∧ x - lo < ((rest.length + 1 : Nat) : Int)
      · have hIn2 : 0 ≤ x - (lo + 1) ∧ x - (lo + 1) < (rest.length : Int) := by omega
        have hpos : 0 < x - lo := by omega
        have htoNat : (x - lo).toNat = (x - (lo + 1)).toNat + 1 := by omega
        simp only [hIn, hIn2, and_self, ↓reduceIte, htoNat, List.getD_cons_succ]
      · have hOut2 : ¬(0 ≤ x - (lo + 1) ∧ x - (lo + 1) < (rest.length : Int)) := by omega
        simp only [hIn, hOut2, ↓reduceIte]

/-- All-same-target single-guard collapse soundness (`all_same_tgt` fast path in `sw_build_chain_nodes`). -/
theorem allSameTarget_dense_collapse (lo : Int) (targets : List Nat) (tgt0 defTgt : Nat)
    (hsame : ∀ t ∈ targets, t = tgt0) (x : Int) :
    evalDenseJumpTable { lo := lo, targets := targets, defaultTarget := defTgt } x =
      if 0 ≤ x - lo ∧ x - lo < (targets.length : Int) then tgt0 else defTgt := by
  simp only [evalDenseJumpTable]
  split
  · rename_i hIn
    have hlt : (x - lo).toNat < targets.length := by omega
    have hget : targets.getD (x - lo).toNat defTgt = targets[(x - lo).toNat]'hlt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hget]
    exact hsame _ (List.getElem_mem hlt)
  · rfl

/-- Balanced binary-dispatch decision tree (mirrors `SwTreeNode` in `x64_switch_tail_helpers.zed`). -/
inductive SwTree where
  | leaf (target : Nat) : SwTree
  | cmpEq (key : Int) (tHit tMiss : SwTree) : SwTree
  | cmpLt (key : Int) (tLo tHi : SwTree) : SwTree
  | cmpLe (key : Int) (tLo tHi : SwTree) : SwTree
  | rangeGuard (lo : Int) (len : Nat) (tIn tOut : SwTree) : SwTree
  deriving DecidableEq, Repr

/-- Denotational evaluation of a switch decision tree on scrutinee `x : Int`. -/
def evalSwTree : SwTree → Int → Nat
  | .leaf tgt, _ => tgt
  | .cmpEq k tHit tMiss, x => if x == k then evalSwTree tHit x else evalSwTree tMiss x
  | .cmpLt k tLo tHi, x => if x < k then evalSwTree tLo x else evalSwTree tHi x
  | .cmpLe k tLo tHi, x => if x ≤ k then evalSwTree tLo x else evalSwTree tHi x
  | .rangeGuard lo len tIn tOut, x =>
    if 0 ≤ x - lo ∧ x - lo < (len : Int) then evalSwTree tIn x else evalSwTree tOut x

/-- Maximum comparison depth (height) of a decision tree. -/
def SwTree.depth : SwTree → Nat
  | .leaf _ => 0
  | .cmpEq _ a b => 1 + max a.depth b.depth
  | .cmpLt _ a b => 1 + max a.depth b.depth
  | .cmpLe _ a b => 1 + max a.depth b.depth
  | .rangeGuard _ _ a b => 1 + max a.depth b.depth

/-- Balanced sparse binary-search tree builder (mirrors `build_sparse_tree` in
    `x64_switch_tail_helpers.zed`, splitting strictly sorted `cases` at `mid = len / 2`). -/
def buildSparseTree (cases : List SwitchCase) (defTgt : Nat) : SwTree :=
  match cases with
  | [] => .leaf defTgt
  | [c] => .cmpEq c.key (.leaf c.target) (.leaf defTgt)
  | c0 :: c1 :: rest =>
    let n := (c0 :: c1 :: rest).length
    let mid := n / 2
    let left := (c0 :: c1 :: rest).take mid
    let right := (c0 :: c1 :: rest).drop mid
    match right with
    | [] => .leaf defTgt
    | pivot :: _ =>
      .cmpLt pivot.key (buildSparseTree left defTgt) (buildSparseTree right defTgt)
termination_by cases.length
decreasing_by
  · simp only [List.length_take, List.length_cons]
    omega
  · simp only [List.length_drop, List.length_cons]
    omega

/-- Helper: splitting a strictly sorted list at `mid` yields strictly sorted left and right halves,
    with every left key strictly less than the right pivot and every right key `≥` the right pivot. -/
theorem strictlySorted_take_drop {cs : List SwitchCase} (hs : KeysStrictlySorted cs) (mid : Nat) :
    KeysStrictlySorted (cs.take mid) ∧
    KeysStrictlySorted (cs.drop mid) ∧
    (∀ p r, cs.drop mid = p :: r →
      (∀ c ∈ cs.take mid, c.key < p.key) ∧
      (∀ c ∈ cs.drop mid, p.key ≤ c.key)) := by
  induction cs generalizing mid with
  | nil =>
    simp [KeysStrictlySorted]
  | cons hd tl ih =>
    rcases hs with ⟨hlt_hd, hs_tl⟩
    cases mid with
    | zero =>
      refine ⟨trivial, ⟨hlt_hd, hs_tl⟩, ?_⟩
      intro p r hdrop
      simp only [List.drop_zero] at hdrop
      cases hdrop
      refine ⟨fun _ hm => by simp at hm, ?_⟩
      intro c hc
      simp only [List.drop_zero, List.mem_cons] at hc
      rcases hc with rfl | hc_tl
      · exact Int.le_refl _
      · exact Int.le_of_lt (hlt_hd c hc_tl)
    | succ m =>
      have ⟨hL, hR, hP⟩ := ih hs_tl m
      refine ⟨⟨?_, hL⟩, hR, ?_⟩
      · intro c hc
        exact hlt_hd c (List.mem_of_mem_take hc)
      · intro p r hdrop
        simp only [List.drop_succ_cons] at hdrop
        have ⟨hLt, hGe⟩ := hP p r hdrop
        refine ⟨?_, ?_⟩
        · intro c hc
          simp only [List.take_succ_cons, List.mem_cons] at hc
          rcases hc with rfl | hc_take
          · have hp_mem : p ∈ tl.drop m := by rw [hdrop]; exact List.Mem.head _
            exact hlt_hd p (List.mem_of_mem_drop hp_mem)
          · exact hLt c hc_take
        · intro c hc
          simp only [List.drop_succ_cons] at hc
          exact hGe c hc

/-- Main Sparse Binary-Dispatch Soundness Theorem:
    for ANY strictly sorted switch case list `cases` and ANY scrutinee `x : Int`,
    the balanced binary-search tree `buildSparseTree cases defTgt` computes the exact
    same dispatch target as `evalLinearSwitch cases defTgt x`. -/
theorem evalSwTree_buildSparseTree_eq_linear (cases : List SwitchCase) (defTgt : Nat)
    (hs : KeysStrictlySorted cases) (x : Int) :
    evalSwTree (buildSparseTree cases defTgt) x = evalLinearSwitch cases defTgt x := by
  match cases with
  | [] =>
    simp [buildSparseTree, evalSwTree, evalLinearSwitch]
  | [c] =>
    simp [buildSparseTree, evalSwTree, evalLinearSwitch]
  | c0 :: c1 :: rest =>
    let cs := c0 :: c1 :: rest
    let mid := cs.length / 2
    let left := cs.take mid
    let right := cs.drop mid
    have hmid_lt : mid < cs.length := by
      simp only [mid, cs, List.length_cons]
      omega
    have hright_ne : right ≠ [] := by
      intro hemp
      have hlen0 : right.length = 0 := by simp [hemp]
      simp only [right, List.length_drop] at hlen0
      omega
    cases hR : right with
    | nil => exact False.elim (hright_ne hR)
    | cons pivot rtail =>
      have ⟨hsL, hsR, hSplit⟩ := strictlySorted_take_drop hs mid
      have ⟨hAllLt, hAllGe⟩ := hSplit pivot rtail hR
      have hcat : left ++ right = cs := List.take_append_drop mid cs
      have hstep : buildSparseTree cs defTgt =
          .cmpLt pivot.key (buildSparseTree left defTgt) (buildSparseTree right defTgt) := by
        conv => lhs; unfold buildSparseTree
        simp only [left, right, mid, cs, hR]
      change evalSwTree (buildSparseTree cs defTgt) x = evalLinearSwitch cs defTgt x
      rw [hstep, ← hcat, evalLinearSwitch_append]
      simp only [evalSwTree]
      split
      · rename_i hlt
        have ihL := evalSwTree_buildSparseTree_eq_linear left defTgt hsL x
        rw [ihL]
        have hnoneR : ∀ c ∈ right, c.key ≠ x := by
          intro c hc heq
          have hge := hAllGe c hc
          omega
        rw [evalLinearSwitch_not_mem hnoneR]
      · rename_i hge
        have ihR := evalSwTree_buildSparseTree_eq_linear right defTgt hsR x
        rw [ihR]
        have hnoneL : ∀ c ∈ left, c.key ≠ x := by
          intro c hc heq
          have hltL := hAllLt c hc
          omega
        rw [evalLinearSwitch_not_mem hnoneL]
termination_by cases.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

/-- Balanced dense binary-dispatch inner tree (mirrors `build_dense_inner` in `x64_switch_tail_helpers.zed`). -/
def buildDenseInner (lo : Int) (targets : List Nat) (defTgt : Nat) : SwTree :=
  match targets with
  | [] => .leaf defTgt
  | [t] => .leaf t
  | t0 :: t1 :: rest =>
    let ts := t0 :: t1 :: rest
    let mid := ts.length / 2
    .cmpLt (lo + (mid : Int))
      (buildDenseInner lo (ts.take mid) defTgt)
      (buildDenseInner (lo + (mid : Int)) (ts.drop mid) defTgt)
termination_by targets.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

/-- Dense range-guarded switch tree (`sw_build_chain_nodes` dense fast path). -/
def buildDenseTree (lo : Int) (targets : List Nat) (defTgt : Nat) : SwTree :=
  .rangeGuard lo targets.length (buildDenseInner lo targets defTgt) (.leaf defTgt)

/-- Soundness of `buildDenseInner` for every in-bounds scrutinee `lo ≤ x < lo + targets.length`. -/
theorem evalSwTree_buildDenseInner_in_bounds (lo : Int) (targets : List Nat) (defTgt : Nat) (x : Int)
    (hlo : lo ≤ x) (hhi : x < lo + (targets.length : Int)) :
    evalSwTree (buildDenseInner lo targets defTgt) x =
      targets.getD (x - lo).toNat defTgt := by
  match targets with
  | [] =>
    simp only [List.length_nil] at hhi
    omega
  | [t] =>
    have h0 : (x - lo).toNat = 0 := by
      simp only [List.length_singleton] at hhi
      omega
    simp [buildDenseInner, evalSwTree, h0]
  | t0 :: t1 :: rest =>
    let ts := t0 :: t1 :: rest
    let mid := ts.length / 2
    have hmid_lt : mid < ts.length := by
      simp only [mid, ts, List.length_cons]; omega
    have hLlen : (ts.take mid).length = mid := List.length_take_of_le (Nat.le_of_lt hmid_lt)
    have hRlen : (ts.drop mid).length = ts.length - mid := List.length_drop
    have hstep : buildDenseInner lo ts defTgt =
        .cmpLt (lo + (mid : Int))
          (buildDenseInner lo (ts.take mid) defTgt)
          (buildDenseInner (lo + (mid : Int)) (ts.drop mid) defTgt) := by
      conv => lhs; unfold buildDenseInner
    change evalSwTree (buildDenseInner lo ts defTgt) x = ts.getD (x - lo).toNat defTgt
    rw [hstep]
    simp only [evalSwTree]
    split
    · rename_i hlt
      have hhiL : x < lo + ((ts.take mid).length : Int) := by rw [hLlen]; exact hlt
      rw [evalSwTree_buildDenseInner_in_bounds lo (ts.take mid) defTgt x hlo hhiL]
      have hidx : (x - lo).toNat < mid := by omega
      have hidx_ts : (x - lo).toNat < ts.length := Nat.lt_trans hidx hmid_lt
      have hidx_take : (x - lo).toNat < (ts.take mid).length := by rw [hLlen]; exact hidx
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_take,
                 List.getElem?_eq_getElem hidx_ts, Option.getD_some, List.getElem_take]
    · rename_i hge
      have hloR : lo + (mid : Int) ≤ x := by omega
      have hhiR : x < (lo + (mid : Int)) + ((ts.drop mid).length : Int) := by
        rw [hRlen]
        change x < lo + (ts.length : Int) at hhi
        omega
      rw [evalSwTree_buildDenseInner_in_bounds (lo + (mid : Int)) (ts.drop mid) defTgt x hloR hhiR]
      have hidx_ts : (x - lo).toNat < ts.length := by
        change x < lo + (ts.length : Int) at hhi
        omega
      have hidx_drop : (x - (lo + (mid : Int))).toNat < (ts.drop mid).length := by
        rw [hRlen]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_drop,
                 List.getElem?_eq_getElem hidx_ts, Option.getD_some, List.getElem_drop]
      congr 1
      omega
termination_by targets.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

/-- Main Dense Switch Tree Soundness Theorem:
    `buildDenseTree lo targets defTgt` matches `evalLinearSwitch (mkContigCases lo targets) defTgt`
    for ALL `x : Int` (both in-range and out-of-range)! -/
theorem evalSwTree_buildDenseTree_eq_linear (lo : Int) (targets : List Nat) (defTgt : Nat) (x : Int) :
    evalSwTree (buildDenseTree lo targets defTgt) x =
      evalLinearSwitch (mkContigCases lo targets) defTgt x := by
  rw [← evalDenseJumpTable_eq_linear]
  simp only [buildDenseTree, evalSwTree, evalDenseJumpTable]
  split
  · rename_i hIn
    exact evalSwTree_buildDenseInner_in_bounds lo targets defTgt x (by omega) (by omega)
  · rfl

/-- `@cryptosafe` switch optimization mode (mirrors `optimize_switch_tree_mode` in `x64_switch_opt.zed`). -/
structure SwitchPlan where
  cryptosafe : Bool
  cases : List SwitchCase
  defaultTarget : Nat
  deriving DecidableEq, Repr

/-- Lowering function: skips `@cryptosafe` functions verbatim (returning `none`),
    otherwise produces a balanced binary-dispatch tree. -/
def lowerSwitchPlan (p : SwitchPlan) : Option SwTree :=
  if p.cryptosafe then none else some (buildSparseTree p.cases p.defaultTarget)

theorem lowerSwitchPlan_cryptosafe_identity (p : SwitchPlan) (hc : p.cryptosafe = true) :
    lowerSwitchPlan p = none := by
  simp [lowerSwitchPlan, hc]

/-- Switch dispatch is pure control flow: it leaves any Perceus `RcHeap` completely unchanged. -/
theorem switch_dispatch_preserves_rc_heap (h : RcHeap) (cases : List SwitchCase) (defTgt : Nat)
    (hs : KeysStrictlySorted cases) (x : Int) :
    (evalSwTree (buildSparseTree cases defTgt) x, h) = (evalLinearSwitch cases defTgt x, h) := by
  rw [evalSwTree_buildSparseTree_eq_linear cases defTgt hs x]



/-! ============================================================================
    Part 4: Exact-Width Straight-Line Store-to-Load Forwarding (STLF) with
            Alias Separation, Bounded FIFO Table, Post-RA Clobber Pruning &
            Perceus RC-Barrier Safety
    ============================================================================ -/

/-- Byte-addressed concrete memory model (`Nat → Nat`). -/
abbrev ByteMem := Nat → Nat

/-- Read `w` consecutive bytes starting at concrete address `addr`. -/
def readBytes (m : ByteMem) (addr : Nat) : Nat → List Nat
  | 0 => []
  | w + 1 => m addr :: readBytes m (addr + 1) w

/-- Write a list of bytes starting at concrete address `addr`. -/
def writeBytes (m : ByteMem) (addr : Nat) : List Nat → ByteMem
  | [] => m
  | b :: bs =>
    let m1 : ByteMem := fun x => if x == addr then b else m x
    writeBytes m1 (addr + 1) bs

/-- Concrete byte-range disjointness: `[a1, a1 + w1)` and `[a2, a2 + w2)` share no byte address. -/
def RangesDisjoint (a1 w1 a2 w2 : Nat) : Prop :=
  ∀ i, i < w1 → ∀ j, j < w2 → a1 + i ≠ a2 + j

theorem readBytes_length (m : ByteMem) (addr w : Nat) :
    (readBytes m addr w).length = w := by
  induction w generalizing addr with
  | zero => rfl
  | succ k ih => simp [readBytes, ih]

theorem writeBytes_outside (m : ByteMem) (addr : Nat) (bs : List Nat) (x : Nat)
    (hout : ∀ i, i < bs.length → addr + i ≠ x) :
    writeBytes m addr bs x = m x := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [writeBytes]
    have hrest : ∀ i, i < rest.length → (addr + 1) + i ≠ x := by
      intro i hi heq
      have h0 := hout (i + 1) (by simp only [List.length_cons]; omega)
      omega
    rw [ih _ (addr + 1) hrest]
    have hne : x ≠ addr := by
      intro heq
      have h0 := hout 0 (by simp only [List.length_cons]; omega)
      omega
    simp [hne]

theorem readBytes_writeBytes_same (m : ByteMem) (addr : Nat) (bs : List Nat) :
    readBytes (writeBytes m addr bs) addr bs.length = bs := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, readBytes, writeBytes]
    have hhd : writeBytes (fun x => if x == addr then b else m x) (addr + 1) rest addr = b := by
      have hout : ∀ i, i < rest.length → (addr + 1) + i ≠ addr := by
        intro i _ heq; omega
      rw [writeBytes_outside _ (addr + 1) rest addr hout]
      simp
    rw [hhd, ih]

theorem readBytes_writeBytes_disjoint (m : ByteMem) (a1 a2 w2 : Nat) (bs : List Nat)
    (hdisj : RangesDisjoint a1 bs.length a2 w2) :
    readBytes (writeBytes m a1 bs) a2 w2 = readBytes m a2 w2 := by
  induction w2 generalizing a2 with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]
    have h0 : ∀ i, i < bs.length → a1 + i ≠ a2 := by
      intro i hi
      have := hdisj i hi 0 (Nat.zero_lt_succ k)
      omega
    have hhead : writeBytes m a1 bs a2 = m a2 := writeBytes_outside m a1 bs a2 h0
    have htail_disj : RangesDisjoint a1 bs.length (a2 + 1) k := by
      intro i hi j hj
      have := hdisj i hi (j + 1) (by omega)
      omega
    rw [hhead, ih (a2 + 1) htail_disj]

/-- Supported exact scalar STLF widths (`STLF_K[#w1..#w8]` in `stlf.zed`). -/
inductive StlfWidth where
  | w1 | w2 | w4 | w8
  deriving DecidableEq, Repr

/-- Numeric byte width of `StlfWidth`. -/
def StlfWidth.toNat : StlfWidth → Nat
  | .w1 => 1
  | .w2 => 2
  | .w4 => 4
  | .w8 => 8

theorem StlfWidth.toNat_pos (w : StlfWidth) : 0 < w.toNat := by
  cases w <;> decide

/-- Maximum active slots in bounded FIFO STLF table (`STLF_K[#max_slots] = 16`). -/
def STLF_MAX_SLOTS : Nat := 16

/-- Byte-range overlap predicate matching `byte_ranges_overlap` in `stlf.zed`. -/
def byteRangesOverlap (offA wA offB wB : Nat) : Bool :=
  if wA == 0 || wB == 0 then true
  else decide (offA < offB + wB ∧ offB < offA + wA)

theorem not_byteRangesOverlap_disjoint {base offA wA offB wB : Nat}
    (hwa : 0 < wA) (hwb : 0 < wB)
    (hno : byteRangesOverlap offA wA offB wB = false) :
    RangesDisjoint (base + offA) wA (base + offB) wB := by
  unfold byteRangesOverlap at hno
  have h1 : (wA == 0) = false := beq_false_of_ne (by omega)
  have h2 : (wB == 0) = false := beq_false_of_ne (by omega)
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hno
  intro i hi j hj
  omega

/-- Conservative alias predicate matching `bases_may_alias` in `stlf.zed`:
    distinct bases are disjoint iff both carry distinct positive alias IDs. -/
def basesMayAlias (baseA aliasA baseB aliasB : Nat) : Bool :=
  if baseA == baseB then true
  else !(decide (aliasA > 0 ∧ aliasB > 0 ∧ aliasA ≠ aliasB))

/-- Store conflict predicate matching `store_conflicts_entry` in `stlf.zed`. -/
def storeConflictsEntry (stBase stOff : Nat) (stW : StlfWidth) (stAlias : Nat)
    (eBase eOff : Nat) (eW : StlfWidth) (eAlias : Nat) : Bool :=
  if stBase == eBase then
    byteRangesOverlap stOff stW.toNat eOff eW.toNat
  else
    basesMayAlias stBase stAlias eBase eAlias

/-- Base-pointer and alias-class environment for concrete memory separation. -/
structure AliasEnv where
  baseAddr : Nat → Nat
  baseAlias : Nat → Nat
  objCap : Nat

/-- Soundness of alias classes: distinct positive alias IDs map to disjoint address regions
    for all offsets strictly below `objCap`. -/
def AliasEnvSound (env : AliasEnv) : Prop :=
  ∀ b1 b2, env.baseAlias b1 > 0 → env.baseAlias b2 > 0 →
    env.baseAlias b1 ≠ env.baseAlias b2 →
    ∀ o1 o2, o1 < env.objCap → o2 < env.objCap →
      env.baseAddr b1 + o1 ≠ env.baseAddr b2 + o2

/-- Key Alias-Conflict Theorem:
    if `storeConflictsEntry` returns `false` under a sound `AliasEnv`, then the concrete
    byte ranges `[baseAddr stBase + stOff, +stW)` and `[baseAddr eBase + eOff, +eW)` are
    strictly disjoint! -/
theorem not_storeConflictsEntry_disjoint {env : AliasEnv} (hsound : AliasEnvSound env)
    {stBase stOff eBase eOff : Nat} {stW eW : StlfWidth}
    (hcap1 : stOff + stW.toNat ≤ env.objCap) (hcap2 : eOff + eW.toNat ≤ env.objCap)
    (hno : storeConflictsEntry stBase stOff stW (env.baseAlias stBase)
             eBase eOff eW (env.baseAlias eBase) = false) :
    RangesDisjoint (env.baseAddr stBase + stOff) stW.toNat (env.baseAddr eBase + eOff) eW.toNat := by
  unfold storeConflictsEntry at hno
  by_cases hbe : stBase = eBase
  · subst hbe
    simp only [beq_self_eq_true, ↓reduceIte] at hno
    exact not_byteRangesOverlap_disjoint stW.toNat_pos eW.toNat_pos hno
  · have hbeq : (stBase == eBase) = false := beq_false_of_ne hbe
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, basesMayAlias, Bool.not_eq_false',
               decide_eq_true_eq] at hno
    rcases hno with ⟨ha1, ha2, hane⟩
    intro i hi j hj
    have ho1 : stOff + i < env.objCap := by omega
    have ho2 : eOff + j < env.objCap := by omega
    have hsep := hsound stBase eBase ha1 ha2 hane (stOff + i) (eOff + j) ho1 ho2
    omega

/-- Tracked active store entry in the bounded straight-line STLF table. -/
structure StlfEntry where
  base : Nat
  offset : Nat
  width : StlfWidth
  valId : Nat
  aliasId : Nat
  physLoc : Nat
  heapAddr : Option Addr
  deriving DecidableEq, Repr

/-- Caller-saved x86-64 System V GPR predicate matching `is_caller_saved_gpr_loc` in `stlf.zed`:
    GPRs `0..15` except callee-saved `rbx(3)`, `rsp(4)`, `rbp(5)`, `r12(12)`, `r13(13)`, `r14(14)`, `r15(15)`. -/
def isCallerSavedGprLoc (loc : Nat) : Bool :=
  loc < 16 && loc != 3 && loc != 4 && loc != 5 && loc != 12 && loc != 13 && loc != 14 && loc != 15

/-- Empty STLF table. -/
def stlfEmptyTable : List StlfEntry := []

/-- Prune every entry conflicting with store `(stBase, stOff, stW, stAlias)` (`stlf_prune_conflicts`). -/
def stlfPruneConflicts (tbl : List StlfEntry) (stBase stOff : Nat) (stW : StlfWidth) (stAlias : Nat) :
    List StlfEntry :=
  tbl.filter (fun e => !storeConflictsEntry stBase stOff stW stAlias e.base e.offset e.width e.aliasId)

/-- Insert entry into bounded `≤ 16` FIFO table (dropping oldest slot when full, matching `stlf_put_slot`). -/
def stlfPutSlot (tbl : List StlfEntry) (e : StlfEntry) : List StlfEntry :=
  if tbl.length < STLF_MAX_SLOTS then tbl ++ [e]
  else tbl.tail ++ [e]

theorem stlfPutSlot_length_le (tbl : List StlfEntry) (e : StlfEntry)
    (hlen : tbl.length ≤ STLF_MAX_SLOTS) :
    (stlfPutSlot tbl e).length ≤ STLF_MAX_SLOTS := by
  unfold stlfPutSlot STLF_MAX_SLOTS at *
  split
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton, List.length_tail]; omega

/-- Record a valid store: prune conflicting entries first, then insert into bounded FIFO table. -/
def stlfRecordStore (tbl : List StlfEntry) (e : StlfEntry) : List StlfEntry :=
  stlfPutSlot (stlfPruneConflicts tbl e.base e.offset e.width e.aliasId) e

/-- Exact `(base, offset, width)` forwarding lookup (`stlf_lookup_load` in `stlf.zed`). -/
def stlfLookupLoad (tbl : List StlfEntry) (base offset : Nat) (w : StlfWidth) : Option StlfEntry :=
  tbl.find? (fun e => e.base == base && e.offset == offset && e.width == w)

/-- Post-regalloc physical-location & caller-saved GPR clobber pruning (`stlf_prune_clobbered`). -/
def stlfPruneClobbered (tbl : List StlfEntry) (wloc : Option Nat) (clobberCaller : Bool) :
    List StlfEntry :=
  tbl.filter (fun e =>
    let hitW := match wloc with | some wl => e.physLoc == wl | none => false
    let hitC := clobberCaller && isCallerSavedGprLoc e.physLoc
    !(hitW || hitC))

/-- Concrete machine state for straight-line STLF + Perceus RC execution. -/
structure StlfMachState where
  mem : ByteMem
  regs : Nat → List Nat
  phys : Nat → List Nat
  heap : RcHeap

/-- Core STLF Soundness Invariant (`StlfTableValid`):
    every active entry in `tbl` faithfully reflects concrete memory, live virtual & physical
    registers, alias metadata, object bounds, and Perceus RC liveness (`rcGet heap a > 0`). -/
def StlfTableValid (env : AliasEnv) (st : StlfMachState) (tbl : List StlfEntry) : Prop :=
  ∀ e ∈ tbl,
    e.aliasId = env.baseAlias e.base ∧
    e.offset + e.width.toNat ≤ env.objCap ∧
    readBytes st.mem (env.baseAddr e.base + e.offset) e.width.toNat = st.regs e.valId ∧
    (st.regs e.valId).length = e.width.toNat ∧
    st.phys e.physLoc = st.regs e.valId ∧
    (∀ a, e.heapAddr = some a → 0 < rcGet st.heap a)

theorem stlf_empty_valid (env : AliasEnv) (st : StlfMachState) :
    StlfTableValid env st stlfEmptyTable := by
  intro e hm
  cases hm

/-- Soundness of `stlfLookupLoad`: any returned entry guarantees exact byte equality
    between concrete memory, virtual register, and physical register, plus live RC handle! -/
theorem stlf_lookup_load_sound {env : AliasEnv} {st : StlfMachState} {tbl : List StlfEntry}
    {base off : Nat} {w : StlfWidth} {e : StlfEntry}
    (hval : StlfTableValid env st tbl)
    (hfind : stlfLookupLoad tbl base off w = some e) :
    e.base = base ∧ e.offset = off ∧ e.width = w ∧
    readBytes st.mem (env.baseAddr base + off) w.toNat = st.regs e.valId ∧
    st.phys e.physLoc = st.regs e.valId ∧
    (∀ a, e.heapAddr = some a → 0 < rcGet st.heap a) := by
  unfold stlfLookupLoad at hfind
  have hmem : e ∈ tbl := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  rcases hpred with ⟨⟨hb, ho⟩, hw⟩
  have he := hval e hmem
  rcases he with ⟨_, _, hread, _, hphys, hrc⟩
  subst hb; subst ho; subst hw
  exact ⟨rfl, rfl, rfl, hread, hphys, hrc⟩

/-- Conflict pruning preserves `StlfTableValid` across a concrete memory write! -/
theorem stlf_prune_conflicts_preserves_valid {env : AliasEnv} (hsound : AliasEnvSound env)
    {st : StlfMachState} {tbl : List StlfEntry}
    (hval : StlfTableValid env st tbl)
    {stBase stOff : Nat} {stW : StlfWidth} {bs : List Nat}
    (hlen : bs.length = stW.toNat)
    (hcap : stOff + stW.toNat ≤ env.objCap) :
    StlfTableValid env
      { st with mem := writeBytes st.mem (env.baseAddr stBase + stOff) bs }
      (stlfPruneConflicts tbl stBase stOff stW (env.baseAlias stBase)) := by
  intro e hm
  unfold stlfPruneConflicts at hm
  rw [List.mem_filter] at hm
  rcases hm with ⟨hmem, hkeep⟩
  simp only [Bool.not_eq_true'] at hkeep
  have he := hval e hmem
  rcases he with ⟨hal, hecap, hread, hreglen, hphys, hrc⟩
  rw [hal] at hkeep
  have hdisj := not_storeConflictsEntry_disjoint hsound hcap hecap hkeep
  rw [← hlen] at hdisj
  refine ⟨hal, hecap, ?_, hreglen, hphys, hrc⟩
  rw [readBytes_writeBytes_disjoint st.mem _ _ _ bs hdisj]
  exact hread

/-- Helper: membership in `stlfPutSlot tbl e` implies `x ∈ tbl ∨ x = e`. -/
theorem mem_stlfPutSlot {tbl : List StlfEntry} {e x : StlfEntry}
    (hm : x ∈ stlfPutSlot tbl e) : x ∈ tbl ∨ x = e := by
  unfold stlfPutSlot at hm
  split at hm
  · rw [List.mem_append, List.mem_singleton] at hm
    exact hm
  · rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with htail | rfl
    · exact Or.inl (List.mem_of_mem_tail htail)
    · exact Or.inr rfl

/-- Recording a valid store (pruning conflicts + FIFO insert) preserves `StlfTableValid`! -/
theorem stlf_record_store_preserves_valid {env : AliasEnv} (hsound : AliasEnvSound env)
    {st : StlfMachState} {tbl : List StlfEntry}
    (hval : StlfTableValid env st tbl)
    (e : StlfEntry)
    (hal : e.aliasId = env.baseAlias e.base)
    (hcap : e.offset + e.width.toNat ≤ env.objCap)
    (hlen : (st.regs e.valId).length = e.width.toNat)
    (hphys : st.phys e.physLoc = st.regs e.valId)
    (hrc : ∀ a, e.heapAddr = some a → 0 < rcGet st.heap a) :
    StlfTableValid env
      { st with mem := writeBytes st.mem (env.baseAddr e.base + e.offset) (st.regs e.valId) }
      (stlfRecordStore tbl e) := by
  have hpruned := stlf_prune_conflicts_preserves_valid hsound hval (stBase := e.base) hlen hcap
  intro x hx
  unfold stlfRecordStore at hx
  rw [hal] at hx
  rcases mem_stlfPutSlot hx with hmem_p | rfl
  · exact hpruned x hmem_p
  · refine ⟨hal, hcap, ?_, hlen, hphys, hrc⟩
    have hr := readBytes_writeBytes_same st.mem (env.baseAddr x.base + x.offset) (st.regs x.valId)
    rw [hlen] at hr
    exact hr

/-- Post-regalloc clobber pruning preserves `StlfTableValid` across a physical register write
    and/or caller-saved GPR clobber (e.g. checked BigInt slow-path call). -/
theorem stlf_prune_clobbered_preserves_valid {env : AliasEnv}
    {st : StlfMachState} {tbl : List StlfEntry}
    (hval : StlfTableValid env st tbl)
    (wloc : Option Nat) (clobberCaller : Bool) (newPhys : Nat → List Nat)
    (hpres : ∀ loc,
      (match wloc with | some wl => loc ≠ wl | none => True) →
      (clobberCaller = true → isCallerSavedGprLoc loc = false) →
      newPhys loc = st.phys loc) :
    StlfTableValid env { st with phys := newPhys }
      (stlfPruneClobbered tbl wloc clobberCaller) := by
  intro e hm
  unfold stlfPruneClobbered at hm
  rw [List.mem_filter] at hm
  rcases hm with ⟨hmem, hkeep⟩
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hkeep
  rcases hkeep with ⟨hnoW, hnoC⟩
  have he := hval e hmem
  rcases he with ⟨hal, hecap, hread, hreglen, hphys, hrc⟩
  refine ⟨hal, hecap, hread, hreglen, ?_, hrc⟩
  have hc_ok : clobberCaller = true → isCallerSavedGprLoc e.physLoc = false := by
    intro hct
    rcases hnoC with hcf | hcs
    · rw [hct] at hcf; cases hcf
    · exact hcs
  cases wloc with
  | none =>
    simp only
    rw [hpres e.physLoc trivial hc_ok]
    exact hphys
  | some wl =>
    simp only [beq_eq_false_iff_ne] at hnoW
    simp only
    rw [hpres e.physLoc hnoW hc_ok]
    exact hphys

/-- Straight-line basic-block instruction set for STLF + RC bisimulation. -/
inductive StlfInstr where
  | store (base off : Nat) (w : StlfWidth) (valId physLoc : Nat) (hAddr : Option Addr) : StlfInstr
  | load (dstId dstLoc base off : Nat) (w : StlfWidth) : StlfInstr
  | pureAlu (dstId dstLoc : Nat) (val : List Nat) (checkedSlow : Bool) : StlfInstr
  | rcDup (v : RtVal) : StlfInstr
  | rcDrop (v : RtVal) : StlfInstr
  | barrier : StlfInstr
  deriving DecidableEq, Repr

/-- Update a register map at index `k`. -/
def updateMap {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x == k then v else f x

/-- Unoptimized single-step concrete execution of `StlfInstr`. -/
def execStlfUnopt (env : AliasEnv) (st : StlfMachState) : StlfInstr → StlfMachState
  | .store base off _ valId _ _ =>
    { st with mem := writeBytes st.mem (env.baseAddr base + off) (st.regs valId) }
  | .load dstId dstLoc base off w =>
    let bs := readBytes st.mem (env.baseAddr base + off) w.toNat
    { st with
      regs := updateMap st.regs dstId bs
      phys := updateMap st.phys dstLoc bs }
  | .pureAlu dstId dstLoc val checkedSlow =>
    let phys1 := if checkedSlow then
      fun loc => if isCallerSavedGprLoc loc then [] else st.phys loc
    else st.phys
    { st with
      regs := updateMap st.regs dstId val
      phys := updateMap phys1 dstLoc val }
  | .rcDup v => { st with heap := rcDupVal st.heap v }
  | .rcDrop v => { st with heap := rcDropVal st.heap v }
  | .barrier => st

/-- STLF-optimized single-step execution maintaining the bounded active store table `tbl`.
    Notice that `rcDup`, `rcDrop`, and `barrier` clear `tbl` to `stlfEmptyTable` (RC-barrier safety),
    and `load`/`pureAlu` prune clobbered virtual/physical locations! -/
def execStlfOpt (env : AliasEnv) (st : StlfMachState) (tbl : List StlfEntry) :
    StlfInstr → StlfMachState × List StlfEntry
  | .store base off w valId physLoc hAddr =>
    let st' := { st with mem := writeBytes st.mem (env.baseAddr base + off) (st.regs valId) }
    let e : StlfEntry := {
      base := base, offset := off, width := w, valId := valId,
      aliasId := env.baseAlias base, physLoc := physLoc, heapAddr := hAddr
    }
    (st', stlfRecordStore tbl e)
  | .load dstId dstLoc base off w =>
    let bs := match stlfLookupLoad tbl base off w with
      | some e => st.phys e.physLoc
      | none => readBytes st.mem (env.baseAddr base + off) w.toNat
    let st' := { st with
      regs := updateMap st.regs dstId bs
      phys := updateMap st.phys dstLoc bs }
    let tbl' := (stlfPruneClobbered tbl (some dstLoc) false).filter (fun e => e.valId != dstId)
    (st', tbl')
  | .pureAlu dstId dstLoc val checkedSlow =>
    let phys1 := if checkedSlow then
      fun loc => if isCallerSavedGprLoc loc then [] else st.phys loc
    else st.phys
    let st' := { st with
      regs := updateMap st.regs dstId val
      phys := updateMap phys1 dstLoc val }
    let tbl' := (stlfPruneClobbered tbl (some dstLoc) checkedSlow).filter (fun e => e.valId != dstId)
    (st', tbl')
  | .rcDup v => ({ st with heap := rcDupVal st.heap v }, stlfEmptyTable)
  | .rcDrop v => ({ st with heap := rcDropVal st.heap v }, stlfEmptyTable)
  | .barrier => (st, stlfEmptyTable)

/-- Well-formedness side conditions for a single instruction in a straight-line stream. -/
def StlfInstrWf (env : AliasEnv) (st : StlfMachState) : StlfInstr → Prop
  | .store _base off w valId physLoc hAddr =>
    off + w.toNat ≤ env.objCap ∧
    (st.regs valId).length = w.toNat ∧
    st.phys physLoc = st.regs valId ∧
    (∀ a, hAddr = some a → 0 < rcGet st.heap a)
  | _ => True

/-- Single-Step STLF Bisimulation Theorem:
    if `StlfTableValid env st tbl` and `StlfInstrWf env st ins`, then `execStlfOpt` produces
    the EXACT same machine state (`mem`, `regs`, `phys`, `heap`) as `execStlfUnopt`, AND
    preserves `StlfTableValid`! -/
theorem execStlfOpt_step_sound {env : AliasEnv} (hsound : AliasEnvSound env)
    {st : StlfMachState} {tbl : List StlfEntry} {ins : StlfInstr}
    (hval : StlfTableValid env st tbl) (hwf : StlfInstrWf env st ins) :
    (execStlfOpt env st tbl ins).1 = execStlfUnopt env st ins ∧
    StlfTableValid env (execStlfOpt env st tbl ins).1 (execStlfOpt env st tbl ins).2 := by
  cases ins with
  | store base off w valId physLoc hAddr =>
    rcases hwf with ⟨hcap, hlen, hphys, hrc⟩
    simp only [execStlfOpt, execStlfUnopt]
    refine ⟨trivial, ?_⟩
    exact stlf_record_store_preserves_valid hsound hval
      { base := base, offset := off, width := w, valId := valId,
        aliasId := env.baseAlias base, physLoc := physLoc, heapAddr := hAddr }
      rfl hcap hlen hphys hrc
  | load dstId dstLoc base off w =>
    simp only [execStlfOpt, execStlfUnopt]
    have hbs :
        (match stlfLookupLoad tbl base off w with
         | some e => st.phys e.physLoc
         | none => readBytes st.mem (env.baseAddr base + off) w.toNat) =
        readBytes st.mem (env.baseAddr base + off) w.toNat := by
      cases hf : stlfLookupLoad tbl base off w with
      | none => rfl
      | some e =>
        have ⟨_, _, _, hread, hphys, _⟩ := stlf_lookup_load_sound hval hf
        simp only [hphys, ← hread]
    rw [hbs]
    refine ⟨rfl, ?_⟩
    intro e hm
    rw [List.mem_filter] at hm
    rcases hm with ⟨hmem_p, hne_v⟩
    simp only [bne_iff_ne] at hne_v
    have hclob := stlf_prune_clobbered_preserves_valid hval (some dstLoc) false
      (updateMap st.phys dstLoc (readBytes st.mem (env.baseAddr base + off) w.toNat))
      (fun loc hne _ => by simp [updateMap, hne])
    have he := hclob e hmem_p
    rcases he with ⟨hal, hcap, hread, hlen, hphys, hrc⟩
    refine ⟨hal, hcap, ?_, ?_, ?_, hrc⟩
    · simp only [updateMap, beq_false_of_ne hne_v, Bool.false_eq_true, ↓reduceIte]
      exact hread
    · simp only [updateMap, beq_false_of_ne hne_v, Bool.false_eq_true, ↓reduceIte]
      exact hlen
    · simp only [updateMap, beq_false_of_ne hne_v, Bool.false_eq_true, ↓reduceIte]
      exact hphys
  | pureAlu dstId dstLoc val checkedSlow =>
    simp only [execStlfOpt, execStlfUnopt]
    refine ⟨trivial, ?_⟩
    intro e hm
    rw [List.mem_filter] at hm
    rcases hm with ⟨hmem_p, hne_v⟩
    simp only [bne_iff_ne] at hne_v
    let phys1 := if checkedSlow then
      fun loc => if isCallerSavedGprLoc loc then [] else st.phys loc
    else st.phys
    have hclob := stlf_prune_clobbered_preserves_valid hval (some dstLoc) checkedSlow
      (updateMap phys1 dstLoc val)
      (fun loc hne hcs => by
        simp only [updateMap, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, phys1]
        cases hchk : checkedSlow with
        | false => rfl
        | true =>
          have hcf := hcs hchk
          simp [hcf])
    have he := hclob e hmem_p
    rcases he with ⟨hal, hcap, hread, hlen, hphys, hrc⟩
    refine ⟨hal, hcap, ?_, ?_, ?_, hrc⟩
    · simp only [updateMap, beq_false_of_ne hne_v, Bool.false_eq_true, ↓reduceIte]
      exact hread
    · simp only [updateMap, beq_false_of_ne hne_v, Bool.false_eq_true, ↓reduceIte]
      exact hlen
    · simp only [updateMap, beq_false_of_ne hne_v, Bool.false_eq_true, ↓reduceIte]
      exact hphys
  | rcDup v =>
    simp only [execStlfOpt, execStlfUnopt]
    exact ⟨trivial, stlf_empty_valid env _⟩
  | rcDrop v =>
    simp only [execStlfOpt, execStlfUnopt]
    exact ⟨trivial, stlf_empty_valid env _⟩
  | barrier =>
    simp only [execStlfOpt, execStlfUnopt]
    exact ⟨trivial, stlf_empty_valid env _⟩

/-- Multi-step unoptimized stream execution. -/
def execStlfStreamUnopt (env : AliasEnv) (st : StlfMachState) : List StlfInstr → StlfMachState
  | [] => st
  | i :: is => execStlfStreamUnopt env (execStlfUnopt env st i) is

/-- Multi-step STLF-optimized stream execution. -/
def execStlfStreamOpt (env : AliasEnv) (st : StlfMachState) (tbl : List StlfEntry) :
    List StlfInstr → StlfMachState × List StlfEntry
  | [] => (st, tbl)
  | i :: is =>
    let (st1, tbl1) := execStlfOpt env st tbl i
    execStlfStreamOpt env st1 tbl1 is

/-- Inductive well-formedness predicate for a straight-line stream. -/
def StlfStreamWf (env : AliasEnv) (st : StlfMachState) : List StlfInstr → Prop
  | [] => True
  | i :: is => StlfInstrWf env st i ∧ StlfStreamWf env (execStlfUnopt env st i) is

/-- Main Multi-Step STLF + RC Bisimulation Theorem:
    for ANY well-formed straight-line instruction stream `prog` (containing arbitrary stores,
    loads, ALU ops, checked slow-paths, Perceus `rcDup`/`rcDrop` calls, and barriers),
    STLF-forwarded execution produces the EXACT same final memory, virtual registers,
    physical registers, and Perceus `RcHeap` as unoptimized execution! -/
theorem stlf_stream_exec_bisim {env : AliasEnv} (hsound : AliasEnvSound env)
    (prog : List StlfInstr) {st : StlfMachState} {tbl : List StlfEntry}
    (hval : StlfTableValid env st tbl) (hwf : StlfStreamWf env st prog) :
    (execStlfStreamOpt env st tbl prog).1 = execStlfStreamUnopt env st prog ∧
    StlfTableValid env (execStlfStreamOpt env st tbl prog).1 (execStlfStreamOpt env st tbl prog).2 := by
  induction prog generalizing st tbl with
  | nil =>
    exact ⟨rfl, hval⟩
  | cons ins rest ih =>
    rcases hwf with ⟨hwf_i, hwf_rest⟩
    have ⟨heq1, hval1⟩ := execStlfOpt_step_sound hsound hval hwf_i
    simp only [execStlfStreamOpt, execStlfStreamUnopt]
    rw [← heq1] at hwf_rest
    have ⟨heq2, hval2⟩ := ih hval1 hwf_rest
    exact ⟨heq2.trans (by rw [heq1]), hval2⟩



/-! ============================================================================
    Part 5: Unified v19a Three-Stage Pipeline Composition, `@cryptosafe`
            Identity, Fail-Closed Validator Gate & Master Soundness Theorem
    ============================================================================ -/

/-- Unified v19a optimization bundle representing a function slice undergoing:
    1. Stage 1: Integer-range guard/loop bounds elision & `IR_INT_RC_GUARD` stripping,
    2. Stage 2: Switch jump-table / binary-dispatch lowering,
    3. Stage 3: Straight-line STLF with alias separation, clobber pruning & RC barriers. -/
structure V19aProgram where
  cryptosafe : Bool
  lhsIv : Interval
  guards : List GuardKind
  cmpOp : StaticCmpOp
  rhsIv : Interval
  swCases : List SwitchCase
  swDefault : Nat
  stlfProg : List StlfInstr
  deriving DecidableEq, Repr

/-- Concrete observable output of executing a `V19aProgram` slice. -/
structure V19aResult where
  cmpOut : Bool
  swTarget : Nat
  finalState : StlfMachState

/-- Unoptimized reference execution of a `V19aProgram` slice:
    runs `rcDupVal` and `rcDropVal` on `vx`, evaluates `cmpOp` concretely,
    dispatches via linear switch chain `evalLinearSwitch`, and runs `execStlfStreamUnopt`. -/
def evalV19aUnopt (p : V19aProgram) (x y : Int) (vx : RtVal)
    (env : AliasEnv) (st : StlfMachState) : V19aResult :=
  let h1 := rcDropVal (rcDupVal st.heap vx) vx
  let st1 := { st with heap := h1 }
  let c := evalCmpConcrete p.cmpOp x y
  let tgt := evalLinearSwitch p.swCases p.swDefault x
  let st2 := execStlfStreamUnopt env st1 p.stlfProg
  { cmpOut := c, swTarget := tgt, finalState := st2 }

/-- Optimized v19a execution:
    - If `p.cryptosafe = true`, skips ALL three passes verbatim (exact identity).
    - Otherwise:
      1. Elides `rcDupVal`/`rcDropVal` when `(applyGuards p.lhsIv p.guards).isSafeI62 = true`.
      2. Folds `cmpOp` via `evalStaticScmp` when both narrowed intervals are bounded and decided.
      3. Dispatches via balanced binary-search tree `buildSparseTree p.swCases p.swDefault`.
      4. Runs STLF-forwarded execution `execStlfStreamOpt` from `stlfEmptyTable`. -/
def evalV19aOpt (p : V19aProgram) (x y : Int) (vx : RtVal)
    (env : AliasEnv) (st : StlfMachState) : V19aResult :=
  if p.cryptosafe then
    evalV19aUnopt p x y vx env st
  else
    let narrowed := applyGuards p.lhsIv p.guards
    let h1 := if narrowed.isSafeI62 then st.heap else rcDropVal (rcDupVal st.heap vx) vx
    let st1 := { st with heap := h1 }
    let c := match narrowed, p.rhsIv with
      | .bounded la ha, .bounded lb hb =>
        match evalStaticScmp p.cmpOp la ha lb hb with
        | some r => r
        | none => evalCmpConcrete p.cmpOp x y
      | _, _ => evalCmpConcrete p.cmpOp x y
    let tgt := evalSwTree (buildSparseTree p.swCases p.swDefault) x
    let st2 := (execStlfStreamOpt env st1 stlfEmptyTable p.stlfProg).1
    { cmpOut := c, swTarget := tgt, finalState := st2 }

/-- Fail-closed validator wrapper (`if ir_validate(cand) is [int] then cand else irf`). -/
def failClosedGate {α : Type} (valid : Bool) (orig opt : α) : α :=
  if valid then opt else orig

theorem failClosedGate_false {α : Type} (orig opt : α) :
    failClosedGate false orig opt = orig := rfl

theorem failClosedGate_true {α : Type} (orig opt : α) :
    failClosedGate true orig opt = opt := rfl

/-- `@cryptosafe` Identity Theorem: every v19a pass leaves `@cryptosafe` functions untouched. -/
theorem v19a_pipeline_cryptosafe_identity (p : V19aProgram) (hc : p.cryptosafe = true)
    (x y : Int) (vx : RtVal) (env : AliasEnv) (st : StlfMachState) :
    evalV19aOpt p x y vx env st = evalV19aUnopt p x y vx env st := by
  simp [evalV19aOpt, hc]

/-- Master End-to-End v19a Soundness Theorem:
    Composing Stage 1 (integer-range guard narrowing + static cmp folding + `i62` RC-guard stripping),
    Stage 2 (balanced binary-dispatch / jump-table switch lowering), and
    Stage 3 (exact-width STLF with alias separation, post-RA clobber pruning & RC barriers)
    produces the EXACT same observable result (`cmpOut`, `swTarget`, `ByteMem`, `regs`, `phys`,
    and Perceus `RcHeap`) as unoptimized execution, and conserves `rcTotal` over any bound! -/
theorem v19a_range_rc_switch_stlf_master_soundness
    (p : V19aProgram) (x y : Int) (vx : RtVal) (env : AliasEnv) (st : StlfMachState)
    (bound : Nat)
    (hx_wf : vx.wf) (hx_val : vx.intVal = some x) (hx_safe : inSafeI62 x)
    (hx_iv : p.lhsIv.mem x) (hguards : ∀ g ∈ p.guards, g.holds x)
    (hy_iv : p.rhsIv.mem y)
    (hsw_sorted : KeysStrictlySorted p.swCases)
    (halias : AliasEnvSound env)
    (hstlf_wf : StlfStreamWf env st p.stlfProg) :
    evalV19aOpt p x y vx env st = evalV19aUnopt p x y vx env st ∧
    rcTotal (evalV19aOpt p x y vx env st).finalState.heap bound =
      rcTotal (evalV19aUnopt p x y vx env st).finalState.heap bound ∧
    ((applyGuards p.lhsIv p.guards).isSafeI62 = true →
      rcDupVal st.heap vx = st.heap ∧ rcDropVal st.heap vx = st.heap) := by
  have hmain : evalV19aOpt p x y vx env st = evalV19aUnopt p x y vx env st := by
    by_cases hc : p.cryptosafe = true
    · exact v19a_pipeline_cryptosafe_identity p hc x y vx env st
    · have hcf : p.cryptosafe = false := by cases h : p.cryptosafe <;> simp_all
      simp only [evalV19aOpt, evalV19aUnopt, hcf, Bool.false_eq_true, ↓reduceIte]
      have hrc_cancel : rcDropVal (rcDupVal st.heap vx) vx = st.heap :=
        rcDup_rcDrop_cancel_val st.heap vx

      have hnarrow_mem : (applyGuards p.lhsIv p.guards).mem x :=
        applyGuards_sound p.guards hx_iv hguards hx_safe
      have hcmp :
          (match applyGuards p.lhsIv p.guards, p.rhsIv with
           | .bounded la ha, .bounded lb hb =>
             match evalStaticScmp p.cmpOp la ha lb hb with
             | some r => r
             | none => evalCmpConcrete p.cmpOp x y
           | _, _ => evalCmpConcrete p.cmpOp x y) =
          evalCmpConcrete p.cmpOp x y := by
        cases hn : applyGuards p.lhsIv p.guards with
        | bot => rfl
        | top => rfl
        | bounded la ha =>
          cases hr : p.rhsIv with
          | bot => rfl
          | top => rfl
          | bounded lb hb =>
            rw [hn] at hnarrow_mem
            rw [hr] at hy_iv
            simp only
            cases hs : evalStaticScmp p.cmpOp la ha lb hb with
            | none => rfl
            | some r =>
              exact (evalStaticScmp_sound p.cmpOp hnarrow_mem hy_iv hs).symm
      have hsw : evalSwTree (buildSparseTree p.swCases p.swDefault) x =
          evalLinearSwitch p.swCases p.swDefault x :=
        evalSwTree_buildSparseTree_eq_linear p.swCases p.swDefault hsw_sorted x
      have hstlf :
          (execStlfStreamOpt env st stlfEmptyTable p.stlfProg).1 =
          execStlfStreamUnopt env st p.stlfProg :=
        (stlf_stream_exec_bisim halias p.stlfProg (stlf_empty_valid env st) hstlf_wf).1
      rw [hrc_cancel, ite_self, hcmp, hsw, hstlf]
  refine ⟨hmain, by rw [hmain], ?_⟩
  intro hsafe_iv
  exact elide_int_rc_guard_sound hx_wf hx_val (applyGuards_sound p.guards hx_iv hguards hx_safe) hsafe_iv

/-- Fail-closed pipeline wrapper preserves the Master Soundness Theorem for any `valid : Bool`. -/
theorem v19a_fail_closed_master_soundness (valid : Bool)
    (p : V19aProgram) (x y : Int) (vx : RtVal) (env : AliasEnv) (st : StlfMachState)
    (bound : Nat)
    (hx_wf : vx.wf) (hx_val : vx.intVal = some x) (hx_safe : inSafeI62 x)
    (hx_iv : p.lhsIv.mem x) (hguards : ∀ g ∈ p.guards, g.holds x)
    (hy_iv : p.rhsIv.mem y)
    (hsw_sorted : KeysStrictlySorted p.swCases)
    (halias : AliasEnvSound env)
    (hstlf_wf : StlfStreamWf env st p.stlfProg) :
    failClosedGate valid (evalV19aUnopt p x y vx env st) (evalV19aOpt p x y vx env st) =
      evalV19aUnopt p x y vx env st := by
  cases valid with
  | false => rfl
  | true =>
    exact (v19a_range_rc_switch_stlf_master_soundness p x y vx env st bound
      hx_wf hx_val hx_safe hx_iv hguards hy_iv hsw_sorted halias hstlf_wf).1


/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every Soundness Guard)
    ============================================================================ -/

/-- Negative Control 1: Eliding an `i62` overflow check when the interval exceeds `BI_SAFE_MAX`
    breaks the SmallInt invariant (`BI_SAFE_MAX + 1` is NOT in `inSafeI62`). -/
theorem neg_ctrl_1_elide_unchecked_overflow_outside_i62 :
    let iv := addIv (constIv BI_SAFE_MAX) (constIv 1)
    iv.mem (BI_SAFE_MAX + 1) ∧ iv.isSafeI62 = false ∧ ¬ inSafeI62 (BI_SAFE_MAX + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact addIv_sound (constIv_sound BI_SAFE_MAX) (constIv_sound 1)
  · decide
  · unfold inSafeI62 BI_SAFE_MAX BI_SAFE_MIN; omega

/-- Negative Control 2: Stripping `s1_int_drop` (`IR_INT_RC_GUARD`) on a `.bigInt` value
    causes a Perceus memory leak (`rcTotal` remains `1` instead of dropping to `0`). -/
theorem neg_ctrl_2_strip_rc_drop_on_bigint_leaks :
    let h0 : RcHeap := rcSet rcHeapEmpty 0 1
    let v : RtVal := .bigInt 0 (BI_SAFE_MAX + 1)
    v.wf ∧ rcTotal (rcDropVal h0 v) 2 = 0 ∧ rcTotal h0 2 = 1 ∧
      rcTotal h0 2 ≠ rcTotal (rcDropVal h0 v) 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RtVal.wf inSafeI62 BI_SAFE_MAX BI_SAFE_MIN; omega
  · decide
  · decide
  · decide

/-- Negative Control 3: Sorting a switch chain with duplicate keys (bypassing `!wk.dup` in `walk_chain`)
    changes first-match dispatch semantics (`10 ≠ 20`). -/
theorem neg_ctrl_3_duplicate_switch_keys_sort_breaks_first_match :
    let csOrig : List SwitchCase := [{ key := 5, target := 10 }, { key := 5, target := 20 }]
    let csSwap : List SwitchCase := [{ key := 5, target := 20 }, { key := 5, target := 10 }]
    ¬ KeysDistinct csOrig ∧
      evalLinearSwitch csOrig 99 5 ≠ evalLinearSwitch csSwap 99 5 := by
  refine ⟨?_, by decide⟩
  intro hdist
  rcases hdist with ⟨hne, _⟩
  exact hne { key := 5, target := 20 } (List.Mem.head _) rfl

/-- Negative Control 4: Lowering a dense switch to `buildDenseInner` WITHOUT the unsigned `rangeGuard`
    misdispatches out-of-range scrutinee `99` to target `13` instead of `defaultTarget = 999`. -/
theorem neg_ctrl_4_dense_switch_without_range_guard_misdispatches :
    let tgts : List Nat := [10, 11, 12, 13]
    evalSwTree (buildDenseInner 0 tgts 999) 99 = 13 ∧
      evalLinearSwitch (mkContigCases 0 tgts) 999 99 = 999 ∧
      evalSwTree (buildDenseInner 0 tgts 999) 99 ≠ evalLinearSwitch (mkContigCases 0 tgts) 999 99 := by
  simp [buildDenseInner, evalSwTree, evalLinearSwitch, mkContigCases]

/-- Negative Control 5: Omitting overlapping-store conflict pruning (`stlfPruneConflicts`)
    causes STLF to forward stale bytes `[1,2,3,4,5,6,7,8]` after an overlapping 4-byte store
    at offset `4` overwrites the upper half with `[99,99,99,99]`. -/
theorem neg_ctrl_5_stlf_without_overlap_prune_reads_stale_bytes :
    let m0 : ByteMem := fun _ => 0
    let m1 := writeBytes m0 100 [1, 2, 3, 4, 5, 6, 7, 8]
    let m2 := writeBytes m1 104 [99, 99, 99, 99]
    byteRangesOverlap 4 4 0 8 = true ∧
      readBytes m2 100 8 = [1, 2, 3, 4, 99, 99, 99, 99] ∧
      readBytes m2 100 8 ≠ [1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

/-- Negative Control 6: Forwarding a heap-reference store across an `rcDrop` call without
    clearing the STLF table violates Perceus RC liveness (`rcGet heap 0 = 0`, use-after-free!). -/
theorem neg_ctrl_6_stlf_across_rc_drop_barrier_exposes_freed_handle :
    let h0 : RcHeap := rcSet rcHeapEmpty 0 1
    let h1 := rcDropVal h0 (.heapObj 0 42)
    let e : StlfEntry := {
      base := 0, offset := 0, width := .w8, valId := 1,
      aliasId := 1, physLoc := 0, heapAddr := some 0
    }
    rcGet h0 0 = 1 ∧ rcGet h1 0 = 0 ∧ ¬ (0 < rcGet h1 0) ∧ e.heapAddr = some 0 := by
  decide

/-- Negative Control 7: Post-regalloc STLF without `stlfPruneClobbered` forwards a corrupted
    physical register value `[77,77,77,77,77,77,77,77]` after `physLoc = 2` is overwritten! -/
theorem neg_ctrl_7_stlf_without_phys_clobber_prune_forwards_corrupted_reg :
    let origVal : List Nat := [10, 20, 30, 40, 50, 60, 70, 80]
    let clobVal : List Nat := [77, 77, 77, 77, 77, 77, 77, 77]
    let phys0 : Nat → List Nat := updateMap (fun _ => []) 2 origVal
    let phys1 : Nat → List Nat := updateMap phys0 2 clobVal
    let e : StlfEntry := {
      base := 0, offset := 0, width := .w8, valId := 1,
      aliasId := 1, physLoc := 2, heapAddr := none
    }
    stlfPruneClobbered [e] (some 2) false = [] ∧
      phys0 e.physLoc = origVal ∧ phys1 e.physLoc = clobVal ∧
      phys1 e.physLoc ≠ origVal := by
  decide

/-- Negative Control 8: Treating distinct base registers with unknown alias (`alias = 0`)
    as non-aliasing causes stale forwarding when both bases point to concrete address `100`. -/
theorem neg_ctrl_8_stlf_unknown_alias_distinct_bases_misforwards :
    let m0 : ByteMem := fun _ => 0
    let m1 := writeBytes m0 100 [1, 2, 3, 4, 5, 6, 7, 8]
    let m2 := writeBytes m1 100 [9, 8, 7, 6, 5, 4, 3, 2]
    basesMayAlias 0 0 1 0 = true ∧
      storeConflictsEntry 1 0 .w8 0 0 0 .w8 0 = true ∧
      readBytes m2 100 8 ≠ readBytes m1 100 8 := by
  decide


/-! ============================================================================
    Part 7: Executable Finite-State Kernel Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Witness 1: Concrete 2D counted loop (`rows = 4, cols = 5`) bounds check, `i62` safety,
    static comparison folding (`evalStaticScmp`), and SmallInt `rcDupVal`/`rcDropVal` elision. -/
theorem witness_1_2d_loop_bounds_and_rc_elision :
    let idxIv := addIv (mulIv (.bounded 0 3) (constIv 5)) (.bounded 0 4)
    let narrowed := applyGuards idxIv [.uBelow 19]
    let h0 : RcHeap := rcSet rcHeapEmpty 0 3
    narrowed = .bounded 0 19 ∧
      narrowed.isSafeI62 = true ∧
      evalStaticScmp .lt 0 19 20 20 = some true ∧
      evalStaticScmp .ge 0 19 0 0 = some true ∧
      rcTotal (rcDropVal (rcDupVal h0 (.smallInt 17)) (.smallInt 17)) 2 = rcTotal h0 2 := by
  decide

/-- Witness 2: 6-way dense switch `[10..15]` lowered to unsigned `rangeGuard` + `buildDenseInner`
    matches linear dispatch identically on every key in `[8..17]` (both misses and hits). -/
theorem witness_2_dense_jump_table_6way_exact :
    let tgts : List Nat := [100, 101, 102, 103, 104, 105]
    let linear := mkContigCases 10 tgts
    let denseTree := buildDenseTree 10 tgts 999
    let testKeys : List Int := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    testKeys.map (evalSwTree denseTree) = testKeys.map (evalLinearSwitch linear 999) ∧
      testKeys.map (evalDenseJumpTable { lo := 10, targets := tgts, defaultTarget := 999 }) =
        testKeys.map (evalLinearSwitch linear 999) := by
  simp [buildDenseTree, buildDenseInner, evalSwTree, evalLinearSwitch, evalDenseJumpTable, mkContigCases]

/-- Witness 3: 7-way sparse switch `[-100, -5, 0, 7, 42, 99, 1000]` lowered to `buildSparseTree`
    matches linear dispatch identically on 12 hit/miss test keys with depth `≤ 4`. -/
theorem witness_3_sparse_binary_tree_7way_exact :
    let cs : List SwitchCase := [
      { key := -100, target := 1 }, { key := -5, target := 2 },
      { key := 0, target := 3 },    { key := 7, target := 4 },
      { key := 42, target := 5 },   { key := 99, target := 6 },
      { key := 1000, target := 7 }
    ]
    let tree := buildSparseTree cs 999
    let testKeys : List Int := [-200, -100, -50, -5, 0, 1, 7, 42, 50, 99, 1000, 2000]
    tree.depth ≤ 4 ∧
      testKeys.map (evalSwTree tree) = testKeys.map (evalLinearSwitch cs 999) := by
  simp [buildSparseTree, SwTree.depth, evalSwTree, evalLinearSwitch]

/-- Witness 4: Concrete multi-width (`w8`, `w4`, `w1`) straight-line STLF trace showing:
    exact forwarding hit on base 0 offset 0 (`w8`), disjoint-alias store on base 1 preserving
    base 0's entry, and overlapping `w4` store at base 0 offset 4 pruning the `w8` entry! -/
theorem witness_4_stlf_multiwidth_forward_and_prune :
    let e0 : StlfEntry := {
      base := 0, offset := 0, width := .w8, valId := 1,
      aliasId := 1, physLoc := 0, heapAddr := none
    }
    let e1 : StlfEntry := {
      base := 1, offset := 0, width := .w1, valId := 2,
      aliasId := 2, physLoc := 1, heapAddr := none
    }
    let e2 : StlfEntry := {
      base := 0, offset := 4, width := .w4, valId := 3,
      aliasId := 1, physLoc := 3, heapAddr := none
    }
    let t1 := stlfRecordStore stlfEmptyTable e0
    let t2 := stlfRecordStore t1 e1
    let t3 := stlfRecordStore t2 e2
    stlfLookupLoad t1 0 0 .w8 = some e0 ∧
      stlfLookupLoad t2 0 0 .w8 = some e0 ∧
      stlfLookupLoad t2 1 0 .w1 = some e1 ∧
      stlfLookupLoad t3 0 0 .w8 = none ∧
      stlfLookupLoad t3 0 4 .w4 = some e2 ∧
      stlfLookupLoad t3 1 0 .w1 = some e1 := by
  decide

/-- Witness 5: Concrete post-regalloc STLF + Perceus RC-barrier stream verifying exact agreement
    of `execStlfStreamOpt` and `execStlfStreamUnopt` on final memory bytes, registers, and `RcHeap`. -/
theorem witness_5_stlf_rc_barrier_and_clobber_safety :
    let env : AliasEnv := {
      baseAddr := fun b => if b == 0 then 100 else 200
      baseAlias := fun b => b + 1
      objCap := 64
    }
    let v1 : List Nat := [11, 22, 33, 44, 55, 66, 77, 88]
    let st0 : StlfMachState := {
      mem := fun _ => 0
      regs := updateMap (fun _ => []) 1 v1
      phys := updateMap (fun _ => []) 3 v1
      heap := rcSet rcHeapEmpty 0 2
    }
    let prog : List StlfInstr := [
      .store 0 0 .w8 1 3 (some 0),
      .load 2 6 0 0 .w8,
      .rcDrop (.heapObj 0 1),
      .load 4 7 0 0 .w8
    ]
    let resOpt := (execStlfStreamOpt env st0 stlfEmptyTable prog).1
    let resUnopt := execStlfStreamUnopt env st0 prog
    resOpt.regs 2 = resUnopt.regs 2 ∧
      resOpt.regs 4 = resUnopt.regs 4 ∧
      resOpt.regs 2 = v1 ∧
      resOpt.regs 4 = v1 ∧
      rcGet resOpt.heap 0 = 1 ∧
      rcGet resUnopt.heap 0 = 1 ∧
      readBytes resOpt.mem 100 8 = readBytes resUnopt.mem 100 8 := by
  decide

/-- Witness 6: Concrete end-to-end execution of the unified 3-stage `V19aProgram` pipeline
    (Range/RC elision + 4-way Switch binary dispatch + STLF store-load-drop-load stream)
    confirming bit-for-bit equality of `evalV19aOpt` and `evalV19aUnopt`. -/
theorem witness_6_unified_v19a_pipeline_end_to_end :
    let env : AliasEnv := {
      baseAddr := fun b => if b == 0 then 64 else 128
      baseAlias := fun b => b + 1
      objCap := 32
    }
    let v1 : List Nat := [1, 2, 3, 4]
    let st0 : StlfMachState := {
      mem := fun _ => 0
      regs := updateMap (fun _ => []) 1 v1
      phys := updateMap (fun _ => []) 3 v1
      heap := rcSet rcHeapEmpty 0 1
    }
    let prog : V19aProgram := {
      cryptosafe := false
      lhsIv := .bounded 0 15
      guards := [.sHi 10]
      cmpOp := .lt
      rhsIv := .bounded 12 20
      swCases := [
        { key := 0, target := 10 }, { key := 3, target := 20 },
        { key := 7, target := 30 }, { key := 10, target := 40 }
      ]
      swDefault := 99
      stlfProg := [
        .store 0 0 .w4 1 3 none,
        .load 2 6 0 0 .w4
      ]
    }
    let rOpt := evalV19aOpt prog 7 15 (.smallInt 7) env st0
    let rUnopt := evalV19aUnopt prog 7 15 (.smallInt 7) env st0
    rOpt.cmpOut = true ∧ rUnopt.cmpOut = true ∧
      rOpt.swTarget = 30 ∧ rUnopt.swTarget = 30 ∧
      rOpt.finalState.regs 2 = v1 ∧ rUnopt.finalState.regs 2 = v1 ∧
      rcTotal rOpt.finalState.heap 2 = 1 ∧ rcTotal rUnopt.finalState.heap 2 = 1 := by
  simp [evalV19aOpt, evalV19aUnopt, applyGuards, narrowByGuard, Interval.isSafeI62,
        inSafeI62RangeBool, evalStaticScmp, evalCmpConcrete, buildSparseTree, evalSwTree,
        evalLinearSwitch, execStlfStreamOpt, execStlfStreamUnopt, execStlfOpt, execStlfUnopt,
        stlfRecordStore, stlfPruneConflicts, stlfPutSlot, stlfLookupLoad, stlfEmptyTable,
        stlfPruneClobbered, updateMap, rcDropVal, rcDupVal, rcTotal, rcSet, rcHeapEmpty,
        readBytes, writeBytes, StlfWidth.toNat, STLF_MAX_SLOTS, BI_SAFE_MIN, BI_SAFE_MAX]
  decide

end ZedVerify.RangeRcSwitchStlfSound


/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.applyGuards_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.applyGuards_sound

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.evalStaticScmp_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.evalStaticScmp_sound

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.elide_int_rc_guard_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.elide_int_rc_guard_sound

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.evalDenseJumpTable_eq_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.evalDenseJumpTable_eq_linear

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.evalSwTree_buildSparseTree_eq_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.evalSwTree_buildSparseTree_eq_linear

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.evalSwTree_buildDenseTree_eq_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.evalSwTree_buildDenseTree_eq_linear

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.stlf_lookup_load_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.stlf_lookup_load_sound

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.stlf_stream_exec_bisim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.stlf_stream_exec_bisim

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.v19a_range_rc_switch_stlf_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.v19a_range_rc_switch_stlf_master_soundness

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.v19a_fail_closed_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.v19a_fail_closed_master_soundness

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.neg_ctrl_1_elide_unchecked_overflow_outside_i62' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.neg_ctrl_1_elide_unchecked_overflow_outside_i62

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.neg_ctrl_6_stlf_across_rc_drop_barrier_exposes_freed_handle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.neg_ctrl_6_stlf_across_rc_drop_barrier_exposes_freed_handle

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.witness_2_dense_jump_table_6way_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.witness_2_dense_jump_table_6way_exact

/--
info: 'ZedVerify.RangeRcSwitchStlfSound.witness_6_unified_v19a_pipeline_end_to_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RangeRcSwitchStlfSound.witness_6_unified_v19a_pipeline_end_to_end
