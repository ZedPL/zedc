/-
  Wave 61 — Stage 1 `CLAUDE_AUDIT S66`: Fail-Closed Per-Field Secret Taint &
  `field_facets` Join Across Tuples, `match`, Record Patterns, Lambdas, and Depth Cap
  (`verify/lean/Stage1S66FailClosedFieldFacetJoinSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 model proof of the Stage 1 compiler
  pass/invariant for `CLAUDE_AUDIT S66`, directly aligned with the real Zed
  Stage 1 implementation across:
    - `zed/selfhost/stage1_driver/static_taint_pure_ext2.zed`
      (`FacetRes`, `join_taint`, `merge_two_facets`, `merge_field_facets`,
       `field_facets_any_taint`),
    - `zed/selfhost/stage1_driver/static_taint_infer_aux.zed`
      (`combine_if_res`, `combine_field_res`, `finish_loop_fields`),
    - `zed/selfhost/stage1_driver/static_ext_elem_aux.zed`
      (`init_match_acc`, `step_match_acc`, `finish_match_acc`,
       `combine_seq_res_cx`, `finish_lam_res`, `finish_cb_lam`,
       `finish_loop_res`, `combine_index_res`),
    - `zed/selfhost/stage1_driver/static_ext_elem.zed`
      (`infer_loop`, `infer_ctrl`; former helpers infer_e_list, infer_match were removed/refactored),
    - `zed/selfhost/stage1_driver/static_taint_tables.zed`
      (`bind_pat_facet_env`; former load_env_field_facets was removed/refactored),
    - `zed/selfhost/stage1_driver/static_taint_pure_ext.zed`
      (`check_callable_taint`),
    - `zed/selfhost/stage1_driver/static_taint_cs_interproc.zed` (`store_env_field_facets`).

  Pure Lean 4 core (`Init` only — zero Mathlib, zero external dependencies,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`,
  zero `native_decide`, zero `implemented_by`, zero `extern`).

  Formalized components & main results:
  1. Taint lattice (`clean < tainted < secret`) with full algebraic laws.
  2. Recursive `FacetRes` with separated `(valTaint, elemTaint, lamTaint)` and
     per-field `fieldFacets`, total taint collapse (`totalTaint`, `allFieldTaint`),
     fail-closed depth cap (`MAX_DEPTH = 4`, `capDepth`), fail-closed
     `fieldFacetsAnyTaintFC`, and fail-closed `mergeFacetsFC`.
  3. Complete expression, pattern, record, tuple, `if`, `match`, lambda,
     application, array, and loop IR with step-counted big-step concrete
     operational semantics (`CVal`, `EvalN`, `matchPat`) and step-indexed
     observational / low-equivalence logical relation (`ObsEq`, `LowEquiv`).
  4. Fail-closed S66 abstract interpreter (`inferExpr`, `bindPatFC`,
     `patTestTaint`, `finishMatchFC`, `finishLamFC`, `finishTupFC`,
     `combineFieldResFC`, `inferLoopSteps`) where every non-field-preserving
     boundary joins all `field_facets` into `valTaint`/`elemTaint`/`lamTaint`,
     and nesting > 4 hoists deep taint into the depth-4 ancestor rather than
     dropping it.
  5. Positive soundness & semantic non-interference theorems:
     - `capDepth_totalTaint_eq` & `capDepth_depth_le`: zero taint loss at depth > 4.
     - `allFieldTaint_le_anyTaintFC`: fail-closed scan never under-approximates.
     - `mergeFacetsFC_depth_le` & `lowEquiv_mergeFacetsFC_left/right`: branch merge soundness.
     - `evalN_noninterference`: two-execution semantic non-interference across
       records, nested fields, tuples, `if`, `match`, record/tuple patterns,
       lambdas, applications, arrays, and loops.
     - `public_sink_noninterference` & `callable_return_noninterference`:
       any expression accepted at a public sink (`sinkSafe` / `callableReturnSafeFC`)
       evaluates to identical concrete `Nat` scalars across arbitrary changes to
       secret inputs or secret fields at any depth (including depth > 4).
     - `loop_disjoint_public_field_precision`: disjoint public fields and `.len`
       of secret-element arrays in loops remain `.clean` (zero false positives),
       while crossing any non-field-preserving boundary fails closed.
  6. Negative counterexample theorems proving all 5 bug classes are ruled out:
     - Bug 1 (Tuples): `infer_e_list` dropping `field_facets` leaks secret field.
     - Bug 2 (`match`): `finish_match_acc` clearing `field_facets` leaks secret field.
     - Bug 3 (Record patterns): `bind_pat_facet_env` ignoring `sr.field_facets` leaks.
     - Bug 4 (Lambdas): `finish_lam_res` dropping `br.field_facets` leaks secret field.
     - Bug 5 (Depth cap > 4): `merge_field_facets` & `field_facets_any_taint`
       returning empty / clean at `depth <= 0` leak depth-5 secret field.
-/

namespace ZedVerify.Stage1S66FailClosedFieldFacetJoinSound

/-! ## 1. Taint Lattice (`clean < tainted < secret`) -/

inductive Taint where
  | clean
  | tainted
  | secret
  deriving DecidableEq, Repr

def Taint.rank : Taint → Nat
  | .clean   => 0
  | .tainted => 1
  | .secret  => 2

def Taint.le (a b : Taint) : Prop := a.rank ≤ b.rank

instance : LE Taint where le := Taint.le

instance (a b : Taint) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-  Mirrors `join_taint` in `static_taint_pure_ext2.zed:182`. -/
def Taint.join : Taint → Taint → Taint
  | .secret, _ | _, .secret => .secret
  | .tainted, _ | _, .tainted => .tainted
  | .clean, .clean => .clean

theorem taint_le_refl (a : Taint) : a ≤ a := Nat.le_refl _

theorem taint_le_trans {a b c : Taint} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

theorem taint_le_antisymm {a b : Taint} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h1 h2; decide)

theorem taint_clean_le (a : Taint) : Taint.clean ≤ a := by
  cases a <;> decide

theorem taint_le_secret (a : Taint) : a ≤ Taint.secret := by
  cases a <;> decide

theorem taint_le_clean_iff {a : Taint} : a ≤ .clean ↔ a = .clean := by
  cases a <;> decide

theorem taint_join_comm (a b : Taint) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem taint_join_assoc (a b c : Taint) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taint_join_idemp (a : Taint) : a.join a = a := by
  cases a <;> rfl

theorem taint_join_clean_left (a : Taint) : Taint.clean.join a = a := by
  cases a <;> rfl

theorem taint_join_clean_right (a : Taint) : a.join Taint.clean = a := by
  cases a <;> rfl

theorem taint_secret_absorbing (a : Taint) :
    a.join .secret = .secret ∧ Taint.secret.join a = .secret := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem taint_le_join_left (a b : Taint) : a ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem taint_le_join_right (a b : Taint) : b ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem taint_join_lub {a b c : Taint} : a.join b ≤ c ↔ (a ≤ c ∧ b ≤ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem taint_join_eq_clean_iff {a b : Taint} :
    a.join b = .clean ↔ (a = .clean ∧ b = .clean) := by
  cases a <;> cases b <;> decide

theorem taint_join_mono {a₁ a₂ b₁ b₂ : Taint} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    first | decide | (exfalso; revert ha hb; decide)

/-! ## 2. `FacetRes` with Per-Field `field_facets` and Depth Cap (`MAX_DEPTH = 4`) -/

abbrev FieldId := Nat
abbrev VarId   := Nat

/-  Stage 1 maximum per-field facet nesting depth (`merge_field_facets`, `load_env_field_facets`,
    `store_env_field_facets`, `field_facets_any_taint` all pass `depth = 4`). -/
def MAX_DEPTH : Nat := 4

/-- Recursive `FacetRes` mirroring `struct FacetRes` in `static_taint_pure_ext2.zed:30`. -/
inductive FacetRes where
  | mk (valTaint : Taint) (elemTaint : Taint) (lamTaint : Taint)
       (fieldFacets : List (FieldId × FacetRes))

def FacetRes.valTaint : FacetRes → Taint
  | .mk vt _ _ _ => vt

def FacetRes.elemTaint : FacetRes → Taint
  | .mk _ et _ _ => et

def FacetRes.lamTaint : FacetRes → Taint
  | .mk _ _ lt _ => lt

def FacetRes.fieldFacets : FacetRes → List (FieldId × FacetRes)
  | .mk _ _ _ ff => ff

/-- Mirrors `empty_facet_res()` in `static_taint_pure_ext2.zed:41`. -/
def FacetRes.clean : FacetRes := .mk .clean .clean .clean []

/-- Flat (field-free) `FacetRes` with given `(valTaint, elemTaint)`. -/
def FacetRes.ofFlat (vt et : Taint) : FacetRes := .mk vt et .clean []

/-- Flat scalar `FacetRes` with given `valTaint`. -/
def FacetRes.ofScalar (vt : Taint) : FacetRes := .mk vt .clean .clean []

/-- Lookup a field in a `fieldFacets` association list. -/
def lookupFF : List (FieldId × FacetRes) → FieldId → Option FacetRes
  | [], _ => none
  | (k, v) :: rest, fid => if k == fid then some v else lookupFF rest fid

def FacetRes.lookupField (r : FacetRes) (fid : FieldId) : Option FacetRes :=
  lookupFF r.fieldFacets fid

/- Structural size of `FacetRes` and `fieldFacets` list (for well-founded induction).  -/
mutual
def FacetRes.size : FacetRes → Nat
  | .mk _ _ _ ff => 1 + listFFSize ff

def listFFSize : List (FieldId × FacetRes) → Nat
  | [] => 0
  | (_, r) :: rest => 1 + r.size + listFFSize rest
end

theorem lookupFF_size_lt : ∀ (ff : List (FieldId × FacetRes)) (fid : FieldId) (r : FacetRes),
    lookupFF ff fid = some r → r.size < 1 + listFFSize ff
  | [], _, _, h => by simp [lookupFF] at h
  | (_, v) :: rest, fid, r, h => by
      simp only [lookupFF] at h
      split at h
      · cases h
        simp only [listFFSize]
        omega
      · have ih := lookupFF_size_lt rest fid r h
        simp only [listFFSize]
        omega

/-  Nesting depth of `FacetRes` (`0` iff `fieldFacets = []`).  -/
mutual
def FacetRes.depth : FacetRes → Nat
  | .mk _ _ _ [] => 0
  | .mk _ _ _ ff => 1 + listFFDepth ff

def listFFDepth : List (FieldId × FacetRes) → Nat
  | [] => 0
  | (_, r) :: rest => Nat.max r.depth (listFFDepth rest)
end

/-  Ground-truth total taint anywhere in `FacetRes` (unbounded over all nested `fieldFacets`).  -/
mutual
def FacetRes.totalTaint : FacetRes → Taint
  | .mk vt et lt ff => ((vt.join et).join lt).join (allFieldTaint ff)

def allFieldTaint : List (FieldId × FacetRes) → Taint
  | [] => .clean
  | (_, r) :: rest => r.totalTaint.join (allFieldTaint rest)
end

theorem valTaint_le_totalTaint (r : FacetRes) : r.valTaint ≤ r.totalTaint := by
  cases r with
  | mk vt et lt ff =>
    simp only [FacetRes.valTaint, FacetRes.totalTaint]
    exact taint_le_trans (taint_le_trans (taint_le_join_left vt et) (taint_le_join_left _ lt))
      (taint_le_join_left _ _)

theorem elemTaint_le_totalTaint (r : FacetRes) : r.elemTaint ≤ r.totalTaint := by
  cases r with
  | mk vt et lt ff =>
    simp only [FacetRes.elemTaint, FacetRes.totalTaint]
    exact taint_le_trans (taint_le_trans (taint_le_join_right vt et) (taint_le_join_left _ lt))
      (taint_le_join_left _ _)

theorem lamTaint_le_totalTaint (r : FacetRes) : r.lamTaint ≤ r.totalTaint := by
  cases r with
  | mk vt et lt ff =>
    simp only [FacetRes.lamTaint, FacetRes.totalTaint]
    exact taint_le_trans (taint_le_join_right _ lt) (taint_le_join_left _ _)

theorem allFieldTaint_le_totalTaint (r : FacetRes) : allFieldTaint r.fieldFacets ≤ r.totalTaint := by
  cases r with
  | mk vt et lt ff =>
    simp only [FacetRes.fieldFacets, FacetRes.totalTaint]
    exact taint_le_join_right _ _

theorem lookupFF_totalTaint_le : ∀ (ff : List (FieldId × FacetRes)) (fid : FieldId) (r : FacetRes),
    lookupFF ff fid = some r → r.totalTaint ≤ allFieldTaint ff
  | [], _, _, h => by simp [lookupFF] at h
  | (_, v) :: rest, fid, r, h => by
      simp only [lookupFF] at h
      split at h
      · cases h
        exact taint_le_join_left _ _
      · exact taint_le_trans (lookupFF_totalTaint_le rest fid r h) (taint_le_join_right _ _)

theorem totalTaint_clean_iff (r : FacetRes) :
    r.totalTaint = .clean ↔
      (r.valTaint = .clean ∧ r.elemTaint = .clean ∧ r.lamTaint = .clean ∧
        allFieldTaint r.fieldFacets = .clean) := by
  cases r with
  | mk vt et lt ff =>
    simp only [FacetRes.totalTaint, FacetRes.valTaint, FacetRes.elemTaint,
      FacetRes.lamTaint, FacetRes.fieldFacets, taint_join_eq_clean_iff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-  Fail-closed collapse of `fieldFacets` into `(valTaint, elemTaint)` (preserves
    outer-vs-element separation when `fieldFacets = []`, used at depth cap 0). -/
def FacetRes.collapse (r : FacetRes) : FacetRes :=
  let ft := allFieldTaint r.fieldFacets
  .mk (r.valTaint.join ft) (r.elemTaint.join ft) r.lamTaint []

/-- Fail-closed full collapse of `valTaint`, `elemTaint`, and `fieldFacets` into flat taint
    (used when extracting an element from a tuple or an untracked record field). -/
def FacetRes.collapseFull (r : FacetRes) : FacetRes :=
  let t := (r.valTaint.join r.elemTaint).join (allFieldTaint r.fieldFacets)
  .mk t t r.lamTaint []

theorem collapse_totalTaint_eq (r : FacetRes) : r.collapse.totalTaint = r.totalTaint := by
  cases r with
  | mk vt et lt ff =>
    simp only [FacetRes.collapse, FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint,
      FacetRes.fieldFacets, FacetRes.totalTaint, allFieldTaint, taint_join_clean_right]
    cases vt <;> cases et <;> cases lt <;> cases (allFieldTaint ff) <;> rfl

/- Fail-closed depth cap (`capDepth d r`): truncates `fieldFacets` at depth `d`,
    hoisting all taint from any truncated subtree into `valTaint` and `elemTaint`.  -/
mutual
def capDepth : Nat → FacetRes → FacetRes
  | 0, r => r.collapse
  | d + 1, .mk vt et lt ff => .mk vt et lt (capDepthList d ff)

def capDepthList : Nat → List (FieldId × FacetRes) → List (FieldId × FacetRes)
  | _, [] => []
  | d, (k, r) :: rest => (k, capDepth d r) :: capDepthList d rest
end

theorem lookupFF_capDepthList (d : Nat) (l : List (FieldId × FacetRes)) (fid : FieldId) :
    lookupFF (capDepthList d l) fid = (lookupFF l fid).map (capDepth d) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k v =>
      simp only [capDepthList, lookupFF]
      split
      · rfl
      · exact ih

theorem capDepth_totalTaint_eq_aux :
    (∀ (d : Nat) (r : FacetRes), (capDepth d r).totalTaint = r.totalTaint) ∧
    (∀ (d : Nat) (ff : List (FieldId × FacetRes)),
      allFieldTaint (capDepthList d ff) = allFieldTaint ff) := by
  refine ⟨?_, ?_⟩
  · intro d
    induction d with
    | zero =>
      intro r
      simpa [capDepth] using collapse_totalTaint_eq r
    | succ d ih =>
      intro r
      cases r with
      | mk vt et lt ff =>
        have hlist : ∀ l, allFieldTaint (capDepthList d l) = allFieldTaint l := by
          intro l
          induction l with
          | nil => rfl
          | cons hd tl ihtl =>
            cases hd with
            | mk _ v =>
              simp only [capDepthList, allFieldTaint, ih v, ihtl]
        simp only [capDepth, FacetRes.totalTaint, hlist]
  · intro d ff
    induction d generalizing ff with
    | zero =>
      induction ff with
      | nil => rfl
      | cons hd tl ihtl =>
        cases hd with
        | mk _ v =>
          simp only [capDepthList, allFieldTaint, capDepth, collapse_totalTaint_eq, ihtl]
    | succ d ihd =>
      induction ff with
      | nil => rfl
      | cons hd tl ihtl =>
        cases hd with
        | mk _ v =>
          cases v with
          | mk vt et lt sub =>
            simp only [capDepthList, allFieldTaint, capDepth, FacetRes.totalTaint, ihd sub, ihtl]

/-  Theorem: Fail-closed depth truncation preserves exact `totalTaint` (zero taint loss!). -/
theorem capDepth_totalTaint_eq (d : Nat) (r : FacetRes) :
    (capDepth d r).totalTaint = r.totalTaint :=
  capDepth_totalTaint_eq_aux.1 d r

/-- Theorem: `capDepth d r` strictly enforces `depth ≤ d`. -/
theorem capDepth_depth_le (d : Nat) : ∀ (r : FacetRes), (capDepth d r).depth ≤ d := by
  induction d with
  | zero =>
    intro r
    cases r with
    | mk vt et lt ff =>
      simp only [capDepth, FacetRes.collapse, FacetRes.depth]
      exact Nat.le_refl 0
  | succ d ih =>
    intro r
    cases r with
    | mk vt et lt ff =>
      have hlist : ∀ l, listFFDepth (capDepthList d l) ≤ d := by
        intro l
        induction l with
        | nil => exact Nat.zero_le d
        | cons hd tl ihtl =>
          cases hd with
          | mk _ v =>
            simp only [capDepthList, listFFDepth]
            exact Nat.max_le.mpr ⟨ih v, ihtl⟩
      simp only [capDepth]
      cases hff : capDepthList d ff with
      | nil =>
        simp only [FacetRes.depth]
        exact Nat.zero_le (d + 1)
      | cons hd tl =>
        simp only [FacetRes.depth]
        have := hlist ff
        rw [hff] at this
        omega

/-- Fail-closed bounded field-taint scanner (fixes `field_facets_any_taint` in
    `static_taint_pure_ext2.zed:82`): when `depth = 0` and `ff` is non-empty,
    returns `.secret` instead of `.clean`! -/
def fieldFacetsAnyTaintFC : Nat → List (FieldId × FacetRes) → Taint
  | _, [] => .clean
  | 0, _ :: _ => .secret
  | d + 1, (_, r) :: rest =>
      ((r.valTaint.join r.elemTaint).join r.lamTaint).join
        ((fieldFacetsAnyTaintFC d r.fieldFacets).join (fieldFacetsAnyTaintFC (d + 1) rest))

/-- Theorem: Fail-closed `fieldFacetsAnyTaintFC` ALWAYS over-approximates `allFieldTaint`
    for ANY depth `d` (even when nesting exceeds `MAX_DEPTH = 4`). -/
theorem allFieldTaint_le_anyTaintFC (d : Nat) :
    ∀ (ff : List (FieldId × FacetRes)), allFieldTaint ff ≤ fieldFacetsAnyTaintFC d ff := by
  induction d with
  | zero =>
    intro ff
    cases ff with
    | nil => simp [allFieldTaint, fieldFacetsAnyTaintFC, taint_le_refl]
    | cons _ _ =>
      simp only [fieldFacetsAnyTaintFC]
      exact taint_le_secret _
  | succ d ih =>
    intro ff
    induction ff with
    | nil => simp [allFieldTaint, fieldFacetsAnyTaintFC, taint_le_refl]
    | cons hd tl ihtl =>
      cases hd with
      | mk _ r =>
        cases r with
        | mk vt et lt sub =>
          simp only [allFieldTaint, FacetRes.totalTaint, fieldFacetsAnyTaintFC,
            FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint, FacetRes.fieldFacets]
          have hsub := ih sub
          have h1 : ((vt.join et).join lt).join (allFieldTaint sub) ≤
              ((vt.join et).join lt).join
                ((fieldFacetsAnyTaintFC d sub).join (fieldFacetsAnyTaintFC (d + 1) tl)) :=
            taint_join_mono (taint_le_refl _) (taint_le_trans hsub (taint_le_join_left _ _))
          have h2 : allFieldTaint tl ≤
              ((vt.join et).join lt).join
                ((fieldFacetsAnyTaintFC d sub).join (fieldFacetsAnyTaintFC (d + 1) tl)) :=
            taint_le_trans ihtl
              (taint_le_trans (taint_le_join_right _ _) (taint_le_join_right _ _))
          exact taint_join_lub.mpr ⟨h1, h2⟩

/-- Helper: adding control-flow or receiver taint `t` onto `valTaint` and `elemTaint`. -/
def FacetRes.taintWith (t : Taint) (r : FacetRes) : FacetRes :=
  .mk (t.join r.valTaint) (t.join r.elemTaint) r.lamTaint r.fieldFacets

theorem mem_listFF_size_lt : ∀ (ff : List (FieldId × FacetRes)) (k : FieldId) (fx : FacetRes),
    (k, fx) ∈ ff → fx.size < 1 + listFFSize ff
  | [], _, _, h => by cases h
  | (_, _) :: tl, k, fx, h => by
      simp only [listFFSize]
      cases h with
      | head => omega
      | tail _ htl => have := mem_listFF_size_lt tl k fx htl; omega

/-- Unbounded recursive merge of two `FacetRes` values (preserving all fields). -/
def mergeUnbounded (x y : FacetRes) : FacetRes :=
  match x, y with
  | .mk vx ex lx ffx, .mk vy ey ly ffy =>
    let fromX := ffx.attach.map fun ⟨(k, fx), hmem⟩ =>
      (k, match hlk : lookupFF ffy k with
          | some fy =>
            have _h1 : fx.size < 1 + listFFSize ffx := mem_listFF_size_lt ffx k fx hmem
            have _h2 : fy.size < 1 + listFFSize ffy := lookupFF_size_lt ffy k fy hlk
            mergeUnbounded fx fy
          | none => fx.taintWith (vy.join ey))
    let fromY := ffy.filterMap fun (k, fy) =>
      match lookupFF ffx k with
      | some _ => none
      | none   => some (k, fy.taintWith (vx.join ex))
    .mk (vx.join vy) (ex.join ey) (lx.join ly) (fromX ++ fromY)
termination_by x.size + y.size
decreasing_by
  simp_wf
  simp only [FacetRes.size]
  omega

/-- Fail-closed merge with depth cap `d` (used by `if` and loop updates). -/
def mergeFacetsFC (d : Nat) (x y : FacetRes) : FacetRes :=
  capDepth d (mergeUnbounded x y)

theorem mergeFacetsFC_depth_le (d : Nat) (x y : FacetRes) :
    (mergeFacetsFC d x y).depth ≤ d :=
  capDepth_depth_le d (mergeUnbounded x y)

theorem lookupFF_append (l1 l2 : List (FieldId × FacetRes)) (fid : FieldId) :
    lookupFF (l1 ++ l2) fid =
      match lookupFF l1 fid with
      | some v => some v
      | none   => lookupFF l2 fid := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk _ _ =>
      simp only [List.cons_append, lookupFF]
      split
      · rfl
      · exact ih

theorem lookupFF_map (f : FieldId → FacetRes → FacetRes) (l : List (FieldId × FacetRes))
    (fid : FieldId) :
    lookupFF (l.map fun p => (p.1, f p.1 p.2)) fid =
      (lookupFF l fid).map (f fid) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k v =>
      simp only [List.map_cons, lookupFF]
      cases h : (k == fid) with
      | true =>
        have hk : k = fid := beq_iff_eq.mp h
        subst hk
        rfl
      | false =>
        exact ih

theorem lookupFF_attach_map (l : List (FieldId × FacetRes))
    (f : (p : FieldId × FacetRes) → p ∈ l → FacetRes)
    (g : FieldId → FacetRes → FacetRes)
    (heq : ∀ p (h : p ∈ l), f p h = g p.1 p.2)
    (fid : FieldId) :
    lookupFF (l.attach.map fun ⟨p, h⟩ => (p.1, f p h)) fid =
      (lookupFF l fid).map (g fid) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k v =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, lookupFF]
      cases h : (k == fid) with
      | true =>
        have hk : k = fid := beq_iff_eq.mp h
        subst hk
        simp only [↓reduceIte, Option.map_some, heq (k, v) (List.Mem.head _)]
      | false =>
        exact ih (fun p hp => f p (List.Mem.tail _ hp)) (fun p hp => heq p (List.Mem.tail _ hp))

theorem lookupFF_filterMap_none (l1 l2 : List (FieldId × FacetRes))
    (g : FacetRes → FacetRes) (fid : FieldId) (hnone : lookupFF l1 fid = none) :
    lookupFF (l2.filterMap fun (k, fy) =>
      match lookupFF l1 k with
      | some _ => none
      | none   => some (k, g fy)) fid =
    (lookupFF l2 fid).map g := by
  induction l2 with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k fy =>
      simp only [List.filterMap_cons, lookupFF]
      cases hlk : lookupFF l1 k with
      | some _ =>
        cases hEq : (k == fid) with
        | true =>
          have hk : k = fid := beq_iff_eq.mp hEq
          subst hk
          rw [hnone] at hlk
          cases hlk
        | false =>
          exact ih
      | none =>
        simp only [lookupFF]
        cases hEq : (k == fid) with
        | true => rfl
        | false => exact ih

/-! ## 3. Core IR, Patterns, and Step-Counted Big-Step Concrete Semantics -/

inductive Pat where
  | wild
  | var (x : VarId)
  | recPat (fields : List (FieldId × Pat))
  | tupPat (pats : List Pat)

inductive Expr where
  | lit (n : Nat) (t : Taint)
  | var (x : VarId)
  | emptyArr (t : Taint)
  | pushArr (arr : Expr) (elem : Expr)
  | arrLen (arr : Expr)
  | arrIdx (arr : Expr) (idx : Expr)
  | add (a b : Expr)
  | record (fields : List (FieldId × Expr))
  | fieldProj (recv : Expr) (fid : FieldId)
  | tup (elems : List Expr)
  | tupIdx (recv : Expr) (i : Nat)
  | ite (cond thenE elseE : Expr)
  | matchE (scrut : Expr) (arms : List (Pat × Expr))
  | lam (param : VarId) (body : Expr)
  | app (fn : Expr) (arg : Expr)
  | letE (x : VarId) (rhs : Expr) (body : Expr)
  | loopE (cond : Expr) (inits : List (FieldId × Expr))
          (updates : List (FieldId × Expr)) (iters : Nat)

/-- Concrete untagged runtime values (no taint tags inside — non-interference is
    purely semantic over concrete `Nat` payloads!). -/
inductive CVal where
  | scalar (n : Nat)
  | arr (elems : List CVal)
  | record (fields : List (Nat × CVal))
  | tup (elems : List CVal)
  | clos (env : List (Nat × CVal)) (param : VarId) (body : Expr)

abbrev CEnv := List (VarId × CVal)
abbrev FEnv := List (VarId × FacetRes)

def lookupCEnv : CEnv → VarId → Option CVal
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupCEnv rest x

def lookupFEnv : FEnv → VarId → FacetRes
  | [], _ => FacetRes.clean
  | (k, v) :: rest, x => if k == x then v else lookupFEnv rest x

def lookupRecVal : List (FieldId × CVal) → FieldId → Option CVal
  | [], _ => none
  | (k, v) :: rest, fid => if k == fid then some v else lookupRecVal rest fid

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

theorem listGetOpt_append_singleton {α : Type} (xs : List α) (v : α) (i : Nat) :
    listGetOpt (xs ++ [v]) i =
      if i < xs.length then listGetOpt xs i
      else if i == xs.length then some v
      else none := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => rfl
  | cons hd tl ih =>
    cases i with
    | zero => simp [listGetOpt]
    | succ i =>
      simp only [List.cons_append, listGetOpt, List.length_cons, ih]
      by_cases h1 : i < tl.length
      · have h1' : i + 1 < tl.length + 1 := Nat.succ_lt_succ h1
        simp [h1, h1']
      · have h1' : ¬(i + 1 < tl.length + 1) := by omega
        by_cases h2 : i = tl.length
        · subst h2; simp [h1, h1']
        · have h2a : (i == tl.length) = false := beq_false_of_ne h2
          have h2b : (i + 1 == tl.length + 1) = false := beq_false_of_ne (by omega)
          simp [h1, h1', h2a, h2b]

theorem lookupCEnv_append (l1 l2 : CEnv) (x : VarId) :
    lookupCEnv (l1 ++ l2) x =
      match lookupCEnv l1 x with
      | some v => some v
      | none   => lookupCEnv l2 x := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk _ _ =>
      simp only [List.cons_append, lookupCEnv]
      split
      · rfl
      · exact ih

theorem lookupFEnv_append (l1 l2 : FEnv) (x : VarId) :
    lookupFEnv (l1 ++ l2) x =
      match lookupFF l1 x with
      | some v => v
      | none   => lookupFEnv l2 x := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk _ _ =>
      simp only [List.cons_append, lookupFEnv, lookupFF]
      split
      · rfl
      · exact ih

theorem lookupRecVal_eq_lookupCEnv (l : List (FieldId × CVal)) (fid : FieldId) :
    lookupRecVal l fid = lookupCEnv l fid := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk _ _ =>
      simp only [lookupRecVal, lookupCEnv]
      split
      · rfl
      · exact ih

mutual
def cvalSize : CVal → Nat
  | .scalar _ => 1
  | .arr xs => 1 + cvalListSize xs
  | .record fs => 1 + cvalFieldsSize fs
  | .tup ts => 1 + cvalListSize ts
  | .clos _ _ _ => 1

def cvalListSize : List CVal → Nat
  | [] => 0
  | v :: vs => 1 + cvalSize v + cvalListSize vs

def cvalFieldsSize : List (FieldId × CVal) → Nat
  | [] => 0
  | (_, v) :: fs => 1 + cvalSize v + cvalFieldsSize fs
end

theorem lookupRecVal_size_lt : ∀ (fs : List (FieldId × CVal)) (fid : FieldId) (v : CVal),
    lookupRecVal fs fid = some v → cvalSize v < 1 + cvalFieldsSize fs
  | [], _, _, h => by simp [lookupRecVal] at h
  | (_, hd) :: tl, fid, v, h => by
      simp only [lookupRecVal] at h
      split at h
      · cases h; simp only [cvalFieldsSize]; omega
      · have ih := lookupRecVal_size_lt tl fid v h
        simp only [cvalFieldsSize]; omega

theorem mem_cvalList_size_lt : ∀ (xs : List CVal) (v : CVal),
    v ∈ xs → cvalSize v < 1 + cvalListSize xs
  | [], _, h => by cases h
  | hd :: tl, v, h => by
      simp only [cvalListSize]
      cases h with
      | head => omega
      | tail _ htl => have ih := mem_cvalList_size_lt tl v htl; omega

theorem listGetOpt_mem {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    listGetOpt xs i = some v → v ∈ xs
  | [], _, _, h => by simp [listGetOpt] at h
  | x :: xs, 0, v, h => by simp [listGetOpt] at h; subst h; exact List.Mem.head _
  | x :: xs, i + 1, v, h => List.Mem.tail _ (listGetOpt_mem xs i v h)

/- Concrete pattern matching: binds pattern variables into `CEnv` or fails (`none`).  -/
mutual
def matchPat (ρ : CEnv) : Pat → CVal → Option CEnv
  | .wild, _ => some ρ
  | .var x, v => some ((x, v) :: ρ)
  | .recPat pfs, .record vfs => matchRecPat ρ pfs vfs
  | .tupPat ps, .tup vs => matchTupPat ρ ps vs
  | _, _ => none

def matchRecPat (ρ : CEnv) : List (FieldId × Pat) → List (FieldId × CVal) → Option CEnv
  | [], _ => some ρ
  | (fid, p) :: rest, vfs =>
    match lookupRecVal vfs fid with
    | none => none
    | some fv =>
      match matchPat ρ p fv with
      | none => none
      | some ρ' => matchRecPat ρ' rest vfs

def matchTupPat (ρ : CEnv) : List Pat → List CVal → Option CEnv
  | [], [] => some ρ
  | p :: ps, v :: vs =>
    match matchPat ρ p v with
    | none => none
    | some ρ' => matchTupPat ρ' ps vs
  | _, _ => none
end

/-  Step-counted big-step concrete operational semantics `EvalN`.  -/
mutual
inductive EvalN : Nat → CEnv → Expr → CVal → Prop where
  | lit (ρ n t) : EvalN 0 ρ (.lit n t) (.scalar n)
  | var {ρ x v} : lookupCEnv ρ x = some v → EvalN 0 ρ (.var x) v
  | emptyArr (ρ t) : EvalN 0 ρ (.emptyArr t) (.arr [])
  | pushArr {n₁ n₂ ρ a b xs v} :
      EvalN n₁ ρ a (.arr xs) → EvalN n₂ ρ b v →
      EvalN (n₁ + n₂ + 1) ρ (.pushArr a b) (.arr (xs ++ [v]))
  | arrLen {n₁ ρ a xs} :
      EvalN n₁ ρ a (.arr xs) →
      EvalN (n₁ + 1) ρ (.arrLen a) (.scalar xs.length)
  | arrIdx {n₁ n₂ ρ a i xs idx v} :
      EvalN n₁ ρ a (.arr xs) → EvalN n₂ ρ i (.scalar idx) →
      listGetOpt xs idx = some v →
      EvalN (n₁ + n₂ + 1) ρ (.arrIdx a i) v
  | add {n₁ n₂ ρ a b x y} :
      EvalN n₁ ρ a (.scalar x) → EvalN n₂ ρ b (.scalar y) →
      EvalN (n₁ + n₂ + 1) ρ (.add a b) (.scalar (x + y))
  | record {n ρ fields vs} :
      EvalFields n ρ fields vs →
      EvalN (n + 1) ρ (.record fields) (.record vs)
  | fieldProj {n ρ recv fid fs v} :
      EvalN n ρ recv (.record fs) → lookupRecVal fs fid = some v →
      EvalN (n + 1) ρ (.fieldProj recv fid) v
  | tup {n ρ elems vs} :
      EvalList n ρ elems vs →
      EvalN (n + 1) ρ (.tup elems) (.tup vs)
  | tupIdx {n ρ recv i ts v} :
      EvalN n ρ recv (.tup ts) → listGetOpt ts i = some v →
      EvalN (n + 1) ρ (.tupIdx recv i) v
  | iteTrue {n₁ n₂ ρ cond tE eE c v} :
      EvalN n₁ ρ cond (.scalar c) → c ≠ 0 → EvalN n₂ ρ tE v →
      EvalN (n₁ + n₂ + 1) ρ (.ite cond tE eE) v
  | iteFalse {n₁ n₂ ρ cond tE eE v} :
      EvalN n₁ ρ cond (.scalar 0) → EvalN n₂ ρ eE v →
      EvalN (n₁ + n₂ + 1) ρ (.ite cond tE eE) v
  | matchE {n₁ n₂ ρ scrut arms sv v} :
      EvalN n₁ ρ scrut sv → EvalArms n₂ ρ sv arms v →
      EvalN (n₁ + n₂ + 1) ρ (.matchE scrut arms) v
  | lam (ρ param body) :
      EvalN 0 ρ (.lam param body) (.clos ρ param body)
  | app {n₁ n₂ n₃ ρ fn arg cenv p b av v} :
      EvalN n₁ ρ fn (.clos cenv p b) →
      EvalN n₂ ρ arg av →
      EvalN n₃ ((p, av) :: cenv) b v →
      EvalN (n₁ + n₂ + n₃ + 1) ρ (.app fn arg) v
  | letE {n₁ n₂ ρ x rhs body v₁ v₂} :
      EvalN n₁ ρ rhs v₁ → EvalN n₂ ((x, v₁) :: ρ) body v₂ →
      EvalN (n₁ + n₂ + 1) ρ (.letE x rhs body) v₂
  | loopE {n₁ n₂ ρ cond inits updates iters initVs finalVs} :
      EvalFields n₁ ρ inits initVs →
      EvalLoop n₂ ρ cond updates iters initVs finalVs →
      EvalN (n₁ + n₂ + 1) ρ (.loopE cond inits updates iters) (.record finalVs)

inductive EvalFields : Nat → CEnv → List (FieldId × Expr) → List (FieldId × CVal) → Prop where
  | nil (ρ) : EvalFields 0 ρ [] []
  | cons {n₁ n₂ ρ fid e rest v vs} :
      EvalN n₁ ρ e v → EvalFields n₂ ρ rest vs →
      EvalFields (n₁ + n₂ + 1) ρ ((fid, e) :: rest) ((fid, v) :: vs)

inductive EvalList : Nat → CEnv → List Expr → List CVal → Prop where
  | nil (ρ) : EvalList 0 ρ [] []
  | cons {n₁ n₂ ρ e rest v vs} :
      EvalN n₁ ρ e v → EvalList n₂ ρ rest vs →
      EvalList (n₁ + n₂ + 1) ρ (e :: rest) (v :: vs)

inductive EvalArms : Nat → CEnv → CVal → List (Pat × Expr) → CVal → Prop where
  | hit {n ρ sv p body rest ρ' v} :
      matchPat ρ p sv = some ρ' → EvalN n ρ' body v →
      EvalArms (n + 1) ρ sv ((p, body) :: rest) v
  | miss {n ρ sv p body rest v} :
      matchPat ρ p sv = none → EvalArms n ρ sv rest v →
      EvalArms (n + 1) ρ sv ((p, body) :: rest) v

inductive EvalLoop : Nat → CEnv → Expr → List (FieldId × Expr) → Nat →
    List (FieldId × CVal) → List (FieldId × CVal) → Prop where
  | zero (ρ cond updates cur) :
      EvalLoop 0 ρ cond updates 0 cur cur
  | stop {n₁ ρ cond updates m cur} :
      EvalN n₁ (cur ++ ρ) cond (.scalar 0) →
      EvalLoop (n₁ + 1) ρ cond updates (m + 1) cur cur
  | step {n₁ n₂ n₃ ρ cond updates m cur nxt finalVs c} :
      EvalN n₁ (cur ++ ρ) cond (.scalar c) → c ≠ 0 →
      EvalFields n₂ (cur ++ ρ) updates nxt →
      EvalLoop n₃ ρ cond updates m nxt finalVs →
      EvalLoop (n₁ + n₂ + n₃ + 1) ρ cond updates (m + 1) cur finalVs
end

/-! ## 4. Fail-Closed S66 Abstract Semantics (`inferExpr`) -/

/-  Fail-closed `combine_field_res` (mirrors `static_taint_infer_aux.zed:188`). -/
def combineFieldResFC (rr : FacetRes) (fid : FieldId) : FacetRes :=
  match rr.lookupField fid with
  | some ff => ff.taintWith rr.valTaint
  | none    =>
    let t := rr.valTaint.join rr.elemTaint
    FacetRes.ofFlat t t

/-- Fail-closed `combine_if_res` (mirrors `static_taint_infer_aux.zed:161` + depth cap). -/
def combineIfResFC (cr tr er : FacetRes) : FacetRes :=
  (mergeFacetsFC MAX_DEPTH tr er).taintWith cr.valTaint

/-- Field summary extracted by a record pattern for field `fid` on scrutinee `sr`:
    uses `sr.fieldFacets[fid]` (tainted by `sr.valTaint`) if present, else fails closed
    with `sr.collapseFull` (joining `valTaint ⊔ elemTaint ⊔ allFieldTaint`). -/
def patFieldResFC (sr : FacetRes) (fid : FieldId) : FacetRes :=
  match sr.lookupField fid with
  | some ff => ff.taintWith sr.valTaint
  | none    => sr.collapseFull

/- Fail-closed pattern binder (`bind_pat_facet_env` in `static_taint_tables.zed:351`).  -/
mutual
def bindPatFC (fe : FEnv) (p : Pat) (sr : FacetRes) : FEnv :=
  match p with
  | .wild => fe
  | .var x => (x, sr) :: fe
  | .recPat pfs => bindRecPatFC fe pfs sr
  | .tupPat ps => bindTupPatFC fe ps sr.collapseFull

def bindRecPatFC (fe : FEnv) (pfs : List (FieldId × Pat)) (sr : FacetRes) : FEnv :=
  match pfs with
  | [] => fe
  | (fid, p) :: rest =>
    bindRecPatFC (bindPatFC fe p (patFieldResFC sr fid)) rest sr

def bindTupPatFC (fe : FEnv) (ps : List Pat) (srCollapsed : FacetRes) : FEnv :=
  match ps with
  | [] => fe
  | p :: rest => bindTupPatFC (bindPatFC fe p srCollapsed) rest srCollapsed
end

/-  Control-flow taint leaked by testing whether pattern `p` matches scrutinee `sr`.  -/
mutual
def patTestTaint (p : Pat) (sr : FacetRes) : Taint :=
  match p with
  | .wild => .clean
  | .var _ => .clean
  | .recPat pfs => sr.valTaint.join (recPatTestTaint pfs sr)
  | .tupPat ps => sr.valTaint.join (tupPatTestTaint ps sr.collapseFull)

def recPatTestTaint (pfs : List (FieldId × Pat)) (sr : FacetRes) : Taint :=
  match pfs with
  | [] => .clean
  | (fid, p) :: rest => (patTestTaint p (patFieldResFC sr fid)).join (recPatTestTaint rest sr)

def tupPatTestTaint (ps : List Pat) (srC : FacetRes) : Taint :=
  match ps with
  | [] => .clean
  | p :: rest => (patTestTaint p srC).join (tupPatTestTaint rest srC)
end

/-  Fail-closed `finish_lam_res` (fixes `static_ext_elem_aux.zed:312`):
    joins `br.totalTaint` (including `br.allFieldTaint`!) into `lamTaint`. -/
def finishLamFC (br : FacetRes) : FacetRes :=
  .mk .clean .clean br.totalTaint []

/-- Fail-closed `step_match_acc` + `finish_match_acc` (fixes `static_ext_elem_aux.zed:241-271`). -/
def stepMatchFC (acc : Taint) (pt : Taint) (ar : FacetRes) : Taint :=
  (acc.join pt).join ar.totalTaint

def finishMatchFC (scrutTaint : Taint) (armTaint : Taint) : FacetRes :=
  let t := scrutTaint.join armTaint
  .mk t t t []

/-- Fail-closed tuple boundary (fixes `infer_e_list` + `combine_seq_res_cx`). -/
def finishTupFC (elemTotalTaint : Taint) : FacetRes :=
  .mk elemTotalTaint elemTotalTaint .clean []

/-- Merge one loop update pass into `curFF` (preserving per-field separation for
    disjoint public fields while failing closed at `MAX_DEPTH`). -/
def joinFieldFacetLists (a b : List (FieldId × FacetRes)) : List (FieldId × FacetRes) :=
  let fromA := a.map fun p =>
    (p.1, match lookupFF b p.1 with
          | some fb => mergeFacetsFC MAX_DEPTH p.2 fb
          | none    => p.2)
  let fromB := b.filterMap fun (fid, fb) =>
    match lookupFF a fid with
    | some _ => none
    | none   => some (fid, fb)
  fromA ++ fromB

/-- Apply loop-condition taint `ct` to every field in `ff`. -/
def taintAllFields (ct : Taint) (ff : List (FieldId × FacetRes)) : List (FieldId × FacetRes) :=
  ff.map fun p => (p.1, p.2.taintWith ct)

/- Complete fail-closed S66 expression abstract interpreter (`inferExpr`).   -/
mutual
def inferExpr (fe : FEnv) (e : Expr) : FacetRes :=
  match e with
  | .lit _ t => FacetRes.ofScalar t
  | .var x => lookupFEnv fe x
  | .emptyArr t => FacetRes.ofFlat t .clean
  | .pushArr a b =>
    let ra := inferExpr fe a
    let rb := inferExpr fe b
    FacetRes.ofFlat ra.valTaint (ra.elemTaint.join rb.totalTaint)
  | .arrLen a =>
    let ra := inferExpr fe a
    FacetRes.ofScalar ra.valTaint
  | .arrIdx a i =>
    let ra := inferExpr fe a
    let ri := inferExpr fe i
    let vt := (ra.valTaint.join ra.elemTaint).join ri.valTaint
    FacetRes.ofFlat vt vt
  | .add a b =>
    let ra := inferExpr fe a
    let rb := inferExpr fe b
    FacetRes.ofScalar (ra.valTaint.join rb.valTaint)
  | .record fields =>
    capDepth MAX_DEPTH (.mk .clean .clean .clean (inferFields fe fields))
  | .fieldProj recv fid =>
    combineFieldResFC (inferExpr fe recv) fid
  | .tup elems =>
    finishTupFC (inferListTotal fe elems)
  | .tupIdx recv _ =>
    let rr := inferExpr fe recv
    let t := rr.valTaint.join rr.elemTaint
    FacetRes.ofFlat t t
  | .ite cond tE eE =>
    combineIfResFC (inferExpr fe cond) (inferExpr fe tE) (inferExpr fe eE)
  | .matchE scrut arms =>
    let sr := inferExpr fe scrut
    let armT := inferMatchArms fe sr arms
    finishMatchFC sr.valTaint armT
  | .lam param body =>
    let br := inferExpr ((param, FacetRes.clean) :: fe) body
    finishLamFC br
  | .app fn arg =>
    let rf := inferExpr fe fn
    let ra := inferExpr fe arg
    let t := (rf.valTaint.join rf.lamTaint).join ra.totalTaint
    .mk t t t []
  | .letE x rhs body =>
    let rr := inferExpr fe rhs
    inferExpr ((x, rr) :: fe) body
  | .loopE cond inits updates iters =>
    let initFF := inferFields fe inits
    let (ct, finalFF) := inferLoopSteps fe cond updates iters .clean initFF
    capDepth MAX_DEPTH (.mk ct ct .clean (taintAllFields ct finalFF))
termination_by (sizeOf e, 0)

def inferFields (fe : FEnv) (fs : List (FieldId × Expr)) : List (FieldId × FacetRes) :=
  match fs with
  | [] => []
  | (fid, e) :: rest => (fid, inferExpr fe e) :: inferFields fe rest
termination_by (sizeOf fs, 0)

def inferListTotal (fe : FEnv) (es : List Expr) : Taint :=
  match es with
  | [] => .clean
  | hd :: tl => (inferExpr fe hd).totalTaint.join (inferListTotal fe tl)
termination_by (sizeOf es, 0)

def inferMatchArms (fe : FEnv) (sr : FacetRes) (arms : List (Pat × Expr)) : Taint :=
  match arms with
  | [] => .clean
  | (p, body) :: rest =>
    let ae := bindPatFC fe p sr
    stepMatchFC (inferMatchArms fe sr rest) (patTestTaint p sr) (inferExpr ae body)
termination_by (sizeOf arms, 0)

def inferLoopSteps (fe : FEnv) (cond : Expr) (updates : List (FieldId × Expr))
    (k : Nat) (ct : Taint) (curFF : List (FieldId × FacetRes)) :
    (Taint × List (FieldId × FacetRes)) :=
  match k with
  | 0 => (ct, curFF)
  | k' + 1 =>
    have _hUpd : 0 < sizeOf updates := by cases updates <;> simp <;> omega
    have _hCond : 0 < sizeOf cond := by cases cond <;> simp <;> omega
    let loopFe := curFF ++ fe
    let cr := inferExpr loopFe cond
    let ct' := ct.join cr.valTaint
    let updFF := taintAllFields ct' (inferFields loopFe updates)
    let nextFF := joinFieldFacetLists curFF updFF
    inferLoopSteps fe cond updates k' ct' nextFF
termination_by (sizeOf cond + sizeOf updates, k + 1)
end

/-- Public sink check (`E_TAINT_PARAM_VIOLATION`): safe iff `totalTaint = .clean`. -/
def sinkSafe (r : FacetRes) : Bool :=
  r.totalTaint == .clean

/-- Fail-closed callable return check using `fieldFacetsAnyTaintFC MAX_DEPTH`
    (mirrors `check_callable_taint` in `static_taint_pure_ext.zed:230`). -/
def callableReturnSafeFC (r : FacetRes) : Bool :=
  (((r.valTaint.join r.elemTaint).join r.lamTaint).join
    (fieldFacetsAnyTaintFC MAX_DEPTH r.fieldFacets)) == .clean

theorem callableReturnSafeFC_implies_sinkSafe (r : FacetRes)
    (h : callableReturnSafeFC r = true) : sinkSafe r = true := by
  simp only [callableReturnSafeFC, beq_iff_eq, taint_join_eq_clean_iff] at h
  obtain ⟨⟨⟨hv, he⟩, hl⟩, hff⟩ := h
  have hall : allFieldTaint r.fieldFacets ≤ .clean := by
    rw [← hff]
    exact allFieldTaint_le_anyTaintFC MAX_DEPTH r.fieldFacets
  have hallEq : allFieldTaint r.fieldFacets = .clean := taint_le_clean_iff.mp hall
  simp only [sinkSafe, beq_iff_eq]
  exact (totalTaint_clean_iff r).mpr ⟨hv, he, hl, hallEq⟩

/-! ## 5. Step-Indexed Observational Equality & Non-Interference Logical Relation -/

def OptRel {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem optRel_mono {α : Type} {R S : α → α → Prop}
    (himp : ∀ a b, R a b → S a b) {ox oy : Option α} (h : OptRel R ox oy) :
    OptRel S ox oy := by
  cases ox <;> cases oy <;> first | trivial | exact False.elim h | exact himp _ _ h

/-- Step-indexed observational equality `ObsEq k v₁ v₂` on completely clean values. -/
def ObsEq (k : Nat) (v₁ v₂ : CVal) : Prop :=
  match v₁, v₂ with
  | .scalar n₁, .scalar n₂ => n₁ = n₂
  | .arr xs₁, .arr xs₂ =>
      xs₁.length = xs₂.length ∧
        ∀ i, OptRel (fun a b =>
          if _h : cvalSize a < 1 + cvalListSize xs₁ then ObsEq k a b else True)
          (listGetOpt xs₁ i) (listGetOpt xs₂ i)
  | .record fs₁, .record fs₂ =>
      ∀ fid, OptRel (fun a b =>
        if _h : cvalSize a < 1 + cvalFieldsSize fs₁ then ObsEq k a b else True)
        (lookupRecVal fs₁ fid) (lookupRecVal fs₂ fid)
  | .tup ts₁, .tup ts₂ =>
      ts₁.length = ts₂.length ∧
        ∀ i, OptRel (fun a b =>
          if _h : cvalSize a < 1 + cvalListSize ts₁ then ObsEq k a b else True)
          (listGetOpt ts₁ i) (listGetOpt ts₂ i)
  | .clos e₁ p₁ b₁, .clos e₂ p₂ b₂ =>
      ∀ j, j < k → ∀ a₁ a₂, ObsEq j a₁ a₂ →
        ∀ n₁ n₂ r₁ r₂,
          EvalN n₁ ((p₁, a₁) :: e₁) b₁ r₁ →
          EvalN n₂ ((p₂, a₂) :: e₂) b₂ r₂ →
          n₁ + n₂ < j →
          ObsEq (j - (n₁ + n₂)) r₁ r₂
  | _, _ => False
termination_by (k, cvalSize v₁)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ _h
  · exact Prod.Lex.right _ _h
  · exact Prod.Lex.right _ _h
  · exact Prod.Lex.left _ _ ‹j < k›
  · exact Prod.Lex.left _ _ (by omega)

theorem obsEq_arr_iff (k : Nat) (xs₁ xs₂ : List CVal) :
    ObsEq k (.arr xs₁) (.arr xs₂) ↔
      (xs₁.length = xs₂.length ∧ ∀ i, OptRel (ObsEq k) (listGetOpt xs₁ i) (listGetOpt xs₂ i)) := by
  rw [ObsEq]
  constructor
  · intro ⟨hlen, hi⟩
    refine ⟨hlen, fun i => ?_⟩
    have h := hi i
    cases h1 : listGetOpt xs₁ i <;> cases h2 : listGetOpt xs₂ i <;>
      simp only [h1, h2, OptRel] at h ⊢
    · have hlt := mem_cvalList_size_lt xs₁ _ (listGetOpt_mem xs₁ i _ h1)
      simp only [hlt, dite_true] at h
      exact h
  · intro ⟨hlen, hi⟩
    refine ⟨hlen, fun i => ?_⟩
    have h := hi i
    cases h1 : listGetOpt xs₁ i <;> cases h2 : listGetOpt xs₂ i <;>
      simp only [h1, h2, OptRel] at h ⊢
    · split
      · exact h
      · trivial

theorem obsEq_tup_iff (k : Nat) (ts₁ ts₂ : List CVal) :
    ObsEq k (.tup ts₁) (.tup ts₂) ↔
      (ts₁.length = ts₂.length ∧ ∀ i, OptRel (ObsEq k) (listGetOpt ts₁ i) (listGetOpt ts₂ i)) := by
  rw [ObsEq]
  constructor
  · intro ⟨hlen, hi⟩
    refine ⟨hlen, fun i => ?_⟩
    have h := hi i
    cases h1 : listGetOpt ts₁ i <;> cases h2 : listGetOpt ts₂ i <;>
      simp only [h1, h2, OptRel] at h ⊢
    · have hlt := mem_cvalList_size_lt ts₁ _ (listGetOpt_mem ts₁ i _ h1)
      simp only [hlt, dite_true] at h
      exact h
  · intro ⟨hlen, hi⟩
    refine ⟨hlen, fun i => ?_⟩
    have h := hi i
    cases h1 : listGetOpt ts₁ i <;> cases h2 : listGetOpt ts₂ i <;>
      simp only [h1, h2, OptRel] at h ⊢
    · split
      · exact h
      · trivial

theorem obsEq_rec_iff (k : Nat) (fs₁ fs₂ : List (FieldId × CVal)) :
    ObsEq k (.record fs₁) (.record fs₂) ↔
      (∀ fid, OptRel (ObsEq k) (lookupRecVal fs₁ fid) (lookupRecVal fs₂ fid)) := by
  rw [ObsEq]
  constructor
  · intro hf fid
    have h := hf fid
    cases h1 : lookupRecVal fs₁ fid <;> cases h2 : lookupRecVal fs₂ fid <;>
      simp only [h1, h2, OptRel] at h ⊢
    · have hlt := lookupRecVal_size_lt fs₁ fid _ h1
      simp only [hlt, dite_true] at h
      exact h
  · intro hf fid
    have h := hf fid
    cases h1 : lookupRecVal fs₁ fid <;> cases h2 : lookupRecVal fs₂ fid <;>
      simp only [h1, h2, OptRel] at h ⊢
    · split
      · exact h
      · trivial

theorem obsEq_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {v₁ v₂ : CVal}
    (h : ObsEq k₂ v₁ v₂) : ObsEq k₁ v₁ v₂ := by
  match v₁, v₂ with
  | .scalar n₁, .scalar n₂ => simp only [ObsEq] at h ⊢; exact h
  | .arr xs₁, .arr xs₂ =>
    rw [obsEq_arr_iff] at h ⊢
    refine ⟨h.1, fun i => ?_⟩
    have hi := h.2 i
    cases h1 : listGetOpt xs₁ i <;> cases h2 : listGetOpt xs₂ i <;>
      simp only [h1, h2, OptRel] at hi ⊢
    · have _hlt : cvalSize _ < cvalSize (.arr xs₁) := mem_cvalList_size_lt xs₁ _ (listGetOpt_mem xs₁ i _ h1)
      exact obsEq_mono hle hi
  | .record fs₁, .record fs₂ =>
    rw [obsEq_rec_iff] at h ⊢
    intro fid
    have hf := h fid
    cases h1 : lookupRecVal fs₁ fid <;> cases h2 : lookupRecVal fs₂ fid <;>
      simp only [h1, h2, OptRel] at hf ⊢
    · have _hlt : cvalSize _ < cvalSize (.record fs₁) := lookupRecVal_size_lt fs₁ fid _ h1
      exact obsEq_mono hle hf
  | .tup ts₁, .tup ts₂ =>
    rw [obsEq_tup_iff] at h ⊢
    refine ⟨h.1, fun i => ?_⟩
    have hi := h.2 i
    cases h1 : listGetOpt ts₁ i <;> cases h2 : listGetOpt ts₂ i <;>
      simp only [h1, h2, OptRel] at hi ⊢
    · have _hlt : cvalSize _ < cvalSize (.tup ts₁) := mem_cvalList_size_lt ts₁ _ (listGetOpt_mem ts₁ i _ h1)
      exact obsEq_mono hle hi
  | .clos e₁ p₁ b₁, .clos e₂ p₂ b₂ =>
    rw [ObsEq] at h ⊢
    intro j hj a₁ a₂ ha n₁ n₂ r₁ r₂ he1 he2 hlt
    exact h j (Nat.lt_of_lt_of_le hj hle) a₁ a₂ ha n₁ n₂ r₁ r₂ he1 he2 hlt
  | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
  | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
  | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
  | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
  | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
    simp only [ObsEq] at h
termination_by cvalSize v₁
decreasing_by
  all_goals simp_wf; exact _hlt

/-- Type-directed low-equivalence `LowEquiv k r v₁ v₂` at step index `k`. -/
def LowEquiv (k : Nat) (r : FacetRes) (v₁ v₂ : CVal) : Prop :=
  r.valTaint = .clean →
    match v₁, v₂ with
    | .scalar n₁, .scalar n₂ => n₁ = n₂
    | .arr xs₁, .arr xs₂ =>
        xs₁.length = xs₂.length ∧
          (r.elemTaint = .clean →
            ∀ i, OptRel (ObsEq k) (listGetOpt xs₁ i) (listGetOpt xs₂ i))
    | .record fs₁, .record fs₂ =>
        ∀ fid,
          OptRel (fun a b =>
            match r.lookupField fid with
            | some ff => if _h : ff.size < r.size then LowEquiv k ff a b else True
            | none    => r.elemTaint = .clean → ObsEq k a b)
            (lookupRecVal fs₁ fid) (lookupRecVal fs₂ fid)
    | .tup ts₁, .tup ts₂ =>
        ts₁.length = ts₂.length ∧
          (r.elemTaint = .clean →
            ∀ i, OptRel (ObsEq k) (listGetOpt ts₁ i) (listGetOpt ts₂ i))
    | .clos e₁ p₁ b₁, .clos e₂ p₂ b₂ =>
        r.lamTaint = .clean →
          ∀ j, j < k → ∀ a₁ a₂, ObsEq j a₁ a₂ →
            ∀ n₁ n₂ r₁ r₂,
              EvalN n₁ ((p₁, a₁) :: e₁) b₁ r₁ →
              EvalN n₂ ((p₂, a₂) :: e₂) b₂ r₂ →
              n₁ + n₂ < j →
              ObsEq (j - (n₁ + n₂)) r₁ r₂
    | _, _ => False
termination_by r.size
decreasing_by
  exact _h

theorem lookupField_size_lt (r : FacetRes) (fid : FieldId) (ff : FacetRes)
    (h : r.lookupField fid = some ff) : ff.size < r.size := by
  cases r with
  | mk _ _ _ rff =>
    exact lookupFF_size_lt rff fid ff h

theorem lowEquiv_rec_iff (k : Nat) (r : FacetRes) (fs₁ fs₂ : List (Nat × CVal)) :
    LowEquiv k r (.record fs₁) (.record fs₂) ↔
      (r.valTaint = .clean →
        ∀ fid,
          OptRel (fun a b =>
            match r.lookupField fid with
            | some ff => LowEquiv k ff a b
            | none    => r.elemTaint = .clean → ObsEq k a b)
            (lookupRecVal fs₁ fid) (lookupRecVal fs₂ fid)) := by
  rw [LowEquiv]
  constructor
  · intro h hv fid
    refine optRel_mono (fun a b hab => ?_) (h hv fid)
    cases hlk : r.lookupField fid with
    | none => simp only [hlk] at hab ⊢; exact hab
    | some ff =>
      have hlt := lookupField_size_lt r fid ff hlk
      simp only [hlk, hlt, dite_true] at hab ⊢
      exact hab
  · intro h hv fid
    refine optRel_mono (fun a b hab => ?_) (h hv fid)
    cases hlk : r.lookupField fid with
    | none => simp only [hlk] at hab ⊢; exact hab
    | some ff =>
      have hlt := lookupField_size_lt r fid ff hlk
      simp only [hlk, hlt, dite_true] at hab ⊢
      exact hab

theorem lowEquiv_of_valTaint_ne_clean {k : Nat} {r : FacetRes} (h : r.valTaint ≠ .clean)
    (v₁ v₂ : CVal) : LowEquiv k r v₁ v₂ := by
  unfold LowEquiv
  intro hv
  exact absurd hv h

theorem lowEquiv_mono_step {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (r : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k₂ r v₁ v₂) : LowEquiv k₁ r v₁ v₂ := by
  match v₁, v₂ with
  | .record fs₁, .record fs₂ =>
    rw [lowEquiv_rec_iff] at h ⊢
    intro hv fid
    refine optRel_mono (fun a b hab => ?_) (h hv fid)
    cases hlk : r.lookupField fid with
    | none =>
      simp only [hlk] at hab ⊢
      intro he
      exact obsEq_mono hle (hab he)
    | some ff =>
      simp only [hlk] at hab ⊢
      have _hlt := lookupField_size_lt r fid ff hlk
      exact lowEquiv_mono_step hle ff hab
  | .scalar _, .scalar _ =>
    unfold LowEquiv at h ⊢; exact h
  | .arr _, .arr _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have h' := h hv
    exact ⟨h'.1, fun he i => optRel_mono (fun _ _ hx => obsEq_mono hle hx) (h'.2 he i)⟩
  | .tup _, .tup _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have h' := h hv
    exact ⟨h'.1, fun he i => optRel_mono (fun _ _ hx => obsEq_mono hle hx) (h'.2 he i)⟩
  | .clos _ _ _, .clos _ _ _ =>
    unfold LowEquiv at h ⊢
    intro hv hl j hj a₁ a₂ ha n₁ n₂ r₁ r₂ he1 he2 hlt
    exact h hv hl j (Nat.lt_of_lt_of_le hj hle) a₁ a₂ ha n₁ n₂ r₁ r₂ he1 he2 hlt
  | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
  | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
  | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
  | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
  | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
    unfold LowEquiv at h ⊢; exact h
termination_by r.size
decreasing_by
  exact _hlt

theorem lowEquiv_of_obsEq (k : Nat) (r : FacetRes) {v₁ v₂ : CVal}
    (h : ObsEq k v₁ v₂) : LowEquiv k r v₁ v₂ := by
  match v₁, v₂ with
  | .record fs₁, .record fs₂ =>
    rw [obsEq_rec_iff] at h
    rw [lowEquiv_rec_iff]
    intro _ fid
    refine optRel_mono (fun a b hab => ?_) (h fid)
    cases hlk : r.lookupField fid with
    | none => intro _; exact hab
    | some ff =>
      have _hlt := lookupField_size_lt r fid ff hlk
      exact lowEquiv_of_obsEq k ff hab
  | .scalar _, .scalar _ =>
    unfold LowEquiv; intro _; simp only [ObsEq] at h; exact h
  | .arr _, .arr _ =>
    rw [obsEq_arr_iff] at h
    unfold LowEquiv; intro _; exact ⟨h.1, fun _ => h.2⟩
  | .tup _, .tup _ =>
    rw [obsEq_tup_iff] at h
    unfold LowEquiv; intro _; exact ⟨h.1, fun _ => h.2⟩
  | .clos _ _ _, .clos _ _ _ =>
    rw [ObsEq] at h
    unfold LowEquiv; intro _ _; exact h
  | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
  | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
  | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
  | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
  | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
    simp only [ObsEq] at h
termination_by r.size
decreasing_by
  exact _hlt

theorem obsEq_of_lowEquiv_totalClean (k : Nat) (r : FacetRes)
    (ht : r.totalTaint = .clean) {v₁ v₂ : CVal} (h : LowEquiv k r v₁ v₂) :
    ObsEq k v₁ v₂ := by
  have ⟨hv, he, hl, hff⟩ := (totalTaint_clean_iff r).mp ht
  match v₁, v₂ with
  | .record fs₁, .record fs₂ =>
    rw [lowEquiv_rec_iff] at h
    rw [obsEq_rec_iff]
    intro fid
    refine optRel_mono (fun a b hab => ?_) (h hv fid)
    cases hlk : r.lookupField fid with
    | none =>
      simp only [hlk] at hab
      exact hab he
    | some ff =>
      simp only [hlk] at hab
      have hffClean : ff.totalTaint = .clean := by
        have hle := lookupFF_totalTaint_le r.fieldFacets fid ff hlk
        rw [hff] at hle
        exact taint_le_clean_iff.mp hle
      have _hlt := lookupField_size_lt r fid ff hlk
      exact obsEq_of_lowEquiv_totalClean k ff hffClean hab
  | .scalar _, .scalar _ =>
    unfold LowEquiv at h; simp only [ObsEq]; exact h hv
  | .arr _, .arr _ =>
    unfold LowEquiv at h; rw [obsEq_arr_iff]; exact ⟨(h hv).1, (h hv).2 he⟩
  | .tup _, .tup _ =>
    unfold LowEquiv at h; rw [obsEq_tup_iff]; exact ⟨(h hv).1, (h hv).2 he⟩
  | .clos _ _ _, .clos _ _ _ =>
    unfold LowEquiv at h; rw [ObsEq]; exact h hv hl
  | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
  | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
  | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
  | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
  | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
    unfold LowEquiv at h; exact False.elim (h hv)
termination_by r.size
decreasing_by
  exact _hlt

theorem lowEquiv_taintWith (k : Nat) (t : Taint) (r : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k r v₁ v₂) : LowEquiv k (r.taintWith t) v₁ v₂ := by
  match v₁, v₂ with
  | .record fs₁, .record fs₂ =>
    rw [lowEquiv_rec_iff] at h ⊢
    intro hv fid
    have hv' : t.join r.valTaint = .clean := hv
    have ⟨htc, hrv⟩ := taint_join_eq_clean_iff.mp hv'
    subst htc
    refine optRel_mono (fun a b hab => ?_) (h hrv fid)
    simp only [FacetRes.taintWith, FacetRes.lookupField, FacetRes.fieldFacets,
      FacetRes.elemTaint, taint_join_clean_left]
    exact hab
  | .scalar _, .scalar _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have hv' : t.join r.valTaint = .clean := hv
    exact h (taint_join_eq_clean_iff.mp hv').2
  | .arr _, .arr _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have hv' : t.join r.valTaint = .clean := hv
    have ⟨htc, hrv⟩ := taint_join_eq_clean_iff.mp hv'
    subst htc
    simpa [FacetRes.taintWith, FacetRes.elemTaint, taint_join_clean_left] using h hrv
  | .tup _, .tup _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have hv' : t.join r.valTaint = .clean := hv
    have ⟨htc, hrv⟩ := taint_join_eq_clean_iff.mp hv'
    subst htc
    simpa [FacetRes.taintWith, FacetRes.elemTaint, taint_join_clean_left] using h hrv
  | .clos _ _ _, .clos _ _ _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have hv' : t.join r.valTaint = .clean := hv
    exact h (taint_join_eq_clean_iff.mp hv').2
  | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
  | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
  | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
  | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
  | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have hv' : t.join r.valTaint = .clean := hv
    exact h (taint_join_eq_clean_iff.mp hv').2

theorem lowEquiv_collapse (k : Nat) (r : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k r v₁ v₂) : LowEquiv k r.collapse v₁ v₂ := by
  match v₁, v₂ with
  | .record fs₁, .record fs₂ =>
    rw [lowEquiv_rec_iff] at h ⊢
    intro hv fid
    simp only [FacetRes.collapse, FacetRes.valTaint, FacetRes.elemTaint,
      FacetRes.lookupField, FacetRes.fieldFacets, lookupFF] at hv ⊢
    have ⟨hrv, hft⟩ := taint_join_eq_clean_iff.mp hv
    refine optRel_mono (fun a b hab he => ?_) (h hrv fid)
    have ⟨hre, _⟩ := taint_join_eq_clean_iff.mp he
    cases hlk : r.lookupField fid with
    | none =>
      simp only [hlk] at hab
      exact hab hre
    | some ff =>
      simp only [hlk] at hab
      have hffClean : ff.totalTaint = .clean := by
        have hle := lookupFF_totalTaint_le r.fieldFacets fid ff hlk
        have hft' : allFieldTaint r.fieldFacets = .clean := hft
        rw [hft'] at hle
        exact taint_le_clean_iff.mp hle
      exact obsEq_of_lowEquiv_totalClean k ff hffClean hab
  | .scalar _, .scalar _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have ⟨hrv, _⟩ := taint_join_eq_clean_iff.mp hv
    exact h hrv
  | .arr _, .arr _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have ⟨hrv, _⟩ := taint_join_eq_clean_iff.mp hv
    refine ⟨(h hrv).1, fun he => ?_⟩
    have ⟨hre, _⟩ := taint_join_eq_clean_iff.mp he
    exact (h hrv).2 hre
  | .tup _, .tup _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have ⟨hrv, _⟩ := taint_join_eq_clean_iff.mp hv
    refine ⟨(h hrv).1, fun he => ?_⟩
    have ⟨hre, _⟩ := taint_join_eq_clean_iff.mp he
    exact (h hrv).2 hre
  | .clos _ _ _, .clos _ _ _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have ⟨hrv, _⟩ := taint_join_eq_clean_iff.mp hv
    exact h hrv
  | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
  | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
  | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
  | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
  | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
    unfold LowEquiv at h ⊢
    intro hv
    have ⟨hrv, _⟩ := taint_join_eq_clean_iff.mp hv
    exact h hrv

theorem lowEquiv_capDepth (k : Nat) (d : Nat) (r : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k r v₁ v₂) : LowEquiv k (capDepth d r) v₁ v₂ := by
  cases d with
  | zero => simpa [capDepth] using lowEquiv_collapse k r h
  | succ d =>
    cases r with
    | mk vt et lt ff =>
      match v₁, v₂ with
      | .record fs₁, .record fs₂ =>
        rw [lowEquiv_rec_iff] at h ⊢
        intro hv fid
        simp only [capDepth, FacetRes.valTaint, FacetRes.elemTaint,
          FacetRes.lookupField, FacetRes.fieldFacets, lookupFF_capDepthList] at hv ⊢
        refine optRel_mono (fun a b hab => ?_) (h hv fid)
        simp only [FacetRes.lookupField, FacetRes.fieldFacets] at hab
        cases hlk : lookupFF ff fid with
        | none =>
          simp only [hlk, Option.map_none] at hab ⊢
          exact hab
        | some sub =>
          simp only [hlk, Option.map_some] at hab ⊢
          exact lowEquiv_capDepth k d sub hab
      | .scalar _, .scalar _ =>
        unfold LowEquiv at h ⊢; exact h
      | .arr _, .arr _ =>
        unfold LowEquiv at h ⊢; exact h
      | .tup _, .tup _ =>
        unfold LowEquiv at h ⊢; exact h
      | .clos _ _ _, .clos _ _ _ =>
        unfold LowEquiv at h ⊢; exact h
      | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
      | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
      | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
      | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
      | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
        unfold LowEquiv at h ⊢; exact h
termination_by d

theorem lookupField_mergeUnbounded (vx ex lx vy ey ly : Taint)
    (ffx ffy : List (FieldId × FacetRes)) (fid : FieldId) :
    (mergeUnbounded (.mk vx ex lx ffx) (.mk vy ey ly ffy)).lookupField fid =
      match lookupFF ffx fid, lookupFF ffy fid with
      | some fx, some fy => some (mergeUnbounded fx fy)
      | some fx, none    => some (fx.taintWith (vy.join ey))
      | none,    some fy => some (fy.taintWith (vx.join ex))
      | none,    none    => none := by
  conv => lhs; unfold mergeUnbounded
  simp only [FacetRes.lookupField, FacetRes.fieldFacets, lookupFF_append]
  have hAtt := lookupFF_attach_map ffx
    (fun ⟨k, fx⟩ hmem =>
      match hlk : lookupFF ffy k with
      | some fy =>
        have _h1 : fx.size < 1 + listFFSize ffx := mem_listFF_size_lt ffx k fx hmem
        have _h2 : fy.size < 1 + listFFSize ffy := lookupFF_size_lt ffy k fy hlk
        mergeUnbounded fx fy
      | none => fx.taintWith (vy.join ey))
    (fun k fx => match lookupFF ffy k with
      | some fy => mergeUnbounded fx fy
      | none    => fx.taintWith (vy.join ey))
    (fun ⟨k, fx⟩ _ => by dsimp only; cases lookupFF ffy k <;> rfl) fid
  simp only at hAtt
  rw [hAtt]
  cases hlkX : lookupFF ffx fid with
  | some fx =>
    simp only [Option.map_some]
    cases lookupFF ffy fid <;> rfl
  | none =>
    simp only [Option.map_none]
    rw [lookupFF_filterMap_none ffx ffy _ fid hlkX]
    cases lookupFF ffy fid <;> rfl

theorem lowEquiv_mergeUnbounded_left (k : Nat) (x y : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k x v₁ v₂) : LowEquiv k (mergeUnbounded x y) v₁ v₂ := by
  match x, y with
  | .mk vx ex lx ffx, .mk vy ey ly ffy =>
    match v₁, v₂ with
      | .record fs₁, .record fs₂ =>
        rw [lowEquiv_rec_iff] at h ⊢
        intro hv fid
        have hv' : vx.join vy = .clean := by
          unfold mergeUnbounded at hv; exact hv
        have ⟨hvx, _⟩ := taint_join_eq_clean_iff.mp hv'
        refine optRel_mono (fun a b hab => ?_) (h hvx fid)
        rw [lookupField_mergeUnbounded]
        simp only [FacetRes.lookupField, FacetRes.fieldFacets] at hab
        cases hlkX : lookupFF ffx fid with
        | some fx =>
          simp only [hlkX] at hab ⊢
          cases hlkY : lookupFF ffy fid with
          | some fy =>
            have _h1 := lookupFF_size_lt ffx fid fx hlkX
            have _h2 := lookupFF_size_lt ffy fid fy hlkY
            exact lowEquiv_mergeUnbounded_left k fx fy hab
          | none =>
            exact lowEquiv_taintWith k (vy.join ey) fx hab
        | none =>
          simp only [hlkX] at hab ⊢
          cases hlkY : lookupFF ffy fid with
          | none =>
            intro he
            have he' : ex.join ey = .clean := by
              unfold mergeUnbounded at he; exact he
            have ⟨hex, _⟩ := taint_join_eq_clean_iff.mp he'
            exact hab hex
          | some fy =>
            cases hex : ex with
            | clean => exact lowEquiv_of_obsEq k _ (hab hex)
            | tainted =>
              apply lowEquiv_of_valTaint_ne_clean
              cases fy with | mk vfy _ _ _ => simp only [FacetRes.taintWith, FacetRes.valTaint, hvx]; cases vfy <;> decide
            | secret =>
              apply lowEquiv_of_valTaint_ne_clean
              cases fy with | mk vfy _ _ _ => simp only [FacetRes.taintWith, FacetRes.valTaint, hvx]; cases vfy <;> decide
      | .scalar _, .scalar _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        exact h (taint_join_eq_clean_iff.mp hv').1
      | .arr _, .arr _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        have h' := h (taint_join_eq_clean_iff.mp hv').1
        refine ⟨h'.1, fun he => ?_⟩
        have he' : ex.join ey = .clean := by unfold mergeUnbounded at he; exact he
        exact h'.2 (taint_join_eq_clean_iff.mp he').1
      | .tup _, .tup _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        have h' := h (taint_join_eq_clean_iff.mp hv').1
        refine ⟨h'.1, fun he => ?_⟩
        have he' : ex.join ey = .clean := by unfold mergeUnbounded at he; exact he
        exact h'.2 (taint_join_eq_clean_iff.mp he').1
      | .clos _ _ _, .clos _ _ _ =>
        unfold LowEquiv at h ⊢
        intro hv hl
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        have hl' : lx.join ly = .clean := by unfold mergeUnbounded at hl; exact hl
        exact h (taint_join_eq_clean_iff.mp hv').1 (taint_join_eq_clean_iff.mp hl').1
      | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
      | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
      | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
      | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
      | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        exact h (taint_join_eq_clean_iff.mp hv').1
termination_by x.size + y.size
decreasing_by
  simp_wf
  simp only [FacetRes.size]
  omega

theorem lowEquiv_mergeUnbounded_right (k : Nat) (x y : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k y v₁ v₂) : LowEquiv k (mergeUnbounded x y) v₁ v₂ := by
  match x, y with
  | .mk vx ex lx ffx, .mk vy ey ly ffy =>
    match v₁, v₂ with
      | .record fs₁, .record fs₂ =>
        rw [lowEquiv_rec_iff] at h ⊢
        intro hv fid
        have hv' : vx.join vy = .clean := by
          unfold mergeUnbounded at hv; exact hv
        have ⟨_, hvy⟩ := taint_join_eq_clean_iff.mp hv'
        refine optRel_mono (fun a b hab => ?_) (h hvy fid)
        rw [lookupField_mergeUnbounded]
        simp only [FacetRes.lookupField, FacetRes.fieldFacets] at hab
        cases hlkX : lookupFF ffx fid with
        | some fx =>
          cases hlkY : lookupFF ffy fid with
          | some fy =>
            simp only [hlkY] at hab ⊢
            have _h1 := lookupFF_size_lt ffx fid fx hlkX
            have _h2 := lookupFF_size_lt ffy fid fy hlkY
            exact lowEquiv_mergeUnbounded_right k fx fy hab
          | none =>
            simp only [hlkY] at hab ⊢
            cases hey : ey with
            | clean => exact lowEquiv_of_obsEq k _ (hab hey)
            | tainted =>
              apply lowEquiv_of_valTaint_ne_clean
              cases fx with | mk vfx _ _ _ => simp only [FacetRes.taintWith, FacetRes.valTaint, hvy]; cases vfx <;> decide
            | secret =>
              apply lowEquiv_of_valTaint_ne_clean
              cases fx with | mk vfx _ _ _ => simp only [FacetRes.taintWith, FacetRes.valTaint, hvy]; cases vfx <;> decide
        | none =>
          cases hlkY : lookupFF ffy fid with
          | none =>
            simp only [hlkY] at hab ⊢
            intro he
            have he' : ex.join ey = .clean := by
              unfold mergeUnbounded at he; exact he
            have ⟨_, hey⟩ := taint_join_eq_clean_iff.mp he'
            exact hab hey
          | some fy =>
            simp only [hlkY] at hab ⊢
            exact lowEquiv_taintWith k (vx.join ex) fy hab
      | .scalar _, .scalar _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        exact h (taint_join_eq_clean_iff.mp hv').2
      | .arr _, .arr _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        have h' := h (taint_join_eq_clean_iff.mp hv').2
        refine ⟨h'.1, fun he => ?_⟩
        have he' : ex.join ey = .clean := by unfold mergeUnbounded at he; exact he
        exact h'.2 (taint_join_eq_clean_iff.mp he').2
      | .tup _, .tup _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        have h' := h (taint_join_eq_clean_iff.mp hv').2
        refine ⟨h'.1, fun he => ?_⟩
        have he' : ex.join ey = .clean := by unfold mergeUnbounded at he; exact he
        exact h'.2 (taint_join_eq_clean_iff.mp he').2
      | .clos _ _ _, .clos _ _ _ =>
        unfold LowEquiv at h ⊢
        intro hv hl
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        have hl' : lx.join ly = .clean := by unfold mergeUnbounded at hl; exact hl
        exact h (taint_join_eq_clean_iff.mp hv').2 (taint_join_eq_clean_iff.mp hl').2
      | .scalar _, .arr _ | .scalar _, .record _ | .scalar _, .tup _ | .scalar _, .clos _ _ _
      | .arr _, .scalar _ | .arr _, .record _ | .arr _, .tup _ | .arr _, .clos _ _ _
      | .record _, .scalar _ | .record _, .arr _ | .record _, .tup _ | .record _, .clos _ _ _
      | .tup _, .scalar _ | .tup _, .arr _ | .tup _, .record _ | .tup _, .clos _ _ _
      | .clos _ _ _, .scalar _ | .clos _ _ _, .arr _ | .clos _ _ _, .record _ | .clos _ _ _, .tup _ =>
        unfold LowEquiv at h ⊢
        intro hv
        have hv' : vx.join vy = .clean := by unfold mergeUnbounded at hv; exact hv
        exact h (taint_join_eq_clean_iff.mp hv').2
termination_by x.size + y.size
decreasing_by
  simp_wf
  simp only [FacetRes.size]
  omega

theorem lowEquiv_mergeFacetsFC_left (k d : Nat) (x y : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k x v₁ v₂) : LowEquiv k (mergeFacetsFC d x y) v₁ v₂ :=
  lowEquiv_capDepth k d _ (lowEquiv_mergeUnbounded_left k x y h)

theorem lowEquiv_mergeFacetsFC_right (k d : Nat) (x y : FacetRes) {v₁ v₂ : CVal}
    (h : LowEquiv k y v₁ v₂) : LowEquiv k (mergeFacetsFC d x y) v₁ v₂ :=
  lowEquiv_capDepth k d _ (lowEquiv_mergeUnbounded_right k x y h)

/-! ## 6. Environment Low-Equivalence, Pattern Matching, and Non-Interference -/

/-- Two concrete environments `ρ₁, ρ₂` are low-equivalent under `fe` at step index `k`. -/
def EnvLowEquiv (k : Nat) (fe : FEnv) (ρ₁ ρ₂ : CEnv) : Prop :=
  ∀ x, (lookupFEnv fe x).valTaint = .clean →
    OptRel (LowEquiv k (lookupFEnv fe x)) (lookupCEnv ρ₁ x) (lookupCEnv ρ₂ x)

theorem envLowEquiv_mono_step {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    (h : EnvLowEquiv k₂ fe ρ₁ ρ₂) : EnvLowEquiv k₁ fe ρ₁ ρ₂ := by
  intro x hv
  exact optRel_mono (fun _ _ hx => lowEquiv_mono_step hle _ hx) (h x hv)

theorem envLowEquiv_cons {k : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂) (x : VarId) (r : FacetRes) {v₁ v₂ : CVal}
    (hv : LowEquiv k r v₁ v₂) :
    EnvLowEquiv k ((x, r) :: fe) ((x, v₁) :: ρ₁) ((x, v₂) :: ρ₂) := by
  intro y hy
  simp only [lookupFEnv, lookupCEnv] at hy ⊢
  split at hy
  · rename_i hEq
    simp only [hEq, ↓reduceIte, OptRel]
    exact hv
  · rename_i hNe
    simp only [hNe]
    exact hEnv y hy

/-- Key-aligned field-list low-equivalence (preserved by `EvalFields`, `joinFieldFacetLists`,
    and `taintAllFields` across loop iterations). -/
def FieldsLowEquiv (k : Nat) (ff : List (FieldId × FacetRes))
    (fs₁ fs₂ : List (FieldId × CVal)) : Prop :=
  ∀ fid,
    match lookupFF ff fid with
    | some f => ∃ v₁ v₂, lookupRecVal fs₁ fid = some v₁ ∧ lookupRecVal fs₂ fid = some v₂ ∧
                         LowEquiv k f v₁ v₂
    | none   => lookupRecVal fs₁ fid = none ∧ lookupRecVal fs₂ fid = none

theorem fieldsLowEquiv_mono_step {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {ff : List (FieldId × FacetRes)} {fs₁ fs₂ : List (FieldId × CVal)}
    (h : FieldsLowEquiv k₂ ff fs₁ fs₂) : FieldsLowEquiv k₁ ff fs₁ fs₂ := by
  intro fid
  have hf := h fid
  cases hlk : lookupFF ff fid with
  | none => simpa [hlk] using hf
  | some f =>
    simp only [hlk] at hf ⊢
    obtain ⟨v₁, v₂, h1, h2, hle'⟩ := hf
    exact ⟨v₁, v₂, h1, h2, lowEquiv_mono_step hle f hle'⟩

theorem fieldsLowEquiv_to_rec {k : Nat} {ff : List (FieldId × FacetRes)}
    {fs₁ fs₂ : List (FieldId × CVal)} (h : FieldsLowEquiv k ff fs₁ fs₂) :
    LowEquiv k (.mk .clean .clean .clean ff) (.record fs₁) (.record fs₂) := by
  rw [lowEquiv_rec_iff]
  intro _ fid
  have hf := h fid
  simp only [FacetRes.lookupField, FacetRes.fieldFacets]
  cases hlk : lookupFF ff fid with
  | none =>
    simp only [hlk] at hf
    rw [hf.1, hf.2]
    trivial
  | some f =>
    simp only [hlk] at hf
    obtain ⟨v₁, v₂, h1, h2, hle⟩ := hf
    rw [h1, h2]
    exact hle

theorem lookupFF_taintAllFields (ct : Taint) (ff : List (FieldId × FacetRes)) (fid : FieldId) :
    lookupFF (taintAllFields ct ff) fid = (lookupFF ff fid).map (FacetRes.taintWith ct) := by
  exact lookupFF_map (fun _ r => r.taintWith ct) ff fid

theorem lookupFF_joinFieldFacetLists (a b : List (FieldId × FacetRes)) (fid : FieldId) :
    lookupFF (joinFieldFacetLists a b) fid =
      match lookupFF a fid, lookupFF b fid with
      | some fa, some fb => some (mergeFacetsFC MAX_DEPTH fa fb)
      | some fa, none    => some fa
      | none,    some fb => some fb
      | none,    none    => none := by
  unfold joinFieldFacetLists
  rw [lookupFF_append, lookupFF_map (fun k fa => match lookupFF b k with
    | some fb => mergeFacetsFC MAX_DEPTH fa fb
    | none => fa)]
  cases hlkA : lookupFF a fid with
  | some fa =>
    simp only [Option.map_some]
    cases lookupFF b fid <;> rfl
  | none =>
    simp only [Option.map_none]
    have hfm := lookupFF_filterMap_none a b id fid hlkA
    simp only [id] at hfm
    rw [hfm]
    cases lookupFF b fid <;> rfl

theorem fieldsLowEquiv_taintAllFields {k : Nat} (ct : Taint)
    {ff : List (FieldId × FacetRes)} {fs₁ fs₂ : List (FieldId × CVal)}
    (h : FieldsLowEquiv k ff fs₁ fs₂) :
    FieldsLowEquiv k (taintAllFields ct ff) fs₁ fs₂ := by
  intro fid
  rw [lookupFF_taintAllFields]
  have hf := h fid
  cases hlk : lookupFF ff fid with
  | none => simpa [hlk] using hf
  | some f =>
    simp only [hlk, Option.map_some] at hf ⊢
    obtain ⟨v₁, v₂, h1, h2, hle⟩ := hf
    exact ⟨v₁, v₂, h1, h2, lowEquiv_taintWith k ct f hle⟩

theorem fieldsLowEquiv_join_left {k : Nat} {a b : List (FieldId × FacetRes)}
    {fs₁ fs₂ : List (FieldId × CVal)} (h : FieldsLowEquiv k a fs₁ fs₂)
    (hdom : ∀ fid, lookupFF a fid = none → lookupFF b fid = none) :
    FieldsLowEquiv k (joinFieldFacetLists a b) fs₁ fs₂ := by
  intro fid
  rw [lookupFF_joinFieldFacetLists]
  have hf := h fid
  cases hlkA : lookupFF a fid with
  | some fa =>
    simp only [hlkA] at hf ⊢
    obtain ⟨v₁, v₂, h1, h2, hle⟩ := hf
    cases hlkB : lookupFF b fid with
    | some fb =>
      exact ⟨v₁, v₂, h1, h2, lowEquiv_mergeFacetsFC_left k MAX_DEPTH fa fb hle⟩
    | none =>
      exact ⟨v₁, v₂, h1, h2, hle⟩
  | none =>
    simp only [hlkA, hdom fid hlkA] at hf ⊢
    exact hf

theorem fieldsLowEquiv_join_right {k : Nat} {a b : List (FieldId × FacetRes)}
    {fs₁ fs₂ : List (FieldId × CVal)} (h : FieldsLowEquiv k b fs₁ fs₂)
    (hdom : ∀ fid, lookupFF b fid = none → lookupFF a fid = none) :
    FieldsLowEquiv k (joinFieldFacetLists a b) fs₁ fs₂ := by
  intro fid
  rw [lookupFF_joinFieldFacetLists]
  have hf := h fid
  cases hlkA : lookupFF a fid with
  | some fa =>
    cases hlkB : lookupFF b fid with
    | some fb =>
      simp only [hlkB] at hf
      obtain ⟨v₁, v₂, h1, h2, hle⟩ := hf
      exact ⟨v₁, v₂, h1, h2, lowEquiv_mergeFacetsFC_right k MAX_DEPTH fa fb hle⟩
    | none =>
      have := hdom fid hlkB
      rw [this] at hlkA
      cases hlkA
  | none =>
    cases hlkB : lookupFF b fid with
    | some fb =>
      simp only [hlkB] at hf ⊢
      exact hf
    | none =>
      simp only [hlkB] at hf ⊢
      exact hf

theorem envLowEquiv_append_fields {k : Nat} {ff : List (FieldId × FacetRes)} {fe : FEnv}
    {fs₁ fs₂ : List (FieldId × CVal)} {ρ₁ ρ₂ : CEnv}
    (hFields : FieldsLowEquiv k ff fs₁ fs₂) (hEnv : EnvLowEquiv k fe ρ₁ ρ₂) :
    EnvLowEquiv k (ff ++ fe) (fs₁ ++ ρ₁) (fs₂ ++ ρ₂) := by
  intro x hx
  rw [lookupFEnv_append] at hx ⊢
  rw [lookupCEnv_append, lookupCEnv_append]
  have hf := hFields x
  rw [lookupRecVal_eq_lookupCEnv, lookupRecVal_eq_lookupCEnv] at hf
  cases hlk : lookupFF ff x with
  | some f =>
    simp only [hlk] at hf ⊢
    obtain ⟨v₁, v₂, h1, h2, hle⟩ := hf
    rw [h1, h2]
    exact hle
  | none =>
    simp only [hlk] at hf hx ⊢
    rw [hf.1, hf.2]
    exact hEnv x hx

/- Soundness of fail-closed pattern matching (`bindPatFC` & `patTestTaint` vs `matchPat`):
   when `patTestTaint p sr = .clean` and `LowEquiv k sr v₁ v₂`, both runs produce
   the exact same match/no-match result, and on match produce `EnvLowEquiv` environments. -/
theorem collapseFull_valTaint_ne_clean {sr : FacetRes} (he : sr.elemTaint ≠ .clean) :
    sr.collapseFull.valTaint ≠ .clean := by
  cases sr with
  | mk vt et lt ff =>
    simp only [FacetRes.collapseFull, FacetRes.valTaint, FacetRes.elemTaint, FacetRes.fieldFacets] at he ⊢
    cases vt <;> cases et <;> cases (allFieldTaint ff) <;>
      first | (exfalso; exact he rfl) | decide

mutual
theorem matchPat_lowEquiv (k : Nat) (p : Pat) (fe : FEnv) (ρ₁ ρ₂ : CEnv)
    (sr : FacetRes) (v₁ v₂ : CVal)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (hpt : patTestTaint p sr = .clean)
    (hv : LowEquiv k sr v₁ v₂) :
    OptRel (EnvLowEquiv k (bindPatFC fe p sr)) (matchPat ρ₁ p v₁) (matchPat ρ₂ p v₂) := by
  match p with
  | .wild => exact hEnv
  | .var x => exact envLowEquiv_cons hEnv x sr hv
  | .recPat pfs =>
    simp only [patTestTaint, taint_join_eq_clean_iff] at hpt
    have ⟨hsrv, hrecPt⟩ := hpt
    have hv' := (by unfold LowEquiv at hv; exact hv hsrv : _)
    cases v₁ <;> cases v₂ <;> simp only [matchPat, bindPatFC, OptRel] at hv' ⊢
    · exact matchRecPat_lowEquiv k pfs fe ρ₁ ρ₂ sr _ _ hEnv hsrv hrecPt hv
  | .tupPat ps =>
    simp only [patTestTaint, taint_join_eq_clean_iff] at hpt
    have ⟨hsrv, htupPt⟩ := hpt
    unfold LowEquiv at hv
    have hv' := hv hsrv
    cases v₁ <;> cases v₂ <;> simp only [matchPat, bindPatFC, OptRel] at hv' ⊢
    · exact matchTupPat_lowEquiv k ps fe ρ₁ ρ₂ sr _ _ hEnv hsrv htupPt hv'.1 hv'.2

theorem matchRecPat_lowEquiv (k : Nat) (pfs : List (FieldId × Pat)) (fe : FEnv)
    (ρ₁ ρ₂ : CEnv) (sr : FacetRes) (fs₁ fs₂ : List (FieldId × CVal))
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (hsrv : sr.valTaint = .clean)
    (hpt : recPatTestTaint pfs sr = .clean)
    (hrec : LowEquiv k sr (.record fs₁) (.record fs₂)) :
    OptRel (EnvLowEquiv k (bindRecPatFC fe pfs sr))
      (matchRecPat ρ₁ pfs fs₁) (matchRecPat ρ₂ pfs fs₂) := by
  match pfs with
  | [] => exact hEnv
  | (fid, p) :: rest =>
    simp only [recPatTestTaint, taint_join_eq_clean_iff] at hpt
    simp only [matchRecPat, bindRecPatFC]
    have hf := (lowEquiv_rec_iff k sr fs₁ fs₂).mp hrec hsrv fid
    cases h1 : lookupRecVal fs₁ fid <;> cases h2 : lookupRecVal fs₂ fid <;>
      simp only [h1, h2, OptRel] at hf ⊢
    · rename_i a b
      have hfr : LowEquiv k (patFieldResFC sr fid) a b := by
        simp only [patFieldResFC]
        cases hlk : sr.lookupField fid with
        | some ff =>
          simp only [hlk] at hf ⊢
          exact lowEquiv_taintWith k sr.valTaint ff hf
        | none =>
          simp only [hlk] at hf ⊢
          cases he : sr.elemTaint with
          | clean => exact lowEquiv_of_obsEq k _ (hf he)
          | tainted => exact lowEquiv_of_valTaint_ne_clean (collapseFull_valTaint_ne_clean (by rw [he]; decide)) _ _
          | secret => exact lowEquiv_of_valTaint_ne_clean (collapseFull_valTaint_ne_clean (by rw [he]; decide)) _ _
      have hstep := matchPat_lowEquiv k p fe ρ₁ ρ₂ (patFieldResFC sr fid) a b hEnv hpt.1 hfr
      cases hm1 : matchPat ρ₁ p a <;> cases hm2 : matchPat ρ₂ p b <;>
        simp only [hm1, hm2, OptRel] at hstep ⊢
      · exact matchRecPat_lowEquiv k rest (bindPatFC fe p (patFieldResFC sr fid)) _ _ sr fs₁ fs₂
          hstep hsrv hpt.2 hrec

theorem matchTupPat_lowEquiv (k : Nat) (ps : List Pat) (fe : FEnv)
    (ρ₁ ρ₂ : CEnv) (sr : FacetRes) (vs₁ vs₂ : List CVal)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (hsrv : sr.valTaint = .clean)
    (hpt : tupPatTestTaint ps sr.collapseFull = .clean)
    (hlen : vs₁.length = vs₂.length)
    (helems : sr.elemTaint = .clean → ∀ i, OptRel (ObsEq k) (listGetOpt vs₁ i) (listGetOpt vs₂ i)) :
    OptRel (EnvLowEquiv k (bindTupPatFC fe ps sr.collapseFull))
      (matchTupPat ρ₁ ps vs₁) (matchTupPat ρ₂ ps vs₂) := by
  match ps with
  | [] =>
    cases vs₁ <;> cases vs₂ <;> simp only [matchTupPat, bindTupPatFC, OptRel] at hlen ⊢
    · exact hEnv
    · simp at hlen
    · simp at hlen
  | p :: rest =>
    simp only [tupPatTestTaint, taint_join_eq_clean_iff] at hpt
    cases vs₁ with
    | nil =>
      cases vs₂ with
      | nil => trivial
      | cons _ _ => simp at hlen
    | cons a tl₁ =>
      cases vs₂ with
      | nil => simp at hlen
      | cons b tl₂ =>
        simp only [matchTupPat, bindTupPatFC]
        have hfr : LowEquiv k sr.collapseFull a b := by
          cases he : sr.elemTaint with
          | clean =>
            have h0 := helems he 0
            simp only [listGetOpt, OptRel] at h0
            exact lowEquiv_of_obsEq k _ h0
          | tainted => exact lowEquiv_of_valTaint_ne_clean (collapseFull_valTaint_ne_clean (by rw [he]; decide)) _ _
          | secret => exact lowEquiv_of_valTaint_ne_clean (collapseFull_valTaint_ne_clean (by rw [he]; decide)) _ _
        have hstep := matchPat_lowEquiv k p fe ρ₁ ρ₂ sr.collapseFull a b hEnv hpt.1 hfr
        cases hm1 : matchPat ρ₁ p a <;> cases hm2 : matchPat ρ₂ p b <;>
          simp only [hm1, hm2, OptRel] at hstep ⊢
        · exact matchTupPat_lowEquiv k rest (bindPatFC fe p sr.collapseFull) _ _ sr tl₁ tl₂
            hstep hsrv hpt.2 (by simp at hlen; exact hlen) (fun he i => helems he (i + 1))
end

/-! ## 7. Main Theorem: Two-Execution Semantic Non-Interference (`evalN_noninterference`) -/

def hasKey {α : Type} : List (FieldId × α) → FieldId → Bool
  | [], _ => false
  | (k, _) :: rest, fid => if k == fid then true else hasKey rest fid

theorem lookupFF_eq_none_iff_hasKey_false (l : List (FieldId × FacetRes)) (fid : FieldId) :
    lookupFF l fid = none ↔ hasKey l fid = false := by
  induction l with
  | nil => simp [lookupFF, hasKey]
  | cons hd tl ih =>
    cases hd with
    | mk k v =>
      simp only [lookupFF, hasKey]
      cases (k == fid) with
      | true => simp
      | false => exact ih

theorem inferFields_hasKey (fe : FEnv) (fs : List (FieldId × Expr)) (fid : FieldId) :
    hasKey (inferFields fe fs) fid = hasKey fs fid := by
  induction fs with
  | nil => simp [inferFields, hasKey]
  | cons hd tl ih =>
    cases hd with
    | mk k e =>
      simp only [inferFields, hasKey]
      cases (k == fid) with
      | true => rfl
      | false => exact ih

theorem taintAllFields_hasKey (ct : Taint) (ff : List (FieldId × FacetRes)) (fid : FieldId) :
    hasKey (taintAllFields ct ff) fid = hasKey ff fid := by
  induction ff with
  | nil => simp [taintAllFields, hasKey]
  | cons hd tl ih =>
    cases hd with
    | mk k v =>
      simp only [taintAllFields, List.map_cons, hasKey] at ih ⊢
      cases (k == fid) with
      | true => rfl
      | false => exact ih

theorem joinFieldFacetLists_lookup_none (a b : List (FieldId × FacetRes)) (fid : FieldId) :
    lookupFF (joinFieldFacetLists a b) fid = none ↔
      (lookupFF a fid = none ∧ lookupFF b fid = none) := by
  rw [lookupFF_joinFieldFacetLists]
  cases lookupFF a fid <;> cases lookupFF b fid <;> simp

/- Well-formedness of expressions: every `loopE` updates the same set of declared
   loop field keys as its `inits`. -/
mutual
def ExprWF : Expr → Prop
  | .lit _ _ => True
  | .var _ => True
  | .emptyArr _ => True
  | .pushArr a b => ExprWF a ∧ ExprWF b
  | .arrLen a => ExprWF a
  | .arrIdx a i => ExprWF a ∧ ExprWF i
  | .add a b => ExprWF a ∧ ExprWF b
  | .record fields => FieldsWF fields
  | .fieldProj recv _ => ExprWF recv
  | .tup elems => ListWF elems
  | .tupIdx recv _ => ExprWF recv
  | .ite c t e => ExprWF c ∧ ExprWF t ∧ ExprWF e
  | .matchE s arms => ExprWF s ∧ ArmsWF arms
  | .lam _ body => ExprWF body
  | .app fn arg => ExprWF fn ∧ ExprWF arg
  | .letE _ rhs body => ExprWF rhs ∧ ExprWF body
  | .loopE cond inits updates _ =>
      ExprWF cond ∧ FieldsWF inits ∧ FieldsWF updates ∧
      (∀ fid, hasKey inits fid = hasKey updates fid)

def FieldsWF : List (FieldId × Expr) → Prop
  | [] => True
  | (_, e) :: rest => ExprWF e ∧ FieldsWF rest

def ListWF : List Expr → Prop
  | [] => True
  | e :: rest => ExprWF e ∧ ListWF rest

def ArmsWF : List (Pat × Expr) → Prop
  | [] => True
  | (_, e) :: rest => ExprWF e ∧ ArmsWF rest
end

theorem inferLoopSteps_ct_le (fe : FEnv) (cond : Expr) (updates : List (FieldId × Expr)) :
    ∀ (m : Nat) (ct : Taint) (curFF : List (FieldId × FacetRes)),
      ct ≤ (inferLoopSteps fe cond updates m ct curFF).1
  | 0, ct, _ => by simp only [inferLoopSteps]; exact taint_le_refl ct
  | k + 1, ct, curFF => by
    simp only [inferLoopSteps]
    exact taint_le_trans (taint_le_join_left ct _) (inferLoopSteps_ct_le fe cond updates k _ _)

theorem inferLoopSteps_fields_mono (k : Nat) (fe : FEnv) (cond : Expr)
    (updates : List (FieldId × Expr)) :
    ∀ (m : Nat) (ct : Taint) (curFF : List (FieldId × FacetRes))
      (fs₁ fs₂ : List (FieldId × CVal)),
      (∀ fid, hasKey curFF fid = hasKey updates fid) →
      FieldsLowEquiv k curFF fs₁ fs₂ →
      FieldsLowEquiv k (inferLoopSteps fe cond updates m ct curFF).2 fs₁ fs₂ := by
  intro m
  induction m with
  | zero =>
    intro ct curFF fs₁ fs₂ _ hF
    simpa [inferLoopSteps] using hF
  | succ m ih =>
    intro ct curFF fs₁ fs₂ hKeys hF
    simp only [inferLoopSteps]
    have hUpdKeys : ∀ fid, hasKey (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
        (inferFields (curFF ++ fe) updates)) fid = hasKey curFF fid := by
      intro fid
      rw [taintAllFields_hasKey, inferFields_hasKey, hKeys fid]
    have hdom : ∀ fid, lookupFF curFF fid = none →
        lookupFF (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
          (inferFields (curFF ++ fe) updates)) fid = none := by
      intro fid hnone
      rw [lookupFF_eq_none_iff_hasKey_false] at hnone ⊢
      rw [hUpdKeys fid, hnone]
    have hNextF := fieldsLowEquiv_join_left hF hdom
    have hNextKeys : ∀ fid, hasKey (joinFieldFacetLists curFF
        (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
          (inferFields (curFF ++ fe) updates))) fid = hasKey updates fid := by
      intro fid
      have hiff : lookupFF (joinFieldFacetLists curFF
          (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
            (inferFields (curFF ++ fe) updates))) fid = none ↔ lookupFF curFF fid = none := by
        rw [joinFieldFacetLists_lookup_none]
        exact ⟨fun h => h.1, fun h => ⟨h, hdom fid h⟩⟩
      rw [lookupFF_eq_none_iff_hasKey_false, lookupFF_eq_none_iff_hasKey_false] at hiff
      cases h1 : hasKey (joinFieldFacetLists curFF
          (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
            (inferFields (curFF ++ fe) updates))) fid <;>
        cases h2 : hasKey curFF fid
      · rw [← hKeys fid, h2]
      · simp [h1, h2] at hiff
      · simp [h1, h2] at hiff
      · rw [← hKeys fid, h2]
    exact ih _ _ fs₁ fs₂ hNextKeys hNextF


theorem capDepth_valTaint_ne_clean (d : Nat) (r : FacetRes) (h : r.valTaint ≠ .clean) :
    (capDepth d r).valTaint ≠ .clean := by
  cases d with
  | zero =>
    cases r with
    | mk vt et lt ff =>
      simp only [capDepth, FacetRes.collapse, FacetRes.valTaint, FacetRes.fieldFacets] at h ⊢
      cases vt <;> cases (allFieldTaint ff) <;> first | (exfalso; exact h rfl) | decide
  | succ d =>
    cases r with
    | mk vt et lt ff =>
      simpa [capDepth, FacetRes.valTaint] using h

private theorem prod_lex_sub {k d a b : Nat} (hd : d < k) (hab : a < b) :
    Prod.Lex (· < ·) (· < ·) (k - d, a) (k, b) := by
  by_cases h0 : d = 0
  · subst h0; simpa using Prod.Lex.right k hab
  · exact Prod.Lex.left _ _ (by omega)

/- Main two-execution semantic non-interference theorem for the fail-closed S66
   abstract interpreter (`inferExpr`) over all expressions, records, tuples,
   `if`, `match`, record/tuple patterns, lambdas, applications, arrays, and loops. -/
mutual
theorem evalN_noninterference (k : Nat) {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {e : Expr} {v₁ v₂ : CVal}
    (hwf : ExprWF e)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (he₁ : EvalN n₁ ρ₁ e v₁)
    (he₂ : EvalN n₂ ρ₂ e v₂)
    (hlt : n₁ + n₂ < k) :
    LowEquiv (k - (n₁ + n₂)) (inferExpr fe e) v₁ v₂ := by
  cases he₁ with
  | lit _ _ _ =>
    cases he₂ with
    | lit _ _ _ =>
      unfold LowEquiv; intro _; rfl
  | var h1 =>
    rename_i x
    cases he₂ with
    | var h2 =>
      unfold inferExpr
      by_cases hv : (lookupFEnv fe x).valTaint = .clean
      · have h := hEnv x hv
        rw [h1, h2] at h
        exact lowEquiv_mono_step (by omega) _ h
      · exact lowEquiv_of_valTaint_ne_clean hv _ _
  | emptyArr _ _ =>
    cases he₂ with
    | emptyArr _ _ =>
      unfold LowEquiv; intro _
      refine ⟨rfl, fun _ i => ?_⟩
      simp only [listGetOpt, OptRel]
  | pushArr ha1 hb1 =>
    cases he₂ with
    | pushArr ha2 hb2 =>
      simp only [ExprWF] at hwf
      have iha := evalN_noninterference k hwf.1 hEnv ha1 ha2 (by omega)
      have ihb := evalN_noninterference k hwf.2 hEnv hb1 hb2 (by omega)
      unfold inferExpr
      unfold LowEquiv
      intro hv
      simp only [FacetRes.ofFlat, FacetRes.valTaint, FacetRes.elemTaint] at hv ⊢
      unfold LowEquiv at iha
      have ha' := iha hv
      refine ⟨by simp [ha'.1], fun he i => ?_⟩
      have ⟨hae, hbt⟩ := taint_join_eq_clean_iff.mp he
      rw [listGetOpt_append_singleton, listGetOpt_append_singleton, ha'.1]
      split
      · exact optRel_mono (fun _ _ hx => obsEq_mono (by omega) hx) (ha'.2 hae i)
      · split
        · exact obsEq_mono (by omega) (obsEq_of_lowEquiv_totalClean _ _ hbt ihb)
        · trivial
  | arrLen ha1 =>
    cases he₂ with
    | arrLen ha2 =>
      simp only [ExprWF] at hwf
      have iha := evalN_noninterference k hwf hEnv ha1 ha2 (by omega)
      unfold inferExpr; unfold LowEquiv; intro hv
      simp only [FacetRes.ofScalar, FacetRes.valTaint] at hv
      unfold LowEquiv at iha
      exact (iha hv).1
  | arrIdx ha1 hi1 hg1 =>
    rename_i na1 ni1 a i xs1 idx1
    cases he₂ with
    | arrIdx ha2 hi2 hg2 =>
      rename_i na2 ni2 xs2 idx2
      simp only [ExprWF] at hwf
      have iha := evalN_noninterference k hwf.1 hEnv ha1 ha2 (by omega)
      have ihi := evalN_noninterference k hwf.2 hEnv hi1 hi2 (by omega)
      unfold inferExpr
      by_cases hv : (((inferExpr fe a).valTaint.join (inferExpr fe a).elemTaint).join (inferExpr fe i).valTaint) = .clean
      · have ⟨h12, hiv⟩ := taint_join_eq_clean_iff.mp hv
        have ⟨hav, hae⟩ := taint_join_eq_clean_iff.mp h12
        have hidx : idx1 = idx2 := by unfold LowEquiv at ihi; exact ihi hiv
        subst hidx
        unfold LowEquiv at iha
        have hget := (iha hav).2 hae idx1
        rw [hg1, hg2] at hget
        exact lowEquiv_of_obsEq _ _ (obsEq_mono (by omega) hget)
      · exact lowEquiv_of_valTaint_ne_clean (by simpa [FacetRes.ofFlat, FacetRes.valTaint] using hv) _ _
  | add ha1 hb1 =>
    cases he₂ with
    | add ha2 hb2 =>
      simp only [ExprWF] at hwf
      have iha := evalN_noninterference k hwf.1 hEnv ha1 ha2 (by omega)
      have ihb := evalN_noninterference k hwf.2 hEnv hb1 hb2 (by omega)
      unfold inferExpr; unfold LowEquiv; intro hv
      simp only [FacetRes.ofScalar, FacetRes.valTaint] at hv
      have ⟨hav, hbv⟩ := taint_join_eq_clean_iff.mp hv
      unfold LowEquiv at iha ihb
      rw [iha hav, ihb hbv]
  | record hf1 =>
    cases he₂ with
    | record hf2 =>
      simp only [ExprWF] at hwf
      have ihf := evalFields_noninterference k hwf hEnv hf1 hf2 (by omega)
      unfold inferExpr
      exact lowEquiv_capDepth _ MAX_DEPTH _
        (lowEquiv_mono_step (by omega) _ (fieldsLowEquiv_to_rec ihf))
  | fieldProj hr1 hl1 =>
    rename_i nr1 recv fid fs1
    cases he₂ with
    | fieldProj hr2 hl2 =>
      rename_i nr2 fs2
      simp only [ExprWF] at hwf
      have ihr := evalN_noninterference k hwf hEnv hr1 hr2 (by omega)
      unfold inferExpr
      unfold combineFieldResFC
      cases hr : inferExpr fe recv with
      | mk rvt ret rlt rff =>
        rw [hr] at ihr
        cases hlk : (FacetRes.mk rvt ret rlt rff).lookupField fid with
        | some ff =>
          by_cases hrv : rvt = .clean
          · have hrec := (lowEquiv_rec_iff _ _ fs1 fs2).mp ihr hrv fid
            rw [hl1, hl2, hlk] at hrec
            exact lowEquiv_taintWith _ _ _ (lowEquiv_mono_step (by omega) _ hrec)
          · apply lowEquiv_of_valTaint_ne_clean
            cases ff with
            | mk vff _ _ _ =>
              simp only [FacetRes.taintWith, FacetRes.valTaint]
              cases rvt <;> cases vff <;> first | (exfalso; exact hrv rfl) | decide
        | none =>
          by_cases hrv : rvt = .clean
          · have hrec := (lowEquiv_rec_iff _ _ fs1 fs2).mp ihr hrv fid
            rw [hl1, hl2, hlk] at hrec
            by_cases hre : ret = .clean
            · exact lowEquiv_of_obsEq _ _ (obsEq_mono (by omega) (hrec hre))
            · apply lowEquiv_of_valTaint_ne_clean
              simp only [FacetRes.ofFlat, FacetRes.valTaint, FacetRes.elemTaint, hrv]
              cases ret <;> first | (exfalso; exact hre rfl) | decide
          · apply lowEquiv_of_valTaint_ne_clean
            simp only [FacetRes.ofFlat, FacetRes.valTaint, FacetRes.elemTaint]
            cases rvt <;> cases ret <;> first | (exfalso; exact hrv rfl) | decide
  | tup hl1 =>
    rename_i nl1 elems vs1
    cases he₂ with
    | tup hl2 =>
      simp only [ExprWF] at hwf
      unfold inferExpr
      by_cases ht : inferListTotal fe elems = .clean
      · have ihl := evalList_noninterference k hwf hEnv ht hl1 hl2 (by omega)
        exact lowEquiv_of_obsEq _ _ (obsEq_mono (by omega) ((obsEq_tup_iff _ _ _).mpr ihl))
      · exact lowEquiv_of_valTaint_ne_clean (by simpa [finishTupFC, FacetRes.valTaint] using ht) _ _
  | tupIdx hr1 hg1 =>
    rename_i nr1 recv idx ts1
    cases he₂ with
    | tupIdx hr2 hg2 =>
      simp only [ExprWF] at hwf
      have ihr := evalN_noninterference k hwf hEnv hr1 hr2 (by omega)
      unfold inferExpr
      by_cases ht : (inferExpr fe recv).valTaint.join (inferExpr fe recv).elemTaint = .clean
      · have ⟨hrv, hre⟩ := taint_join_eq_clean_iff.mp ht
        unfold LowEquiv at ihr
        have hget := (ihr hrv).2 hre idx
        rw [hg1, hg2] at hget
        exact lowEquiv_of_obsEq _ _ (obsEq_mono (by omega) hget)
      · exact lowEquiv_of_valTaint_ne_clean (by simpa [FacetRes.ofFlat, FacetRes.valTaint] using ht) _ _
  | iteTrue hc1 hne1 ht1 =>
    rename_i nc1 nt1 cond tE eE c1
    cases he₂ with
    | iteTrue hc2 _ ht2 =>
      simp only [ExprWF] at hwf
      have iht := evalN_noninterference k hwf.2.1 hEnv ht1 ht2 (by omega)
      unfold inferExpr; unfold combineIfResFC
      exact lowEquiv_taintWith _ _ _
        (lowEquiv_mergeFacetsFC_left _ MAX_DEPTH _ _ (lowEquiv_mono_step (by omega) _ iht))
    | iteFalse hc2 _ =>
      simp only [ExprWF] at hwf
      have ihc := evalN_noninterference k hwf.1 hEnv hc1 hc2 (by omega)
      unfold inferExpr; unfold combineIfResFC
      cases hc : inferExpr fe cond with
      | mk cvt cet clt cff =>
        rw [hc] at ihc
        by_cases hcv : cvt = .clean
        · unfold LowEquiv at ihc
          exact False.elim (hne1 (ihc hcv))
        · apply lowEquiv_of_valTaint_ne_clean
          cases hmr : mergeFacetsFC MAX_DEPTH (inferExpr fe tE) (inferExpr fe eE) with
          | mk vm _ _ _ =>
            simp only [FacetRes.taintWith, FacetRes.valTaint]
            cases cvt <;> cases vm <;> first | (exfalso; exact hcv rfl) | decide
  | iteFalse hc1 he1 =>
    rename_i nc1 ne1 cond tE eE
    cases he₂ with
    | iteFalse hc2 he2 =>
      simp only [ExprWF] at hwf
      have ihe := evalN_noninterference k hwf.2.2 hEnv he1 he2 (by omega)
      unfold inferExpr; unfold combineIfResFC
      exact lowEquiv_taintWith _ _ _
        (lowEquiv_mergeFacetsFC_right _ MAX_DEPTH _ _ (lowEquiv_mono_step (by omega) _ ihe))
    | iteTrue hc2 hne2 _ =>
      simp only [ExprWF] at hwf
      have ihc := evalN_noninterference k hwf.1 hEnv hc1 hc2 (by omega)
      unfold inferExpr; unfold combineIfResFC
      cases hc : inferExpr fe cond with
      | mk cvt cet clt cff =>
        rw [hc] at ihc
        by_cases hcv : cvt = .clean
        · unfold LowEquiv at ihc
          exact False.elim (hne2 (ihc hcv).symm)
        · apply lowEquiv_of_valTaint_ne_clean
          cases hmr : mergeFacetsFC MAX_DEPTH (inferExpr fe tE) (inferExpr fe eE) with
          | mk vm _ _ _ =>
            simp only [FacetRes.taintWith, FacetRes.valTaint]
            cases cvt <;> cases vm <;> first | (exfalso; exact hcv rfl) | decide
  | matchE hs1 ha1 =>
    rename_i ns1 na1 scrut arms sv1
    cases he₂ with
    | matchE hs2 ha2 =>
      rename_i ns2 na2 sv2
      simp only [ExprWF] at hwf
      have ihs := evalN_noninterference k hwf.1 hEnv hs1 hs2 (by omega)
      unfold inferExpr
      by_cases ht : (inferExpr fe scrut).valTaint.join (inferMatchArms fe (inferExpr fe scrut) arms) = .clean
      · have ⟨_, harmT⟩ := taint_join_eq_clean_iff.mp ht
        have hobs := evalArms_noninterference (k - (ns1 + ns2)) hwf.2
          (envLowEquiv_mono_step (by omega) hEnv) ihs harmT ha1 ha2 (by omega)
        exact lowEquiv_of_obsEq _ _ (obsEq_mono (by omega) hobs)
      · exact lowEquiv_of_valTaint_ne_clean (by simpa [finishMatchFC, FacetRes.valTaint] using ht) _ _
  | lam _ param body =>
    cases he₂ with
    | lam _ _ _ =>
      simp only [ExprWF] at hwf
      unfold inferExpr; unfold finishLamFC; unfold LowEquiv
      intro _ hbr j hj a₁ a₂ ha m₁ m₂ r₁ r₂ hm1 hm2 hmlt
      have hEnv' := envLowEquiv_cons (envLowEquiv_mono_step (by omega) hEnv) param
        FacetRes.clean (lowEquiv_of_obsEq j FacetRes.clean ha)
      have ihb := evalN_noninterference j hwf hEnv' hm1 hm2 hmlt
      exact obsEq_of_lowEquiv_totalClean _ _ hbr ihb
  | app hf1 ha1 hb1 =>
    rename_i nf1 na1 nb1 fn arg cenv1 p1 b1 av1
    cases he₂ with
    | app hf2 ha2 hb2 =>
      rename_i nf2 na2 nb2 cenv2 p2 b2 av2
      simp only [ExprWF] at hwf
      have ihf := evalN_noninterference k hwf.1 hEnv hf1 hf2 (by omega)
      have iha := evalN_noninterference k hwf.2 hEnv ha1 ha2 (by omega)
      unfold inferExpr
      by_cases ht : (((inferExpr fe fn).valTaint.join (inferExpr fe fn).lamTaint).join (inferExpr fe arg).totalTaint) = .clean
      · have ⟨h12, hat⟩ := taint_join_eq_clean_iff.mp ht
        have ⟨hfv, hfl⟩ := taint_join_eq_clean_iff.mp h12
        have hargObs := obsEq_of_lowEquiv_totalClean _ _ hat iha
        let j := k - (nf1 + nf2 + na1 + na2 + 1)
        have hjlt : j < k - (nf1 + nf2) := by omega
        have hjle : j ≤ k - (na1 + na2) := by omega
        have hblt : nb1 + nb2 < j := by omega
        unfold LowEquiv at ihf
        have hresObs := ihf hfv hfl j hjlt _ _ (obsEq_mono hjle hargObs) nb1 nb2 v₁ v₂ hb1 hb2 hblt
        exact lowEquiv_of_obsEq _ _ (obsEq_mono (by omega) hresObs)
      · exact lowEquiv_of_valTaint_ne_clean (by simpa [FacetRes.ofFlat, FacetRes.valTaint] using ht) _ _
  | letE hr1 hb1 =>
    rename_i nr1 nb1 x rhs body rv1
    cases he₂ with
    | letE hr2 hb2 =>
      rename_i nr2 nb2 rv2
      simp only [ExprWF] at hwf
      have ihr := evalN_noninterference k hwf.1 hEnv hr1 hr2 (by omega)
      have hEnv' := envLowEquiv_cons (envLowEquiv_mono_step (by omega) hEnv) x (inferExpr fe rhs) ihr
      have ihb := evalN_noninterference (k - (nr1 + nr2)) hwf.2 hEnv' hb1 hb2 (by omega)
      unfold inferExpr
      exact lowEquiv_mono_step (by omega) _ ihb
  | loopE hi1 hl1 =>
    rename_i ni1 nl1 cond inits updates iters initVs1 finalVs1
    cases he₂ with
    | loopE hi2 hl2 =>
      rename_i ni2 nl2 initVs2 finalVs2
      simp only [ExprWF] at hwf
      have ihi := evalFields_noninterference k hwf.2.1 hEnv hi1 hi2 (by omega)
      unfold inferExpr
      let initFF := inferFields fe inits
      let res := inferLoopSteps fe cond updates iters .clean initFF
      by_cases hct : res.1 = .clean
      · have hKeys : ∀ fid, hasKey initFF fid = hasKey updates fid := by
          intro fid
          change hasKey (inferFields fe inits) fid = hasKey updates fid
          rw [inferFields_hasKey, hwf.2.2.2 fid]
        have ihl := evalLoop_noninterference (k - (ni1 + ni2)) hwf.1 hwf.2.2.1
          (envLowEquiv_mono_step (by omega) hEnv) hKeys ihi hct hl1 hl2 (by omega)
        have hrec := fieldsLowEquiv_to_rec (fieldsLowEquiv_taintAllFields res.1 ihl)
        change LowEquiv _ (capDepth MAX_DEPTH (.mk res.1 res.1 .clean (taintAllFields res.1 res.2))) _ _
        rw [hct] at hrec ⊢
        exact lowEquiv_capDepth _ MAX_DEPTH _ (lowEquiv_mono_step (by omega) _ hrec)
      · change LowEquiv _ (capDepth MAX_DEPTH (.mk res.1 res.1 .clean (taintAllFields res.1 res.2))) _ _
        exact lowEquiv_of_valTaint_ne_clean
          (capDepth_valTaint_ne_clean MAX_DEPTH (.mk res.1 res.1 .clean (taintAllFields res.1 res.2)) hct) _ _
termination_by (k, n₁ + n₂)
decreasing_by
  all_goals
    simp_wf
    first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply prod_lex_sub <;> omega)

theorem evalFields_noninterference (k : Nat) {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {fields : List (FieldId × Expr)} {vs₁ vs₂ : List (FieldId × CVal)}
    (hwf : FieldsWF fields)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (hf₁ : EvalFields n₁ ρ₁ fields vs₁)
    (hf₂ : EvalFields n₂ ρ₂ fields vs₂)
    (hlt : n₁ + n₂ < k) :
    FieldsLowEquiv (k - (n₁ + n₂)) (inferFields fe fields) vs₁ vs₂ := by
  cases hf₁ with
  | nil _ =>
    cases hf₂ with
    | nil _ =>
      intro fid
      simp [inferFields, lookupFF, lookupRecVal]
  | cons he1 hr1 =>
    rename_i ne1 nr1 fid e rest v1 rs1
    cases hf₂ with
    | cons he2 hr2 =>
      rename_i ne2 nr2 v2 rs2
      simp only [FieldsWF] at hwf
      have ihe := evalN_noninterference k hwf.1 hEnv he1 he2 (by omega)
      have ihr := evalFields_noninterference k hwf.2 hEnv hr1 hr2 (by omega)
      intro fid'
      simp only [inferFields, lookupFF, lookupRecVal]
      cases (fid == fid') with
      | true =>
        exact ⟨v1, v2, rfl, rfl, lowEquiv_mono_step (by omega) _ ihe⟩
      | false =>
        have h := ihr fid'
        cases hlk : lookupFF (inferFields fe rest) fid' with
        | none => simpa [hlk] using h
        | some f =>
          simp only [hlk] at h ⊢
          obtain ⟨a, b, ha, hb, hle⟩ := h
          exact ⟨a, b, ha, hb, lowEquiv_mono_step (by omega) f hle⟩
termination_by (k, n₁ + n₂)
decreasing_by
  all_goals
    simp_wf
    first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply prod_lex_sub <;> omega)

theorem evalList_noninterference (k : Nat) {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {elems : List Expr} {vs₁ vs₂ : List CVal}
    (hwf : ListWF elems)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (ht : inferListTotal fe elems = .clean)
    (hl₁ : EvalList n₁ ρ₁ elems vs₁)
    (hl₂ : EvalList n₂ ρ₂ elems vs₂)
    (hlt : n₁ + n₂ < k) :
    vs₁.length = vs₂.length ∧
      ∀ i, OptRel (ObsEq (k - (n₁ + n₂))) (listGetOpt vs₁ i) (listGetOpt vs₂ i) := by
  cases hl₁ with
  | nil _ =>
    cases hl₂ with
    | nil _ =>
      refine ⟨rfl, fun _ => ?_⟩
      simp only [listGetOpt, OptRel]
  | cons he1 hr1 =>
    cases hl₂ with
    | cons he2 hr2 =>
      simp only [ListWF] at hwf
      simp only [inferListTotal, taint_join_eq_clean_iff] at ht
      have ihe := evalN_noninterference k hwf.1 hEnv he1 he2 (by omega)
      have ihr := evalList_noninterference k hwf.2 hEnv ht.2 hr1 hr2 (by omega)
      refine ⟨by simp [ihr.1], fun i => ?_⟩
      cases i with
      | zero =>
        simp only [listGetOpt, OptRel]
        exact obsEq_mono (by omega) (obsEq_of_lowEquiv_totalClean _ _ ht.1 ihe)
      | succ i =>
        exact optRel_mono (fun _ _ hx => obsEq_mono (by omega) hx) (ihr.2 i)
termination_by (k, n₁ + n₂)
decreasing_by
  all_goals
    simp_wf
    first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply prod_lex_sub <;> omega)

theorem evalArms_noninterference (k : Nat) {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {sr : FacetRes} {sv₁ sv₂ : CVal} {arms : List (Pat × Expr)} {v₁ v₂ : CVal}
    (hwf : ArmsWF arms)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (hsv : LowEquiv k sr sv₁ sv₂)
    (harmT : inferMatchArms fe sr arms = .clean)
    (ha₁ : EvalArms n₁ ρ₁ sv₁ arms v₁)
    (ha₂ : EvalArms n₂ ρ₂ sv₂ arms v₂)
    (hlt : n₁ + n₂ < k) :
    ObsEq (k - (n₁ + n₂)) v₁ v₂ := by
  cases ha₁ with
  | hit hm1 hb1 =>
    rename_i nb1 p body rest ρ1'
    cases ha₂ with
    | hit hm2 hb2 =>
      simp only [ArmsWF] at hwf
      simp only [inferMatchArms, stepMatchFC, taint_join_eq_clean_iff] at harmT
      have hmp := matchPat_lowEquiv k p fe ρ₁ ρ₂ sr sv₁ sv₂ hEnv harmT.1.2 hsv
      rw [hm1, hm2] at hmp
      have ihb := evalN_noninterference k hwf.1 hmp hb1 hb2 (by omega)
      exact obsEq_mono (by omega) (obsEq_of_lowEquiv_totalClean _ _ harmT.2 ihb)
    | miss hm2 _ =>
      simp only [ArmsWF] at hwf
      simp only [inferMatchArms, stepMatchFC, taint_join_eq_clean_iff] at harmT
      have hmp := matchPat_lowEquiv k p fe ρ₁ ρ₂ sr sv₁ sv₂ hEnv harmT.1.2 hsv
      rw [hm1, hm2] at hmp
      exact False.elim hmp
  | miss hm1 hr1 =>
    rename_i nr1 p body rest
    cases ha₂ with
    | miss hm2 hr2 =>
      simp only [ArmsWF] at hwf
      simp only [inferMatchArms, stepMatchFC, taint_join_eq_clean_iff] at harmT
      have ihr := evalArms_noninterference k hwf.2 hEnv hsv harmT.1.1 hr1 hr2 (by omega)
      exact obsEq_mono (by omega) ihr
    | hit hm2 _ =>
      simp only [ArmsWF] at hwf
      simp only [inferMatchArms, stepMatchFC, taint_join_eq_clean_iff] at harmT
      have hmp := matchPat_lowEquiv k p fe ρ₁ ρ₂ sr sv₁ sv₂ hEnv harmT.1.2 hsv
      rw [hm1, hm2] at hmp
      exact False.elim hmp
termination_by (k, n₁ + n₂)
decreasing_by
  all_goals
    simp_wf
    first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply prod_lex_sub <;> omega)

theorem evalLoop_noninterference (k : Nat) {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {cond : Expr} {updates : List (FieldId × Expr)} {iters : Nat}
    {ct : Taint} {curFF : List (FieldId × FacetRes)}
    {cur₁ cur₂ final₁ final₂ : List (FieldId × CVal)}
    (hwfC : ExprWF cond)
    (hwfU : FieldsWF updates)
    (hEnv : EnvLowEquiv k fe ρ₁ ρ₂)
    (hKeys : ∀ fid, hasKey curFF fid = hasKey updates fid)
    (hCur : FieldsLowEquiv k curFF cur₁ cur₂)
    (hct : (inferLoopSteps fe cond updates iters ct curFF).1 = .clean)
    (hl₁ : EvalLoop n₁ ρ₁ cond updates iters cur₁ final₁)
    (hl₂ : EvalLoop n₂ ρ₂ cond updates iters cur₂ final₂)
    (hlt : n₁ + n₂ < k) :
    FieldsLowEquiv (k - (n₁ + n₂)) (inferLoopSteps fe cond updates iters ct curFF).2 final₁ final₂ := by
  cases hl₁ with
  | zero _ _ _ _ =>
    cases hl₂ with
    | zero _ _ _ _ =>
      simpa [inferLoopSteps] using fieldsLowEquiv_mono_step (by omega) hCur
  | stop hc1 =>
    rename_i nc1 m
    cases hl₂ with
    | stop _ =>
      exact fieldsLowEquiv_mono_step (by omega)
        (inferLoopSteps_fields_mono k fe cond updates (m + 1) ct curFF cur₁ cur₂ hKeys hCur)
    | step hc2 hne2 _ _ =>
      have hctStep : ct.join (inferExpr (curFF ++ fe) cond).valTaint = .clean := by
        have hle := inferLoopSteps_ct_le fe cond updates m
          (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
          (joinFieldFacetLists curFF
            (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
              (inferFields (curFF ++ fe) updates)))
        simp only [inferLoopSteps] at hct
        rw [hct] at hle
        exact taint_le_clean_iff.mp hle
      have hcv := (taint_join_eq_clean_iff.mp hctStep).2
      have ihc := evalN_noninterference k hwfC (envLowEquiv_append_fields hCur hEnv) hc1 hc2 (by omega)
      unfold LowEquiv at ihc
      exact False.elim (hne2 (ihc hcv).symm)
  | step hc1 hne1 hu1 hrest1 =>
    rename_i nc1 nu1 nl1 m nxt1 c1
    cases hl₂ with
    | stop hc2 =>
      have hctStep : ct.join (inferExpr (curFF ++ fe) cond).valTaint = .clean := by
        have hle := inferLoopSteps_ct_le fe cond updates m
          (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
          (joinFieldFacetLists curFF
            (taintAllFields (ct.join (inferExpr (curFF ++ fe) cond).valTaint)
              (inferFields (curFF ++ fe) updates)))
        simp only [inferLoopSteps] at hct
        rw [hct] at hle
        exact taint_le_clean_iff.mp hle
      have hcv := (taint_join_eq_clean_iff.mp hctStep).2
      have ihc := evalN_noninterference k hwfC (envLowEquiv_append_fields hCur hEnv) hc1 hc2 (by omega)
      unfold LowEquiv at ihc
      exact False.elim (hne1 (ihc hcv))
    | step hc2 hne2 hu2 hrest2 =>
      rename_i nc2 nu2 nl2 nxt2 c2
      simp only [inferLoopSteps] at hct ⊢
      have ihu := evalFields_noninterference k hwfU (envLowEquiv_append_fields hCur hEnv) hu1 hu2 (by omega)
      let ct' := ct.join (inferExpr (curFF ++ fe) cond).valTaint
      let updFF := taintAllFields ct' (inferFields (curFF ++ fe) updates)
      let nextFF := joinFieldFacetLists curFF updFF
      have hdomR : ∀ fid, lookupFF updFF fid = none → lookupFF curFF fid = none := by
        intro fid hnone
        rw [lookupFF_eq_none_iff_hasKey_false] at hnone ⊢
        change hasKey (taintAllFields ct' (inferFields (curFF ++ fe) updates)) fid = false at hnone
        rw [taintAllFields_hasKey, inferFields_hasKey] at hnone
        rw [hKeys fid, hnone]
      have hNextF : FieldsLowEquiv (k - (nu1 + nu2)) nextFF nxt1 nxt2 :=
        fieldsLowEquiv_join_right (fieldsLowEquiv_taintAllFields ct' ihu) hdomR
      have hNextKeys : ∀ fid, hasKey nextFF fid = hasKey updates fid := by
        intro fid
        have hiff : lookupFF nextFF fid = none ↔ lookupFF updFF fid = none := by
          change lookupFF (joinFieldFacetLists curFF updFF) fid = none ↔ lookupFF updFF fid = none
          rw [joinFieldFacetLists_lookup_none]
          exact ⟨fun h => h.2, fun h => ⟨hdomR fid h, h⟩⟩
        rw [lookupFF_eq_none_iff_hasKey_false, lookupFF_eq_none_iff_hasKey_false] at hiff
        change hasKey nextFF fid = false ↔
          hasKey (taintAllFields ct' (inferFields (curFF ++ fe) updates)) fid = false at hiff
        rw [taintAllFields_hasKey, inferFields_hasKey] at hiff
        cases h1 : hasKey nextFF fid <;> cases h2 : hasKey updates fid <;> simp [h1, h2] at hiff ⊢
      have ihrest := evalLoop_noninterference (k - (nu1 + nu2)) hwfC hwfU
        (envLowEquiv_mono_step (by omega) hEnv) hNextKeys hNextF hct hrest1 hrest2 (by omega)
      exact fieldsLowEquiv_mono_step (by omega) ihrest
termination_by (k, n₁ + n₂)
decreasing_by
  all_goals
    simp_wf
    first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply prod_lex_sub <;> omega)
end

/-- Corollary 1: Public sink non-interference.
    Any well-formed expression passing `sinkSafe` (`totalTaint = .clean`) evaluates
    to the exact same concrete `Nat` scalar across arbitrary changes to secret inputs
    or secret record fields at any depth (including tuples, `match`, record patterns,
    lambdas, loops, and nesting > 4). -/
theorem public_sink_noninterference {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {e : Expr} {s₁ s₂ : Nat}
    (hwf : ExprWF e)
    (hEnv : EnvLowEquiv (n₁ + n₂ + 1) fe ρ₁ ρ₂)
    (hsafe : sinkSafe (inferExpr fe e) = true)
    (he₁ : EvalN n₁ ρ₁ e (.scalar s₁))
    (he₂ : EvalN n₂ ρ₂ e (.scalar s₂)) :
    s₁ = s₂ := by
  have hle := evalN_noninterference (n₁ + n₂ + 1) hwf hEnv he₁ he₂ (by omega)
  simp only [sinkSafe, beq_iff_eq] at hsafe
  have hv := ((totalTaint_clean_iff _).mp hsafe).1
  unfold LowEquiv at hle
  exact hle hv

/-- Corollary 2: Callable return non-interference (`check_callable_taint` with
    fail-closed `fieldFacetsAnyTaintFC MAX_DEPTH`). -/
theorem callable_return_noninterference {n₁ n₂ : Nat} {fe : FEnv} {ρ₁ ρ₂ : CEnv}
    {e : Expr} {s₁ s₂ : Nat}
    (hwf : ExprWF e)
    (hEnv : EnvLowEquiv (n₁ + n₂ + 1) fe ρ₁ ρ₂)
    (hsafe : callableReturnSafeFC (inferExpr fe e) = true)
    (he₁ : EvalN n₁ ρ₁ e (.scalar s₁))
    (he₂ : EvalN n₂ ρ₂ e (.scalar s₂)) :
    s₁ = s₂ :=
  public_sink_noninterference hwf hEnv
    (callableReturnSafeFC_implies_sinkSafe _ hsafe) he₁ he₂

/-! ## 8. Precision Theorem: Disjoint Public Fields in Loops Stay `.clean` -/

/-- A concrete loop state with:
    - field 0 (`pub_count`): clean counter incremented each iteration,
    - field 1 (`sec_arr`): clean array receiving a `.secret` element each iteration. -/
def exLoopExpr : Expr :=
  .loopE
    (.lit 1 .clean)
    [(0, .lit 0 .clean), (1, .emptyArr .clean)]
    [(0, .add (.var 0) (.lit 1 .clean)), (1, .pushArr (.var 1) (.lit 42 .secret))]
    3

theorem exLoopExpr_wf : ExprWF exLoopExpr := by
  refine ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, ?_⟩
  intro fid
  simp [hasKey]

/-- Concrete reduced summary of `exLoopExpr` computed by the fail-closed S66 interpreter
    (invariant to any outer environment `fe`, since fields `0` and `1` are loop-bound). -/
theorem inferExpr_exLoopExpr (fe : FEnv) :
    inferExpr fe exLoopExpr =
      .mk .clean .clean .clean
        [(0, .mk .clean .clean .clean []),
         (1, .mk .clean .secret .clean [])] := by
  simp [exLoopExpr, inferExpr, inferFields, inferLoopSteps, taintAllFields,
    joinFieldFacetLists, mergeFacetsFC, mergeUnbounded,
    lookupFEnv, lookupFF, capDepth, capDepthList, MAX_DEPTH,
    FacetRes.ofScalar, FacetRes.ofFlat, FacetRes.taintWith, FacetRes.totalTaint,
    FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint, FacetRes.fieldFacets,
    allFieldTaint, Taint.join]

/-- Precision Theorem:
    1. Disjoint public field `loop.pub_count` remains `.clean` (`sinkSafe = true`).
    2. `.len` of secret-element array `loop.sec_arr.len` remains `.clean` (`sinkSafe = true`).
    3. Indexing secret-element array `loop.sec_arr[0]` is `.secret` (`sinkSafe = false`).
    4. Passing the loop record through any non-field-preserving boundary (tuple, `match`,
       or lambda) fails closed (`totalTaint = .secret`, `sinkSafe = false`). -/
theorem loop_disjoint_public_field_precision :
    (inferExpr [] (.fieldProj exLoopExpr 0)).totalTaint = .clean ∧
    sinkSafe (inferExpr [] (.fieldProj exLoopExpr 0)) = true ∧
    (inferExpr [] (.arrLen (.fieldProj exLoopExpr 1))).totalTaint = .clean ∧
    sinkSafe (inferExpr [] (.arrLen (.fieldProj exLoopExpr 1))) = true ∧
    (inferExpr [] (.arrIdx (.fieldProj exLoopExpr 1) (.lit 0 .clean))).totalTaint = .secret ∧
    sinkSafe (inferExpr [] (.tup [exLoopExpr])) = false ∧
    sinkSafe (inferExpr [] (.matchE (.lit 0 .clean) [(.wild, exLoopExpr)])) = false ∧
    sinkSafe (inferExpr [] (.lam 99 exLoopExpr)) = false := by
  simp [inferExpr, inferExpr_exLoopExpr, inferListTotal, inferMatchArms,
    combineFieldResFC, finishTupFC, stepMatchFC, finishMatchFC, finishLamFC,
    patTestTaint, bindPatFC, sinkSafe, FacetRes.totalTaint, FacetRes.lookupField,
    FacetRes.taintWith, FacetRes.ofScalar, FacetRes.ofFlat, FacetRes.valTaint,
    FacetRes.elemTaint, FacetRes.lamTaint, FacetRes.fieldFacets,
    allFieldTaint, lookupFF, Taint.join]

/-! ## 9. Negative Counterexample Theorems: All 5 Pre-Fix S66 Bug Classes Ruled Out -/

/-- Shared secret-carrying record expression `{ field 0 = 0 (clean), field 1 = x_sec }`
    where variable `0` is `.secret` in `secEnv`. -/
def secFEnv : FEnv := [(0, FacetRes.ofScalar .secret)]
def secCEnv1 : CEnv := [(0, .scalar 10)]
def secCEnv2 : CEnv := [(0, .scalar 99)]
def secRecExpr : Expr := .record [(0, .lit 0 .clean), (1, .var 0)]

theorem secEnv_lowEquiv (k : Nat) : EnvLowEquiv k secFEnv secCEnv1 secCEnv2 := by
  intro x hx
  simp only [secFEnv, lookupFEnv] at hx
  cases h : (0 == x) with
  | true =>
    simp only [h, ↓reduceIte, FacetRes.ofScalar, FacetRes.valTaint] at hx
    cases hx
  | false =>
    simp [secCEnv1, secCEnv2, lookupCEnv, h, OptRel]

theorem inferExpr_secRecExpr :
    inferExpr secFEnv secRecExpr =
      .mk .clean .clean .clean
        [(0, .mk .clean .clean .clean []),
         (1, .mk .secret .clean .clean [])] := by
  simp [secRecExpr, secFEnv, inferExpr, inferFields, lookupFEnv,
    capDepth, capDepthList, MAX_DEPTH, FacetRes.ofScalar]

/-! ### Bug 1: Tuples (`infer_e_list` + `combine_seq_res_cx` dropping `field_facets`) -/

/-- Pre-fix buggy tuple rule mirroring `static_ext_elem.zed:89-103` &
    `static_ext_elem_aux.zed:296-300`: joins only `valTaint` and `elemTaint`,
    dropping `fieldFacets`. -/
def buggyInferList (fe : FEnv) : List Expr → Taint
  | [] => .clean
  | hd :: tl =>
    let r := inferExpr fe hd
    (r.valTaint.join r.elemTaint).join (buggyInferList fe tl)

def buggyInferTup (fe : FEnv) (elems : List Expr) : FacetRes :=
  let t := buggyInferList fe elems
  .mk t t .clean []

/-- Bug 1 Counterexample: pre-fix tuple inference falsely marks `( { pub=0, sec=x_sec } )`
    as `sinkSafe = true`, even though concrete runs leak `10 ≠ 99` via `(tupIdx t 0).sec`! -/
theorem bug1_tuple_drops_field_facets_leaks :
    sinkSafe (buggyInferTup secFEnv [secRecExpr]) = true ∧
    (∃ n₁ n₂,
      EvalN n₁ secCEnv1 (.fieldProj (.tupIdx (.tup [secRecExpr]) 0) 1) (.scalar 10) ∧
      EvalN n₂ secCEnv2 (.fieldProj (.tupIdx (.tup [secRecExpr]) 0) 1) (.scalar 99) ∧
      (10 : Nat) ≠ 99) := by
  constructor
  · simp [buggyInferTup, buggyInferList, inferExpr_secRecExpr, sinkSafe,
      FacetRes.totalTaint, FacetRes.valTaint, FacetRes.elemTaint,
      allFieldTaint, Taint.join]
  · exact ⟨_, _,
      .fieldProj (.tupIdx (.tup (.cons (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _)))) (.nil _))) rfl) rfl,
      .fieldProj (.tupIdx (.tup (.cons (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _)))) (.nil _))) rfl) rfl,
      by decide⟩

/-- Fix 1: Fail-closed `inferExpr` (`finishTupFC`) joins `allFieldTaint` into `valTaint`
    and rejects the tuple (`sinkSafe = false`) and its projection (`sinkSafe = false`). -/
theorem fix1_tuple_fail_closed_blocks_leak :
    sinkSafe (inferExpr secFEnv (.tup [secRecExpr])) = false ∧
    sinkSafe (inferExpr secFEnv (.fieldProj (.tupIdx (.tup [secRecExpr]) 0) 1)) = false := by
  simp [inferExpr, inferListTotal, inferExpr_secRecExpr, finishTupFC,
    combineFieldResFC, sinkSafe, FacetRes.totalTaint, FacetRes.lookupField,
    FacetRes.ofFlat, FacetRes.valTaint, FacetRes.elemTaint,
    FacetRes.fieldFacets, allFieldTaint, lookupFF, Taint.join]

/-! ### Bug 2: `match` (`step_match_acc` + `finish_match_acc` clearing `field_facets`) -/

/-- Pre-fix buggy `match` rule mirroring `static_ext_elem_aux.zed:241-271`:
    joins only `ar.valTaint`, `ar.elemTaint`, `ar.lamTaint` and drops `ar.fieldFacets`. -/
def buggyInferMatch (fe : FEnv) (scrut : Expr) (arms : List (Pat × Expr)) : FacetRes :=
  let sr := inferExpr fe scrut
  let armT := arms.foldr (fun (p, body) acc =>
    let ar := inferExpr (bindPatFC fe p sr) body
    acc.join ((ar.valTaint.join ar.elemTaint).join ar.lamTaint)) .clean
  let t := sr.valTaint.join armT
  .mk t t t []

/-- Bug 2 Counterexample: pre-fix `match` falsely marks `match 0 { _ => { pub=0, sec=x_sec } }`
    as `sinkSafe = true`, while projecting `.sec` leaks `10 ≠ 99`! -/
theorem bug2_match_drops_field_facets_leaks :
    sinkSafe (buggyInferMatch secFEnv (.lit 0 .clean) [(.wild, secRecExpr)]) = true ∧
    (∃ n₁ n₂,
      EvalN n₁ secCEnv1 (.fieldProj (.matchE (.lit 0 .clean) [(.wild, secRecExpr)]) 1) (.scalar 10) ∧
      EvalN n₂ secCEnv2 (.fieldProj (.matchE (.lit 0 .clean) [(.wild, secRecExpr)]) 1) (.scalar 99) ∧
      (10 : Nat) ≠ 99) := by
  constructor
  · simp [buggyInferMatch, inferExpr, bindPatFC, inferExpr_secRecExpr, sinkSafe,
      FacetRes.totalTaint, FacetRes.ofScalar, FacetRes.valTaint, FacetRes.elemTaint,
      FacetRes.lamTaint, allFieldTaint, Taint.join]
  · exact ⟨_, _,
      .fieldProj (.matchE (.lit _ _ _) (.hit rfl (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _)))))) rfl,
      .fieldProj (.matchE (.lit _ _ _) (.hit rfl (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _)))))) rfl,
      by decide⟩

/-- Fix 2: Fail-closed `inferExpr` (`stepMatchFC` + `finishMatchFC`) joins `ar.totalTaint`
    and rejects the `match` result (`sinkSafe = false`). -/
theorem fix2_match_fail_closed_blocks_leak :
    sinkSafe (inferExpr secFEnv (.matchE (.lit 0 .clean) [(.wild, secRecExpr)])) = false ∧
    sinkSafe (inferExpr secFEnv (.fieldProj (.matchE (.lit 0 .clean) [(.wild, secRecExpr)]) 1)) = false := by
  simp [inferExpr, inferMatchArms, stepMatchFC, finishMatchFC, patTestTaint, bindPatFC,
    inferExpr_secRecExpr, combineFieldResFC, sinkSafe, FacetRes.totalTaint,
    FacetRes.lookupField, FacetRes.ofScalar, FacetRes.ofFlat, FacetRes.valTaint,
    FacetRes.elemTaint, FacetRes.fieldFacets, allFieldTaint, lookupFF, Taint.join]

/-! ### Bug 3: Record Patterns (`bind_pat_facet_env` ignoring `sr.field_facets`) -/

/-- Pre-fix buggy record pattern binder mirroring `static_taint_tables.zed:351-414`:
    binds every record pattern variable to `FacetRes.ofScalar sr.valTaint`, ignoring `sr.fieldFacets`. -/
def buggyBindRecPat (fe : FEnv) (pfs : List (FieldId × Pat)) (sr : FacetRes) : FEnv :=
  match pfs with
  | [] => fe
  | (_, .var x) :: rest => buggyBindRecPat ((x, FacetRes.ofScalar sr.valTaint) :: fe) rest sr
  | _ :: rest => buggyBindRecPat fe rest sr

def recPatLeakExpr : Expr :=
  .matchE secRecExpr [(.recPat [(1, .var 10)], .var 10)]

/-- Bug 3 Counterexample: matching `{ 1 = x }` against `{ 0 = 0, 1 = x_sec }` binds `x` as
    `.clean` under `buggyBindRecPat`, while concrete runs evaluate `x` to `10 ≠ 99`! -/
theorem bug3_record_pattern_ignores_field_facets_leaks :
    sinkSafe (inferExpr (buggyBindRecPat secFEnv [(1, .var 10)] (inferExpr secFEnv secRecExpr)) (.var 10)) = true ∧
    (∃ n₁ n₂,
      EvalN n₁ secCEnv1 recPatLeakExpr (.scalar 10) ∧
      EvalN n₂ secCEnv2 recPatLeakExpr (.scalar 99) ∧
      (10 : Nat) ≠ 99) := by
  constructor
  · simp [buggyBindRecPat, inferExpr_secRecExpr, inferExpr, lookupFEnv, sinkSafe,
      FacetRes.totalTaint, FacetRes.ofScalar, FacetRes.valTaint,
      allFieldTaint, Taint.join]
  · exact ⟨_, _,
      .matchE (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _)))) (.hit rfl (.var rfl)),
      .matchE (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _)))) (.hit rfl (.var rfl)),
      by decide⟩

/-- Fix 3: Fail-closed `bindPatFC` / `patFieldResFC` propagates `sr.fieldFacets[1]`
    to pattern variable `10` and blocks the leak (`sinkSafe = false`). -/
theorem fix3_record_pattern_fail_closed_blocks_leak :
    sinkSafe (inferExpr (bindPatFC secFEnv (.recPat [(1, .var 10)]) (inferExpr secFEnv secRecExpr)) (.var 10)) = false ∧
    sinkSafe (inferExpr secFEnv recPatLeakExpr) = false := by
  simp [recPatLeakExpr, inferExpr, inferMatchArms, stepMatchFC, finishMatchFC,
    patTestTaint, recPatTestTaint, bindPatFC, bindRecPatFC, patFieldResFC,
    inferExpr_secRecExpr, lookupFEnv, lookupFF, sinkSafe, FacetRes.totalTaint,
    FacetRes.lookupField, FacetRes.taintWith, FacetRes.valTaint, FacetRes.elemTaint,
    FacetRes.lamTaint, FacetRes.fieldFacets, allFieldTaint, Taint.join]

/-! ### Bug 4: Lambdas (`finish_lam_res` dropping `br.field_facets`) -/

/-- Pre-fix buggy lambda summary mirroring `static_ext_elem_aux.zed:312-315`:
    sets `lamTaint = br.valTaint ⊔ br.elemTaint ⊔ br.lamTaint`, dropping `br.fieldFacets`. -/
def buggyFinishLam (br : FacetRes) : FacetRes :=
  .mk .clean .clean ((br.valTaint.join br.elemTaint).join br.lamTaint) []

def lamLeakExpr : Expr :=
  .fieldProj (.app (.lam 10 secRecExpr) (.lit 0 .clean)) 1

/-- Bug 4 Counterexample: `fn(_) => { 0 = 0, 1 = x_sec }` is given `lamTaint = .clean`
    by `buggyFinishLam` (`sinkSafe = true`), while calling it and projecting `.1` leaks `10 ≠ 99`! -/
theorem bug4_lambda_drops_field_facets_leaks :
    sinkSafe (buggyFinishLam (inferExpr ((10, FacetRes.clean) :: secFEnv) secRecExpr)) = true ∧
    (∃ n₁ n₂,
      EvalN n₁ secCEnv1 lamLeakExpr (.scalar 10) ∧
      EvalN n₂ secCEnv2 lamLeakExpr (.scalar 99) ∧
      (10 : Nat) ≠ 99) := by
  constructor
  · simp [buggyFinishLam, secRecExpr, secFEnv, inferExpr, inferFields, lookupFEnv,
      capDepth, capDepthList, MAX_DEPTH, sinkSafe, FacetRes.totalTaint, FacetRes.ofScalar,
      FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint,
      allFieldTaint, Taint.join]
  · exact ⟨_, _,
      .fieldProj (.app (.lam _ _ _) (.lit _ _ _) (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _))))) rfl,
      .fieldProj (.app (.lam _ _ _) (.lit _ _ _) (.record (.cons (.lit _ _ _) (.cons (.var rfl) (.nil _))))) rfl,
      by decide⟩

/-- Fix 4: Fail-closed `finishLamFC` joins `br.totalTaint` into `lamTaint`, blocking
    the leak (`sinkSafe = false` on both the closure and its application). -/
theorem fix4_lambda_fail_closed_blocks_leak :
    sinkSafe (inferExpr secFEnv (.lam 10 secRecExpr)) = false ∧
    sinkSafe (inferExpr secFEnv lamLeakExpr) = false := by
  simp [lamLeakExpr, secRecExpr, secFEnv, inferExpr, inferFields, lookupFEnv,
    finishLamFC, combineFieldResFC, capDepth, capDepthList, MAX_DEPTH, sinkSafe,
    FacetRes.totalTaint, FacetRes.lookupField, FacetRes.ofScalar, FacetRes.ofFlat,
    FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint, FacetRes.fieldFacets,
    allFieldTaint, lookupFF, Taint.join]

/-! ### Bug 5: Depth Cap > 4 (`merge_field_facets` & `field_facets_any_taint` Fail-Open) -/

/- Pre-fix fail-open depth truncation mirroring `merge_field_facets` & `load_env_field_facets`
   at `depth <= 0` (`static_taint_pure_ext2.zed:62`, `static_taint_tables.zed:226`):
   returns empty `fieldFacets = []` WITHOUT hoisting deep taint into `valTaint`/`elemTaint`! -/
mutual
def buggyCapDepth : Nat → FacetRes → FacetRes
  | 0, .mk vt et lt _ => .mk vt et lt []
  | d + 1, .mk vt et lt ff => .mk vt et lt (buggyCapDepthList d ff)

def buggyCapDepthList : Nat → List (FieldId × FacetRes) → List (FieldId × FacetRes)
  | _, [] => []
  | d, (k, r) :: rest => (k, buggyCapDepth d r) :: buggyCapDepthList d rest
end

/-- Pre-fix fail-open bounded scanner mirroring `field_facets_any_taint`
    (`static_taint_pure_ext2.zed:82`): returns `.clean` when `depth = 0`! -/
def buggyFieldFacetsAnyTaint : Nat → List (FieldId × FacetRes) → Taint
  | _, [] => .clean
  | 0, _ :: _ => .clean
  | d + 1, (_, r) :: rest =>
      ((r.valTaint.join r.elemTaint).join r.lamTaint).join
        ((buggyFieldFacetsAnyTaint d r.fieldFacets).join (buggyFieldFacetsAnyTaint (d + 1) rest))

/-- A 5-level nested record (`depth = 5 > MAX_DEPTH = 4`) hiding a `.secret` at depth 5. -/
def depth5Facet : FacetRes :=
  .mk .clean .clean .clean [(0,
    .mk .clean .clean .clean [(0,
      .mk .clean .clean .clean [(0,
        .mk .clean .clean .clean [(0,
          .mk .clean .clean .clean [(0, FacetRes.ofScalar .secret)])])])])]

def depth5Expr : Expr :=
  .record [(0, .record [(0, .record [(0, .record [(0, .record [(0, .var 0)])])])])]

def depth5ProjExpr : Expr :=
  .fieldProj (.fieldProj (.fieldProj (.fieldProj (.fieldProj depth5Expr 0) 0) 0) 0) 0

/-- Bug 5a Counterexample: fail-open `buggyCapDepth MAX_DEPTH` drops the depth-5 secret
    completely (`sinkSafe = true`), while concrete runs project `.0.0.0.0.0` to `10 ≠ 99`! -/
theorem bug5a_depth_cap_merge_fail_open_leaks :
    sinkSafe (buggyCapDepth MAX_DEPTH depth5Facet) = true ∧
    (∃ n₁ n₂,
      EvalN n₁ secCEnv1 depth5ProjExpr (.scalar 10) ∧
      EvalN n₂ secCEnv2 depth5ProjExpr (.scalar 99) ∧
      (10 : Nat) ≠ 99) := by
  constructor
  · simp [buggyCapDepth, buggyCapDepthList, MAX_DEPTH, depth5Facet, sinkSafe,
      FacetRes.totalTaint, allFieldTaint, Taint.join]
  · exact ⟨_, _,
      .fieldProj (.fieldProj (.fieldProj (.fieldProj (.fieldProj
        (.record (.cons (.record (.cons (.record (.cons (.record (.cons (.record (.cons (.var rfl) (.nil _))) (.nil _))) (.nil _))) (.nil _))) (.nil _)))
        rfl) rfl) rfl) rfl) rfl,
      .fieldProj (.fieldProj (.fieldProj (.fieldProj (.fieldProj
        (.record (.cons (.record (.cons (.record (.cons (.record (.cons (.record (.cons (.var rfl) (.nil _))) (.nil _))) (.nil _))) (.nil _))) (.nil _)))
        rfl) rfl) rfl) rfl) rfl,
      by decide⟩

/-- Bug 5b Counterexample: fail-open `buggyFieldFacetsAnyTaint MAX_DEPTH` returns `.clean`
    on the depth-5 secret record! -/
theorem bug5b_any_taint_depth_cap_fail_open_leaks :
    buggyFieldFacetsAnyTaint MAX_DEPTH depth5Facet.fieldFacets = .clean := by
  simp [buggyFieldFacetsAnyTaint, MAX_DEPTH, depth5Facet,
    FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint, FacetRes.fieldFacets,
    Taint.join]

/-- Fix 5: Fail-closed `capDepth MAX_DEPTH` enforces `depth ≤ 4` while preserving
    `totalTaint = .secret`, `fieldFacetsAnyTaintFC MAX_DEPTH` returns `.secret`,
    and `inferExpr` rejects both `depth5Expr` and `depth5ProjExpr`! -/
theorem fix5_depth_cap_fail_closed_blocks_leak :
    (capDepth MAX_DEPTH depth5Facet).depth ≤ MAX_DEPTH ∧
    (capDepth MAX_DEPTH depth5Facet).totalTaint = .secret ∧
    fieldFacetsAnyTaintFC MAX_DEPTH depth5Facet.fieldFacets = .secret ∧
    callableReturnSafeFC depth5Facet = false ∧
    sinkSafe (inferExpr secFEnv depth5Expr) = false ∧
    sinkSafe (inferExpr secFEnv depth5ProjExpr) = false := by
  refine ⟨capDepth_depth_le MAX_DEPTH depth5Facet, ?_, ?_, ?_, ?_, ?_⟩
  · simp [capDepth, capDepthList, MAX_DEPTH, depth5Facet, FacetRes.collapse,
      FacetRes.totalTaint, FacetRes.ofScalar, FacetRes.valTaint, FacetRes.elemTaint,
      FacetRes.lamTaint, FacetRes.fieldFacets, allFieldTaint, Taint.join]
  · simp [fieldFacetsAnyTaintFC, MAX_DEPTH, depth5Facet,
      FacetRes.ofScalar, FacetRes.valTaint, FacetRes.elemTaint,
      FacetRes.lamTaint, FacetRes.fieldFacets, Taint.join]
  · simp [callableReturnSafeFC, fieldFacetsAnyTaintFC, MAX_DEPTH, depth5Facet,
      FacetRes.ofScalar, FacetRes.valTaint, FacetRes.elemTaint,
      FacetRes.lamTaint, FacetRes.fieldFacets, Taint.join]
  · simp [depth5Expr, secFEnv, inferExpr, inferFields, lookupFEnv, capDepth, capDepthList,
      MAX_DEPTH, sinkSafe, FacetRes.collapse, FacetRes.totalTaint, FacetRes.ofScalar,
      FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint, FacetRes.fieldFacets,
      allFieldTaint, Taint.join]
  · simp [depth5ProjExpr, depth5Expr, secFEnv, inferExpr, inferFields, lookupFEnv,
      combineFieldResFC, capDepth, capDepthList, MAX_DEPTH, sinkSafe, FacetRes.collapse,
      FacetRes.totalTaint, FacetRes.lookupField, FacetRes.taintWith, FacetRes.ofScalar,
      FacetRes.ofFlat, FacetRes.valTaint, FacetRes.elemTaint, FacetRes.lamTaint,
      FacetRes.fieldFacets, allFieldTaint, lookupFF, Taint.join]

end ZedVerify.Stage1S66FailClosedFieldFacetJoinSound
