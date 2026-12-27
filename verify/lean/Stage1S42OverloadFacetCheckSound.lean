/-
  Wave 62 — Stage 1 S42 Multi-Overload Argument Facet Verification Soundness
  (`verify/lean/Stage1S42OverloadFacetCheckSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 compiler pass and invariants corresponding to `CLAUDE_AUDIT S42`:
    1. Multi-overload `FnFacetInfo` preservation (`enrich_ovl_fns` / `add_ovl_fn`):
       retaining every overload declaration by declaration ID (`@ovl_d:<did>`),
       body ID (`@ovl_b:<bid>`), overloaded-name marker (`@ovl:<name>`), and
       per-arity joined return metadata (`@ovl_ar:<name>/<n>` via `set_ovl_ar`),
       instead of overwriting earlier overloads in a flat `Map(Str, FnFacetInfo)`.
    2. Call-site argument slot planning (`plan_call_arg_slots`): mapping both
       positional and reordered named arguments to their true formal parameter
       slots, rejecting positional-after-named, excess arity, unknown labels,
       duplicate bindings, and missing required parameters fail-closed.
    3. Type-kind compatibility scoring (`arg_kind_sc`): disqualifying type-
       incompatible overloads (`score = -1`) and ranking compatible overloads
       by exact type match count (`+2` per exact match, `0` for unrefined).
    4. Multi-overload argument facet verification (`check_ovl_arg` /
       `check_call_arg_facets`): verifying secret taint (`taint(#secret)` and
       custom taint tags with sanitizer exemptions), physical units
       (`unit_commensurable`), integer ranges (`IntRange.subrange`, fail-closed
       on unproved/unbounded arguments), and unproved `where` refinements across
       EVERY optimal-scoring arity/label/type-matching overload.
    5. Declaration-order independence (permutation invariance): proving that
       `bestScore`, `checkOvlArg`, and `checkOvlCall` produce the exact same
       acceptance/rejection decision under arbitrary permutations (including
       reversal and adjacent swaps) of top-level overload declarations.
    6. Overload-scoped body environment restoration (`ovl_env` / `fix_ovl_ctx`
       and `check_fn_ret_facets`): binding each overload body's parameters to
       that specific overload's `FnFacetInfo` via `bodyId` rather than a
       colliding name-keyed entry.
    7. End-to-end runtime safety bridge: proving that passing `checkOvlCall`
       guarantees no `#secret` leakage into clean/mismatched sinks, no
       incommensurable physical unit confusion, and `#divByZero`-safe parameter
       ranges for every runtime-dispatched matching overload.
    8. Executable counterexample refutation theorems proving that flat
       last-wins maps, flat first-wins maps, first-match-only overload checks,
       existential overload checks, positional-only checks ignoring named-arg
       reordering, return-range overwrites, and flat body environments all
       unsoundly accept violating calls that S42 rejects.

  Aligned with the real Stage 1 implementation in:
    - `zed/selfhost/stage1_driver/static_ext_calls.zed`
      (`check_call_arg_facets`, `check_fn_ret_facets`;
       former helpers check_pm, arg_kind_sc, ovl_env, fix_ovl_ctx, check_ovl_arg were removed/refactored)
    - `zed/selfhost/stage1_driver/static_range_check_decl.zed`
      (`set_ovl_ar`, `add_ovl_fn`, `enrich_ovl_fns`)
    - `zed/selfhost/stage1_driver/static_range_check.zed`
      (`mark_transitive_impure_fns`)
    - `zed/selfhost/stage1_driver/static_facets.zed`
      (`FnFacetInfo`, `StaticTypeMeta`, `interval_in_range`, `is_tainted`,
       `unit_commensurable`, `meta_hi_incl`)
    - `zed/selfhost/stage1_driver/call_arg_reorder.zed`
      (`ArgMapPlan`, `plan_call_arg_slots`, `arg_to_param_index`)
    - `zed/selfhost/stage1_driver/tests/audit_claude_s42_s27_lam_s51_in_rtg_tests.zed`
      (`test_s42_overloaded_ranges`, `test_s42_overloaded_taint`,
       `test_s42_overloaded_units`)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S42OverloadFacetCheckSound

/-! ## 1. Core Identifiers, Constants, and Runtime Division Semantics -/

/-- Minimum signed 64-bit integer (`-2^63`), matching `static_facets.zed`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`), matching `static_facets.zed`. -/
def I64_MAX : Int := 9223372036854775807

abbrev FnName := Nat
abbrev ParamName := Nat
abbrev DeclId := Nat
abbrev BodyId := Nat

/-- Reserved function identifier modeling `compile` (which refuses `#secret`
    specialization in `check_call_arg_facets`). -/
def FN_COMPILE : FnName := 0

/-- Runtime result of integer division (`div` / `mod`), matching Zed's
    `#divByZero` failure semantics. -/
inductive DivResult where
  | ok (q : Int)
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Checked integer division: returns `.divByZeroTrap` iff `den = 0`. -/
def checkedDiv (num den : Int) : DivResult :=
  if den = 0 then .divByZeroTrap else .ok (num / den)

theorem checkedDiv_safe_of_ne_zero (num den : Int) (hne : den ≠ 0) :
    checkedDiv num den ≠ .divByZeroTrap := by
  simp [checkedDiv, hne]

/-! ## 2. Taint Facet Domain (`is_tainted` and `check_pm` Taint Rule) -/

/-- Static taint tag on a value or parameter, modeling `StaticTypeMeta.taint`
    in `static_facets.zed` and `static_ext_calls.zed`.
    - `clean`: untainted (`""`)
    - `secret`: `taint(#secret)`
    - `untrusted`: `taint(#untrusted)`
    - `genericTaint`: wildcard `"taint"` accepting any tainted tag
    - `custom k`: user-defined taint domain `#k` -/
inductive TaintTag where
  | clean
  | secret
  | untrusted
  | genericTaint
  | custom (k : Nat)
  deriving DecidableEq, Repr

/-- `true` iff `t` represents a tainted classification, mirroring `is_tainted`
    in `static_facets.zed`. -/
def TaintTag.isTainted : TaintTag → Bool
  | .clean => false
  | .secret => true
  | .untrusted => true
  | .genericTaint => true
  | .custom _ => true

/-- Exact mirror of the parameter taint check in `check_pm`
    (`static_ext_calls.zed:191-193`):
    A tainted argument passed to a non-sanitizer parameter is rejected unless
    the parameter is itself tainted AND either accepts generic `"taint"` or
    matches the argument's exact taint tag. -/
def taintParamOk (isSanitizer : Bool) (argTaint paramTaint : TaintTag) : Bool :=
  !(argTaint.isTainted && !isSanitizer &&
    (!paramTaint.isTainted || (paramTaint != .genericTaint && argTaint != paramTaint)))

theorem taintParamOk_clean (isSan : Bool) (pt : TaintTag) :
    taintParamOk isSan .clean pt = true := by
  simp [taintParamOk, TaintTag.isTainted]

theorem taintParamOk_sanitizer (at_ pt : TaintTag) :
    taintParamOk true at_ pt = true := by
  simp [taintParamOk]

theorem taintParamOk_generic (isSan : Bool) (at_ : TaintTag) :
    taintParamOk isSan at_ .genericTaint = true := by
  cases at_ <;> simp [taintParamOk, TaintTag.isTainted]

theorem taintParamOk_same_tag (isSan : Bool) (t : TaintTag) :
    taintParamOk isSan t t = true := by
  cases t <;> simp [taintParamOk, TaintTag.isTainted]

theorem taintParamOk_secret_to_clean_false :
    taintParamOk false .secret .clean = false := by
  rfl

theorem taintParamOk_secret_to_untrusted_false :
    taintParamOk false .secret .untrusted = false := by
  rfl

theorem taintParamOk_untrusted_to_secret_false :
    taintParamOk false .untrusted .secret = false := by
  rfl

theorem taintParamOk_custom_mismatch_false (k1 k2 : Nat) (hne : k1 ≠ k2) :
    taintParamOk false (.custom k1) (.custom k2) = false := by
  simp [taintParamOk, TaintTag.isTainted, hne]

/-- Soundness of parameter taint checking: if a non-sanitizer accepts a
    tainted argument `at_`, then the parameter is tainted and either accepts
    `genericTaint` or matches `at_` exactly. -/
theorem taintParamOk_sound (at_ pt : TaintTag)
    (ht : at_.isTainted = true)
    (hok : taintParamOk false at_ pt = true) :
    pt.isTainted = true ∧ (pt = .genericTaint ∨ at_ = pt) := by
  unfold taintParamOk at hok
  rw [ht] at hok
  simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
             Bool.not_eq_false', Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hok
  exact hok

/-- Corollary: `#secret` can never flow into a non-sanitizer parameter unless
    that parameter explicitly declares `#secret` or wildcard `taint`. -/
theorem taintParamOk_secret_no_leak (pt : TaintTag)
    (hok : taintParamOk false .secret pt = true) :
    pt = .secret ∨ pt = .genericTaint := by
  have h := taintParamOk_sound .secret pt rfl hok
  rcases h.2 with hgen | heq
  · exact Or.inr hgen
  · exact Or.inl heq.symm

/-- Corollary: a clean parameter on a non-sanitizer rejects every tainted
    argument. -/
theorem taintParamOk_clean_param_rejects_tainted (at_ : TaintTag)
    (ht : at_.isTainted = true) :
    taintParamOk false at_ .clean = false := by
  unfold taintParamOk
  rw [ht]
  simp [TaintTag.isTainted]

/-! ## 3. Physical Units Facet Domain (`unit_commensurable` and `check_pm` Unit Rule) -/

/-- Canonical physical dimension (e.g., length, time, mass, temperature). -/
inductive UnitDim where
  | dimless
  | length
  | time
  | mass
  | temp
  | velocity
  | energy
  | custom (d : Nat)
  deriving DecidableEq, Repr

/-- Static physical unit annotation (`""` → `none`; `"m"`, `"km"`, `"s"` →
    `unit dim scaleId`), modeling `StaticTypeMeta.unit` in `static_facets.zed`.
    Units sharing the same `UnitDim` (e.g. `"m"` and `"km"`) are commensurable. -/
inductive UnitAnnot where
  | none
  | unit (dim : UnitDim) (scaleId : Nat)
  deriving DecidableEq, Repr

/-- Standard concrete units used in examples and counterexamples. -/
def UNIT_METER : UnitAnnot := .unit .length 0
def UNIT_KILOMETER : UnitAnnot := .unit .length 1
def UNIT_SECOND : UnitAnnot := .unit .time 0
def UNIT_MILLISECOND : UnitAnnot := .unit .time 1
def UNIT_KILOGRAM : UnitAnnot := .unit .mass 0

/-- Commensurability relation modeling `unit_commensurable` in `static_facets.zed`. -/
def unitCommensurable : UnitAnnot → UnitAnnot → Bool
  | .unit d1 _, .unit d2 _ => decide (d1 = d2)
  | .none, .none => true
  | _, _ => false

theorem unitCommensurable_refl (u : UnitAnnot) : unitCommensurable u u = true := by
  cases u <;> simp [unitCommensurable]

theorem unitCommensurable_symm (u1 u2 : UnitAnnot)
    (h : unitCommensurable u1 u2 = true) : unitCommensurable u2 u1 = true := by
  cases u1 <;> cases u2 <;> simp [unitCommensurable] at h ⊢
  exact h.symm

theorem unitCommensurable_trans (u1 u2 u3 : UnitAnnot)
    (h12 : unitCommensurable u1 u2 = true)
    (h23 : unitCommensurable u2 u3 = true) :
    unitCommensurable u1 u3 = true := by
  cases u1 <;> cases u2 <;> cases u3 <;> simp [unitCommensurable] at h12 h23 ⊢
  exact h12.trans h23

/-- Exact mirror of the parameter unit check in `check_pm`
    (`static_ext_calls.zed:203`):
    when both argument and parameter carry physical units, they must be
    commensurable. -/
def unitParamOk (argUnit paramUnit : UnitAnnot) : Bool :=
  match argUnit, paramUnit with
  | .unit d1 _, .unit d2 _ => decide (d1 = d2)
  | _, _ => true

theorem unitParamOk_same_dim (d : UnitDim) (s1 s2 : Nat) :
    unitParamOk (.unit d s1) (.unit d s2) = true := by
  simp [unitParamOk]

theorem unitParamOk_incommensurable_false (d1 d2 : UnitDim) (s1 s2 : Nat)
    (hne : d1 ≠ d2) :
    unitParamOk (.unit d1 s1) (.unit d2 s2) = false := by
  simp [unitParamOk, hne]

theorem unitParamOk_sound (d1 d2 : UnitDim) (s1 s2 : Nat)
    (hok : unitParamOk (.unit d1 s1) (.unit d2 s2) = true) :
    d1 = d2 := by
  simp [unitParamOk] at hok
  exact hok

theorem unitParamOk_meters_vs_seconds_false :
    unitParamOk UNIT_SECOND UNIT_METER = false := by
  rfl

theorem unitParamOk_km_vs_meters_true :
    unitParamOk UNIT_KILOMETER UNIT_METER = true := by
  rfl

/-! ## 4. Signed Integer Interval Facet Domain (`IntRange`) -/

/-- Inclusive integer interval with optional open lower/upper ends, modeling
    `StaticTypeMeta`'s `(range_lo, meta_hi_incl, lo_open, hi_open)` fields
    in `static_facets.zed`. -/
structure IntRange where
  lo : Int
  hi : Int
  loOpen : Bool := false
  hiOpen : Bool := false
  deriving DecidableEq, Repr

/-- Exact semantic membership of integer `x` in interval `r`. -/
def IntRange.contains (r : IntRange) (x : Int) : Bool :=
  (r.loOpen || decide (r.lo ≤ x)) && (r.hiOpen || decide (x ≤ r.hi))

/-- Exact interval inclusion `src ⊆ tgt`, mirroring `interval_in_range` in
    `static_facets.zed`. -/
def IntRange.subrange (src tgt : IntRange) : Bool :=
  (tgt.loOpen || (!src.loOpen && decide (tgt.lo ≤ src.lo))) &&
  (tgt.hiOpen || (!src.hiOpen && decide (src.hi ≤ tgt.hi)))

/-- `true` iff interval `r` provably excludes `0`. -/
def IntRange.excludesZero (r : IntRange) : Bool :=
  (!r.loOpen && decide (0 < r.lo)) || (!r.hiOpen && decide (r.hi < 0))

/-- Sound interval join (least upper bound), mirroring `set_ovl_ar` in
    `static_range_check.zed:418-431`. -/
def IntRange.join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
    hi := if a.hi ≥ b.hi then a.hi else b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Closed interval constructor `[lo..=hi]`. -/
def IntRange.closed (lo hi : Int) : IntRange :=
  { lo := lo, hi := hi, loOpen := false, hiOpen := false }

/-- Singleton interval `[v..=v]` for integer literals. -/
def IntRange.singleton (v : Int) : IntRange :=
  IntRange.closed v v

theorem IntRange.contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔
      (r.loOpen = true ∨ r.lo ≤ x) ∧ (r.hiOpen = true ∨ x ≤ r.hi) := by
  simp [IntRange.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.subrange_iff (src tgt : IntRange) :
    src.subrange tgt = true ↔
      (tgt.loOpen = true ∨ (src.loOpen = false ∧ tgt.lo ≤ src.lo)) ∧
      (tgt.hiOpen = true ∨ (src.hiOpen = false ∧ src.hi ≤ tgt.hi)) := by
  simp [IntRange.subrange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.singleton_contains_self (v : Int) :
    (IntRange.singleton v).contains v = true := by
  rw [IntRange.contains_iff]
  exact ⟨Or.inr (Int.le_refl v), Or.inr (Int.le_refl v)⟩

theorem IntRange.subrange_refl (r : IntRange) : r.subrange r = true := by
  rw [IntRange.subrange_iff]
  constructor
  · cases r.loOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.lo⟩
    · exact Or.inl rfl
  · cases r.hiOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.hi⟩
    · exact Or.inl rfl

theorem IntRange.subrange_trans (a b c : IntRange)
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  rw [IntRange.subrange_iff] at hab hbc ⊢
  rcases hab with ⟨halo, hahi⟩
  rcases hbc with ⟨hblo, hbhi⟩
  constructor
  · rcases hblo with hcOpen | ⟨hbClosed, hcb⟩
    · exact Or.inl hcOpen
    · rcases halo with hbOpen | ⟨haClosed, hba⟩
      · rw [hbClosed] at hbOpen; cases hbOpen
      · exact Or.inr ⟨haClosed, Int.le_trans hcb hba⟩
  · rcases hbhi with hcOpen | ⟨hbClosed, hbc'⟩
    · exact Or.inl hcOpen
    · rcases hahi with hbOpen | ⟨haClosed, hab'⟩
      · rw [hbClosed] at hbOpen; cases hbOpen
      · exact Or.inr ⟨haClosed, Int.le_trans hab' hbc'⟩

theorem IntRange.subrange_sound (src tgt : IntRange) (x : Int)
    (hsub : src.subrange tgt = true) (hmem : src.contains x = true) :
    tgt.contains x = true := by
  rw [IntRange.subrange_iff] at hsub
  rw [IntRange.contains_iff] at hmem ⊢
  rcases hsub with ⟨hlo, hhi⟩
  rcases hmem with ⟨hxlo, hxhi⟩
  constructor
  · rcases hlo with hopen | ⟨hsrcOpen, hle⟩
    · exact Or.inl hopen
    · rcases hxlo with hso | hxle
      · rw [hsrcOpen] at hso; cases hso
      · exact Or.inr (Int.le_trans hle hxle)
  · rcases hhi with hopen | ⟨hsrcOpen, hle⟩
    · exact Or.inl hopen
    · rcases hxhi with hso | hxle
      · rw [hsrcOpen] at hso; cases hso
      · exact Or.inr (Int.le_trans hxle hle)

theorem IntRange.excludesZero_sound (r : IntRange) (x : Int)
    (hex : r.excludesZero = true) (hmem : r.contains x = true) :
    x ≠ 0 := by
  rw [IntRange.contains_iff] at hmem
  rcases hmem with ⟨hlo, hhi⟩
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨hloClosed, hpos⟩ | ⟨hhiClosed, hneg⟩
  · rcases hlo with hopen | hle
    · rw [hloClosed] at hopen; cases hopen
    · omega
  · rcases hhi with hopen | hle
    · rw [hhiClosed] at hopen; cases hopen
    · omega

theorem IntRange.join_subrange_left (a b : IntRange) :
    a.subrange (a.join b) = true := by
  rw [IntRange.subrange_iff]
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · cases h : a.loOpen
    · right
      refine ⟨rfl, ?_⟩
      split <;> omega
    · exact Or.inl (Or.inl rfl)
  · cases h : a.hiOpen
    · right
      refine ⟨rfl, ?_⟩
      split <;> omega
    · exact Or.inl (Or.inl rfl)

theorem IntRange.join_subrange_right (a b : IntRange) :
    b.subrange (a.join b) = true := by
  rw [IntRange.subrange_iff]
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · cases h : b.loOpen
    · right
      refine ⟨rfl, ?_⟩
      split <;> omega
    · exact Or.inl (Or.inr rfl)
  · cases h : b.hiOpen
    · right
      refine ⟨rfl, ?_⟩
      split <;> omega
    · exact Or.inl (Or.inr rfl)

theorem IntRange.join_left (a b : IntRange) (x : Int)
    (ha : a.contains x = true) : (a.join b).contains x = true :=
  IntRange.subrange_sound a (a.join b) x (IntRange.join_subrange_left a b) ha

theorem IntRange.join_right (a b : IntRange) (x : Int)
    (hb : b.contains x = true) : (a.join b).contains x = true :=
  IntRange.subrange_sound b (a.join b) x (IntRange.join_subrange_right a b) hb

/-- Least upper bound property: if `a ⊆ c` and `b ⊆ c`, then `a.join b ⊆ c`. -/
theorem IntRange.join_least (a b c : IntRange)
    (hac : a.subrange c = true) (hbc : b.subrange c = true) :
    (a.join b).subrange c = true := by
  rw [IntRange.subrange_iff] at hac hbc ⊢
  rcases hac with ⟨halo, hahi⟩
  rcases hbc with ⟨hblo, hbhi⟩
  simp only [IntRange.join, Bool.or_eq_false_iff]
  constructor
  · rcases halo with hcOpen | ⟨haClosed, hca⟩
    · exact Or.inl hcOpen
    · rcases hblo with hcOpen | ⟨hbClosed, hcb⟩
      · exact Or.inl hcOpen
      · right
        refine ⟨⟨haClosed, hbClosed⟩, ?_⟩
        split <;> omega
  · rcases hahi with hcOpen | ⟨haClosed, hac'⟩
    · exact Or.inl hcOpen
    · rcases hbhi with hcOpen | ⟨hbClosed, hbc'⟩
      · exact Or.inl hcOpen
      · right
        refine ⟨⟨haClosed, hbClosed⟩, ?_⟩
        split <;> omega

theorem IntRange.join_comm_contains (a b : IntRange) (x : Int) :
    (a.join b).contains x = (b.join a).contains x := by
  have h1 : (a.join b).subrange (b.join a) = true :=
    IntRange.join_least a b (b.join a)
      (IntRange.join_subrange_right b a) (IntRange.join_subrange_left b a)
  have h2 : (b.join a).subrange (a.join b) = true :=
    IntRange.join_least b a (a.join b)
      (IntRange.join_subrange_right a b) (IntRange.join_subrange_left a b)
  cases h : (a.join b).contains x
  · cases h' : (b.join a).contains x
    · rfl
    · have := IntRange.subrange_sound (b.join a) (a.join b) x h2 h'
      rw [h] at this; cases this
  · exact (IntRange.subrange_sound (a.join b) (b.join a) x h1 h).symm

/-! ## 5. Combined Static Type Metadata (`StaticTypeMeta`) & Parameter Checking (`checkParamFacet`) -/

/-- Base type kind used by `arg_kind_sc` in `static_ext_calls.zed:216-234`. -/
inductive TypeKind where
  | unknown
  | tInt
  | tF64
  | tStr
  | tBool
  deriving DecidableEq, Repr

/-- Combined static facet metadata for a parameter, binding, or return type,
    modeling `StaticTypeMeta` in `static_facets.zed`. -/
structure StaticTypeMeta where
  taint : TaintTag := .clean
  unit : UnitAnnot := .none
  range : Option IntRange := none
  hasWhere : Bool := false
  deriving DecidableEq, Repr

/-- Empty/unconstrained metadata (`empty_type_meta()`). -/
def StaticTypeMeta.empty : StaticTypeMeta := {}

/-- Concrete static facet facts inferred for a call-site argument expression. -/
structure ArgFact where
  taint : TaintTag := .clean
  unit : UnitAnnot := .none
  range : Option IntRange := none
  tyKind : TypeKind := .unknown
  deriving DecidableEq, Repr

/-- Diagnostic error kinds raised by `check_pm` and `check_call_arg_facets`. -/
inductive FacetErr where
  | taintViolation
  | unitMismatch
  | rangeViolation
  | whereUnproved
  | compileSecretRefused
  deriving DecidableEq, Repr

/-- Exact mirror of former helper check_pm (refactored/removed from `zed/selfhost/stage1_driver/static_ext_calls.zed`).
    Checks secret/custom taint, physical unit commensurability, strict integer
    range containment (fail-closed when `pm.range = some r` and `arg.range = none`),
    and unproved `where` refinements. -/
def checkParamFacet (isSanitizer : Bool) (pm : StaticTypeMeta) (arg : ArgFact) :
    Option FacetErr :=
  if !taintParamOk isSanitizer arg.taint pm.taint then
    some .taintViolation
  else if !unitParamOk arg.unit pm.unit then
    some .unitMismatch
  else
    match pm.range with
    | some pr =>
      match arg.range with
      | some ar =>
        if ar.subrange pr then
          if pm.hasWhere then some .whereUnproved else none
        else
          some .rangeViolation
      | none => some .rangeViolation
    | none =>
      if pm.hasWhere then some .whereUnproved else none

/-- Complete iff characterization of `checkParamFacet` succeeding (`= none`). -/
theorem checkParamFacet_none_iff (isSan : Bool) (pm : StaticTypeMeta) (arg : ArgFact) :
    checkParamFacet isSan pm arg = none ↔
      taintParamOk isSan arg.taint pm.taint = true ∧
      unitParamOk arg.unit pm.unit = true ∧
      (∀ pr, pm.range = some pr → ∃ ar, arg.range = some ar ∧ ar.subrange pr = true) ∧
      pm.hasWhere = false := by
  unfold checkParamFacet
  cases ht : taintParamOk isSan arg.taint pm.taint
  · simp
  · cases hu : unitParamOk arg.unit pm.unit
    · simp
    · cases hpr : pm.range with
      | none =>
        cases hw : pm.hasWhere <;> simp
      | some pr =>
        cases har : arg.range with
        | none =>
          simp
        | some ar =>
          cases hsub : ar.subrange pr
          · simp [hsub]
          · cases hw : pm.hasWhere <;> simp [hsub]

theorem checkParamFacet_sound_taint (isSan : Bool) (pm : StaticTypeMeta) (arg : ArgFact)
    (hok : checkParamFacet isSan pm arg = none) :
    taintParamOk isSan arg.taint pm.taint = true :=
  ((checkParamFacet_none_iff isSan pm arg).mp hok).1

theorem checkParamFacet_sound_unit (isSan : Bool) (pm : StaticTypeMeta) (arg : ArgFact)
    (hok : checkParamFacet isSan pm arg = none) :
    unitParamOk arg.unit pm.unit = true :=
  ((checkParamFacet_none_iff isSan pm arg).mp hok).2.1

theorem checkParamFacet_sound_range (isSan : Bool) (pm : StaticTypeMeta) (arg : ArgFact)
    (pr : IntRange) (hpr : pm.range = some pr)
    (hok : checkParamFacet isSan pm arg = none) :
    ∃ ar, arg.range = some ar ∧ ar.subrange pr = true :=
  ((checkParamFacet_none_iff isSan pm arg).mp hok).2.2.1 pr hpr

theorem checkParamFacet_sound_range_runtime (isSan : Bool) (pm : StaticTypeMeta)
    (arg : ArgFact) (pr : IntRange) (x : Int)
    (hpr : pm.range = some pr)
    (hok : checkParamFacet isSan pm arg = none)
    (hx : ∀ ar, arg.range = some ar → ar.contains x = true) :
    pr.contains x = true := by
  rcases checkParamFacet_sound_range isSan pm arg pr hpr hok with ⟨ar, har, hsub⟩
  exact IntRange.subrange_sound ar pr x hsub (hx ar har)

theorem checkParamFacet_sound_where (isSan : Bool) (pm : StaticTypeMeta) (arg : ArgFact)
    (hok : checkParamFacet isSan pm arg = none) :
    pm.hasWhere = false :=
  ((checkParamFacet_none_iff isSan pm arg).mp hok).2.2.2

/-- Fail-closed range guarantee: an unproved/unbounded argument (`arg.range = none`)
    is always rejected when the parameter specifies a range `some pr`. -/
theorem checkParamFacet_fail_closed_unbounded_range (isSan : Bool)
    (pm : StaticTypeMeta) (arg : ArgFact) (pr : IntRange)
    (hpr : pm.range = some pr) (har : arg.range = none) :
    checkParamFacet isSan pm arg ≠ none := by
  intro hok
  rcases checkParamFacet_sound_range isSan pm arg pr hpr hok with ⟨ar, har', _⟩
  rw [har] at har'
  cases har'

/-! ## 6. Call-Site Argument Slot Planning (`planCallArgSlots`) -/

/-- Call-site argument label: `pos` (`""`) for positional, `named p` for named/punned. -/
inductive CallArgLabel where
  | pos
  | named (name : ParamName)
  deriving DecidableEq, Repr

/-- Formal parameter specification in a function overload declaration. -/
structure ParamSpec where
  name : ParamName
  hasDefault : Bool := false
  tyKind : TypeKind := .unknown
  facetMeta : StaticTypeMeta := StaticTypeMeta.empty
  deriving DecidableEq, Repr

/-- Validated argument-to-parameter slot mapping plan, mirroring `ArgMapPlan`
    in `zed/selfhost/stage1_driver/call_arg_reorder.zed`. -/
structure ArgSlotPlan where
  argToSlot : List Nat
  boundSlots : List Nat
  deriving DecidableEq, Repr

/-- Fail-closed slot-planning errors matching `plan_call_arg_slots`. -/
inductive SlotPlanErr where
  | posAfterNamed
  | arityTooMany
  | unknownLabel (lbl : ParamName)
  | duplicateArg (slot : Nat)
  | missingRequired (slot : Nat)
  deriving DecidableEq, Repr

/-- Find the first parameter index matching `lbl`, or `none`. -/
def findParamIndexAux (params : List ParamSpec) (lbl : ParamName) (idx : Nat) : Option Nat :=
  match params with
  | [] => none
  | p :: rest => if p.name == lbl then some idx else findParamIndexAux rest lbl (idx + 1)

def findParamIndex (params : List ParamSpec) (lbl : ParamName) : Option Nat :=
  findParamIndexAux params lbl 0

theorem findParamIndexAux_bounds (params : List ParamSpec) (lbl : ParamName)
    (idx p : Nat) (h : findParamIndexAux params lbl idx = some p) :
    idx ≤ p ∧ p < idx + params.length := by
  induction params generalizing idx with
  | nil => simp [findParamIndexAux] at h
  | cons hd tl ih =>
    simp only [findParamIndexAux] at h
    cases hEq : (hd.name == lbl)
    · rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2⟩ := ih (idx + 1) h
      simp only [List.length_cons]
      omega
    · rw [hEq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [List.length_cons]
      omega

theorem findParamIndex_bounds (params : List ParamSpec) (lbl : ParamName) (p : Nat)
    (h : findParamIndex params lbl = some p) :
    p < params.length := by
  have ⟨_, h2⟩ := findParamIndexAux_bounds params lbl 0 p h
  omega

/-- Verify every unbound parameter slot has `hasDefault = true`. -/
def validateMissingSlotsAux (params : List ParamSpec) (bound : List Nat) (idx : Nat) :
    Option SlotPlanErr :=
  match params with
  | [] => none
  | p :: rest =>
    if bound.contains idx || p.hasDefault then
      validateMissingSlotsAux rest bound (idx + 1)
    else
      some (.missingRequired idx)

def validateMissingSlots (params : List ParamSpec) (bound : List Nat) : Option SlotPlanErr :=
  validateMissingSlotsAux params bound 0

/-- Total, structurally recursive implementation of `plan_call_arg_slots`
    (`call_arg_reorder.zed:93-146`). -/
def planCallArgSlotsAux
    (params : List ParamSpec)
    (labels : List CallArgLabel)
    (nextPos : Nat)
    (seenNamed : Bool)
    (bound : List Nat)
    (revMap : List Nat) : Except SlotPlanErr ArgSlotPlan :=
  match labels with
  | [] =>
    match validateMissingSlots params bound with
    | some e => .error e
    | none => .ok { argToSlot := revMap.reverse, boundSlots := bound }
  | .pos :: rest =>
    if seenNamed then
      .error .posAfterNamed
    else if nextPos ≥ params.length then
      .error .arityTooMany
    else if bound.contains nextPos then
      .error (.duplicateArg nextPos)
    else
      planCallArgSlotsAux params rest (nextPos + 1) false (nextPos :: bound) (nextPos :: revMap)
  | .named lbl :: rest =>
    match findParamIndex params lbl with
    | none => .error (.unknownLabel lbl)
    | some p =>
      if bound.contains p then
        .error (.duplicateArg p)
      else
        planCallArgSlotsAux params rest nextPos true (p :: bound) (p :: revMap)

def planCallArgSlots (params : List ParamSpec) (labels : List CallArgLabel) :
    Except SlotPlanErr ArgSlotPlan :=
  planCallArgSlotsAux params labels 0 false [] []

/-- Invariant: `argToSlot.length = labels.length`. -/
theorem planCallArgSlotsAux_length
    (params : List ParamSpec) (labels : List CallArgLabel)
    (nextPos : Nat) (seenNamed : Bool) (bound revMap : List Nat) (plan : ArgSlotPlan)
    (hok : planCallArgSlotsAux params labels nextPos seenNamed bound revMap = .ok plan) :
    plan.argToSlot.length = revMap.length + labels.length := by
  induction labels generalizing nextPos seenNamed bound revMap with
  | nil =>
    simp only [planCallArgSlotsAux] at hok
    cases hv : validateMissingSlots params bound with
    | some e => rw [hv] at hok; cases hok
    | none =>
      rw [hv] at hok
      injection hok with hEq
      subst hEq
      simp
  | cons lbl rest ih =>
    cases lbl with
    | pos =>
      simp only [planCallArgSlotsAux] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · have hlen := ih (nextPos + 1) false (nextPos :: bound) (nextPos :: revMap) hok
            simp only [List.length_cons] at hlen ⊢
            omega
    | named nm =>
      simp only [planCallArgSlotsAux] at hok
      cases hf : findParamIndex params nm with
      | none => rw [hf] at hok; cases hok
      | some p =>
        rw [hf] at hok
        simp only at hok
        split at hok
        · cases hok
        · have hlen := ih nextPos true (p :: bound) (p :: revMap) hok
          simp only [List.length_cons] at hlen ⊢
          omega

theorem planCallArgSlots_length
    (params : List ParamSpec) (labels : List CallArgLabel) (plan : ArgSlotPlan)
    (hok : planCallArgSlots params labels = .ok plan) :
    plan.argToSlot.length = labels.length := by
  have h := planCallArgSlotsAux_length params labels 0 false [] [] plan hok
  simpa using h

/-- Invariant: every slot index produced by `planCallArgSlots` is strictly
    within `0 ..< params.length`. -/
theorem planCallArgSlotsAux_bounds
    (params : List ParamSpec) (labels : List CallArgLabel)
    (nextPos : Nat) (seenNamed : Bool) (bound revMap : List Nat) (plan : ArgSlotPlan)
    (hrev : ∀ s, s ∈ revMap → s < params.length)
    (hok : planCallArgSlotsAux params labels nextPos seenNamed bound revMap = .ok plan) :
    ∀ s, s ∈ plan.argToSlot → s < params.length := by
  induction labels generalizing nextPos seenNamed bound revMap with
  | nil =>
    simp only [planCallArgSlotsAux] at hok
    cases hv : validateMissingSlots params bound with
    | some e => rw [hv] at hok; cases hok
    | none =>
      rw [hv] at hok
      injection hok with hEq
      subst hEq
      intro s hs
      exact hrev s (List.mem_reverse.mp hs)
  | cons lbl rest ih =>
    cases lbl with
    | pos =>
      simp only [planCallArgSlotsAux] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i _ hlt _
            refine ih (nextPos + 1) false (nextPos :: bound) (nextPos :: revMap) ?_ hok
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hmem
            · omega
            · exact hrev s hmem
    | named nm =>
      simp only [planCallArgSlotsAux] at hok
      cases hf : findParamIndex params nm with
      | none => rw [hf] at hok; cases hok
      | some p =>
        rw [hf] at hok
        simp only at hok
        split at hok
        · cases hok
        · have hp : p < params.length := findParamIndex_bounds params nm p hf
          refine ih nextPos true (p :: bound) (p :: revMap) ?_ hok
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact hp
          · exact hrev s hmem

theorem planCallArgSlots_bounds
    (params : List ParamSpec) (labels : List CallArgLabel) (plan : ArgSlotPlan)
    (hok : planCallArgSlots params labels = .ok plan) :
    ∀ s, s ∈ plan.argToSlot → s < params.length :=
  planCallArgSlotsAux_bounds params labels 0 false [] [] plan (by intro _ h; cases h) hok

/-- Helper: `List.Nodup` preservation under `List.reverse`. -/
theorem nodup_reverse {α : Type} (xs : List α) (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hnot, htl⟩
    rw [List.reverse_cons]
    rw [List.nodup_append]
    refine ⟨ih htl, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro heq
    subst heq
    exact hnot (List.mem_reverse.mp hx)

/-- Invariant: `planCallArgSlots` never binds the same formal parameter slot
    twice (injective argument-to-slot assignment). -/
theorem planCallArgSlotsAux_nodup
    (params : List ParamSpec) (labels : List CallArgLabel)
    (nextPos : Nat) (seenNamed : Bool) (bound revMap : List Nat) (plan : ArgSlotPlan)
    (heqB : bound = revMap)
    (hnodup : revMap.Nodup)
    (hok : planCallArgSlotsAux params labels nextPos seenNamed bound revMap = .ok plan) :
    plan.argToSlot.Nodup := by
  rw [heqB] at hok
  clear heqB bound
  induction labels generalizing nextPos seenNamed revMap with
  | nil =>
    simp only [planCallArgSlotsAux] at hok
    cases hv : validateMissingSlots params revMap with
    | some e => rw [hv] at hok; cases hok
    | none =>
      rw [hv] at hok
      injection hok with hEq
      subst hEq
      exact nodup_reverse revMap hnodup
  | cons lbl rest ih =>
    cases lbl with
    | pos =>
      simp only [planCallArgSlotsAux] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i _ _ hnotc
            have hnotmem : nextPos ∉ revMap := by
              intro hmem
              have hc : revMap.contains nextPos = true := List.contains_iff_mem.mpr hmem
              exact hnotc hc
            exact ih (nextPos + 1) false (nextPos :: revMap)
              (List.nodup_cons.mpr ⟨hnotmem, hnodup⟩) hok
    | named nm =>
      simp only [planCallArgSlotsAux] at hok
      cases hf : findParamIndex params nm with
      | none => rw [hf] at hok; cases hok
      | some p =>
        rw [hf] at hok
        simp only at hok
        split at hok
        · cases hok
        · rename_i hnotc
          have hnotmem : p ∉ revMap := by
            intro hmem
            have hc : revMap.contains p = true := List.contains_iff_mem.mpr hmem
            exact hnotc hc
          exact ih nextPos true (p :: revMap)
            (List.nodup_cons.mpr ⟨hnotmem, hnodup⟩) hok

theorem planCallArgSlots_nodup
    (params : List ParamSpec) (labels : List CallArgLabel) (plan : ArgSlotPlan)
    (hok : planCallArgSlots params labels = .ok plan) :
    plan.argToSlot.Nodup :=
  planCallArgSlotsAux_nodup params labels 0 false [] [] plan rfl List.nodup_nil hok

/-- Helper: pigeonhole bound on a `Nodup` list of natural numbers `< n`. -/
theorem nodup_lt_length_le (xs : List Nat) (n : Nat)
    (hnodup : xs.Nodup) (hlt : ∀ x, x ∈ xs → x < n) :
    xs.length ≤ n := by
  have hsub : xs ⊆ List.range n := by
    intro x hx
    exact List.mem_range.mpr (hlt x hx)
  have hle : xs.length ≤ (List.range n).length := by
    clear hlt
    induction xs generalizing n with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnot, htl⟩
      have ha : a ∈ List.range n := hsub (List.mem_cons_self ..)
      -- Use erase on List.range n via a general subset-nodup lemma
      have hgeneral : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
        intro l1
        induction l1 with
        | nil => intro _ _ _; simp
        | cons u us ihu =>
          intro l2 hnd hsub'
          rw [List.nodup_cons] at hnd
          rcases hnd with ⟨hu_not, hus⟩
          have hu_in : u ∈ l2 := hsub' u (List.mem_cons_self ..)
          have hsub_er : ∀ x, x ∈ us → x ∈ l2.erase u := by
            intro x hx
            have hne : x ≠ u := fun h => hu_not (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsub' x (List.mem_cons_of_mem u hx))
          have hle_er := ihu (l2.erase u) hus hsub_er
          have her_len : (l2.erase u).length + 1 = l2.length := by
            rw [List.length_erase_of_mem hu_in]
            have hpos : 0 < l2.length := List.length_pos_of_mem hu_in
            omega
          simp only [List.length_cons]
          omega
      exact hgeneral (a :: tl) (List.range n) (List.nodup_cons.mpr ⟨hnot, htl⟩) hsub
  simpa [List.length_range] using hle

/-- Fail-closed arity bound: `planCallArgSlots` can never succeed if more
    arguments are supplied than formal parameters exist. -/
theorem planCallArgSlots_arity_le
    (params : List ParamSpec) (labels : List CallArgLabel) (plan : ArgSlotPlan)
    (hok : planCallArgSlots params labels = .ok plan) :
    labels.length ≤ params.length := by
  have hlen := planCallArgSlots_length params labels plan hok
  have hnd := planCallArgSlots_nodup params labels plan hok
  have hbd := planCallArgSlots_bounds params labels plan hok
  rw [← hlen]
  exact nodup_lt_length_le plan.argToSlot params.length hnd hbd

/-! ## 7. Type-Kind Compatibility Scoring (`argKindScore` & `callMatchScore`) -/

/-- Exact mirror of `arg_kind_sc` in `static_ext_calls.zed:216-234`:
    - `0` if either parameter or argument type kind is `.unknown`
    - `2` if both are known and equal
    - `-1` if both are known and distinct (disqualifying the overload). -/
def argKindScore (paramTy argTy : TypeKind) : Int :=
  match paramTy, argTy with
  | .unknown, _ => 0
  | _, .unknown => 0
  | k1, k2 => if k1 == k2 then 2 else -1

theorem argKindScore_unknown_left (k : TypeKind) :
    argKindScore .unknown k = 0 := by
  cases k <;> rfl

theorem argKindScore_unknown_right (k : TypeKind) :
    argKindScore k .unknown = 0 := by
  cases k <;> rfl

theorem argKindScore_self_known (k : TypeKind) (h : k ≠ .unknown) :
    argKindScore k k = 2 := by
  cases k
  · exact absurd rfl h
  · rfl
  · rfl
  · rfl
  · rfl

theorem argKindScore_mismatch_neg (k1 k2 : TypeKind)
    (h1 : k1 ≠ .unknown) (h2 : k2 ≠ .unknown) (hne : k1 ≠ k2) :
    argKindScore k1 k2 = -1 := by
  cases k1 <;> cases k2 <;> simp_all [argKindScore]

/-- Accumulate `argKindScore` across all argument indices `0 ..< args.length`
    using the validated `plan.argToSlot`. Returns `none` iff any argument
    incurs a type mismatch (`-1`), mirroring `static_ext_calls.zed:279-287`. -/
def callMatchScoreAux (params : List ParamSpec) :
    List Nat → List ArgFact → Nat → Option Nat
  | [], [], acc => some acc
  | s :: slots, a :: args, acc =>
    match params[s]? with
    | none => none
    | some ps =>
      let dsc := argKindScore ps.tyKind a.tyKind
      if dsc < 0 then none
      else callMatchScoreAux params slots args (acc + dsc.toNat)
  | _, _, _ => none

def callMatchScore (params : List ParamSpec) (plan : ArgSlotPlan) (args : List ArgFact) :
    Option Nat :=
  callMatchScoreAux params plan.argToSlot args 0

/-- Helper: `callMatchScoreAux` is shift-invariant in its accumulator `acc`. -/
theorem callMatchScoreAux_shift (params : List ParamSpec)
    (slots : List Nat) (args : List ArgFact) (acc1 acc2 : Nat) :
    callMatchScoreAux params slots args (acc1 + acc2) =
      (callMatchScoreAux params slots args acc1).map (· + acc2) := by
  induction slots generalizing args acc1 with
  | nil =>
    cases args <;> simp [callMatchScoreAux]
  | cons s rest ih =>
    cases args with
    | nil => simp [callMatchScoreAux]
    | cons a arest =>
      cases hp : params[s]? with
      | none => simp [callMatchScoreAux, hp]
      | some ps =>
        simp only [callMatchScoreAux, hp]
        split
        · simp
        · have hcomm : acc1 + acc2 + (argKindScore ps.tyKind a.tyKind).toNat =
              (acc1 + (argKindScore ps.tyKind a.tyKind).toNat) + acc2 := by omega
          rw [hcomm]
          exact ih arest (acc1 + (argKindScore ps.tyKind a.tyKind).toNat)

/-- Disqualification soundness: if any argument position has a type mismatch
    (`argKindScore < 0`), `callMatchScoreAux` returns `none`. -/
theorem callMatchScoreAux_disqualifies_head (params : List ParamSpec)
    (s : Nat) (slots : List Nat) (a : ArgFact) (args : List ArgFact)
    (ps : ParamSpec) (acc : Nat)
    (hp : params[s]? = some ps)
    (hmis : argKindScore ps.tyKind a.tyKind < 0) :
    callMatchScoreAux params (s :: slots) (a :: args) acc = none := by
  simp [callMatchScoreAux, hp, hmis]

/-- Exact characterization: `callMatchScoreAux` returns `some score` iff the
    slot and argument lists have equal length and every paired `(slot, arg)`
    resolves to a compatible parameter (`argKindScore ≥ 0`). -/
theorem callMatchScoreAux_isSome_iff (params : List ParamSpec)
    (slots : List Nat) (args : List ArgFact) (acc : Nat) :
    (callMatchScoreAux params slots args acc).isSome = true ↔
      slots.length = args.length ∧
      ∀ (j : Nat) (s : Nat) (a : ArgFact),
        slots[j]? = some s → args[j]? = some a →
        ∃ ps, params[s]? = some ps ∧ ¬(argKindScore ps.tyKind a.tyKind < 0) := by
  induction slots generalizing args acc with
  | nil =>
    cases args with
    | nil => simp [callMatchScoreAux]
    | cons _ _ => simp [callMatchScoreAux]
  | cons s rest ih =>
    cases args with
    | nil => simp [callMatchScoreAux]
    | cons a arest =>
      simp only [callMatchScoreAux]
      cases hp : params[s]? with
      | none =>
        constructor
        · intro h; simp at h
        · intro ⟨_, hall⟩
          have ⟨ps, hps, _⟩ := hall 0 s a rfl rfl
          rw [hp] at hps; cases hps
      | some ps =>
        by_cases hneg : argKindScore ps.tyKind a.tyKind < 0
        · simp only [hneg, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro ⟨_, hall⟩
          have ⟨ps', hps', hnn⟩ := hall 0 s a rfl rfl
          rw [hp] at hps'
          injection hps' with hEq
          subst hEq
          exact hnn hneg
        · simp only [hneg, ↓reduceIte]
          rw [ih arest (acc + (argKindScore ps.tyKind a.tyKind).toNat)]
          constructor
          · intro ⟨hlen, hall⟩
            refine ⟨by simp [hlen], ?_⟩
            intro j s' a' hs' ha'
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hs' ha'
              subst hs'; subst ha'
              exact ⟨ps, hp, hneg⟩
            | succ j' =>
              exact hall j' s' a' hs' ha'
          · intro ⟨hlen, hall⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            refine ⟨hlen, ?_⟩
            intro j s' a' hs' ha'
            exact hall (j + 1) s' a' hs' ha'

/-! ## 8. Multi-Overload Preservation Table (`OverloadTable`, mirroring `enrich_ovl_fns`) -/

/-- Complete static facet summary for one top-level function overload,
    mirroring `FnFacetInfo` in `static_facets.zed:389-397` together with its
    owning `declId`, `bodyId`, and `name`. -/
structure FnFacetInfo where
  declId : DeclId
  bodyId : BodyId
  name : FnName
  params : List ParamSpec
  retMeta : StaticTypeMeta := StaticTypeMeta.empty
  isSanitizer : Bool := false
  isPure : Bool := false
  isCryptosafe : Bool := false
  isImpure : Bool := false
  deriving DecidableEq, Repr

/-- Required arity (count of parameters without defaults), mirroring
    `fn_req_arity` in `static_range_check.zed:441`. -/
def FnFacetInfo.reqArity (fi : FnFacetInfo) : Nat :=
  fi.params.foldl (fun acc p => if p.hasDefault then acc else acc + 1) 0

/-- Sound join of return metadata across same-arity overloads, mirroring
    `set_ovl_ar` in `static_range_check.zed:418-431`.
    If both overloads have bounded return ranges, joins them via `IntRange.join`;
    if either is unbounded (`none`), the joined return range is `none` (fail-closed!). -/
def joinRetMeta (a b : StaticTypeMeta) : StaticTypeMeta :=
  { taint := if a.taint == b.taint then a.taint
             else if a.taint.isTainted || b.taint.isTainted then .genericTaint
             else .clean
    unit := if a.unit == b.unit then a.unit else .none
    range := match a.range, b.range with
             | some ra, some rb => some (ra.join rb)
             | _, _ => none
    hasWhere := a.hasWhere || b.hasWhere }

theorem joinRetMeta_range_sound_left (a b : StaticTypeMeta) (ra rj : IntRange) (x : Int)
    (ha : a.range = some ra)
    (hj : (joinRetMeta a b).range = some rj)
    (hx : ra.contains x = true) :
    rj.contains x = true := by
  simp only [joinRetMeta, ha] at hj
  cases hb : b.range with
  | none => rw [hb] at hj; cases hj
  | some rb =>
    rw [hb] at hj
    injection hj with hEq
    subst hEq
    exact IntRange.join_left ra rb x hx

theorem joinRetMeta_range_sound_right (a b : StaticTypeMeta) (rb rj : IntRange) (x : Int)
    (hb : b.range = some rb)
    (hj : (joinRetMeta a b).range = some rj)
    (hx : rb.contains x = true) :
    rj.contains x = true := by
  simp only [joinRetMeta, hb] at hj
  cases ha : a.range with
  | none => rw [ha] at hj; cases hj
  | some ra =>
    rw [ha] at hj
    injection hj with hEq
    subst hEq
    exact IntRange.join_right ra rb x hx

/-- Fail-closed return range join: if either overload has an unbounded return
    type (`none`), the joined return metadata has `range = none`. -/
theorem joinRetMeta_fail_closed_left (a b : StaticTypeMeta) (ha : a.range = none) :
    (joinRetMeta a b).range = none := by
  simp [joinRetMeta, ha]

theorem joinRetMeta_fail_closed_right (a b : StaticTypeMeta) (hb : b.range = none) :
    (joinRetMeta a b).range = none := by
  cases ha : a.range <;> simp [joinRetMeta, ha, hb]

theorem joinRetMeta_range_comm_contains (a b : StaticTypeMeta) (x : Int) :
    (match (joinRetMeta a b).range with | some r => r.contains x | none => true) =
    (match (joinRetMeta b a).range with | some r => r.contains x | none => true) := by
  cases ha : a.range <;> cases hb : b.range <;> simp [joinRetMeta, ha, hb]
  exact IntRange.join_comm_contains _ _ x

/-- S42 Multi-Overload Preservation Table mirroring the `@ovl:*` / `@ovl_d:*` /
    `@ovl_b:*` / `@ovl_ar:*` indices constructed by `enrich_ovl_fns` in
    `static_range_check.zed:448-488`. -/
structure OverloadTable where
  byDecl : List (DeclId × FnFacetInfo) := []
  byBody : List (BodyId × FnFacetInfo) := []
  byNameArityRet : List ((FnName × Nat) × StaticTypeMeta) := []
  overloadedNames : List FnName := []
  deriving DecidableEq, Repr

/-- Association-list lookup returning the first matching entry. -/
def assocLookup {K V : Type} [DecidableEq K] (xs : List (K × V)) (k : K) : Option V :=
  match xs with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else assocLookup rest k

/-- Association-list update/insert preserving all other keys. -/
def assocSet {K V : Type} [DecidableEq K] (xs : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: assocSet rest k v

theorem assocLookup_set_same {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (v : V) :
    assocLookup (assocSet xs k v) k = some v := by
  induction xs with
  | nil => simp [assocSet, assocLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [assocSet]
    by_cases h : k' = k
    · subst h; simp [assocLookup]
    · have hne : (k' == k) = false := beq_false_of_ne h
      simp [hne, assocLookup, ih]

theorem assocLookup_set_other {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k1 k2 : K) (v : V) (hne : k1 ≠ k2) :
    assocLookup (assocSet xs k1 v) k2 = assocLookup xs k2 := by
  induction xs with
  | nil =>
    have hf : (k1 == k2) = false := beq_false_of_ne hne
    simp [assocSet, assocLookup, hf]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [assocSet]
    by_cases h1 : k' = k1
    · subst h1
      have hf : (k' == k2) = false := beq_false_of_ne hne
      simp [assocLookup, hf]
    · have hf1 : (k' == k1) = false := beq_false_of_ne h1
      simp only [hf1, Bool.false_eq_true, ↓reduceIte, assocLookup]
      by_cases h2 : k' = k2
      · subst h2; simp
      · have hf2 : (k' == k2) = false := beq_false_of_ne h2
        simp [hf2, ih]

/-- Update `@ovl_ar:<name>/<arity>` entry using `joinRetMeta` (`set_ovl_ar`). -/
def setOvlAr (tbl : List ((FnName × Nat) × StaticTypeMeta))
    (key : FnName × Nat) (rm : StaticTypeMeta) : List ((FnName × Nat) × StaticTypeMeta) :=
  match assocLookup tbl key with
  | none => assocSet tbl key rm
  | some prev => assocSet tbl key (joinRetMeta prev rm)

/-- Register a single overload `fi` into `OverloadTable`, preserving its
    `declId` entry, `bodyId` entry, and joining its return metadata for its
    parameter arity. -/
def addOverload (tbl : OverloadTable) (fi : FnFacetInfo) : OverloadTable :=
  let alreadyHasName := tbl.byDecl.any (fun p => p.2.name == fi.name)
  { byDecl := assocSet tbl.byDecl fi.declId fi
    byBody := assocSet tbl.byBody fi.bodyId fi
    byNameArityRet := setOvlAr tbl.byNameArityRet (fi.name, fi.params.length) fi.retMeta
    overloadedNames :=
      if alreadyHasName && !tbl.overloadedNames.contains fi.name then
        fi.name :: tbl.overloadedNames
      else
        tbl.overloadedNames }

/-- Build the full S42 `OverloadTable` from a list of top-level function
    declarations (`enrich_ovl_fns`). -/
def buildOverloadTable (decls : List FnFacetInfo) : OverloadTable :=
  decls.foldl addOverload {}

/-- Helper: `addOverload` preserves every distinct `declId` already in the table. -/
theorem addOverload_preserves_other_decl (tbl : OverloadTable) (fi : FnFacetInfo)
    (did : DeclId) (hne : fi.declId ≠ did) :
    assocLookup (addOverload tbl fi).byDecl did = assocLookup tbl.byDecl did := by
  simp only [addOverload]
  exact assocLookup_set_other tbl.byDecl fi.declId did fi hne

/-- Helper: `addOverload` installs `fi` at `fi.declId`. -/
theorem addOverload_sets_decl (tbl : OverloadTable) (fi : FnFacetInfo) :
    assocLookup (addOverload tbl fi).byDecl fi.declId = some fi := by
  simp only [addOverload]
  exact assocLookup_set_same tbl.byDecl fi.declId fi

/-- Helper: `addOverload` preserves every distinct `bodyId` already in the table. -/
theorem addOverload_preserves_other_body (tbl : OverloadTable) (fi : FnFacetInfo)
    (bid : BodyId) (hne : fi.bodyId ≠ bid) :
    assocLookup (addOverload tbl fi).byBody bid = assocLookup tbl.byBody bid := by
  simp only [addOverload]
  exact assocLookup_set_other tbl.byBody fi.bodyId bid fi hne

/-- Helper: `addOverload` installs `fi` at `fi.bodyId`. -/
theorem addOverload_sets_body (tbl : OverloadTable) (fi : FnFacetInfo) :
    assocLookup (addOverload tbl fi).byBody fi.bodyId = some fi := by
  simp only [addOverload]
  exact assocLookup_set_same tbl.byBody fi.bodyId fi

/-- Fold helper: if `fi.declId` does not appear in `rest`, folding `addOverload`
    over `rest` leaves `assocLookup tbl.byDecl fi.declId` unchanged. -/
theorem foldl_addOverload_preserves_decl (rest : List FnFacetInfo) (tbl : OverloadTable)
    (did : DeclId) (hfresh : ∀ g, g ∈ rest → g.declId ≠ did) :
    assocLookup (rest.foldl addOverload tbl).byDecl did = assocLookup tbl.byDecl did := by
  induction rest generalizing tbl with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    rw [ih (addOverload tbl g) (fun x hx => hfresh x (List.mem_cons_of_mem g hx))]
    exact addOverload_preserves_other_decl tbl g did (hfresh g (List.mem_cons_self ..))

/-- Fold helper: if `fi.bodyId` does not appear in `rest`, folding `addOverload`
    over `rest` leaves `assocLookup tbl.byBody fi.bodyId` unchanged. -/
theorem foldl_addOverload_preserves_body (rest : List FnFacetInfo) (tbl : OverloadTable)
    (bid : BodyId) (hfresh : ∀ g, g ∈ rest → g.bodyId ≠ bid) :
    assocLookup (rest.foldl addOverload tbl).byBody bid = assocLookup tbl.byBody bid := by
  induction rest generalizing tbl with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    rw [ih (addOverload tbl g) (fun x hx => hfresh x (List.mem_cons_of_mem g hx))]
    exact addOverload_preserves_other_body tbl g bid (hfresh g (List.mem_cons_self ..))

/-- Core S42 Preservation Theorem 1 (`@ovl_d:<did>`):
    When declarations have distinct `declId`s, `buildOverloadTable` preserves
    EVERY overload's `FnFacetInfo` — no overload is ever overwritten, even when
    multiple overloads share the exact same function name! -/
theorem buildOverloadTable_preserves_all_decls
    (decls : List FnFacetInfo)
    (huniq : (decls.map FnFacetInfo.declId).Nodup)
    (fi : FnFacetInfo) (hmem : fi ∈ decls) :
    assocLookup (buildOverloadTable decls).byDecl fi.declId = some fi := by
  unfold buildOverloadTable
  suffices ∀ (tbl : OverloadTable),
      (decls.map FnFacetInfo.declId).Nodup → fi ∈ decls →
      assocLookup (decls.foldl addOverload tbl).byDecl fi.declId = some fi from
    this {} huniq hmem
  clear huniq hmem
  intro tbl hnd hm
  induction decls generalizing tbl with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, htl⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hmem_tl
    · have hfresh : ∀ g, g ∈ tl → g.declId ≠ fi.declId := by
        intro g hg heq
        exact hnot (heq ▸ List.mem_map_of_mem hg)
      rw [foldl_addOverload_preserves_decl tl (addOverload tbl fi) fi.declId hfresh]
      exact addOverload_sets_decl tbl fi
    · exact ih (addOverload tbl hd) htl hmem_tl

/-- Core S42 Preservation Theorem 2 (`@ovl_b:<bid>`):
    When declarations have distinct `bodyId`s, `buildOverloadTable` preserves
    EVERY overload's `FnFacetInfo` indexed by `bodyId`, enabling exact
    per-overload body environment restoration (`ovl_env` / `fix_ovl_ctx`). -/
theorem buildOverloadTable_preserves_all_bodies
    (decls : List FnFacetInfo)
    (huniq : (decls.map FnFacetInfo.bodyId).Nodup)
    (fi : FnFacetInfo) (hmem : fi ∈ decls) :
    assocLookup (buildOverloadTable decls).byBody fi.bodyId = some fi := by
  unfold buildOverloadTable
  suffices ∀ (tbl : OverloadTable),
      (decls.map FnFacetInfo.bodyId).Nodup → fi ∈ decls →
      assocLookup (decls.foldl addOverload tbl).byBody fi.bodyId = some fi from
    this {} huniq hmem
  clear huniq hmem
  intro tbl hnd hm
  induction decls generalizing tbl with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, htl⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hmem_tl
    · have hfresh : ∀ g, g ∈ tl → g.bodyId ≠ fi.bodyId := by
        intro g hg heq
        exact hnot (heq ▸ List.mem_map_of_mem hg)
      rw [foldl_addOverload_preserves_body tl (addOverload tbl fi) fi.bodyId hfresh]
      exact addOverload_sets_body tbl fi
    · exact ih (addOverload tbl hd) htl hmem_tl

/-! ## 9. Multi-Overload Argument Facet Verification (`checkOvlArg` & `checkOvlCall`) -/

/-- Candidate matching for a single overload `fi` against a call to `cn` with
    argument labels `labels` and argument facts `args`.
    Returns `some (plan, score)` iff:
    1. `fi.name == cn`,
    2. `planCallArgSlots fi.params labels = .ok plan` (arity + labels + defaults valid),
    3. `callMatchScore fi.params plan args = some score` (no type mismatch). -/
def candidateMatch (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact)
    (fi : FnFacetInfo) : Option (ArgSlotPlan × Nat) :=
  if fi.name != cn then none
  else
    match planCallArgSlots fi.params labels with
    | .error _ => none
    | .ok plan =>
      match callMatchScore fi.params plan args with
      | none => none
      | some sc => some (plan, sc)

/-- Check argument `i` against a matched overload `fi` and its validated `plan`. -/
def checkMatchedArg (fi : FnFacetInfo) (plan : ArgSlotPlan) (args : List ArgFact) (i : Nat) :
    Option FacetErr :=
  match plan.argToSlot[i]?, args[i]? with
  | some pi, some arg =>
    match fi.params[pi]? with
    | some pm => checkParamFacet fi.isSanitizer pm.facetMeta arg
    | none => none
  | _, _ => none

/-- Compute the maximum compatibility score across all matching candidates in
    `decls`, or `none` if no overload matches. -/
def bestScore (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) : Option Nat :=
  decls.foldl (fun acc fi =>
    match candidateMatch cn labels args fi with
    | none => acc
    | some (_, sc) =>
      match acc with
      | none => some sc
      | some b => some (if sc > b then sc else b)) none

/-- Stateful accumulator matching the exact loop in former helper check_ovl_arg (refactored/removed from `zed/selfhost/stage1_driver/static_ext_calls.zed`):
    - `best : Option Nat` (`none` corresponds to `best = -1`)
    - `err : Option FacetErr` (`none` corresponds to `#none`)
    When a candidate has `sc > best`: resets `(best, err)` to `(some sc, e2)`.
    When a candidate ties `sc == best`: keeps the first error fail-closed
    (`if err.isNone then e2 else err`). -/
structure OvlArgState where
  best : Option Nat := none
  err : Option FacetErr := none
  deriving DecidableEq, Repr

/-- Single loop iteration of `check_ovl_arg`. -/
def stepOvlArg (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (st : OvlArgState) (fi : FnFacetInfo) : OvlArgState :=
  match candidateMatch cn labels args fi with
  | none => st
  | some (plan, sc) =>
    match st.best with
    | none =>
      { best := some sc, err := checkMatchedArg fi plan args i }
    | some b =>
      if sc > b then
        { best := some sc, err := checkMatchedArg fi plan args i }
      else if sc == b then
        let e2 := checkMatchedArg fi plan args i
        { best := some b, err := match st.err with | none => e2 | some e => some e }
      else
        st

/-- Exact model of `check_ovl_arg` (`static_ext_calls.zed:265-304`). -/
def checkOvlArgState (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) : OvlArgState :=
  decls.foldl (stepOvlArg cn labels args i) {}

def checkOvlArg (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) : Option FacetErr :=
  (checkOvlArgState decls cn labels args i).err

/-- Full call-site multi-overload checker across all arguments `0 ..< args.length`,
    including the `compile` + `#secret` guard from `check_call_arg_facets`
    (`static_ext_calls.zed:323`). -/
def checkOvlCallAux (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) : Nat → Option FacetErr
  | 0 => none
  | n + 1 =>
    match checkOvlCallAux decls cn labels args n with
    | some e => some e
    | none =>
      match args[n]? with
      | some a =>
        if cn == FN_COMPILE && a.taint == .secret then
          some .compileSecretRefused
        else
          checkOvlArg decls cn labels args n
      | none => none

def checkOvlCall (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) : Option FacetErr :=
  checkOvlCallAux decls cn labels args args.length

/-! ## 10. Core Soundness & Fail-Closed Rejection Proofs for `checkOvlArg` -/

/-- Helper: `bestScore` over `foldl` with an arbitrary initial accumulator. -/
def bestScoreFrom (init : Option Nat) (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) : Option Nat :=
  decls.foldl (fun acc fi =>
    match candidateMatch cn labels args fi with
    | none => acc
    | some (_, sc) =>
      match acc with
      | none => some sc
      | some b => some (if sc > b then sc else b)) init

theorem bestScore_eq_bestScoreFrom (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) :
    bestScore decls cn labels args = bestScoreFrom none decls cn labels args := rfl

/-- `stepOvlArg` updates `.best` identically to `bestScoreFrom`. -/
theorem foldl_stepOvlArg_best (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) (st : OvlArgState) :
    (decls.foldl (stepOvlArg cn labels args i) st).best =
      bestScoreFrom st.best decls cn labels args := by
  induction decls generalizing st with
  | nil => rfl
  | cons fi rest ih =>
    simp only [List.foldl_cons, bestScoreFrom]
    rw [ih (stepOvlArg cn labels args i st fi)]
    congr 1
    simp only [stepOvlArg]
    cases hm : candidateMatch cn labels args fi with
    | none => rfl
    | some p =>
      rcases p with ⟨plan, sc⟩
      cases hb : st.best with
      | none => rfl
      | some b =>
        by_cases hgt : sc > b
        · simp [hgt]
        · by_cases heq : sc = b
          · subst heq; simp [hgt]
          · have hbeq : (sc == b) = false := beq_false_of_ne heq
            simp [hgt, hbeq, hb]

theorem checkOvlArgState_best_eq_bestScore (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) :
    (checkOvlArgState decls cn labels args i).best = bestScore decls cn labels args :=
  foldl_stepOvlArg_best decls cn labels args i {}

/-- Monotonicity of `bestScoreFrom`: `best` never decreases during the fold. -/
theorem bestScoreFrom_mono (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (b : Nat) :
    ∃ b', bestScoreFrom (some b) decls cn labels args = some b' ∧ b ≤ b' := by
  induction decls generalizing b with
  | nil => exact ⟨b, rfl, Nat.le_refl b⟩
  | cons fi rest ih =>
    simp only [bestScoreFrom, List.foldl_cons]
    cases hm : candidateMatch cn labels args fi with
    | none => exact ih b
    | some p =>
      rcases p with ⟨plan, sc⟩
      have ⟨b', hEq, hle⟩ := ih (if sc > b then sc else b)
      refine ⟨b', hEq, ?_⟩
      split at hle <;> omega

/-- Every matching candidate in `decls` has score `≤ bestScore`. -/
theorem bestScoreFrom_ge_mem (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (init : Option Nat)
    (fi : FnFacetInfo) (plan : ArgSlotPlan) (sc : Nat)
    (hmem : fi ∈ decls)
    (hmatch : candidateMatch cn labels args fi = some (plan, sc)) :
    ∃ b', bestScoreFrom init decls cn labels args = some b' ∧ sc ≤ b' := by
  induction decls generalizing init with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [bestScoreFrom, List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hmatch]
      cases init with
      | none => exact bestScoreFrom_mono tl cn labels args sc
      | some b0 =>
        have ⟨b', hEq, hle⟩ := bestScoreFrom_mono tl cn labels args (if sc > b0 then sc else b0)
        refine ⟨b', hEq, ?_⟩
        split at hle <;> omega
    · cases hm : candidateMatch cn labels args hd with
      | none => exact ih init htl
      | some p =>
        rcases p with ⟨_, sc0⟩
        cases init with
        | none => exact ih (some sc0) htl
        | some b0 => exact ih (some (if sc0 > b0 then sc0 else b0)) htl

theorem bestScore_ge_mem (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact)
    (fi : FnFacetInfo) (plan : ArgSlotPlan) (sc : Nat)
    (hmem : fi ∈ decls)
    (hmatch : candidateMatch cn labels args fi = some (plan, sc)) :
    ∃ b, bestScore decls cn labels args = some b ∧ sc ≤ b :=
  bestScoreFrom_ge_mem decls cn labels args none fi plan sc hmem hmatch

/-- Witness existence: if `bestScore = some b`, then some `fi ∈ decls` achieves
    exactly score `b`. -/
theorem bestScoreFrom_witness (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (init : Option Nat) (b : Nat)
    (hb : bestScoreFrom init decls cn labels args = some b) :
    init = some b ∨ ∃ fi plan, fi ∈ decls ∧ candidateMatch cn labels args fi = some (plan, b) := by
  induction decls generalizing init with
  | nil =>
    simp [bestScoreFrom] at hb
    exact Or.inl hb
  | cons hd tl ih =>
    simp only [bestScoreFrom, List.foldl_cons] at hb
    cases hm : candidateMatch cn labels args hd with
    | none =>
      rw [hm] at hb
      rcases ih init hb with h0 | ⟨fi, plan, hmem, hmat⟩
      · exact Or.inl h0
      · exact Or.inr ⟨fi, plan, List.mem_cons_of_mem hd hmem, hmat⟩
    | some p =>
      rcases p with ⟨plan0, sc0⟩
      rw [hm] at hb
      cases init with
      | none =>
        rcases ih (some sc0) hb with h0 | ⟨fi, plan, hmem, hmat⟩
        · injection h0 with hEq; subst hEq
          exact Or.inr ⟨hd, plan0, List.mem_cons_self .., hm⟩
        · exact Or.inr ⟨fi, plan, List.mem_cons_of_mem hd hmem, hmat⟩
      | some b0 =>
        rcases ih (some (if sc0 > b0 then sc0 else b0)) hb with h0 | ⟨fi, plan, hmem, hmat⟩
        · injection h0 with hEq
          by_cases hgt : sc0 > b0
          · simp [hgt] at hEq; subst hEq
            exact Or.inr ⟨hd, plan0, List.mem_cons_self .., hm⟩
          · simp [hgt] at hEq; subst hEq
            exact Or.inl rfl
        · exact Or.inr ⟨fi, plan, List.mem_cons_of_mem hd hmem, hmat⟩

theorem bestScore_witness (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (b : Nat)
    (hb : bestScore decls cn labels args = some b) :
    ∃ fi plan, fi ∈ decls ∧ candidateMatch cn labels args fi = some (plan, b) := by
  rcases bestScoreFrom_witness decls cn labels args none b hb with h0 | hw
  · cases h0
  · exact hw

/-- `bestScore = none` iff no declaration in `decls` matches. -/
theorem bestScore_none_iff (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) :
    bestScore decls cn labels args = none ↔
      ∀ fi, fi ∈ decls → candidateMatch cn labels args fi = none := by
  constructor
  · intro hnone fi hmem
    cases hm : candidateMatch cn labels args fi with
    | none => rfl
    | some p =>
      rcases p with ⟨plan, sc⟩
      have ⟨b, hb, _⟩ := bestScore_ge_mem decls cn labels args fi plan sc hmem hm
      rw [hnone] at hb; cases hb
  · intro hall
    cases hb : bestScore decls cn labels args with
    | none => rfl
    | some b =>
      rcases bestScore_witness decls cn labels args b hb with ⟨fi, plan, hmem, hm⟩
      rw [hall fi hmem] at hm; cases hm

/-- Exact Semantic Invariant of the `check_ovl_arg` loop!
    Tracks that `st.err = none` iff every already-seen declaration matching
    with score `= st.best` passed `checkMatchedArg`. -/
def OvlLoopInv (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (seen : List FnFacetInfo) (st : OvlArgState) : Prop :=
  st.best = bestScore seen cn labels args ∧
  (st.err = none ↔
    ∀ fi plan sc, fi ∈ seen →
      candidateMatch cn labels args fi = some (plan, sc) →
      st.best = some sc →
      checkMatchedArg fi plan args i = none)

/-- Base case: empty `seen` list satisfies `OvlLoopInv`. -/
theorem ovlLoopInv_nil (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) :
    OvlLoopInv cn labels args i [] {} := by
  refine ⟨rfl, ?_⟩
  simp

/-- Inductive step: appending `fi` to `seen` and stepping `st` via `stepOvlArg`
    preserves `OvlLoopInv`! -/
theorem ovlLoopInv_step (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (seen : List FnFacetInfo) (st : OvlArgState) (fi : FnFacetInfo)
    (hinv : OvlLoopInv cn labels args i seen st) :
    OvlLoopInv cn labels args i (seen ++ [fi]) (stepOvlArg cn labels args i st fi) := by
  rcases hinv with ⟨hbest, herr⟩
  have hbest_next : (stepOvlArg cn labels args i st fi).best =
      bestScore (seen ++ [fi]) cn labels args := by
    unfold bestScore at hbest ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hbest]
    simp only [stepOvlArg]
    cases hm : candidateMatch cn labels args fi with
    | none => rfl
    | some p =>
      rcases p with ⟨plan, sc⟩
      cases hb : st.best with
      | none => rfl
      | some b =>
        by_cases hgt : sc > b
        · simp [hgt]
        · by_cases heq : sc = b
          · subst heq; simp [hgt]
          · have hbeq : (sc == b) = false := beq_false_of_ne heq
            simp [hgt, hbeq, hb]
  refine ⟨hbest_next, ?_⟩
  simp only [stepOvlArg]
  cases hm : candidateMatch cn labels args fi with
  | none =>
    simp only [List.mem_append, List.mem_singleton]
    rw [herr]
    constructor
    · intro hall g plan sc hmem hmat hb
      rcases hmem with hseen | rfl
      · exact hall g plan sc hseen hmat hb
      · rw [hm] at hmat; cases hmat
    · intro hall g plan sc hseen hmat hb
      exact hall g plan sc (Or.inl hseen) hmat hb
  | some p =>
    rcases p with ⟨plan_fi, sc_fi⟩
    cases hb : st.best with
    | none =>
      -- No previous declaration matched at all!
      have hnone_seen : ∀ g, g ∈ seen → candidateMatch cn labels args g = none :=
        (bestScore_none_iff seen cn labels args).mp (hbest.symm.trans hb)
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · intro hok g plan sc hmem hmat hsc
        rcases hmem with hseen | rfl
        · rw [hnone_seen g hseen] at hmat; cases hmat
        · rw [hm] at hmat
          injection hmat with hEq
          injection hEq with hP hS
          subst hP
          exact hok
      · intro hall
        exact hall fi plan_fi sc_fi (Or.inr rfl) hm rfl
    | some b =>
      by_cases hgt : sc_fi > b
      · -- Strict improvement: `sc_fi > b`, so no earlier declaration has score `sc_fi`!
        simp only [hgt, ↓reduceIte, List.mem_append, List.mem_singleton]
        constructor
        · intro hok g plan sc hmem hmat hsc
          injection hsc with hEqS; subst hEqS
          rcases hmem with hseen | rfl
          · have ⟨b', hb', hle⟩ := bestScore_ge_mem seen cn labels args g plan sc_fi hseen hmat
            rw [← hbest, hb] at hb'
            injection hb' with hbb; subst hbb
            omega
          · rw [hm] at hmat
            injection hmat with hEq
            injection hEq with hP _
            subst hP
            exact hok
        · intro hall
          exact hall fi plan_fi sc_fi (Or.inr rfl) hm rfl
      · by_cases heq : sc_fi = b
        · -- Tied optimal score `sc_fi = b`: BOTH earlier tied overloads AND `fi` must pass!
          subst heq
          simp only [hgt, ↓reduceIte, beq_self_eq_true, List.mem_append, List.mem_singleton]
          constructor
          · intro hok g plan sc hmem hmat hsc
            cases hst : st.err with
            | some e => rw [hst] at hok; cases hok
            | none =>
              rw [hst] at hok
              rcases hmem with hseen | rfl
              · exact (herr.mp hst) g plan sc hseen hmat (hb.trans hsc)
              · rw [hm] at hmat
                injection hmat with hEq
                injection hEq with hP _
                subst hP
                exact hok
          · intro hall
            have hst : st.err = none := by
              apply herr.mpr
              intro g plan sc hseen hmat hsc
              rw [hb] at hsc
              exact hall g plan sc (Or.inl hseen) hmat hsc
            have hfi : checkMatchedArg fi plan_fi args i = none :=
              hall fi plan_fi sc_fi (Or.inr rfl) hm rfl
            rw [hst, hfi]
        · -- Strictly lower score `sc_fi < b`: `fi` is ignored and `st` is unchanged.
          have hbeq : (sc_fi == b) = false := beq_false_of_ne heq
          simp only [hgt, ↓reduceIte, hbeq, Bool.false_eq_true, List.mem_append, List.mem_singleton]
          rw [herr]
          constructor
          · intro hall g plan sc hmem hmat hsc
            rcases hmem with hseen | rfl
            · exact hall g plan sc hseen hmat hsc
            · rw [hm] at hmat
              injection hmat with hEq
              injection hEq with _ hS
              rw [hb] at hsc
              injection hsc with hS2
              omega
          · intro hall g plan sc hseen hmat hsc
            exact hall g plan sc (Or.inl hseen) hmat hsc

/-- Main Loop Characterization Theorem:
    `checkOvlArgState decls cn labels args i` satisfies `OvlLoopInv` for the
    entire declaration list `decls`. -/
theorem checkOvlArgState_inv (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) :
    OvlLoopInv cn labels args i decls (checkOvlArgState decls cn labels args i) := by
  unfold checkOvlArgState
  suffices ∀ (prefix_ : List FnFacetInfo) (st : OvlArgState),
      OvlLoopInv cn labels args i prefix_ st →
      OvlLoopInv cn labels args i (prefix_ ++ decls) (decls.foldl (stepOvlArg cn labels args i) st) by
    simpa using this [] {} (ovlLoopInv_nil cn labels args i)
  induction decls with
  | nil =>
    intro prefix_ st hinv
    simpa using hinv
  | cons fi rest ih =>
    intro prefix_ st hinv
    simp only [List.foldl_cons]
    have hstep := ovlLoopInv_step cn labels args i prefix_ st fi hinv
    have hrest := ih (prefix_ ++ [fi]) (stepOvlArg cn labels args i st fi) hstep
    simpa [List.append_assoc] using hrest

/-- **Primary S42 Soundness & Completeness Characterization (`checkOvlArg`)**:
    `checkOvlArg decls cn labels args i = none` IF AND ONLY IF every matching
    overload `fi ∈ decls` achieving the optimal compatibility score `bestScore`
    satisfies `checkMatchedArg fi plan args i = none`! -/
theorem checkOvlArg_none_iff (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) :
    checkOvlArg decls cn labels args i = none ↔
      ∀ fi plan sc, fi ∈ decls →
        candidateMatch cn labels args fi = some (plan, sc) →
        bestScore decls cn labels args = some sc →
        checkMatchedArg fi plan args i = none := by
  have ⟨hbest, herr⟩ := checkOvlArgState_inv decls cn labels args i
  unfold checkOvlArg
  rw [herr, hbest]

/-- **Fail-Closed Rejection Theorem**:
    If ANY optimal-scoring matching overload `fi ∈ decls` violates taint, unit,
    range, or `where` at argument `i`, then `checkOvlArg` MUST reject (`≠ none`). -/
theorem checkOvlArg_rejects_any_best_violation
    (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (fi : FnFacetInfo) (plan : ArgSlotPlan) (sc : Nat)
    (hmem : fi ∈ decls)
    (hmatch : candidateMatch cn labels args fi = some (plan, sc))
    (hbest : bestScore decls cn labels args = some sc)
    (hbad : checkMatchedArg fi plan args i ≠ none) :
    checkOvlArg decls cn labels args i ≠ none := by
  intro hok
  exact hbad ((checkOvlArg_none_iff decls cn labels args i).mp hok fi plan sc hmem hmatch hbest)

/-- Full-call iff characterization for `checkOvlCallAux`. -/
theorem checkOvlCallAux_none_iff (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (k : Nat) :
    checkOvlCallAux decls cn labels args k = none ↔
      ∀ i, i < k →
        (∀ a, args[i]? = some a → !(cn == FN_COMPILE && a.taint == .secret) = true) ∧
        (args[i]?.isSome = true → checkOvlArg decls cn labels args i = none) := by
  induction k with
  | zero =>
    simp [checkOvlCallAux]
  | succ n ih =>
    simp only [checkOvlCallAux]
    cases hprev : checkOvlCallAux decls cn labels args n with
    | some e =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have hok : checkOvlCallAux decls cn labels args n = none :=
        ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      rw [hprev] at hok; cases hok
    | none =>
      have hprev_all := ih.mp hprev
      cases ha : args[n]? with
      | none =>
        simp only [true_iff]
        intro i hi
        by_cases hlt : i < n
        · exact hprev_all i hlt
        · have heq : i = n := by omega
          subst heq
          simp [ha]
      | some a =>
        by_cases hcs : (cn == FN_COMPILE && a.taint == .secret) = true
        · simp only [hcs, ↓reduceIte, reduceCtorEq, false_iff]
          intro hall
          have h1 := (hall n (Nat.lt_succ_self n)).1 a ha
          rw [hcs] at h1; cases h1
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hok i hi
            by_cases hlt : i < n
            · exact hprev_all i hlt
            · have heq : i = n := by omega
              subst heq
              refine ⟨?_, ?_⟩
              · intro a' ha'
                rw [ha] at ha'
                injection ha' with hEq; subst hEq
                cases hcs' : (cn == FN_COMPILE && a.taint == .secret)
                · rfl
                · exact absurd hcs' hcs
              · intro _; exact hok
          · intro hall
            exact (hall n (Nat.lt_succ_self n)).2 (by simp [ha])

/-- **Main Full-Call Soundness Theorem (`checkOvlCall`)**:
    If `checkOvlCall decls cn labels args = none`, then:
    1. No `#secret` argument is passed to `compile`.
    2. For EVERY optimal-scoring matching overload `fi ∈ decls`, and EVERY
       argument `i < args.length` bound to parameter slot `pi = plan.argToSlot[i]`,
       ALL FOUR facet checks pass:
       - Taint (`taintParamOk`),
       - Physical units (`unitParamOk`),
       - Integer range (`IntRange.subrange`), and
       - `where` refinement (`hasWhere = false`). -/
theorem checkOvlCall_sound_all_facets
    (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact)
    (hok : checkOvlCall decls cn labels args = none)
    (fi : FnFacetInfo) (plan : ArgSlotPlan) (sc : Nat)
    (hmem : fi ∈ decls)
    (hmatch : candidateMatch cn labels args fi = some (plan, sc))
    (hbest : bestScore decls cn labels args = some sc)
    (i : Nat) (pi : Nat) (arg : ArgFact) (pm : ParamSpec)
    (hslot : plan.argToSlot[i]? = some pi)
    (harg : args[i]? = some arg)
    (hpm : fi.params[pi]? = some pm) :
    taintParamOk fi.isSanitizer arg.taint pm.facetMeta.taint = true ∧
    unitParamOk arg.unit pm.facetMeta.unit = true ∧
    (∀ pr, pm.facetMeta.range = some pr → ∃ ar, arg.range = some ar ∧ ar.subrange pr = true) ∧
    pm.facetMeta.hasWhere = false := by
  have hi_lt : i < args.length :=
    match Nat.lt_or_ge i args.length with
    | Or.inl hlt => hlt
    | Or.inr hge => by
      have hnone : args[i]? = none := List.getElem?_eq_none hge
      rw [hnone] at harg; cases harg
  have hcall := (checkOvlCallAux_none_iff decls cn labels args args.length).mp hok i hi_lt
  have harg_ok : checkOvlArg decls cn labels args i = none := hcall.2 (by simp [harg])
  have hchk := (checkOvlArg_none_iff decls cn labels args i).mp harg_ok fi plan sc hmem hmatch hbest
  simp only [checkMatchedArg, hslot, harg, hpm] at hchk
  exact (checkParamFacet_none_iff fi.isSanitizer pm.facetMeta arg).mp hchk

/-! ## 11. Declaration-Order Independence (Permutation Invariance) -/

/-- Set-level equivalence of two declaration lists (generalizing permutations,
    reversals, adjacent swaps, and duplicate declarations). -/
def SameElems {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs ↔ x ∈ ys

theorem sameElems_refl {α : Type} (xs : List α) : SameElems xs xs :=
  fun _ => Iff.rfl

theorem sameElems_symm {α : Type} {xs ys : List α} (h : SameElems xs ys) :
    SameElems ys xs :=
  fun x => (h x).symm

theorem sameElems_reverse {α : Type} (xs : List α) : SameElems xs xs.reverse :=
  fun _ => List.mem_reverse.symm

theorem sameElems_swap {α : Type} (a b : α) (rest : List α) :
    SameElems (a :: b :: rest) (b :: a :: rest) := by
  intro x
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

/-- `bestScore` is invariant under arbitrary declaration reordering! -/
theorem bestScore_eq_of_sameElems (decls1 decls2 : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact)
    (hsame : SameElems decls1 decls2) :
    bestScore decls1 cn labels args = bestScore decls2 cn labels args := by
  cases h1 : bestScore decls1 cn labels args with
  | none =>
    symm
    rw [bestScore_none_iff]
    intro fi hmem2
    exact (bestScore_none_iff decls1 cn labels args).mp h1 fi ((hsame fi).mpr hmem2)
  | some b1 =>
    rcases bestScore_witness decls1 cn labels args b1 h1 with ⟨fi1, plan1, hmem1, hmat1⟩
    have ⟨b2, h2, hle12⟩ := bestScore_ge_mem decls2 cn labels args fi1 plan1 b1
      ((hsame fi1).mp hmem1) hmat1
    rcases bestScore_witness decls2 cn labels args b2 h2 with ⟨fi2, plan2, hmem2, hmat2⟩
    have ⟨b1', h1', hle21⟩ := bestScore_ge_mem decls1 cn labels args fi2 plan2 b2
      ((hsame fi2).mpr hmem2) hmat2
    rw [h1] at h1'
    injection h1' with hEq1; subst hEq1
    have hEq : b1 = b2 := Nat.le_antisymm hle12 hle21
    rw [h2, hEq]

/-- **S42 Declaration-Order Independence Theorem (`checkOvlArg`)**:
    Per-argument overload facet acceptance is completely invariant under
    arbitrary reordering of top-level overload declarations! -/
theorem checkOvlArg_ok_iff_of_sameElems (decls1 decls2 : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (hsame : SameElems decls1 decls2) :
    checkOvlArg decls1 cn labels args i = none ↔
      checkOvlArg decls2 cn labels args i = none := by
  have hb := bestScore_eq_of_sameElems decls1 decls2 cn labels args hsame
  rw [checkOvlArg_none_iff, checkOvlArg_none_iff, hb]
  constructor
  · intro h fi plan sc hmem2 hmat hsc
    exact h fi plan sc ((hsame fi).mpr hmem2) hmat hsc
  · intro h fi plan sc hmem1 hmat hsc
    exact h fi plan sc ((hsame fi).mp hmem1) hmat hsc

/-- **S42 Declaration-Order Independence Theorem (`checkOvlCall`)**:
    Full call-site overload facet acceptance is completely invariant under
    arbitrary reordering of top-level overload declarations! -/
theorem checkOvlCall_ok_iff_of_sameElems (decls1 decls2 : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact)
    (hsame : SameElems decls1 decls2) :
    checkOvlCall decls1 cn labels args = none ↔
      checkOvlCall decls2 cn labels args = none := by
  unfold checkOvlCall
  rw [checkOvlCallAux_none_iff, checkOvlCallAux_none_iff]
  constructor
  · intro h i hi
    have ⟨hc, ha⟩ := h i hi
    exact ⟨hc, fun hsome => (checkOvlArg_ok_iff_of_sameElems decls1 decls2 cn labels args i hsame).mp (ha hsome)⟩
  · intro h i hi
    have ⟨hc, ha⟩ := h i hi
    exact ⟨hc, fun hsome => (checkOvlArg_ok_iff_of_sameElems decls1 decls2 cn labels args i hsame).mpr (ha hsome)⟩

theorem checkOvlCall_ok_iff_reverse (decls : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) :
    checkOvlCall decls cn labels args = none ↔
      checkOvlCall decls.reverse cn labels args = none :=
  checkOvlCall_ok_iff_of_sameElems decls decls.reverse cn labels args (sameElems_reverse decls)

theorem checkOvlCall_ok_iff_swap (a b : FnFacetInfo) (rest : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) :
    checkOvlCall (a :: b :: rest) cn labels args = none ↔
      checkOvlCall (b :: a :: rest) cn labels args = none :=
  checkOvlCall_ok_iff_of_sameElems (a :: b :: rest) (b :: a :: rest) cn labels args
    (sameElems_swap a b rest)

/-! ## 12. Precision & Non-Interference Theorems (No False Positives from Unmatched Overloads) -/

/-- Adding an overload that does not match `(cn, labels, args)` (e.g., different
    name, different arity, missing required param, or mismatched type kind)
    never changes `bestScore` or causes a false rejection! -/
theorem bestScore_cons_nonmatching (fi : FnFacetInfo) (decls : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact)
    (hno : candidateMatch cn labels args fi = none) :
    bestScore (fi :: decls) cn labels args = bestScore decls cn labels args := by
  simp [bestScore, hno]

theorem checkOvlArg_cons_nonmatching (fi : FnFacetInfo) (decls : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (hno : candidateMatch cn labels args fi = none) :
    checkOvlArg (fi :: decls) cn labels args i = checkOvlArg decls cn labels args i := by
  simp [checkOvlArg, checkOvlArgState, stepOvlArg, hno]

theorem checkOvlCall_cons_nonmatching (fi : FnFacetInfo) (decls : List FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact)
    (hno : candidateMatch cn labels args fi = none) :
    checkOvlCall (fi :: decls) cn labels args = checkOvlCall decls cn labels args := by
  unfold checkOvlCall
  suffices ∀ k, checkOvlCallAux (fi :: decls) cn labels args k =
      checkOvlCallAux decls cn labels args k from this args.length
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [checkOvlCallAux, ih, checkOvlArg_cons_nonmatching fi decls cn labels args n hno]

/-- Corollary (Arity Non-Interference): an overload with strictly fewer
    parameters than `labels.length` is always non-matching and never interferes
    with checking a higher-arity overload. -/
theorem candidateMatch_none_of_arity_lt (fi : FnFacetInfo)
    (cn : FnName) (labels : List CallArgLabel) (args : List ArgFact)
    (hlt : fi.params.length < labels.length) :
    candidateMatch cn labels args fi = none := by
  unfold candidateMatch
  cases hnm : (fi.name != cn)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hp : planCallArgSlots fi.params labels with
    | error _ => rfl
    | ok plan =>
      have hle := planCallArgSlots_arity_le fi.params labels plan hp
      omega
  · simp

/-- Precision under Specificity: if overload `fiSpec` matches with strictly
    higher type-kind score than `fiGen`, then in `[fiSpec, fiGen]` (and in
    `[fiGen, fiSpec]`), `checkOvlArg` evaluates exclusively against `fiSpec`! -/
theorem checkOvlArg_higher_score_dominates
    (fiSpec fiGen : FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat)
    (planS planG : ArgSlotPlan) (scS scG : Nat)
    (hmS : candidateMatch cn labels args fiSpec = some (planS, scS))
    (hmG : candidateMatch cn labels args fiGen = some (planG, scG))
    (hgt : scG < scS) :
    checkOvlArg [fiSpec, fiGen] cn labels args i = none ↔
      checkMatchedArg fiSpec planS args i = none := by
  have hb : bestScore [fiSpec, fiGen] cn labels args = some scS := by
    simp only [bestScore, List.foldl_cons, List.foldl_nil, hmS, hmG]
    have hnot : ¬(scG > scS) := by omega
    simp [hnot]
  rw [checkOvlArg_none_iff, hb]
  constructor
  · intro hall
    exact hall fiSpec planS scS (List.mem_cons_self ..) hmS rfl
  · intro hok fi plan sc hmem hmat hsc
    injection hsc with hEqS; subst hEqS
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [hmS] at hmat
      injection hmat with hEq
      injection hEq with hP _
      subst hP
      exact hok
    · rcases List.mem_cons.mp htail with rfl | hnil
      · rw [hmG] at hmat
        injection hmat with hEq
        injection hEq with _ hS
        omega
      · cases hnil

/-! ## 13. Overload-Scoped Body Environment Restoration (`ovlEnv` & `fixOvlCtx`) -/

/-- Parameter metadata environment inside a function body (`EnvMap`). -/
abbrev EnvMap := List (ParamName × StaticTypeMeta)

/-- Bind every parameter of `fi` into `baseEnv`, mirroring former helper ovl_env (refactored/removed from `zed/selfhost/stage1_driver/static_ext_calls.zed`). -/
def ovlEnv (baseEnv : EnvMap) (fi : FnFacetInfo) : EnvMap :=
  fi.params.foldl (fun env p => assocSet env p.name p.facetMeta) baseEnv

/-- Restore the enclosing overload's parameter environment by looking up
    `bodyId` in the S42 `OverloadTable` (`@ovl_b:<bid>`), mirroring
    `fix_ovl_ctx` and `check_fn_ret_facets` (`static_ext_calls.zed:246-263, 432-438`). -/
def fixOvlCtx (tbl : OverloadTable) (baseEnv : EnvMap) (bid : BodyId) : EnvMap :=
  match assocLookup tbl.byBody bid with
  | none => baseEnv
  | some fi => ovlEnv baseEnv fi

theorem foldl_ovlEnv_preserves_other (rest : List ParamSpec) (env : EnvMap)
    (pn : ParamName) (hfresh : ∀ p, p ∈ rest → p.name ≠ pn) :
    assocLookup (rest.foldl (fun e p => assocSet e p.name p.facetMeta) env) pn =
      assocLookup env pn := by
  induction rest generalizing env with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (assocSet env hd.name hd.facetMeta) (fun p hp => hfresh p (List.mem_cons_of_mem hd hp))]
    exact assocLookup_set_other env hd.name pn hd.facetMeta (hfresh hd (List.mem_cons_self ..))

/-- `ovlEnv` binds every formal parameter `p ∈ fi.params` (when parameter names
    are unique) to its exact `StaticTypeMeta` from `fi`. -/
theorem ovlEnv_binds_exact_param_meta (baseEnv : EnvMap) (fi : FnFacetInfo)
    (huniq : (fi.params.map ParamSpec.name).Nodup)
    (p : ParamSpec) (hmem : p ∈ fi.params) :
    assocLookup (ovlEnv baseEnv fi) p.name = some p.facetMeta := by
  unfold ovlEnv
  generalize fi.params = ps at huniq hmem ⊢
  induction ps generalizing baseEnv with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at huniq
    rcases huniq with ⟨hnot, htl⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · have hfresh : ∀ q, q ∈ tl → q.name ≠ p.name := by
        intro q hq heq
        exact hnot (heq ▸ List.mem_map_of_mem hq)
      rw [foldl_ovlEnv_preserves_other tl (assocSet baseEnv p.name p.facetMeta) p.name hfresh]
      exact assocLookup_set_same baseEnv p.name p.facetMeta
    · exact ih (assocSet baseEnv hd.name hd.facetMeta) htl hmem_tl

/-- **Overload Body Context Soundness Theorem**:
    Given distinct `bodyId`s across `decls`, `fixOvlCtx` on `buildOverloadTable decls`
    restores the EXACT parameter metadata (taint, unit, range) of overload `fi`
    inside `fi.bodyId` — regardless of how many other overloads share `fi.name`
    or what order they were declared in! -/
theorem fixOvlCtx_restores_exact_overload_param
    (decls : List FnFacetInfo) (baseEnv : EnvMap) (fi : FnFacetInfo) (p : ParamSpec)
    (huniqBody : (decls.map FnFacetInfo.bodyId).Nodup)
    (hmem : fi ∈ decls)
    (huniqParams : (fi.params.map ParamSpec.name).Nodup)
    (hp : p ∈ fi.params) :
    assocLookup (fixOvlCtx (buildOverloadTable decls) baseEnv fi.bodyId) p.name = some p.facetMeta := by
  unfold fixOvlCtx
  rw [buildOverloadTable_preserves_all_bodies decls huniqBody fi hmem]
  exact ovlEnv_binds_exact_param_meta baseEnv fi huniqParams p hp

/-- Overload-aware return facet check mirroring `check_fn_ret_facets`
    (`static_ext_calls.zed:420-468`), looking up the true overload `fi` via
    `tbl.byBody` (`@ovl_b:<bid>`). -/
def checkOverloadRet (tbl : OverloadTable) (bid : BodyId) (retFact : ArgFact) :
    Option FacetErr :=
  match assocLookup tbl.byBody bid with
  | none => none
  | some fi => checkParamFacet fi.isSanitizer fi.retMeta retFact

theorem checkOverloadRet_sound
    (decls : List FnFacetInfo) (fi : FnFacetInfo) (retFact : ArgFact)
    (huniqBody : (decls.map FnFacetInfo.bodyId).Nodup)
    (hmem : fi ∈ decls)
    (hok : checkOverloadRet (buildOverloadTable decls) fi.bodyId retFact = none) :
    taintParamOk fi.isSanitizer retFact.taint fi.retMeta.taint = true ∧
    unitParamOk retFact.unit fi.retMeta.unit = true ∧
    (∀ pr, fi.retMeta.range = some pr → ∃ ar, retFact.range = some ar ∧ ar.subrange pr = true) ∧
    fi.retMeta.hasWhere = false := by
  unfold checkOverloadRet at hok
  rw [buildOverloadTable_preserves_all_bodies decls huniqBody fi hmem] at hok
  exact (checkParamFacet_none_iff fi.isSanitizer fi.retMeta retFact).mp hok

/-! ## 14. End-to-End Runtime Safety Bridge -/

/-- A runtime integer value `v` is sound with respect to an `ArgFact` if it
    lies inside `arg.range` whenever `arg.range` is bounded. -/
def RuntimeIntSound (arg : ArgFact) (v : Int) : Prop :=
  ∀ ar, arg.range = some ar → ar.contains v = true

/-- **End-to-End Runtime Safety Theorem for S42 Multi-Overload Calls**:
    Suppose `checkOvlCall decls cn labels args = none`, and at runtime dispatch
    selects ANY optimal-scoring matching overload `fi ∈ decls` with slot plan
    `plan`. Then for every argument `i` bound to formal parameter `pi` (`pm`):
    1. (No Secret Leak) If `fi` is not a sanitizer and `args[i]` is `#secret`,
       then `pm` explicitly expects `#secret` or generic `taint`.
    2. (No Unit Confusion) If `args[i]` carries unit `d1` and `pm` expects unit
       `d2`, then `d1 = d2`.
    3. (No `#divByZero`) If `pm` declares a zero-excluding integer range `pr`
       and runtime value `v` respects `args[i].range`, then `checkedDiv num v ≠ .divByZeroTrap`! -/
theorem s42_end_to_end_runtime_safety
    (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact)
    (hok : checkOvlCall decls cn labels args = none)
    (fi : FnFacetInfo) (plan : ArgSlotPlan) (sc : Nat)
    (hmem : fi ∈ decls)
    (hmatch : candidateMatch cn labels args fi = some (plan, sc))
    (hbest : bestScore decls cn labels args = some sc)
    (i pi : Nat) (arg : ArgFact) (pm : ParamSpec)
    (hslot : plan.argToSlot[i]? = some pi)
    (harg : args[i]? = some arg)
    (hpm : fi.params[pi]? = some pm) :
    (fi.isSanitizer = false → arg.taint = .secret →
      pm.facetMeta.taint = .secret ∨ pm.facetMeta.taint = .genericTaint) ∧
    (∀ d1 s1 d2 s2, arg.unit = .unit d1 s1 → pm.facetMeta.unit = .unit d2 s2 → d1 = d2) ∧
    (∀ pr num v, pm.facetMeta.range = some pr → pr.excludesZero = true →
      RuntimeIntSound arg v → checkedDiv num v ≠ .divByZeroTrap) := by
  have ⟨ht, hu, hr, _⟩ :=
    checkOvlCall_sound_all_facets decls cn labels args hok fi plan sc hmem hmatch hbest
      i pi arg pm hslot harg hpm
  refine ⟨?_, ?_, ?_⟩
  · intro hns hsec
    rw [hns, hsec] at ht
    exact taintParamOk_secret_no_leak pm.facetMeta.taint ht
  · intro d1 s1 d2 s2 hau hpu
    rw [hau, hpu] at hu
    exact unitParamOk_sound d1 d2 s1 s2 hu
  · intro pr num v hpr hex hrt
    rcases hr pr hpr with ⟨ar, har, hsub⟩
    have hv_ar : ar.contains v = true := hrt ar har
    have hv_pr : pr.contains v = true := IntRange.subrange_sound ar pr v hsub hv_ar
    exact checkedDiv_safe_of_ne_zero num v (IntRange.excludesZero_sound pr v hex hv_pr)

/-! ## 15. Buggy / Unsound Reference Models (Pre-S42 & Naive Variants) -/

/-- Buggy Variant 1 (Pre-S42 Flat Map — Last-Wins Overwrite):
    Stores only ONE `FnFacetInfo` per function name; later declarations with
    the same name overwrite earlier ones. Mirrors the pre-S42 `Map(Str, FnFacetInfo)`
    bug in `static_check.zed`. -/
def buildFlatLastWins (decls : List FnFacetInfo) : List (FnName × FnFacetInfo) :=
  decls.foldl (fun m fi => assocSet m fi.name fi) []

/-- Buggy Variant 2 (Flat Map — First-Wins Shadowing):
    Keeps only the first declaration for each function name and drops later
    overloads. -/
def buildFlatFirstWins (decls : List FnFacetInfo) : List (FnName × FnFacetInfo) :=
  decls.foldl (fun m fi =>
    match assocLookup m fi.name with
    | none => assocSet m fi.name fi
    | some _ => m) []

/-- Check a call against a single flat-map `FnFacetInfo` entry (pre-S42 behavior):
    silently skips out-of-bounds parameter indices (`if pi < 0 || pi >= len then #ok`)
    and skips when `planCallArgSlots` fails on the overwritten overload! -/
def checkFlatEntry (fi : FnFacetInfo) (labels : List CallArgLabel) (args : List ArgFact) :
    Option FacetErr :=
  match planCallArgSlots fi.params labels with
  | .error _ => none -- Bug: arity/label mismatch on the overwritten entry skips all checks!
  | .ok plan =>
    let rec go (idx : Nat) : Option FacetErr :=
      match idx with
      | 0 => none
      | n + 1 =>
        match go n with
        | some e => some e
        | none => checkMatchedArg fi plan args n
    go args.length

def checkFlatLastWins (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) : Option FacetErr :=
  match assocLookup (buildFlatLastWins decls) cn with
  | none => none
  | some fi => checkFlatEntry fi labels args

def checkFlatFirstWins (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) : Option FacetErr :=
  match assocLookup (buildFlatFirstWins decls) cn with
  | none => none
  | some fi => checkFlatEntry fi labels args

/-- Buggy Variant 3 (First-Match-Only Overload Checker):
    Stops at the first matching overload in declaration order instead of
    checking all optimal-scoring overloads. -/
def checkOvlArgFirstMatchBuggy (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) : Option FacetErr :=
  match decls with
  | [] => none
  | fi :: rest =>
    match candidateMatch cn labels args fi with
    | none => checkOvlArgFirstMatchBuggy rest cn labels args i
    | some (plan, _) => checkMatchedArg fi plan args i

/-- Buggy Variant 4 (Existential Overload Checker):
    Accepts an argument if ANY matching overload passes, rather than requiring
    ALL tied optimal-scoring overloads to pass fail-closed. -/
def checkOvlArgExistentialBuggy (decls : List FnFacetInfo) (cn : FnName)
    (labels : List CallArgLabel) (args : List ArgFact) (i : Nat) : Bool :=
  decls.any (fun fi =>
    match candidateMatch cn labels args fi with
    | none => false
    | some (plan, _) => (checkMatchedArg fi plan args i).isNone)

/-- Buggy Variant 5 (Positional-Only Checker Ignoring Named-Arg Reordering):
    Checks argument `i` directly against `fi.params[i]` without running
    `planCallArgSlots`. -/
def checkPositionalOnlyBuggy (fi : FnFacetInfo) (args : List ArgFact) : Option FacetErr :=
  let rec go (idx : Nat) : Option FacetErr :=
    match idx with
    | 0 => none
    | n + 1 =>
      match go n with
      | some e => some e
      | none =>
        match fi.params[n]?, args[n]? with
        | some pm, some arg => checkParamFacet fi.isSanitizer pm.facetMeta arg
        | _, _ => none
  go args.length

/-- Buggy Variant 6 (Return-Range Overwrite Instead of `set_ovl_ar` Join):
    Replaces `@ovl_ar:<name>/<n>` with the latest overload's `retMeta` instead
    of widening with `joinRetMeta`. -/
def setOvlArOverwriteBuggy (tbl : List ((FnName × Nat) × StaticTypeMeta))
    (key : FnName × Nat) (rm : StaticTypeMeta) : List ((FnName × Nat) × StaticTypeMeta) :=
  assocSet tbl key rm

/-- Buggy Variant 7 (Flat Body Environment Lookup by Name Instead of `bodyId`):
    Inside an overload body, looks up `fi` by `fnName` in the flat last-wins
    map instead of `@ovl_b:<bid>`. -/
def fixOvlCtxBuggyFlat (decls : List FnFacetInfo) (baseEnv : EnvMap) (cn : FnName) : EnvMap :=
  match assocLookup (buildFlatLastWins decls) cn with
  | none => baseEnv
  | some fi => ovlEnv baseEnv fi

/-! ## 16. Executable Counterexample Refutation Theorems -/

section Counterexamples

-- Concrete identifiers for readable counterexamples
private def FN_F : FnName := 10
private def FN_G : FnName := 11
private def FN_G2 : FnName := 12
private def FN_H : FnName := 13
private def FN_K : FnName := 14

private def P_X : ParamName := 100
private def P_Y : ParamName := 101
private def P_D : ParamName := 102
private def P_T : ParamName := 103

private def range0to5 : IntRange := IntRange.closed 0 5
private def range0to10 : IntRange := IntRange.closed 0 10
private def range1to10 : IntRange := IntRange.closed 1 10

private def metaRange0to5 : StaticTypeMeta := { range := some range0to5 }
private def metaRange0to10 : StaticTypeMeta := { range := some range0to10 }
private def metaRange1to10 : StaticTypeMeta := { range := some range1to10 }
private def metaSecret : StaticTypeMeta := { taint := .secret }
private def metaMeters : StaticTypeMeta := { unit := UNIT_METER }
private def metaSeconds : StaticTypeMeta := { unit := UNIT_SECOND }

private def argInt (v : Int) : ArgFact :=
  { range := some (IntRange.singleton v), tyKind := .tInt }

private def argSecretInt : ArgFact :=
  { taint := .secret, tyKind := .tInt }

private def argCleanInt : ArgFact :=
  { taint := .clean, tyKind := .tInt }

private def argMeters : ArgFact :=
  { unit := UNIT_METER, tyKind := .tF64 }

private def argSeconds : ArgFact :=
  { unit := UNIT_SECOND, tyKind := .tF64 }

/-- **Counterexample 1 (S42 Part 1 — Range Bypass on 1-Arg Overload via Flat Last-Wins Overwrite)**:
    Directly mirrors `test_s42_overloaded_ranges` in
    `audit_claude_s42_s27_lam_s51_in_rtg_tests.zed:145-150`:
      `f(x: int[0..=5]) -> int[0..=5] = x;`
      `f(x: int[0..=5], y: int[0..=5]) -> int[0..=10] = x + y;`
    Calling `f(99)`:
    - Pre-S42 `checkFlatLastWins` sees only the 2-arg overload, fails arity
      matching, and silently returns `none` (unsoundly accepting `99 ∉ [0..=5]`)!
    - S42 `checkOvlCall` rejects `f(99)` with `some .rangeViolation` in BOTH
      declaration orders `[f1, f2]` and `[f2, f1]`, while accepting valid `f(3)`. -/
theorem counterexample_s42_range_bypass_flat_last_wins :
    let f1 : FnFacetInfo :=
      { declId := 1, bodyId := 101, name := FN_F
        params := [{ name := P_X, tyKind := .tInt, facetMeta := metaRange0to5 }]
        retMeta := metaRange0to5 }
    let f2 : FnFacetInfo :=
      { declId := 2, bodyId := 102, name := FN_F
        params := [ { name := P_X, tyKind := .tInt, facetMeta := metaRange0to5 }
                  , { name := P_Y, tyKind := .tInt, facetMeta := metaRange0to5 } ]
        retMeta := metaRange0to10 }
    checkFlatLastWins [f1, f2] FN_F [.pos] [argInt 99] = none ∧
    checkOvlCall [f1, f2] FN_F [.pos] [argInt 99] = some .rangeViolation ∧
    checkOvlCall [f2, f1] FN_F [.pos] [argInt 99] = some .rangeViolation ∧
    checkOvlCall [f1, f2] FN_F [.pos] [argInt 3] = none ∧
    checkOvlCall [f2, f1] FN_F [.pos] [argInt 3] = none := by
  decide

/-- **Counterexample 2 (S42 Part 1 — Range Bypass on 2-Arg Overload via Flat First-Wins Shadowing)**:
    With the same `[f1, f2]`, calling `f(2, 99)`:
    - `checkFlatFirstWins` sees only the 1-arg overload and silently accepts `f(2, 99)`!
    - S42 `checkOvlCall` rejects `f(2, 99)` and `f(99, 2)` with `some .rangeViolation`
      in BOTH declaration orders, while accepting `f(2, 5)`. -/
theorem counterexample_s42_range_bypass_flat_first_wins :
    let f1 : FnFacetInfo :=
      { declId := 1, bodyId := 101, name := FN_F
        params := [{ name := P_X, tyKind := .tInt, facetMeta := metaRange0to5 }]
        retMeta := metaRange0to5 }
    let f2 : FnFacetInfo :=
      { declId := 2, bodyId := 102, name := FN_F
        params := [ { name := P_X, tyKind := .tInt, facetMeta := metaRange0to5 }
                  , { name := P_Y, tyKind := .tInt, facetMeta := metaRange0to5 } ]
        retMeta := metaRange0to10 }
    checkFlatFirstWins [f1, f2] FN_F [.pos, .pos] [argInt 2, argInt 99] = none ∧
    checkOvlCall [f1, f2] FN_F [.pos, .pos] [argInt 2, argInt 99] = some .rangeViolation ∧
    checkOvlCall [f2, f1] FN_F [.pos, .pos] [argInt 2, argInt 99] = some .rangeViolation ∧
    checkOvlCall [f1, f2] FN_F [.pos, .pos] [argInt 99, argInt 2] = some .rangeViolation ∧
    checkOvlCall [f1, f2] FN_F [.pos, .pos] [argInt 2, argInt 5] = none := by
  decide

/-- **Counterexample 3 (S42 Part 2 — Secret Taint Leakage Across Overloads)**:
    Directly mirrors `test_s42_overloaded_taint` in
    `audit_claude_s42_s27_lam_s51_in_rtg_tests.zed:177-197`:
      `g(x: int) -> int = x;`
      `g(x: int, y: int) -> int = x + y;`
      `g2(x: int with taint(#secret)) -> int with taint(#secret) = x;`
      `g2(x: int, y: int) -> int = x + y;`
    - Pre-S42 `checkFlatLastWins` silently allows `g(secret)`!
    - Pre-S42 `checkFlatFirstWins` silently allows `g2(secret, 1)`!
    - S42 `checkOvlCall` rejects `g(secret)`, `g(1, secret)`, and `g2(secret, 1)`
      with `some .taintViolation` in BOTH declaration orders, while accepting
      `g2(secret)` (which matches the `#secret`-accepting 1-arg overload!). -/
theorem counterexample_s42_secret_taint_leak_overloads :
    let g1 : FnFacetInfo :=
      { declId := 3, bodyId := 103, name := FN_G
        params := [{ name := P_X, tyKind := .tInt }] }
    let g2 : FnFacetInfo :=
      { declId := 4, bodyId := 104, name := FN_G
        params := [{ name := P_X, tyKind := .tInt }, { name := P_Y, tyKind := .tInt }] }
    let m1 : FnFacetInfo :=
      { declId := 5, bodyId := 105, name := FN_G2
        params := [{ name := P_X, tyKind := .tInt, facetMeta := metaSecret }]
        retMeta := metaSecret }
    let m2 : FnFacetInfo :=
      { declId := 6, bodyId := 106, name := FN_G2
        params := [{ name := P_X, tyKind := .tInt }, { name := P_Y, tyKind := .tInt }] }
    checkFlatLastWins [g1, g2] FN_G [.pos] [argSecretInt] = none ∧
    checkOvlCall [g1, g2] FN_G [.pos] [argSecretInt] = some .taintViolation ∧
    checkOvlCall [g2, g1] FN_G [.pos] [argSecretInt] = some .taintViolation ∧
    checkOvlCall [g1, g2] FN_G [.pos, .pos] [argCleanInt, argSecretInt] = some .taintViolation ∧
    checkFlatFirstWins [m1, m2] FN_G2 [.pos, .pos] [argSecretInt, argCleanInt] = none ∧
    checkOvlCall [m1, m2] FN_G2 [.pos] [argSecretInt] = none ∧
    checkOvlCall [m1, m2] FN_G2 [.pos, .pos] [argSecretInt, argCleanInt] = some .taintViolation ∧
    checkOvlCall [m2, m1] FN_G2 [.pos, .pos] [argSecretInt, argCleanInt] = some .taintViolation := by
  decide

/-- **Counterexample 4 (S42 Part 3 — Physical Unit Mismatch Across Overloads)**:
    Directly mirrors `test_s42_overloaded_units` in
    `audit_claude_s42_s27_lam_s51_in_rtg_tests.zed:217-235`:
      `h(x: f64 with units("m")) -> f64 with units("m") = x;`
      `h(x: f64 with units("m"), y: f64 with units("s")) -> f64 with units("m") = x;`
    - Pre-S42 `checkFlatLastWins` silently accepts `h(t_sec)` (seconds passed to meters)!
    - Pre-S42 `checkFlatFirstWins` silently accepts `h(d_m, d_m)` (meters passed to seconds)!
    - S42 `checkOvlCall` rejects `h(t_sec)`, `h(t_sec, t_sec)`, and `h(d_m, d_m)`
      with `some .unitMismatch` in BOTH declaration orders, while accepting
      valid `h(d_m)` and `h(d_m, t_sec)`. -/
theorem counterexample_s42_physical_units_overloads :
    let h1 : FnFacetInfo :=
      { declId := 7, bodyId := 107, name := FN_H
        params := [{ name := P_X, tyKind := .tF64, facetMeta := metaMeters }]
        retMeta := metaMeters }
    let h2 : FnFacetInfo :=
      { declId := 8, bodyId := 108, name := FN_H
        params := [ { name := P_X, tyKind := .tF64, facetMeta := metaMeters }
                  , { name := P_Y, tyKind := .tF64, facetMeta := metaSeconds } ]
        retMeta := metaMeters }
    checkFlatLastWins [h1, h2] FN_H [.pos] [argSeconds] = none ∧
    checkFlatFirstWins [h1, h2] FN_H [.pos, .pos] [argMeters, argMeters] = none ∧
    checkOvlCall [h1, h2] FN_H [.pos] [argSeconds] = some .unitMismatch ∧
    checkOvlCall [h2, h1] FN_H [.pos] [argSeconds] = some .unitMismatch ∧
    checkOvlCall [h1, h2] FN_H [.pos, .pos] [argSeconds, argSeconds] = some .unitMismatch ∧
    checkOvlCall [h1, h2] FN_H [.pos, .pos] [argMeters, argMeters] = some .unitMismatch ∧
    checkOvlCall [h2, h1] FN_H [.pos, .pos] [argMeters, argMeters] = some .unitMismatch ∧
    checkOvlCall [h1, h2] FN_H [.pos] [argMeters] = none ∧
    checkOvlCall [h1, h2] FN_H [.pos, .pos] [argMeters, argSeconds] = none := by
  decide

/-- **Counterexample 5 (Order-Dependent Buggy First-Match & Existential Checks vs S42 Fail-Closed Conjunction)**:
    Two tied-score overloads with identical arity and type (`int`), where
    `fPerm` accepts any `int` while `fStrict` requires `int[1..=10]` (to guard
    `100 div x`). Calling `f(0)`:
    - Under `[fPerm, fStrict]`, BOTH `checkOvlArgFirstMatchBuggy` and
      `checkOvlArgExistentialBuggy` accept `0`, allowing `#divByZero`!
    - S42 `checkOvlCall` rejects `f(0)` with `some .rangeViolation` under BOTH
      `[fPerm, fStrict]` AND `[fStrict, fPerm]`! -/
theorem counterexample_s42_tied_overloads_order_independence :
    let fPerm : FnFacetInfo :=
      { declId := 9, bodyId := 109, name := FN_F
        params := [{ name := P_X, tyKind := .tInt }] }
    let fStrict : FnFacetInfo :=
      { declId := 10, bodyId := 110, name := FN_F
        params := [{ name := P_X, tyKind := .tInt, facetMeta := metaRange1to10 }] }
    checkOvlArgFirstMatchBuggy [fPerm, fStrict] FN_F [.pos] [argInt 0] 0 = none ∧
    checkOvlArgExistentialBuggy [fPerm, fStrict] FN_F [.pos] [argInt 0] 0 = true ∧
    checkOvlCall [fPerm, fStrict] FN_F [.pos] [argInt 0] = some .rangeViolation ∧
    checkOvlCall [fStrict, fPerm] FN_F [.pos] [argInt 0] = some .rangeViolation ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  decide

/-- **Counterexample 6 (Named-Argument Reordering Bypass on Positional-Only Checker)**:
    For `k(d: f64 with units("m"), t: f64 with units("s"))` called as
    `k(t: d_m, d: t_s)` (swapped named arguments with wrong units):
    - `checkPositionalOnlyBuggy` compares arg 0 (`d_m`) to slot 0 (`m`) and
      arg 1 (`t_s`) to slot 1 (`s`), falsely returning `none`!
    - S42 `checkOvlCall` plans slots `[1, 0]` via `planCallArgSlots` and
      rejects with `some .unitMismatch`! -/
theorem counterexample_s42_named_arg_reordering :
    let kFn : FnFacetInfo :=
      { declId := 11, bodyId := 111, name := FN_K
        params := [ { name := P_D, tyKind := .tF64, facetMeta := metaMeters }
                  , { name := P_T, tyKind := .tF64, facetMeta := metaSeconds } ] }
    checkPositionalOnlyBuggy kFn [argMeters, argSeconds] = none ∧
    checkOvlCall [kFn] FN_K [.named P_T, .named P_D] [argMeters, argSeconds] = some .unitMismatch ∧
    checkOvlCall [kFn] FN_K [.named P_T, .named P_D] [argSeconds, argMeters] = none := by
  decide

/-- **Counterexample 7 (Return-Range Overwrite vs `set_ovl_ar` Sound Join)**:
    Two 1-arg overloads of `f` where overload 1 returns unbounded `int` (which
    can return `0`) and overload 2 returns `int[1..=10]` (excluding zero):
    - `setOvlArOverwriteBuggy` overwrites `@ovl_ar:f/1` with `[1..=10]`,
      falsely claiming every 1-arg call to `f` excludes zero (`100 div f(x)`
      appears safe, trapping at `0`)!
    - S42 `setOvlAr` (via `joinRetMeta`) soundly widens to `range = none`
      (unbounded), rejecting unchecked division! -/
theorem counterexample_s42_ret_range_overwrite_vs_join :
    let key : FnName × Nat := (FN_F, 1)
    let tblBuggy := setOvlArOverwriteBuggy
      (setOvlArOverwriteBuggy [] key StaticTypeMeta.empty) key metaRange1to10
    let tblSound := setOvlAr
      (setOvlAr [] key StaticTypeMeta.empty) key metaRange1to10
    (assocLookup tblBuggy key).bind StaticTypeMeta.range = some range1to10 ∧
    range1to10.excludesZero = true ∧
    (assocLookup tblSound key).bind StaticTypeMeta.range = none ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  decide

/-- **Counterexample 8 (Overload Body Environment Leakage via Flat Map vs `fixOvlCtx`)**:
    For `g2(x: int with taint(#secret))` (bodyId 105) followed by `g2(x: int, y: int)`
    (bodyId 106):
    - `fixOvlCtxBuggyFlat` looks up `g2` by name, gets overload #2 (`x: int`,
      clean!), and loses `#secret` taint inside overload #1's body!
    - S42 `fixOvlCtx` looks up `bodyId = 105` in `buildOverloadTable [m1, m2]`
      and accurately restores `x` with `taint = .secret`! -/
theorem counterexample_s42_body_env_leakage :
    let m1 : FnFacetInfo :=
      { declId := 5, bodyId := 105, name := FN_G2
        params := [{ name := P_X, tyKind := .tInt, facetMeta := metaSecret }]
        retMeta := metaSecret }
    let m2 : FnFacetInfo :=
      { declId := 6, bodyId := 106, name := FN_G2
        params := [{ name := P_X, tyKind := .tInt }, { name := P_Y, tyKind := .tInt }] }
    (assocLookup (fixOvlCtxBuggyFlat [m1, m2] [] FN_G2) P_X).map StaticTypeMeta.taint = some .clean ∧
    (assocLookup (fixOvlCtx (buildOverloadTable [m1, m2]) [] 105) P_X).map StaticTypeMeta.taint = some .secret ∧
    (assocLookup (fixOvlCtx (buildOverloadTable [m1, m2]) [] 106) P_X).map StaticTypeMeta.taint = some .clean := by
  decide

/-- **Counterexample 9 (Type-Disjoint Overloads: Specific Match Dominates Without False Positives)**:
    Two 1-arg overloads of `h`:
      `h(x: int[0..=5])` (int overload)
      `h(x: f64 with units("m"))` (f64 overload)
    Calling `h(3)` (an `int` in `[0..=5]`):
    - `h(f64)` is disqualified by `argKindScore .tF64 .tInt = -1`.
    - `h(int)` matches with score `2` and passes.
    Calling `h(99)` is rejected with `some .rangeViolation`, and calling `h(t_sec)`
    is rejected with `some .unitMismatch` — in BOTH declaration orders! -/
theorem counterexample_s42_type_disjoint_overloads :
    let hInt : FnFacetInfo :=
      { declId := 12, bodyId := 112, name := FN_H
        params := [{ name := P_X, tyKind := .tInt, facetMeta := metaRange0to5 }] }
    let hF64 : FnFacetInfo :=
      { declId := 13, bodyId := 113, name := FN_H
        params := [{ name := P_X, tyKind := .tF64, facetMeta := metaMeters }] }
    checkOvlCall [hInt, hF64] FN_H [.pos] [argInt 3] = none ∧
    checkOvlCall [hF64, hInt] FN_H [.pos] [argInt 3] = none ∧
    checkOvlCall [hInt, hF64] FN_H [.pos] [argInt 99] = some .rangeViolation ∧
    checkOvlCall [hF64, hInt] FN_H [.pos] [argInt 99] = some .rangeViolation ∧
    checkOvlCall [hInt, hF64] FN_H [.pos] [argMeters] = none ∧
    checkOvlCall [hInt, hF64] FN_H [.pos] [argSeconds] = some .unitMismatch ∧
    checkOvlCall [hF64, hInt] FN_H [.pos] [argSeconds] = some .unitMismatch := by
  decide

end Counterexamples

end ZedVerify.Stage1S42OverloadFacetCheckSound
