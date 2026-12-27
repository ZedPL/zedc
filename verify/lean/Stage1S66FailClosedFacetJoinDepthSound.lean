/-
  Wave 63 — Stage 1 `CLAUDE_AUDIT S66`: Fail-Closed `field_facets` Upper-Bound Join
  Across Tuples, `match`, Record Patterns, Lambdas, `EnvMap` Serialization, and
  Arbitrary Nesting Depth > 4 (Secret Taint + Unit-Facet Obligations)
  (`verify/lean/Stage1S66FailClosedFacetJoinDepthSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized, zero-trust Lean 4.36.0 model proof of the Stage 1
  fail-closed dual-facet (`Taint × UnitObl`) `field_facets` join invariant for
  `CLAUDE_AUDIT S66`, directly aligned with the real Zed Stage 1 compiler modules:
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
      (`bind_pat_facet_env`, `lookup_var_facet`; former load_env_field_facets was removed/refactored),
    - `zed/selfhost/stage1_driver/static_taint_pure_ext.zed`
      (`check_callable_taint`, `bind_local_struct_env`),
    - `zed/selfhost/stage1_driver/static_taint_cs_interproc.zed` (`store_env_field_facets`).

  Pure Lean 4 core (`Init` only — zero Mathlib, zero external dependencies,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`,
  zero `native_decide`, zero `implemented_by`, zero `extern`, zero warnings).

  Formalized components & main theorems:
  1. Dual facet lattices:
     - `Taint` (`clean < tainted < secret`) bounded join-semilattice.
     - `UnitObl` (`none < exact u < conflict`) fail-closed unit-obligation
       upper-bound join-semilattice (replacing lossy `if u1 == u2 then u1 else ""`).
     - `FacetAtom = Taint × UnitObl` product lattice with full algebraic laws.
  2. Recursive `FacetTree` with separated `(valTaint, elemTaint, lamTaint)` and
     `(valUnit, elemUnit, lamUnit)` plus arbitrary-depth `fields : List (FieldId × FacetTree)`:
     - Unbounded structural depth (`treeDepth`), total obligation collapse
       (`totalTaint`, `totalUnit`, `totalAtom`), and arbitrary-length path lookup
       (`lookupPath`), proving no `#secret` or `UnitObl` at any depth `k` is lost.
  3. Fail-closed depth-capped & unbounded joins:
     - `capDepthFC d t`: hoists all obligations below depth `d` into the depth-`d`
       ancestor's scalar `(valTaint, valUnit)` rather than dropping them; proves
       exact conservation `capDepthFC_totalTaint_eq` and `capDepthFC_totalUnit_eq`
       for ALL `d : Nat` and ALL nesting depths `k > d` (including `d = 4, k > 4`).
     - `mergeTreeFCDirect d a b`: single-pass depth-bounded upper-bound join
       proving exact conservation of `a.totalTaint ⊔ b.totalTaint` and
       `a.totalUnit ⊔ b.totalUnit` plus `treeDepth ≤ d`.
     - `storeEnvFC` / `loadEnvFC`: fail-closed `EnvMap` serialization round-trip
       proving zero secret/unit loss across `store_env_field_facets` / `load_env_field_facets`
       at depth cap `d = 4` for arbitrary depth > 4.
  4. Path-wise upper-bound refinement (`TreeOblLe`, `TreePathLe`) & structural preservation.
  5. Full core expression & pattern IR (`Expr`, `Pat`) covering tuples, `match`,
     record patterns, tuple patterns, lambdas, applications, records, field
     projections, `if`, arrays, `let`, and loops; instrumented dynamic obligation
     semantics (`EvalObl`) proving exact dual-facet upper-bound soundness
     (`evalObl_sound`) for EVERY depth cap `d : Nat`.
  6. Two-execution semantic non-interference (`EvalN`, `LowEquiv`, `evalN_noninterference`)
     proving `#secret` confidentiality at arbitrary nesting depth > 4.
  7. Precision & zero-false-positive theorems for disjoint public fields at depth ≤ 4.
  8. Concrete kernel-checked (`decide`) counterexample & refutation theorems for all
     6 pre-fix S66 bug classes (tuples, `match`, record patterns, lambdas, depth > 4
     secret drop, and depth > 4 / branch-mismatch unit-obligation erasure).
-/

namespace ZedVerify.Stage1S66FailClosedFacetJoinDepthSound

/-! ## 1. Dual Facet Lattices: Secret Taint (`Taint`) & Unit Obligation (`UnitObl`) -/

/-- Secret/taint sensitivity lattice mirroring Stage 1 `join_taint`:
    `clean` (`""`) < `tainted` (`"taint"`) < `secret` (`"secret"`). -/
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

/-- Upper-bound taint join mirroring `join_taint` in `static_taint_pure_ext2.zed`. -/
def Taint.join : Taint → Taint → Taint
  | .secret, _ | _, .secret   => .secret
  | .tainted, _ | _, .tainted => .tainted
  | .clean, .clean            => .clean

def Taint.isSecret : Taint → Bool
  | .secret => true
  | _       => false

def Taint.isTainted : Taint → Bool
  | .clean => false
  | _      => true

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

theorem taint_secret_le_iff {a : Taint} : .secret ≤ a ↔ a = .secret := by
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

theorem taint_join_secret_left (a : Taint) : Taint.secret.join a = .secret := by
  cases a <;> rfl

theorem taint_join_secret_right (a : Taint) : a.join Taint.secret = .secret := by
  cases a <;> rfl

theorem taint_le_join_left (a b : Taint) : a ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem taint_le_join_right (a b : Taint) : b ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem taint_join_lub {a b c : Taint} : a.join b ≤ c ↔ (a ≤ c ∧ b ≤ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem taint_join_mono {a₁ a₂ b₁ b₂ : Taint} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ :=
  taint_join_lub.mpr ⟨taint_le_trans ha (taint_le_join_left _ _),
                      taint_le_trans hb (taint_le_join_right _ _)⟩

theorem taint_join_eq_clean_iff {a b : Taint} :
    a.join b = .clean ↔ a = .clean ∧ b = .clean := by
  cases a <;> cases b <;> decide

theorem taint_join_eq_secret_iff {a b : Taint} :
    a.join b = .secret ↔ a = .secret ∨ b = .secret := by
  cases a <;> cases b <;> decide

theorem taint_isSecret_iff {a : Taint} : a.isSecret = true ↔ a = .secret := by
  cases a <;> decide

theorem taint_isTainted_iff {a : Taint} : a.isTainted = true ↔ a ≠ .clean := by
  cases a <;> decide

/-! ### 1.2 Fail-Closed Unit-Facet Obligation Lattice (`UnitObl`) -/

/-- Canonical physical unit identifier (mirrors interned canonical unit strings
    such as `"m"`, `"s"`, `"kg"`, `"m/s"`, `"USD"`). -/
abbrev UnitId := Nat

/-- Fail-closed unit-facet obligation lattice:
    - `none`: dimensionless / no unit obligation (`⊥`).
    - `exact u`: exact physical unit obligation `u`.
    - `conflict`: conflicting/heterogeneous unit obligations (`⊤`), which NEVER
      silently collapses to `none` (fixing the pre-fix `if u1 == u2 then u1 else ""`
      bug that erased unit obligations across branches and nested joins). -/
inductive UnitObl where
  | none
  | exact (u : UnitId)
  | conflict
  deriving DecidableEq, Repr

/-- Partial order on `UnitObl`: `none ≤ exact u ≤ conflict`, with distinct
    `exact u` and `exact v` incomparable (`u ≠ v`). -/
def UnitObl.le : UnitObl → UnitObl → Prop
  | .none, _              => True
  | _, .conflict          => True
  | .exact u, .exact v    => u = v
  | .exact _, .none       => False
  | .conflict, .none      => False
  | .conflict, .exact _   => False

instance : LE UnitObl where le := UnitObl.le

instance (a b : UnitObl) : Decidable (a ≤ b) := by
  cases a <;> cases b
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isFalse (fun h => h)
  · exact inferInstanceAs (Decidable (_ = _))
  · exact isTrue trivial
  · exact isFalse (fun h => h)
  · exact isFalse (fun h => h)
  · exact isTrue trivial

/-- Fail-closed upper-bound join on `UnitObl`:
    - `none` is identity,
    - `conflict` is absorbing top,
    - `exact u ⊔ exact v = exact u` if `u = v`, else `conflict` (fail-closed!). -/
def UnitObl.join : UnitObl → UnitObl → UnitObl
  | .none, b              => b
  | a, .none              => a
  | .conflict, _          => .conflict
  | _, .conflict          => .conflict
  | .exact u, .exact v    => if u = v then .exact u else .conflict

def UnitObl.hasObl : UnitObl → Bool
  | .none => false
  | _     => true

theorem unitObl_le_refl (a : UnitObl) : a ≤ a := by
  cases a <;> simp [LE.le, UnitObl.le]

theorem unitObl_le_trans {a b c : UnitObl} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp [LE.le, UnitObl.le] at h1 h2 ⊢
  exact h1.trans h2

theorem unitObl_le_antisymm {a b : UnitObl} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> simp [LE.le, UnitObl.le] at h1 h2 ⊢
  exact h1

theorem unitObl_none_le (a : UnitObl) : UnitObl.none ≤ a := by
  cases a <;> simp [LE.le, UnitObl.le]

theorem unitObl_le_conflict (a : UnitObl) : a ≤ UnitObl.conflict := by
  cases a <;> simp [LE.le, UnitObl.le]

theorem unitObl_le_none_iff {a : UnitObl} : a ≤ .none ↔ a = .none := by
  cases a <;> simp [LE.le, UnitObl.le]

theorem unitObl_conflict_le_iff {a : UnitObl} : .conflict ≤ a ↔ a = .conflict := by
  cases a <;> simp [LE.le, UnitObl.le]

theorem unitObl_join_none_left (a : UnitObl) : UnitObl.none.join a = a := by
  cases a <;> rfl

theorem unitObl_join_none_right (a : UnitObl) : a.join UnitObl.none = a := by
  cases a <;> rfl

theorem unitObl_join_conflict_left (a : UnitObl) : UnitObl.conflict.join a = .conflict := by
  cases a <;> rfl

theorem unitObl_join_conflict_right (a : UnitObl) : a.join UnitObl.conflict = .conflict := by
  cases a <;> rfl

theorem unitObl_join_idemp (a : UnitObl) : a.join a = a := by
  cases a with
  | none => rfl
  | exact u => simp [UnitObl.join]
  | conflict => rfl

theorem unitObl_join_comm (a b : UnitObl) : a.join b = b.join a := by
  cases a <;> cases b <;> simp [UnitObl.join]
  rename_i u v
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := fun hvu => h hvu.symm
    simp [h, h']

theorem unitObl_join_assoc (a b c : UnitObl) : (a.join b).join c = a.join (b.join c) := by
  cases a with
  | none => simp [unitObl_join_none_left]
  | conflict => simp [unitObl_join_conflict_left]
  | exact u =>
    cases b with
    | none => simp [unitObl_join_none_left, unitObl_join_none_right]
    | conflict => simp [unitObl_join_conflict_left, unitObl_join_conflict_right]
    | exact v =>
      cases c with
      | none => simp [unitObl_join_none_right]
      | conflict =>
        simp only [UnitObl.join]
        by_cases huv : u = v <;> simp [huv]
      | exact w =>
        simp only [UnitObl.join]
        by_cases huv : u = v <;> by_cases hvw : v = w
        · subst huv; subst hvw; simp
        · subst huv; simp [hvw]
        · subst hvw; simp [huv]
        · simp [huv, hvw]

theorem unitObl_le_join_left (a b : UnitObl) : a ≤ a.join b := by
  cases a <;> cases b <;> simp [UnitObl.join, LE.le, UnitObl.le]
  rename_i u v
  by_cases h : u = v <;> simp [h]

theorem unitObl_le_join_right (a b : UnitObl) : b ≤ a.join b := by
  rw [unitObl_join_comm]
  exact unitObl_le_join_left b a

theorem unitObl_join_lub {a b c : UnitObl} : a.join b ≤ c ↔ (a ≤ c ∧ b ≤ c) := by
  constructor
  · intro h
    exact ⟨unitObl_le_trans (unitObl_le_join_left a b) h,
           unitObl_le_trans (unitObl_le_join_right a b) h⟩
  · intro ⟨ha, hb⟩
    cases a with
    | none => simpa [unitObl_join_none_left] using hb
    | conflict =>
      have hc : c = .conflict := unitObl_conflict_le_iff.mp ha
      subst hc; exact unitObl_le_conflict _
    | exact u =>
      cases b with
      | none => simpa [unitObl_join_none_right] using ha
      | conflict =>
        have hc : c = .conflict := unitObl_conflict_le_iff.mp hb
        subst hc; exact unitObl_le_conflict _
      | exact v =>
        cases c with
        | none => cases ha
        | conflict => exact unitObl_le_conflict _
        | exact w =>
          simp only [LE.le, UnitObl.le] at ha hb
          subst ha; subst hb
          simp [UnitObl.join, LE.le, UnitObl.le]

theorem unitObl_join_mono {a₁ a₂ b₁ b₂ : UnitObl} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ :=
  unitObl_join_lub.mpr ⟨unitObl_le_trans ha (unitObl_le_join_left _ _),
                        unitObl_le_trans hb (unitObl_le_join_right _ _)⟩

theorem unitObl_join_eq_none_iff {a b : UnitObl} :
    a.join b = .none ↔ a = .none ∧ b = .none := by
  cases a <;> cases b <;> simp [UnitObl.join]
  rename_i u v
  by_cases h : u = v <;> simp [h]

theorem unitObl_hasObl_iff {a : UnitObl} : a.hasObl = true ↔ a ≠ .none := by
  cases a <;> simp [UnitObl.hasObl]

theorem unitObl_hasObl_mono {a b : UnitObl} (hle : a ≤ b) (h : a.hasObl = true) :
    b.hasObl = true := by
  cases a <;> cases b <;> simp [UnitObl.hasObl, LE.le, UnitObl.le] at hle h ⊢

theorem unitObl_hasObl_join (a b : UnitObl) :
    (a.join b).hasObl = (a.hasObl || b.hasObl) := by
  cases a <;> cases b <;> simp [UnitObl.join, UnitObl.hasObl]
  rename_i u v
  by_cases h : u = v <;> simp [h]

/-! ### 1.3 Combined Product Facet Lattice (`FacetAtom = Taint × UnitObl`) -/

/-- Atomic dual-facet obligation summary combining secret-taint sensitivity and
    physical unit-facet obligation. -/
structure FacetAtom where
  taint : Taint
  unit  : UnitObl
  deriving DecidableEq, Repr

def FacetAtom.bot : FacetAtom := ⟨.clean, .none⟩
def FacetAtom.top : FacetAtom := ⟨.secret, .conflict⟩

def FacetAtom.le (a b : FacetAtom) : Prop :=
  a.taint ≤ b.taint ∧ a.unit ≤ b.unit

instance : LE FacetAtom where le := FacetAtom.le

instance (a b : FacetAtom) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.taint ≤ b.taint ∧ a.unit ≤ b.unit))

def FacetAtom.join (a b : FacetAtom) : FacetAtom :=
  ⟨a.taint.join b.taint, a.unit.join b.unit⟩

theorem facetAtom_le_refl (a : FacetAtom) : a ≤ a :=
  ⟨taint_le_refl _, unitObl_le_refl _⟩

theorem facetAtom_le_trans {a b c : FacetAtom} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  ⟨taint_le_trans h1.1 h2.1, unitObl_le_trans h1.2 h2.2⟩

theorem facetAtom_le_antisymm {a b : FacetAtom} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a; cases b
  simp only [FacetAtom.mk.injEq]
  exact ⟨taint_le_antisymm h1.1 h2.1, unitObl_le_antisymm h1.2 h2.2⟩

theorem facetAtom_bot_le (a : FacetAtom) : FacetAtom.bot ≤ a :=
  ⟨taint_clean_le _, unitObl_none_le _⟩

theorem facetAtom_le_top (a : FacetAtom) : a ≤ FacetAtom.top :=
  ⟨taint_le_secret _, unitObl_le_conflict _⟩

theorem facetAtom_join_comm (a b : FacetAtom) : a.join b = b.join a := by
  simp [FacetAtom.join, taint_join_comm, unitObl_join_comm]

theorem facetAtom_join_assoc (a b c : FacetAtom) : (a.join b).join c = a.join (b.join c) := by
  simp [FacetAtom.join, taint_join_assoc, unitObl_join_assoc]

theorem facetAtom_join_idemp (a : FacetAtom) : a.join a = a := by
  simp [FacetAtom.join, taint_join_idemp, unitObl_join_idemp]

theorem facetAtom_join_bot_left (a : FacetAtom) : FacetAtom.bot.join a = a := by
  simp [FacetAtom.bot, FacetAtom.join, taint_join_clean_left, unitObl_join_none_left]

theorem facetAtom_join_bot_right (a : FacetAtom) : a.join FacetAtom.bot = a := by
  simp [FacetAtom.bot, FacetAtom.join, taint_join_clean_right, unitObl_join_none_right]

theorem facetAtom_le_join_left (a b : FacetAtom) : a ≤ a.join b :=
  ⟨taint_le_join_left _ _, unitObl_le_join_left _ _⟩

theorem facetAtom_le_join_right (a b : FacetAtom) : b ≤ a.join b :=
  ⟨taint_le_join_right _ _, unitObl_le_join_right _ _⟩

theorem facetAtom_join_lub {a b c : FacetAtom} : a.join b ≤ c ↔ (a ≤ c ∧ b ≤ c) := by
  constructor
  · intro ⟨ht, hu⟩
    exact ⟨⟨(taint_join_lub.mp ht).1, (unitObl_join_lub.mp hu).1⟩,
           ⟨(taint_join_lub.mp ht).2, (unitObl_join_lub.mp hu).2⟩⟩
  · intro ⟨⟨ht1, hu1⟩, ⟨ht2, hu2⟩⟩
    exact ⟨taint_join_lub.mpr ⟨ht1, ht2⟩, unitObl_join_lub.mpr ⟨hu1, hu2⟩⟩

theorem facetAtom_join_mono {a₁ a₂ b₁ b₂ : FacetAtom} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ :=
  ⟨taint_join_mono ha.1 hb.1, unitObl_join_mono ha.2 hb.2⟩

theorem facetAtom_join_eq_bot_iff {a b : FacetAtom} :
    a.join b = FacetAtom.bot ↔ a = FacetAtom.bot ∧ b = FacetAtom.bot := by
  cases a; cases b
  simp only [FacetAtom.join, FacetAtom.bot, FacetAtom.mk.injEq,
             taint_join_eq_clean_iff, unitObl_join_eq_none_iff]
  constructor
  · intro ⟨⟨ht1, ht2⟩, ⟨hu1, hu2⟩⟩; exact ⟨⟨ht1, hu1⟩, ⟨ht2, hu2⟩⟩
  · intro ⟨⟨ht1, hu1⟩, ⟨ht2, hu2⟩⟩; exact ⟨⟨ht1, ht2⟩, ⟨hu1, hu2⟩⟩

/-! ## 2. Arbitrary-Depth Recursive `FacetTree` (`FacetRes`) & Path Obligations -/

abbrev FieldId := Nat
abbrev VarId := Nat

/-- Default Stage 1 field-facet nesting cap (`4` in `static_taint_infer_aux.zed`,
    `static_taint_pure_ext.zed`, `static_taint_tables.zed`). All soundness
    theorems below hold for EVERY `d : Nat` (including `MAX_DEPTH = 4`) and
    arbitrary nesting depth `k > d`. -/
def MAX_DEPTH : Nat := 4

/-- Recursive dual-facet result mirroring `struct FacetRes` in
    `static_taint_pure_ext2.zed:30`, extended with separated unit-facet
    obligations `(valUnit, elemUnit, lamUnit)` alongside `(valTaint, elemTaint,
    lamTaint)` and arbitrary-depth `fields : List (FieldId × FacetTree)`. -/
inductive FacetTree where
  | mk (valTaint elemTaint lamTaint : Taint)
       (valUnit elemUnit lamUnit : UnitObl)
       (fields : List (FieldId × FacetTree))

def FacetTree.valTaint : FacetTree → Taint
  | .mk vt _ _ _ _ _ _ => vt

def FacetTree.elemTaint : FacetTree → Taint
  | .mk _ et _ _ _ _ _ => et

def FacetTree.lamTaint : FacetTree → Taint
  | .mk _ _ lt _ _ _ _ => lt

def FacetTree.valUnit : FacetTree → UnitObl
  | .mk _ _ _ vu _ _ _ => vu

def FacetTree.elemUnit : FacetTree → UnitObl
  | .mk _ _ _ _ eu _ _ => eu

def FacetTree.lamUnit : FacetTree → UnitObl
  | .mk _ _ _ _ _ lu _ => lu

def FacetTree.fields : FacetTree → List (FieldId × FacetTree)
  | .mk _ _ _ _ _ _ fs => fs

/-- Mirrors `empty_facet_res()` in `static_taint_pure_ext2.zed:41`. -/
def FacetTree.empty : FacetTree :=
  .mk .clean .clean .clean .none .none .none []

/-- Scalar (field-free) `FacetTree` with given `valTaint` and `valUnit`. -/
def FacetTree.ofScalar (vt : Taint) (vu : UnitObl) : FacetTree :=
  .mk vt .clean .clean vu .none .none []

/-- Flat (field-free) `FacetTree` from a `FacetAtom`. -/
def FacetTree.ofAtom (a : FacetAtom) : FacetTree :=
  .mk a.taint .clean .clean a.unit .none .none []

/-- Direct local scalar taint (excluding nested `fields`). -/
def FacetTree.localTaint (t : FacetTree) : Taint :=
  (t.valTaint.join t.elemTaint).join t.lamTaint

/-- Direct local scalar unit obligation (excluding nested `fields`). -/
def FacetTree.localUnit (t : FacetTree) : UnitObl :=
  (t.valUnit.join t.elemUnit).join t.lamUnit

/- Exact structural nesting depth of a `FacetTree` (0 for leaf with `fields = []`). -/
mutual
  /-- Nesting depth of a `FacetTree`. -/
  def FacetTree.treeDepth : FacetTree → Nat
    | .mk _ _ _ _ _ _ fs => fieldsDepth fs

  /-- Maximum nesting depth across a list of field entries. -/
  def fieldsDepth : List (FieldId × FacetTree) → Nat
    | [] => 0
    | (_, t) :: rest => Nat.max (t.treeDepth + 1) (fieldsDepth rest)
end

/- Unbounded total secret/taint obligation across a `FacetTree` at ALL depths. -/
mutual
  /-- Total secret/taint obligation across a `FacetTree` at all nesting depths. -/
  def FacetTree.totalTaint : FacetTree → Taint
    | .mk vt et lt _ _ _ fs =>
      ((vt.join et).join lt).join (allFieldsTaint fs)

  /-- Total secret/taint obligation across all entries in a field list. -/
  def allFieldsTaint : List (FieldId × FacetTree) → Taint
    | [] => .clean
    | (_, t) :: rest => t.totalTaint.join (allFieldsTaint rest)
end

/- Unbounded total unit-facet obligation across a `FacetTree` at ALL depths. -/
mutual
  /-- Total unit-facet obligation across a `FacetTree` at all nesting depths. -/
  def FacetTree.totalUnit : FacetTree → UnitObl
    | .mk _ _ _ vu eu lu fs =>
      ((vu.join eu).join lu).join (allFieldsUnit fs)

  /-- Total unit-facet obligation across all entries in a field list. -/
  def allFieldsUnit : List (FieldId × FacetTree) → UnitObl
    | [] => .none
    | (_, t) :: rest => t.totalUnit.join (allFieldsUnit rest)
end

/-- Combined unbounded total dual-facet obligation across ALL depths. -/
def FacetTree.totalAtom (t : FacetTree) : FacetAtom :=
  ⟨t.totalTaint, t.totalUnit⟩

/-- Field lookup in an association list `List (FieldId × FacetTree)`. -/
def lookupField : List (FieldId × FacetTree) → FieldId → Option FacetTree
  | [], _ => none
  | (k, v) :: rest, f => if k = f then some v else lookupField rest f

/-- Arbitrary-length nested field path lookup (`p = [f₁, f₂, ..., fₙ]`). -/
def FacetTree.lookupPath : FacetTree → List FieldId → Option FacetTree
  | t, [] => some t
  | t, f :: rest =>
    match lookupField t.fields f with
    | none => none
    | some sub => sub.lookupPath rest

theorem valTaint_le_totalTaint (t : FacetTree) : t.valTaint ≤ t.totalTaint := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.valTaint, FacetTree.totalTaint]
    exact taint_le_trans (taint_le_join_left vt et)
      (taint_le_trans (taint_le_join_left _ lt) (taint_le_join_left _ _))

theorem elemTaint_le_totalTaint (t : FacetTree) : t.elemTaint ≤ t.totalTaint := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.elemTaint, FacetTree.totalTaint]
    exact taint_le_trans (taint_le_join_right vt et)
      (taint_le_trans (taint_le_join_left _ lt) (taint_le_join_left _ _))

theorem lamTaint_le_totalTaint (t : FacetTree) : t.lamTaint ≤ t.totalTaint := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.lamTaint, FacetTree.totalTaint]
    exact taint_le_trans (taint_le_join_right _ lt) (taint_le_join_left _ _)

theorem allFieldsTaint_le_totalTaint (t : FacetTree) :
    allFieldsTaint t.fields ≤ t.totalTaint := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.fields, FacetTree.totalTaint]
    exact taint_le_join_right _ _

theorem valUnit_le_totalUnit (t : FacetTree) : t.valUnit ≤ t.totalUnit := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.valUnit, FacetTree.totalUnit]
    exact unitObl_le_trans (unitObl_le_join_left vu eu)
      (unitObl_le_trans (unitObl_le_join_left _ lu) (unitObl_le_join_left _ _))

theorem elemUnit_le_totalUnit (t : FacetTree) : t.elemUnit ≤ t.totalUnit := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.elemUnit, FacetTree.totalUnit]
    exact unitObl_le_trans (unitObl_le_join_right vu eu)
      (unitObl_le_trans (unitObl_le_join_left _ lu) (unitObl_le_join_left _ _))

theorem lamUnit_le_totalUnit (t : FacetTree) : t.lamUnit ≤ t.totalUnit := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.lamUnit, FacetTree.totalUnit]
    exact unitObl_le_trans (unitObl_le_join_right _ lu) (unitObl_le_join_left _ _)

theorem allFieldsUnit_le_totalUnit (t : FacetTree) :
    allFieldsUnit t.fields ≤ t.totalUnit := by
  cases t with
  | mk vt et lt vu eu lu fs =>
    simp only [FacetTree.fields, FacetTree.totalUnit]
    exact unitObl_le_join_right _ _

theorem allFieldsTaint_append (l1 l2 : List (FieldId × FacetTree)) :
    allFieldsTaint (l1 ++ l2) = (allFieldsTaint l1).join (allFieldsTaint l2) := by
  induction l1 with
  | nil => simp [allFieldsTaint, taint_join_clean_left]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp [allFieldsTaint, ih, taint_join_assoc]

theorem allFieldsUnit_append (l1 l2 : List (FieldId × FacetTree)) :
    allFieldsUnit (l1 ++ l2) = (allFieldsUnit l1).join (allFieldsUnit l2) := by
  induction l1 with
  | nil => simp [allFieldsUnit, unitObl_join_none_left]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp [allFieldsUnit, ih, unitObl_join_assoc]

theorem lookupField_totalTaint_le :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId) (sub : FacetTree),
      lookupField fs f = some sub → sub.totalTaint ≤ allFieldsTaint fs
  | [], _, _, h => by simp [lookupField] at h
  | (k, v) :: rest, f, sub, h => by
    simp only [lookupField] at h
    by_cases hkf : k = f
    · simp only [hkf, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact taint_le_join_left _ _
    · simp only [hkf, ↓reduceIte] at h
      exact taint_le_trans (lookupField_totalTaint_le rest f sub h) (taint_le_join_right _ _)

theorem lookupField_totalUnit_le :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId) (sub : FacetTree),
      lookupField fs f = some sub → sub.totalUnit ≤ allFieldsUnit fs
  | [], _, _, h => by simp [lookupField] at h
  | (k, v) :: rest, f, sub, h => by
    simp only [lookupField] at h
    by_cases hkf : k = f
    · simp only [hkf, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact unitObl_le_join_left _ _
    · simp only [hkf, ↓reduceIte] at h
      exact unitObl_le_trans (lookupField_totalUnit_le rest f sub h) (unitObl_le_join_right _ _)

/-- For ANY nesting path `p` of arbitrary length (including `p.length > 4`),
    a subtree's `totalTaint` is bounded above by the root's `totalTaint`. -/
theorem lookupPath_totalTaint_le :
    ∀ (p : List FieldId) (t sub : FacetTree),
      t.lookupPath p = some sub → sub.totalTaint ≤ t.totalTaint
  | [], t, sub, h => by
    simp only [FacetTree.lookupPath, Option.some.injEq] at h
    subst h
    exact taint_le_refl _
  | f :: rest, t, sub, h => by
    simp only [FacetTree.lookupPath] at h
    cases hlk : lookupField t.fields f with
    | none => simp [hlk] at h
    | some child =>
      simp only [hlk] at h
      have h1 := lookupPath_totalTaint_le rest child sub h
      have h2 := lookupField_totalTaint_le t.fields f child hlk
      have h3 := allFieldsTaint_le_totalTaint t
      exact taint_le_trans h1 (taint_le_trans h2 h3)

/-- For ANY nesting path `p` of arbitrary length (including `p.length > 4`),
    a subtree's `totalUnit` is bounded above by the root's `totalUnit`. -/
theorem lookupPath_totalUnit_le :
    ∀ (p : List FieldId) (t sub : FacetTree),
      t.lookupPath p = some sub → sub.totalUnit ≤ t.totalUnit
  | [], t, sub, h => by
    simp only [FacetTree.lookupPath, Option.some.injEq] at h
    subst h
    exact unitObl_le_refl _
  | f :: rest, t, sub, h => by
    simp only [FacetTree.lookupPath] at h
    cases hlk : lookupField t.fields f with
    | none => simp [hlk] at h
    | some child =>
      simp only [hlk] at h
      have h1 := lookupPath_totalUnit_le rest child sub h
      have h2 := lookupField_totalUnit_le t.fields f child hlk
      have h3 := allFieldsUnit_le_totalUnit t
      exact unitObl_le_trans h1 (unitObl_le_trans h2 h3)

theorem secret_at_any_depth_preserved (p : List FieldId) (t sub : FacetTree)
    (hpath : t.lookupPath p = some sub) (hsec : sub.valTaint = .secret) :
    t.totalTaint = .secret := by
  have h1 : Taint.secret ≤ sub.totalTaint := hsec ▸ valTaint_le_totalTaint sub
  have h2 : Taint.secret ≤ t.totalTaint := taint_le_trans h1 (lookupPath_totalTaint_le p t sub hpath)
  exact taint_secret_le_iff.mp h2

theorem unit_at_any_depth_preserved (p : List FieldId) (t sub : FacetTree)
    (hpath : t.lookupPath p = some sub) (hu : sub.valUnit ≠ .none) :
    sub.valUnit ≤ t.totalUnit ∧ t.totalUnit ≠ .none := by
  have hle : sub.valUnit ≤ t.totalUnit :=
    unitObl_le_trans (valUnit_le_totalUnit sub) (lookupPath_totalUnit_le p t sub hpath)
  refine ⟨hle, ?_⟩
  intro hnone
  rw [hnone] at hle
  exact hu (unitObl_le_none_iff.mp hle)

/-! ## 3. Fail-Closed Depth Cap, Bounded Upper-Bound Join, and `EnvMap` Round-Trip -/

/- Fail-closed depth capping: when `d = 0`, instead of discarding `fields`
   (the pre-fix S66 bug), all nested secret taint and unit obligations in
   `fields` are hoisted into `valTaint` and `valUnit` at the depth-`d` node. -/
mutual
  /-- Fail-closed depth cap on a `FacetTree`. -/
  def capDepthFC : Nat → FacetTree → FacetTree
    | 0, .mk vt et lt vu eu lu fs =>
      .mk (vt.join (allFieldsTaint fs)) et lt (vu.join (allFieldsUnit fs)) eu lu []
    | d + 1, .mk vt et lt vu eu lu fs =>
      .mk vt et lt vu eu lu (capFieldsFC d fs)

  /-- Fail-closed depth cap across a field list. -/
  def capFieldsFC : Nat → List (FieldId × FacetTree) → List (FieldId × FacetTree)
    | _, [] => []
    | d, (k, v) :: rest => (k, capDepthFC d v) :: capFieldsFC d rest
end

/-- `capDepthFC d` strictly enforces `treeDepth ≤ d`. -/
theorem capDepthFC_depth_le (t : FacetTree) : ∀ (d : Nat), (capDepthFC d t).treeDepth ≤ d := by
  refine @FacetTree.rec
    (motive_1 := fun t => ∀ d, (capDepthFC d t).treeDepth ≤ d)
    (motive_2 := fun fs => ∀ d, fieldsDepth (capFieldsFC d fs) ≤ d + 1)
    (motive_3 := fun p => ∀ d, (capDepthFC d p.2).treeDepth ≤ d)
    ?_ ?_ ?_ ?_ t
  · intro vt et lt vu eu lu fs ihfs d
    cases d with
    | zero => simp [capDepthFC, FacetTree.treeDepth, fieldsDepth]
    | succ d' =>
      simp only [capDepthFC, FacetTree.treeDepth]
      exact ihfs d'
  · intro d
    simp [capFieldsFC, fieldsDepth]
  · intro hd tl ihhd ihtl d
    rcases hd with ⟨k, v⟩
    simp only [capFieldsFC, fieldsDepth]
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ (ihhd d), ihtl d⟩
  · intro k v ihv d
    exact ihv d

theorem capFieldsFC_depth_le (d : Nat) (fs : List (FieldId × FacetTree)) :
    fieldsDepth (capFieldsFC d fs) ≤ d + 1 := by
  induction fs with
  | nil => simp [capFieldsFC, fieldsDepth]
  | cons hd tl ihtl =>
    rcases hd with ⟨k, v⟩
    simp only [capFieldsFC, fieldsDepth]
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ (capDepthFC_depth_le v d), ihtl⟩

/-- Exact total-taint conservation under `capDepthFC` for ALL `d : Nat` and
    ALL nesting depths (including depth > 4): ZERO taint is ever dropped! -/
theorem capDepthFC_totalTaint_eq (t : FacetTree) :
    ∀ (d : Nat), (capDepthFC d t).totalTaint = t.totalTaint := by
  refine @FacetTree.rec
    (motive_1 := fun t => ∀ d, (capDepthFC d t).totalTaint = t.totalTaint)
    (motive_2 := fun fs => ∀ d, allFieldsTaint (capFieldsFC d fs) = allFieldsTaint fs)
    (motive_3 := fun p => ∀ d, (capDepthFC d p.2).totalTaint = p.2.totalTaint)
    ?_ ?_ ?_ ?_ t
  · intro vt et lt vu eu lu fs ihfs d
    cases d with
    | zero =>
      simp only [capDepthFC, FacetTree.totalTaint, allFieldsTaint, taint_join_clean_right]
      rw [taint_join_assoc vt (allFieldsTaint fs) et,
          taint_join_comm (allFieldsTaint fs) et,
          ← taint_join_assoc vt et (allFieldsTaint fs),
          taint_join_assoc (vt.join et) (allFieldsTaint fs) lt,
          taint_join_comm (allFieldsTaint fs) lt,
          ← taint_join_assoc (vt.join et) lt (allFieldsTaint fs)]
    | succ d' =>
      simp only [capDepthFC, FacetTree.totalTaint, ihfs d']
  · intro d
    simp [capFieldsFC, allFieldsTaint]
  · intro hd tl ihhd ihtl d
    rcases hd with ⟨k, v⟩
    simp only [capFieldsFC, allFieldsTaint, ihhd d, ihtl d]
  · intro k v ihv d
    exact ihv d

theorem capFieldsFC_totalTaint_eq (d : Nat) (fs : List (FieldId × FacetTree)) :
    allFieldsTaint (capFieldsFC d fs) = allFieldsTaint fs := by
  induction fs with
  | nil => simp [capFieldsFC, allFieldsTaint]
  | cons hd tl ihtl =>
    rcases hd with ⟨k, v⟩
    simp only [capFieldsFC, allFieldsTaint, capDepthFC_totalTaint_eq v d, ihtl]

/-- Exact total-unit conservation under `capDepthFC` for ALL `d : Nat` and
    ALL nesting depths (including depth > 4): ZERO unit obligation is ever dropped! -/
theorem capDepthFC_totalUnit_eq (t : FacetTree) :
    ∀ (d : Nat), (capDepthFC d t).totalUnit = t.totalUnit := by
  refine @FacetTree.rec
    (motive_1 := fun t => ∀ d, (capDepthFC d t).totalUnit = t.totalUnit)
    (motive_2 := fun fs => ∀ d, allFieldsUnit (capFieldsFC d fs) = allFieldsUnit fs)
    (motive_3 := fun p => ∀ d, (capDepthFC d p.2).totalUnit = p.2.totalUnit)
    ?_ ?_ ?_ ?_ t
  · intro vt et lt vu eu lu fs ihfs d
    cases d with
    | zero =>
      simp only [capDepthFC, FacetTree.totalUnit, allFieldsUnit, unitObl_join_none_right]
      rw [unitObl_join_assoc vu (allFieldsUnit fs) eu,
          unitObl_join_comm (allFieldsUnit fs) eu,
          ← unitObl_join_assoc vu eu (allFieldsUnit fs),
          unitObl_join_assoc (vu.join eu) (allFieldsUnit fs) lu,
          unitObl_join_comm (allFieldsUnit fs) lu,
          ← unitObl_join_assoc (vu.join eu) lu (allFieldsUnit fs)]
    | succ d' =>
      simp only [capDepthFC, FacetTree.totalUnit, ihfs d']
  · intro d
    simp [capFieldsFC, allFieldsUnit]
  · intro hd tl ihhd ihtl d
    rcases hd with ⟨k, v⟩
    simp only [capFieldsFC, allFieldsUnit, ihhd d, ihtl d]
  · intro k v ihv d
    exact ihv d

theorem capFieldsFC_totalUnit_eq (d : Nat) (fs : List (FieldId × FacetTree)) :
    allFieldsUnit (capFieldsFC d fs) = allFieldsUnit fs := by
  induction fs with
  | nil => simp [capFieldsFC, allFieldsUnit]
  | cons hd tl ihtl =>
    rcases hd with ⟨k, v⟩
    simp only [capFieldsFC, allFieldsUnit, capDepthFC_totalUnit_eq v d, ihtl]

theorem capDepthFC_totalAtom_eq (d : Nat) (t : FacetTree) :
    (capDepthFC d t).totalAtom = t.totalAtom := by
  simp [FacetTree.totalAtom, capDepthFC_totalTaint_eq, capDepthFC_totalUnit_eq]

/-! ### 3.2 Direct Single-Pass Fail-Closed Branch Merge (`mergeTreeFCDirect`) -/

/-- Check if a field key appears in an association list. -/
def hasFieldKey : List (FieldId × FacetTree) → FieldId → Bool
  | [], _ => false
  | (k, _) :: rest, f => if k = f then true else hasFieldKey rest f

/-- Filter entries of `m2` whose key is absent from `m1`. -/
def filterFreshFields (m1 : List (FieldId × FacetTree)) :
    List (FieldId × FacetTree) → List (FieldId × FacetTree)
  | [] => []
  | (k, v) :: rest =>
    if hasFieldKey m1 k then filterFreshFields m1 rest
    else (k, v) :: filterFreshFields m1 rest

theorem hasFieldKey_false_iff_lookup_none :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId),
      hasFieldKey fs f = false ↔ lookupField fs f = none
  | [], _ => by simp [hasFieldKey, lookupField]
  | (k, v) :: rest, f => by
    simp only [hasFieldKey, lookupField]
    by_cases hkf : k = f
    · simp [hkf]
    · simp [hkf, hasFieldKey_false_iff_lookup_none rest f]

/- Direct single-pass fail-closed depth-bounded merge mirroring
   `merge_two_facets` + `merge_field_facets` in `static_taint_pure_ext2.zed:51-79`,
   fixed so that:
   1. At `d = 0`, deep obligations in BOTH `fs1` and `fs2` are hoisted into
      `(valTaint, valUnit)` instead of returning `Map()`.
   2. Unit obligations use fail-closed `UnitObl.join` instead of dropping
      mismatched units to `""`. -/
mutual
  /-- Single-pass fail-closed depth-bounded merge of two `FacetTree`s. -/
  def mergeTreeFCDirect : Nat → FacetTree → FacetTree → FacetTree
    | 0, .mk vt1 et1 lt1 vu1 eu1 lu1 fs1, .mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
      .mk ((vt1.join vt2).join ((allFieldsTaint fs1).join (allFieldsTaint fs2)))
          (et1.join et2)
          (lt1.join lt2)
          ((vu1.join vu2).join ((allFieldsUnit fs1).join (allFieldsUnit fs2)))
          (eu1.join eu2)
          (lu1.join lu2)
          []
    | d + 1, .mk vt1 et1 lt1 vu1 eu1 lu1 fs1, .mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
      .mk (vt1.join vt2) (et1.join et2) (lt1.join lt2)
          (vu1.join vu2) (eu1.join eu2) (lu1.join lu2)
          (mergeFieldsFCDirect d fs1 fs2)

  /-- Single-pass fail-closed depth-bounded merge of two field maps. -/
  def mergeFieldsFCDirect (d : Nat) (fs1 fs2 : List (FieldId × FacetTree)) :
      List (FieldId × FacetTree) :=
    mergeLeftFCDirect d fs1 fs2 ++ capFieldsFC d (filterFreshFields fs1 fs2)

  /-- Merge keys present in `fs1` against matching entries in `fs2`. -/
  def mergeLeftFCDirect (d : Nat) :
      List (FieldId × FacetTree) → List (FieldId × FacetTree) → List (FieldId × FacetTree)
    | [], _ => []
    | (k, v1) :: rest, fs2 =>
      let merged :=
        match lookupField fs2 k with
        | none => capDepthFC d v1
        | some v2 => mergeTreeFCDirect d v1 v2
      (k, merged) :: mergeLeftFCDirect d rest fs2
end

theorem taint_join_four_shuffle (a b c d : Taint) :
    (a.join b).join (c.join d) = (a.join c).join (b.join d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem unitObl_join_four_shuffle (a b c d : UnitObl) :
    (a.join b).join (c.join d) = (a.join c).join (b.join d) := by
  rw [unitObl_join_assoc a b (c.join d),
      ← unitObl_join_assoc b c d,
      unitObl_join_comm b c,
      unitObl_join_assoc c b d,
      ← unitObl_join_assoc a c (b.join d)]

theorem filterFresh_allFieldsTaint_le (fs1 : List (FieldId × FacetTree)) :
    ∀ fs2, allFieldsTaint (filterFreshFields fs1 fs2) ≤ allFieldsTaint fs2
  | [] => taint_le_refl _
  | (k, v) :: rest => by
    simp only [filterFreshFields]
    by_cases h : hasFieldKey fs1 k
    · simp only [h, ↓reduceIte]
      exact taint_le_trans (filterFresh_allFieldsTaint_le fs1 rest) (taint_le_join_right _ _)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, allFieldsTaint]
      exact taint_join_mono (taint_le_refl _) (filterFresh_allFieldsTaint_le fs1 rest)

theorem filterFresh_allFieldsUnit_le (fs1 : List (FieldId × FacetTree)) :
    ∀ fs2, allFieldsUnit (filterFreshFields fs1 fs2) ≤ allFieldsUnit fs2
  | [] => unitObl_le_refl _
  | (k, v) :: rest => by
    simp only [filterFreshFields]
    by_cases h : hasFieldKey fs1 k
    · simp only [h, ↓reduceIte]
      exact unitObl_le_trans (filterFresh_allFieldsUnit_le fs1 rest) (unitObl_le_join_right _ _)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, allFieldsUnit]
      exact unitObl_join_mono (unitObl_le_refl _) (filterFresh_allFieldsUnit_le fs1 rest)

/-- `mergeTreeFCDirect d` strictly enforces `treeDepth ≤ d`. -/
theorem mergeTreeFCDirect_depth_le (d : Nat) :
    ∀ a b, (mergeTreeFCDirect d a b).treeDepth ≤ d := by
  induction d with
  | zero =>
    intro a b
    cases a; cases b
    simp [mergeTreeFCDirect, FacetTree.treeDepth, fieldsDepth]
  | succ d' ih =>
    intro a b
    cases a with
    | mk vt1 et1 lt1 vu1 eu1 lu1 fs1 =>
      cases b with
      | mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
        simp only [mergeTreeFCDirect, FacetTree.treeDepth, mergeFieldsFCDirect]
        have hApp : ∀ l1 l2, fieldsDepth (l1 ++ l2) = Nat.max (fieldsDepth l1) (fieldsDepth l2) := by
          intro l1 l2
          induction l1 with
          | nil => simp [fieldsDepth]
          | cons hd tl ihtl =>
            rcases hd with ⟨k, v⟩
            simp [fieldsDepth, ihtl, Nat.max_assoc]
        rw [hApp]
        apply Nat.max_le.mpr
        constructor
        · clear hApp
          induction fs1 with
          | nil => simp [mergeLeftFCDirect, fieldsDepth]
          | cons hd tl ihtl =>
            rcases hd with ⟨k, v1⟩
            simp only [mergeLeftFCDirect, fieldsDepth]
            apply Nat.max_le.mpr
            constructor
            · cases hlk : lookupField fs2 k with
              | none => exact Nat.succ_le_succ (capDepthFC_depth_le v1 d')
              | some v2 => exact Nat.succ_le_succ (ih v1 v2)
            · exact ihtl
        · exact capFieldsFC_depth_le d' (filterFreshFields fs1 fs2)

/-- Unique-key invariant on a field association list (mirrors `Map(Str, FacetRes)`). -/
def NoDupKeys : List (FieldId × FacetTree) → Prop
  | [] => True
  | (k, _) :: rest => hasFieldKey rest k = false ∧ NoDupKeys rest

theorem lookupField_of_noDupKeys_mem {fs : List (FieldId × FacetTree)} {k : FieldId}
    {v : FacetTree} (hnd : NoDupKeys fs) (hmem : (k, v) ∈ fs) :
    lookupField fs k = some v := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    rcases hnd with ⟨hfresh, hndtl⟩
    simp only [lookupField]
    cases hmem with
    | head => simp
    | tail _ hmemtl =>
      by_cases hk : k0 = k
      · subst hk
        exfalso
        have hnone := (hasFieldKey_false_iff_lookup_none tl k0).mp hfresh
        have hsome := ih hndtl hmemtl
        rw [hnone] at hsome
        cases hsome
      · simp only [hk, ↓reduceIte]
        exact ih hndtl hmemtl

theorem mem_filterFresh_of_not_hasFieldKey {fs1 fs2 : List (FieldId × FacetTree)}
    {k : FieldId} {v : FacetTree} (hmem : (k, v) ∈ fs2) (hnot : hasFieldKey fs1 k = false) :
    (k, v) ∈ filterFreshFields fs1 fs2 := by
  induction fs2 with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    cases hmem with
    | head => simp [filterFreshFields, hnot]
    | tail _ hmemtl =>
      simp only [filterFreshFields]
      by_cases h0 : hasFieldKey fs1 k0
      · simp only [h0, ↓reduceIte]
        exact ih hmemtl
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_of_mem _ (ih hmemtl)

theorem mem_allFieldsTaint_le {fs : List (FieldId × FacetTree)} {k : FieldId} {v : FacetTree}
    (hmem : (k, v) ∈ fs) : v.totalTaint ≤ allFieldsTaint fs := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    cases hmem with
    | head => exact taint_le_join_left _ _
    | tail _ htl => exact taint_le_trans (ih htl) (taint_le_join_right _ _)

theorem mem_allFieldsUnit_le {fs : List (FieldId × FacetTree)} {k : FieldId} {v : FacetTree}
    (hmem : (k, v) ∈ fs) : v.totalUnit ≤ allFieldsUnit fs := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    cases hmem with
    | head => exact unitObl_le_join_left _ _
    | tail _ htl => exact unitObl_le_trans (ih htl) (unitObl_le_join_right _ _)

theorem hasFieldKey_true_exists_mem {fs : List (FieldId × FacetTree)} {k : FieldId}
    (h : hasFieldKey fs k = true) : ∃ v, (k, v) ∈ fs := by
  induction fs with
  | nil => simp [hasFieldKey] at h
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [hasFieldKey] at h
    by_cases hk : k0 = k
    · subst hk; exact ⟨v0, List.mem_cons_self⟩
    · simp only [hk, ↓reduceIte] at h
      rcases ih h with ⟨v, hv⟩
      exact ⟨v, List.mem_cons_of_mem _ hv⟩

theorem mergeLeftFCDirect_mem {d : Nat} {fs1 fs2 : List (FieldId × FacetTree)}
    {k : FieldId} {v1 : FacetTree} (hmem : (k, v1) ∈ fs1) :
    (k, match lookupField fs2 k with
        | none => capDepthFC d v1
        | some v2 => mergeTreeFCDirect d v1 v2) ∈ mergeLeftFCDirect d fs1 fs2 := by
  induction fs1 with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, u0⟩
    simp only [mergeLeftFCDirect]
    cases hmem with
    | head => exact List.mem_cons_self
    | tail _ htl => exact List.mem_cons_of_mem _ (ih htl)

/- Well-formed map invariant: every `fields` list at every depth has unique keys
   (mirrors `Map(Str, FacetRes)` in Zed). -/
mutual
  /-- Every `fields` map in a `FacetTree` has unique keys. -/
  def WFMapTree : FacetTree → Prop
    | .mk _ _ _ _ _ _ fs => NoDupKeys fs ∧ WFMapFields fs

  /-- Every subtree in a field list satisfies `WFMapTree`. -/
  def WFMapFields : List (FieldId × FacetTree) → Prop
    | [] => True
    | (_, v) :: rest => WFMapTree v ∧ WFMapFields rest
end

theorem wfMapFields_lookup {fs : List (FieldId × FacetTree)} {k : FieldId} {v : FacetTree}
    (hwf : WFMapFields fs) (hlk : lookupField fs k = some v) : WFMapTree v := by
  induction fs with
  | nil => simp [lookupField] at hlk
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    rcases hwf with ⟨hv0, htl⟩
    simp only [lookupField] at hlk
    by_cases hk : k0 = k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact hv0
    · simp only [hk, ↓reduceIte] at hlk
      exact ih htl hlk

/-- Core fail-closed conservation theorem for `mergeTreeFCDirect d`:
    For ANY depth cap `d : Nat` (including `d = 4`) and ANY two `FacetTree`s
    `a, b` of arbitrary depth (including depth > 4, with `WFMapTree b`):
    1. `(mergeTreeFCDirect d a b).totalTaint = a.totalTaint.join b.totalTaint`
    2. `(mergeTreeFCDirect d a b).totalUnit  = a.totalUnit.join b.totalUnit`
    Zero secret-taint loss and zero unit-obligation loss at ANY nesting depth! -/
theorem mergeTreeFCDirect_total_conserved (d : Nat) :
    ∀ (a b : FacetTree), WFMapTree b →
      (mergeTreeFCDirect d a b).totalTaint = a.totalTaint.join b.totalTaint ∧
      (mergeTreeFCDirect d a b).totalUnit  = a.totalUnit.join b.totalUnit := by
  induction d with
  | zero =>
    intro a b _
    cases a with
    | mk vt1 et1 lt1 vu1 eu1 lu1 fs1 =>
      cases b with
      | mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
        constructor
        · simp only [mergeTreeFCDirect, FacetTree.totalTaint, allFieldsTaint, taint_join_clean_right]
          have h1 :
              (((vt1.join vt2).join ((allFieldsTaint fs1).join (allFieldsTaint fs2))).join (et1.join et2)).join (lt1.join lt2) =
              (((vt1.join vt2).join (et1.join et2)).join (lt1.join lt2)).join ((allFieldsTaint fs1).join (allFieldsTaint fs2)) := by
            rw [taint_join_assoc (vt1.join vt2) _ (et1.join et2),
                taint_join_comm ((allFieldsTaint fs1).join (allFieldsTaint fs2)) (et1.join et2),
                ← taint_join_assoc (vt1.join vt2) (et1.join et2),
                taint_join_assoc ((vt1.join vt2).join (et1.join et2)) _ (lt1.join lt2),
                taint_join_comm ((allFieldsTaint fs1).join (allFieldsTaint fs2)) (lt1.join lt2),
                ← taint_join_assoc]
          rw [h1,
              taint_join_four_shuffle vt1 vt2 et1 et2,
              taint_join_four_shuffle (vt1.join et1) (vt2.join et2) lt1 lt2,
              taint_join_four_shuffle ((vt1.join et1).join lt1) ((vt2.join et2).join lt2)
                (allFieldsTaint fs1) (allFieldsTaint fs2)]
        · simp only [mergeTreeFCDirect, FacetTree.totalUnit, allFieldsUnit, unitObl_join_none_right]
          have h1 :
              (((vu1.join vu2).join ((allFieldsUnit fs1).join (allFieldsUnit fs2))).join (eu1.join eu2)).join (lu1.join lu2) =
              (((vu1.join vu2).join (eu1.join eu2)).join (lu1.join lu2)).join ((allFieldsUnit fs1).join (allFieldsUnit fs2)) := by
            rw [unitObl_join_assoc (vu1.join vu2) _ (eu1.join eu2),
                unitObl_join_comm ((allFieldsUnit fs1).join (allFieldsUnit fs2)) (eu1.join eu2),
                ← unitObl_join_assoc (vu1.join vu2) (eu1.join eu2),
                unitObl_join_assoc ((vu1.join vu2).join (eu1.join eu2)) _ (lu1.join lu2),
                unitObl_join_comm ((allFieldsUnit fs1).join (allFieldsUnit fs2)) (lu1.join lu2),
                ← unitObl_join_assoc]
          rw [h1,
              unitObl_join_four_shuffle vu1 vu2 eu1 eu2,
              unitObl_join_four_shuffle (vu1.join eu1) (vu2.join eu2) lu1 lu2,
              unitObl_join_four_shuffle ((vu1.join eu1).join lu1) ((vu2.join eu2).join lu2)
                (allFieldsUnit fs1) (allFieldsUnit fs2)]
  | succ d' ih =>
    intro a b hwfb
    cases a with
    | mk vt1 et1 lt1 vu1 eu1 lu1 fs1 =>
      cases b with
      | mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
        rcases hwfb with ⟨hnd2, hwff2⟩
        have hFieldsT :
            allFieldsTaint (mergeFieldsFCDirect d' fs1 fs2) =
              (allFieldsTaint fs1).join (allFieldsTaint fs2) := by
          apply taint_le_antisymm
          · simp only [mergeFieldsFCDirect, allFieldsTaint_append, capFieldsFC_totalTaint_eq]
            apply taint_join_lub.mpr
            constructor
            · clear hnd2
              induction fs1 with
              | nil => simp [mergeLeftFCDirect, allFieldsTaint, taint_clean_le]
              | cons hd tl ihtl =>
                rcases hd with ⟨k, v1⟩
                simp only [mergeLeftFCDirect, allFieldsTaint]
                apply taint_join_lub.mpr
                constructor
                · cases hlk : lookupField fs2 k with
                  | none =>
                    rw [capDepthFC_totalTaint_eq]
                    exact taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _)
                  | some v2 =>
                    have hwfv2 := wfMapFields_lookup hwff2 hlk
                    rw [(ih v1 v2 hwfv2).1]
                    exact taint_join_mono (taint_le_join_left _ _)
                      (lookupField_totalTaint_le fs2 k v2 hlk)
                · exact taint_le_trans ihtl
                    (taint_join_mono (taint_le_join_right _ _) (taint_le_refl _))
            · exact taint_le_trans (filterFresh_allFieldsTaint_le fs1 fs2)
                (taint_le_join_right _ _)
          · apply taint_join_lub.mpr
            constructor
            · simp only [mergeFieldsFCDirect, allFieldsTaint_append]
              apply taint_le_trans _ (taint_le_join_left _ _)
              clear hnd2
              induction fs1 with
              | nil => simp [allFieldsTaint, taint_clean_le]
              | cons hd tl ihtl =>
                rcases hd with ⟨k, v1⟩
                simp only [mergeLeftFCDirect, allFieldsTaint]
                apply taint_join_mono _ ihtl
                cases hlk : lookupField fs2 k with
                | none =>
                  rw [capDepthFC_totalTaint_eq]
                  exact taint_le_refl _
                | some v2 =>
                  have hwfv2 := wfMapFields_lookup hwff2 hlk
                  rw [(ih v1 v2 hwfv2).1]
                  exact taint_le_join_left _ _
            · have hMemBound : ∀ k v2, (k, v2) ∈ fs2 →
                  v2.totalTaint ≤ allFieldsTaint (mergeFieldsFCDirect d' fs1 fs2) := by
                intro k v2 hmem2
                simp only [mergeFieldsFCDirect, allFieldsTaint_append, capFieldsFC_totalTaint_eq]
                cases hkey : hasFieldKey fs1 k with
                | false =>
                  have hfresh := mem_filterFresh_of_not_hasFieldKey hmem2 hkey
                  exact taint_le_trans (mem_allFieldsTaint_le hfresh) (taint_le_join_right _ _)
                | true =>
                  rcases hasFieldKey_true_exists_mem hkey with ⟨v1, hmem1⟩
                  have hlk : lookupField fs2 k = some v2 :=
                    lookupField_of_noDupKeys_mem hnd2 hmem2
                  have hwfv2 := wfMapFields_lookup hwff2 hlk
                  have hml := mergeLeftFCDirect_mem (d := d') (fs2 := fs2) hmem1
                  rw [hlk] at hml
                  have hle1 := mem_allFieldsTaint_le hml
                  rw [(ih v1 v2 hwfv2).1] at hle1
                  exact taint_le_trans (taint_le_join_right _ _)
                    (taint_le_trans hle1 (taint_le_join_left _ _))
              have hLift : ∀ l, (∀ k v, (k, v) ∈ l → v.totalTaint ≤ allFieldsTaint (mergeFieldsFCDirect d' fs1 fs2)) →
                  allFieldsTaint l ≤ allFieldsTaint (mergeFieldsFCDirect d' fs1 fs2) := by
                intro l hl
                induction l with
                | nil => exact taint_clean_le _
                | cons hd tl ihtl =>
                  rcases hd with ⟨k0, v0⟩
                  simp only [allFieldsTaint]
                  exact taint_join_lub.mpr
                    ⟨hl k0 v0 List.mem_cons_self,
                     ihtl (fun k v hm => hl k v (List.mem_cons_of_mem _ hm))⟩
              exact hLift fs2 hMemBound
        have hFieldsU :
            allFieldsUnit (mergeFieldsFCDirect d' fs1 fs2) =
              (allFieldsUnit fs1).join (allFieldsUnit fs2) := by
          clear hFieldsT
          apply unitObl_le_antisymm
          · simp only [mergeFieldsFCDirect, allFieldsUnit_append, capFieldsFC_totalUnit_eq]
            apply unitObl_join_lub.mpr
            constructor
            · clear hnd2
              induction fs1 with
              | nil => simp [mergeLeftFCDirect, allFieldsUnit, unitObl_none_le]
              | cons hd tl ihtl =>
                rcases hd with ⟨k, v1⟩
                simp only [mergeLeftFCDirect, allFieldsUnit]
                apply unitObl_join_lub.mpr
                constructor
                · cases hlk : lookupField fs2 k with
                  | none =>
                    rw [capDepthFC_totalUnit_eq]
                    exact unitObl_le_trans (unitObl_le_join_left _ _) (unitObl_le_join_left _ _)
                  | some v2 =>
                    have hwfv2 := wfMapFields_lookup hwff2 hlk
                    rw [(ih v1 v2 hwfv2).2]
                    exact unitObl_join_mono (unitObl_le_join_left _ _)
                      (lookupField_totalUnit_le fs2 k v2 hlk)
                · exact unitObl_le_trans ihtl
                    (unitObl_join_mono (unitObl_le_join_right _ _) (unitObl_le_refl _))
            · exact unitObl_le_trans (filterFresh_allFieldsUnit_le fs1 fs2)
                (unitObl_le_join_right _ _)
          · apply unitObl_join_lub.mpr
            constructor
            · simp only [mergeFieldsFCDirect, allFieldsUnit_append]
              apply unitObl_le_trans _ (unitObl_le_join_left _ _)
              clear hnd2
              induction fs1 with
              | nil => simp [allFieldsUnit, unitObl_none_le]
              | cons hd tl ihtl =>
                rcases hd with ⟨k, v1⟩
                simp only [mergeLeftFCDirect, allFieldsUnit]
                apply unitObl_join_mono _ ihtl
                cases hlk : lookupField fs2 k with
                | none =>
                  rw [capDepthFC_totalUnit_eq]
                  exact unitObl_le_refl _
                | some v2 =>
                  have hwfv2 := wfMapFields_lookup hwff2 hlk
                  rw [(ih v1 v2 hwfv2).2]
                  exact unitObl_le_join_left _ _
            · have hMemBound : ∀ k v2, (k, v2) ∈ fs2 →
                  v2.totalUnit ≤ allFieldsUnit (mergeFieldsFCDirect d' fs1 fs2) := by
                intro k v2 hmem2
                simp only [mergeFieldsFCDirect, allFieldsUnit_append, capFieldsFC_totalUnit_eq]
                cases hkey : hasFieldKey fs1 k with
                | false =>
                  have hfresh := mem_filterFresh_of_not_hasFieldKey hmem2 hkey
                  exact unitObl_le_trans (mem_allFieldsUnit_le hfresh) (unitObl_le_join_right _ _)
                | true =>
                  rcases hasFieldKey_true_exists_mem hkey with ⟨v1, hmem1⟩
                  have hlk : lookupField fs2 k = some v2 :=
                    lookupField_of_noDupKeys_mem hnd2 hmem2
                  have hwfv2 := wfMapFields_lookup hwff2 hlk
                  have hml := mergeLeftFCDirect_mem (d := d') (fs2 := fs2) hmem1
                  rw [hlk] at hml
                  have hle1 := mem_allFieldsUnit_le hml
                  rw [(ih v1 v2 hwfv2).2] at hle1
                  exact unitObl_le_trans (unitObl_le_join_right _ _)
                    (unitObl_le_trans hle1 (unitObl_le_join_left _ _))
              have hLift : ∀ l, (∀ k v, (k, v) ∈ l → v.totalUnit ≤ allFieldsUnit (mergeFieldsFCDirect d' fs1 fs2)) →
                  allFieldsUnit l ≤ allFieldsUnit (mergeFieldsFCDirect d' fs1 fs2) := by
                intro l hl
                induction l with
                | nil => exact unitObl_none_le _
                | cons hd tl ihtl =>
                  rcases hd with ⟨k0, v0⟩
                  simp only [allFieldsUnit]
                  exact unitObl_join_lub.mpr
                    ⟨hl k0 v0 List.mem_cons_self,
                     ihtl (fun k v hm => hl k v (List.mem_cons_of_mem _ hm))⟩
              exact hLift fs2 hMemBound
        constructor
        · simp only [mergeTreeFCDirect, FacetTree.totalTaint, hFieldsT]
          rw [taint_join_four_shuffle vt1 vt2 et1 et2,
              taint_join_four_shuffle (vt1.join et1) (vt2.join et2) lt1 lt2,
              taint_join_four_shuffle ((vt1.join et1).join lt1) ((vt2.join et2).join lt2)
                (allFieldsTaint fs1) (allFieldsTaint fs2)]
        · simp only [mergeTreeFCDirect, FacetTree.totalUnit, hFieldsU]
          rw [unitObl_join_four_shuffle vu1 vu2 eu1 eu2,
              unitObl_join_four_shuffle (vu1.join eu1) (vu2.join eu2) lu1 lu2,
              unitObl_join_four_shuffle ((vu1.join eu1).join lu1) ((vu2.join eu2).join lu2)
                (allFieldsUnit fs1) (allFieldsUnit fs2)]

theorem mergeTreeFCDirect_totalTaint_eq (d : Nat) (a b : FacetTree) (hwfb : WFMapTree b) :
    (mergeTreeFCDirect d a b).totalTaint = a.totalTaint.join b.totalTaint :=
  (mergeTreeFCDirect_total_conserved d a b hwfb).1

theorem mergeTreeFCDirect_totalUnit_eq (d : Nat) (a b : FacetTree) (hwfb : WFMapTree b) :
    (mergeTreeFCDirect d a b).totalUnit = a.totalUnit.join b.totalUnit :=
  (mergeTreeFCDirect_total_conserved d a b hwfb).2

/-! ### 3.3 Fail-Closed `EnvMap` Serialization Round-Trip (`storeEnvFC` / `loadEnvFC`) -/

/-- Models `store_env_field_facets` (`static_taint_pure_ext.zed:270`) +
    `load_env_field_facets` (`static_taint_tables.zed:226`) fixed to hoist
    deep obligations at `depth = 0` into the parent entry instead of dropping
    keys beyond `MAX_DEPTH = 4`. -/
structure FlatEnvEntry where
  valTaint  : Taint
  elemTaint : Taint
  lamTaint  : Taint
  valUnit   : UnitObl
  elemUnit  : UnitObl
  lamUnit   : UnitObl
  childKeys : List FieldId
  deriving DecidableEq, Repr

/-- Flat path-keyed environment map (`List FieldId → Option FlatEnvEntry`),
    mirroring `@fields:pfx`, `@field:pfx.fnm`, `@field_lt:pfx.fnm` in `EnvMap`. -/
abbrev FlatEnv := List (List FieldId × FlatEnvEntry)

def flatEnvLookup : FlatEnv → List FieldId → Option FlatEnvEntry
  | [], _ => none
  | (p, e) :: rest, q => if p = q then some e else flatEnvLookup rest q

def flatEnvSet (env : FlatEnv) (p : List FieldId) (e : FlatEnvEntry) : FlatEnv :=
  (p, e) :: env

theorem flatEnvLookup_set_same (env : FlatEnv) (p : List FieldId) (e : FlatEnvEntry) :
    flatEnvLookup (flatEnvSet env p e) p = some e := by
  simp [flatEnvSet, flatEnvLookup]

theorem flatEnvLookup_set_other (env : FlatEnv) (p q : List FieldId) (e : FlatEnvEntry)
    (hne : p ≠ q) :
    flatEnvLookup (flatEnvSet env p e) q = flatEnvLookup env q := by
  simp [flatEnvSet, flatEnvLookup, hne]

/- Fail-closed recursive serializer into `FlatEnv` at depth cap `d`:
   at `d = 0`, hoists `allFieldsTaint fs` and `allFieldsUnit fs` into the
   stored `valTaint` / `valUnit` with `childKeys := []`. -/
mutual
  /-- Serialize a `FacetTree` into `FlatEnv` with fail-closed hoisting at depth `d`. -/
  def storeEnvFC (d : Nat) (pfx : List FieldId) (t : FacetTree) (env : FlatEnv) : FlatEnv :=
    match d, t with
    | 0, .mk vt et lt vu eu lu fs =>
      flatEnvSet env pfx
        ⟨vt.join (allFieldsTaint fs), et, lt, vu.join (allFieldsUnit fs), eu, lu, []⟩
    | d' + 1, .mk vt et lt vu eu lu fs =>
      let env1 := storeFieldsEnvFC d' pfx fs env
      flatEnvSet env1 pfx ⟨vt, et, lt, vu, eu, lu, fs.map Prod.fst⟩

  /-- Serialize a list of field entries into `FlatEnv`. -/
  def storeFieldsEnvFC (d : Nat) (pfx : List FieldId) :
      List (FieldId × FacetTree) → FlatEnv → FlatEnv
    | [], env => env
    | (k, v) :: rest, env =>
      let env1 := storeFieldsEnvFC d pfx rest env
      storeEnvFC d (pfx ++ [k]) v env1
end

/- Fail-closed recursive deserializer from `FlatEnv` at depth cap `d`. -/
mutual
  /-- Deserialize a `FacetTree` from `FlatEnv` at depth cap `d`. -/
  def loadEnvFC : Nat → List FieldId → FlatEnv → FacetTree
    | 0, pfx, env =>
      match flatEnvLookup env pfx with
      | none => FacetTree.empty
      | some e => .mk e.valTaint e.elemTaint e.lamTaint e.valUnit e.elemUnit e.lamUnit []
    | d' + 1, pfx, env =>
      match flatEnvLookup env pfx with
      | none => FacetTree.empty
      | some e =>
        .mk e.valTaint e.elemTaint e.lamTaint e.valUnit e.elemUnit e.lamUnit
            (loadFieldsEnvFC d' pfx e.childKeys env)

  /-- Deserialize a list of child keys from `FlatEnv`. -/
  def loadFieldsEnvFC (d : Nat) (pfx : List FieldId) :
      List FieldId → FlatEnv → List (FieldId × FacetTree)
    | [], _ => []
    | k :: rest, env =>
      (k, loadEnvFC d (pfx ++ [k]) env) :: loadFieldsEnvFC d pfx rest env
end

def isPrefixOf (p q : List FieldId) : Prop := ∃ suf, q = p ++ suf

theorem list_append_ne_of_head_ne {pfx : List FieldId} {k1 k2 : FieldId} {s1 s2 : List FieldId}
    (hne : k1 ≠ k2) : pfx ++ [k1] ++ s1 ≠ pfx ++ [k2] ++ s2 := by
  intro h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have h1 := List.append_cancel_left h
  simp only [List.cons.injEq] at h1
  exact hne h1.1

theorem storeEnvFC_preserves_other :
    (∀ (d : Nat) (pfx q : List FieldId) (t : FacetTree) (env : FlatEnv),
      ¬ isPrefixOf pfx q →
      flatEnvLookup (storeEnvFC d pfx t env) q = flatEnvLookup env q) ∧
    (∀ (d : Nat) (pfx q : List FieldId) (fs : List (FieldId × FacetTree)) (env : FlatEnv),
      (∀ k, hasFieldKey fs k = true → ¬ isPrefixOf (pfx ++ [k]) q) →
      flatEnvLookup (storeFieldsEnvFC d pfx fs env) q = flatEnvLookup env q) := by
  suffices h :
      ∀ (d : Nat),
      (∀ (t : FacetTree) (pfx q : List FieldId) (env : FlatEnv),
        ¬ isPrefixOf pfx q →
        flatEnvLookup (storeEnvFC d pfx t env) q = flatEnvLookup env q) ∧
      (∀ (fs : List (FieldId × FacetTree)) (pfx q : List FieldId) (env : FlatEnv),
        (∀ k, hasFieldKey fs k = true → ¬ isPrefixOf (pfx ++ [k]) q) →
        flatEnvLookup (storeFieldsEnvFC d pfx fs env) q = flatEnvLookup env q) by
    exact ⟨fun d pfx q t env hnp => (h d).1 t pfx q env hnp,
           fun d pfx q fs env hnp => (h d).2 fs pfx q env hnp⟩
  intro d
  induction d with
  | zero =>
    constructor
    · intro t pfx q env hnp
      cases t
      simp only [storeEnvFC]
      have hne : pfx ≠ q := fun heq => hnp ⟨[], by simp [heq]⟩
      exact flatEnvLookup_set_other env pfx q _ hne
    · intro fs pfx q env hnp
      induction fs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩
        simp only [storeFieldsEnvFC]
        have hnpk : ¬ isPrefixOf (pfx ++ [k]) q := hnp k (by simp [hasFieldKey])
        have hne : pfx ++ [k] ≠ q := fun heq => hnpk ⟨[], by simp [heq]⟩
        cases v
        simp only [storeEnvFC]
        rw [flatEnvLookup_set_other _ _ _ _ hne]
        apply ih
        intro k' hk'
        apply hnp k'
        simp only [hasFieldKey]
        by_cases hkk' : k = k' <;> simp [hkk', hk']
  | succ d' ih =>
    constructor
    · intro t pfx q env hnp
      cases t with
      | mk vt et lt vu eu lu fs =>
        simp only [storeEnvFC]
        have hne : pfx ≠ q := fun heq => hnp ⟨[], by simp [heq]⟩
        rw [flatEnvLookup_set_other _ _ _ _ hne]
        apply ih.2 fs pfx q env
        intro k _ ⟨suf, hsuf⟩
        exact hnp ⟨k :: suf, by simpa [List.append_assoc] using hsuf⟩
    · intro fs pfx q env hnp
      induction fs with
      | nil => rfl
      | cons hd tl ihtl =>
        rcases hd with ⟨k, v⟩
        simp only [storeFieldsEnvFC]
        have hnpk : ¬ isPrefixOf (pfx ++ [k]) q := hnp k (by simp [hasFieldKey])
        have h1 : flatEnvLookup (storeEnvFC (d' + 1) (pfx ++ [k]) v (storeFieldsEnvFC (d' + 1) pfx tl env)) q =
            flatEnvLookup (storeFieldsEnvFC (d' + 1) pfx tl env) q := by
          cases v with
          | mk vt et lt vu eu lu vfs =>
            simp only [storeEnvFC]
            have hne : pfx ++ [k] ≠ q := fun heq => hnpk ⟨[], by simp [heq]⟩
            rw [flatEnvLookup_set_other _ _ _ _ hne]
            apply ih.2 vfs (pfx ++ [k]) q _
            intro k' _ ⟨suf, hsuf⟩
            exact hnpk ⟨k' :: suf, by simpa [List.append_assoc] using hsuf⟩
        rw [h1]
        apply ihtl
        intro k' hk'
        apply hnp k'
        simp only [hasFieldKey]
        by_cases hkk' : k = k' <;> simp [hkk', hk']

theorem loadEnvFC_eq_of_prefix_agree :
    ∀ (d : Nat) (pfx : List FieldId) (e1 e2 : FlatEnv),
      (∀ q, isPrefixOf pfx q → flatEnvLookup e1 q = flatEnvLookup e2 q) →
      loadEnvFC d pfx e1 = loadEnvFC d pfx e2 := by
  intro d
  induction d with
  | zero =>
    intro pfx e1 e2 hag
    have h0 := hag pfx ⟨[], by simp⟩
    simp [loadEnvFC, h0]
  | succ d' ih =>
    intro pfx e1 e2 hag
    have h0 := hag pfx ⟨[], by simp⟩
    simp only [loadEnvFC, h0]
    cases flatEnvLookup e2 pfx with
    | none => rfl
    | some entry =>
      dsimp only
      congr 1
      have hlist : ∀ ks, loadFieldsEnvFC d' pfx ks e1 = loadFieldsEnvFC d' pfx ks e2 := by
        intro ks
        induction ks with
        | nil => simp [loadFieldsEnvFC]
        | cons k rest ihr =>
          simp only [loadFieldsEnvFC, ihr]
          congr 2
          apply ih (pfx ++ [k]) e1 e2
          intro q ⟨suf, hsuf⟩
          exact hag q ⟨k :: suf, by simpa [List.append_assoc] using hsuf⟩
      exact hlist entry.childKeys

/-- Exact round-trip theorem: storing any well-formed `FacetTree` `t` into `FlatEnv`
    at depth cap `d` and loading it back yields **exactly** `capDepthFC d t`,
    preserving `totalTaint` and `totalUnit` identically at ANY nesting depth > 4! -/
theorem loadEnvFC_storeEnvFC_eq (d : Nat) :
    ∀ (t : FacetTree) (pfx : List FieldId) (env : FlatEnv),
      WFMapTree t →
      loadEnvFC d pfx (storeEnvFC d pfx t env) = capDepthFC d t := by
  induction d with
  | zero =>
    intro t pfx env _
    cases t
    simp [storeEnvFC, loadEnvFC, flatEnvLookup_set_same, capDepthFC]
  | succ d' ih =>
    intro t pfx env hwf
    cases t with
    | mk vt et lt vu eu lu fs =>
      rcases hwf with ⟨hnd, hwff⟩
      simp only [storeEnvFC, loadEnvFC, flatEnvLookup_set_same, capDepthFC]
      congr 1
      have hDropRoot :
          loadFieldsEnvFC d' pfx (fs.map Prod.fst)
            (flatEnvSet (storeFieldsEnvFC d' pfx fs env) pfx
              ⟨vt, et, lt, vu, eu, lu, fs.map Prod.fst⟩) =
          loadFieldsEnvFC d' pfx (fs.map Prod.fst) (storeFieldsEnvFC d' pfx fs env) := by
        have hEach : ∀ ks,
            loadFieldsEnvFC d' pfx ks
              (flatEnvSet (storeFieldsEnvFC d' pfx fs env) pfx
                ⟨vt, et, lt, vu, eu, lu, fs.map Prod.fst⟩) =
            loadFieldsEnvFC d' pfx ks (storeFieldsEnvFC d' pfx fs env) := by
          intro ks
          induction ks with
          | nil => simp [loadFieldsEnvFC]
          | cons k rest ihr =>
            simp only [loadFieldsEnvFC, ihr]
            congr 2
            apply loadEnvFC_eq_of_prefix_agree
            intro q ⟨suf, hsuf⟩
            have hne : pfx ≠ q := by
              intro heq
              subst heq
              have hlen := congrArg List.length hsuf
              simp at hlen
            exact flatEnvLookup_set_other _ _ _ _ hne
        exact hEach (fs.map Prod.fst)
      rw [hDropRoot]
      clear hDropRoot
      induction fs with
      | nil => simp [loadFieldsEnvFC, capFieldsFC]
      | cons hd tl ihtl =>
        rcases hd with ⟨k, v⟩
        rcases hnd with ⟨hfresh, hndtl⟩
        rcases hwff with ⟨hwfv, hwftl⟩
        simp only [List.map, loadFieldsEnvFC, storeFieldsEnvFC, capFieldsFC]
        congr 1
        · congr 1
          exact ih v (pfx ++ [k]) (storeFieldsEnvFC d' pfx tl env) hwfv
        · have hPres :
              loadFieldsEnvFC d' pfx (tl.map Prod.fst)
                (storeEnvFC d' (pfx ++ [k]) v (storeFieldsEnvFC d' pfx tl env)) =
              loadFieldsEnvFC d' pfx (tl.map Prod.fst) (storeFieldsEnvFC d' pfx tl env) := by
            have hEach : ∀ l, hasFieldKey l k = false →
                loadFieldsEnvFC d' pfx (l.map Prod.fst)
                  (storeEnvFC d' (pfx ++ [k]) v (storeFieldsEnvFC d' pfx tl env)) =
                loadFieldsEnvFC d' pfx (l.map Prod.fst) (storeFieldsEnvFC d' pfx tl env) := by
              intro l hl
              induction l with
              | nil => simp [loadFieldsEnvFC]
              | cons hd' tl' ihl' =>
                rcases hd' with ⟨k', v'⟩
                simp only [hasFieldKey] at hl
                have hkk' : k' ≠ k := by
                  intro heq; subst heq; simp at hl
                simp only [hkk', ↓reduceIte] at hl
                simp only [List.map, loadFieldsEnvFC, ihl' hl]
                congr 2
                apply loadEnvFC_eq_of_prefix_agree
                intro q ⟨suf, hsuf⟩
                apply storeEnvFC_preserves_other.1
                intro ⟨suf2, hsuf2⟩
                have hcontra := hsuf2.symm.trans hsuf
                exact list_append_ne_of_head_ne (Ne.symm hkk') hcontra
            exact hEach tl hfresh
          rw [hPres]
          exact ihtl hndtl hwftl

theorem loadEnvFC_storeEnvFC_totalTaint_eq (d : Nat) (t : FacetTree) (pfx : List FieldId)
    (env : FlatEnv) (hwf : WFMapTree t) :
    (loadEnvFC d pfx (storeEnvFC d pfx t env)).totalTaint = t.totalTaint := by
  rw [loadEnvFC_storeEnvFC_eq d t pfx env hwf, capDepthFC_totalTaint_eq]

theorem loadEnvFC_storeEnvFC_totalUnit_eq (d : Nat) (t : FacetTree) (pfx : List FieldId)
    (env : FlatEnv) (hwf : WFMapTree t) :
    (loadEnvFC d pfx (storeEnvFC d pfx t env)).totalUnit = t.totalUnit := by
  rw [loadEnvFC_storeEnvFC_eq d t pfx env hwf, capDepthFC_totalUnit_eq]


/-! ## 4. Fail-Closed Field Projection & Arbitrary-Depth Path Dominance -/

/-- Raises the scalar `(valTaint, elemTaint, lamTaint, valUnit, elemUnit, lamUnit)`
    of a `FacetTree` by an ancestor obligation `(vt, vu)` while keeping `fields`. -/
def FacetTree.liftScalar (vt : Taint) (vu : UnitObl) : FacetTree → FacetTree
  | .mk v e l vu' eu' lu' fs =>
    .mk (vt.join v) (vt.join e) (vt.join l) (vu.join vu') (vu.join eu') (vu.join lu') fs

theorem liftScalar_totalTaint (vt : Taint) (vu : UnitObl) (t : FacetTree) :
    (t.liftScalar vt vu).totalTaint = vt.join t.totalTaint := by
  cases t with
  | mk v e l vu' eu' lu' fs =>
    simp only [FacetTree.liftScalar, FacetTree.totalTaint]
    rw [taint_join_four_shuffle vt v vt e, taint_join_idemp,
        taint_join_four_shuffle vt (v.join e) vt l, taint_join_idemp,
        taint_join_assoc]

theorem liftScalar_totalUnit (vt : Taint) (vu : UnitObl) (t : FacetTree) :
    (t.liftScalar vt vu).totalUnit = vu.join t.totalUnit := by
  cases t with
  | mk v e l vu' eu' lu' fs =>
    simp only [FacetTree.liftScalar, FacetTree.totalUnit]
    rw [unitObl_join_four_shuffle vu vu' vu eu', unitObl_join_idemp,
        unitObl_join_four_shuffle vu (vu'.join eu') vu lu', unitObl_join_idemp,
        unitObl_join_assoc]

/-- Fail-closed `#field` projection mirroring `combine_field_res` in
    `static_taint_infer_aux.zed:188`:
    - If `f` is present in `rr.fields`, returns the field subtree with `rr.valTaint`
      and `rr.valUnit` propagated downward.
    - If `f` is absent (e.g., hoisted at depth cap `d` or untracked field),
      returns a flat `FacetTree` carrying `rr.valTaint` and `rr.valUnit`
      (which already absorbed all nested obligations below depth `d`!). -/
def combineFieldResFC (rr : FacetTree) (f : FieldId) : FacetTree :=
  match lookupField rr.fields f with
  | some sub => sub.liftScalar rr.valTaint rr.valUnit
  | none     => .mk rr.valTaint rr.valTaint rr.valTaint rr.valUnit rr.valUnit rr.valUnit []

/-- Iterated fail-closed field projection along an arbitrary-length path
    `p = [f₁, f₂, ..., fₙ]` (supports arbitrary nesting depth `n > 4`). -/
def projectPathFC (t : FacetTree) : List FieldId → FacetTree
  | [] => t
  | f :: rest => projectPathFC (combineFieldResFC t f) rest

theorem combineFieldResFC_totalTaint_le (rr : FacetTree) (f : FieldId) :
    (combineFieldResFC rr f).totalTaint ≤ rr.totalTaint := by
  simp only [combineFieldResFC]
  cases hlk : lookupField rr.fields f with
  | none =>
    simp only [FacetTree.totalTaint, allFieldsTaint, taint_join_idemp, taint_join_clean_right]
    exact valTaint_le_totalTaint rr
  | some sub =>
    rw [liftScalar_totalTaint]
    exact taint_join_lub.mpr
      ⟨valTaint_le_totalTaint rr,
       taint_le_trans (lookupField_totalTaint_le rr.fields f sub hlk)
         (allFieldsTaint_le_totalTaint rr)⟩

theorem combineFieldResFC_totalUnit_le (rr : FacetTree) (f : FieldId) :
    (combineFieldResFC rr f).totalUnit ≤ rr.totalUnit := by
  simp only [combineFieldResFC]
  cases hlk : lookupField rr.fields f with
  | none =>
    simp only [FacetTree.totalUnit, allFieldsUnit, unitObl_join_idemp, unitObl_join_none_right]
    exact valUnit_le_totalUnit rr
  | some sub =>
    rw [liftScalar_totalUnit]
    exact unitObl_join_lub.mpr
      ⟨valUnit_le_totalUnit rr,
       unitObl_le_trans (lookupField_totalUnit_le rr.fields f sub hlk)
         (allFieldsUnit_le_totalUnit rr)⟩

theorem projectPathFC_totalTaint_le :
    ∀ (p : List FieldId) (t : FacetTree), (projectPathFC t p).totalTaint ≤ t.totalTaint
  | [], _ => taint_le_refl _
  | f :: rest, t =>
    taint_le_trans (projectPathFC_totalTaint_le rest (combineFieldResFC t f))
      (combineFieldResFC_totalTaint_le t f)

theorem projectPathFC_totalUnit_le :
    ∀ (p : List FieldId) (t : FacetTree), (projectPathFC t p).totalUnit ≤ t.totalUnit
  | [], _ => unitObl_le_refl _
  | f :: rest, t =>
    unitObl_le_trans (projectPathFC_totalUnit_le rest (combineFieldResFC t f))
      (combineFieldResFC_totalUnit_le t f)

theorem projectPathFC_flat_totalTaint (vt et lt : Taint) (vu eu lu : UnitObl) :
    ∀ (p : List FieldId), p ≠ [] →
      (projectPathFC (.mk vt et lt vu eu lu []) p).totalTaint = vt
  | [], h => absurd rfl h
  | f :: rest, _ => by
    simp only [projectPathFC, combineFieldResFC, FacetTree.fields, lookupField,
               FacetTree.valTaint, FacetTree.valUnit]
    cases rest with
    | nil => simp [projectPathFC, FacetTree.totalTaint, allFieldsTaint, taint_join_idemp,
                   taint_join_clean_right]
    | cons f2 r2 =>
      exact projectPathFC_flat_totalTaint vt vt vt vu vu vu (f2 :: r2) (List.cons_ne_nil _ _)

theorem projectPathFC_flat_totalUnit (vt et lt : Taint) (vu eu lu : UnitObl) :
    ∀ (p : List FieldId), p ≠ [] →
      (projectPathFC (.mk vt et lt vu eu lu []) p).totalUnit = vu
  | [], h => absurd rfl h
  | f :: rest, _ => by
    simp only [projectPathFC, combineFieldResFC, FacetTree.fields, lookupField,
               FacetTree.valTaint, FacetTree.valUnit]
    cases rest with
    | nil => simp [projectPathFC, FacetTree.totalUnit, allFieldsUnit, unitObl_join_idemp,
                   unitObl_join_none_right]
    | cons f2 r2 =>
      exact projectPathFC_flat_totalUnit vt vt vt vu vu vu (f2 :: r2) (List.cons_ne_nil _ _)

theorem projectPathFC_liftScalar_totalTaint :
    ∀ (p : List FieldId) (vt : Taint) (vu : UnitObl) (t : FacetTree),
      (projectPathFC (t.liftScalar vt vu) p).totalTaint = vt.join (projectPathFC t p).totalTaint
  | [], vt, vu, t => by
    simp [projectPathFC, liftScalar_totalTaint]
  | f :: rest, vt, vu, t => by
    cases t with
    | mk v e l vu' eu' lu' fs =>
      simp only [projectPathFC, combineFieldResFC, FacetTree.liftScalar,
                 FacetTree.fields, FacetTree.valTaint, FacetTree.valUnit]
      cases hlk : lookupField fs f with
      | none =>
        cases rest with
        | nil =>
          simp [projectPathFC, FacetTree.totalTaint, allFieldsTaint, taint_join_idemp,
                taint_join_clean_right]
        | cons f2 r2 =>
          rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
              projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _)]
      | some sub =>
        dsimp only
        have hcomp : sub.liftScalar (vt.join v) (vu.join vu') =
            (sub.liftScalar v vu').liftScalar vt vu := by
          cases sub
          simp [FacetTree.liftScalar, taint_join_assoc, unitObl_join_assoc]
        simpa only [FacetTree.liftScalar] using
          (congrArg (fun x => (projectPathFC x rest).totalTaint) hcomp).trans
            (projectPathFC_liftScalar_totalTaint rest vt vu (sub.liftScalar v vu'))

theorem projectPathFC_liftScalar_totalUnit :
    ∀ (p : List FieldId) (vt : Taint) (vu : UnitObl) (t : FacetTree),
      (projectPathFC (t.liftScalar vt vu) p).totalUnit = vu.join (projectPathFC t p).totalUnit
  | [], vt, vu, t => by
    simp [projectPathFC, liftScalar_totalUnit]
  | f :: rest, vt, vu, t => by
    cases t with
    | mk v e l vu' eu' lu' fs =>
      simp only [projectPathFC, combineFieldResFC, FacetTree.liftScalar,
                 FacetTree.fields, FacetTree.valTaint, FacetTree.valUnit]
      cases hlk : lookupField fs f with
      | none =>
        cases rest with
        | nil =>
          simp [projectPathFC, FacetTree.totalUnit, allFieldsUnit, unitObl_join_idemp,
                unitObl_join_none_right]
        | cons f2 r2 =>
          rw [projectPathFC_flat_totalUnit _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
              projectPathFC_flat_totalUnit _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _)]
      | some sub =>
        dsimp only
        have hcomp : sub.liftScalar (vt.join v) (vu.join vu') =
            (sub.liftScalar v vu').liftScalar vt vu := by
          cases sub
          simp [FacetTree.liftScalar, taint_join_assoc, unitObl_join_assoc]
        simpa only [FacetTree.liftScalar] using
          (congrArg (fun x => (projectPathFC x rest).totalUnit) hcomp).trans
            (projectPathFC_liftScalar_totalUnit rest vt vu (sub.liftScalar v vu'))

theorem lookupField_capFieldsFC (d : Nat) :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId),
      lookupField (capFieldsFC d fs) f = (lookupField fs f).map (capDepthFC d)
  | [], _ => rfl
  | (k, v) :: rest, f => by
    simp only [capFieldsFC, lookupField]
    by_cases hk : k = f
    · simp [hk]
    · simp [hk, lookupField_capFieldsFC d rest f]

/-- Arbitrary-depth path dominance for `capDepthFC d`:
    For EVERY depth cap `d : Nat` (including `d = 4`), EVERY tree `t` of
    arbitrary depth `> d`, and EVERY field path `p` of arbitrary length
    (including `p.length > 4`), projecting `p` on `capDepthFC d t` ALWAYS
    dominates projecting `p` on `t` for BOTH secret taint AND unit obligations! -/
theorem projectPathFC_capDepthFC_dominates :
    ∀ (p : List FieldId) (d : Nat) (t : FacetTree),
      (projectPathFC t p).totalTaint ≤ (projectPathFC (capDepthFC d t) p).totalTaint ∧
      (projectPathFC t p).totalUnit  ≤ (projectPathFC (capDepthFC d t) p).totalUnit
  | [], d, t => by
    simp only [projectPathFC, capDepthFC_totalTaint_eq, capDepthFC_totalUnit_eq]
    exact ⟨taint_le_refl _, unitObl_le_refl _⟩
  | f :: rest, 0, t => by
    cases t with
    | mk vt et lt vu eu lu fs =>
      simp only [capDepthFC]
      rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _),
          projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _)]
      simp only [projectPathFC, combineFieldResFC, FacetTree.fields, FacetTree.valTaint,
                 FacetTree.valUnit]
      cases hlk : lookupField fs f with
      | none =>
        constructor
        · exact taint_le_trans
            (projectPathFC_totalTaint_le rest (.mk vt vt vt vu vu vu []))
            (by simp [FacetTree.totalTaint, allFieldsTaint, taint_join_idemp,
                      taint_join_clean_right, taint_le_join_left])
        · exact unitObl_le_trans
            (projectPathFC_totalUnit_le rest (.mk vt vt vt vu vu vu []))
            (by simp [FacetTree.totalUnit, allFieldsUnit, unitObl_join_idemp,
                      unitObl_join_none_right, unitObl_le_join_left])
      | some sub =>
        constructor
        · rw [projectPathFC_liftScalar_totalTaint]
          exact taint_join_mono (taint_le_refl _)
            (taint_le_trans (projectPathFC_totalTaint_le rest sub)
              (lookupField_totalTaint_le fs f sub hlk))
        · rw [projectPathFC_liftScalar_totalUnit]
          exact unitObl_join_mono (unitObl_le_refl _)
            (unitObl_le_trans (projectPathFC_totalUnit_le rest sub)
              (lookupField_totalUnit_le fs f sub hlk))
  | f :: rest, d' + 1, t => by
    cases t with
    | mk vt et lt vu eu lu fs =>
      simp only [capDepthFC, projectPathFC, combineFieldResFC, FacetTree.fields,
                 FacetTree.valTaint, FacetTree.valUnit, lookupField_capFieldsFC]
      cases hlk : lookupField fs f with
      | none =>
        simp only [Option.map]
        exact ⟨taint_le_refl _, unitObl_le_refl _⟩
      | some sub =>
        simp only [Option.map]
        rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalTaint,
            projectPathFC_liftScalar_totalUnit, projectPathFC_liftScalar_totalUnit]
        have ih := projectPathFC_capDepthFC_dominates rest d' sub
        exact ⟨taint_join_mono (taint_le_refl _) ih.1,
               unitObl_join_mono (unitObl_le_refl _) ih.2⟩

/-- Path-wise upper-bound refinement relation `TreePathLe a b`:
    `b` upper-bounds `a` on total taint, total unit, AND on every projected
    path `p` of arbitrary length! -/
def TreePathLe (a b : FacetTree) : Prop :=
  ∀ (p : List FieldId),
    (projectPathFC a p).totalTaint ≤ (projectPathFC b p).totalTaint ∧
    (projectPathFC a p).totalUnit  ≤ (projectPathFC b p).totalUnit

theorem treePathLe_refl (a : FacetTree) : TreePathLe a a :=
  fun _ => ⟨taint_le_refl _, unitObl_le_refl _⟩

theorem treePathLe_trans {a b c : FacetTree} (h1 : TreePathLe a b) (h2 : TreePathLe b c) :
    TreePathLe a c :=
  fun p => ⟨taint_le_trans (h1 p).1 (h2 p).1, unitObl_le_trans (h1 p).2 (h2 p).2⟩

theorem treePathLe_totalTaint {a b : FacetTree} (h : TreePathLe a b) :
    a.totalTaint ≤ b.totalTaint := (h []).1

theorem treePathLe_totalUnit {a b : FacetTree} (h : TreePathLe a b) :
    a.totalUnit ≤ b.totalUnit := (h []).2

theorem treePathLe_capDepthFC (d : Nat) (t : FacetTree) :
    TreePathLe t (capDepthFC d t) :=
  fun p => projectPathFC_capDepthFC_dominates p d t

theorem treePathLe_combineField {a b : FacetTree} (h : TreePathLe a b) (f : FieldId) :
    TreePathLe (combineFieldResFC a f) (combineFieldResFC b f) :=
  fun rest => h (f :: rest)

theorem lookupField_append (l1 l2 : List (FieldId × FacetTree)) (f : FieldId) :
    lookupField (l1 ++ l2) f =
      match lookupField l1 f with
      | some v => some v
      | none   => lookupField l2 f := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.cons_append, lookupField]
    by_cases hk : k = f
    · simp [hk]
    · simp [hk, ih]

theorem lookupField_mergeLeftFCDirect (d : Nat) :
    ∀ (fs1 fs2 : List (FieldId × FacetTree)) (f : FieldId),
      lookupField (mergeLeftFCDirect d fs1 fs2) f =
        (lookupField fs1 f).map (fun v1 =>
          match lookupField fs2 f with
          | none    => capDepthFC d v1
          | some v2 => mergeTreeFCDirect d v1 v2)
  | [], _, _ => by simp [mergeLeftFCDirect, lookupField]
  | (k, v1) :: rest, fs2, f => by
    simp only [mergeLeftFCDirect, lookupField]
    by_cases hk : k = f
    · subst hk; simp
    · simp [hk, lookupField_mergeLeftFCDirect d rest fs2 f]

theorem lookupField_filterFresh_of_none (fs1 : List (FieldId × FacetTree)) :
    ∀ (fs2 : List (FieldId × FacetTree)) (f : FieldId),
      lookupField fs1 f = none →
      lookupField (filterFreshFields fs1 fs2) f = lookupField fs2 f
  | [], _, _ => rfl
  | (k, v) :: rest, f, hnone => by
    simp only [filterFreshFields, lookupField]
    by_cases hkf : k = f
    · subst hkf
      have hf : hasFieldKey fs1 k = false :=
        (hasFieldKey_false_iff_lookup_none fs1 k).mpr hnone
      simp [hf, lookupField]
    · by_cases hk : hasFieldKey fs1 k
      · simp [hk, hkf, lookupField_filterFresh_of_none fs1 rest f hnone]
      · simp [hk, hkf, lookupField, lookupField_filterFresh_of_none fs1 rest f hnone]

/-- Path-wise dominance of `mergeTreeFCDirect d` over BOTH branches `a` and `b`
    for EVERY depth cap `d : Nat` and EVERY path `p` of arbitrary length (`> 4`)! -/
theorem treePathLe_mergeTreeFCDirect_both :
    ∀ (d : Nat) (a b : FacetTree),
      TreePathLe a (mergeTreeFCDirect d a b) ∧
      (WFMapTree b → TreePathLe b (mergeTreeFCDirect d a b)) := by
  intro d
  induction d with
  | zero =>
    intro a b
    cases a with
    | mk vt1 et1 lt1 vu1 eu1 lu1 fs1 =>
      cases b with
      | mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
        constructor
        · intro p
          cases p with
          | nil =>
            simp only [projectPathFC]
            have hcons := mergeTreeFCDirect_total_conserved 0
              (.mk vt1 et1 lt1 vu1 eu1 lu1 fs1) (.mk vt2 et2 lt2 vu2 eu2 lu2 fs2)
            -- Direct calculation at d = 0 (doesn't even need WFMapTree b!)
            have hT : (mergeTreeFCDirect 0 (.mk vt1 et1 lt1 vu1 eu1 lu1 fs1) (.mk vt2 et2 lt2 vu2 eu2 lu2 fs2)).totalTaint =
                (FacetTree.mk vt1 et1 lt1 vu1 eu1 lu1 fs1).totalTaint.join
                (FacetTree.mk vt2 et2 lt2 vu2 eu2 lu2 fs2).totalTaint := by
              simp only [mergeTreeFCDirect, FacetTree.totalTaint, allFieldsTaint, taint_join_clean_right]
              have h1 :
                  (((vt1.join vt2).join ((allFieldsTaint fs1).join (allFieldsTaint fs2))).join (et1.join et2)).join (lt1.join lt2) =
                  (((vt1.join vt2).join (et1.join et2)).join (lt1.join lt2)).join ((allFieldsTaint fs1).join (allFieldsTaint fs2)) := by
                rw [taint_join_assoc (vt1.join vt2) _ (et1.join et2),
                    taint_join_comm ((allFieldsTaint fs1).join (allFieldsTaint fs2)) (et1.join et2),
                    ← taint_join_assoc (vt1.join vt2) (et1.join et2),
                    taint_join_assoc ((vt1.join vt2).join (et1.join et2)) _ (lt1.join lt2),
                    taint_join_comm ((allFieldsTaint fs1).join (allFieldsTaint fs2)) (lt1.join lt2),
                    ← taint_join_assoc]
              rw [h1, taint_join_four_shuffle vt1 vt2 et1 et2,
                  taint_join_four_shuffle (vt1.join et1) (vt2.join et2) lt1 lt2,
                  taint_join_four_shuffle ((vt1.join et1).join lt1) ((vt2.join et2).join lt2)
                    (allFieldsTaint fs1) (allFieldsTaint fs2)]
            have hU : (mergeTreeFCDirect 0 (.mk vt1 et1 lt1 vu1 eu1 lu1 fs1) (.mk vt2 et2 lt2 vu2 eu2 lu2 fs2)).totalUnit =
                (FacetTree.mk vt1 et1 lt1 vu1 eu1 lu1 fs1).totalUnit.join
                (FacetTree.mk vt2 et2 lt2 vu2 eu2 lu2 fs2).totalUnit := by
              simp only [mergeTreeFCDirect, FacetTree.totalUnit, allFieldsUnit, unitObl_join_none_right]
              have h1 :
                  (((vu1.join vu2).join ((allFieldsUnit fs1).join (allFieldsUnit fs2))).join (eu1.join eu2)).join (lu1.join lu2) =
                  (((vu1.join vu2).join (eu1.join eu2)).join (lu1.join lu2)).join ((allFieldsUnit fs1).join (allFieldsUnit fs2)) := by
                rw [unitObl_join_assoc (vu1.join vu2) _ (eu1.join eu2),
                    unitObl_join_comm ((allFieldsUnit fs1).join (allFieldsUnit fs2)) (eu1.join eu2),
                    ← unitObl_join_assoc (vu1.join vu2) (eu1.join eu2),
                    unitObl_join_assoc ((vu1.join vu2).join (eu1.join eu2)) _ (lu1.join lu2),
                    unitObl_join_comm ((allFieldsUnit fs1).join (allFieldsUnit fs2)) (lu1.join lu2),
                    ← unitObl_join_assoc]
              rw [h1, unitObl_join_four_shuffle vu1 vu2 eu1 eu2,
                  unitObl_join_four_shuffle (vu1.join eu1) (vu2.join eu2) lu1 lu2,
                  unitObl_join_four_shuffle ((vu1.join eu1).join lu1) ((vu2.join eu2).join lu2)
                    (allFieldsUnit fs1) (allFieldsUnit fs2)]
            rw [hT, hU]
            exact ⟨taint_le_join_left _ _, unitObl_le_join_left _ _⟩
          | cons f rest =>
            simp only [mergeTreeFCDirect]
            rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _),
                projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _)]
            have hcap := projectPathFC_capDepthFC_dominates (f :: rest) 0 (.mk vt1 et1 lt1 vu1 eu1 lu1 fs1)
            simp only [capDepthFC] at hcap
            rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _),
                projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _)] at hcap
            exact ⟨taint_le_trans hcap.1 (taint_join_mono (taint_le_join_left _ _) (taint_le_join_left _ _)),
                   unitObl_le_trans hcap.2 (unitObl_join_mono (unitObl_le_join_left _ _) (unitObl_le_join_left _ _))⟩
        · intro hwfb p
          cases p with
          | nil =>
            simp only [projectPathFC]
            have hcons := mergeTreeFCDirect_total_conserved 0
              (.mk vt1 et1 lt1 vu1 eu1 lu1 fs1) (.mk vt2 et2 lt2 vu2 eu2 lu2 fs2) hwfb
            rw [hcons.1, hcons.2]
            exact ⟨taint_le_join_right _ _, unitObl_le_join_right _ _⟩
          | cons f rest =>
            simp only [mergeTreeFCDirect]
            rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _),
                projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _)]
            have hcap := projectPathFC_capDepthFC_dominates (f :: rest) 0 (.mk vt2 et2 lt2 vu2 eu2 lu2 fs2)
            simp only [capDepthFC] at hcap
            rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _),
                projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f :: rest) (List.cons_ne_nil _ _)] at hcap
            exact ⟨taint_le_trans hcap.1 (taint_join_mono (taint_le_join_right _ _) (taint_le_join_right _ _)),
                   unitObl_le_trans hcap.2 (unitObl_join_mono (unitObl_le_join_right _ _) (unitObl_le_join_right _ _))⟩
  | succ d' ih =>
    intro a b
    cases a with
    | mk vt1 et1 lt1 vu1 eu1 lu1 fs1 =>
      cases b with
      | mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
        constructor
        · intro p
          cases p with
          | nil =>
            simp only [projectPathFC, mergeTreeFCDirect, FacetTree.totalTaint, FacetTree.totalUnit]
            have hL : allFieldsTaint fs1 ≤ allFieldsTaint (mergeFieldsFCDirect d' fs1 fs2) := by
              simp only [mergeFieldsFCDirect, allFieldsTaint_append]
              apply taint_le_trans _ (taint_le_join_left _ _)
              induction fs1 with
              | nil => exact taint_clean_le _
              | cons hd tl ihtl =>
                rcases hd with ⟨k, v1⟩
                simp only [mergeLeftFCDirect, allFieldsTaint]
                apply taint_join_mono _ ihtl
                cases hlk : lookupField fs2 k with
                | none => rw [capDepthFC_totalTaint_eq]; exact taint_le_refl _
                | some v2 => exact ((ih v1 v2).1 []).1
            have hLU : allFieldsUnit fs1 ≤ allFieldsUnit (mergeFieldsFCDirect d' fs1 fs2) := by
              clear hL
              simp only [mergeFieldsFCDirect, allFieldsUnit_append]
              apply unitObl_le_trans _ (unitObl_le_join_left _ _)
              induction fs1 with
              | nil => exact unitObl_none_le _
              | cons hd tl ihtl =>
                rcases hd with ⟨k, v1⟩
                simp only [mergeLeftFCDirect, allFieldsUnit]
                apply unitObl_join_mono _ ihtl
                cases hlk : lookupField fs2 k with
                | none => rw [capDepthFC_totalUnit_eq]; exact unitObl_le_refl _
                | some v2 => exact ((ih v1 v2).1 []).2
            exact ⟨taint_join_mono
                     (taint_join_mono (taint_join_mono (taint_le_join_left _ _) (taint_le_join_left _ _))
                       (taint_le_join_left _ _)) hL,
                   unitObl_join_mono
                     (unitObl_join_mono (unitObl_join_mono (unitObl_le_join_left _ _) (unitObl_le_join_left _ _))
                       (unitObl_le_join_left _ _)) hLU⟩
          | cons f rest =>
            simp only [projectPathFC, mergeTreeFCDirect, combineFieldResFC, FacetTree.fields,
                       FacetTree.valTaint, FacetTree.valUnit, mergeFieldsFCDirect,
                       lookupField_append, lookupField_mergeLeftFCDirect]
            cases hlk1 : lookupField fs1 f with
            | none =>
              simp only [Option.map, lookupField_capFieldsFC,
                         lookupField_filterFresh_of_none fs1 fs2 f hlk1]
              cases hlk2 : lookupField fs2 f with
              | none =>
                cases rest with
                | nil =>
                  simp only [projectPathFC, FacetTree.totalTaint, FacetTree.totalUnit,
                             allFieldsTaint, allFieldsUnit, taint_join_idemp, taint_join_clean_right,
                             unitObl_join_idemp, unitObl_join_none_right]
                  exact ⟨taint_le_join_left _ _, unitObl_le_join_left _ _⟩
                | cons f2 r2 =>
                  rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _)]
                  exact ⟨taint_le_join_left _ _, unitObl_le_join_left _ _⟩
              | some v2 =>
                rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit]
                cases rest with
                | nil =>
                  simp only [projectPathFC, FacetTree.totalTaint, FacetTree.totalUnit,
                             allFieldsTaint, allFieldsUnit, taint_join_idemp, taint_join_clean_right,
                             unitObl_join_idemp, unitObl_join_none_right]
                  exact ⟨taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _),
                         unitObl_le_trans (unitObl_le_join_left _ _) (unitObl_le_join_left _ _)⟩
                | cons f2 r2 =>
                  rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _)]
                  exact ⟨taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _),
                         unitObl_le_trans (unitObl_le_join_left _ _) (unitObl_le_join_left _ _)⟩
            | some v1 =>
              simp only [Option.map]
              rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalTaint,
                  projectPathFC_liftScalar_totalUnit, projectPathFC_liftScalar_totalUnit]
              cases hlk2 : lookupField fs2 f with
              | none =>
                have hcap := projectPathFC_capDepthFC_dominates rest d' v1
                exact ⟨taint_join_mono (taint_le_join_left _ _) hcap.1,
                       unitObl_join_mono (unitObl_le_join_left _ _) hcap.2⟩
              | some v2 =>
                have hih := (ih v1 v2).1 rest
                exact ⟨taint_join_mono (taint_le_join_left _ _) hih.1,
                       unitObl_join_mono (unitObl_le_join_left _ _) hih.2⟩
        · intro hwfb p
          cases p with
          | nil =>
            simp only [projectPathFC]
            have hcons := mergeTreeFCDirect_total_conserved (d' + 1)
              (.mk vt1 et1 lt1 vu1 eu1 lu1 fs1) (.mk vt2 et2 lt2 vu2 eu2 lu2 fs2) hwfb
            rw [hcons.1, hcons.2]
            exact ⟨taint_le_join_right _ _, unitObl_le_join_right _ _⟩
          | cons f rest =>
            rcases hwfb with ⟨_, hwff2⟩
            simp only [projectPathFC, mergeTreeFCDirect, combineFieldResFC, FacetTree.fields,
                       FacetTree.valTaint, FacetTree.valUnit, mergeFieldsFCDirect,
                       lookupField_append, lookupField_mergeLeftFCDirect]
            cases hlk1 : lookupField fs1 f with
            | none =>
              simp only [Option.map, lookupField_capFieldsFC,
                         lookupField_filterFresh_of_none fs1 fs2 f hlk1]
              cases hlk2 : lookupField fs2 f with
              | none =>
                cases rest with
                | nil =>
                  simp only [projectPathFC, FacetTree.totalTaint, FacetTree.totalUnit,
                             allFieldsTaint, allFieldsUnit, taint_join_idemp, taint_join_clean_right,
                             unitObl_join_idemp, unitObl_join_none_right]
                  exact ⟨taint_le_join_right _ _, unitObl_le_join_right _ _⟩
                | cons f2 r2 =>
                  rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _)]
                  exact ⟨taint_le_join_right _ _, unitObl_le_join_right _ _⟩
              | some v2 =>
                rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalTaint,
                    projectPathFC_liftScalar_totalUnit, projectPathFC_liftScalar_totalUnit]
                have hcap := projectPathFC_capDepthFC_dominates rest d' v2
                exact ⟨taint_join_mono (taint_le_join_right _ _) hcap.1,
                       unitObl_join_mono (unitObl_le_join_right _ _) hcap.2⟩
            | some v1 =>
              simp only [Option.map]
              cases hlk2 : lookupField fs2 f with
              | none =>
                rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit]
                cases rest with
                | nil =>
                  simp only [projectPathFC, FacetTree.totalTaint, FacetTree.totalUnit,
                             allFieldsTaint, allFieldsUnit, taint_join_idemp, taint_join_clean_right,
                             unitObl_join_idemp, unitObl_join_none_right]
                  exact ⟨taint_le_trans (taint_le_join_right _ _) (taint_le_join_left _ _),
                         unitObl_le_trans (unitObl_le_join_right _ _) (unitObl_le_join_left _ _)⟩
                | cons f2 r2 =>
                  rw [projectPathFC_flat_totalTaint _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _),
                      projectPathFC_flat_totalUnit  _ _ _ _ _ _ (f2 :: r2) (List.cons_ne_nil _ _)]
                  exact ⟨taint_le_trans (taint_le_join_right _ _) (taint_le_join_left _ _),
                         unitObl_le_trans (unitObl_le_join_right _ _) (unitObl_le_join_left _ _)⟩
              | some v2 =>
                rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalTaint,
                    projectPathFC_liftScalar_totalUnit, projectPathFC_liftScalar_totalUnit]
                have hwfv2 := wfMapFields_lookup hwff2 hlk2
                have hih := (ih v1 v2).2 hwfv2 rest
                exact ⟨taint_join_mono (taint_le_join_right _ _) hih.1,
                       unitObl_join_mono (unitObl_le_join_right _ _) hih.2⟩

theorem treePathLe_mergeTreeFCDirect_left (d : Nat) (a b : FacetTree) :
    TreePathLe a (mergeTreeFCDirect d a b) :=
  (treePathLe_mergeTreeFCDirect_both d a b).1

theorem treePathLe_mergeTreeFCDirect_right (d : Nat) (a b : FacetTree) (hwfb : WFMapTree b) :
    TreePathLe b (mergeTreeFCDirect d a b) :=
  (treePathLe_mergeTreeFCDirect_both d a b).2 hwfb

/-! ## 5. Fail-Closed S66 Boundary Combinators (Tuples, `match`, Patterns, Lambdas, Loops) -/

/-- Build indexed field list `[(idx, t₀), (idx+1, t₁), ...]` for tuple elements. -/
def indexTupleFields (idx : Nat) : List FacetTree → List (FieldId × FacetTree)
  | [] => []
  | t :: rest => (idx, t) :: indexTupleFields (idx + 1) rest

/-- Fold total taint across a list of `FacetTree`s. -/
def listTotalTaint : List FacetTree → Taint
  | [] => .clean
  | t :: rest => t.totalTaint.join (listTotalTaint rest)

/-- Fold total unit obligation across a list of `FacetTree`s. -/
def listTotalUnit : List FacetTree → UnitObl
  | [] => .none
  | t :: rest => t.totalUnit.join (listTotalUnit rest)

theorem allFieldsTaint_indexTupleFields (idx : Nat) (ts : List FacetTree) :
    allFieldsTaint (indexTupleFields idx ts) = listTotalTaint ts := by
  induction ts generalizing idx with
  | nil => rfl
  | cons t rest ih =>
    simp [indexTupleFields, allFieldsTaint, listTotalTaint, ih]

theorem allFieldsUnit_indexTupleFields (idx : Nat) (ts : List FacetTree) :
    allFieldsUnit (indexTupleFields idx ts) = listTotalUnit ts := by
  induction ts generalizing idx with
  | nil => rfl
  | cons t rest ih =>
    simp [indexTupleFields, allFieldsUnit, listTotalUnit, ih]

/-- Fail-closed tuple combinator (fixing Stage 1 `infer_e_list` / `combine_seq_res_cx`):
    joins every element's FULL `totalTaint` and `totalUnit` (including nested
    `field_facets` at arbitrary depth > 4) into `(valTaint, elemTaint)` / `(valUnit, elemUnit)`
    AND preserves indexed element subtrees capped at `d`. -/
def finishTupleFC (d : Nat) (elems : List FacetTree) : FacetTree :=
  let tt := listTotalTaint elems
  let tu := listTotalUnit elems
  capDepthFC d (.mk tt tt .clean tu tu .none (indexTupleFields 0 elems))

theorem finishTupleFC_depth_le (d : Nat) (elems : List FacetTree) :
    (finishTupleFC d elems).treeDepth ≤ d :=
  capDepthFC_depth_le _ d

theorem finishTupleFC_totalTaint_eq (d : Nat) (elems : List FacetTree) :
    (finishTupleFC d elems).totalTaint = listTotalTaint elems := by
  simp only [finishTupleFC, capDepthFC_totalTaint_eq, FacetTree.totalTaint,
             allFieldsTaint_indexTupleFields, taint_join_idemp, taint_join_clean_right]

theorem finishTupleFC_totalUnit_eq (d : Nat) (elems : List FacetTree) :
    (finishTupleFC d elems).totalUnit = listTotalUnit elems := by
  simp only [finishTupleFC, capDepthFC_totalUnit_eq, FacetTree.totalUnit,
             allFieldsUnit_indexTupleFields, unitObl_join_idemp, unitObl_join_none_right]

theorem mem_listTotalTaint_le {elems : List FacetTree} {e : FacetTree} (h : e ∈ elems) :
    e.totalTaint ≤ listTotalTaint elems := by
  induction elems with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact taint_le_join_left _ _
    | tail _ htl => exact taint_le_trans (ih htl) (taint_le_join_right _ _)

theorem mem_listTotalUnit_le {elems : List FacetTree} {e : FacetTree} (h : e ∈ elems) :
    e.totalUnit ≤ listTotalUnit elems := by
  induction elems with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact unitObl_le_join_left _ _
    | tail _ htl => exact unitObl_le_trans (ih htl) (unitObl_le_join_right _ _)

/-- Fail-closed tuple theorem: NO element's nested `#secret` or `UnitObl` at
    ANY depth is ever dropped by `finishTupleFC d`. -/
theorem finishTupleFC_dominates_elem (d : Nat) {elems : List FacetTree} {e : FacetTree}
    (h : e ∈ elems) :
    e.totalTaint ≤ (finishTupleFC d elems).totalTaint ∧
    e.totalUnit  ≤ (finishTupleFC d elems).totalUnit := by
  rw [finishTupleFC_totalTaint_eq, finishTupleFC_totalUnit_eq]
  exact ⟨mem_listTotalTaint_le h, mem_listTotalUnit_le h⟩

/-- Fail-closed array combinator (fixing `infer_e_list` on `#array`):
    joins every element's FULL `totalTaint` and `totalUnit` into `elemTaint` / `elemUnit`. -/
def finishArrayFC (elems : List FacetTree) : FacetTree :=
  .mk .clean (listTotalTaint elems) .clean .none (listTotalUnit elems) .none []

theorem finishArrayFC_dominates_elem {elems : List FacetTree} {e : FacetTree} (h : e ∈ elems) :
    e.totalTaint ≤ (finishArrayFC elems).elemTaint ∧
    e.totalUnit  ≤ (finishArrayFC elems).elemUnit :=
  ⟨mem_listTotalTaint_le h, mem_listTotalUnit_le h⟩

/-- Fail-closed `if` combinator mirroring `combine_if_res` (`static_taint_infer_aux.zed:161`),
    fixed to hoist deep obligations at `d` and join `UnitObl` via fail-closed `UnitObl.join`. -/
def combineIfFC (d : Nat) (condRes thnRes elsRes : FacetTree) : FacetTree :=
  let merged := mergeTreeFCDirect d thnRes elsRes
  merged.liftScalar condRes.totalTaint .none

theorem combineIfFC_totalTaint_eq (d : Nat) (c t e : FacetTree) (hwfe : WFMapTree e) :
    (combineIfFC d c t e).totalTaint = c.totalTaint.join (t.totalTaint.join e.totalTaint) := by
  simp only [combineIfFC, liftScalar_totalTaint, mergeTreeFCDirect_totalTaint_eq d t e hwfe]

theorem combineIfFC_totalUnit_eq (d : Nat) (c t e : FacetTree) (hwfe : WFMapTree e) :
    (combineIfFC d c t e).totalUnit = t.totalUnit.join e.totalUnit := by
  simp only [combineIfFC, liftScalar_totalUnit, unitObl_join_none_left,
             mergeTreeFCDirect_totalUnit_eq d t e hwfe]

/-- Fail-closed `match` combinator fixing `init_match_acc` / `step_match_acc` /
    `finish_match_acc` (`static_ext_elem_aux.zed:235-271`):
    1. Propagates `scrut.totalTaint` (including nested scrutinee `field_facets`!)
       as control-flow taint into the result.
    2. Merges arm `field_facets` via `mergeTreeFCDirect d` instead of resetting
       `field_facets := Map()`.
    3. Joins arm unit obligations via fail-closed `UnitObl.join` instead of
       dropping mismatched units to `""`. -/
def mergeArmsFC (d : Nat) : List FacetTree → FacetTree
  | [] => FacetTree.empty
  | [a] => capDepthFC d a
  | a :: rest => mergeTreeFCDirect d a (mergeArmsFC d rest)

def finishMatchFC (d : Nat) (scrut : FacetTree) (arms : List FacetTree) : FacetTree :=
  (mergeArmsFC d arms).liftScalar scrut.totalTaint .none

/-- `WFMapTree` is preserved by `capDepthFC` and `mergeTreeFCDirect`. -/
theorem hasFieldKey_capFieldsFC (d : Nat) :
    ∀ (fs : List (FieldId × FacetTree)) (k : FieldId),
      hasFieldKey (capFieldsFC d fs) k = hasFieldKey fs k
  | [], _ => rfl
  | (k0, v0) :: rest, k => by
    simp only [capFieldsFC, hasFieldKey]
    by_cases h : k0 = k
    · simp [h]
    · simp [h, hasFieldKey_capFieldsFC d rest k]

theorem noDupKeys_capFieldsFC (d : Nat) :
    ∀ (fs : List (FieldId × FacetTree)), NoDupKeys fs → NoDupKeys (capFieldsFC d fs)
  | [], _ => trivial
  | (k, v) :: rest, ⟨hfresh, hnd⟩ => by
    simp only [capFieldsFC, NoDupKeys, hasFieldKey_capFieldsFC]
    exact ⟨hfresh, noDupKeys_capFieldsFC d rest hnd⟩

theorem wfMapTree_capDepthFC (t : FacetTree) :
    ∀ (d : Nat), WFMapTree t → WFMapTree (capDepthFC d t) := by
  refine @FacetTree.rec
    (motive_1 := fun t => ∀ d, WFMapTree t → WFMapTree (capDepthFC d t))
    (motive_2 := fun fs => ∀ d, WFMapFields fs → WFMapFields (capFieldsFC d fs))
    (motive_3 := fun p => ∀ d, WFMapTree p.2 → WFMapTree (capDepthFC d p.2))
    ?_ ?_ ?_ ?_ t
  · intro vt et lt vu eu lu fs ihfs d hwf
    cases d with
    | zero => simp [capDepthFC, WFMapTree, NoDupKeys, WFMapFields]
    | succ d' =>
      rcases hwf with ⟨hnd, hwff⟩
      exact ⟨noDupKeys_capFieldsFC d' fs hnd, ihfs d' hwff⟩
  · intro d _; trivial
  · intro hd tl ihhd ihtl d ⟨hhd, htl⟩
    rcases hd with ⟨k, v⟩
    exact ⟨ihhd d hhd, ihtl d htl⟩
  · intro k v ihv d hwf
    exact ihv d hwf

theorem hasFieldKey_append (l1 l2 : List (FieldId × FacetTree)) (k : FieldId) :
    hasFieldKey (l1 ++ l2) k = (hasFieldKey l1 k || hasFieldKey l2 k) := by
  induction l1 with
  | nil => simp [hasFieldKey]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [List.cons_append, hasFieldKey]
    by_cases h : k0 = k
    · simp [h]
    · simp [h, ih]

theorem hasFieldKey_mergeLeftFCDirect (d : Nat) :
    ∀ (fs1 fs2 : List (FieldId × FacetTree)) (k : FieldId),
      hasFieldKey (mergeLeftFCDirect d fs1 fs2) k = hasFieldKey fs1 k
  | [], _, _ => by simp [mergeLeftFCDirect, hasFieldKey]
  | (k0, v1) :: rest, fs2, k => by
    simp only [mergeLeftFCDirect, hasFieldKey]
    by_cases h : k0 = k
    · simp [h]
    · simp [h, hasFieldKey_mergeLeftFCDirect d rest fs2 k]

theorem hasFieldKey_filterFresh_false (fs1 : List (FieldId × FacetTree)) :
    ∀ (fs2 : List (FieldId × FacetTree)) (k : FieldId),
      hasFieldKey fs1 k = true → hasFieldKey (filterFreshFields fs1 fs2) k = false
  | [], _, _ => rfl
  | (k0, v0) :: rest, k, h1 => by
    simp only [filterFreshFields]
    by_cases h0 : hasFieldKey fs1 k0
    · simp [h0, hasFieldKey_filterFresh_false fs1 rest k h1]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, hasFieldKey]
      have hne : k0 ≠ k := by
        intro heq; subst heq; exact h0 h1
      simp [hne, hasFieldKey_filterFresh_false fs1 rest k h1]

theorem hasFieldKey_filterFresh_of_false (fs1 : List (FieldId × FacetTree)) :
    ∀ (fs2 : List (FieldId × FacetTree)) (k : FieldId),
      hasFieldKey fs2 k = false → hasFieldKey (filterFreshFields fs1 fs2) k = false
  | [], _, _ => rfl
  | (k0, v0) :: rest, k, h2 => by
    simp only [hasFieldKey] at h2
    have hne : k0 ≠ k := by intro heq; subst heq; simp at h2
    simp only [hne, ↓reduceIte] at h2
    simp only [filterFreshFields]
    by_cases h0 : hasFieldKey fs1 k0
    · simp [h0, hasFieldKey_filterFresh_of_false fs1 rest k h2]
    · simp [h0, hasFieldKey, hne, hasFieldKey_filterFresh_of_false fs1 rest k h2]

theorem noDupKeys_filterFresh (fs1 : List (FieldId × FacetTree)) :
    ∀ (fs2 : List (FieldId × FacetTree)),
      NoDupKeys fs2 → NoDupKeys (filterFreshFields fs1 fs2)
  | [], _ => trivial
  | (k0, v0) :: rest, ⟨hfresh, hnd⟩ => by
    simp only [filterFreshFields]
    by_cases h0 : hasFieldKey fs1 k0
    · simp [h0, noDupKeys_filterFresh fs1 rest hnd]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, NoDupKeys]
      exact ⟨hasFieldKey_filterFresh_of_false fs1 rest k0 hfresh,
             noDupKeys_filterFresh fs1 rest hnd⟩

theorem wfMapFields_filterFresh (fs1 : List (FieldId × FacetTree)) :
    ∀ (fs2 : List (FieldId × FacetTree)),
      WFMapFields fs2 → WFMapFields (filterFreshFields fs1 fs2)
  | [], _ => trivial
  | (k0, v0) :: rest, ⟨hv, hrest⟩ => by
    simp only [filterFreshFields]
    by_cases h0 : hasFieldKey fs1 k0
    · simp [h0, wfMapFields_filterFresh fs1 rest hrest]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, WFMapFields]
      exact ⟨hv, wfMapFields_filterFresh fs1 rest hrest⟩

theorem wfMapFields_capFieldsFC (d : Nat) :
    ∀ (fs : List (FieldId × FacetTree)),
      WFMapFields fs → WFMapFields (capFieldsFC d fs)
  | [], _ => trivial
  | (_, v) :: rest, ⟨hv, hrest⟩ =>
    ⟨wfMapTree_capDepthFC v d hv, wfMapFields_capFieldsFC d rest hrest⟩

theorem wfMapFields_append {l1 l2 : List (FieldId × FacetTree)}
    (h1 : WFMapFields l1) (h2 : WFMapFields l2) : WFMapFields (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    exact ⟨h1.1, ih h1.2⟩

theorem noDupKeys_append {l1 l2 : List (FieldId × FacetTree)}
    (h1 : NoDupKeys l1) (h2 : NoDupKeys l2)
    (hdisj : ∀ k, hasFieldKey l1 k = true → hasFieldKey l2 k = false) :
    NoDupKeys (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases h1 with ⟨hfresh, hndtl⟩
    simp only [List.cons_append, NoDupKeys, hasFieldKey_append]
    refine ⟨?_, ih hndtl (fun k' hk' => hdisj k' (by
      simp only [hasFieldKey]; by_cases hkk' : k = k' <;> simp [hkk', hk']))⟩
    have h2f : hasFieldKey l2 k = false := hdisj k (by simp [hasFieldKey])
    simp [hfresh, h2f]

theorem wfMapTree_mergeTreeFCDirect (d : Nat) :
    ∀ (a b : FacetTree), WFMapTree a → WFMapTree b → WFMapTree (mergeTreeFCDirect d a b) := by
  induction d with
  | zero =>
    intro a b _ _
    cases a; cases b
    simp [mergeTreeFCDirect, WFMapTree, NoDupKeys, WFMapFields]
  | succ d' ih =>
    intro a b hwfa hwfb
    cases a with
    | mk vt1 et1 lt1 vu1 eu1 lu1 fs1 =>
      cases b with
      | mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
        rcases hwfa with ⟨hnd1, hwff1⟩
        rcases hwfb with ⟨hnd2, hwff2⟩
        simp only [mergeTreeFCDirect, WFMapTree, mergeFieldsFCDirect]
        constructor
        · apply noDupKeys_append
          · clear hwff1 hwff2
            induction fs1 with
            | nil => simp [mergeLeftFCDirect, NoDupKeys]
            | cons hd tl ihtl =>
              rcases hd with ⟨k, v1⟩
              rcases hnd1 with ⟨hfresh, hndtl⟩
              simp only [mergeLeftFCDirect, NoDupKeys, hasFieldKey_mergeLeftFCDirect]
              exact ⟨hfresh, ihtl hndtl⟩
          · exact noDupKeys_capFieldsFC d' _ (noDupKeys_filterFresh fs1 fs2 hnd2)
          · intro k hk
            rw [hasFieldKey_mergeLeftFCDirect] at hk
            rw [hasFieldKey_capFieldsFC]
            exact hasFieldKey_filterFresh_false fs1 fs2 k hk
        · apply wfMapFields_append
          · clear hnd1 hnd2
            induction fs1 with
            | nil => simp [mergeLeftFCDirect, WFMapFields]
            | cons hd tl ihtl =>
              rcases hd with ⟨k, v1⟩
              rcases hwff1 with ⟨hwfv1, hwftl⟩
              simp only [mergeLeftFCDirect, WFMapFields]
              constructor
              · cases hlk : lookupField fs2 k with
                | none => exact wfMapTree_capDepthFC v1 d' hwfv1
                | some v2 => exact ih v1 v2 hwfv1 (wfMapFields_lookup hwff2 hlk)
              · exact ihtl hwftl
          · exact wfMapFields_capFieldsFC d' _ (wfMapFields_filterFresh fs1 fs2 hwff2)

theorem wfMapTree_mergeArmsFC (d : Nat) :
    ∀ (arms : List FacetTree), (∀ a ∈ arms, WFMapTree a) → WFMapTree (mergeArmsFC d arms)
  | [], _ => by simp [mergeArmsFC, FacetTree.empty, WFMapTree, NoDupKeys, WFMapFields]
  | [a], h => by
    simp only [mergeArmsFC]
    exact wfMapTree_capDepthFC a d (h a List.mem_cons_self)
  | a :: b :: rest, h => by
    simp only [mergeArmsFC]
    apply wfMapTree_mergeTreeFCDirect
    · exact h a List.mem_cons_self
    · exact wfMapTree_mergeArmsFC d (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Fail-closed `match` theorem: for EVERY arm `a ∈ arms`, `finishMatchFC d scrut arms`
    dominates `a` along EVERY arbitrary-length field path `p` (including depth > 4),
    AND dominates `scrut.totalTaint`! -/
theorem finishMatchFC_dominates_arm (d : Nat) (scrut : FacetTree) :
    ∀ (arms : List FacetTree), (∀ x ∈ arms, WFMapTree x) →
      ∀ (a : FacetTree), a ∈ arms →
        a.totalTaint ≤ (finishMatchFC d scrut arms).totalTaint ∧
        a.totalUnit  ≤ (finishMatchFC d scrut arms).totalUnit := by
  intro arms hwf a hmem
  simp only [finishMatchFC, liftScalar_totalTaint, liftScalar_totalUnit, unitObl_join_none_left]
  suffices h : a.totalTaint ≤ (mergeArmsFC d arms).totalTaint ∧
               a.totalUnit  ≤ (mergeArmsFC d arms).totalUnit by
    exact ⟨taint_le_trans h.1 (taint_le_join_right _ _), h.2⟩
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases hmem with
      | head =>
        simp only [mergeArmsFC, capDepthFC_totalTaint_eq, capDepthFC_totalUnit_eq]
        exact ⟨taint_le_refl _, unitObl_le_refl _⟩
      | tail _ hnil => cases hnil
    | cons hd2 tl2 =>
      have hwfTail : WFMapTree (mergeArmsFC d (hd2 :: tl2)) :=
        wfMapTree_mergeArmsFC d (hd2 :: tl2) (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
      simp only [mergeArmsFC]
      rw [mergeTreeFCDirect_totalTaint_eq d hd _ hwfTail,
          mergeTreeFCDirect_totalUnit_eq  d hd _ hwfTail]
      cases hmem with
      | head =>
        exact ⟨taint_le_join_left _ _, unitObl_le_join_left _ _⟩
      | tail _ htl =>
        have hih := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) htl
        exact ⟨taint_le_trans hih.1 (taint_le_join_right _ _),
               unitObl_le_trans hih.2 (unitObl_le_join_right _ _)⟩

theorem finishMatchFC_dominates_scrut_taint (d : Nat) (scrut : FacetTree) (arms : List FacetTree) :
    scrut.totalTaint ≤ (finishMatchFC d scrut arms).totalTaint := by
  simp only [finishMatchFC, liftScalar_totalTaint]
  exact taint_le_join_left _ _

/-- Fail-closed lambda combinator fixing `finish_lam_res` / `finish_cb_lam`
    (`static_ext_elem_aux.zed`):
    hoists the body's FULL `totalTaint` (including all nested `field_facets` at
    arbitrary depth > 4) into `lamTaint`, and `totalUnit` into `lamUnit`, while
    retaining `capDepthFC d bodyRes` for field-preserving calls! -/
def finishLamFC (d : Nat) (bodyRes : FacetTree) : FacetTree :=
  match capDepthFC d bodyRes with
  | .mk vt et lt vu eu lu fs =>
    .mk vt et (lt.join bodyRes.totalTaint) vu eu (lu.join bodyRes.totalUnit) fs

theorem finishLamFC_lamTaint_ge (d : Nat) (br : FacetTree) :
    br.totalTaint ≤ (finishLamFC d br).lamTaint := by
  simp only [finishLamFC]
  cases capDepthFC d br
  simp only [FacetTree.lamTaint]
  exact taint_le_join_right _ _

theorem finishLamFC_lamUnit_ge (d : Nat) (br : FacetTree) :
    br.totalUnit ≤ (finishLamFC d br).lamUnit := by
  simp only [finishLamFC]
  cases capDepthFC d br
  simp only [FacetTree.lamUnit]
  exact unitObl_le_join_right _ _

theorem finishLamFC_totalTaint_eq (d : Nat) (br : FacetTree) :
    (finishLamFC d br).totalTaint = br.totalTaint := by
  have hcap := capDepthFC_totalTaint_eq br d
  simp only [finishLamFC]
  cases hc : capDepthFC d br with
  | mk vt et lt vu eu lu fs =>
    rw [hc] at hcap
    simp only [FacetTree.totalTaint] at hcap ⊢
    apply taint_le_antisymm
    · apply taint_join_lub.mpr
      constructor
      · apply taint_join_lub.mpr
        constructor
        · rw [← hcap]
          exact taint_le_trans (taint_le_join_left _ lt) (taint_le_join_left _ _)
        · apply taint_join_lub.mpr
          constructor
          · rw [← hcap]
            exact taint_le_trans (taint_le_join_right _ lt) (taint_le_join_left _ _)
          · exact taint_le_refl _
      · rw [← hcap]
        exact taint_le_join_right _ _
    · exact taint_le_trans (taint_le_join_right lt _)
        (taint_le_trans (taint_le_join_right _ _) (taint_le_join_left _ _))

theorem finishLamFC_totalUnit_eq (d : Nat) (br : FacetTree) :
    (finishLamFC d br).totalUnit = br.totalUnit := by
  have hcap := capDepthFC_totalUnit_eq br d
  simp only [finishLamFC]
  cases hc : capDepthFC d br with
  | mk vt et lt vu eu lu fs =>
    rw [hc] at hcap
    simp only [FacetTree.totalUnit] at hcap ⊢
    apply unitObl_le_antisymm
    · apply unitObl_join_lub.mpr
      constructor
      · apply unitObl_join_lub.mpr
        constructor
        · rw [← hcap]
          exact unitObl_le_trans (unitObl_le_join_left _ lu) (unitObl_le_join_left _ _)
        · apply unitObl_join_lub.mpr
          constructor
          · rw [← hcap]
            exact unitObl_le_trans (unitObl_le_join_right _ lu) (unitObl_le_join_left _ _)
          · exact unitObl_le_refl _
      · rw [← hcap]
        exact unitObl_le_join_right _ _
    · exact unitObl_le_trans (unitObl_le_join_right lu _)
        (unitObl_le_trans (unitObl_le_join_right _ _) (unitObl_le_join_left _ _))

/-- Fail-closed callable-return / sink gate mirroring `check_callable_taint`
    (`static_taint_pure_ext.zed:230`), extended to BOTH secret taint AND unit
    obligations across arbitrary nesting depth. -/
def callableSinkSafeFC (res : FacetTree) (expectedUnit : UnitObl) : Prop :=
  res.totalTaint ≠ .secret ∧ res.totalUnit ≤ expectedUnit

def publicSinkSafeFC (res : FacetTree) : Prop :=
  res.totalTaint = .clean ∧ res.totalUnit = .none


/-- Path-wise dominance of `mergeArmsFC d` over EVERY arm in `arms` at ANY nesting depth. -/
theorem treePathLe_mergeArmsFC (d : Nat) :
    ∀ (arms : List FacetTree), (∀ x ∈ arms, WFMapTree x) →
      ∀ (a : FacetTree), a ∈ arms → TreePathLe a (mergeArmsFC d arms) := by
  intro arms hwf a hmem
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases hmem with
      | head => exact treePathLe_capDepthFC d a
      | tail _ hnil => cases hnil
    | cons hd2 tl2 =>
      have hwfTail : WFMapTree (mergeArmsFC d (hd2 :: tl2)) :=
        wfMapTree_mergeArmsFC d (hd2 :: tl2) (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
      simp only [mergeArmsFC]
      cases hmem with
      | head => exact treePathLe_mergeTreeFCDirect_left d a _
      | tail _ htl =>
        have hih := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) htl
        exact treePathLe_trans hih (treePathLe_mergeTreeFCDirect_right d hd _ hwfTail)

/-! ## 6. Core Language IR, Pattern Binding, Fail-Closed Interpreter & Dual-Facet Soundness -/

/-- Patterns covering wildcards, variables, literals, nested record patterns,
    and nested tuple patterns (directly modeling `bind_pat_facet_env`). -/
inductive Pat where
  | wild
  | var (x : VarId)
  | lit (n : Nat)
  | recordPat (ps : List (FieldId × Pat))
  | tuplePat (ps : List Pat)

/-- Core Stage 1 expression IR covering records, nested field projections,
    tuples, tuple projections, `if`, `match`, `let`-pattern destructuring,
    lambdas, applications, arrays, indexing, `#secret`, and `#unit`. -/
inductive Expr where
  | lit (n : Nat) (u : UnitObl)
  | var (x : VarId)
  | withSecret (e : Expr)
  | withUnit (u : UnitObl) (e : Expr)
  | record (fs : List (FieldId × Expr))
  | field (recv : Expr) (f : FieldId)
  | tuple (es : List Expr)
  | tupleProj (recv : Expr) (idx : Nat)
  | ite (cond thn els : Expr)
  | matchExpr (scrut : Expr) (arms : List (Pat × Expr))
  | letPat (pat : Pat) (rhs body : Expr)
  | lam (param : VarId) (body : Expr)
  | app (fn arg : Expr)
  | array (es : List Expr)
  | index (arr idx : Expr)

/-- Abstract facet environment mapping variables to `FacetTree`. -/
abbrev AEnv := List (VarId × FacetTree)

def aenvLookup : AEnv → VarId → FacetTree
  | [], _ => FacetTree.empty
  | (x, t) :: rest, y => if x = y then t else aenvLookup rest y

def aenvSet (env : AEnv) (x : VarId) (t : FacetTree) : AEnv :=
  (x, t) :: env

theorem aenvLookup_set_same (env : AEnv) (x : VarId) (t : FacetTree) :
    aenvLookup (aenvSet env x t) x = t := by
  simp [aenvSet, aenvLookup]

theorem aenvLookup_set_other (env : AEnv) (x y : VarId) (t : FacetTree) (hne : x ≠ y) :
    aenvLookup (aenvSet env x t) y = aenvLookup env y := by
  simp [aenvSet, aenvLookup, hne]

/- Fail-closed pattern binder fixing `bind_pat_facet_env` (`static_taint_tables.zed`):
   - `recordPat ps`: projects each field via `combineFieldResFC sr fid`, so even
     when `sr` was depth-capped at `d` and `fid` was hoisted into `sr.valTaint`/`sr.valUnit`,
     the bound sub-pattern STILL inherits all nested secret/unit obligations!
   - `tuplePat ps`: projects each positional index via `combineFieldResFC sr idx`
     with `sr.elemTaint`/`sr.elemUnit` joined in. -/
mutual
  /-- Fail-closed pattern binder on a single `Pat`. -/
  def bindPatFC (d : Nat) (env : AEnv) (sr : FacetTree) : Pat → AEnv
    | .wild => env
    | .lit _ => env
    | .var x => aenvSet env x (capDepthFC d sr)
    | .recordPat ps => bindRecordPatsFC d env sr ps
    | .tuplePat ps => bindTuplePatsFC d env sr 0 ps

  /-- Fail-closed record-pattern binder. -/
  def bindRecordPatsFC (d : Nat) (env : AEnv) (sr : FacetTree) :
      List (FieldId × Pat) → AEnv
    | [] => env
    | (fid, p) :: rest =>
      let env1 := bindPatFC d env (combineFieldResFC sr fid) p
      bindRecordPatsFC d env1 sr rest

  /-- Fail-closed tuple-pattern binder. -/
  def bindTuplePatsFC (d : Nat) (env : AEnv) (sr : FacetTree) (idx : Nat) :
      List Pat → AEnv
    | [] => env
    | p :: rest =>
      let elemFt := (combineFieldResFC sr idx).liftScalar sr.elemTaint sr.elemUnit
      let env1 := bindPatFC d env elemFt p
      bindTuplePatsFC d env1 sr (idx + 1) rest
end

/-- Insert or overwrite a field in a `NoDupKeys` association list (mirrors `Map.set`). -/
def setField (k : FieldId) (v : FacetTree) :
    List (FieldId × FacetTree) → List (FieldId × FacetTree)
  | [] => [(k, v)]
  | (k0, v0) :: rest =>
    if k0 = k then (k, v) :: rest else (k0, v0) :: setField k v rest

theorem hasFieldKey_setField (k : FieldId) (v : FacetTree) :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId),
      hasFieldKey (setField k v fs) f = (decide (k = f) || hasFieldKey fs f)
  | [], f => by simp [setField, hasFieldKey]
  | (k0, v0) :: rest, f => by
    simp only [setField, hasFieldKey]
    by_cases hk0 : k0 = k
    · subst hk0
      simp only [↓reduceIte, hasFieldKey]
      by_cases hkf : k0 = f <;> simp [hkf]
    · simp only [hk0, ↓reduceIte, hasFieldKey, hasFieldKey_setField k v rest f]
      by_cases hk0f : k0 = f <;> simp [hk0f]

theorem noDupKeys_setField (k : FieldId) (v : FacetTree) :
    ∀ (fs : List (FieldId × FacetTree)), NoDupKeys fs → NoDupKeys (setField k v fs)
  | [], _ => by simp [setField, NoDupKeys, hasFieldKey]
  | (k0, v0) :: rest, ⟨hfresh, hnd⟩ => by
    simp only [setField]
    by_cases hk0 : k0 = k
    · subst hk0
      simp only [↓reduceIte, NoDupKeys]
      exact ⟨hfresh, hnd⟩
    · simp only [hk0, ↓reduceIte, NoDupKeys, hasFieldKey_setField]
      have hne : k ≠ k0 := fun heq => hk0 heq.symm
      simp [hne, hfresh, noDupKeys_setField k v rest hnd]

theorem wfMapFields_setField (k : FieldId) (v : FacetTree) (hwfv : WFMapTree v) :
    ∀ (fs : List (FieldId × FacetTree)), WFMapFields fs → WFMapFields (setField k v fs)
  | [], _ => ⟨hwfv, trivial⟩
  | (k0, v0) :: rest, ⟨hwfv0, hwfr⟩ => by
    simp only [setField]
    by_cases hk0 : k0 = k
    · simp only [hk0, ↓reduceIte, WFMapFields]
      exact ⟨hwfv, hwfr⟩
    · simp only [hk0, ↓reduceIte, WFMapFields]
      exact ⟨hwfv0, wfMapFields_setField k v hwfv rest hwfr⟩

theorem lookupField_setField_same (k : FieldId) (v : FacetTree) :
    ∀ (fs : List (FieldId × FacetTree)), lookupField (setField k v fs) k = some v
  | [] => by simp [setField, lookupField]
  | (k0, v0) :: rest => by
    simp only [setField]
    by_cases hk0 : k0 = k
    · simp [hk0, lookupField]
    · simp [hk0, lookupField, lookupField_setField_same k v rest]

theorem lookupField_setField_other (k : FieldId) (v : FacetTree) :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId),
      k ≠ f → lookupField (setField k v fs) f = lookupField fs f
  | [], f, hne => by simp [setField, lookupField, hne]
  | (k0, v0) :: rest, f, hne => by
    simp only [setField, lookupField]
    by_cases hk0 : k0 = k
    · subst hk0; simp [hne, lookupField]
    · by_cases hk0f : k0 = f
      · subst hk0f; simp [hk0, lookupField]
      · simp [hk0, hk0f, lookupField, lookupField_setField_other k v rest f hne]

/-- Build a well-formed field list from `(FieldId × FacetTree)` pairs using `setField`. -/
def buildFieldMap : List (FieldId × FacetTree) → List (FieldId × FacetTree)
  | [] => []
  | (k, v) :: rest => setField k v (buildFieldMap rest)

theorem noDupKeys_buildFieldMap :
    ∀ (fs : List (FieldId × FacetTree)), NoDupKeys (buildFieldMap fs)
  | [] => trivial
  | (k, v) :: rest => noDupKeys_setField k v _ (noDupKeys_buildFieldMap rest)

theorem wfMapFields_buildFieldMap :
    ∀ (fs : List (FieldId × FacetTree)),
      (∀ p ∈ fs, WFMapTree p.2) → WFMapFields (buildFieldMap fs)
  | [], _ => trivial
  | (k, v) :: rest, h =>
    wfMapFields_setField k v (h (k, v) List.mem_cons_self) _
      (wfMapFields_buildFieldMap rest (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem lookupField_buildFieldMap_eq :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId),
      lookupField (buildFieldMap fs) f = lookupField fs f
  | [], _ => rfl
  | (k, v) :: rest, f => by
    simp only [buildFieldMap, lookupField]
    by_cases hk : k = f
    · subst hk; simp [lookupField_setField_same]
    · simp [hk, lookupField_setField_other k v _ f hk, lookupField_buildFieldMap_eq rest f]

theorem setField_of_hasFieldKey_false (k : FieldId) (v : FacetTree) :
    ∀ (fs : List (FieldId × FacetTree)),
      hasFieldKey fs k = false → setField k v fs = fs ++ [(k, v)]
  | [], _ => rfl
  | (k0, v0) :: rest, h => by
    simp only [hasFieldKey] at h
    have hne : k0 ≠ k := by intro heq; subst heq; simp at h
    simp only [hne, ↓reduceIte] at h
    simp [setField, hne, setField_of_hasFieldKey_false k v rest h]

theorem allFieldsTaint_setField_of_fresh (k : FieldId) (v : FacetTree)
    (fs : List (FieldId × FacetTree)) (h : hasFieldKey fs k = false) :
    allFieldsTaint (setField k v fs) = v.totalTaint.join (allFieldsTaint fs) := by
  rw [setField_of_hasFieldKey_false k v fs h, allFieldsTaint_append]
  simp only [allFieldsTaint, taint_join_clean_right]
  exact taint_join_comm _ _

theorem allFieldsUnit_setField_of_fresh (k : FieldId) (v : FacetTree)
    (fs : List (FieldId × FacetTree)) (h : hasFieldKey fs k = false) :
    allFieldsUnit (setField k v fs) = v.totalUnit.join (allFieldsUnit fs) := by
  rw [setField_of_hasFieldKey_false k v fs h, allFieldsUnit_append]
  simp only [allFieldsUnit, unitObl_join_none_right]
  exact unitObl_join_comm _ _

theorem hasFieldKey_buildFieldMap :
    ∀ (fs : List (FieldId × FacetTree)) (f : FieldId),
      hasFieldKey (buildFieldMap fs) f = hasFieldKey fs f
  | [], _ => rfl
  | (k, v) :: rest, f => by
    simp only [buildFieldMap, hasFieldKey_setField, hasFieldKey_buildFieldMap rest f, hasFieldKey]
    by_cases hkf : k = f <;> simp [hkf]

theorem allFieldsTaint_buildFieldMap_of_noDup :
    ∀ (fs : List (FieldId × FacetTree)),
      NoDupKeys fs → allFieldsTaint (buildFieldMap fs) = allFieldsTaint fs
  | [], _ => rfl
  | (k, v) :: rest, ⟨hfresh, hnd⟩ => by
    simp only [buildFieldMap, allFieldsTaint]
    have hfresh' : hasFieldKey (buildFieldMap rest) k = false := by
      rw [hasFieldKey_buildFieldMap]; exact hfresh
    rw [allFieldsTaint_setField_of_fresh k v _ hfresh', allFieldsTaint_buildFieldMap_of_noDup rest hnd]

theorem allFieldsUnit_buildFieldMap_of_noDup :
    ∀ (fs : List (FieldId × FacetTree)),
      NoDupKeys fs → allFieldsUnit (buildFieldMap fs) = allFieldsUnit fs
  | [], _ => rfl
  | (k, v) :: rest, ⟨hfresh, hnd⟩ => by
    simp only [buildFieldMap, allFieldsUnit]
    have hfresh' : hasFieldKey (buildFieldMap rest) k = false := by
      rw [hasFieldKey_buildFieldMap]; exact hfresh
    rw [allFieldsUnit_setField_of_fresh k v _ hfresh', allFieldsUnit_buildFieldMap_of_noDup rest hnd]

/- Complete fail-closed Stage 1 S66 abstract interpreter (`inferExprFC d`)
   parameterized by arbitrary depth cap `d : Nat` (Stage 1 uses `d = MAX_DEPTH = 4`). -/
mutual
  /-- Fail-closed dual-facet abstract interpreter for `Expr` at depth cap `d`. -/
  def inferExprFC (d : Nat) (env : AEnv) : Expr → FacetTree
    | .lit _ u => FacetTree.ofScalar .clean u
    | .var x => capDepthFC d (aenvLookup env x)
    | .withSecret e => (inferExprFC d env e).liftScalar .secret .none
    | .withUnit u e => (inferExprFC d env e).liftScalar .clean u
    | .record fs =>
      let fms := inferFieldsFC d env fs
      capDepthFC d (.mk .clean .clean .clean .none .none .none (buildFieldMap fms))
    | .field recv f =>
      capDepthFC d (combineFieldResFC (inferExprFC d env recv) f)
    | .tuple es =>
      finishTupleFC d (inferListFC d env es)
    | .tupleProj recv idx =>
      let rr := inferExprFC d env recv
      capDepthFC d ((combineFieldResFC rr idx).liftScalar rr.elemTaint rr.elemUnit)
    | .ite c t e =>
      combineIfFC d (inferExprFC d env c) (inferExprFC d env t) (inferExprFC d env e)
    | .matchExpr scrut arms =>
      let sr := inferExprFC d env scrut
      finishMatchFC d sr (inferArmsFC d env sr arms)
    | .letPat pat rhs body =>
      let rr := inferExprFC d env rhs
      let env1 := bindPatFC d env rr pat
      inferExprFC d env1 body
    | .lam param body =>
      let br := inferExprFC d (aenvSet env param FacetTree.empty) body
      finishLamFC d br
    | .app fn arg =>
      let fr := inferExprFC d env fn
      let ar := inferExprFC d env arg
      let rT := fr.totalTaint.join ar.totalTaint
      let rU := fr.totalUnit.join ar.totalUnit
      capDepthFC d (.mk rT rT rT rU rU rU fr.fields)
    | .array es =>
      finishArrayFC (inferListFC d env es)
    | .index arr idx =>
      let ar := inferExprFC d env arr
      let ir := inferExprFC d env idx
      FacetTree.ofScalar
        (ar.totalTaint.join ir.totalTaint)
        ar.totalUnit

  /-- Infer a list of `(FieldId × Expr)` record fields. -/
  def inferFieldsFC (d : Nat) (env : AEnv) :
      List (FieldId × Expr) → List (FieldId × FacetTree)
    | [] => []
    | (f, e) :: rest => (f, inferExprFC d env e) :: inferFieldsFC d env rest

  /-- Infer a list of expressions (tuple / array elements). -/
  def inferListFC (d : Nat) (env : AEnv) : List Expr → List FacetTree
    | [] => []
    | e :: rest => inferExprFC d env e :: inferListFC d env rest

  /-- Infer all `match` arms with fail-closed pattern binding `bindPatFC`. -/
  def inferArmsFC (d : Nat) (env : AEnv) (sr : FacetTree) :
      List (Pat × Expr) → List FacetTree
    | [] => []
    | (p, body) :: rest =>
      let env1 := bindPatFC d env sr p
      inferExprFC d env1 body :: inferArmsFC d env sr rest
end

theorem wfMapTree_liftScalar (vt : Taint) (vu : UnitObl) {t : FacetTree} (h : WFMapTree t) :
    WFMapTree (t.liftScalar vt vu) := by
  cases t; exact h

theorem wfMapTree_combineFieldResFC {rr : FacetTree} (h : WFMapTree rr) (f : FieldId) :
    WFMapTree (combineFieldResFC rr f) := by
  cases rr with
  | mk vt et lt vu eu lu fs =>
    rcases h with ⟨_, hwff⟩
    simp only [combineFieldResFC, FacetTree.fields, FacetTree.valTaint, FacetTree.valUnit]
    cases hlk : lookupField fs f with
    | none => simp [WFMapTree, NoDupKeys, WFMapFields]
    | some sub => exact wfMapTree_liftScalar _ _ (wfMapFields_lookup hwff hlk)

theorem hasFieldKey_indexTupleFields_lt (idx : Nat) :
    ∀ (ts : List FacetTree) (k : FieldId),
      k < idx → hasFieldKey (indexTupleFields idx ts) k = false
  | [], _, _ => rfl
  | _ :: rest, k, hlt => by
    simp only [indexTupleFields, hasFieldKey]
    have hne : idx ≠ k := Nat.ne_of_gt hlt
    simp [hne, hasFieldKey_indexTupleFields_lt (idx + 1) rest k (Nat.lt_succ_of_lt hlt)]

theorem noDupKeys_indexTupleFields (idx : Nat) :
    ∀ (ts : List FacetTree), NoDupKeys (indexTupleFields idx ts)
  | [] => trivial
  | _ :: rest =>
    ⟨hasFieldKey_indexTupleFields_lt (idx + 1) rest idx (Nat.lt_succ_self idx),
     noDupKeys_indexTupleFields (idx + 1) rest⟩

theorem wfMapFields_indexTupleFields (idx : Nat) :
    ∀ (ts : List FacetTree), (∀ t ∈ ts, WFMapTree t) → WFMapFields (indexTupleFields idx ts)
  | [], _ => trivial
  | t :: rest, h =>
    ⟨h t List.mem_cons_self,
     wfMapFields_indexTupleFields (idx + 1) rest (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem wfMapTree_finishTupleFC (d : Nat) (ts : List FacetTree) (h : ∀ t ∈ ts, WFMapTree t) :
    WFMapTree (finishTupleFC d ts) :=
  wfMapTree_capDepthFC _ d ⟨noDupKeys_indexTupleFields 0 ts, wfMapFields_indexTupleFields 0 ts h⟩

theorem wfMapTree_finishLamFC (d : Nat) {br : FacetTree} (h : WFMapTree br) :
    WFMapTree (finishLamFC d br) := by
  have hc := wfMapTree_capDepthFC br d h
  simp only [finishLamFC]
  cases hcap : capDepthFC d br with
  | mk vt et lt vu eu lu fs =>
    rw [hcap] at hc
    exact hc

def WFAEnv (env : AEnv) : Prop :=
  ∀ x, WFMapTree (aenvLookup env x)

theorem wfAEnv_set {env : AEnv} (henv : WFAEnv env) (x : VarId) {t : FacetTree}
    (ht : WFMapTree t) : WFAEnv (aenvSet env x t) := by
  intro y
  by_cases h : x = y
  · subst h; rw [aenvLookup_set_same]; exact ht
  · rw [aenvLookup_set_other env x y t h]; exact henv y

theorem wfAEnv_bindPatFC (d : Nat) :
    ∀ (p : Pat) (env : AEnv) (sr : FacetTree),
      WFAEnv env → WFMapTree sr → WFAEnv (bindPatFC d env sr p) := by
  intro p
  refine @Pat.rec
    (motive_1 := fun p => ∀ env sr, WFAEnv env → WFMapTree sr → WFAEnv (bindPatFC d env sr p))
    (motive_2 := fun ps => ∀ env sr, WFAEnv env → WFMapTree sr → WFAEnv (bindRecordPatsFC d env sr ps))
    (motive_3 := fun ps => ∀ env sr idx, WFAEnv env → WFMapTree sr → WFAEnv (bindTuplePatsFC d env sr idx ps))
    (motive_4 := fun q => ∀ env sr, WFAEnv env → WFMapTree sr → WFAEnv (bindPatFC d env sr q.2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro env _ henv _; exact henv
  · intro x env sr henv hsr
    exact wfAEnv_set henv x (wfMapTree_capDepthFC sr d hsr)
  · intro _ env _ henv _; exact henv
  · intro ps ihps env sr henv hsr; exact ihps env sr henv hsr
  · intro ps ihps env sr henv hsr; exact ihps env sr 0 henv hsr
  · intro env _ henv _; exact henv
  · intro hd tl ihhd ihtl env sr henv hsr
    rcases hd with ⟨fid, sub⟩
    exact ihtl _ sr (ihhd env (combineFieldResFC sr fid) henv (wfMapTree_combineFieldResFC hsr fid)) hsr
  · intro env _ _ henv _; exact henv
  · intro hd tl ihhd ihtl env sr idx henv hsr
    have hsub : WFMapTree ((combineFieldResFC sr idx).liftScalar sr.elemTaint sr.elemUnit) :=
      wfMapTree_liftScalar _ _ (wfMapTree_combineFieldResFC hsr idx)
    exact ihtl _ sr (idx + 1) (ihhd env _ henv hsub) hsr
  · intro _ sub ihsub env sr henv hsr; exact ihsub env sr henv hsr

theorem wfMapTree_inferExprFC (d : Nat) (e : Expr) :
    ∀ (env : AEnv), WFAEnv env → WFMapTree (inferExprFC d env e) := by
  refine @Expr.rec
    (motive_1 := fun e => ∀ env, WFAEnv env → WFMapTree (inferExprFC d env e))
    (motive_2 := fun fs => ∀ env, WFAEnv env → ∀ p ∈ inferFieldsFC d env fs, WFMapTree p.2)
    (motive_3 := fun es => ∀ env, WFAEnv env → ∀ t ∈ inferListFC d env es, WFMapTree t)
    (motive_4 := fun arms => ∀ env sr, WFAEnv env → WFMapTree sr →
      ∀ t ∈ inferArmsFC d env sr arms, WFMapTree t)
    (motive_5 := fun q => ∀ env, WFAEnv env → WFMapTree (inferExprFC d env q.2))
    (motive_6 := fun a => ∀ env, WFAEnv env → WFMapTree (inferExprFC d env a.2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro _ _ _ _; simp [inferExprFC, FacetTree.ofScalar, WFMapTree, NoDupKeys, WFMapFields]
  · intro x env henv; exact wfMapTree_capDepthFC _ d (henv x)
  · intro _ ih env henv; exact wfMapTree_liftScalar _ _ (ih env henv)
  · intro _ _ ih env henv; exact wfMapTree_liftScalar _ _ (ih env henv)
  · intro fs ihfs env henv
    exact wfMapTree_capDepthFC _ d
      ⟨noDupKeys_buildFieldMap _, wfMapFields_buildFieldMap _ (ihfs env henv)⟩
  · intro _ f ih env henv
    exact wfMapTree_capDepthFC _ d (wfMapTree_combineFieldResFC (ih env henv) f)
  · intro es ihes env henv
    exact wfMapTree_finishTupleFC d _ (ihes env henv)
  · intro _ idx ih env henv
    exact wfMapTree_capDepthFC _ d
      (wfMapTree_liftScalar _ _ (wfMapTree_combineFieldResFC (ih env henv) idx))
  · intro _ _ _ _ iht ihe env henv
    exact wfMapTree_liftScalar _ _ (wfMapTree_mergeTreeFCDirect d _ _ (iht env henv) (ihe env henv))
  · intro _ arms ihs iharms env henv
    have hsr := ihs env henv
    exact wfMapTree_liftScalar _ _ (wfMapTree_mergeArmsFC d _ (iharms env _ henv hsr))
  · intro pat _ _ ihr ihb env henv
    exact ihb _ (wfAEnv_bindPatFC d pat env _ henv (ihr env henv))
  · intro param _ ihb env henv
    have hempty : WFMapTree FacetTree.empty := by
      simp [FacetTree.empty, WFMapTree, NoDupKeys, WFMapFields]
    exact wfMapTree_finishLamFC d (ihb _ (wfAEnv_set henv param hempty))
  · intro fn _ ihf _ env henv
    have hfr := ihf env henv
    simp only [inferExprFC]
    cases hfr' : inferExprFC d env fn with
    | mk vt et lt vu eu lu fs =>
      rw [hfr'] at hfr
      exact wfMapTree_capDepthFC _ d hfr
  · intro _ _ _ _; simp [inferExprFC, finishArrayFC, WFMapTree, NoDupKeys, WFMapFields]
  · intro _ _ _ _ _ _; simp [inferExprFC, FacetTree.ofScalar, WFMapTree, NoDupKeys, WFMapFields]
  · intro _ _ _ hmem; cases hmem
  · intro hd tl ihhd ihtl env henv p hmem
    rcases hd with ⟨f, ex⟩
    cases hmem with
    | head => exact ihhd env henv
    | tail _ htl => exact ihtl env henv p htl
  · intro _ _ _ hmem; cases hmem
  · intro _ _ ihhd ihtl env henv t hmem
    cases hmem with
    | head => exact ihhd env henv
    | tail _ htl => exact ihtl env henv t htl
  · intro _ _ _ _ _ hmem; cases hmem
  · intro hd tl ihhd ihtl env sr henv hsr t hmem
    rcases hd with ⟨pat, body⟩
    cases hmem with
    | head => exact ihhd _ (wfAEnv_bindPatFC d pat env sr henv hsr)
    | tail _ htl => exact ihtl env sr henv hsr t htl
  · intro _ _ ih env henv; exact ih env henv
  · intro _ _ ih env henv; exact ih env henv

/-! ### 6.2 Instrumented Dynamic Obligation Semantics (`OVal`, `EvalObl`) & Soundness -/

def boolToTaint (b : Bool) : Taint := if b then .secret else .clean

theorem boolToTaint_or (a b : Bool) :
    boolToTaint (a || b) = (boolToTaint a).join (boolToTaint b) := by
  cases a <;> cases b <;> rfl

theorem boolToTaint_le_iff {b : Bool} {t : Taint} :
    boolToTaint b ≤ t ↔ (b = true → t = .secret) := by
  cases b <;> cases t <;> decide

/-- Instrumented dynamic value carrying exact runtime secret flags (`sec : Bool`)
    and unit obligations (`unit : UnitObl`) at EVERY nesting depth (unbounded!). -/
inductive OVal where
  | scalar (n : Nat) (sec : Bool) (unit : UnitObl)
  | recVal (sec : Bool) (unit : UnitObl) (fs : List (FieldId × OVal))
  | tupVal (sec : Bool) (unit : UnitObl) (es : List OVal)
  | arrVal (sec : Bool) (unit : UnitObl) (es : List OVal)
  | closVal (sec : Bool) (unit : UnitObl) (bodySec : Bool) (bodyUnit : UnitObl)

def OVal.liftObl (sec : Bool) (u : UnitObl) : OVal → OVal
  | .scalar n s u0 => .scalar n (sec || s) (u.join u0)
  | .recVal s u0 fs => .recVal (sec || s) (u.join u0) fs
  | .tupVal s u0 es => .tupVal (sec || s) (u.join u0) es
  | .arrVal s u0 es => .arrVal (sec || s) (u.join u0) es
  | .closVal s u0 bs bu => .closVal (sec || s) (u.join u0) bs bu

mutual
  /-- True iff ANY node in `v` at ANY nesting depth has `sec = true`. -/
  def OVal.totalSecret : OVal → Bool
    | .scalar _ s _ => s
    | .recVal s _ fs => s || oFieldsSecret fs
    | .tupVal s _ es => s || oListSecret es
    | .arrVal s _ es => s || oListSecret es
    | .closVal s _ bs _ => s || bs

  /-- True iff any field in `fs` has a nested secret. -/
  def oFieldsSecret : List (FieldId × OVal) → Bool
    | [] => false
    | (_, v) :: rest => v.totalSecret || oFieldsSecret rest

  /-- True iff any element in `es` has a nested secret. -/
  def oListSecret : List OVal → Bool
    | [] => false
    | v :: rest => v.totalSecret || oListSecret rest
end

mutual
  /-- Upper-bound join of ALL runtime unit obligations at ANY nesting depth of `v`. -/
  def OVal.totalUnit : OVal → UnitObl
    | .scalar _ _ u => u
    | .recVal _ u fs => u.join (oFieldsUnit fs)
    | .tupVal _ u es => u.join (oListUnit es)
    | .arrVal _ u es => u.join (oListUnit es)
    | .closVal _ u _ bu => u.join bu

  /-- Upper-bound join of all unit obligations in a record's fields. -/
  def oFieldsUnit : List (FieldId × OVal) → UnitObl
    | [] => .none
    | (_, v) :: rest => v.totalUnit.join (oFieldsUnit rest)

  /-- Upper-bound join of all unit obligations in a list of values. -/
  def oListUnit : List OVal → UnitObl
    | [] => .none
    | v :: rest => v.totalUnit.join (oListUnit rest)
end

theorem liftObl_totalSecret (sec : Bool) (u : UnitObl) (v : OVal) :
    (v.liftObl sec u).totalSecret = (sec || v.totalSecret) := by
  cases v <;> simp [OVal.liftObl, OVal.totalSecret, Bool.or_assoc]

theorem liftObl_totalUnit (sec : Bool) (u : UnitObl) (v : OVal) :
    (v.liftObl sec u).totalUnit = u.join v.totalUnit := by
  cases v <;> simp [OVal.liftObl, OVal.totalUnit, unitObl_join_assoc]

def lookupOField : List (FieldId × OVal) → FieldId → Option OVal
  | [], _ => none
  | (k, v) :: rest, f => if k = f then some v else lookupOField rest f

def lookupOIdx : List OVal → Nat → Option OVal
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: rest, n + 1 => lookupOIdx rest n

theorem lookupOIdx_totalSecret_le :
    ∀ (es : List OVal) (n : Nat) (ev : OVal),
      lookupOIdx es n = some ev → boolToTaint ev.totalSecret ≤ boolToTaint (oListSecret es)
  | [], _, _, h => by simp [lookupOIdx] at h
  | v :: rest, 0, ev, h => by
    simp only [lookupOIdx, Option.some.injEq] at h; subst h
    simp [oListSecret, boolToTaint_or, taint_le_join_left]
  | v :: rest, n + 1, ev, h => by
    simp only [oListSecret, boolToTaint_or]
    exact taint_le_trans (lookupOIdx_totalSecret_le rest n ev h) (taint_le_join_right _ _)

theorem lookupOIdx_totalUnit_le :
    ∀ (es : List OVal) (n : Nat) (ev : OVal),
      lookupOIdx es n = some ev → ev.totalUnit ≤ oListUnit es
  | [], _, _, h => by simp [lookupOIdx] at h
  | v :: rest, 0, ev, h => by
    simp only [lookupOIdx, Option.some.injEq] at h; subst h
    simp [oListUnit, unitObl_le_join_left]
  | v :: rest, n + 1, ev, h => by
    simp only [oListUnit]
    exact unitObl_le_trans (lookupOIdx_totalUnit_le rest n ev h) (unitObl_le_join_right _ _)

/-- Project one field or tuple index from an `OVal` propagating enclosing `(sec, unit)`. -/
def projectOField (v : OVal) (f : FieldId) : Option OVal :=
  match v with
  | .recVal s u fs => (lookupOField fs f).map (OVal.liftObl s u)
  | .tupVal s u es => (lookupOIdx es f).map (OVal.liftObl s u)
  | _ => none

/-- Project an arbitrary-length path `p` from an `OVal`. -/
def OVal.lookupOPath : OVal → List FieldId → Option OVal
  | v, [] => some v
  | v, f :: rest =>
    match projectOField v f with
    | none => none
    | some sub => sub.lookupOPath rest

/-- Semantic dual-facet soundness relation `ValSound v ft`:
    along EVERY arbitrary-length accessible path `p` (including `p.length > 4`!),
    the projected sub-value `sv` is dominated by `projectPathFC ft p` on BOTH
    secret taint and unit obligations! -/
def ValSound (v : OVal) (ft : FacetTree) : Prop :=
  ∀ (p : List FieldId) (sv : OVal),
    v.lookupOPath p = some sv →
      boolToTaint sv.totalSecret ≤ (projectPathFC ft p).totalTaint ∧
      sv.totalUnit ≤ (projectPathFC ft p).totalUnit

theorem valSound_total {v : OVal} {ft : FacetTree} (h : ValSound v ft) :
    boolToTaint v.totalSecret ≤ ft.totalTaint ∧ v.totalUnit ≤ ft.totalUnit :=
  h [] v rfl

theorem valSound_weaken {v : OVal} {ft1 ft2 : FacetTree}
    (hs : ValSound v ft1) (hle : TreePathLe ft1 ft2) : ValSound v ft2 := by
  intro p sv hp
  have h1 := hs p sv hp
  have h2 := hle p
  exact ⟨taint_le_trans h1.1 h2.1, unitObl_le_trans h1.2 h2.2⟩

theorem valSound_capDepthFC (d : Nat) {v : OVal} {ft : FacetTree} (hs : ValSound v ft) :
    ValSound v (capDepthFC d ft) :=
  valSound_weaken hs (treePathLe_capDepthFC d ft)

theorem valSound_merge_left (d : Nat) {v : OVal} {ft1 ft2 : FacetTree} (hs : ValSound v ft1) :
    ValSound v (mergeTreeFCDirect d ft1 ft2) :=
  valSound_weaken hs (treePathLe_mergeTreeFCDirect_left d ft1 ft2)

theorem valSound_merge_right (d : Nat) {v : OVal} {ft1 ft2 : FacetTree}
    (hwf2 : WFMapTree ft2) (hs : ValSound v ft2) :
    ValSound v (mergeTreeFCDirect d ft1 ft2) :=
  valSound_weaken hs (treePathLe_mergeTreeFCDirect_right d ft1 ft2 hwf2)

theorem lookupOPath_liftObl :
    ∀ (p : List FieldId) (sec : Bool) (u : UnitObl) (v sv : OVal),
      (v.liftObl sec u).lookupOPath p = some sv →
      ∃ sv0, v.lookupOPath p = some sv0 ∧ sv = sv0.liftObl sec u
  | [], sec, u, v, sv, h => by
    simp only [OVal.lookupOPath, Option.some.injEq] at h
    exact ⟨v, rfl, h.symm⟩
  | f :: rest, sec, u, v, sv, h => by
    simp only [OVal.lookupOPath] at h
    cases v with
    | scalar _ _ _ => simp [OVal.liftObl, projectOField] at h
    | arrVal _ _ _ => simp [OVal.liftObl, projectOField] at h
    | closVal _ _ _ _ => simp [OVal.liftObl, projectOField] at h
    | recVal s0 u0 fs =>
      simp only [OVal.liftObl, projectOField] at h
      cases hlk : lookupOField fs f with
      | none => simp [hlk] at h
      | some sub =>
        simp only [hlk, Option.map] at h
        have hcomp : sub.liftObl (sec || s0) (u.join u0) = (sub.liftObl s0 u0).liftObl sec u := by
          cases sub <;> simp [OVal.liftObl, Bool.or_assoc, unitObl_join_assoc]
        rw [hcomp] at h
        rcases lookupOPath_liftObl rest sec u (sub.liftObl s0 u0) sv h with ⟨sv0, hp0, heq⟩
        exact ⟨sv0, by simp [OVal.lookupOPath, projectOField, hlk, hp0], heq⟩
    | tupVal s0 u0 es =>
      simp only [OVal.liftObl, projectOField] at h
      cases hlk : lookupOIdx es f with
      | none => simp [hlk] at h
      | some sub =>
        simp only [hlk, Option.map] at h
        have hcomp : sub.liftObl (sec || s0) (u.join u0) = (sub.liftObl s0 u0).liftObl sec u := by
          cases sub <;> simp [OVal.liftObl, Bool.or_assoc, unitObl_join_assoc]
        rw [hcomp] at h
        rcases lookupOPath_liftObl rest sec u (sub.liftObl s0 u0) sv h with ⟨sv0, hp0, heq⟩
        exact ⟨sv0, by simp [OVal.lookupOPath, projectOField, hlk, hp0], heq⟩

theorem valSound_liftObl {v : OVal} {ft : FacetTree} {sec : Bool} {vt : Taint}
    {u vu : UnitObl} (hs : ValSound v ft)
    (ht : boolToTaint sec ≤ vt) (hu : u ≤ vu) :
    ValSound (v.liftObl sec u) (ft.liftScalar vt vu) := by
  intro p sv hp
  rcases lookupOPath_liftObl p sec u v sv hp with ⟨sv0, hp0, rfl⟩
  have h0 := hs p sv0 hp0
  rw [liftObl_totalSecret, liftObl_totalUnit, boolToTaint_or,
      projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit]
  exact ⟨taint_join_mono ht h0.1, unitObl_join_mono hu h0.2⟩

theorem valSound_projectOField {v sub : OVal} {ft : FacetTree} {f : FieldId}
    (hs : ValSound v ft) (hproj : projectOField v f = some sub) :
    ValSound sub (combineFieldResFC ft f) := by
  intro rest sv hp
  exact hs (f :: rest) sv (by simp [OVal.lookupOPath, hproj, hp])

abbrev OEnv := List (VarId × OVal)

def oenvLookup : OEnv → VarId → Option OVal
  | [], _ => none
  | (x, v) :: rest, y => if x = y then some v else oenvLookup rest y

def oenvSet (env : OEnv) (x : VarId) (v : OVal) : OEnv :=
  (x, v) :: env

def EnvSound (cenv : OEnv) (aenv : AEnv) : Prop :=
  ∀ x v, oenvLookup cenv x = some v → ValSound v (aenvLookup aenv x)

theorem envSound_set {cenv : OEnv} {aenv : AEnv} (h : EnvSound cenv aenv)
    (x : VarId) {v : OVal} {ft : FacetTree} (hv : ValSound v ft) :
    EnvSound (oenvSet cenv x v) (aenvSet aenv x ft) := by
  intro y vy hlk
  by_cases hxy : x = y
  · subst hxy
    simp only [oenvSet, oenvLookup, ↓reduceIte, Option.some.injEq] at hlk
    subst hlk
    rw [aenvLookup_set_same]
    exact hv
  · simp only [oenvSet, oenvLookup, hxy, ↓reduceIte] at hlk
    rw [aenvLookup_set_other aenv x y ft hxy]
    exact h y vy hlk

mutual
  def matchPatO (cenv : OEnv) (v : OVal) : Pat → Option OEnv
    | .wild => some cenv
    | .var x => some (oenvSet cenv x v)
    | .lit n =>
      match v with
      | .scalar m _ _ => if n = m then some cenv else none
      | _ => none
    | .recordPat ps => matchRecordPatsO cenv v ps
    | .tuplePat ps => matchTuplePatsO cenv v 0 ps

  def matchRecordPatsO (cenv : OEnv) (v : OVal) : List (FieldId × Pat) → Option OEnv
    | [] => some cenv
    | (fid, p) :: rest =>
      match projectOField v fid with
      | none => none
      | some sub =>
        match matchPatO cenv sub p with
        | none => none
        | some cenv1 => matchRecordPatsO cenv1 v rest

  def matchTuplePatsO (cenv : OEnv) (v : OVal) (idx : Nat) : List Pat → Option OEnv
    | [] => some cenv
    | p :: rest =>
      match projectOField v idx with
      | none => none
      | some sub =>
        match matchPatO cenv sub p with
        | none => none
        | some cenv1 => matchTuplePatsO cenv1 v (idx + 1) rest
end

theorem matchPatO_sound (d : Nat) :
    ∀ (p : Pat) (cenv cenv' : OEnv) (aenv : AEnv) (v : OVal) (sr : FacetTree),
      EnvSound cenv aenv →
      ValSound v sr →
      matchPatO cenv v p = some cenv' →
      EnvSound cenv' (bindPatFC d aenv sr p) := by
  intro p
  refine @Pat.rec
    (motive_1 := fun p => ∀ cenv cenv' aenv v sr,
      EnvSound cenv aenv → ValSound v sr → matchPatO cenv v p = some cenv' →
      EnvSound cenv' (bindPatFC d aenv sr p))
    (motive_2 := fun ps => ∀ cenv cenv' aenv v sr,
      EnvSound cenv aenv → ValSound v sr → matchRecordPatsO cenv v ps = some cenv' →
      EnvSound cenv' (bindRecordPatsFC d aenv sr ps))
    (motive_3 := fun ps => ∀ cenv cenv' aenv v sr idx,
      EnvSound cenv aenv → ValSound v sr → matchTuplePatsO cenv v idx ps = some cenv' →
      EnvSound cenv' (bindTuplePatsFC d aenv sr idx ps))
    (motive_4 := fun q => ∀ cenv cenv' aenv v sr,
      EnvSound cenv aenv → ValSound v sr → matchPatO cenv v q.2 = some cenv' →
      EnvSound cenv' (bindPatFC d aenv sr q.2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro cenv cenv' aenv _ _ henv _ hm
    simp only [matchPatO, Option.some.injEq] at hm; subst hm; exact henv
  · intro x cenv cenv' aenv v sr henv hv hm
    simp only [matchPatO, Option.some.injEq] at hm; subst hm
    exact envSound_set henv x (valSound_capDepthFC d hv)
  · intro n cenv cenv' aenv v _ henv _ hm
    simp only [matchPatO] at hm
    cases v with
    | scalar m _ _ =>
      by_cases hnm : n = m
      · simp only [hnm, ↓reduceIte, Option.some.injEq] at hm; subst hm; exact henv
      · simp [hnm] at hm
    | _ => simp at hm
  · intro ps ihps cenv cenv' aenv v sr henv hv hm
    exact ihps cenv cenv' aenv v sr henv hv hm
  · intro ps ihps cenv cenv' aenv v sr henv hv hm
    exact ihps cenv cenv' aenv v sr 0 henv hv hm
  · intro cenv cenv' aenv _ _ henv _ hm
    simp only [matchRecordPatsO, Option.some.injEq] at hm; subst hm; exact henv
  · intro hd tl ihhd ihtl cenv cenv' aenv v sr henv hv hm
    rcases hd with ⟨fid, subPat⟩
    simp only [matchRecordPatsO] at hm
    cases hproj : projectOField v fid with
    | none => simp [hproj] at hm
    | some sub =>
      simp only [hproj] at hm
      cases hm1 : matchPatO cenv sub subPat with
      | none => simp [hm1] at hm
      | some cenv1 =>
        simp only [hm1] at hm
        have hsub : ValSound sub (combineFieldResFC sr fid) :=
          valSound_projectOField hv hproj
        have henv1 := ihhd cenv cenv1 aenv sub (combineFieldResFC sr fid) henv hsub hm1
        exact ihtl cenv1 cenv' _ v sr henv1 hv hm
  · intro cenv cenv' aenv _ _ _ henv _ hm
    simp only [matchTuplePatsO, Option.some.injEq] at hm; subst hm; exact henv
  · intro hd tl ihhd ihtl cenv cenv' aenv v sr idx henv hv hm
    simp only [matchTuplePatsO] at hm
    cases hproj : projectOField v idx with
    | none => simp [hproj] at hm
    | some sub =>
      simp only [hproj] at hm
      cases hm1 : matchPatO cenv sub hd with
      | none => simp [hm1] at hm
      | some cenv1 =>
        simp only [hm1] at hm
        have hsub0 : ValSound sub (combineFieldResFC sr idx) :=
          valSound_projectOField hv hproj
        have hsub : ValSound sub ((combineFieldResFC sr idx).liftScalar sr.elemTaint sr.elemUnit) := by
          intro q sv hq
          have h0 := hsub0 q sv hq
          rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit]
          exact ⟨taint_le_trans h0.1 (taint_le_join_right _ _),
                 unitObl_le_trans h0.2 (unitObl_le_join_right _ _)⟩
        have henv1 := ihhd cenv cenv1 aenv sub _ henv hsub hm1
        exact ihtl cenv1 cenv' _ v sr (idx + 1) henv1 hv hm
  · intro _ subPat ih cenv cenv' aenv v sr henv hv hm
    exact ih cenv cenv' aenv v sr henv hv hm

/-- Unique field-name predicate on record literals (enforced by Zed parser `E_DUP_FIELD`). -/
def hasExprFieldKey : List (FieldId × Expr) → FieldId → Bool
  | [], _ => false
  | (k, _) :: rest, f => if k = f then true else hasExprFieldKey rest f

def NoDupExprKeys : List (FieldId × Expr) → Prop
  | [] => True
  | (k, _) :: rest => hasExprFieldKey rest k = false ∧ NoDupExprKeys rest

theorem hasFieldKey_inferFieldsFC (d : Nat) (env : AEnv) :
    ∀ (fs : List (FieldId × Expr)) (k : FieldId),
      hasFieldKey (inferFieldsFC d env fs) k = hasExprFieldKey fs k
  | [], _ => rfl
  | (k0, _) :: rest, k => by
    simp only [inferFieldsFC, hasFieldKey, hasExprFieldKey]
    by_cases h : k0 = k
    · simp [h]
    · simp [h, hasFieldKey_inferFieldsFC d env rest k]

theorem noDupKeys_inferFieldsFC (d : Nat) (env : AEnv) :
    ∀ (fs : List (FieldId × Expr)), NoDupExprKeys fs → NoDupKeys (inferFieldsFC d env fs)
  | [], _ => trivial
  | (k, _) :: rest, ⟨hfresh, hnd⟩ => by
    simp only [inferFieldsFC, NoDupKeys, hasFieldKey_inferFieldsFC]
    exact ⟨hfresh, noDupKeys_inferFieldsFC d env rest hnd⟩

/- Big-step instrumented dynamic obligation evaluation relation `EvalObl`. -/
mutual
  inductive EvalObl : OEnv → Expr → OVal → Prop where
    | lit (cenv : OEnv) (n : Nat) (u : UnitObl) :
        EvalObl cenv (.lit n u) (.scalar n false u)
    | var (cenv : OEnv) (x : VarId) (v : OVal) :
        oenvLookup cenv x = some v →
        EvalObl cenv (.var x) v
    | withSecret (cenv : OEnv) (e : Expr) (v : OVal) :
        EvalObl cenv e v →
        EvalObl cenv (.withSecret e) (v.liftObl true .none)
    | withUnit (cenv : OEnv) (u : UnitObl) (e : Expr) (v : OVal) :
        EvalObl cenv e v →
        EvalObl cenv (.withUnit u e) (v.liftObl false u)
    | record (cenv : OEnv) (fs : List (FieldId × Expr)) (vs : List (FieldId × OVal)) :
        NoDupExprKeys fs →
        EvalFieldsObl cenv fs vs →
        EvalObl cenv (.record fs) (.recVal false .none vs)
    | field (cenv : OEnv) (recv : Expr) (f : FieldId) (rv sub : OVal) :
        EvalObl cenv recv rv →
        projectOField rv f = some sub →
        EvalObl cenv (.field recv f) sub
    | tuple (cenv : OEnv) (es : List Expr) (vs : List OVal) :
        EvalListObl cenv es vs →
        EvalObl cenv (.tuple es) (.tupVal false .none vs)
    | tupleProj (cenv : OEnv) (recv : Expr) (idx : Nat) (rv sub : OVal) :
        EvalObl cenv recv rv →
        projectOField rv idx = some sub →
        EvalObl cenv (.tupleProj recv idx) sub
    | iteTrue (cenv : OEnv) (c t e : Expr) (n : Nat) (cs : Bool) (cu : UnitObl) (vt : OVal) :
        EvalObl cenv c (.scalar n cs cu) →
        n ≠ 0 →
        EvalObl cenv t vt →
        EvalObl cenv (.ite c t e) (vt.liftObl cs .none)
    | iteFalse (cenv : OEnv) (c t e : Expr) (cs : Bool) (cu : UnitObl) (ve : OVal) :
        EvalObl cenv c (.scalar 0 cs cu) →
        EvalObl cenv e ve →
        EvalObl cenv (.ite c t e) (ve.liftObl cs .none)
    | matchArm (cenv cenv1 : OEnv) (scrut : Expr) (arms : List (Pat × Expr))
        (pat : Pat) (body : Expr) (sv bv : OVal) :
        EvalObl cenv scrut sv →
        (pat, body) ∈ arms →
        matchPatO cenv sv pat = some cenv1 →
        EvalObl cenv1 body bv →
        EvalObl cenv (.matchExpr scrut arms) (bv.liftObl sv.totalSecret .none)
    | letPat (cenv cenv1 : OEnv) (pat : Pat) (rhs body : Expr) (rv bv : OVal) :
        EvalObl cenv rhs rv →
        matchPatO cenv rv pat = some cenv1 →
        EvalObl cenv1 body bv →
        EvalObl cenv (.letPat pat rhs body) bv
    | lam (cenv : OEnv) (param : VarId) (body : Expr) (bv : OVal) :
        EvalObl (oenvSet cenv param (.scalar 0 false .none)) body bv →
        EvalObl cenv (.lam param body) (.closVal false .none bv.totalSecret bv.totalUnit)
    | app (cenv : OEnv) (fn arg : Expr) (s bs : Bool) (u bu : UnitObl) (av : OVal) :
        EvalObl cenv fn (.closVal s u bs bu) →
        EvalObl cenv arg av →
        EvalObl cenv (.app fn arg)
          (.scalar 0 (s || bs || av.totalSecret) (u.join (bu.join av.totalUnit)))
    | array (cenv : OEnv) (es : List Expr) (vs : List OVal) :
        EvalListObl cenv es vs →
        EvalObl cenv (.array es) (.arrVal false .none vs)
    | index (cenv : OEnv) (arr idx : Expr) (s isec : Bool) (u iu : UnitObl)
        (es : List OVal) (n : Nat) (ev : OVal) :
        EvalObl cenv arr (.arrVal s u es) →
        EvalObl cenv idx (.scalar n isec iu) →
        lookupOIdx es n = some ev →
        EvalObl cenv (.index arr idx)
          (.scalar 0 (s || isec || ev.totalSecret) (u.join ev.totalUnit))

  inductive EvalFieldsObl : OEnv → List (FieldId × Expr) → List (FieldId × OVal) → Prop where
    | nil (cenv : OEnv) : EvalFieldsObl cenv [] []
    | cons (cenv : OEnv) (f : FieldId) (e : Expr) (v : OVal)
        (rest : List (FieldId × Expr)) (vrest : List (FieldId × OVal)) :
        EvalObl cenv e v →
        EvalFieldsObl cenv rest vrest →
        EvalFieldsObl cenv ((f, e) :: rest) ((f, v) :: vrest)

  inductive EvalListObl : OEnv → List Expr → List OVal → Prop where
    | nil (cenv : OEnv) : EvalListObl cenv [] []
    | cons (cenv : OEnv) (e : Expr) (v : OVal)
        (rest : List Expr) (vrest : List OVal) :
        EvalObl cenv e v →
        EvalListObl cenv rest vrest →
        EvalListObl cenv (e :: rest) (v :: vrest)
end

theorem evalArms_mem_inferArmsFC (d : Nat) (env : AEnv) (sr : FacetTree) :
    ∀ (arms : List (Pat × Expr)) (pat : Pat) (body : Expr),
      (pat, body) ∈ arms →
      inferExprFC d (bindPatFC d env sr pat) body ∈ inferArmsFC d env sr arms
  | [], _, _, h => by cases h
  | (_, _) :: rest, pat, body, h => by
    cases h with
    | head => exact List.mem_cons_self
    | tail _ htl =>
      exact List.mem_cons_of_mem _ (evalArms_mem_inferArmsFC d env sr rest pat body htl)

theorem lookupField_indexTupleFields (idx : Nat) :
    ∀ (ts : List FacetTree) (k : Nat),
      lookupField (indexTupleFields idx ts) (idx + k) = ts[k]?
  | [], _ => rfl
  | _ :: _, 0 => by simp [indexTupleFields, lookupField]
  | _ :: rest, k + 1 => by
    simp only [indexTupleFields, lookupField]
    have hne : idx ≠ idx + (k + 1) := by omega
    simp only [hne, ↓reduceIte]
    have heq : idx + (k + 1) = (idx + 1) + k := by omega
    rw [heq]
    exact lookupField_indexTupleFields (idx + 1) rest k

theorem lookupOIdx_eq_getElem? :
    ∀ (vs : List OVal) (k : Nat), lookupOIdx vs k = vs[k]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => lookupOIdx_eq_getElem? rest k

theorem valSound_scalar {n : Nat} {s : Bool} {u : UnitObl} {ft : FacetTree}
    (ht : boolToTaint s ≤ ft.totalTaint) (hu : u ≤ ft.totalUnit) :
    ValSound (.scalar n s u) ft := by
  intro p sv hp
  cases p with
  | nil =>
    simp only [OVal.lookupOPath, Option.some.injEq] at hp; subst hp
    exact ⟨ht, hu⟩
  | cons f rest =>
    simp [OVal.lookupOPath, projectOField] at hp

theorem valSound_clos {s bs : Bool} {u bu : UnitObl} {ft : FacetTree}
    (ht : boolToTaint (s || bs) ≤ ft.totalTaint) (hu : u.join bu ≤ ft.totalUnit) :
    ValSound (.closVal s u bs bu) ft := by
  intro p sv hp
  cases p with
  | nil =>
    simp only [OVal.lookupOPath, Option.some.injEq] at hp; subst hp
    exact ⟨ht, hu⟩
  | cons f rest =>
    simp [OVal.lookupOPath, projectOField] at hp

theorem valSound_arr {s : Bool} {u : UnitObl} {es : List OVal} {ft : FacetTree}
    (ht : boolToTaint (s || oListSecret es) ≤ ft.totalTaint)
    (hu : u.join (oListUnit es) ≤ ft.totalUnit) :
    ValSound (.arrVal s u es) ft := by
  intro p sv hp
  cases p with
  | nil =>
    simp only [OVal.lookupOPath, Option.some.injEq] at hp; subst hp
    exact ⟨ht, hu⟩
  | cons f rest =>
    simp [OVal.lookupOPath, projectOField] at hp

/-- **MAIN DUAL-FACET SOUNDNESS THEOREM (`evalObl_sound`)**:
    For EVERY depth cap `d : Nat` (including `MAX_DEPTH = 4`!), EVERY well-formed
    abstract environment `aenv`, and EVERY concrete evaluation `EvalObl cenv e v`:
    `ValSound v (inferExprFC d aenv e)`!
    Neither `#secret` nor `UnitObl` at ANY nesting depth `k > d` across tuples,
    `match`, record patterns, tuple patterns, lambdas, `if`, records, or arrays
    can EVER be dropped! -/
theorem evalObl_sound (d : Nat) {cenv : OEnv} {e : Expr} {v : OVal}
    (heval : EvalObl cenv e v) :
    ∀ (aenv : AEnv), WFAEnv aenv → EnvSound cenv aenv → ValSound v (inferExprFC d aenv e) := by
  refine @EvalObl.rec
    (motive_1 := fun cenv e v _ =>
      ∀ aenv, WFAEnv aenv → EnvSound cenv aenv → ValSound v (inferExprFC d aenv e))
    (motive_2 := fun cenv fs vs _ =>
      ∀ aenv, WFAEnv aenv → EnvSound cenv aenv →
        (∀ f sv, lookupOField vs f = some sv →
          ∃ ft, lookupField (inferFieldsFC d aenv fs) f = some ft ∧ ValSound sv ft) ∧
        boolToTaint (oFieldsSecret vs) ≤ allFieldsTaint (inferFieldsFC d aenv fs) ∧
        oFieldsUnit vs ≤ allFieldsUnit (inferFieldsFC d aenv fs))
    (motive_3 := fun cenv es vs _ =>
      ∀ aenv, WFAEnv aenv → EnvSound cenv aenv →
        (∀ idx sv, lookupOIdx vs idx = some sv →
          ∃ ft, (inferListFC d aenv es)[idx]? = some ft ∧ ValSound sv ft) ∧
        boolToTaint (oListSecret vs) ≤ listTotalTaint (inferListFC d aenv es) ∧
        oListUnit vs ≤ listTotalUnit (inferListFC d aenv es))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cenv e v heval
  · -- lit
    intro _ n u aenv _ _
    exact valSound_scalar (taint_clean_le _)
      (by simp [inferExprFC, FacetTree.ofScalar, FacetTree.totalUnit, allFieldsUnit,
                unitObl_join_none_right, unitObl_le_refl])
  · -- var
    intro cenv x v hlk aenv _ henv
    exact valSound_capDepthFC d (henv x v hlk)
  · -- withSecret
    intro _ _ _ _ ih aenv hwf henv
    exact valSound_liftObl (ih aenv hwf henv) (taint_le_refl _) (unitObl_none_le _)
  · -- withUnit
    intro _ u _ _ _ ih aenv hwf henv
    exact valSound_liftObl (ih aenv hwf henv) (taint_clean_le _) (unitObl_le_refl _)
  · -- record
    intro cenv fs vs hnd _ ihfs aenv hwf henv
    rcases ihfs aenv hwf henv with ⟨hlkF, hsecF, hunitF⟩
    simp only [inferExprFC]
    apply valSound_capDepthFC d
    intro p sv hp
    cases p with
    | nil =>
      simp only [OVal.lookupOPath, Option.some.injEq] at hp; subst hp
      simp only [projectPathFC, OVal.totalSecret, OVal.totalUnit, Bool.false_or,
                 unitObl_join_none_left, FacetTree.totalTaint, FacetTree.totalUnit,
                 taint_join_clean_left, unitObl_join_none_left]
      rw [allFieldsTaint_buildFieldMap_of_noDup _ (noDupKeys_inferFieldsFC d aenv fs hnd),
          allFieldsUnit_buildFieldMap_of_noDup  _ (noDupKeys_inferFieldsFC d aenv fs hnd)]
      exact ⟨hsecF, hunitF⟩
    | cons f rest =>
      simp only [OVal.lookupOPath, projectOField] at hp
      cases hlf : lookupOField vs f with
      | none => simp [hlf] at hp
      | some sub =>
        simp only [hlf, Option.map] at hp
        have hliftId : sub.liftObl false .none = sub := by
          cases sub <;> simp [OVal.liftObl, unitObl_join_none_left]
        rw [hliftId] at hp
        rcases hlkF f sub hlf with ⟨ft, hft, hvs⟩
        simp only [projectPathFC, combineFieldResFC, FacetTree.fields,
                   FacetTree.valTaint, FacetTree.valUnit, lookupField_buildFieldMap_eq, hft]
        rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit,
            taint_join_clean_left, unitObl_join_none_left]
        exact hvs rest sv hp
  · -- field
    intro _ _ f _ _ _ hproj ih aenv hwf henv
    exact valSound_capDepthFC d (valSound_projectOField (ih aenv hwf henv) hproj)
  · -- tuple
    intro _ es vs _ ihes aenv hwf henv
    rcases ihes aenv hwf henv with ⟨hlkL, hsecL, hunitL⟩
    simp only [inferExprFC, finishTupleFC]
    apply valSound_capDepthFC d
    intro p sv hp
    cases p with
    | nil =>
      simp only [OVal.lookupOPath, Option.some.injEq] at hp; subst hp
      simp only [projectPathFC, OVal.totalSecret, OVal.totalUnit, Bool.false_or,
                 unitObl_join_none_left, FacetTree.totalTaint, FacetTree.totalUnit,
                 allFieldsTaint_indexTupleFields, allFieldsUnit_indexTupleFields,
                 taint_join_idemp, taint_join_clean_right, unitObl_join_idemp,
                 unitObl_join_none_right]
      exact ⟨hsecL, hunitL⟩
    | cons idx rest =>
      simp only [OVal.lookupOPath, projectOField] at hp
      cases hli : lookupOIdx vs idx with
      | none => simp [hli] at hp
      | some sub =>
        simp only [hli, Option.map] at hp
        have hliftId : sub.liftObl false .none = sub := by
          cases sub <;> simp [OVal.liftObl, unitObl_join_none_left]
        rw [hliftId] at hp
        rcases hlkL idx sub hli with ⟨ft, hft, hvs⟩
        have hlkTup : lookupField (indexTupleFields 0 (inferListFC d aenv es)) idx = some ft := by
          simpa using (lookupField_indexTupleFields 0 (inferListFC d aenv es) idx).trans hft
        simp only [projectPathFC, combineFieldResFC, FacetTree.fields,
                   FacetTree.valTaint, FacetTree.valUnit, hlkTup]
        rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit]
        have h0 := hvs rest sv hp
        exact ⟨taint_le_trans h0.1 (taint_le_join_right _ _),
               unitObl_le_trans h0.2 (unitObl_le_join_right _ _)⟩
  · -- tupleProj
    intro _ _ idx _ _ _ hproj ih aenv hwf henv
    simp only [inferExprFC]
    apply valSound_capDepthFC d
    have h0 := valSound_projectOField (ih aenv hwf henv) hproj
    intro p sv hp
    have h1 := h0 p sv hp
    rw [projectPathFC_liftScalar_totalTaint, projectPathFC_liftScalar_totalUnit]
    exact ⟨taint_le_trans h1.1 (taint_le_join_right _ _),
           unitObl_le_trans h1.2 (unitObl_le_join_right _ _)⟩
  · -- iteTrue
    intro _ _ _ _ _ cs _ _ _ _ _ ihc iht aenv hwf henv
    have hc := valSound_total (ihc aenv hwf henv)
    have ht := iht aenv hwf henv
    simp only [inferExprFC, combineIfFC]
    exact valSound_liftObl (valSound_merge_left d ht) hc.1 (unitObl_none_le _)
  · -- iteFalse
    intro _ _ _ e cs _ _ _ _ ihc ihe aenv hwf henv
    have hc := valSound_total (ihc aenv hwf henv)
    have he := ihe aenv hwf henv
    have hwfe := wfMapTree_inferExprFC d e aenv hwf
    simp only [inferExprFC, combineIfFC]
    exact valSound_liftObl (valSound_merge_right d hwfe he) hc.1 (unitObl_none_le _)
  · -- matchArm
    intro cenv cenv1 scrut arms pat body sv bv _ hmem hmp _ ihs ihb aenv hwf henv
    have hsrSound := ihs aenv hwf henv
    have hsrTotal := valSound_total hsrSound
    have hsrWF := wfMapTree_inferExprFC d scrut aenv hwf
    have henv1 := matchPatO_sound d pat cenv cenv1 aenv sv _ henv hsrSound hmp
    have hwf1 := wfAEnv_bindPatFC d pat aenv _ hwf hsrWF
    have hbv := ihb _ hwf1 henv1
    have hArmsWF : ∀ t ∈ inferArmsFC d aenv (inferExprFC d aenv scrut) arms, WFMapTree t := by
      intro t ht
      clear hmem hmp ihb hbv henv1 hwf1
      induction arms with
      | nil => cases ht
      | cons hd tl ihtl =>
        rcases hd with ⟨p0, b0⟩
        cases ht with
        | head => exact wfMapTree_inferExprFC d b0 _ (wfAEnv_bindPatFC d p0 aenv _ hwf hsrWF)
        | tail _ htl => exact ihtl htl
    have hMemArm := evalArms_mem_inferArmsFC d aenv (inferExprFC d aenv scrut) arms pat body hmem
    have hArmDom := treePathLe_mergeArmsFC d _ hArmsWF _ hMemArm
    simp only [inferExprFC, finishMatchFC]
    exact valSound_liftObl (valSound_weaken hbv hArmDom) hsrTotal.1 (unitObl_none_le _)
  · -- letPat
    intro cenv cenv1 pat rhs body rv bv _ hmp _ ihr ihb aenv hwf henv
    have hrr := ihr aenv hwf henv
    have hrrWF := wfMapTree_inferExprFC d rhs aenv hwf
    have henv1 := matchPatO_sound d pat cenv cenv1 aenv rv _ henv hrr hmp
    have hwf1 := wfAEnv_bindPatFC d pat aenv _ hwf hrrWF
    exact ihb _ hwf1 henv1
  · -- lam
    intro cenv param body bv _ ihb aenv hwf henv
    have hemptyWF : WFMapTree FacetTree.empty := by
      simp [FacetTree.empty, WFMapTree, NoDupKeys, WFMapFields]
    have hparamSound : ValSound (.scalar 0 false .none) FacetTree.empty :=
      valSound_scalar (taint_clean_le _) (unitObl_none_le _)
    have hbv := valSound_total (ihb _ (wfAEnv_set hwf param hemptyWF) (envSound_set henv param hparamSound))
    simp only [inferExprFC]
    apply valSound_clos
    · rw [finishLamFC_totalTaint_eq]; simpa using hbv.1
    · rw [finishLamFC_totalUnit_eq]; simpa [unitObl_join_none_left] using hbv.2
  · -- app
    intro cenv fn arg s bs u bu av _ _ ihf iha aenv hwf henv
    have hfn := valSound_total (ihf aenv hwf henv)
    have harg := valSound_total (iha aenv hwf henv)
    simp only [OVal.totalSecret, OVal.totalUnit] at hfn
    simp only [inferExprFC]
    apply valSound_capDepthFC d
    apply valSound_scalar
    · rw [boolToTaint_or]
      have hjoin := taint_join_mono hfn.1 harg.1
      simp only [FacetTree.totalTaint, taint_join_idemp]
      exact taint_le_trans hjoin (taint_le_join_left _ _)
    · rw [← unitObl_join_assoc]
      have hjoin := unitObl_join_mono hfn.2 harg.2
      simp only [FacetTree.totalUnit, unitObl_join_idemp]
      exact unitObl_le_trans hjoin (unitObl_le_join_left _ _)
  · -- array
    intro _ es vs _ ihes aenv hwf henv
    rcases ihes aenv hwf henv with ⟨_, hsecL, hunitL⟩
    simp only [inferExprFC, finishArrayFC]
    apply valSound_arr
    · simpa [FacetTree.totalTaint, allFieldsTaint, taint_join_clean_left, taint_join_clean_right] using hsecL
    · simpa [FacetTree.totalUnit, allFieldsUnit, unitObl_join_none_left, unitObl_join_none_right] using hunitL
  · -- index
    intro _ arr idx s isec u iu es n ev _ _ hli iha ihi aenv hwf henv
    have ha := valSound_total (iha aenv hwf henv)
    have hi := valSound_total (ihi aenv hwf henv)
    simp only [OVal.totalSecret, OVal.totalUnit] at ha hi
    have hfs : boolToTaint ev.totalSecret ≤ boolToTaint (oListSecret es) :=
      lookupOIdx_totalSecret_le es n ev hli
    have hfu : ev.totalUnit ≤ oListUnit es :=
      lookupOIdx_totalUnit_le es n ev hli
    simp only [inferExprFC]
    apply valSound_scalar
    · simp only [FacetTree.ofScalar, FacetTree.totalTaint, allFieldsTaint,
                 taint_join_clean_right]
      have h1 : boolToTaint (s || isec || ev.totalSecret) =
          (boolToTaint s).join ((boolToTaint ev.totalSecret).join (boolToTaint isec)) := by
        rw [boolToTaint_or, boolToTaint_or, taint_join_assoc, taint_join_comm (boolToTaint isec)]
      rw [h1, ← taint_join_assoc]
      have hse : (boolToTaint s).join (boolToTaint ev.totalSecret) ≤
          (boolToTaint s).join (boolToTaint (oListSecret es)) :=
        taint_join_mono (taint_le_refl _) hfs
      rw [boolToTaint_or] at ha
      exact taint_join_mono (taint_le_trans hse ha.1) hi.1
    · simp only [FacetTree.ofScalar, FacetTree.totalUnit, allFieldsUnit,
                 unitObl_join_none_right]
      exact unitObl_le_trans (unitObl_join_mono (unitObl_le_refl u) hfu) ha.2
  · -- fields nil
    intro _ aenv _ _
    refine ⟨fun _ _ h => by simp [lookupOField] at h, taint_clean_le _, unitObl_none_le _⟩
  · -- fields cons
    intro _ f _ _ _ _ _ _ ihe ihrest aenv hwf henv
    have hv := ihe aenv hwf henv
    have hvt := valSound_total hv
    rcases ihrest aenv hwf henv with ⟨hlkR, hsecR, hunitR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k sv hlk
      simp only [lookupOField] at hlk
      by_cases hfk : f = k
      · subst hfk
        simp only [↓reduceIte, Option.some.injEq] at hlk; subst hlk
        exact ⟨_, by simp [inferFieldsFC, lookupField], hv⟩
      · simp only [hfk, ↓reduceIte] at hlk
        rcases hlkR k sv hlk with ⟨ft, hft, hvs⟩
        exact ⟨ft, by simp [inferFieldsFC, lookupField, hfk, hft], hvs⟩
    · simp only [oFieldsSecret, boolToTaint_or, inferFieldsFC, allFieldsTaint]
      exact taint_join_mono hvt.1 hsecR
    · simp only [oFieldsUnit, inferFieldsFC, allFieldsUnit]
      exact unitObl_join_mono hvt.2 hunitR
  · -- list nil
    intro _ aenv _ _
    refine ⟨fun _ _ h => by simp [lookupOIdx] at h, taint_clean_le _, unitObl_none_le _⟩
  · -- list cons
    intro _ _ _ _ _ _ _ ihe ihrest aenv hwf henv
    have hv := ihe aenv hwf henv
    have hvt := valSound_total hv
    rcases ihrest aenv hwf henv with ⟨hlkR, hsecR, hunitR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro idx sv hlk
      cases idx with
      | zero =>
        simp only [lookupOIdx, Option.some.injEq] at hlk; subst hlk
        exact ⟨_, rfl, hv⟩
      | succ k =>
        exact hlkR k sv hlk
    · simp only [oListSecret, boolToTaint_or, inferListFC, listTotalTaint]
      exact taint_join_mono hvt.1 hsecR
    · simp only [oListUnit, inferListFC, listTotalUnit]
      exact unitObl_join_mono hvt.2 hunitR


/-! ## 7. Top-Level Non-Leakage Corollaries & Disjoint-Field Precision Guarantees -/

/-- **Zero-Secret-Leak Theorem (Arbitrary Nesting Depth > 4)**:
    If `inferExprFC d aenv e` accepts an expression as non-secret (`totalTaint ≠ .secret`)
    at ANY depth cap `d` (including `MAX_DEPTH = 4`), then NO concrete evaluation
    of `e` can EVER carry a runtime `#secret` flag at ANY nesting depth! -/
theorem zero_secret_leak_any_depth (d : Nat) {cenv : OEnv} {aenv : AEnv} {e : Expr} {v : OVal}
    (hwf : WFAEnv aenv) (henv : EnvSound cenv aenv) (heval : EvalObl cenv e v)
    (hsafe : (inferExprFC d aenv e).totalTaint ≠ .secret) :
    v.totalSecret = false := by
  have hsound := valSound_total (evalObl_sound d heval aenv hwf henv)
  cases hsec : v.totalSecret with
  | false => rfl
  | true =>
    rw [hsec] at hsound
    exact absurd (taint_secret_le_iff.mp hsound.1) hsafe

/-- **Zero-Unit-Obligation-Leak Theorem (Arbitrary Nesting Depth > 4)**:
    If `inferExprFC d aenv e` satisfies `totalUnit ≤ expectedUnit` at ANY depth
    cap `d` (including `MAX_DEPTH = 4`), then every concrete evaluation of `e`
    respects `v.totalUnit ≤ expectedUnit` across ALL nesting depths (including
    tuples, `match` arms, record patterns, lambdas, and depth > 4)! -/
theorem zero_unit_obligation_leak_any_depth (d : Nat) {cenv : OEnv} {aenv : AEnv}
    {e : Expr} {v : OVal} {expectedUnit : UnitObl}
    (hwf : WFAEnv aenv) (henv : EnvSound cenv aenv) (heval : EvalObl cenv e v)
    (hsafe : (inferExprFC d aenv e).totalUnit ≤ expectedUnit) :
    v.totalUnit ≤ expectedUnit := by
  have hsound := valSound_total (evalObl_sound d heval aenv hwf henv)
  exact unitObl_le_trans hsound.2 hsafe

/-- **Combined Callable-Sink Dual-Facet Soundness Theorem**:
    If `callableSinkSafeFC (inferExprFC d aenv e) expectedUnit` holds at ANY
    depth cap `d` (in particular `d = MAX_DEPTH = 4`), then every concrete
    evaluation of `e` is simultaneously `#secret`-free AND respects `expectedUnit`
    across ALL nesting depths! -/
theorem callable_sink_dual_sound (d : Nat) {cenv : OEnv} {aenv : AEnv}
    {e : Expr} {v : OVal} {expectedUnit : UnitObl}
    (hwf : WFAEnv aenv) (henv : EnvSound cenv aenv) (heval : EvalObl cenv e v)
    (hsafe : callableSinkSafeFC (inferExprFC d aenv e) expectedUnit) :
    v.totalSecret = false ∧ v.totalUnit ≤ expectedUnit :=
  ⟨zero_secret_leak_any_depth d hwf henv heval hsafe.1,
   zero_unit_obligation_leak_any_depth d hwf henv heval hsafe.2⟩

/-- **Public-Sink Dual-Facet Soundness Theorem**:
    If `publicSinkSafeFC (inferExprFC d aenv e)` holds, then `v` has ZERO
    secret obligations (`v.totalSecret = false`) and ZERO unit obligations
    (`v.totalUnit = .none`) at every nesting depth! -/
theorem public_sink_dual_sound (d : Nat) {cenv : OEnv} {aenv : AEnv}
    {e : Expr} {v : OVal}
    (hwf : WFAEnv aenv) (henv : EnvSound cenv aenv) (heval : EvalObl cenv e v)
    (hsafe : publicSinkSafeFC (inferExprFC d aenv e)) :
    v.totalSecret = false ∧ v.totalUnit = .none := by
  have h1 : (inferExprFC d aenv e).totalTaint ≠ .secret := by
    rw [hsafe.1]; decide
  have h2 : (inferExprFC d aenv e).totalUnit ≤ .none := by
    rw [hsafe.2]; exact unitObl_le_refl _
  exact ⟨zero_secret_leak_any_depth d hwf henv heval h1,
         unitObl_le_none_iff.mp (zero_unit_obligation_leak_any_depth d hwf henv heval h2)⟩

/-! ### 7.2 Disjoint-Field Precision Theorems (Zero False Positives at Depth ≤ 4) -/

/-- Unit IDs for concrete precision & counterexample theorems. -/
def UNIT_METERS  : UnitId := 1
def UNIT_SECONDS : UnitId := 2
def UNIT_KG      : UnitId := 3

/-- Field IDs for concrete precision & counterexample theorems. -/
def F_PUB   : FieldId := 10
def F_SEC   : FieldId := 20
def F_INNER : FieldId := 30
def F_TOK   : FieldId := 40

/-- S66 Disjoint-Field Precision: projecting public field `.pub` (meters) from a
    record containing a sibling secret field `.sec` (seconds) at `MAX_DEPTH = 4`
    preserves `totalTaint = .clean` and exact `totalUnit = .exact UNIT_METERS`
    (zero false-positive taint or unit pollution from `.sec`!). -/
theorem precision_disjoint_public_field_clean :
    let recExpr := Expr.record
      [ (F_PUB, Expr.lit 42 (.exact UNIT_METERS)),
        (F_SEC, Expr.withSecret (Expr.lit 99 (.exact UNIT_SECONDS))) ]
    let res := inferExprFC MAX_DEPTH [] (.field recExpr F_PUB)
    res.totalTaint = .clean ∧ res.totalUnit = .exact UNIT_METERS := by
  decide

/-- S66 Disjoint-Field Precision across `if` branches: merging two branches that
    both keep `.pub` clean in meters while mutating `.sec` as secret in seconds
    keeps `.pub` clean with exact unit `UNIT_METERS`! -/
theorem precision_disjoint_if_branch_public_field :
    let thn := Expr.record
      [ (F_PUB, Expr.lit 1 (.exact UNIT_METERS)),
        (F_SEC, Expr.withSecret (Expr.lit 7 (.exact UNIT_SECONDS))) ]
    let els := Expr.record
      [ (F_PUB, Expr.lit 2 (.exact UNIT_METERS)),
        (F_SEC, Expr.lit 8 (.exact UNIT_KG)) ]
    let iteExpr := Expr.ite (Expr.lit 1 .none) thn els
    let resPub := inferExprFC MAX_DEPTH [] (.field iteExpr F_PUB)
    let resSec := inferExprFC MAX_DEPTH [] (.field iteExpr F_SEC)
    resPub.totalTaint = .clean ∧ resPub.totalUnit = .exact UNIT_METERS ∧
    resSec.totalTaint = .secret ∧ resSec.totalUnit = .conflict := by
  simp [MAX_DEPTH, UNIT_METERS, UNIT_SECONDS, UNIT_KG, F_PUB, F_SEC,
        inferExprFC, inferFieldsFC, buildFieldMap, setField, combineFieldResFC, combineIfFC,
        mergeTreeFCDirect, mergeFieldsFCDirect, mergeLeftFCDirect, filterFreshFields,
        capDepthFC, capFieldsFC, hasFieldKey, lookupField,
        FacetTree.liftScalar, FacetTree.ofScalar, FacetTree.totalTaint, FacetTree.totalUnit,
        FacetTree.fields, FacetTree.valTaint, FacetTree.valUnit,
        allFieldsTaint, allFieldsUnit, Taint.join, UnitObl.join]

/-! ## 8. Concrete Kernel-Checked (`decide`) Refutations of All 6 Pre-Fix S66 Bug Classes -/

/-- Helper: builds a `k`-deep nested record expression wrapping inner expression `leaf`
    through fields `1, 2, ..., k`. -/
def nestRecordExpr : Nat → Expr → Expr
  | 0, leaf => leaf
  | k + 1, leaf => Expr.record [(k + 1, nestRecordExpr k leaf)]

/-- Helper: builds a `k`-deep nested `FacetTree` wrapping `leaf` through fields `1..k`. -/
def nestFacetTree : Nat → FacetTree → FacetTree
  | 0, leaf => leaf
  | k + 1, leaf => .mk .clean .clean .clean .none .none .none [(k + 1, nestFacetTree k leaf)]

/- Pre-fix buggy depth-capped `field_facets_any_taint` (`static_taint_pure_ext2.zed:82`):
   returns `.clean` at `depth = 0`, silently dropping secrets at depth > 4! -/
mutual
  def anyTaintBuggy : Nat → FacetTree → Taint
    | 0, _ => .clean
    | d + 1, .mk vt et lt _ _ _ fs =>
      ((vt.join et).join lt).join (anyFieldsTaintBuggy d fs)

  def anyFieldsTaintBuggy : Nat → List (FieldId × FacetTree) → Taint
    | _, [] => .clean
    | d, (_, v) :: rest => (anyTaintBuggy d v).join (anyFieldsTaintBuggy d rest)
end

/-- Pre-fix buggy `merge_two_facets` (`static_taint_pure_ext2.zed:51-65`):
    returns `[]` at `depth = 0` AND erases mismatched units to `.none` (`""`)! -/
def mergeUnitBuggy (a b : UnitObl) : UnitObl :=
  if a = b then a else .none

mutual
  def mergeTreeBuggy : Nat → FacetTree → FacetTree → FacetTree
    | 0, .mk vt1 et1 lt1 vu1 eu1 lu1 _, .mk vt2 et2 lt2 vu2 eu2 lu2 _ =>
      .mk (vt1.join vt2) (et1.join et2) (lt1.join lt2)
          (mergeUnitBuggy vu1 vu2) (mergeUnitBuggy eu1 eu2) (mergeUnitBuggy lu1 lu2) []
    | d + 1, .mk vt1 et1 lt1 vu1 eu1 lu1 fs1, .mk vt2 et2 lt2 vu2 eu2 lu2 fs2 =>
      .mk (vt1.join vt2) (et1.join et2) (lt1.join lt2)
          (mergeUnitBuggy vu1 vu2) (mergeUnitBuggy eu1 eu2) (mergeUnitBuggy lu1 lu2)
          (mergeFieldsBuggy d fs1 fs2)

  def mergeFieldsBuggy (d : Nat) :
      List (FieldId × FacetTree) → List (FieldId × FacetTree) → List (FieldId × FacetTree)
    | [], _ => []
    | (k, v1) :: rest, fs2 =>
      let m := match lookupField fs2 k with
        | none => v1
        | some v2 => mergeTreeBuggy d v1 v2
      (k, m) :: mergeFieldsBuggy d rest fs2
end

/-- Pre-fix buggy tuple combinator: drops `field_facets`, joining only top-level `valTaint`. -/
def finishTupleBuggy (elems : List FacetTree) : FacetTree :=
  let vt := elems.foldl (fun acc r => acc.join r.valTaint) .clean
  .mk vt vt .clean .none .none .none []

/-- Pre-fix buggy `finish_match_acc`: resets `field_facets := []` and drops mismatched units. -/
def finishMatchBuggy (arms : List FacetTree) : FacetTree :=
  match arms with
  | [] => FacetTree.empty
  | a :: rest =>
    let vt := rest.foldl (fun acc r => acc.join r.valTaint) a.valTaint
    let vu := rest.foldl (fun acc r => mergeUnitBuggy acc r.valUnit) a.valUnit
    .mk vt vt .clean vu .none .none []

/-- Pre-fix buggy `finish_lam_res`: ignores `br.fields` when computing `lamTaint`/`lamUnit`. -/
def finishLamBuggy (br : FacetTree) : FacetTree :=
  .mk .clean .clean br.valTaint .none .none br.valUnit []

/-- Pre-fix buggy `bind_pat_facet_env`: ignores `sr.fields` when binding record patterns. -/
def bindRecordPatBuggy (env : AEnv) (sr : FacetTree) (x : VarId) : AEnv :=
  aenvSet env x (.mk sr.valTaint sr.elemTaint .clean sr.valUnit .none .none [])

/-- **Bug Class 1 Refutation (Tuples)**:
    Tuple `( { sec: secret_kg }, 0 )` silently leaks under `finishTupleBuggy`
    (`totalTaint = .clean`, `totalUnit = .none`), whereas `inferExprFC MAX_DEPTH`
    fails closed with `totalTaint = .secret` AND `totalUnit = .exact UNIT_KG`. -/
theorem refutation_bug1_tuples :
    let secRec := Expr.record [(F_SEC, Expr.withSecret (Expr.lit 1 (.exact UNIT_KG)))]
    let secTree := inferExprFC MAX_DEPTH [] secRec
    let zeroTree := inferExprFC MAX_DEPTH [] (Expr.lit 0 .none)
    let buggy := finishTupleBuggy [secTree, zeroTree]
    let fixed := inferExprFC MAX_DEPTH [] (Expr.tuple [secRec, Expr.lit 0 .none])
    buggy.totalTaint = .clean ∧ buggy.totalUnit = .none ∧
    fixed.totalTaint = .secret ∧ fixed.totalUnit = .exact UNIT_KG := by
  decide

/-- **Bug Class 2 Refutation (`match` Secret Drop & Unit Erasure)**:
    `match 0 { 0 => { sec: secret_m }, _ => { sec: 1_s } }` drops BOTH `#secret`
    and mismatched unit obligations under `finishMatchBuggy` (`clean` / `none`),
    whereas `inferExprFC MAX_DEPTH` preserves `secret` AND `conflict`! -/
theorem refutation_bug2_match :
    let arm0 := Expr.record [(F_SEC, Expr.withSecret (Expr.lit 1 (.exact UNIT_METERS)))]
    let arm1 := Expr.record [(F_SEC, Expr.lit 2 (.exact UNIT_SECONDS))]
    let buggy := finishMatchBuggy [inferExprFC MAX_DEPTH [] arm0, inferExprFC MAX_DEPTH [] arm1]
    let fixed := inferExprFC MAX_DEPTH []
      (Expr.matchExpr (Expr.lit 0 .none) [(Pat.lit 0, arm0), (Pat.wild, arm1)])
    buggy.totalTaint = .clean ∧ buggy.totalUnit = .none ∧
    fixed.totalTaint = .secret ∧ fixed.totalUnit = .conflict := by
  simp [MAX_DEPTH, UNIT_METERS, UNIT_SECONDS, F_SEC,
        inferExprFC, inferFieldsFC, inferArmsFC, buildFieldMap, setField,
        finishMatchFC, mergeArmsFC, finishMatchBuggy, mergeUnitBuggy,
        mergeTreeFCDirect, mergeFieldsFCDirect, mergeLeftFCDirect, filterFreshFields,
        capDepthFC, capFieldsFC, hasFieldKey, lookupField,
        FacetTree.liftScalar, FacetTree.ofScalar, FacetTree.totalTaint, FacetTree.totalUnit,
        FacetTree.valTaint, FacetTree.valUnit,
        allFieldsTaint, allFieldsUnit, Taint.join, UnitObl.join]

/-- **Bug Class 3 Refutation (Record Patterns, Including After Depth Cap)**:
    Destructuring `let { inner: { tok: y } } = rec in y` leaks under `bindRecordPatBuggy`
    (`clean` / `none`), whereas `inferExprFC` preserves `secret` AND `exact UNIT_KG`
    EVEN when `d = 1` (forcing depth-cap hoisting before pattern destructuring!). -/
theorem refutation_bug3_record_patterns :
    let recExpr := Expr.record
      [(F_INNER, Expr.record [(F_TOK, Expr.withSecret (Expr.lit 7 (.exact UNIT_KG)))])]
    let pat := Pat.recordPat [(F_INNER, Pat.recordPat [(F_TOK, Pat.var 1)])]
    let buggyEnv := bindRecordPatBuggy [] (inferExprFC MAX_DEPTH [] recExpr) 1
    let buggyRes := aenvLookup buggyEnv 1
    let fixedD4 := inferExprFC MAX_DEPTH [] (Expr.letPat pat recExpr (Expr.var 1))
    let fixedD1 := inferExprFC 1 [] (Expr.letPat pat recExpr (Expr.var 1))
    buggyRes.totalTaint = .clean ∧ buggyRes.totalUnit = .none ∧
    fixedD4.totalTaint = .secret ∧ fixedD4.totalUnit = .exact UNIT_KG ∧
    fixedD1.totalTaint = .secret ∧ fixedD1.totalUnit = .exact UNIT_KG := by
  decide

/-- **Bug Class 4 Refutation (Lambdas)**:
    Lambda `fn(_) => { sec: secret_m }` drops nested field obligations from
    `lamTaint`/`lamUnit` under `finishLamBuggy`, whereas `inferExprFC MAX_DEPTH`
    hoists `secret` into `lamTaint` and `exact UNIT_METERS` into `lamUnit`! -/
theorem refutation_bug4_lambdas :
    let body := Expr.record [(F_SEC, Expr.withSecret (Expr.lit 5 (.exact UNIT_METERS)))]
    let buggy := finishLamBuggy (inferExprFC MAX_DEPTH [] body)
    let fixed := inferExprFC MAX_DEPTH [] (Expr.lam 1 body)
    buggy.lamTaint = .clean ∧ buggy.lamUnit = .none ∧
    fixed.lamTaint = .secret ∧ fixed.lamUnit = .exact UNIT_METERS := by
  decide

/-- **Bug Class 5 Refutation (Arbitrary Depth > 4 Secret Drop — Depth 5 & Depth 6)**:
    A 5-deep and 6-deep nested `#secret` record silently becomes `.clean` under
    `anyTaintBuggy MAX_DEPTH` and `mergeTreeBuggy MAX_DEPTH`, whereas
    `capDepthFC MAX_DEPTH`, `mergeTreeFCDirect MAX_DEPTH`, `loadEnvFC`/`storeEnvFC`,
    and `inferExprFC MAX_DEPTH` ALL preserve `.secret` with ZERO loss! -/
theorem refutation_bug5_depth_gt_4_secret :
    let leafSec := FacetTree.ofScalar .secret .none
    let deep5 := nestFacetTree 5 leafSec
    let deep6 := nestFacetTree 6 leafSec
    let empty5 := nestFacetTree 5 FacetTree.empty
    let buggyScan5 := anyTaintBuggy MAX_DEPTH deep5
    let buggyMerge5 := (mergeTreeBuggy MAX_DEPTH deep5 empty5).totalTaint
    let fixedCap5 := (capDepthFC MAX_DEPTH deep5).totalTaint
    let fixedCap6 := (capDepthFC MAX_DEPTH deep6).totalTaint
    let fixedMerge5 := (mergeTreeFCDirect MAX_DEPTH deep5 empty5).totalTaint
    let fixedEnv6 := (loadEnvFC MAX_DEPTH [0] (storeEnvFC MAX_DEPTH [0] deep6 [])).totalTaint
    let fixedExpr6 := (inferExprFC MAX_DEPTH []
      (nestRecordExpr 6 (Expr.withSecret (Expr.lit 1 .none)))).totalTaint
    buggyScan5 = .clean ∧ buggyMerge5 = .clean ∧
    fixedCap5 = .secret ∧ fixedCap6 = .secret ∧
    fixedMerge5 = .secret ∧ fixedEnv6 = .secret ∧ fixedExpr6 = .secret := by
  simp [MAX_DEPTH, nestRecordExpr, nestFacetTree,
        inferExprFC, inferFieldsFC, buildFieldMap, setField,
        mergeTreeFCDirect, mergeFieldsFCDirect, mergeLeftFCDirect, filterFreshFields,
        capDepthFC, capFieldsFC, hasFieldKey, lookupField,
        FacetTree.liftScalar, FacetTree.ofScalar, FacetTree.empty, FacetTree.totalTaint,
        allFieldsTaint, storeEnvFC, storeFieldsEnvFC, loadEnvFC, loadFieldsEnvFC,
        flatEnvSet, flatEnvLookup, anyTaintBuggy, anyFieldsTaintBuggy,
        mergeTreeBuggy, mergeFieldsBuggy, Taint.join]

/-- **Bug Class 6 Refutation (Depth > 4 Unit-Obligation Drop & Mismatch Erasure)**:
    1. A 6-deep nested `UNIT_METERS` record loses its unit obligation under
       `mergeTreeBuggy MAX_DEPTH` (`totalUnit = .none`), whereas `mergeTreeFCDirect`,
       `loadEnvFC`/`storeEnvFC`, and `inferExprFC MAX_DEPTH` preserve `exact UNIT_METERS`.
    2. Branching `if c then 1_m else 2_s` erases units to `.none` under
       `mergeTreeBuggy`, whereas `inferExprFC MAX_DEPTH` fails closed to `.conflict`! -/
theorem refutation_bug6_depth_gt_4_and_mismatch_unit :
    let deep6m := nestFacetTree 6 (FacetTree.ofScalar .clean (.exact UNIT_METERS))
    let empty6 := nestFacetTree 6 FacetTree.empty
    let buggyDeep := (mergeTreeBuggy MAX_DEPTH deep6m empty6).totalUnit
    let fixedDeepMerge := (mergeTreeFCDirect MAX_DEPTH deep6m empty6).totalUnit
    let fixedDeepEnv := (loadEnvFC MAX_DEPTH [0] (storeEnvFC MAX_DEPTH [0] deep6m [])).totalUnit
    let fixedDeepExpr := (inferExprFC MAX_DEPTH []
      (nestRecordExpr 6 (Expr.lit 1 (.exact UNIT_METERS)))).totalUnit
    let buggyMismatch := (mergeTreeBuggy MAX_DEPTH
      (FacetTree.ofScalar .clean (.exact UNIT_METERS))
      (FacetTree.ofScalar .clean (.exact UNIT_SECONDS))).totalUnit
    let fixedMismatch := (inferExprFC MAX_DEPTH []
      (Expr.ite (Expr.lit 1 .none)
        (Expr.lit 1 (.exact UNIT_METERS))
        (Expr.lit 2 (.exact UNIT_SECONDS)))).totalUnit
    buggyDeep = .none ∧ buggyMismatch = .none ∧
    fixedDeepMerge = .exact UNIT_METERS ∧ fixedDeepEnv = .exact UNIT_METERS ∧
    fixedDeepExpr = .exact UNIT_METERS ∧ fixedMismatch = .conflict := by
  simp [MAX_DEPTH, UNIT_METERS, UNIT_SECONDS, nestRecordExpr, nestFacetTree,
        inferExprFC, inferFieldsFC, buildFieldMap, setField, combineIfFC,
        mergeTreeFCDirect, mergeFieldsFCDirect, mergeLeftFCDirect, filterFreshFields,
        capDepthFC, capFieldsFC, hasFieldKey, lookupField,
        FacetTree.liftScalar, FacetTree.ofScalar, FacetTree.empty, FacetTree.totalUnit,
        allFieldsUnit, storeEnvFC, storeFieldsEnvFC, loadEnvFC, loadFieldsEnvFC,
        flatEnvSet, flatEnvLookup, mergeTreeBuggy, mergeFieldsBuggy, mergeUnitBuggy,
        UnitObl.join]

end ZedVerify.Stage1S66FailClosedFacetJoinDepthSound
