/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Block, `for`, and `loop` Trailing Record Literal ↔ Dot-Field Assignment Sugaring
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BlockFieldDotSugaringSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Identifiers, Values, Environments, Canonical Sorted Records & Effect Traces
      - `VarId`, `FieldId`, `EffEvent`, `Trace`, `Val`, `Env`, `EvalRes`
      - `recLookup`, `recInsertSorted`, `recCanon`, `isSortedFields`, `noDupKeys`
      - `recLookup_insertSorted_same`, `recLookup_insertSorted_ne`
      - `recInsertSorted_sorted`, `recCanon_sorted`, `recLookup_recCanon`
      - `sorted_eq_of_lookup_eq`, `recCanon_eq_of_lookup_eq` (canonical record extensionality)

    Part 2 — Zed Core Expression, Statement, and Four-Form Block AST & Static Checks
      - `Expr` (arithmetic, comparisons, `if`, field projection, record literal, `emit`, `trap`)
      - `Stmt` (`localBind`, `dotBind`, `nextBind`, `effStmt`, `retStmt`)
      - `Block`, `BlockForm` (`Form 0`–`Form 3` + fail-closed `E_BLOCK_BARE_WITH_EXPOSED`, `E_RES_DUPLICATE`)
      - `freeInExpr`, `freeInFieldExprs`, `fieldsNoDup`, `noFieldCapture`, `disjointFromStmts`
      - `canSugarBlock`, `canDesugarBlock`

    Part 3 — Big-Step Operational Semantics & Environment Coincidence (Frame) Lemmas
      - `evalExpr`, `evalFieldExprs`, `evalStmt`, `evalStmts`, `evalBlock`
      - `evalStmts_append` (exact sequential composition with trace & trap/return propagation)
      - `evalExpr_env_agree` & `evalFieldExprs_env_agree` (mutual coincidence theorem)
      - `evalExpr_bind_fresh` & `evalFieldExprs_bind_fresh` (lexical non-capture frame lemmas)

    Part 4 — Block Field Dot-Sugaring & Desugaring Soundness and Round-Trip Equivalence
      - `fieldsToDotStmts`, `sugarBlock`, `desugarBlock`
      - `evalFieldExprs_eq_evalDotStmts` (core lockstep induction under `noFieldCapture`)
      - `block_dot_sugaring_sound` (exact semantic equivalence: value, record, `nexts`, trace, traps, returns)
      - `block_dot_sugaring_form_transition` (Form 1/3 → Form 2 with exact exposed field set)
      - `block_dot_desugaring_sound` (reverse Form 2 → Form 3 equivalence)
      - `desugar_after_sugar` (exact syntactic round-trip inverse)
      - `pure_dot_fields_reorder_sound` (order-independence of pure non-capturing dot-fields)

    Part 5 — Conditional `if..else` Branch-Wise Sugaring & Exposed-Field Agreement
      - `IfBlock`, `evalIfBlock`, `sugarIfBlock`, `exposedFieldSet`
      - `if_block_dot_sugaring_sound` (semantic equivalence + `E_BRANCH_EXPOSED_MISMATCH` preservation)

    Part 6 — `for` Comprehension Body Dot-Sugaring Soundness
      - `ForLoop`, `evalForLoop`, `sugarForLoop`
      - `for_body_dot_sugaring_sound` (exact array, trace, and trap/return equivalence for all input lists)

    Part 7 — `loop` Generation Body Dot-Sugaring Soundness (`initial`, `while`, `x'` Carry-Forward & Frames)
      - `InitDecl`, `GenLoop`, `applyCarryForward`, `evalGenLoop`, `sugarGenLoop`
      - `gen_loop_dot_sugaring_sound` (exact frame history, final state, and trace equivalence for all fuel)
      - `evalGenLoopForm2` & `gen_loop_form2_dot_sugaring_sound` (Form 2 `initial .x` frame merge)

    Part 8 — Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`) & Kernel Witnesses (`decide`)
      - `neg_ctrl_empty_record_becomes_form0` (dropping `fields ≠ []`)
      - `neg_ctrl_field_capture_breaks_equiv` (dropping `noFieldCapture`)
      - `neg_ctrl_duplicate_field_breaks_equiv` (dropping `fieldsNoDup`)
      - `neg_ctrl_stmt_collision_breaks_scope` (dropping `disjointFromStmts` / `E_RES_DUPLICATE`)
      - `neg_ctrl_prior_exposed_breaks_field_set` (dropping `exposedNames b.stmts = []`)
      - `neg_ctrl_effect_reorder_breaks_trace` (reordering effectful fields)
      - `neg_ctrl_trap_reorder_breaks_error` (reordering trapping fields)
      - `neg_ctrl_exposed_initial_breaks_loop` (dropping `allInitsLocal` in `loop`)
      - Executable kernel-checked positive witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BlockFieldDotSugaringSound.lean
-/

namespace ZedVerify.BlockFieldDotSugaringSound

/-! ============================================================================
    Part 1: Identifiers, Values, Environments, Canonical Records & Effect Traces
    ============================================================================ -/

/-- Variable identifier (canonical interned `Nat` symbol ID). -/
abbrev VarId := Nat

/-- Record / block exposed field identifier (canonical interned `Nat` key). -/
abbrev FieldId := Nat

/-- Observable effect event: `(portId, payload)`. -/
abbrev EffEvent := Nat × Int

/-- Ordered log of observable side effects emitted during evaluation. -/
abbrev Trace := List EffEvent

/-- Runtime trap code for attempting to read a value from a Form 0 (empty) block. -/
def ERR_EMPTY_BLOCK : Nat := 1001

/-- Runtime trap code for unbound variable lookup. -/
def ERR_UNBOUND_VAR : Nat := 1002

/-- Runtime trap code for dynamic type mismatch. -/
def ERR_TYPE_MISMATCH : Nat := 1003

/-- Runtime trap code for missing record field projection. -/
def ERR_MISSING_FIELD : Nat := 1004

/-- Core Zed runtime value domain. -/
inductive Val where
  | int  : Int → Val
  | bool : Bool → Val
  | record : List (FieldId × Val) → Val
  | arr  : List Val → Val
  deriving Repr

mutual
  def valDecEq : (a b : Val) → Decidable (a = b)
    | .int a, .int b =>
      match decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .bool a, .bool b =>
      match decEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .record a, .record b =>
      match fieldValListDecEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .arr a, .arr b =>
      match valListDecEq a b with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
    | .int _, .bool _ | .int _, .record _ | .int _, .arr _
    | .bool _, .int _ | .bool _, .record _ | .bool _, .arr _
    | .record _, .int _ | .record _, .bool _ | .record _, .arr _
    | .arr _, .int _ | .arr _, .bool _ | .arr _, .record _ =>
      isFalse (by intro h; cases h)

  def valListDecEq : (a b : List Val) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      match valDecEq x y, valListDecEq xs ys with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h1, _ => isFalse (by intro h; injection h with h' _; exact h1 h')
      | _, isFalse h2 => isFalse (by intro h; injection h with _ h'; exact h2 h')
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

  def fieldValListDecEq : (a b : List (FieldId × Val)) → Decidable (a = b)
    | [], [] => isTrue rfl
    | (f1, v1) :: xs, (f2, v2) :: ys =>
      match decEq f1 f2, valDecEq v1 v2, fieldValListDecEq xs ys with
      | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
      | isFalse h1, _, _ => isFalse (by intro h; injection h with hp _; injection hp with hf _; exact h1 hf)
      | _, isFalse h2, _ => isFalse (by intro h; injection h with hp _; injection hp with _ hv; exact h2 hv)
      | _, _, isFalse h3 => isFalse (by intro h; injection h with _ htl; exact h3 htl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq Val := valDecEq

/-- Lexical environment mapping `VarId` to `Val` (most recent binding at head). -/
abbrev Env := List (VarId × Val)

/-- Look up a variable in a lexical environment. -/
def envLookup (ρ : Env) (x : VarId) : Option Val :=
  match ρ with
  | [] => none
  | (y, v) :: rest => if y == x then some v else envLookup rest x

/-- Extend a lexical environment with a new binding `x ↦ v`. -/
def envBind (ρ : Env) (x : VarId) (v : Val) : Env :=
  (x, v) :: ρ

theorem envLookup_bind_same (ρ : Env) (x : VarId) (v : Val) :
    envLookup (envBind ρ x v) x = some v := by
  simp [envBind, envLookup]

theorem envLookup_bind_ne (ρ : Env) (x y : VarId) (v : Val) (hne : x ≠ y) :
    envLookup (envBind ρ x v) y = envLookup ρ y := by
  have hbeq : (x == y) = false := beq_false_of_ne hne
  simp [envBind, envLookup, hbeq]

/-- Evaluation result carrying either a normal value, an early `return`, or a runtime trap,
    paired with the exact observable effect trace emitted up to that point. -/
inductive EvalRes (α : Type) where
  | ok   : α → Trace → EvalRes α
  | ret  : Val → Trace → EvalRes α
  | trap : Nat → Trace → EvalRes α
  deriving Repr, DecidableEq

/-- Look up a field in an association list of record fields. -/
def recLookup (fs : List (FieldId × Val)) (k : FieldId) : Option Val :=
  match fs with
  | [] => none
  | (f, v) :: rest => if f == k then some v else recLookup rest k

/-- Insert `(f, v)` into a strictly-increasing-by-key field list (overwriting if equal). -/
def recInsertSorted (f : FieldId) (v : Val) : List (FieldId × Val) → List (FieldId × Val)
  | [] => [(f, v)]
  | (g, w) :: rest =>
    if f < g then (f, v) :: (g, w) :: rest
    else if f == g then (f, v) :: rest
    else (g, w) :: recInsertSorted f v rest

/-- Canonicalize a field list into strictly increasing `FieldId` order
    under left-to-right insertion. -/
def recCanonAux (acc : List (FieldId × Val)) : List (FieldId × Val) → List (FieldId × Val)
  | [] => acc
  | (f, v) :: rest => recCanonAux (recInsertSorted f v acc) rest

/-- Canonical sorted record representation (modeling Zed's ASCII-sorted closed structural records). -/
def recCanon (fs : List (FieldId × Val)) : List (FieldId × Val) :=
  recCanonAux [] fs

/-- Predicate: every key in `fs` is strictly greater than `lo`. -/
def allKeysGt (lo : FieldId) : List (FieldId × Val) → Prop
  | [] => True
  | (k, _) :: rest => lo < k ∧ allKeysGt lo rest

/-- Predicate: field keys are strictly increasing (`k_1 < k_2 < ... < k_n`). -/
def isSortedFields : List (FieldId × Val) → Prop
  | [] => True
  | (k, _) :: rest => allKeysGt k rest ∧ isSortedFields rest

theorem allKeysGt_mono {a b : FieldId} {fs : List (FieldId × Val)}
    (hab : a < b) (h : allKeysGt b fs) : allKeysGt a fs := by
  induction fs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    exact ⟨Nat.lt_trans hab h.1, ih h.2⟩

theorem allKeysGt_insertSorted {lo f : FieldId} {v : Val} {fs : List (FieldId × Val)}
    (hlo : lo < f) (hfs : allKeysGt lo fs) :
    allKeysGt lo (recInsertSorted f v fs) := by
  induction fs with
  | nil => exact ⟨hlo, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨g, w⟩
    simp only [recInsertSorted]
    by_cases hlt : f < g
    · simp only [hlt, ite_true]
      exact ⟨hlo, hfs⟩
    · simp only [hlt, ite_false]
      by_cases heq : f == g
      · simp only [heq, ite_true]
        exact ⟨hlo, hfs.2⟩
      · simp only [heq]
        exact ⟨hfs.1, ih hfs.2⟩

theorem recInsertSorted_sorted (f : FieldId) (v : Val) {fs : List (FieldId × Val)}
    (h : isSortedFields fs) : isSortedFields (recInsertSorted f v fs) := by
  induction fs with
  | nil => exact ⟨trivial, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨g, w⟩
    simp only [recInsertSorted]
    by_cases hlt : f < g
    · simp only [hlt, ite_true]
      exact ⟨⟨hlt, allKeysGt_mono hlt h.1⟩, h⟩
    · simp only [hlt, ite_false]
      by_cases heq : f == g
      · simp only [heq, ite_true]
        have hfg : f = g := eq_of_beq heq
        subst hfg
        exact h
      · simp only [heq]
        have hne : f ≠ g := fun h => heq (by subst h; simp)
        have hgf : g < f := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
        exact ⟨allKeysGt_insertSorted hgf h.1, ih h.2⟩

theorem recCanonAux_sorted (acc fs : List (FieldId × Val)) (hacc : isSortedFields acc) :
    isSortedFields (recCanonAux acc fs) := by
  induction fs generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨f, v⟩
    exact ih (recInsertSorted f v acc) (recInsertSorted_sorted f v hacc)

theorem recCanon_sorted (fs : List (FieldId × Val)) : isSortedFields (recCanon fs) :=
  recCanonAux_sorted [] fs trivial

theorem recLookup_insertSorted_same (f : FieldId) (v : Val) (fs : List (FieldId × Val)) :
    recLookup (recInsertSorted f v fs) f = some v := by
  induction fs with
  | nil => simp [recInsertSorted, recLookup]
  | cons hd tl ih =>
    rcases hd with ⟨g, w⟩
    simp only [recInsertSorted]
    by_cases hlt : f < g
    · simp [hlt, recLookup]
    · simp only [hlt, ite_false]
      by_cases heq : f == g
      · simp [heq, recLookup]
      · simp only [heq]
        have hne : g ≠ f := fun h => heq (by subst h; simp)
        have hbeq : (g == f) = false := beq_false_of_ne hne
        simp only [recLookup, hbeq, Bool.false_eq_true, ite_false]
        exact ih

theorem recLookup_insertSorted_ne (f k : FieldId) (v : Val) (fs : List (FieldId × Val))
    (hne : f ≠ k) :
    recLookup (recInsertSorted f v fs) k = recLookup fs k := by
  have hfk : (f == k) = false := beq_false_of_ne hne
  induction fs with
  | nil => simp [recInsertSorted, recLookup, hfk]
  | cons hd tl ih =>
    rcases hd with ⟨g, w⟩
    simp only [recInsertSorted]
    by_cases hlt : f < g
    · simp [hlt, recLookup, hfk]
    · simp only [hlt, ite_false]
      by_cases heq : f == g
      · have hfg : f = g := eq_of_beq heq
        subst hfg
        simp [recLookup, hfk]
      · rw [ite_eq_right heq]
        simp only [recLookup]
        by_cases hgk : g == k
        · rw [ite_eq_left hgk, ite_eq_left hgk]
        · rw [ite_eq_right hgk, ite_eq_right hgk]
          exact ih

theorem recLookup_none_of_allKeysGt {lo k : FieldId} {fs : List (FieldId × Val)}
    (hle : k ≤ lo) (h : allKeysGt lo fs) : recLookup fs k = none := by
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, w⟩
    have hne : g ≠ k := Nat.ne_of_gt (Nat.lt_of_le_of_lt hle h.1)
    have hbeq : (g == k) = false := beq_false_of_ne hne
    simp [recLookup, hbeq, ih h.2]

/-- Extensionality for canonical sorted records:
    two strictly-sorted field lists with identical `recLookup` for every key are literally equal. -/
theorem sorted_eq_of_lookup_eq {fs1 fs2 : List (FieldId × Val)}
    (hs1 : isSortedFields fs1) (hs2 : isSortedFields fs2)
    (hlook : ∀ k, recLookup fs1 k = recLookup fs2 k) : fs1 = fs2 := by
  induction fs1 generalizing fs2 with
  | nil =>
    cases fs2 with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨k, v⟩
      have hk := hlook k
      simp [recLookup] at hk
  | cons hd1 tl1 ih =>
    rcases hd1 with ⟨k1, v1⟩
    cases fs2 with
    | nil =>
      have hk := hlook k1
      simp [recLookup] at hk
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, v2⟩
      by_cases hlt1 : k1 < k2
      · have hk := hlook k1
        have hnone : recLookup tl2 k1 = none :=
          recLookup_none_of_allKeysGt (Nat.le_of_lt hlt1) hs2.1
        have hne : (k2 == k1) = false := beq_false_of_ne (Nat.ne_of_gt hlt1)
        simp [recLookup, hne, hnone] at hk
      · by_cases hlt2 : k2 < k1
        · have hk := hlook k2
          have hnone : recLookup tl1 k2 = none :=
            recLookup_none_of_allKeysGt (Nat.le_of_lt hlt2) hs1.1
          have hne : (k1 == k2) = false := beq_false_of_ne (Nat.ne_of_gt hlt2)
          simp [recLookup, hne, hnone] at hk
        · have heq : k1 = k2 := Nat.le_antisymm (Nat.le_of_not_lt hlt2) (Nat.le_of_not_lt hlt1)
          subst heq
          have hv : v1 = v2 := by
            have hk := hlook k1
            simp [recLookup] at hk
            exact hk
          subst hv
          have htl : tl1 = tl2 := ih hs1.2 hs2.2 (fun k => by
            by_cases hkk : k1 = k
            · subst hkk
              rw [recLookup_none_of_allKeysGt (Nat.le_refl k1) hs1.1,
                  recLookup_none_of_allKeysGt (Nat.le_refl k1) hs2.1]
            · have hk := hlook k
              have hbeq : (k1 == k) = false := beq_false_of_ne hkk
              simp [recLookup, hbeq] at hk
              exact hk)
          rw [htl]

/-- Boolean check that a key `k` appears in a list of keys. -/
def keyIn (k : FieldId) (ks : List FieldId) : Bool :=
  ks.any (fun x => x == k)

/-- Boolean check that a list of keys has no duplicates. -/
def noDupKeys : List FieldId → Bool
  | [] => true
  | k :: rest => !keyIn k rest && noDupKeys rest

theorem recLookup_none_of_not_keyIn {fs : List (FieldId × Val)} {k : FieldId}
    (h : keyIn k (fs.map Prod.fst) = false) : recLookup fs k = none := by
  induction fs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, v⟩
    simp [keyIn] at h
    have hne : (f == k) = false := beq_false_of_ne (by intro heq; exact h.1 heq)
    simp [recLookup, hne]
    exact ih (by simp [keyIn]; exact h.2)

theorem recLookup_recCanonAux_of_nodup (acc fs : List (FieldId × Val))
    (hnodup : noDupKeys (fs.map Prod.fst) = true) (k : FieldId) :
    recLookup (recCanonAux acc fs) k =
      match recLookup fs k with
      | some v => some v
      | none => recLookup acc k := by
  induction fs generalizing acc with
  | nil => simp [recCanonAux, recLookup]
  | cons hd tl ih =>
    rcases hd with ⟨f, v⟩
    simp only [List.map, noDupKeys, Bool.and_eq_true, Bool.not_eq_true'] at hnodup
    rcases hnodup with ⟨hnotIn, htlNoDup⟩
    simp only [recCanonAux]
    rw [ih (recInsertSorted f v acc) htlNoDup]
    by_cases hfk : f = k
    · subst hfk
      have hnone : recLookup tl f = none := recLookup_none_of_not_keyIn hnotIn
      simp [recLookup, hnone, recLookup_insertSorted_same]
    · have hbeq : (f == k) = false := beq_false_of_ne hfk
      simp only [recLookup, hbeq, Bool.false_eq_true, ite_false]
      cases htl : recLookup tl k with
      | some w => rfl
      | none => exact recLookup_insertSorted_ne f k v acc hfk

/-- Canonicalization preserves `recLookup` on every distinct-key field list. -/
theorem recLookup_recCanon {fs : List (FieldId × Val)}
    (hnodup : noDupKeys (fs.map Prod.fst) = true) (k : FieldId) :
    recLookup (recCanon fs) k = recLookup fs k := by
  unfold recCanon
  rw [recLookup_recCanonAux_of_nodup [] fs hnodup k]
  cases recLookup fs k <;> rfl

/-- Two distinct-key field lists with identical `recLookup` canonicalize to the exact same list. -/
theorem recCanon_eq_of_lookup_eq {fs1 fs2 : List (FieldId × Val)}
    (hd1 : noDupKeys (fs1.map Prod.fst) = true)
    (hd2 : noDupKeys (fs2.map Prod.fst) = true)
    (hlook : ∀ k, recLookup fs1 k = recLookup fs2 k) :
    recCanon fs1 = recCanon fs2 := by
  apply sorted_eq_of_lookup_eq (recCanon_sorted fs1) (recCanon_sorted fs2)
  intro k
  rw [recLookup_recCanon hd1 k, recLookup_recCanon hd2 k]
  exact hlook k

/-- Sort a list of `FieldId`s into strictly increasing deduplicated canonical order. -/
def insertKeySorted (k : FieldId) : List FieldId → List FieldId
  | [] => [k]
  | g :: rest =>
    if k < g then k :: g :: rest
    else if k == g then k :: rest
    else g :: insertKeySorted k rest

def sortKeys : List FieldId → List FieldId
  | [] => []
  | k :: rest => insertKeySorted k (sortKeys rest)

/-! ============================================================================
    Part 2: Zed Core Expression, Statement, and Four-Form Block AST & Static Checks
    ============================================================================ -/

/-- Core Zed expressions, including record literals `{ f1: e1, ..., fk: ek }`,
    field projections `e.f`, observable `emit` effects, and runtime `trap`s. -/
inductive Expr where
  | litInt    : Int → Expr
  | litBool   : Bool → Expr
  | var       : VarId → Expr
  | add       : Expr → Expr → Expr
  | sub       : Expr → Expr → Expr
  | mul       : Expr → Expr → Expr
  | lt        : Expr → Expr → Expr
  | eq        : Expr → Expr → Expr
  | ifExpr    : Expr → Expr → Expr → Expr
  | fieldProj : Expr → FieldId → Expr
  | recLit    : List (FieldId × Expr) → Expr
  | emit      : Nat → Expr → Expr
  | trap      : Nat → Expr
  deriving Repr

mutual
  def exprBeq : Expr → Expr → Bool
    | .litInt a, .litInt b => a == b
    | .litBool a, .litBool b => a == b
    | .var a, .var b => a == b
    | .add a1 a2, .add b1 b2 => exprBeq a1 b1 && exprBeq a2 b2
    | .sub a1 a2, .sub b1 b2 => exprBeq a1 b1 && exprBeq a2 b2
    | .mul a1 a2, .mul b1 b2 => exprBeq a1 b1 && exprBeq a2 b2
    | .lt a1 a2, .lt b1 b2 => exprBeq a1 b1 && exprBeq a2 b2
    | .eq a1 a2, .eq b1 b2 => exprBeq a1 b1 && exprBeq a2 b2
    | .ifExpr c1 t1 f1, .ifExpr c2 t2 f2 => exprBeq c1 c2 && exprBeq t1 t2 && exprBeq f1 f2
    | .fieldProj e1 f1, .fieldProj e2 f2 => exprBeq e1 e2 && (f1 == f2)
    | .recLit fs1, .recLit fs2 => fieldExprListBeq fs1 fs2
    | .emit p1 e1, .emit p2 e2 => (p1 == p2) && exprBeq e1 e2
    | .trap c1, .trap c2 => c1 == c2
    | _, _ => false

  def fieldExprListBeq : List (FieldId × Expr) → List (FieldId × Expr) → Bool
    | [], [] => true
    | (f1, e1) :: xs, (f2, e2) :: ys => (f1 == f2) && exprBeq e1 e2 && fieldExprListBeq xs ys
    | _, _ => false
end

mutual
  theorem exprBeq_refl (a : Expr) : exprBeq a a = true := by
    match a with
    | .litInt _ | .litBool _ | .var _ | .trap _ => simp [exprBeq]
    | .add e1 e2 | .sub e1 e2 | .mul e1 e2 | .lt e1 e2 | .eq e1 e2 =>
      simp [exprBeq, exprBeq_refl e1, exprBeq_refl e2]
    | .ifExpr c t f => simp [exprBeq, exprBeq_refl c, exprBeq_refl t, exprBeq_refl f]
    | .fieldProj e _ | .emit _ e => simp [exprBeq, exprBeq_refl e]
    | .recLit fs => exact fieldExprListBeq_refl fs

  theorem fieldExprListBeq_refl (fs : List (FieldId × Expr)) : fieldExprListBeq fs fs = true := by
    match fs with
    | [] => rfl
    | (_, e) :: rest => simp [fieldExprListBeq, exprBeq_refl e, fieldExprListBeq_refl rest]
end

mutual
  theorem exprBeq_sound (a b : Expr) (h : exprBeq a b = true) : a = b := by
    match a, b with
    | .litInt a1, .litInt b1 => simp [exprBeq] at h; rw [h]
    | .litBool a1, .litBool b1 => simp [exprBeq] at h; rw [h]
    | .var a1, .var b1 => simp [exprBeq] at h; rw [h]
    | .add a1 a2, .add b1 b2 =>
      simp only [exprBeq, Bool.and_eq_true] at h
      rw [exprBeq_sound a1 b1 h.1, exprBeq_sound a2 b2 h.2]
    | .sub a1 a2, .sub b1 b2 =>
      simp only [exprBeq, Bool.and_eq_true] at h
      rw [exprBeq_sound a1 b1 h.1, exprBeq_sound a2 b2 h.2]
    | .mul a1 a2, .mul b1 b2 =>
      simp only [exprBeq, Bool.and_eq_true] at h
      rw [exprBeq_sound a1 b1 h.1, exprBeq_sound a2 b2 h.2]
    | .lt a1 a2, .lt b1 b2 =>
      simp only [exprBeq, Bool.and_eq_true] at h
      rw [exprBeq_sound a1 b1 h.1, exprBeq_sound a2 b2 h.2]
    | .eq a1 a2, .eq b1 b2 =>
      simp only [exprBeq, Bool.and_eq_true] at h
      rw [exprBeq_sound a1 b1 h.1, exprBeq_sound a2 b2 h.2]
    | .ifExpr c1 t1 f1, .ifExpr c2 t2 f2 =>
      simp only [exprBeq, Bool.and_eq_true] at h
      rw [exprBeq_sound c1 c2 h.1.1, exprBeq_sound t1 t2 h.1.2, exprBeq_sound f1 f2 h.2]
    | .fieldProj e1 f1, .fieldProj e2 f2 =>
      simp only [exprBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [exprBeq_sound e1 e2 h.1, h.2]
    | .recLit fs1, .recLit fs2 =>
      rw [fieldExprListBeq_sound fs1 fs2 h]
    | .emit p1 e1, .emit p2 e2 =>
      simp only [exprBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, exprBeq_sound e1 e2 h.2]
    | .trap c1, .trap c2 => simp [exprBeq] at h; rw [h]
    | .litInt _, .litBool _ | .litInt _, .var _ | .litInt _, .add _ _ | .litInt _, .sub _ _
    | .litInt _, .mul _ _ | .litInt _, .lt _ _ | .litInt _, .eq _ _ | .litInt _, .ifExpr _ _ _
    | .litInt _, .fieldProj _ _ | .litInt _, .recLit _ | .litInt _, .emit _ _ | .litInt _, .trap _
    | .litBool _, .litInt _ | .litBool _, .var _ | .litBool _, .add _ _ | .litBool _, .sub _ _
    | .litBool _, .mul _ _ | .litBool _, .lt _ _ | .litBool _, .eq _ _ | .litBool _, .ifExpr _ _ _
    | .litBool _, .fieldProj _ _ | .litBool _, .recLit _ | .litBool _, .emit _ _ | .litBool _, .trap _
    | .var _, .litInt _ | .var _, .litBool _ | .var _, .add _ _ | .var _, .sub _ _
    | .var _, .mul _ _ | .var _, .lt _ _ | .var _, .eq _ _ | .var _, .ifExpr _ _ _
    | .var _, .fieldProj _ _ | .var _, .recLit _ | .var _, .emit _ _ | .var _, .trap _
    | .add _ _, .litInt _ | .add _ _, .litBool _ | .add _ _, .var _ | .add _ _, .sub _ _
    | .add _ _, .mul _ _ | .add _ _, .lt _ _ | .add _ _, .eq _ _ | .add _ _, .ifExpr _ _ _
    | .add _ _, .fieldProj _ _ | .add _ _, .recLit _ | .add _ _, .emit _ _ | .add _ _, .trap _
    | .sub _ _, .litInt _ | .sub _ _, .litBool _ | .sub _ _, .var _ | .sub _ _, .add _ _
    | .sub _ _, .mul _ _ | .sub _ _, .lt _ _ | .sub _ _, .eq _ _ | .sub _ _, .ifExpr _ _ _
    | .sub _ _, .fieldProj _ _ | .sub _ _, .recLit _ | .sub _ _, .emit _ _ | .sub _ _, .trap _
    | .mul _ _, .litInt _ | .mul _ _, .litBool _ | .mul _ _, .var _ | .mul _ _, .add _ _
    | .mul _ _, .sub _ _ | .mul _ _, .lt _ _ | .mul _ _, .eq _ _ | .mul _ _, .ifExpr _ _ _
    | .mul _ _, .fieldProj _ _ | .mul _ _, .recLit _ | .mul _ _, .emit _ _ | .mul _ _, .trap _
    | .lt _ _, .litInt _ | .lt _ _, .litBool _ | .lt _ _, .var _ | .lt _ _, .add _ _
    | .lt _ _, .sub _ _ | .lt _ _, .mul _ _ | .lt _ _, .eq _ _ | .lt _ _, .ifExpr _ _ _
    | .lt _ _, .fieldProj _ _ | .lt _ _, .recLit _ | .lt _ _, .emit _ _ | .lt _ _, .trap _
    | .eq _ _, .litInt _ | .eq _ _, .litBool _ | .eq _ _, .var _ | .eq _ _, .add _ _
    | .eq _ _, .sub _ _ | .eq _ _, .mul _ _ | .eq _ _, .lt _ _ | .eq _ _, .ifExpr _ _ _
    | .eq _ _, .fieldProj _ _ | .eq _ _, .recLit _ | .eq _ _, .emit _ _ | .eq _ _, .trap _
    | .ifExpr _ _ _, .litInt _ | .ifExpr _ _ _, .litBool _ | .ifExpr _ _ _, .var _ | .ifExpr _ _ _, .add _ _
    | .ifExpr _ _ _, .sub _ _ | .ifExpr _ _ _, .mul _ _ | .ifExpr _ _ _, .lt _ _ | .ifExpr _ _ _, .eq _ _
    | .ifExpr _ _ _, .fieldProj _ _ | .ifExpr _ _ _, .recLit _ | .ifExpr _ _ _, .emit _ _ | .ifExpr _ _ _, .trap _
    | .fieldProj _ _, .litInt _ | .fieldProj _ _, .litBool _ | .fieldProj _ _, .var _ | .fieldProj _ _, .add _ _
    | .fieldProj _ _, .sub _ _ | .fieldProj _ _, .mul _ _ | .fieldProj _ _, .lt _ _ | .fieldProj _ _, .eq _ _
    | .fieldProj _ _, .ifExpr _ _ _ | .fieldProj _ _, .recLit _ | .fieldProj _ _, .emit _ _ | .fieldProj _ _, .trap _
    | .recLit _, .litInt _ | .recLit _, .litBool _ | .recLit _, .var _ | .recLit _, .add _ _
    | .recLit _, .sub _ _ | .recLit _, .mul _ _ | .recLit _, .lt _ _ | .recLit _, .eq _ _
    | .recLit _, .ifExpr _ _ _ | .recLit _, .fieldProj _ _ | .recLit _, .emit _ _ | .recLit _, .trap _
    | .emit _ _, .litInt _ | .emit _ _, .litBool _ | .emit _ _, .var _ | .emit _ _, .add _ _
    | .emit _ _, .sub _ _ | .emit _ _, .mul _ _ | .emit _ _, .lt _ _ | .emit _ _, .eq _ _
    | .emit _ _, .ifExpr _ _ _ | .emit _ _, .fieldProj _ _ | .emit _ _, .recLit _ | .emit _ _, .trap _
    | .trap _, .litInt _ | .trap _, .litBool _ | .trap _, .var _ | .trap _, .add _ _
    | .trap _, .sub _ _ | .trap _, .mul _ _ | .trap _, .lt _ _ | .trap _, .eq _ _
    | .trap _, .ifExpr _ _ _ | .trap _, .fieldProj _ _ | .trap _, .recLit _ | .trap _, .emit _ _ =>
      simp [exprBeq] at h

  theorem fieldExprListBeq_sound (xs ys : List (FieldId × Expr)) (h : fieldExprListBeq xs ys = true) :
      xs = ys := by
    match xs, ys with
    | [], [] => rfl
    | (f1, e1) :: tx, (f2, e2) :: ty =>
      simp only [fieldExprListBeq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, exprBeq_sound e1 e2 h.1.2, fieldExprListBeq_sound tx ty h.2]
    | [], _ :: _ | _ :: _, [] => simp [fieldExprListBeq] at h
end

instance : DecidableEq Expr := fun a b =>
  decidable_of_iff (exprBeq a b = true) ⟨exprBeq_sound a b, fun h => h ▸ exprBeq_refl a⟩

/-- Core Zed block statements under `SyntaxMode::DotAssign`. -/
inductive Stmt where
  | localBind : VarId → Expr → Stmt        -- `x = e;` (default-local)
  | dotBind   : FieldId → Expr → Stmt      -- `.f = e;` (dot-exposed field + lexical bind)
  | nextBind  : VarId → Expr → Stmt        -- `x' = e;` (outer-scope loop state update)
  | effStmt   : Nat → Expr → Stmt          -- `port <- e;` (statement-level effect)
  | retStmt   : Expr → Stmt                -- `return e;` (early return)
  deriving Repr, DecidableEq

/-- A Zed block `{ s_1; ...; s_m; [tail] }`. -/
structure Block where
  stmts : List Stmt
  tail  : Option Expr
  deriving Repr, DecidableEq

/-- Zed's Four-Form block classification (`design/03-05 §2.1`) plus fail-closed diagnostics. -/
inductive BlockForm where
  | form0Empty           : BlockForm
  | form1BareExpr        : BlockForm
  | form2ExposedRecord   : List FieldId → BlockForm
  | form3MaskedBareExpr  : BlockForm
  | invalidMixed         : BlockForm  -- `E_BLOCK_BARE_WITH_EXPOSED`
  | invalidDuplicate     : BlockForm  -- `E_RES_DUPLICATE`
  deriving Repr, DecidableEq

/-- Collect all block-scope variable names bound by `stmts` (both local `x = e` and exposed `.x = e`).
    Note: `nextBind` (`x' = e`) updates an outer loop variable and does NOT introduce a block binding. -/
def boundNames (stmts : List Stmt) : List VarId :=
  match stmts with
  | [] => []
  | .localBind x _ :: rest => x :: boundNames rest
  | .dotBind f _ :: rest => f :: boundNames rest
  | .nextBind _ _ :: rest => boundNames rest
  | .effStmt _ _ :: rest => boundNames rest
  | .retStmt _ :: rest => boundNames rest

/-- Collect all dot-exposed field names introduced by `stmts` (`.f = e`). -/
def exposedNames (stmts : List Stmt) : List FieldId :=
  match stmts with
  | [] => []
  | .dotBind f _ :: rest => f :: exposedNames rest
  | _ :: rest => exposedNames rest

/-- Classify a block according to Zed's Four-Form rules and `E_RES_DUPLICATE`. -/
def classifyBlock (b : Block) : BlockForm :=
  if !noDupKeys (boundNames b.stmts) then
    .invalidDuplicate
  else
    let exp := exposedNames b.stmts
    match b.tail with
    | some _ =>
      if exp.isEmpty then
        if b.stmts.isEmpty then .form1BareExpr else .form3MaskedBareExpr
      else
        .invalidMixed
    | none =>
      if exp.isEmpty then .form0Empty else .form2ExposedRecord exp

mutual
  /-- Decidable check whether variable `v` occurs free in expression `e`. -/
  def freeInExpr (v : VarId) : Expr → Bool
    | .litInt _ => false
    | .litBool _ => false
    | .var x => x == v
    | .add e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .sub e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .mul e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .lt e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .eq e1 e2 => freeInExpr v e1 || freeInExpr v e2
    | .ifExpr c t f => freeInExpr v c || freeInExpr v t || freeInExpr v f
    | .fieldProj e _ => freeInExpr v e
    | .recLit fs => freeInFieldExprs v fs
    | .emit _ e => freeInExpr v e
    | .trap _ => false

  /-- Decidable check whether variable `v` occurs free in any RHS of a record field list. -/
  def freeInFieldExprs (v : VarId) : List (FieldId × Expr) → Bool
    | [] => false
    | (_, e) :: rest => freeInExpr v e || freeInFieldExprs v rest
end

/-- Precondition: all field names in `fields` are pairwise distinct. -/
def fieldsNoDup (fields : List (FieldId × Expr)) : Bool :=
  noDupKeys (fields.map Prod.fst)

/-- Precondition: no earlier field `f_i` occurs free in any later field expression `e_j` (`i < j`).
    This is the exact lexical non-capture invariant needed so that `.f_i = e_i;` binding `f_i`
    in the block scope does not shadow any variable read by `e_j`. -/
def noFieldCapture : List (FieldId × Expr) → Bool
  | [] => true
  | (f, _) :: rest => !freeInFieldExprs f rest && noFieldCapture rest

/-- Precondition: no field name in `fields` collides with any name already bound in `stmts`. -/
def disjointFromStmts (stmts : List Stmt) (fields : List (FieldId × Expr)) : Bool :=
  let bnd := boundNames stmts
  fields.all (fun (f, _) => !keyIn f bnd)

/-- Complete decidable soundness precondition for sugaring a Form 1/3 trailing record literal block
    into a Form 2 dot-field assignment block. -/
def canSugarBlock (b : Block) : Bool :=
  match b.tail with
  | some (.recLit fields) =>
    !fields.isEmpty &&
    noDupKeys (boundNames b.stmts) &&
    (exposedNames b.stmts).isEmpty &&
    fieldsNoDup fields &&
    disjointFromStmts b.stmts fields &&
    noFieldCapture fields
  | _ => false

/-! ============================================================================
    Part 3: Big-Step Operational Semantics & Environment Coincidence Lemmas
    ============================================================================ -/

mutual
  /-- Big-step operational semantics of `Expr` with exact left-to-right effect and trap propagation. -/
  def evalExpr (ρ : Env) : Expr → EvalRes Val
    | .litInt n => .ok (.int n) []
    | .litBool b => .ok (.bool b) []
    | .var x =>
      match envLookup ρ x with
      | some v => .ok v []
      | none => .trap ERR_UNBOUND_VAR []
    | .add e1 e2 =>
      match evalExpr ρ e1 with
      | .ok (.int n1) tr1 =>
        match evalExpr ρ e2 with
        | .ok (.int n2) tr2 => .ok (.int (n1 + n2)) (tr1 ++ tr2)
        | .ok _ tr2 => .trap ERR_TYPE_MISMATCH (tr1 ++ tr2)
        | .ret v tr2 => .ret v (tr1 ++ tr2)
        | .trap c tr2 => .trap c (tr1 ++ tr2)
      | .ok _ tr1 => .trap ERR_TYPE_MISMATCH tr1
      | .ret v tr1 => .ret v tr1
      | .trap c tr1 => .trap c tr1
    | .sub e1 e2 =>
      match evalExpr ρ e1 with
      | .ok (.int n1) tr1 =>
        match evalExpr ρ e2 with
        | .ok (.int n2) tr2 => .ok (.int (n1 - n2)) (tr1 ++ tr2)
        | .ok _ tr2 => .trap ERR_TYPE_MISMATCH (tr1 ++ tr2)
        | .ret v tr2 => .ret v (tr1 ++ tr2)
        | .trap c tr2 => .trap c (tr1 ++ tr2)
      | .ok _ tr1 => .trap ERR_TYPE_MISMATCH tr1
      | .ret v tr1 => .ret v tr1
      | .trap c tr1 => .trap c tr1
    | .mul e1 e2 =>
      match evalExpr ρ e1 with
      | .ok (.int n1) tr1 =>
        match evalExpr ρ e2 with
        | .ok (.int n2) tr2 => .ok (.int (n1 * n2)) (tr1 ++ tr2)
        | .ok _ tr2 => .trap ERR_TYPE_MISMATCH (tr1 ++ tr2)
        | .ret v tr2 => .ret v (tr1 ++ tr2)
        | .trap c tr2 => .trap c (tr1 ++ tr2)
      | .ok _ tr1 => .trap ERR_TYPE_MISMATCH tr1
      | .ret v tr1 => .ret v tr1
      | .trap c tr1 => .trap c tr1
    | .lt e1 e2 =>
      match evalExpr ρ e1 with
      | .ok (.int n1) tr1 =>
        match evalExpr ρ e2 with
        | .ok (.int n2) tr2 => .ok (.bool (decide (n1 < n2))) (tr1 ++ tr2)
        | .ok _ tr2 => .trap ERR_TYPE_MISMATCH (tr1 ++ tr2)
        | .ret v tr2 => .ret v (tr1 ++ tr2)
        | .trap c tr2 => .trap c (tr1 ++ tr2)
      | .ok _ tr1 => .trap ERR_TYPE_MISMATCH tr1
      | .ret v tr1 => .ret v tr1
      | .trap c tr1 => .trap c tr1
    | .eq e1 e2 =>
      match evalExpr ρ e1 with
      | .ok v1 tr1 =>
        match evalExpr ρ e2 with
        | .ok v2 tr2 => .ok (.bool (decide (v1 = v2))) (tr1 ++ tr2)
        | .ret v tr2 => .ret v (tr1 ++ tr2)
        | .trap c tr2 => .trap c (tr1 ++ tr2)
      | .ret v tr1 => .ret v tr1
      | .trap c tr1 => .trap c tr1
    | .ifExpr c t f =>
      match evalExpr ρ c with
      | .ok (.bool b) trc =>
        match (if b then evalExpr ρ t else evalExpr ρ f) with
        | .ok v trb => .ok v (trc ++ trb)
        | .ret v trb => .ret v (trc ++ trb)
        | .trap code trb => .trap code (trc ++ trb)
      | .ok _ trc => .trap ERR_TYPE_MISMATCH trc
      | .ret v trc => .ret v trc
      | .trap code trc => .trap code trc
    | .fieldProj e f =>
      match evalExpr ρ e with
      | .ok (.record fs) tr =>
        match recLookup fs f with
        | some v => .ok v tr
        | none => .trap ERR_MISSING_FIELD tr
      | .ok _ tr => .trap ERR_TYPE_MISMATCH tr
      | .ret v tr => .ret v tr
      | .trap code tr => .trap code tr
    | .recLit fs =>
      match evalFieldExprs ρ fs with
      | .ok vs tr => .ok (.record (recCanon vs)) tr
      | .ret v tr => .ret v tr
      | .trap code tr => .trap code tr
    | .emit port e =>
      match evalExpr ρ e with
      | .ok (.int n) tr => .ok (.int n) (tr ++ [(port, n)])
      | .ok _ tr => .trap ERR_TYPE_MISMATCH tr
      | .ret v tr => .ret v tr
      | .trap code tr => .trap code tr
    | .trap code => .trap code []

  /-- Left-to-right evaluation of record literal field expressions `{ f_1: e_1, ..., f_k: e_k }`. -/
  def evalFieldExprs (ρ : Env) : List (FieldId × Expr) → EvalRes (List (FieldId × Val))
    | [] => .ok [] []
    | (f, e) :: rest =>
      match evalExpr ρ e with
      | .ok v tr1 =>
        match evalFieldExprs ρ rest with
        | .ok vs tr2 => .ok ((f, v) :: vs) (tr1 ++ tr2)
        | .ret rv tr2 => .ret rv (tr1 ++ tr2)
        | .trap c tr2 => .trap c (tr1 ++ tr2)
      | .ret rv tr1 => .ret rv tr1
      | .trap c tr1 => .trap c tr1
end

mutual
  /-- Coincidence / Frame Lemma for `evalExpr`:
      if `ρ1` and `ρ2` agree on every free variable of `e`, they evaluate `e` identically. -/
  theorem evalExpr_env_agree (e : Expr) (ρ1 ρ2 : Env)
      (h : ∀ v, freeInExpr v e = true → envLookup ρ1 v = envLookup ρ2 v) :
      evalExpr ρ1 e = evalExpr ρ2 e := by
    match e with
    | .litInt _ => rfl
    | .litBool _ => rfl
    | .var x =>
      simp only [evalExpr]
      have hx : envLookup ρ1 x = envLookup ρ2 x := h x (by simp [freeInExpr])
      rw [hx]
    | .add e1 e2 =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree e2 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .sub e1 e2 =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree e2 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .mul e1 e2 =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree e2 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .lt e1 e2 =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree e2 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .eq e1 e2 =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree e2 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .ifExpr c t f =>
      simp only [evalExpr]
      rw [evalExpr_env_agree c ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree t ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv])),
          evalExpr_env_agree f ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .fieldProj e1 _ =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .recLit fs =>
      simp only [evalExpr]
      rw [evalFieldExprs_env_agree fs ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .emit _ e1 =>
      simp only [evalExpr]
      rw [evalExpr_env_agree e1 ρ1 ρ2 (fun v hv => h v (by simp [freeInExpr, hv]))]
    | .trap _ => rfl

  /-- Coincidence / Frame Lemma for `evalFieldExprs`. -/
  theorem evalFieldExprs_env_agree (fs : List (FieldId × Expr)) (ρ1 ρ2 : Env)
      (h : ∀ v, freeInFieldExprs v fs = true → envLookup ρ1 v = envLookup ρ2 v) :
      evalFieldExprs ρ1 fs = evalFieldExprs ρ2 fs := by
    match fs with
    | [] => rfl
    | (_, e) :: rest =>
      simp only [evalFieldExprs]
      rw [evalExpr_env_agree e ρ1 ρ2 (fun v hv => h v (by simp [freeInFieldExprs, hv])),
          evalFieldExprs_env_agree rest ρ1 ρ2 (fun v hv => h v (by simp [freeInFieldExprs, hv]))]
end

/-- Binding a fresh variable `x` not free in `e` leaves `evalExpr` unchanged. -/
theorem evalExpr_bind_fresh (ρ : Env) (x : VarId) (val : Val) (e : Expr)
    (hfresh : freeInExpr x e = false) :
    evalExpr (envBind ρ x val) e = evalExpr ρ e := by
  apply evalExpr_env_agree
  intro v hv
  have hne : x ≠ v := by
    intro heq
    subst heq
    rw [hfresh] at hv
    contradiction
  exact envLookup_bind_ne ρ x v val hne

/-- Binding a fresh variable `x` not free in `fs` leaves `evalFieldExprs` unchanged. -/
theorem evalFieldExprs_bind_fresh (ρ : Env) (x : VarId) (val : Val) (fs : List (FieldId × Expr))
    (hfresh : freeInFieldExprs x fs = false) :
    evalFieldExprs (envBind ρ x val) fs = evalFieldExprs ρ fs := by
  apply evalFieldExprs_env_agree
  intro v hv
  have hne : x ≠ v := by
    intro heq
    subst heq
    rw [hfresh] at hv
    contradiction
  exact envLookup_bind_ne ρ x v val hne

/-- Execution state threaded through statements inside a block. -/
structure BlockState where
  env     : Env
  exposed : List (FieldId × Val)
  nexts   : List (VarId × Val)
  trace   : Trace
  deriving Repr, DecidableEq

/-- Big-step operational semantics of a single statement inside a block. -/
def evalStmt (st : BlockState) : Stmt → EvalRes BlockState
  | .localBind x e =>
    match evalExpr st.env e with
    | .ok v tr =>
      .ok { st with env := envBind st.env x v, trace := st.trace ++ tr } (st.trace ++ tr)
    | .ret rv tr => .ret rv (st.trace ++ tr)
    | .trap c tr => .trap c (st.trace ++ tr)
  | .dotBind f e =>
    match evalExpr st.env e with
    | .ok v tr =>
      .ok { st with
        env := envBind st.env f v
        exposed := st.exposed ++ [(f, v)]
        trace := st.trace ++ tr
      } (st.trace ++ tr)
    | .ret rv tr => .ret rv (st.trace ++ tr)
    | .trap c tr => .trap c (st.trace ++ tr)
  | .nextBind x e =>
    match evalExpr st.env e with
    | .ok v tr =>
      .ok { st with
        nexts := st.nexts ++ [(x, v)]
        trace := st.trace ++ tr
      } (st.trace ++ tr)
    | .ret rv tr => .ret rv (st.trace ++ tr)
    | .trap c tr => .trap c (st.trace ++ tr)
  | .effStmt port e =>
    match evalExpr st.env e with
    | .ok (.int n) tr =>
      let tr' := st.trace ++ tr ++ [(port, n)]
      .ok { st with trace := tr' } tr'
    | .ok _ tr => .trap ERR_TYPE_MISMATCH (st.trace ++ tr)
    | .ret rv tr => .ret rv (st.trace ++ tr)
    | .trap c tr => .trap c (st.trace ++ tr)
  | .retStmt e =>
    match evalExpr st.env e with
    | .ok v tr => .ret v (st.trace ++ tr)
    | .ret rv tr => .ret rv (st.trace ++ tr)
    | .trap c tr => .trap c (st.trace ++ tr)

/-- Big-step operational semantics of a sequence of statements. -/
def evalStmts (st : BlockState) : List Stmt → EvalRes BlockState
  | [] => .ok st st.trace
  | s :: rest =>
    match evalStmt st s with
    | .ok st' _ => evalStmts st' rest
    | .ret rv tr => .ret rv tr
    | .trap c tr => .trap c tr

/-- Sequential composition law for `evalStmts`. -/
theorem evalStmts_append (st : BlockState) (s1 s2 : List Stmt) :
    evalStmts st (s1 ++ s2) =
      match evalStmts st s1 with
      | .ok st' _ => evalStmts st' s2
      | .ret rv tr => .ret rv tr
      | .trap c tr => .trap c tr := by
  induction s1 generalizing st with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, evalStmts]
    cases evalStmt st s with
    | ok st' tr' => exact ih st'
    | ret rv tr => rfl
    | trap c tr => rfl

/-- Invariant: `evalStmts` always outputs a trace equal to the returned state's `trace` field. -/
theorem evalStmts_trace_eq (st : BlockState) (ss : List Stmt) {st' : BlockState} {tr : Trace}
    (h : evalStmts st ss = .ok st' tr) : tr = st'.trace := by
  induction ss generalizing st with
  | nil =>
    simp [evalStmts] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons s rest ih =>
    simp only [evalStmts] at h
    cases hs : evalStmt st s with
    | ok st1 tr1 =>
      rw [hs] at h
      exact ih st1 h
    | ret rv tr1 => rw [hs] at h; cases h
    | trap c tr1 => rw [hs] at h; cases h

/-- Big-step operational semantics of a Zed block `b` in environment `ρ`.
    Returns `(value, nexts)` along with the exact observable effect trace, or an early `return` / `trap`. -/
def evalBlock (ρ : Env) (b : Block) : EvalRes (Val × List (VarId × Val)) :=
  let initSt : BlockState := { env := ρ, exposed := [], nexts := [], trace := [] }
  match evalStmts initSt b.stmts with
  | .ok st' _ =>
    match b.tail with
    | some e =>
      match evalExpr st'.env e with
      | .ok v tr2 => .ok (v, st'.nexts) (st'.trace ++ tr2)
      | .ret rv tr2 => .ret rv (st'.trace ++ tr2)
      | .trap c tr2 => .trap c (st'.trace ++ tr2)
    | none =>
      if st'.exposed.isEmpty then
        .trap ERR_EMPTY_BLOCK st'.trace
      else
        .ok (.record (recCanon st'.exposed), st'.nexts) st'.trace
  | .ret rv tr => .ret rv tr
  | .trap c tr => .trap c tr

/-- Invariant: if `exposedNames ss = []`, then `evalStmts` leaves `st.exposed` unchanged. -/
theorem evalStmts_exposed_unchanged (st : BlockState) (ss : List Stmt)
    (hexp : (exposedNames ss).isEmpty = true) {st' : BlockState} {tr : Trace}
    (heval : evalStmts st ss = .ok st' tr) : st'.exposed = st.exposed := by
  induction ss generalizing st with
  | nil =>
    simp [evalStmts] at heval
    rcases heval with ⟨rfl, _⟩
    rfl
  | cons s rest ih =>
    cases s with
    | dotBind f e =>
      simp [exposedNames] at hexp
    | localBind x e =>
      simp only [exposedNames] at hexp
      simp only [evalStmts, evalStmt] at heval
      cases he : evalExpr st.env e with
      | ok v tr1 =>
        rw [he] at heval
        exact ih { st with env := envBind st.env x v, trace := st.trace ++ tr1 } hexp heval
      | ret rv tr1 => rw [he] at heval; cases heval
      | trap c tr1 => rw [he] at heval; cases heval
    | nextBind x e =>
      simp only [exposedNames] at hexp
      simp only [evalStmts, evalStmt] at heval
      cases he : evalExpr st.env e with
      | ok v tr1 =>
        rw [he] at heval
        exact ih { st with nexts := st.nexts ++ [(x, v)], trace := st.trace ++ tr1 } hexp heval
      | ret rv tr1 => rw [he] at heval; cases heval
      | trap c tr1 => rw [he] at heval; cases heval
    | effStmt port e =>
      simp only [exposedNames] at hexp
      simp only [evalStmts, evalStmt] at heval
      cases he : evalExpr st.env e with
      | ok v tr1 =>
        rw [he] at heval
        cases v with
        | int n =>
          exact ih { st with trace := st.trace ++ tr1 ++ [(port, n)] } hexp heval
        | bool _ => cases heval
        | record _ => cases heval
        | arr _ => cases heval
      | ret rv tr1 => rw [he] at heval; cases heval
      | trap c tr1 => rw [he] at heval; cases heval
    | retStmt e =>
      simp only [evalStmts, evalStmt] at heval
      cases he : evalExpr st.env e with
      | ok v tr1 => rw [he] at heval; cases heval
      | ret rv tr1 => rw [he] at heval; cases heval
      | trap c tr1 => rw [he] at heval; cases heval

/-! ============================================================================
    Part 4: Block Field Dot-Sugaring & Desugaring Transformations and Soundness
    ============================================================================ -/

/-- Convert record literal fields `[(f_1, e_1), ..., (f_k, e_k)]` into
    dot-field assignment statements `[.f_1 = e_1;, ..., .f_k = e_k;]`. -/
def fieldsToDotStmts (fields : List (FieldId × Expr)) : List Stmt :=
  fields.map (fun (f, e) => .dotBind f e)

/-- Sugar a Form 1/3 block with a trailing record literal into an equivalent Form 2 dot-field block
    whenever all static soundness preconditions (`canSugarBlock`) hold. -/
def sugarBlock (b : Block) : Option Block :=
  if canSugarBlock b then
    match b.tail with
    | some (.recLit fields) =>
      some { stmts := b.stmts ++ fieldsToDotStmts fields, tail := none }
    | _ => none
  else
    none

/-- Strip leading `.dotBind` statements off a reversed statement list, returning
    `(remainingPrefixRev, strippedFieldsRev)`. -/
def splitTrailingDotsRev : List Stmt → List Stmt × List (FieldId × Expr)
  | [] => ([], [])
  | .dotBind f e :: rest =>
    let (pre, fs) := splitTrailingDotsRev rest
    (pre, (f, e) :: fs)
  | s :: rest => (s :: rest, [])

/-- Split `stmts` into `(prefixStmts, trailingDotFields)` preserving original left-to-right order. -/
def splitTrailingDots (stmts : List Stmt) : List Stmt × List (FieldId × Expr) :=
  let (preRev, fsRev) := splitTrailingDotsRev stmts.reverse
  (preRev.reverse, fsRev.reverse)

/-- Check if a Form 2 block can be desugared back into a Form 1/3 trailing record literal block. -/
def canDesugarBlock (b : Block) : Bool :=
  match b.tail with
  | none =>
    let (pre, fs) := splitTrailingDots b.stmts
    !fs.isEmpty &&
    noDupKeys (boundNames pre) &&
    (exposedNames pre).isEmpty &&
    fieldsNoDup fs &&
    disjointFromStmts pre fs &&
    noFieldCapture fs
  | some _ => false

/-- Desugar a Form 2 dot-field block back into a Form 1/3 trailing record literal block. -/
def desugarBlock (b : Block) : Option Block :=
  if canDesugarBlock b then
    let (pre, fs) := splitTrailingDots b.stmts
    some { stmts := pre, tail := some (.recLit fs) }
  else
    none

/-- Core Lockstep Equivalence Lemma:
    Under `noFieldCapture fields`, running `fieldsToDotStmts fields` from `st` produces the
    exact same result, exact same exposed field list extension `st.exposed ++ vs`,
    exact same `nexts`, and exact same accumulated `trace` as `evalFieldExprs st.env fields`. -/
theorem evalFieldExprs_eq_evalDotStmts (fields : List (FieldId × Expr)) (st : BlockState)
    (hnocap : noFieldCapture fields = true) :
    match evalFieldExprs st.env fields with
    | .ok vs tr =>
      ∃ env',
        evalStmts st (fieldsToDotStmts fields) =
          .ok { env := env', exposed := st.exposed ++ vs, nexts := st.nexts, trace := st.trace ++ tr }
              (st.trace ++ tr)
    | .ret rv tr =>
      evalStmts st (fieldsToDotStmts fields) = .ret rv (st.trace ++ tr)
    | .trap c tr =>
      evalStmts st (fieldsToDotStmts fields) = .trap c (st.trace ++ tr) := by
  induction fields generalizing st with
  | nil =>
    exact ⟨st.env, by simp [fieldsToDotStmts, evalStmts]⟩
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp only [noFieldCapture, Bool.and_eq_true, Bool.not_eq_true'] at hnocap
    rcases hnocap with ⟨hfresh, htlNoCap⟩
    simp only [fieldsToDotStmts, List.map, evalStmts, evalStmt, evalFieldExprs]
    cases he : evalExpr st.env e with
    | ret rv tr1 =>
      rfl
    | trap c tr1 =>
      rfl
    | ok v tr1 =>
      let st1 : BlockState := {
        env := envBind st.env f v
        exposed := st.exposed ++ [(f, v)]
        nexts := st.nexts
        trace := st.trace ++ tr1
      }
      have htlFresh : evalFieldExprs st1.env tl = evalFieldExprs st.env tl :=
        evalFieldExprs_bind_fresh st.env f v tl hfresh
      have hih := ih st1 htlNoCap
      rw [htlFresh] at hih
      cases htl : evalFieldExprs st.env tl with
      | ok vs tr2 =>
        rw [htl] at hih
        rcases hih with ⟨env', hstep⟩
        refine ⟨env', ?_⟩
        simpa [st1, fieldsToDotStmts, List.append_assoc] using hstep
      | ret rv tr2 =>
        rw [htl] at hih
        simpa [st1, fieldsToDotStmts, List.append_assoc] using hih
      | trap c tr2 =>
        rw [htl] at hih
        simpa [st1, fieldsToDotStmts, List.append_assoc] using hih

/-- Length invariant: `evalFieldExprs` preserves the length of the field list on `.ok`. -/
theorem evalFieldExprs_length {ρ : Env} {fields : List (FieldId × Expr)}
    {vs : List (FieldId × Val)} {tr : Trace}
    (h : evalFieldExprs ρ fields = .ok vs tr) : vs.length = fields.length := by
  induction fields generalizing vs tr with
  | nil =>
    simp [evalFieldExprs] at h
    rcases h with ⟨rfl, _⟩
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp only [evalFieldExprs] at h
    cases he : evalExpr ρ e with
    | ok v tr1 =>
      rw [he] at h
      cases htl : evalFieldExprs ρ tl with
      | ok vs2 tr2 =>
        rw [htl] at h
        injection h with hvs _
        subst hvs
        simp [ih htl]
      | ret _ _ => rw [htl] at h; cases h
      | trap _ _ => rw [htl] at h; cases h
    | ret _ _ => rw [he] at h; cases h
    | trap _ _ => rw [he] at h; cases h

/-- Non-emptiness preservation for `evalFieldExprs`. -/
theorem evalFieldExprs_nonempty {ρ : Env} {fields : List (FieldId × Expr)}
    {vs : List (FieldId × Val)} {tr : Trace}
    (hne : fields.isEmpty = false)
    (h : evalFieldExprs ρ fields = .ok vs tr) : vs.isEmpty = false := by
  have hlen := evalFieldExprs_length h
  cases vs with
  | nil =>
    cases fields with
    | nil => simp at hne
    | cons _ _ => simp at hlen
  | cons _ _ => rfl

/-- Key-list preservation for `evalFieldExprs`: keys of output match keys of input. -/
theorem evalFieldExprs_keys {ρ : Env} {fields : List (FieldId × Expr)}
    {vs : List (FieldId × Val)} {tr : Trace}
    (h : evalFieldExprs ρ fields = .ok vs tr) :
    vs.map Prod.fst = fields.map Prod.fst := by
  induction fields generalizing vs tr with
  | nil =>
    simp [evalFieldExprs] at h
    rcases h with ⟨rfl, _⟩
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp only [evalFieldExprs] at h
    cases he : evalExpr ρ e with
    | ok v tr1 =>
      rw [he] at h
      cases htl : evalFieldExprs ρ tl with
      | ok vs2 tr2 =>
        rw [htl] at h
        injection h with hvs _
        subst hvs
        simp [ih htl]
      | ret _ _ => rw [htl] at h; cases h
      | trap _ _ => rw [htl] at h; cases h
    | ret _ _ => rw [he] at h; cases h
    | trap _ _ => rw [he] at h; cases h

/-- **Main Theorem 1 (Block Field Dot-Sugaring Soundness):**
    If `sugarBlock b = some b'`, then for EVERY lexical environment `ρ`,
    `b'` and `b` have **identical big-step operational semantics** — identical returned canonical
    record value, identical outer-scope `nexts` updates, identical early-return or trap behavior,
    and identical observable effect trace. -/
theorem block_dot_sugaring_sound (ρ : Env) (b b' : Block)
    (hsug : sugarBlock b = some b') :
    evalBlock ρ b' = evalBlock ρ b := by
  unfold sugarBlock at hsug
  split at hsug
  · rename_i hcan
    unfold canSugarBlock at hcan
    cases htail : b.tail with
    | none => rw [htail] at hcan; cases hcan
    | some te =>
      rw [htail] at hcan hsug
      cases te with
      | recLit fields =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan
        rcases hcan with ⟨⟨⟨⟨⟨hne, _⟩, hexp⟩, _⟩, _⟩, hnocap⟩
        injection hsug with hb'
        subst hb'
        simp only [evalBlock, htail]
        rw [evalStmts_append]
        cases hpre : evalStmts { env := ρ, exposed := [], nexts := [], trace := [] } b.stmts with
        | ret rv tr => rfl
        | trap c tr => rfl
        | ok st' tr' =>
          have hexpEmpty : st'.exposed = [] := evalStmts_exposed_unchanged _ b.stmts hexp hpre
          have hlock := evalFieldExprs_eq_evalDotStmts fields st' hnocap
          simp only [evalExpr]
          cases hfe : evalFieldExprs st'.env fields with
          | ok vs tr2 =>
            rw [hfe] at hlock
            rcases hlock with ⟨env', hdot⟩
            rw [hdot]
            have hvsne : vs.isEmpty = false := evalFieldExprs_nonempty hne hfe
            simp [hexpEmpty, hvsne]
          | ret rv tr2 =>
            rw [hfe] at hlock
            rw [hlock]
          | trap c tr2 =>
            rw [hfe] at hlock
            rw [hlock]
      | litInt _ | litBool _ | var _ | add _ _ | sub _ _ | mul _ _ | lt _ _
      | eq _ _ | ifExpr _ _ _ | fieldProj _ _ | emit _ _ | trap _ =>
        cases hcan
  · cases hsug

/-- Helper: `boundNames` distributes over `++`. -/
theorem boundNames_append (s1 s2 : List Stmt) :
    boundNames (s1 ++ s2) = boundNames s1 ++ boundNames s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [boundNames, ih]

/-- Helper: `exposedNames` distributes over `++`. -/
theorem exposedNames_append (s1 s2 : List Stmt) :
    exposedNames (s1 ++ s2) = exposedNames s1 ++ exposedNames s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [exposedNames, ih]

/-- Helper: `boundNames` of `fieldsToDotStmts` equals the field keys. -/
theorem boundNames_fieldsToDotStmts (fields : List (FieldId × Expr)) :
    boundNames (fieldsToDotStmts fields) = fields.map Prod.fst := by
  induction fields with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simpa [fieldsToDotStmts, boundNames] using ih

/-- Helper: `exposedNames` of `fieldsToDotStmts` equals the field keys. -/
theorem exposedNames_fieldsToDotStmts (fields : List (FieldId × Expr)) :
    exposedNames (fieldsToDotStmts fields) = fields.map Prod.fst := by
  induction fields with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simpa [fieldsToDotStmts, exposedNames] using ih

theorem keyIn_append (k : FieldId) (l1 l2 : List FieldId) :
    keyIn k (l1 ++ l2) = (keyIn k l1 || keyIn k l2) := by
  simp [keyIn, List.any_append]

theorem noDupKeys_append {l1 l2 : List FieldId}
    (h1 : noDupKeys l1 = true) (h2 : noDupKeys l2 = true)
    (hdisj : l2.all (fun k => !keyIn k l1) = true) :
    noDupKeys (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    simp only [noDupKeys, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with ⟨hxNotXs, hxs⟩
    simp only [List.cons_append, noDupKeys, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rw [keyIn_append, hxNotXs, Bool.false_or]
      cases hxl2 : keyIn x l2 with
      | false => rfl
      | true =>
        simp only [keyIn, List.any_eq_true, beq_iff_eq] at hxl2
        rcases hxl2 with ⟨y, hyIn, hyEq⟩
        subst hyEq
        simp only [List.all_eq_true, Bool.not_eq_true'] at hdisj
        have hyNot := hdisj y hyIn
        simp [keyIn] at hyNot
    · apply ih hxs
      simp only [List.all_eq_true, Bool.not_eq_true'] at hdisj ⊢
      intro y hy
      have hyNot := hdisj y hy
      simp only [keyIn, List.any_cons, Bool.or_eq_false_iff] at hyNot
      exact hyNot.2

/-- **Main Theorem 2 (Four-Form Transition Soundness):**
    Sugaring a valid block `b` transitions it from Form 1/3 (`form1BareExpr` or `form3MaskedBareExpr`)
    to Form 2 (`form2ExposedRecord (fields.map Prod.fst)`), preserving `E_RES_DUPLICATE`-freedom. -/
theorem block_dot_sugaring_form_transition (b b' : Block)
    (hsug : sugarBlock b = some b') :
    ∃ fields,
      b.tail = some (.recLit fields) ∧
      (classifyBlock b = .form1BareExpr ∨ classifyBlock b = .form3MaskedBareExpr) ∧
      classifyBlock b' = .form2ExposedRecord (fields.map Prod.fst) := by
  unfold sugarBlock at hsug
  split at hsug
  · rename_i hcan
    unfold canSugarBlock at hcan
    cases htail : b.tail with
    | none => rw [htail] at hcan; cases hcan
    | some te =>
      rw [htail] at hcan hsug
      cases te with
      | recLit fields =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan
        rcases hcan with ⟨⟨⟨⟨⟨hne, hndPre⟩, hexpPre⟩, hndFs⟩, hdisj⟩, _⟩
        injection hsug with hb'
        subst hb'
        refine ⟨fields, rfl, ?_, ?_⟩
        · by_cases hemp : b.stmts.isEmpty
          · left; simp [classifyBlock, hndPre, htail, hexpPre, hemp]
          · right; simp [classifyBlock, hndPre, htail, hexpPre, hemp]
        · unfold classifyBlock
          have hdisjKeys : (fields.map Prod.fst).all (fun k => !keyIn k (boundNames b.stmts)) = true := by
            unfold disjointFromStmts at hdisj
            simp only [List.all_eq_true] at hdisj ⊢
            intro k hk
            simp only [List.mem_map] at hk
            rcases hk with ⟨⟨f, e⟩, hmem, rfl⟩
            exact hdisj (f, e) hmem
          have hndAll : noDupKeys (boundNames (b.stmts ++ fieldsToDotStmts fields)) = true := by
            rw [boundNames_append, boundNames_fieldsToDotStmts]
            exact noDupKeys_append hndPre hndFs hdisjKeys
          have hexpAll : exposedNames (b.stmts ++ fieldsToDotStmts fields) = fields.map Prod.fst := by
            rw [exposedNames_append, exposedNames_fieldsToDotStmts]
            cases hpre : exposedNames b.stmts with
            | nil => rfl
            | cons _ _ => rw [hpre] at hexpPre; cases hexpPre
          have hmapNe : (fields.map Prod.fst).isEmpty = false := by
            cases fields with
            | nil => cases hne
            | cons _ _ => rfl
          simp [hndAll, hexpAll, hmapNe]
      | litInt _ | litBool _ | var _ | add _ _ | sub _ _ | mul _ _ | lt _ _
      | eq _ _ | ifExpr _ _ _ | fieldProj _ _ | emit _ _ | trap _ =>
        cases hcan
  · cases hsug

/-- Helper: `fieldsToDotStmts` commutes with `List.reverse`. -/
theorem fieldsToDotStmts_reverse (fs : List (FieldId × Expr)) :
    (fieldsToDotStmts fs).reverse = fieldsToDotStmts fs.reverse := by
  simp [fieldsToDotStmts, List.map_reverse]

/-- Helper: `splitTrailingDotsRev` reconstructs the input statement list. -/
theorem splitTrailingDotsRev_reconstruct (ss : List Stmt) :
    let (pre, fsRev) := splitTrailingDotsRev ss
    fieldsToDotStmts fsRev ++ pre = ss := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | dotBind f e =>
      simp only [splitTrailingDotsRev] at ih ⊢
      rcases h : splitTrailingDotsRev rest with ⟨pre, fsRev⟩
      rw [h] at ih
      simp [fieldsToDotStmts] at ih ⊢
      exact ih
    | localBind _ _ | nextBind _ _ | effStmt _ _ | retStmt _ =>
      simp [splitTrailingDotsRev, fieldsToDotStmts]

/-- Helper: `splitTrailingDots` reconstructs `stmts = pre ++ fieldsToDotStmts fs`. -/
theorem splitTrailingDots_reconstruct (stmts : List Stmt) :
    let (pre, fs) := splitTrailingDots stmts
    pre ++ fieldsToDotStmts fs = stmts := by
  unfold splitTrailingDots
  have h := splitTrailingDotsRev_reconstruct stmts.reverse
  rcases hsp : splitTrailingDotsRev stmts.reverse with ⟨preRev, fsRev⟩
  rw [hsp] at h
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_reverse, fieldsToDotStmts_reverse] at hrev
  exact hrev

/-- **Main Theorem 3 (Reverse Desugaring Soundness):**
    If `desugarBlock b = some b'`, then for EVERY lexical environment `ρ`,
    `evalBlock ρ b' = evalBlock ρ b`. -/
theorem block_dot_desugaring_sound (ρ : Env) (b b' : Block)
    (hdesug : desugarBlock b = some b') :
    evalBlock ρ b' = evalBlock ρ b := by
  unfold desugarBlock at hdesug
  split at hdesug
  · rename_i hcan
    unfold canDesugarBlock at hcan
    cases htail : b.tail with
    | some _ => rw [htail] at hcan; cases hcan
    | none =>
      rw [htail] at hcan
      have hrec := splitTrailingDots_reconstruct b.stmts
      rcases hsp : splitTrailingDots b.stmts with ⟨pre, fs⟩
      rw [hsp] at hcan hdesug hrec
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan
      rcases hcan with ⟨⟨⟨⟨⟨hne, hndPre⟩, hexpPre⟩, hndFs⟩, hdisj⟩, hnocap⟩
      injection hdesug with hb'
      subst hb'
      have hsug : sugarBlock { stmts := pre, tail := some (.recLit fs) } = some b := by
        unfold sugarBlock canSugarBlock
        have hcan' :
            (!fs.isEmpty && noDupKeys (boundNames pre) && (exposedNames pre).isEmpty &&
              fieldsNoDup fs && disjointFromStmts pre fs && noFieldCapture fs) = true := by
          simp [hne, hndPre, hexpPre, hndFs, hdisj, hnocap]
        simp only [hcan', ite_true]
        cases b with
        | mk bstmts btail =>
          simp only at htail hrec
          subst htail
          rw [hrec]
      exact (block_dot_sugaring_sound ρ { stmts := pre, tail := some (.recLit fs) } b hsug).symm
  · cases hdesug

/-- Helper: when `pre` has no exposed statements (`exposedNames pre = []`),
    `splitTrailingDotsRev` stops immediately at the boundary of `pre.reverse`. -/
theorem splitTrailingDotsRev_no_exposed (pre : List Stmt)
    (hexp : (exposedNames pre).isEmpty = true) :
    splitTrailingDotsRev pre.reverse = (pre.reverse, []) := by
  cases hrev : pre.reverse with
  | nil => rfl
  | cons s rest =>
    cases s with
    | dotBind f e =>
      have hmem : Stmt.dotBind f e ∈ pre := by
        have : Stmt.dotBind f e ∈ pre.reverse := by rw [hrev]; exact List.mem_cons_self
        exact List.mem_reverse.mp this
      have hne : (exposedNames pre).isEmpty = false := by
        clear hrev rest
        induction pre with
        | nil => cases hmem
        | cons hd tl ih =>
          cases hmem with
          | head => simp [exposedNames]
          | tail _ htl =>
            cases hd <;> simp only [exposedNames] at hexp ⊢
            · exact ih hexp htl
            · cases hexp
            · exact ih hexp htl
            · exact ih hexp htl
            · exact ih hexp htl
      rw [hne] at hexp
      cases hexp
    | localBind _ _ | nextBind _ _ | effStmt _ _ | retStmt _ =>
      rfl

/-- Helper: `splitTrailingDotsRev` peels an entire prefix of `fieldsToDotStmts fsRev`. -/
theorem splitTrailingDotsRev_peel_dots (fsRev : List (FieldId × Expr)) (preRev : List Stmt)
    (hstop : splitTrailingDotsRev preRev = (preRev, [])) :
    splitTrailingDotsRev (fieldsToDotStmts fsRev ++ preRev) = (preRev, fsRev) := by
  induction fsRev with
  | nil => exact hstop
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    simp only [fieldsToDotStmts, List.map_cons, List.cons_append, splitTrailingDotsRev]
    simp only [fieldsToDotStmts] at ih
    rw [ih]

/-- Exact split inverse for `pre ++ fieldsToDotStmts fields` when `exposedNames pre = []`. -/
theorem splitTrailingDots_append_dots (pre : List Stmt) (fields : List (FieldId × Expr))
    (hexp : (exposedNames pre).isEmpty = true) :
    splitTrailingDots (pre ++ fieldsToDotStmts fields) = (pre, fields) := by
  unfold splitTrailingDots
  rw [List.reverse_append, fieldsToDotStmts_reverse]
  rw [splitTrailingDotsRev_peel_dots fields.reverse pre.reverse
        (splitTrailingDotsRev_no_exposed pre hexp)]
  simp

/-- **Main Theorem 4 (Exact Syntactic Round-Trip Inverse):**
    Desugaring a sugared block recovers the **exact** original block `b` syntactically! -/
theorem desugar_after_sugar (b b' : Block)
    (hsug : sugarBlock b = some b') :
    desugarBlock b' = some b := by
  unfold sugarBlock at hsug
  split at hsug
  · rename_i hcan
    unfold canSugarBlock at hcan
    cases htail : b.tail with
    | none => rw [htail] at hcan; cases hcan
    | some te =>
      rw [htail] at hcan hsug
      cases te with
      | recLit fields =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcan
        rcases hcan with ⟨⟨⟨⟨⟨hne, hndPre⟩, hexpPre⟩, hndFs⟩, hdisj⟩, hnocap⟩
        injection hsug with hb'
        subst hb'
        unfold desugarBlock canDesugarBlock
        have hsp := splitTrailingDots_append_dots b.stmts fields hexpPre
        simp only [hsp]
        have hcan' :
            (!fields.isEmpty && noDupKeys (boundNames b.stmts) &&
              (exposedNames b.stmts).isEmpty && fieldsNoDup fields &&
              disjointFromStmts b.stmts fields && noFieldCapture fields) = true := by
          simp [hne, hndPre, hexpPre, hndFs, hdisj, hnocap]
        simp only [hcan', ite_true]
        cases b with
        | mk bstmts btail =>
          simp only at htail
          subst htail
          rfl
      | litInt _ | litBool _ | var _ | add _ _ | sub _ _ | mul _ _ | lt _ _
      | eq _ _ | ifExpr _ _ _ | fieldProj _ _ | emit _ _ | trap _ =>
        cases hcan
  · cases hsug

/-! ### Pure Field-Reordering Invariance -/

/-- Pure field evaluation: every field expression in `fs` evaluates normally with empty trace. -/
def allFieldsPure (ρ : Env) (fs : List (FieldId × Expr)) : Prop :=
  ∀ f e, (f, e) ∈ fs → ∃ v, evalExpr ρ e = .ok v []

/-- Pure `evalFieldExprs` succeeds with empty trace and `recLookup` matches direct evaluation. -/
theorem evalFieldExprs_of_pure (ρ : Env) (fs : List (FieldId × Expr))
    (hpure : allFieldsPure ρ fs) :
    ∃ vs, evalFieldExprs ρ fs = .ok vs [] ∧
      vs.map Prod.fst = fs.map Prod.fst ∧
      (∀ k, recLookup vs k =
        match fs.find? (fun p => p.1 == k) with
        | some (_, e) =>
          match evalExpr ρ e with
          | .ok v _ => some v
          | _ => none
        | none => none) := by
  induction fs with
  | nil =>
    exact ⟨[], rfl, rfl, fun _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨f, e⟩
    have hhd : ∃ v, evalExpr ρ e = .ok v [] := hpure f e List.mem_cons_self
    rcases hhd with ⟨v, hv⟩
    have htlPure : allFieldsPure ρ tl := fun f' e' hm => hpure f' e' (List.mem_cons_of_mem _ hm)
    rcases ih htlPure with ⟨vs, hvs, hkeys, hlook⟩
    refine ⟨(f, v) :: vs, ?_, ?_, ?_⟩
    · simp [evalFieldExprs, hv, hvs]
    · simp [hkeys]
    · intro k
      by_cases hfk : f = k
      · subst hfk
        simp [recLookup, hv]
      · have hbeq : (f == k) = false := beq_false_of_ne hfk
        simp [recLookup, hbeq, hlook k]

/-- **Main Theorem 5 (Pure Dot-Field Reordering Soundness):**
    If two distinct, non-capturing field lists `fs1` and `fs2` are pure in `ρ` and bind the same
    `(FieldId, Expr)` pairs (in any order), then their Form 2 dot-field blocks evaluate to the
    **exact same canonical record value** and empty trace. -/
theorem pure_dot_fields_reorder_sound (ρ : Env) (fs1 fs2 : List (FieldId × Expr))
    (hne1 : fs1.isEmpty = false) (hne2 : fs2.isEmpty = false)
    (hnd1 : fieldsNoDup fs1 = true) (hnd2 : fieldsNoDup fs2 = true)
    (hnc1 : noFieldCapture fs1 = true) (hnc2 : noFieldCapture fs2 = true)
    (hp1 : allFieldsPure ρ fs1) (hp2 : allFieldsPure ρ fs2)
    (hsame : ∀ k, fs1.find? (fun p => p.1 == k) = fs2.find? (fun p => p.1 == k)) :
    evalBlock ρ { stmts := fieldsToDotStmts fs1, tail := none } =
    evalBlock ρ { stmts := fieldsToDotStmts fs2, tail := none } := by
  have hb1 : sugarBlock { stmts := [], tail := some (.recLit fs1) } =
      some { stmts := fieldsToDotStmts fs1, tail := none } := by
    unfold sugarBlock canSugarBlock
    simp [hne1, hnd1, hnc1, boundNames, exposedNames, noDupKeys, disjointFromStmts, keyIn]
  have hb2 : sugarBlock { stmts := [], tail := some (.recLit fs2) } =
      some { stmts := fieldsToDotStmts fs2, tail := none } := by
    unfold sugarBlock canSugarBlock
    simp [hne2, hnd2, hnc2, boundNames, exposedNames, noDupKeys, disjointFromStmts, keyIn]
  rw [block_dot_sugaring_sound ρ _ _ hb1, block_dot_sugaring_sound ρ _ _ hb2]
  rcases evalFieldExprs_of_pure ρ fs1 hp1 with ⟨vs1, hfe1, hk1, hl1⟩
  rcases evalFieldExprs_of_pure ρ fs2 hp2 with ⟨vs2, hfe2, hk2, hl2⟩
  simp only [evalBlock, evalStmts, evalExpr, hfe1, hfe2, List.nil_append]
  have hcanon : recCanon vs1 = recCanon vs2 := by
    apply recCanon_eq_of_lookup_eq
    · rw [hk1]; exact hnd1
    · rw [hk2]; exact hnd2
    · intro k
      rw [hl1 k, hl2 k, hsame k]
  rw [hcanon]

/-! ============================================================================
    Part 5: Conditional `if..else` Branch-Wise Sugaring & Exposed-Field Agreement
    ============================================================================ -/

/-- A braced conditional `if cond { thenBlk } else { elseBlk }`. -/
structure IfBlock where
  cond    : Expr
  thenBlk : Block
  elseBlk : Block
  deriving Repr, DecidableEq

/-- Big-step operational semantics of `IfBlock`. -/
def evalIfBlock (ρ : Env) (ib : IfBlock) : EvalRes (Val × List (VarId × Val)) :=
  match evalExpr ρ ib.cond with
  | .ok (.bool b) trc =>
    match evalBlock ρ (if b then ib.thenBlk else ib.elseBlk) with
    | .ok res trb => .ok res (trc ++ trb)
    | .ret rv trb => .ret rv (trc ++ trb)
    | .trap c trb => .trap c (trc ++ trb)
  | .ok _ trc => .trap ERR_TYPE_MISMATCH trc
  | .ret rv trc => .ret rv trc
  | .trap c trc => .trap c trc

/-- Canonical sorted exposed field set of a Form 2 block (`none` if not Form 2). -/
def exposedFieldSet (b : Block) : Option (List FieldId) :=
  match classifyBlock b with
  | .form2ExposedRecord fs => some (sortKeys fs)
  | _ => none

/-- Check whether two Form 2 branches satisfy Zed's exact exposed-field-set agreement
    (`E_BRANCH_EXPOSED_MISMATCH` in `design/03-05 §4`). -/
def branchesExposedAgree (b1 b2 : Block) : Bool :=
  match exposedFieldSet b1, exposedFieldSet b2 with
  | some ks1, some ks2 => ks1 == ks2
  | _, _ => false

/-- Branch-wise dot-sugaring for `if cond { ... } else { ... }`:
    sugars both branches iff both satisfy `sugarBlock` AND expose the exact same canonical field set. -/
def sugarIfBlock (ib : IfBlock) : Option IfBlock :=
  match sugarBlock ib.thenBlk, sugarBlock ib.elseBlk with
  | some tb', some eb' =>
    if branchesExposedAgree tb' eb' then
      some { cond := ib.cond, thenBlk := tb', elseBlk := eb' }
    else
      none
  | _, _ => none

/-- **Main Theorem 6 (Conditional `if..else` Branch-Wise Dot-Sugaring Soundness):**
    If `sugarIfBlock ib = some ib'`, then:
    1. `evalIfBlock ρ ib' = evalIfBlock ρ ib` for EVERY environment `ρ`, AND
    2. `branchesExposedAgree ib'.thenBlk ib'.elseBlk = true` (no `E_BRANCH_EXPOSED_MISMATCH`). -/
theorem if_block_dot_sugaring_sound (ρ : Env) (ib ib' : IfBlock)
    (hsug : sugarIfBlock ib = some ib') :
    evalIfBlock ρ ib' = evalIfBlock ρ ib ∧
    branchesExposedAgree ib'.thenBlk ib'.elseBlk = true := by
  unfold sugarIfBlock at hsug
  cases htb : sugarBlock ib.thenBlk with
  | none => rw [htb] at hsug; cases hsug
  | some tb' =>
    rw [htb] at hsug
    cases heb : sugarBlock ib.elseBlk with
    | none => rw [heb] at hsug; cases hsug
    | some eb' =>
      rw [heb] at hsug
      by_cases hagree : branchesExposedAgree tb' eb' = true
      · simp only [hagree, ite_true] at hsug
        injection hsug with hib'
        subst hib'
        constructor
        · unfold evalIfBlock
          cases evalExpr ρ ib.cond with
          | ok v trc =>
            cases v with
            | bool b =>
              cases b
              · simp [block_dot_sugaring_sound ρ ib.elseBlk eb' heb]
              · simp [block_dot_sugaring_sound ρ ib.thenBlk tb' htb]
            | int _ | record _ | arr _ => rfl
          | ret rv trc => rfl
          | trap c trc => rfl
        · exact hagree
      · simp only [hagree] at hsug
        cases hsug

/-! ============================================================================
    Part 6: `for` Comprehension Body Dot-Sugaring Soundness
    ============================================================================ -/

/-- A Zed `for` comprehension `for iterVar in xs { body }`. -/
structure ForLoop where
  iterVar : VarId
  body    : Block
  deriving Repr, DecidableEq

/-- Evaluate `for iterVar in xs { body }`, collecting yielded records into `.arr` and
    accumulating observable effect traces left-to-right (propagating early returns & traps). -/
def evalForLoop (ρ : Env) (fl : ForLoop) : List Val → EvalRes Val
  | [] => .ok (.arr []) []
  | x :: xs =>
    match evalBlock (envBind ρ fl.iterVar x) fl.body with
    | .ok (v, _) tr1 =>
      match evalForLoop ρ fl xs with
      | .ok (.arr vs) tr2 => .ok (.arr (v :: vs)) (tr1 ++ tr2)
      | .ok _ tr2 => .trap ERR_TYPE_MISMATCH (tr1 ++ tr2)
      | .ret rv tr2 => .ret rv (tr1 ++ tr2)
      | .trap c tr2 => .trap c (tr1 ++ tr2)
    | .ret rv tr1 => .ret rv tr1
    | .trap c tr1 => .trap c tr1

/-- Sugar the body of a `for` comprehension from a trailing record literal to dot-field assignments. -/
def sugarForLoop (fl : ForLoop) : Option ForLoop :=
  match sugarBlock fl.body with
  | some body' => some { iterVar := fl.iterVar, body := body' }
  | none => none

/-- **Main Theorem 7 (`for` Comprehension Body Dot-Sugaring Soundness):**
    For EVERY environment `ρ` and EVERY input sequence `xs : List Val` (empty, singleton,
    multi-element, effectful, or trapping mid-iteration), sugaring the `for` body preserves
    exact operational semantics (`evalForLoop`). -/
theorem for_body_dot_sugaring_sound (ρ : Env) (fl fl' : ForLoop) (xs : List Val)
    (hsug : sugarForLoop fl = some fl') :
    evalForLoop ρ fl' xs = evalForLoop ρ fl xs := by
  unfold sugarForLoop at hsug
  cases hb : sugarBlock fl.body with
  | none => rw [hb] at hsug; cases hsug
  | some body' =>
    rw [hb] at hsug
    injection hsug with hfl'
    subst hfl'
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [evalForLoop]
      rw [block_dot_sugaring_sound (envBind ρ fl.iterVar x) fl.body body' hb]
      rw [ih]

/-! ============================================================================
    Part 7: `loop` Generation Body Dot-Sugaring Soundness (`initial`, `x'` Carry-Forward & Frames)
    ============================================================================ -/

/-- A loop generation state declaration: `initial x = e;` (`exposed = false`)
    or `initial .x = e;` (`exposed = true`). -/
structure InitDecl where
  var      : VarId
  initExpr : Expr
  exposed  : Bool
  deriving Repr, DecidableEq

/-- A Zed generation `loop`:
    `loop stepVar { initial ...; while cond; body }`. -/
structure GenLoop where
  inits   : List InitDecl
  stepVar : VarId
  cond    : Expr
  body    : Block
  deriving Repr, DecidableEq

/-- Evaluate `initial` declarations left-to-right to produce the generation-0 loop state `σ_0`. -/
def evalInits (ρ : Env) : List InitDecl → EvalRes Env
  | [] => .ok [] []
  | d :: rest =>
    match evalExpr ρ d.initExpr with
    | .ok v tr1 =>
      match evalInits (envBind ρ d.var v) rest with
      | .ok σ tr2 => .ok ((d.var, v) :: σ) (tr1 ++ tr2)
      | .ret rv tr2 => .ret rv (tr1 ++ tr2)
      | .trap c tr2 => .trap c (tr1 ++ tr2)
    | .ret rv tr1 => .ret rv tr1
    | .trap c tr1 => .trap c tr1

/-- Apply Zed's automatic carry-forward rule (`design/03-05 §3.1`):
    for every loop state variable `(x, oldVal)` in `σ`, if `nexts` contains an update `x' = newVal`,
    advance `x` to `newVal`; otherwise `x` automatically carries forward `oldVal` (`x' = x`). -/
def applyCarryForward (σ : Env) (nexts : List (VarId × Val)) : Env :=
  σ.map (fun (x, oldVal) =>
    match envLookup nexts.reverse x with
    | some newVal => (x, newVal)
    | none => (x, oldVal))

/-- Fuel-bounded execution of `GenLoop` steps, collecting per-step frames `frames[t]`,
    final loop state `σ_N`, and exact accumulated effect trace. -/
def evalGenSteps (fuel : Nat) (step : Int) (ρ σ : Env) (gl : GenLoop) :
    EvalRes (List Val × Env) :=
  match fuel with
  | 0 => .ok ([], σ) []
  | fuel' + 1 =>
    let stepEnv := envBind (σ ++ ρ) gl.stepVar (.int step)
    match evalExpr stepEnv gl.cond with
    | .ok (.bool false) trc => .ok ([], σ) trc
    | .ok (.bool true) trc =>
      match evalBlock stepEnv gl.body with
      | .ok (frameVal, nexts) trb =>
        let σ' := applyCarryForward σ nexts
        match evalGenSteps fuel' (step + 1) ρ σ' gl with
        | .ok (frames, σFinal) trRest =>
          .ok (frameVal :: frames, σFinal) (trc ++ trb ++ trRest)
        | .ret rv trRest => .ret rv (trc ++ trb ++ trRest)
        | .trap c trRest => .trap c (trc ++ trb ++ trRest)
      | .ret rv trb => .ret rv (trc ++ trb)
      | .trap c trb => .trap c (trc ++ trb)
    | .ok _ trc => .trap ERR_TYPE_MISMATCH trc
    | .ret rv trc => .ret rv trc
    | .trap c trc => .trap c trc

/-- Full big-step operational semantics of `GenLoop` (when all `initial` vars are local). -/
def evalGenLoop (fuel : Nat) (ρ : Env) (gl : GenLoop) : EvalRes (List Val × Env) :=
  match evalInits ρ gl.inits with
  | .ok σ0 tr0 =>
    match evalGenSteps fuel 0 ρ σ0 gl with
    | .ok res tr1 => .ok res (tr0 ++ tr1)
    | .ret rv tr1 => .ret rv (tr0 ++ tr1)
    | .trap c tr1 => .trap c (tr0 ++ tr1)
  | .ret rv tr0 => .ret rv tr0
  | .trap c tr0 => .trap c tr0

/-- Precondition: every `initial` declaration in a `loop` is loop-local (`exposed = false`). -/
def allInitsLocal (inits : List InitDecl) : Bool :=
  inits.all (fun d => !d.exposed)

/-- Sugar a `loop` body from a trailing record literal to dot-field assignments,
    requiring `allInitsLocal gl.inits` so Form 2 does not merge exposed `initial .x` fields
    into the step record. -/
def sugarGenLoop (gl : GenLoop) : Option GenLoop :=
  if allInitsLocal gl.inits then
    match sugarBlock gl.body with
    | some body' => some { gl with body := body' }
    | none => none
  else
    none

/-- Step-level induction lemma for `evalGenSteps`. -/
theorem evalGenSteps_body_eq (fuel : Nat) (step : Int) (ρ σ : Env) (gl : GenLoop) (body' : Block)
    (hb : sugarBlock gl.body = some body') :
    evalGenSteps fuel step ρ σ { gl with body := body' } =
    evalGenSteps fuel step ρ σ gl := by
  induction fuel generalizing step σ with
  | zero => rfl
  | succ fuel' ih =>
    simp only [evalGenSteps]
    cases evalExpr (envBind (σ ++ ρ) gl.stepVar (.int step)) gl.cond with
    | ok v trc =>
      cases v with
      | bool b =>
        cases b
        · rfl
        · dsimp only
          rw [block_dot_sugaring_sound (envBind (σ ++ ρ) gl.stepVar (.int step)) gl.body body' hb]
          cases evalBlock (envBind (σ ++ ρ) gl.stepVar (.int step)) gl.body with
          | ok res trb =>
            rcases res with ⟨frameVal, nexts⟩
            dsimp only
            rw [ih (step + 1) (applyCarryForward σ nexts)]
          | ret rv trb => rfl
          | trap c trb => rfl
      | int _ | record _ | arr _ => rfl
    | ret rv trc => rfl
    | trap c trc => rfl

/-- **Main Theorem 8 (`loop` Generation Body Dot-Sugaring Soundness):**
    For EVERY fuel bound `fuel`, EVERY environment `ρ`, and EVERY `GenLoop` `gl` with
    `sugarGenLoop gl = some gl'`, `gl'` and `gl` produce the **exact same** frame history
    `frames[0..N-1]`, final generation state `σ_N`, trap/early-return outcome, and effect trace. -/
theorem gen_loop_dot_sugaring_sound (fuel : Nat) (ρ : Env) (gl gl' : GenLoop)
    (hsug : sugarGenLoop gl = some gl') :
    evalGenLoop fuel ρ gl' = evalGenLoop fuel ρ gl := by
  unfold sugarGenLoop at hsug
  by_cases hloc : allInitsLocal gl.inits = true
  · simp only [hloc, ite_true] at hsug
    cases hb : sugarBlock gl.body with
    | none => rw [hb] at hsug; cases hsug
    | some body' =>
      rw [hb] at hsug
      injection hsug with hgl'
      subst hgl'
      unfold evalGenLoop
      cases evalInits ρ gl.inits with
      | ok σ0 tr0 =>
        simp only [evalGenSteps_body_eq fuel 0 ρ σ0 gl body' hb]
      | ret rv tr0 => rfl
      | trap c tr0 => rfl
  · simp only [hloc] at hsug
    cases hsug

/-- Form 2 `loop` semantics when `initial .x` declarations ARE exposed (`design/03-05 §1.2(4)`):
    each Form 2 step record merges every `exposed = true` initial variable's current value
    into the yielded frame record. -/
def mergeExposedInits (inits : List InitDecl) (σ : Env) (frameVal : Val) : Val :=
  let expFields : List (FieldId × Val) :=
    inits.filterMap (fun d =>
      if d.exposed then
        match envLookup σ d.var with
        | some v => some (d.var, v)
        | none => none
      else
        none)
  match frameVal with
  | .record fs => .record (recCanon (expFields ++ fs))
  | other => other

/-- Form 2 `loop` step evaluator honoring exposed `initial .x` declarations. -/
def evalGenStepsForm2 (fuel : Nat) (step : Int) (ρ σ : Env) (gl : GenLoop) :
    EvalRes (List Val × Env) :=
  match fuel with
  | 0 => .ok ([], σ) []
  | fuel' + 1 =>
    let stepEnv := envBind (σ ++ ρ) gl.stepVar (.int step)
    match evalExpr stepEnv gl.cond with
    | .ok (.bool false) trc => .ok ([], σ) trc
    | .ok (.bool true) trc =>
      match evalBlock stepEnv gl.body with
      | .ok (frameVal, nexts) trb =>
        let mergedFrame := mergeExposedInits gl.inits σ frameVal
        let σ' := applyCarryForward σ nexts
        match evalGenStepsForm2 fuel' (step + 1) ρ σ' gl with
        | .ok (frames, σFinal) trRest =>
          .ok (mergedFrame :: frames, σFinal) (trc ++ trb ++ trRest)
        | .ret rv trRest => .ret rv (trc ++ trb ++ trRest)
        | .trap c trRest => .trap c (trc ++ trb ++ trRest)
      | .ret rv trb => .ret rv (trc ++ trb)
      | .trap c trb => .trap c (trc ++ trb)
    | .ok _ trc => .trap ERR_TYPE_MISMATCH trc
    | .ret rv trc => .ret rv trc
    | .trap c trc => .trap c trc

def evalGenLoopForm2 (fuel : Nat) (ρ : Env) (gl : GenLoop) : EvalRes (List Val × Env) :=
  match evalInits ρ gl.inits with
  | .ok σ0 tr0 =>
    match evalGenStepsForm2 fuel 0 ρ σ0 gl with
    | .ok res tr1 => .ok res (tr0 ++ tr1)
    | .ret rv tr1 => .ret rv (tr0 ++ tr1)
    | .trap c tr1 => .trap c (tr0 ++ tr1)
  | .ret rv tr0 => .ret rv tr0
  | .trap c tr0 => .trap c tr0

theorem filterMap_none_of_allInitsLocal (inits : List InitDecl) (σ : Env)
    (hloc : allInitsLocal inits = true) :
    inits.filterMap (fun d =>
      if d.exposed then
        match envLookup σ d.var with
        | some v => some (d.var, v)
        | none => none
      else
        none) = [] := by
  induction inits with
  | nil => rfl
  | cons d rest ih =>
    simp only [allInitsLocal, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hloc
    rcases hloc with ⟨hd, hrest⟩
    simp [hd, ih hrest]

theorem recCanon_idempotent (fs : List (FieldId × Val)) :
    recCanon (recCanon fs) = recCanon fs := by
  apply sorted_eq_of_lookup_eq (recCanon_sorted (recCanon fs)) (recCanon_sorted fs)
  intro k
  have hnd : noDupKeys ((recCanon fs).map Prod.fst) = true := by
    have hsorted := recCanon_sorted fs
    clear k
    generalize recCanon fs = l at hsorted
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨f, v⟩
      simp only [List.map_cons, noDupKeys, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · have hgt := hsorted.1
        clear ih hsorted
        induction tl with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨g, w⟩
          have hne : g ≠ f := Nat.ne_of_gt hgt.1
          have hbeq : (g == f) = false := beq_false_of_ne hne
          simp only [List.map_cons, keyIn, List.any_cons, hbeq, Bool.false_or]
          exact ih2 hgt.2
      · exact ih hsorted.2
  exact recLookup_recCanon hnd k

/-- When `allInitsLocal gl.inits = true`, `mergeExposedInits` is the identity on canonical records. -/
theorem mergeExposedInits_of_allInitsLocal (inits : List InitDecl) (σ : Env)
    (fs : List (FieldId × Val)) (hloc : allInitsLocal inits = true) :
    mergeExposedInits inits σ (.record (recCanon fs)) = .record (recCanon fs) := by
  unfold mergeExposedInits
  dsimp only
  rw [filterMap_none_of_allInitsLocal inits σ hloc, List.nil_append, recCanon_idempotent]

/-- Every Form 2 block (`tail = none`) that evaluates normally yields a canonical `.record (recCanon _)`. -/
theorem evalBlock_none_yields_canon_record (ρ : Env) (b : Block) (htail : b.tail = none)
    {v : Val} {nexts : List (VarId × Val)} {tr : Trace}
    (heval : evalBlock ρ b = .ok (v, nexts) tr) :
    ∃ fs, v = .record (recCanon fs) := by
  unfold evalBlock at heval
  dsimp only at heval
  cases hst : evalStmts { env := ρ, exposed := [], nexts := [], trace := [] } b.stmts with
  | ret _ _ => rw [hst] at heval; cases heval
  | trap _ _ => rw [hst] at heval; cases heval
  | ok st' tr' =>
    rw [hst, htail] at heval
    dsimp only at heval
    by_cases hemp : st'.exposed.isEmpty = true
    · rw [ite_eq_left hemp] at heval; cases heval
    · rw [ite_eq_right hemp] at heval
      injection heval with hpair _
      injection hpair with hv _
      exact ⟨st'.exposed, hv.symm⟩

theorem evalGenStepsForm2_eq_evalGenSteps (fuel : Nat) (step : Int) (ρ σ : Env) (gl : GenLoop)
    (hloc : allInitsLocal gl.inits = true) (htail : gl.body.tail = none) :
    evalGenStepsForm2 fuel step ρ σ gl = evalGenSteps fuel step ρ σ gl := by
  induction fuel generalizing step σ with
  | zero => rfl
  | succ fuel' ih =>
    simp only [evalGenStepsForm2, evalGenSteps]
    cases evalExpr (envBind (σ ++ ρ) gl.stepVar (.int step)) gl.cond with
    | ok v trc =>
      cases v with
      | bool b =>
        cases b
        · rfl
        · dsimp only
          cases hb : evalBlock (envBind (σ ++ ρ) gl.stepVar (.int step)) gl.body with
          | ok res trb =>
            rcases res with ⟨frameVal, nexts⟩
            rcases evalBlock_none_yields_canon_record _ gl.body htail hb with ⟨fs, rfl⟩
            dsimp only
            rw [mergeExposedInits_of_allInitsLocal gl.inits σ fs hloc]
            rw [ih (step + 1) (applyCarryForward σ nexts)]
          | ret rv trb => rfl
          | trap c trb => rfl
      | int _ | record _ | arr _ => rfl
    | ret rv trc => rfl
    | trap c trc => rfl

/-- **Main Theorem 9 (End-to-End Form 2 vs Form 3 `loop` Equivalence):**
    When `sugarGenLoop gl = some gl'`, executing `gl'` under the full Form 2 `loop` semantics
    (with `initial .x` frame-merging enabled) is **identically equal** to executing `gl` under
    Form 3 `loop` semantics. -/
theorem gen_loop_form2_dot_sugaring_sound (fuel : Nat) (ρ : Env) (gl gl' : GenLoop)
    (hsug : sugarGenLoop gl = some gl') :
    evalGenLoopForm2 fuel ρ gl' = evalGenLoop fuel ρ gl := by
  have hloc : allInitsLocal gl'.inits = true ∧ gl'.body.tail = none := by
    unfold sugarGenLoop at hsug
    by_cases hl : allInitsLocal gl.inits = true
    · simp only [hl, ite_true] at hsug
      cases hb : sugarBlock gl.body with
      | none => rw [hb] at hsug; cases hsug
      | some body' =>
        rw [hb] at hsug
        injection hsug with hgl'
        subst hgl'
        refine ⟨hl, ?_⟩
        unfold sugarBlock at hb
        split at hb
        · cases hbt : gl.body.tail with
          | none => rw [hbt] at hb; cases hb
          | some te =>
            rw [hbt] at hb
            cases te with
            | recLit fs => injection hb with hbody'; subst hbody'; rfl
            | litInt _ | litBool _ | var _ | add _ _ | sub _ _ | mul _ _ | lt _ _
            | eq _ _ | ifExpr _ _ _ | fieldProj _ _ | emit _ _ | trap _ => cases hb
        · cases hb
    · simp only [hl] at hsug; cases hsug
  have h21 : evalGenLoopForm2 fuel ρ gl' = evalGenLoop fuel ρ gl' := by
    unfold evalGenLoopForm2 evalGenLoop
    cases evalInits ρ gl'.inits with
    | ok σ0 tr0 =>
      simp only [evalGenStepsForm2_eq_evalGenSteps fuel 0 ρ σ0 gl' hloc.1 hloc.2]
    | ret _ _ => rfl
    | trap _ _ => rfl
  rw [h21, gen_loop_dot_sugaring_sound fuel ρ gl gl' hsug]

/-! ============================================================================
    Part 8: Fail-Closed Negative-Control Counterexamples (`¬ ...`) & Witnesses
    ============================================================================ -/

/-- Human-readable symbol constants for executable counterexamples & witnesses. -/
def V_A : VarId := 0
def V_B : VarId := 1
def V_X : VarId := 2
def V_G : VarId := 3
def V_I : VarId := 4
def V_S : VarId := 5

/-- **Negative Control 1 (Dropping `fields ≠ []` turns Form 1 `{}` into Form 0 trap):**
    In Zed's four-form block system, `{}` as a trailing record literal evaluates to `.record []`,
    whereas replacing it with zero dot-assignments yields a Form 0 empty block that traps
    with `ERR_EMPTY_BLOCK` (`E_EMPTY_BLOCK_VALUE`). -/
theorem neg_ctrl_empty_record_becomes_form0 :
    let bRec : Block := { stmts := [], tail := some (.recLit []) }
    let bDot : Block := { stmts := [], tail := none }
    canSugarBlock bRec = false ∧
    evalBlock [] bRec = .ok (.record [], []) [] ∧
    evalBlock [] bDot = .trap ERR_EMPTY_BLOCK [] ∧
    evalBlock [] bDot ≠ evalBlock [] bRec := by
  decide

/-- **Negative Control 2 (Dropping `noFieldCapture` breaks lexical scoping equivalence):**
    With outer `a = 100`:
    - Trailing record literal `{ a: 1, b: a + 1 }` evaluates both RHSs in `ρ = [a ↦ 100]`,
      yielding `{ a: 1, b: 101 }`.
    - Dot-field block `.a = 1; .b = a + 1;` binds `a = 1` in block scope before evaluating
      `.b = a + 1`, yielding `{ a: 1, b: 2 }`! -/
theorem neg_ctrl_field_capture_breaks_equiv :
    let ρ : Env := [(V_A, .int 100)]
    let fields : List (FieldId × Expr) :=
      [(V_A, .litInt 1), (V_B, .add (.var V_A) (.litInt 1))]
    let bRec : Block := { stmts := [], tail := some (.recLit fields) }
    let bDot : Block := { stmts := fieldsToDotStmts fields, tail := none }
    noFieldCapture fields = false ∧
    canSugarBlock bRec = false ∧
    evalBlock ρ bRec = .ok (.record [(V_A, .int 1), (V_B, .int 101)], []) [] ∧
    evalBlock ρ bDot = .ok (.record [(V_A, .int 1), (V_B, .int 2)], []) [] ∧
    evalBlock ρ bDot ≠ evalBlock ρ bRec := by
  decide

/-- **Negative Control 3 (Dropping `fieldsNoDup` violates `E_RES_DUPLICATE` and breaks capture):**
    Duplicate field `{ a: 1, a: a + 2 }` in `ρ = [a ↦ 10]` evaluates to `{ a: 12 }`,
    whereas `.a = 1; .a = a + 2;` both fails static `E_RES_DUPLICATE` (`invalidDuplicate`)
    and dynamically evaluates to `{ a: 3 }`! -/
theorem neg_ctrl_duplicate_field_breaks_equiv :
    let ρ : Env := [(V_A, .int 10)]
    let fields : List (FieldId × Expr) :=
      [(V_A, .litInt 1), (V_A, .add (.var V_A) (.litInt 2))]
    let bRec : Block := { stmts := [], tail := some (.recLit fields) }
    let bDot : Block := { stmts := fieldsToDotStmts fields, tail := none }
    fieldsNoDup fields = false ∧
    canSugarBlock bRec = false ∧
    classifyBlock bDot = .invalidDuplicate ∧
    evalBlock ρ bRec = .ok (.record [(V_A, .int 12)], []) [] ∧
    evalBlock ρ bDot = .ok (.record [(V_A, .int 3)], []) [] ∧
    evalBlock ρ bDot ≠ evalBlock ρ bRec := by
  decide

/-- **Negative Control 4 (Dropping `disjointFromStmts` violates `E_RES_DUPLICATE`):**
    `{ x = 10; { x: x + 1 } }` is a valid Form 3 block returning `{ x: 11 }`,
    whereas `{ x = 10; .x = x + 1; }` defines `x` twice in the same block scope and is
    rejected as `.invalidDuplicate` (`E_RES_DUPLICATE`)! -/
theorem neg_ctrl_stmt_collision_breaks_scope :
    let stmts : List Stmt := [.localBind V_X (.litInt 10)]
    let fields : List (FieldId × Expr) := [(V_X, .add (.var V_X) (.litInt 1))]
    let bRec : Block := { stmts := stmts, tail := some (.recLit fields) }
    let bDot : Block := { stmts := stmts ++ fieldsToDotStmts fields, tail := none }
    disjointFromStmts stmts fields = false ∧
    canSugarBlock bRec = false ∧
    classifyBlock bRec = .form3MaskedBareExpr ∧
    classifyBlock bDot = .invalidDuplicate := by
  decide

/-- **Negative Control 5 (Dropping `exposedNames b.stmts = []` leaks extra record fields):**
    If `stmts` already contains `.g = 9;`, then `{ .g = 9; { a: 1 } }` is `.invalidMixed`
    (`E_BLOCK_BARE_WITH_EXPOSED`) and evaluates to `{ a: 1 }`, whereas `{ .g = 9; .a = 1; }`
    evaluates to `{ a: 1, g: 9 }` — strictly different record shapes! -/
theorem neg_ctrl_prior_exposed_breaks_field_set :
    let stmts : List Stmt := [.dotBind V_G (.litInt 9)]
    let fields : List (FieldId × Expr) := [(V_A, .litInt 1)]
    let bRec : Block := { stmts := stmts, tail := some (.recLit fields) }
    let bDot : Block := { stmts := stmts ++ fieldsToDotStmts fields, tail := none }
    (exposedNames stmts).isEmpty = false ∧
    canSugarBlock bRec = false ∧
    classifyBlock bRec = .invalidMixed ∧
    evalBlock [] bRec = .ok (.record [(V_A, .int 1)], []) [] ∧
    evalBlock [] bDot = .ok (.record [(V_A, .int 1), (V_G, .int 9)], []) [] ∧
    evalBlock [] bDot ≠ evalBlock [] bRec := by
  decide

/-- **Negative Control 6 (Reordering effectful fields reverses observable effect trace):**
    While pure fields may be reordered freely (`pure_dot_fields_reorder_sound`),
    reordering `{ a: emit(1, 10), b: emit(2, 20) }` into `.b = emit(2, 20); .a = emit(1, 10);`
    reverses the observable effect trace `[(1, 10), (2, 20)] ≠ [(2, 20), (1, 10)]`. -/
theorem neg_ctrl_effect_reorder_breaks_trace :
    let bRec : Block := {
      stmts := [],
      tail := some (.recLit [(V_A, .emit 1 (.litInt 10)), (V_B, .emit 2 (.litInt 20))])
    }
    let bDotReordered : Block := {
      stmts := [.dotBind V_B (.emit 2 (.litInt 20)), .dotBind V_A (.emit 1 (.litInt 10))],
      tail := none
    }
    evalBlock [] bRec = .ok (.record [(V_A, .int 10), (V_B, .int 20)], []) [(1, 10), (2, 20)] ∧
    evalBlock [] bDotReordered = .ok (.record [(V_A, .int 10), (V_B, .int 20)], []) [(2, 20), (1, 10)] ∧
    evalBlock [] bDotReordered ≠ evalBlock [] bRec := by
  decide

/-- **Negative Control 7 (Reordering trapping fields changes observed runtime trap code):**
    Reordering `{ a: trap(41), b: trap(42) }` into `.b = trap(42); .a = trap(41);`
    changes the runtime trap code from `41` to `42`. -/
theorem neg_ctrl_trap_reorder_breaks_error :
    let bRec : Block := {
      stmts := [],
      tail := some (.recLit [(V_A, .trap 41), (V_B, .trap 42)])
    }
    let bDotReordered : Block := {
      stmts := [.dotBind V_B (.trap 42), .dotBind V_A (.trap 41)],
      tail := none
    }
    evalBlock [] bRec = .trap 41 [] ∧
    evalBlock [] bDotReordered = .trap 42 [] ∧
    evalBlock [] bDotReordered ≠ evalBlock [] bRec := by
  decide

/-- **Negative Control 8 (Dropping `allInitsLocal` in `loop` breaks Form 2 vs Form 3 frame shape):**
    When `initial .s = 0;` is exposed (`exposed = true`), Form 2 `loop` frames merge `s` into
    each frame record (`{ a: 1, s: 0 }`), whereas Form 3 trailing `{ a: s + 1 }` yields `{ a: 1 }`. -/
theorem neg_ctrl_exposed_initial_breaks_loop :
    let glRec : GenLoop := {
      inits := [{ var := V_S, initExpr := .litInt 0, exposed := true }],
      stepVar := V_I,
      cond := .lt (.var V_I) (.litInt 1),
      body := { stmts := [.nextBind V_S (.add (.var V_S) (.litInt 1))],
                tail := some (.recLit [(V_A, .add (.var V_S) (.litInt 1))]) }
    }
    let glDot : GenLoop := {
      inits := glRec.inits,
      stepVar := V_I,
      cond := glRec.cond,
      body := { stmts := [.nextBind V_S (.add (.var V_S) (.litInt 1)),
                          .dotBind V_A (.add (.var V_S) (.litInt 1))],
                tail := none }
    }
    allInitsLocal glRec.inits = false ∧
    sugarGenLoop glRec = none ∧
    evalGenLoop 5 [] glRec = .ok ([.record [(V_A, .int 1)]], [(V_S, .int 1)]) [] ∧
    evalGenLoopForm2 5 [] glDot = .ok ([.record [(V_A, .int 1), (V_S, .int 0)]], [(V_S, .int 1)]) [] ∧
    evalGenLoopForm2 5 [] glDot ≠ evalGenLoop 5 [] glRec := by
  decide

/-! ### Executable Kernel-Checked Positive Witnesses (`decide`) -/

/-- Witness 1: Exact block sugar → desugar round-trip and operational equivalence with effects & `nexts`. -/
theorem witness_block_sugar_desugar_roundtrip :
    let b : Block := {
      stmts := [
        .localBind V_X (.add (.var V_I) (.litInt 10)),
        .nextBind V_S (.add (.var V_S) (.var V_X)),
        .effStmt 7 (.var V_X)
      ],
      tail := some (.recLit [
        (V_B, .mul (.var V_X) (.litInt 2)),
        (V_A, .emit 8 (.var V_X))
      ])
    }
    let b' : Block := {
      stmts := [
        .localBind V_X (.add (.var V_I) (.litInt 10)),
        .nextBind V_S (.add (.var V_S) (.var V_X)),
        .effStmt 7 (.var V_X),
        .dotBind V_B (.mul (.var V_X) (.litInt 2)),
        .dotBind V_A (.emit 8 (.var V_X))
      ],
      tail := none
    }
    let ρ : Env := [(V_I, .int 5), (V_S, .int 100)]
    sugarBlock b = some b' ∧
    desugarBlock b' = some b ∧
    classifyBlock b = .form3MaskedBareExpr ∧
    classifyBlock b' = .form2ExposedRecord [V_B, V_A] ∧
    evalBlock ρ b' = evalBlock ρ b ∧
    evalBlock ρ b' = .ok (.record [(V_A, .int 15), (V_B, .int 30)], [(V_S, .int 115)]) [(7, 15), (8, 15)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 2: `for` comprehension body dot-sugaring over a 3-element array with effects. -/
theorem witness_for_loop_dot_sugar_equiv :
    let fl : ForLoop := {
      iterVar := V_I,
      body := {
        stmts := [.localBind V_X (.mul (.var V_I) (.litInt 3))],
        tail := some (.recLit [(V_A, .emit 1 (.var V_X)), (V_B, .add (.var V_X) (.litInt 1))])
      }
    }
    let fl' : ForLoop := {
      iterVar := V_I,
      body := {
        stmts := [
          .localBind V_X (.mul (.var V_I) (.litInt 3)),
          .dotBind V_A (.emit 1 (.var V_X)),
          .dotBind V_B (.add (.var V_X) (.litInt 1))
        ],
        tail := none
      }
    }
    let xs : List Val := [.int 1, .int 2, .int 3]
    sugarForLoop fl = some fl' ∧
    evalForLoop [] fl' xs = evalForLoop [] fl xs ∧
    evalForLoop [] fl' xs = .ok (.arr [
      .record [(V_A, .int 3), (V_B, .int 4)],
      .record [(V_A, .int 6), (V_B, .int 7)],
      .record [(V_A, .int 9), (V_B, .int 10)]
    ]) [(1, 3), (1, 6), (1, 9)] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 3: `loop` generation body dot-sugaring with `initial` state, `x'` carry-forward, and 3 frames. -/
theorem witness_gen_loop_carry_forward_dot_sugar_equiv :
    let gl : GenLoop := {
      inits := [
        { var := V_S, initExpr := .litInt 0, exposed := false },
        { var := V_G, initExpr := .litInt 42, exposed := false }
      ],
      stepVar := V_I,
      cond := .lt (.var V_I) (.litInt 3),
      body := {
        stmts := [
          .localBind V_X (.add (.var V_S) (.var V_I)),
          .nextBind V_S (.add (.var V_X) (.litInt 1))
        ],
        tail := some (.recLit [
          (V_A, .var V_X),
          (V_B, .add (.var V_X) (.var V_G))
        ])
      }
    }
    let gl' : GenLoop := {
      inits := gl.inits,
      stepVar := V_I,
      cond := gl.cond,
      body := {
        stmts := [
          .localBind V_X (.add (.var V_S) (.var V_I)),
          .nextBind V_S (.add (.var V_X) (.litInt 1)),
          .dotBind V_A (.var V_X),
          .dotBind V_B (.add (.var V_X) (.var V_G))
        ],
        tail := none
      }
    }
    sugarGenLoop gl = some gl' ∧
    evalGenLoop 10 [] gl' = evalGenLoop 10 [] gl ∧
    evalGenLoop 10 [] gl' = .ok ([
      .record [(V_A, .int 0), (V_B, .int 42)],
      .record [(V_A, .int 2), (V_B, .int 44)],
      .record [(V_A, .int 5), (V_B, .int 47)]
    ], [(V_S, .int 6), (V_G, .int 42)]) [] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 4: `if..else` branch-wise dot-sugaring with canonical exposed-field agreement
    even when branches list fields in opposite order (`{ b, a }` vs `{ a, b }`). -/
theorem witness_if_block_dot_sugar_equiv :
    let ib : IfBlock := {
      cond := .lt (.var V_I) (.litInt 0),
      thenBlk := { stmts := [], tail := some (.recLit [(V_B, .litInt (-1)), (V_A, .litInt 0)]) },
      elseBlk := { stmts := [], tail := some (.recLit [(V_A, .litInt 1), (V_B, .litInt 2)]) }
    }
    let ib' : IfBlock := {
      cond := ib.cond,
      thenBlk := { stmts := [.dotBind V_B (.litInt (-1)), .dotBind V_A (.litInt 0)], tail := none },
      elseBlk := { stmts := [.dotBind V_A (.litInt 1), .dotBind V_B (.litInt 2)], tail := none }
    }
    sugarIfBlock ib = some ib' ∧
    branchesExposedAgree ib'.thenBlk ib'.elseBlk = true ∧
    evalIfBlock [(V_I, .int (-5))] ib' = evalIfBlock [(V_I, .int (-5))] ib ∧
    evalIfBlock [(V_I, .int 5)] ib' = evalIfBlock [(V_I, .int 5)] ib := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.BlockFieldDotSugaringSound
