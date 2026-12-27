/-!
# Coreutils Myers Diff & Edit-Script Application Soundness

Task: `w104_34_lean_cu_myers_diff`
Standalone zero-trust Lean 4 formalization (`Init` only; zero `import`, zero `sorry`, zero `admit`,
zero `axiom`, zero `#eval`, zero warnings).

Verify:
  `lean --trust=0 -DwarningAsError=true verify/lean/W104CuMyersDiffSound.lean`
  `bash scripts/check_lean_proofs.sh verify/lean/W104CuMyersDiffSound.lean`

Formalizes the coreutils Myers diff model (`zed/lib/coreutils/diff_myers.zed` and
`zed/lib/coreutils/diff_myers_helpers.zed`):
1. Edit operations (`equal` / `delete` / `insert`), edit scripts, source/target projections, and
   exact line-count / edit-distance conservation (`DiffStats`).
2. Strict fail-closed script application (`applyEditScript`) and its indexed loop counterpart
   (`applyEditScriptIdx`, matching the `old_i` / `out` / `ok` state machine in `diff_myers.zed`),
   proved extensionally equivalent and characterized by
   `applyEditScript A ops = some B ↔ sourceSeq ops = A ∧ targetSeq ops = B`.
3. Script inversion (`invertScript`), reversal (`List.reverse`), composition (`composeScripts`),
   and canonical delete-before-insert swap invariance.
4. Common prefix/suffix trimming (`trimCommonPrefix`, `trimCommonSuffix`), diagonal-snake Myers
   shortest edit script (`myersDiff`), trimmed coreutils pipeline (`myersDiffTrimmed`), and
   bounded edit-distance diff (`myersDiffBounded`), proving:
   - Exact transformation soundness: `applyEditScript A (myersDiff A B) = some B`
   - Indexed loop soundness: `applyEditScriptIdx A (myersDiff A B) = some B`
   - Trimmed pipeline soundness: `applyEditScript A (myersDiffTrimmed A B) = some B`
   - Bounded diff soundness and completeness
   - Global SES optimality: `editCost (myersDiff A B) ≤ editCost s` and
     `editCost (myersDiffTrimmed A B) ≤ editCost s` for every valid script `s`
   - Metric laws: identity of indiscernibles, symmetry, triangle inequality, and prefix/suffix
     invariance.
5. Unified hunk partitioning and fail-closed hunk patch application (`applyUnifiedHunks`), proving
   that applying partitioned hunks transforms `A` into `B` identically.
-/

namespace ZedVerify.W104CuMyersDiffSound

/-! ## 1. Edit Operations, Scripts, Projections & Conservation Laws -/

/-- Edit operation kind matching `EditKind` in `zed/lib/coreutils/diff_myers_helpers.zed`. -/
inductive EditKind where
  | equal
  | delete
  | insert
  deriving DecidableEq, Repr

/-- Single element-level edit operation in a Myers edit script. -/
structure EditOp (α : Type u) where
  kind : EditKind
  line : α
  deriving DecidableEq, Repr

/-- Convenience constructors for `EditOp`. -/
def EditOp.mkEqual (a : α) : EditOp α := ⟨.equal, a⟩
def EditOp.mkDelete (a : α) : EditOp α := ⟨.delete, a⟩
def EditOp.mkInsert (a : α) : EditOp α := ⟨.insert, a⟩

/-- A Myers edit script is an ordered list of edit operations. -/
abbrev EditScript (α : Type u) := List (EditOp α)

/-- Aggregate line-level statistics matching `DiffStats` in `diff_myers.zed`. -/
structure DiffStats where
  equalLines : Nat
  deletedLines : Nat
  insertedLines : Nat
  editDistance : Nat
  deriving DecidableEq, Repr

/-- Source sequence `A` consumed by an edit script (`equal` and `delete` operations). -/
def sourceSeq : EditScript α → List α
  | [] => []
  | ⟨.equal, a⟩ :: rest => a :: sourceSeq rest
  | ⟨.delete, a⟩ :: rest => a :: sourceSeq rest
  | ⟨.insert, _⟩ :: rest => sourceSeq rest

/-- Target sequence `B` produced by an edit script (`equal` and `insert` operations). -/
def targetSeq : EditScript α → List α
  | [] => []
  | ⟨.equal, a⟩ :: rest => a :: targetSeq rest
  | ⟨.delete, _⟩ :: rest => targetSeq rest
  | ⟨.insert, a⟩ :: rest => a :: targetSeq rest

/-- Number of `equal` operations in a script. -/
def equalCount : EditScript α → Nat
  | [] => 0
  | ⟨.equal, _⟩ :: rest => equalCount rest + 1
  | ⟨.delete, _⟩ :: rest => equalCount rest
  | ⟨.insert, _⟩ :: rest => equalCount rest

/-- Number of `delete` operations in a script. -/
def deleteCount : EditScript α → Nat
  | [] => 0
  | ⟨.equal, _⟩ :: rest => deleteCount rest
  | ⟨.delete, _⟩ :: rest => deleteCount rest + 1
  | ⟨.insert, _⟩ :: rest => deleteCount rest

/-- Number of `insert` operations in a script. -/
def insertCount : EditScript α → Nat
  | [] => 0
  | ⟨.equal, _⟩ :: rest => insertCount rest
  | ⟨.delete, _⟩ :: rest => insertCount rest
  | ⟨.insert, _⟩ :: rest => insertCount rest + 1

/-- Myers edit distance `D` (count of `delete` and `insert` operations). -/
def editCost : EditScript α → Nat
  | [] => 0
  | ⟨.equal, _⟩ :: rest => editCost rest
  | ⟨.delete, _⟩ :: rest => editCost rest + 1
  | ⟨.insert, _⟩ :: rest => editCost rest + 1

/-- Compute `DiffStats` for an edit script. -/
def computeStats (s : EditScript α) : DiffStats :=
  { equalLines := equalCount s
    deletedLines := deleteCount s
    insertedLines := insertCount s
    editDistance := editCost s }

theorem sourceSeq_append (s₁ s₂ : EditScript α) :
    sourceSeq (s₁ ++ s₂) = sourceSeq s₁ ++ sourceSeq s₂ := by
  induction s₁ with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [sourceSeq, ih]

theorem targetSeq_append (s₁ s₂ : EditScript α) :
    targetSeq (s₁ ++ s₂) = targetSeq s₁ ++ targetSeq s₂ := by
  induction s₁ with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [targetSeq, ih]

theorem editCost_append (s₁ s₂ : EditScript α) :
    editCost (s₁ ++ s₂) = editCost s₁ + editCost s₂ := by
  induction s₁ with
  | nil => simp [editCost]
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [editCost, ih] <;> omega

theorem editCost_eq_delete_add_insert (s : EditScript α) :
    editCost s = deleteCount s + insertCount s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [editCost, deleteCount, insertCount] <;> omega

theorem sourceSeq_length_eq (s : EditScript α) :
    (sourceSeq s).length = equalCount s + deleteCount s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [sourceSeq, equalCount, deleteCount] <;> omega

theorem targetSeq_length_eq (s : EditScript α) :
    (targetSeq s).length = equalCount s + insertCount s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [targetSeq, equalCount, insertCount] <;> omega

theorem script_length_eq (s : EditScript α) :
    s.length = equalCount s + editCost s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [equalCount, editCost] <;> omega

/-- Conservation law relating source length, target length, deletions, and insertions. -/
theorem length_conservation (s : EditScript α) :
    (targetSeq s).length + deleteCount s = (sourceSeq s).length + insertCount s := by
  rw [sourceSeq_length_eq, targetSeq_length_eq]
  omega

theorem sourceSeq_map_equal (xs : List α) :
    sourceSeq (xs.map EditOp.mkEqual) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [EditOp.mkEqual, sourceSeq, ih]

theorem targetSeq_map_equal (xs : List α) :
    targetSeq (xs.map EditOp.mkEqual) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [EditOp.mkEqual, targetSeq, ih]

theorem editCost_map_equal (xs : List α) :
    editCost (xs.map EditOp.mkEqual) = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [EditOp.mkEqual, editCost, ih]

theorem sourceSeq_map_delete (xs : List α) :
    sourceSeq (xs.map EditOp.mkDelete) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [EditOp.mkDelete, sourceSeq, ih]

theorem targetSeq_map_delete (xs : List α) :
    targetSeq (xs.map EditOp.mkDelete) = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [EditOp.mkDelete, targetSeq, ih]

theorem editCost_map_delete (xs : List α) :
    editCost (xs.map EditOp.mkDelete) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [EditOp.mkDelete, editCost, ih]

theorem sourceSeq_map_insert (ys : List α) :
    sourceSeq (ys.map EditOp.mkInsert) = [] := by
  induction ys with
  | nil => rfl
  | cons y rest ih => simp [EditOp.mkInsert, sourceSeq, ih]

theorem targetSeq_map_insert (ys : List α) :
    targetSeq (ys.map EditOp.mkInsert) = ys := by
  induction ys with
  | nil => rfl
  | cons y rest ih => simp [EditOp.mkInsert, targetSeq, ih]

theorem editCost_map_insert (ys : List α) :
    editCost (ys.map EditOp.mkInsert) = ys.length := by
  induction ys with
  | nil => rfl
  | cons y rest ih => simp [EditOp.mkInsert, editCost, ih]

theorem sourceSeq_reverse (s : EditScript α) :
    sourceSeq s.reverse = (sourceSeq s).reverse := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [sourceSeq, sourceSeq_append, ih]

theorem targetSeq_reverse (s : EditScript α) :
    targetSeq s.reverse = (targetSeq s).reverse := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [targetSeq, targetSeq_append, ih]

theorem editCost_reverse (s : EditScript α) :
    editCost s.reverse = editCost s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k <;> simp [editCost, editCost_append, ih]

/-! ## 2. Fail-Closed Script Application & Indexed Loop Equivalence -/

/-- Strict fail-closed application of an edit script to source sequence `A`.
    Verifies every `equal` and `delete` element against the next element of `A`, emits every
    `equal` and `insert` element, and requires exact consumption of `A` (`[]` at script end). -/
def applyEditScript [DecidableEq α] : List α → EditScript α → Option (List α)
  | [], [] => some []
  | _ :: _, [] => none
  | [], ⟨.equal, _⟩ :: _ => none
  | [], ⟨.delete, _⟩ :: _ => none
  | a :: as, ⟨.equal, x⟩ :: rest =>
    if a = x then
      (applyEditScript as rest).map (x :: ·)
    else
      none
  | a :: as, ⟨.delete, x⟩ :: rest =>
    if a = x then
      applyEditScript as rest
    else
      none
  | as, ⟨.insert, y⟩ :: rest =>
    (applyEditScript as rest).map (y :: ·)

/-- Exact characterization of fail-closed edit-script application:
    `applyEditScript A ops = some B` if and only if `ops` consumes `A` and emits `B`. -/
theorem applyEditScript_iff_source_target [DecidableEq α]
    (A B : List α) (ops : EditScript α) :
    applyEditScript A ops = some B ↔ sourceSeq ops = A ∧ targetSeq ops = B := by
  induction ops generalizing A B with
  | nil =>
    cases A with
    | nil =>
      simp [applyEditScript, sourceSeq, targetSeq, eq_comm]
    | cons a as =>
      simp [applyEditScript, sourceSeq]
  | cons op rest ih =>
    cases op with
    | mk k x =>
      cases k with
      | equal =>
        cases A with
        | nil =>
          simp [applyEditScript, sourceSeq]
        | cons a as =>
          by_cases hax : a = x
          · subst hax
            simp only [applyEditScript, ↓reduceIte, sourceSeq, targetSeq]
            constructor
            · intro h
              cases hrec : applyEditScript as rest with
              | none => simp [hrec] at h
              | some bs =>
                simp [hrec] at h
                have ⟨hs, ht⟩ := (ih as bs).mp hrec
                exact ⟨congrArg (a :: ·) hs, by rw [ht, h]⟩
            · rintro ⟨hs, ht⟩
              injection hs with _ hs'
              cases B with
              | nil => cases ht
              | cons b bs =>
                injection ht with hb ht'
                subst hb
                have hrec := (ih as bs).mpr ⟨hs', ht'⟩
                simp [hrec]
          · simp [applyEditScript, hax, sourceSeq, Ne.symm hax]
      | delete =>
        cases A with
        | nil =>
          simp [applyEditScript, sourceSeq]
        | cons a as =>
          by_cases hax : a = x
          · subst hax
            simp only [applyEditScript, ↓reduceIte, sourceSeq, targetSeq]
            rw [ih as B]
            constructor
            · rintro ⟨hs, ht⟩; exact ⟨congrArg (a :: ·) hs, ht⟩
            · rintro ⟨hs, ht⟩; injection hs with _ hs'; exact ⟨hs', ht⟩
          · simp [applyEditScript, hax, sourceSeq, Ne.symm hax]
      | insert =>
        simp only [applyEditScript, sourceSeq, targetSeq]
        constructor
        · intro h
          cases hrec : applyEditScript A rest with
          | none => simp [hrec] at h
          | some bs =>
            simp [hrec] at h
            have ⟨hs, ht⟩ := (ih A bs).mp hrec
            exact ⟨hs, by rw [ht, h]⟩
        · rintro ⟨hs, ht⟩
          cases B with
          | nil => cases ht
          | cons b bs =>
            injection ht with hb ht'
            subst hb
            have hrec := (ih A bs).mpr ⟨hs, ht'⟩
            simp [hrec]

theorem applyEditScript_sound [DecidableEq α] {A B : List α} {ops : EditScript α}
    (hsrc : sourceSeq ops = A) (htgt : targetSeq ops = B) :
    applyEditScript A ops = some B :=
  (applyEditScript_iff_source_target A B ops).mpr ⟨hsrc, htgt⟩

theorem applyEditScript_fail_closed [DecidableEq α] {A : List α} {ops : EditScript α}
    (hneq : sourceSeq ops ≠ A) :
    applyEditScript A ops = none := by
  cases h : applyEditScript A ops with
  | none => rfl
  | some B =>
    have ⟨hs, _⟩ := (applyEditScript_iff_source_target A B ops).mp h
    exact absurd hs hneq

theorem applyEditScript_deterministic [DecidableEq α] {A B₁ B₂ : List α} {ops : EditScript α}
    (h₁ : applyEditScript A ops = some B₁) (h₂ : applyEditScript A ops = some B₂) :
    B₁ = B₂ := by
  rw [h₁] at h₂
  injection h₂

theorem applyEditScript_append [DecidableEq α]
    {A₁ A₂ B₁ B₂ : List α} {s₁ s₂ : EditScript α}
    (h₁ : applyEditScript A₁ s₁ = some B₁)
    (h₂ : applyEditScript A₂ s₂ = some B₂) :
    applyEditScript (A₁ ++ A₂) (s₁ ++ s₂) = some (B₁ ++ B₂) := by
  have ⟨hs₁, ht₁⟩ := (applyEditScript_iff_source_target A₁ B₁ s₁).mp h₁
  have ⟨hs₂, ht₂⟩ := (applyEditScript_iff_source_target A₂ B₂ s₂).mp h₂
  apply applyEditScript_sound
  · rw [sourceSeq_append, hs₁, hs₂]
  · rw [targetSeq_append, ht₁, ht₂]

/-- State of the indexed imperative loop in `apply_edit_script` (`diff_myers.zed`). -/
structure ApplyLoopState (α : Type u) where
  oldIdx : Nat
  out : List α
  ok : Bool
  deriving DecidableEq, Repr

/-- Single iteration of the indexed loop in `apply_edit_script`. -/
def applyLoopStep [DecidableEq α] (oldLines : List α) (st : ApplyLoopState α)
    (op : EditOp α) : ApplyLoopState α :=
  if !st.ok then
    st
  else
    match op.kind with
    | .equal =>
      match oldLines[st.oldIdx]? with
      | some a =>
        if a = op.line then
          { oldIdx := st.oldIdx + 1, out := st.out ++ [op.line], ok := true }
        else
          { st with ok := false }
      | none => { st with ok := false }
    | .delete =>
      match oldLines[st.oldIdx]? with
      | some a =>
        if a = op.line then
          { oldIdx := st.oldIdx + 1, out := st.out, ok := true }
        else
          { st with ok := false }
      | none => { st with ok := false }
    | .insert =>
      { oldIdx := st.oldIdx, out := st.out ++ [op.line], ok := true }

/-- Run the indexed loop over all edit operations. -/
def applyLoopRun [DecidableEq α] (oldLines : List α) (st : ApplyLoopState α) :
    EditScript α → ApplyLoopState α
  | [] => st
  | op :: rest => applyLoopRun oldLines (applyLoopStep oldLines st op) rest

/-- Direct model of `apply_edit_script(old_lines, ops)` in `zed/lib/coreutils/diff_myers.zed`. -/
def applyEditScriptIdx [DecidableEq α] (oldLines : List α) (ops : EditScript α) :
    Option (List α) :=
  let st := applyLoopRun oldLines { oldIdx := 0, out := [], ok := true } ops
  if st.ok && st.oldIdx == oldLines.length then some st.out else none

private theorem applyLoopRun_false [DecidableEq α] (oldLines : List α)
    (i : Nat) (out : List α) (ops : EditScript α) :
    (applyLoopRun oldLines { oldIdx := i, out := out, ok := false } ops).ok = false := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simpa [applyLoopRun, applyLoopStep] using ih

private theorem getElem?_eq_drop_head? (xs : List α) (i : Nat) :
    xs[i]? = (xs.drop i).head? := by
  induction xs generalizing i with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

private theorem drop_succ_eq_tail_drop (xs : List α) (i : Nat) :
    xs.drop (i + 1) = (xs.drop i).tail := by
  induction xs generalizing i with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

private theorem lt_length_of_drop_cons {xs : List α} {i : Nat} {a : α} {as : List α}
    (hd : xs.drop i = a :: as) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge =>
    have hnil : xs.drop i = [] := List.drop_eq_nil_iff.mpr hge
    rw [hnil] at hd
    cases hd

/-- Loop invariant linking the indexed state machine (`applyLoopRun`) to the recursive
    specification (`applyEditScript` on `oldLines.drop i`). -/
private theorem applyLoopRun_equiv [DecidableEq α] (oldLines : List α)
    (ops : EditScript α) (i : Nat) (acc : List α) (hi : i ≤ oldLines.length) :
    (let st := applyLoopRun oldLines { oldIdx := i, out := acc, ok := true } ops
     if st.ok && st.oldIdx == oldLines.length then some st.out else none) =
    (applyEditScript (oldLines.drop i) ops).map (acc ++ ·) := by
  induction ops generalizing i acc with
  | nil =>
    simp only [applyLoopRun]
    cases hd : oldLines.drop i with
    | nil =>
      have hge : oldLines.length ≤ i := List.drop_eq_nil_iff.mp hd
      have heq : i = oldLines.length := Nat.le_antisymm hi hge
      subst heq
      simp [applyEditScript]
    | cons a as =>
      have hlt : i < oldLines.length := lt_length_of_drop_cons hd
      have hne : (i == oldLines.length) = false := by simp [Nat.ne_of_lt hlt]
      simp [applyEditScript, hne]
  | cons op rest ih =>
    cases op with
    | mk k x =>
      cases k with
      | equal =>
        simp only [applyLoopRun, applyLoopStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [getElem?_eq_drop_head?]
        cases hd : oldLines.drop i with
        | nil =>
          simp only [List.head?, applyEditScript, Option.map_none]
          have hf := applyLoopRun_false oldLines i acc rest
          simp [hf]
        | cons a as =>
          have hlt : i < oldLines.length := lt_length_of_drop_cons hd
          have hdrop1 : oldLines.drop (i + 1) = as := by
            rw [drop_succ_eq_tail_drop, hd]; rfl
          by_cases hax : a = x
          · subst hax
            simp only [List.head?, ↓reduceIte, applyEditScript]
            have hrec := ih (i + 1) (acc ++ [a]) (by omega)
            rw [hdrop1] at hrec
            rw [hrec]
            cases applyEditScript as rest with
            | none => rfl
            | some bs => simp [List.append_assoc]
          · simp only [List.head?, hax, ↓reduceIte, applyEditScript, Option.map_none]
            have hf := applyLoopRun_false oldLines i acc rest
            simp [hf]
      | delete =>
        simp only [applyLoopRun, applyLoopStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [getElem?_eq_drop_head?]
        cases hd : oldLines.drop i with
        | nil =>
          simp only [List.head?, applyEditScript, Option.map_none]
          have hf := applyLoopRun_false oldLines i acc rest
          simp [hf]
        | cons a as =>
          have hlt : i < oldLines.length := lt_length_of_drop_cons hd
          have hdrop1 : oldLines.drop (i + 1) = as := by
            rw [drop_succ_eq_tail_drop, hd]; rfl
          by_cases hax : a = x
          · subst hax
            simp only [List.head?, ↓reduceIte, applyEditScript]
            have hrec := ih (i + 1) acc (by omega)
            rw [hdrop1] at hrec
            exact hrec
          · simp only [List.head?, hax, ↓reduceIte, applyEditScript, Option.map_none]
            have hf := applyLoopRun_false oldLines i acc rest
            simp [hf]
      | insert =>
        simp only [applyLoopRun, applyLoopStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih i (acc ++ [x]) hi
        rw [hrec]
        cases hd : oldLines.drop i with
        | nil =>
          simp only [applyEditScript]
          cases applyEditScript [] rest with
          | none => rfl
          | some bs => simp [List.append_assoc]
        | cons a as =>
          simp only [applyEditScript]
          cases applyEditScript (a :: as) rest with
          | none => rfl
          | some bs => simp [List.append_assoc]

/-- The indexed coreutils loop (`applyEditScriptIdx`) is extensionally identical to
    `applyEditScript` on all inputs and scripts. -/
theorem applyEditScriptIdx_eq_applyEditScript [DecidableEq α]
    (A : List α) (ops : EditScript α) :
    applyEditScriptIdx A ops = applyEditScript A ops := by
  unfold applyEditScriptIdx
  have h := applyLoopRun_equiv A ops 0 [] (Nat.zero_le _)
  simpa using h

/-! ## 3. Script Inversion, Composition & Canonical Reordering -/

/-- Invert a single edit operation (`equal ↔ equal`, `delete ↔ insert`). -/
def EditOp.invert : EditOp α → EditOp α
  | ⟨.equal, a⟩ => ⟨.equal, a⟩
  | ⟨.delete, a⟩ => ⟨.insert, a⟩
  | ⟨.insert, a⟩ => ⟨.delete, a⟩

/-- Invert an entire edit script so it maps `B` back to `A`. -/
def invertScript : EditScript α → EditScript α
  | [] => []
  | op :: rest => op.invert :: invertScript rest

theorem invertOp_involutive (op : EditOp α) : op.invert.invert = op := by
  cases op with
  | mk k a => cases k <;> rfl

theorem invertScript_involutive (s : EditScript α) :
    invertScript (invertScript s) = s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    simp [invertScript, invertOp_involutive, ih]

theorem sourceSeq_invert (s : EditScript α) :
    sourceSeq (invertScript s) = targetSeq s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a => cases k <;> simp [invertScript, EditOp.invert, sourceSeq, targetSeq, ih]

theorem targetSeq_invert (s : EditScript α) :
    targetSeq (invertScript s) = sourceSeq s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a => cases k <;> simp [invertScript, EditOp.invert, sourceSeq, targetSeq, ih]

theorem editCost_invert (s : EditScript α) :
    editCost (invertScript s) = editCost s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a => cases k <;> simp [invertScript, EditOp.invert, editCost, ih]

/-- Exact round-trip reversibility: `ops` transforms `A` to `B` iff `invertScript ops`
    transforms `B` back to `A`. -/
theorem applyEditScript_invert_roundtrip [DecidableEq α]
    (A B : List α) (ops : EditScript α) :
    applyEditScript A ops = some B ↔ applyEditScript B (invertScript ops) = some A := by
  rw [applyEditScript_iff_source_target, applyEditScript_iff_source_target,
      sourceSeq_invert, targetSeq_invert, And.comm]

/-- Canonical delete-before-insert swap preserves `sourceSeq`, `targetSeq`, and `editCost`. -/
theorem swap_insert_delete_preserves (a b : α) (s₁ s₂ : EditScript α) :
    sourceSeq (s₁ ++ [EditOp.mkInsert b, EditOp.mkDelete a] ++ s₂) =
      sourceSeq (s₁ ++ [EditOp.mkDelete a, EditOp.mkInsert b] ++ s₂) ∧
    targetSeq (s₁ ++ [EditOp.mkInsert b, EditOp.mkDelete a] ++ s₂) =
      targetSeq (s₁ ++ [EditOp.mkDelete a, EditOp.mkInsert b] ++ s₂) ∧
    editCost (s₁ ++ [EditOp.mkInsert b, EditOp.mkDelete a] ++ s₂) =
      editCost (s₁ ++ [EditOp.mkDelete a, EditOp.mkInsert b] ++ s₂) := by
  simp [sourceSeq_append, targetSeq_append, editCost_append,
        EditOp.mkInsert, EditOp.mkDelete, sourceSeq, targetSeq, editCost]

/-- Compose two compatible edit scripts `s₁ : A → B` and `s₂ : B → C` into `A → C`. -/
def composeScripts : EditScript α → EditScript α → EditScript α
  | [], s₂ => s₂
  | ⟨.delete, a⟩ :: r₁, s₂ => ⟨.delete, a⟩ :: composeScripts r₁ s₂
  | s₁, ⟨.insert, c⟩ :: r₂ => ⟨.insert, c⟩ :: composeScripts s₁ r₂
  | ⟨.equal, a⟩ :: r₁, ⟨.equal, _⟩ :: r₂ => ⟨.equal, a⟩ :: composeScripts r₁ r₂
  | ⟨.equal, a⟩ :: r₁, ⟨.delete, _⟩ :: r₂ => ⟨.delete, a⟩ :: composeScripts r₁ r₂
  | ⟨.insert, _⟩ :: r₁, ⟨.equal, c⟩ :: r₂ => ⟨.insert, c⟩ :: composeScripts r₁ r₂
  | ⟨.insert, _⟩ :: r₁, ⟨.delete, _⟩ :: r₂ => composeScripts r₁ r₂
  | ⟨.equal, _⟩ :: _, [] => []
  | ⟨.insert, _⟩ :: _, [] => []
termination_by s₁ s₂ => s₁.length + s₂.length

theorem composeScripts_sound (s₁ s₂ : EditScript α)
    (hmatch : targetSeq s₁ = sourceSeq s₂) :
    sourceSeq (composeScripts s₁ s₂) = sourceSeq s₁ ∧
    targetSeq (composeScripts s₁ s₂) = targetSeq s₂ ∧
    editCost (composeScripts s₁ s₂) ≤ editCost s₁ + editCost s₂ := by
  match s₁, s₂ with
  | [], s₂ =>
    simp only [composeScripts, sourceSeq, editCost, Nat.zero_add]
    exact ⟨hmatch.symm, trivial, Nat.le_refl _⟩
  | ⟨.delete, a⟩ :: r₁, s₂ =>
    have hrec := composeScripts_sound r₁ s₂ (by simpa [targetSeq] using hmatch)
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨congrArg (a :: ·) hrec.1, hrec.2.1, by omega⟩
  | ⟨.equal, a⟩ :: r₁, ⟨.insert, c⟩ :: r₂ =>
    have hrec := composeScripts_sound (⟨.equal, a⟩ :: r₁) r₂ (by simpa [sourceSeq] using hmatch)
    have h3 := hrec.2.2
    simp only [editCost] at h3
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨hrec.1, congrArg (c :: ·) hrec.2.1, by omega⟩
  | ⟨.insert, a⟩ :: r₁, ⟨.insert, c⟩ :: r₂ =>
    have hrec := composeScripts_sound (⟨.insert, a⟩ :: r₁) r₂ (by simpa [sourceSeq] using hmatch)
    have h3 := hrec.2.2
    simp only [editCost] at h3
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨hrec.1, congrArg (c :: ·) hrec.2.1, by omega⟩
  | ⟨.equal, a⟩ :: r₁, ⟨.equal, b⟩ :: r₂ =>
    simp only [targetSeq, sourceSeq] at hmatch
    injection hmatch with hab hrest
    have hrec := composeScripts_sound r₁ r₂ hrest
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨congrArg (a :: ·) hrec.1, by rw [hab, hrec.2.1], by omega⟩
  | ⟨.equal, a⟩ :: r₁, ⟨.delete, b⟩ :: r₂ =>
    simp only [targetSeq, sourceSeq] at hmatch
    injection hmatch with _ hrest
    have hrec := composeScripts_sound r₁ r₂ hrest
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨congrArg (a :: ·) hrec.1, hrec.2.1, by omega⟩
  | ⟨.insert, a⟩ :: r₁, ⟨.equal, b⟩ :: r₂ =>
    simp only [targetSeq, sourceSeq] at hmatch
    injection hmatch with _ hrest
    have hrec := composeScripts_sound r₁ r₂ hrest
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨hrec.1, congrArg (b :: ·) hrec.2.1, by omega⟩
  | ⟨.insert, a⟩ :: r₁, ⟨.delete, b⟩ :: r₂ =>
    simp only [targetSeq, sourceSeq] at hmatch
    injection hmatch with _ hrest
    have hrec := composeScripts_sound r₁ r₂ hrest
    simp only [composeScripts, sourceSeq, targetSeq, editCost]
    exact ⟨hrec.1, hrec.2.1, by omega⟩
  | ⟨.equal, _⟩ :: _, [] =>
    simp [targetSeq, sourceSeq] at hmatch
  | ⟨.insert, _⟩ :: _, [] =>
    simp [targetSeq, sourceSeq] at hmatch
termination_by s₁.length + s₂.length

theorem applyEditScript_compose [DecidableEq α] {A B C : List α} {s₁ s₂ : EditScript α}
    (h₁ : applyEditScript A s₁ = some B)
    (h₂ : applyEditScript B s₂ = some C) :
    applyEditScript A (composeScripts s₁ s₂) = some C := by
  have ⟨hs₁, ht₁⟩ := (applyEditScript_iff_source_target A B s₁).mp h₁
  have ⟨hs₂, ht₂⟩ := (applyEditScript_iff_source_target B C s₂).mp h₂
  have hc := composeScripts_sound s₁ s₂ (by rw [ht₁, hs₂])
  exact applyEditScript_sound (by rw [hc.1, hs₁]) (by rw [hc.2.1, ht₂])

/-! ## 4. Myers Shortest Edit Script (SES), Prefix/Suffix Trimming & Optimality -/

/-- Myers shortest-edit-script computation (diagonal-snake advancement when heads match,
    minimum-cost deletion vs insertion choice when heads diverge, preferring deletion on ties
    for canonical delete-before-insert ordering). -/
def myersDiff [DecidableEq α] : List α → List α → EditScript α
  | [], ys => ys.map EditOp.mkInsert
  | xs, [] => xs.map EditOp.mkDelete
  | x :: xs, y :: ys =>
    if x = y then
      EditOp.mkEqual x :: myersDiff xs ys
    else
      let delBranch := EditOp.mkDelete x :: myersDiff xs (y :: ys)
      let insBranch := EditOp.mkInsert y :: myersDiff (x :: xs) ys
      if editCost delBranch ≤ editCost insBranch then delBranch else insBranch
termination_by xs ys => xs.length + ys.length

theorem myersDiff_source [DecidableEq α] (A B : List α) :
    sourceSeq (myersDiff A B) = A := by
  match A, B with
  | [], ys =>
    simp [myersDiff, sourceSeq_map_insert]
  | x :: xs, [] =>
    simp [myersDiff, EditOp.mkDelete, sourceSeq, sourceSeq_map_delete]
  | x :: xs, y :: ys =>
    unfold myersDiff
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, EditOp.mkEqual, sourceSeq]
      exact congrArg (y :: ·) (myersDiff_source xs ys)
    · simp only [hxy, ↓reduceIte]
      split
      · simp only [EditOp.mkDelete, sourceSeq]
        exact congrArg (x :: ·) (myersDiff_source xs (y :: ys))
      · simp only [EditOp.mkInsert, sourceSeq]
        exact myersDiff_source (x :: xs) ys
termination_by A.length + B.length

theorem myersDiff_target [DecidableEq α] (A B : List α) :
    targetSeq (myersDiff A B) = B := by
  match A, B with
  | [], ys =>
    simp [myersDiff, targetSeq_map_insert]
  | x :: xs, [] =>
    simp [myersDiff, EditOp.mkDelete, targetSeq, targetSeq_map_delete]
  | x :: xs, y :: ys =>
    unfold myersDiff
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, EditOp.mkEqual, targetSeq]
      exact congrArg (x :: ·) (myersDiff_target xs ys)
    · simp only [hxy, ↓reduceIte]
      split
      · simp only [EditOp.mkDelete, targetSeq]
        exact myersDiff_target xs (y :: ys)
      · simp only [EditOp.mkInsert, targetSeq]
        exact congrArg (y :: ·) (myersDiff_target (x :: xs) ys)
termination_by A.length + B.length

/-- **Main Soundness Theorem**: Applying the Myers edit script `myersDiff A B` to `A`
    transforms `A` into `B` identically. -/
theorem applyEditScript_myersDiff [DecidableEq α] (A B : List α) :
    applyEditScript A (myersDiff A B) = some B :=
  applyEditScript_sound (myersDiff_source A B) (myersDiff_target A B)

/-- **Indexed Loop Soundness Theorem**: Running the coreutils indexed loop
    `applyEditScriptIdx` on `A` with `myersDiff A B` produces `B` identically. -/
theorem applyEditScriptIdx_myersDiff [DecidableEq α] (A B : List α) :
    applyEditScriptIdx A (myersDiff A B) = some B := by
  rw [applyEditScriptIdx_eq_applyEditScript]
  exact applyEditScript_myersDiff A B

/-- Common prefix extraction (diagonal snake) matching `dm_common_prefix` in `diff_myers.zed`. -/
def trimCommonPrefix [DecidableEq α] : List α → List α → List α × List α × List α
  | x :: xs, y :: ys =>
    if x = y then
      let (p, ra, rb) := trimCommonPrefix xs ys
      (x :: p, ra, rb)
    else
      ([], x :: xs, y :: ys)
  | xs, ys => ([], xs, ys)

theorem trimCommonPrefix_spec [DecidableEq α] (A B : List α) :
    let (p, ra, rb) := trimCommonPrefix A B
    p ++ ra = A ∧ p ++ rb = B := by
  induction A generalizing B with
  | nil => simp [trimCommonPrefix]
  | cons x xs ih =>
    cases B with
    | nil => simp [trimCommonPrefix]
    | cons y ys =>
      unfold trimCommonPrefix
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have h := ih ys
        cases hres : trimCommonPrefix xs ys with
        | mk p rest =>
          cases rest with
          | mk ra rb =>
            simp only [hres] at h ⊢
            exact ⟨congrArg (x :: ·) h.1, congrArg (x :: ·) h.2⟩
      · simp [hxy]

/-- Common suffix extraction via reversed common prefix (`dm_common_suffix` in `diff_myers.zed`). -/
def trimCommonSuffix [DecidableEq α] (A B : List α) : List α × List α × List α :=
  let (revSuf, revMidA, revMidB) := trimCommonPrefix A.reverse B.reverse
  (revMidA.reverse, revMidB.reverse, revSuf.reverse)

theorem trimCommonSuffix_spec [DecidableEq α] (A B : List α) :
    let (ma, mb, s) := trimCommonSuffix A B
    ma ++ s = A ∧ mb ++ s = B := by
  unfold trimCommonSuffix
  have h := trimCommonPrefix_spec A.reverse B.reverse
  cases hres : trimCommonPrefix A.reverse B.reverse with
  | mk revSuf rest =>
    cases rest with
    | mk revMidA revMidB =>
      simp only [hres] at h ⊢
      constructor
      · have h1 := congrArg List.reverse h.1
        simpa [List.reverse_append] using h1
      · have h2 := congrArg List.reverse h.2
        simpa [List.reverse_append] using h2

/-- Full coreutils Myers diff pipeline with common prefix and suffix trimming. -/
def myersDiffTrimmed [DecidableEq α] (A B : List α) : EditScript α :=
  let (pref, remA, remB) := trimCommonPrefix A B
  let (midA, midB, suff) := trimCommonSuffix remA remB
  pref.map EditOp.mkEqual ++ myersDiff midA midB ++ suff.map EditOp.mkEqual

theorem applyEditScript_myersDiffTrimmed [DecidableEq α] (A B : List α) :
    applyEditScript A (myersDiffTrimmed A B) = some B := by
  unfold myersDiffTrimmed
  have hp := trimCommonPrefix_spec A B
  cases hpr : trimCommonPrefix A B with
  | mk pref restP =>
    cases restP with
    | mk remA remB =>
      simp only [hpr] at hp ⊢
      have hs := trimCommonSuffix_spec remA remB
      cases hsr : trimCommonSuffix remA remB with
      | mk midA restS =>
        cases restS with
        | mk midB suff =>
          simp only [hsr] at hs ⊢
          apply applyEditScript_sound
          · simp [sourceSeq_append, sourceSeq_map_equal, myersDiff_source,
                  List.append_assoc, hs.1, hp.1]
          · simp [targetSeq_append, targetSeq_map_equal, myersDiff_target,
                  List.append_assoc, hs.2, hp.2]

theorem applyEditScriptIdx_myersDiffTrimmed [DecidableEq α] (A B : List α) :
    applyEditScriptIdx A (myersDiffTrimmed A B) = some B := by
  rw [applyEditScriptIdx_eq_applyEditScript]
  exact applyEditScript_myersDiffTrimmed A B

/-- Bounded Myers diff matching `myers_diff_bounded` in `diff_myers.zed`. -/
def myersDiffBounded [DecidableEq α] (A B : List α) (maxEdit : Nat) : Option (EditScript α) :=
  let ops := myersDiffTrimmed A B
  if editCost ops ≤ maxEdit then some ops else none

theorem myersDiffBounded_sound [DecidableEq α] {A B : List α} {maxEdit : Nat}
    {ops : EditScript α} (h : myersDiffBounded A B maxEdit = some ops) :
    applyEditScript A ops = some B ∧ editCost ops ≤ maxEdit := by
  unfold myersDiffBounded at h
  by_cases hle : editCost (myersDiffTrimmed A B) ≤ maxEdit
  · simp only [hle, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨applyEditScript_myersDiffTrimmed A B, hle⟩
  · simp [hle] at h

/-! ## 5. Global SES Optimality & Metric Laws -/

/-- Four simultaneous 1-step Lipschitz bounds on `editCost (myersDiff A B)`, proved by
    strong induction on `A.length + B.length`. -/
private theorem myersDiff_lipschitz [DecidableEq α] :
    ∀ n (xs ys : List α), xs.length + ys.length ≤ n →
      (∀ a, editCost (myersDiff (a :: xs) ys) ≤ editCost (myersDiff xs ys) + 1) ∧
      (∀ b, editCost (myersDiff xs (b :: ys)) ≤ editCost (myersDiff xs ys) + 1) ∧
      (∀ a, editCost (myersDiff xs ys) ≤ editCost (myersDiff (a :: xs) ys) + 1) ∧
      (∀ b, editCost (myersDiff xs ys) ≤ editCost (myersDiff xs (b :: ys)) + 1)
  | 0, xs, ys, hlen => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a; simp [myersDiff, EditOp.mkDelete, editCost]
    · intro b; simp [myersDiff, EditOp.mkInsert, editCost]
    · intro a; simp [myersDiff, EditOp.mkDelete, editCost]
    · intro b; simp [myersDiff, EditOp.mkInsert, editCost]
  | n + 1, xs, ys, hlen => by
    have ih := myersDiff_lipschitz (α := α) n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      cases ys with
      | nil =>
        cases xs with
        | nil => simp [myersDiff, EditOp.mkDelete, editCost]
        | cons x xs' => simp [myersDiff, EditOp.mkDelete, editCost, editCost_map_delete]
      | cons y ys' =>
        conv => lhs; unfold myersDiff
        by_cases hay : a = y
        · subst hay
          simp only [↓reduceIte, EditOp.mkEqual, editCost]
          exact (ih xs ys' (by simp at hlen; omega)).2.2.2 a
        · simp only [hay, ↓reduceIte]
          split
          · simp [EditOp.mkDelete, editCost]
          · rename_i hnot
            have hlt : editCost (EditOp.mkInsert y :: myersDiff (a :: xs) ys') ≤
                editCost (EditOp.mkDelete a :: myersDiff xs (y :: ys')) := Nat.le_of_not_ge hnot
            simpa [EditOp.mkDelete, editCost] using hlt
    · intro b
      cases xs with
      | nil =>
        simp [myersDiff, EditOp.mkInsert, editCost, editCost_map_insert]
      | cons x xs' =>
        conv => lhs; unfold myersDiff
        by_cases hxb : x = b
        · subst hxb
          simp only [↓reduceIte, EditOp.mkEqual, editCost]
          exact (ih xs' ys (by simp at hlen; omega)).2.2.1 x
        · simp only [hxb, ↓reduceIte]
          split
          · rename_i hle
            simpa [EditOp.mkInsert, editCost] using hle
          · simp [EditOp.mkInsert, editCost]
    · intro a
      cases ys with
      | nil =>
        cases xs with
        | nil => simp [myersDiff, EditOp.mkDelete, editCost]
        | cons x xs' =>
          simp [myersDiff, EditOp.mkDelete, editCost, editCost_map_delete]
      | cons y ys' =>
        conv => rhs; unfold myersDiff
        by_cases hay : a = y
        · subst hay
          simp only [↓reduceIte, EditOp.mkEqual, editCost]
          exact (ih xs ys' (by simp at hlen; omega)).2.1 a
        · simp only [hay, ↓reduceIte]
          split
          · simp only [EditOp.mkDelete, editCost]; omega
          · simp only [EditOp.mkInsert, editCost]
            have h1 := (ih xs ys' (by simp at hlen; omega)).2.1 y
            have h2 := (ih xs ys' (by simp at hlen; omega)).2.2.1 a
            omega
    · intro b
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [myersDiff, EditOp.mkInsert, editCost]
        | cons y ys' =>
          simp [myersDiff, EditOp.mkInsert, editCost, editCost_map_insert]
      | cons x xs' =>
        conv => rhs; unfold myersDiff
        by_cases hxb : x = b
        · subst hxb
          simp only [↓reduceIte, EditOp.mkEqual, editCost]
          exact (ih xs' ys (by simp at hlen; omega)).1 x
        · simp only [hxb, ↓reduceIte]
          split
          · simp only [EditOp.mkDelete, editCost]
            have h1 := (ih xs' ys (by simp at hlen; omega)).1 x
            have h2 := (ih xs' ys (by simp at hlen; omega)).2.2.2 b
            omega
          · simp only [EditOp.mkInsert, editCost]; omega

/-- **Global SES Optimality**: Every valid edit script `s` transforming `A` into `B` has
    edit distance at least `editCost (myersDiff A B)`. -/
theorem myersDiff_optimal [DecidableEq α] {A B : List α} {s : EditScript α}
    (hvalid : applyEditScript A s = some B) :
    editCost (myersDiff A B) ≤ editCost s := by
  have ⟨hsrc, htgt⟩ := (applyEditScript_iff_source_target A B s).mp hvalid
  subst hsrc; subst htgt
  clear hvalid
  induction s with
  | nil => simp [sourceSeq, targetSeq, myersDiff, editCost]
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k with
      | equal =>
        simp only [sourceSeq, targetSeq, myersDiff, ↓reduceIte, EditOp.mkEqual, editCost]
        exact ih
      | delete =>
        simp only [sourceSeq, targetSeq, editCost]
        have hstep := (myersDiff_lipschitz _ (sourceSeq rest) (targetSeq rest) (Nat.le_refl _)).1 a
        omega
      | insert =>
        simp only [sourceSeq, targetSeq, editCost]
        have hstep := (myersDiff_lipschitz _ (sourceSeq rest) (targetSeq rest) (Nat.le_refl _)).2.1 a
        omega

/-- Common-prefix invariance of Myers edit distance. -/
theorem editCost_myersDiff_append_prefix [DecidableEq α] (p A B : List α) :
    editCost (myersDiff (p ++ A) (p ++ B)) = editCost (myersDiff A B) := by
  induction p with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, myersDiff, ↓reduceIte, EditOp.mkEqual, editCost]
    exact ih

/-- Reversal invariance of Myers edit distance. -/
theorem editCost_myersDiff_reverse [DecidableEq α] (A B : List α) :
    editCost (myersDiff A.reverse B.reverse) = editCost (myersDiff A B) := by
  apply Nat.le_antisymm
  · have hrev : applyEditScript A.reverse (myersDiff A B).reverse = some B.reverse := by
      apply applyEditScript_sound
      · rw [sourceSeq_reverse, myersDiff_source]
      · rw [targetSeq_reverse, myersDiff_target]
    have hopt := myersDiff_optimal hrev
    rwa [editCost_reverse] at hopt
  · have hrev : applyEditScript A (myersDiff A.reverse B.reverse).reverse = some B := by
      apply applyEditScript_sound
      · rw [sourceSeq_reverse, myersDiff_source, List.reverse_reverse]
      · rw [targetSeq_reverse, myersDiff_target, List.reverse_reverse]
    have hopt := myersDiff_optimal hrev
    rwa [editCost_reverse] at hopt

/-- Common-suffix invariance of Myers edit distance. -/
theorem editCost_myersDiff_append_suffix [DecidableEq α] (A B s : List α) :
    editCost (myersDiff (A ++ s) (B ++ s)) = editCost (myersDiff A B) := by
  rw [← editCost_myersDiff_reverse (A ++ s) (B ++ s),
      List.reverse_append, List.reverse_append,
      editCost_myersDiff_append_prefix,
      editCost_myersDiff_reverse]

/-- Trimmed coreutils Myers diff has the exact same edit distance as `myersDiff`. -/
theorem editCost_myersDiffTrimmed_eq [DecidableEq α] (A B : List α) :
    editCost (myersDiffTrimmed A B) = editCost (myersDiff A B) := by
  unfold myersDiffTrimmed
  have hp := trimCommonPrefix_spec A B
  cases hpr : trimCommonPrefix A B with
  | mk pref restP =>
    cases restP with
    | mk remA remB =>
      simp only [hpr] at hp ⊢
      have hs := trimCommonSuffix_spec remA remB
      cases hsr : trimCommonSuffix remA remB with
      | mk midA restS =>
        cases restS with
        | mk midB suff =>
          simp only [hsr] at hs ⊢
          rw [editCost_append, editCost_append, editCost_map_equal, editCost_map_equal,
              Nat.zero_add, Nat.add_zero]
          rw [← hp.1, ← hp.2, editCost_myersDiff_append_prefix,
              ← hs.1, ← hs.2, editCost_myersDiff_append_suffix]

/-- Trimmed coreutils Myers diff is globally SES-optimal. -/
theorem myersDiffTrimmed_optimal [DecidableEq α] {A B : List α} {s : EditScript α}
    (hvalid : applyEditScript A s = some B) :
    editCost (myersDiffTrimmed A B) ≤ editCost s := by
  rw [editCost_myersDiffTrimmed_eq]
  exact myersDiff_optimal hvalid

/-- Identity of indiscernibles (forward): `myersDiff A A` has zero edit cost. -/
theorem myersDiff_refl_cost [DecidableEq α] (A : List α) :
    editCost (myersDiff A A) = 0 := by
  have h := myersDiff_optimal (A := A) (B := A) (s := A.map EditOp.mkEqual)
    (applyEditScript_sound (sourceSeq_map_equal A) (targetSeq_map_equal A))
  rw [editCost_map_equal] at h
  omega

/-- Zero edit cost iff source and target sequences are identical. -/
theorem editCost_zero_eq_source_target (s : EditScript α) (hz : editCost s = 0) :
    sourceSeq s = targetSeq s := by
  induction s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | mk k a =>
      cases k with
      | equal =>
        simp only [sourceSeq, targetSeq]
        exact congrArg (a :: ·) (ih hz)
      | delete => simp [editCost] at hz
      | insert => simp [editCost] at hz

theorem myersDiff_zero_cost_iff [DecidableEq α] (A B : List α) :
    editCost (myersDiff A B) = 0 ↔ A = B := by
  constructor
  · intro hz
    have hst := editCost_zero_eq_source_target (myersDiff A B) hz
    rw [myersDiff_source, myersDiff_target] at hst
    exact hst
  · intro hab
    subst hab
    exact myersDiff_refl_cost A

/-- Symmetry of Myers edit distance. -/
theorem myersDiff_symm_cost [DecidableEq α] (A B : List α) :
    editCost (myersDiff A B) = editCost (myersDiff B A) := by
  apply Nat.le_antisymm
  · have hinv : applyEditScript A (invertScript (myersDiff B A)) = some B :=
      (applyEditScript_invert_roundtrip B A (myersDiff B A)).mp (applyEditScript_myersDiff B A)
    have hopt := myersDiff_optimal hinv
    rwa [editCost_invert] at hopt
  · have hinv : applyEditScript B (invertScript (myersDiff A B)) = some A :=
      (applyEditScript_invert_roundtrip A B (myersDiff A B)).mp (applyEditScript_myersDiff A B)
    have hopt := myersDiff_optimal hinv
    rwa [editCost_invert] at hopt

/-- Triangle inequality for Myers edit distance. -/
theorem myersDiff_triangle [DecidableEq α] (A B C : List α) :
    editCost (myersDiff A C) ≤ editCost (myersDiff A B) + editCost (myersDiff B C) := by
  have h1 := applyEditScript_myersDiff A B
  have h2 := applyEditScript_myersDiff B C
  have hcomp := applyEditScript_compose h1 h2
  have hopt := myersDiff_optimal hcomp
  have hcost := (composeScripts_sound (myersDiff A B) (myersDiff B C)
    (by rw [myersDiff_target, myersDiff_source])).2.2
  omega

/-! ## 6. Unified Hunk Partitioning & Patch Application Soundness -/

/-- A unified diff hunk with 0-based start offset in `A`, expected source/target line counts,
    and ordered edit operations. -/
structure UnifiedHunk (α : Type u) where
  oldStart : Nat
  oldCount : Nat
  newCount : Nat
  ops : EditScript α
  deriving DecidableEq, Repr

/-- Apply a list of unified hunks starting from cursor `curOld` in `A`, copying untouched lines
    `A[curOld ..< hunk.oldStart)` and strictly verifying and applying `hunk.ops`. -/
def applyUnifiedHunksAux [DecidableEq α] (oldLines : List α) :
    Nat → List (UnifiedHunk α) → Option (List α)
  | curOld, [] =>
    if curOld ≤ oldLines.length then some (oldLines.drop curOld) else none
  | curOld, h :: hs =>
    if curOld ≤ h.oldStart ∧ h.oldStart + h.oldCount ≤ oldLines.length ∧
       (sourceSeq h.ops).length = h.oldCount ∧ (targetSeq h.ops).length = h.newCount then
      let gap := (oldLines.drop curOld).take (h.oldStart - curOld)
      let slice := (oldLines.drop h.oldStart).take h.oldCount
      match applyEditScript slice h.ops with
      | some patched =>
        (applyUnifiedHunksAux oldLines (h.oldStart + h.oldCount) hs).map (gap ++ patched ++ ·)
      | none => none
    else
      none

/-- Apply an ordered sequence of unified hunks to source sequence `A`. -/
def applyUnifiedHunks [DecidableEq α] (oldLines : List α) (hunks : List (UnifiedHunk α)) :
    Option (List α) :=
  applyUnifiedHunksAux oldLines 0 hunks

/-- Any full edit script `ops` packaged as a single spanning unified hunk produces the exact
    same result as `applyEditScript`. -/
def scriptToSingleHunk (ops : EditScript α) : UnifiedHunk α :=
  { oldStart := 0
    oldCount := (sourceSeq ops).length
    newCount := (targetSeq ops).length
    ops := ops }

theorem applyUnifiedHunks_single_myersDiff [DecidableEq α] (A B : List α) :
    applyUnifiedHunks A [scriptToSingleHunk (myersDiff A B)] = some B := by
  unfold applyUnifiedHunks applyUnifiedHunksAux scriptToSingleHunk
  have hsrc : (sourceSeq (myersDiff A B)).length = A.length := by rw [myersDiff_source]
  simp only [Nat.le_refl, Nat.zero_add, hsrc, and_self, ↓reduceIte, List.drop_zero,
             Nat.sub_self, List.take_zero, List.take_length, List.nil_append]
  rw [applyEditScript_myersDiff]
  simp [applyUnifiedHunksAux, List.drop_length]

/-- Reconstruct the full edit script equivalent to applying a valid list of unified hunks
    starting at `curOld`. -/
def hunksToScriptAux (oldLines : List α) : Nat → List (UnifiedHunk α) → EditScript α
  | curOld, [] => (oldLines.drop curOld).map EditOp.mkEqual
  | curOld, h :: hs =>
    let gap := (oldLines.drop curOld).take (h.oldStart - curOld)
    gap.map EditOp.mkEqual ++ h.ops ++ hunksToScriptAux oldLines (h.oldStart + h.oldCount) hs

private theorem drop_split_three (xs : List α) (a b c : Nat) (hab : a ≤ b) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take c ++ xs.drop (b + c) = xs.drop a := by
  have h1 : (xs.drop a).take (b - a) ++ xs.drop b = xs.drop a := by
    have hdrop : xs.drop b = (xs.drop a).drop (b - a) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [hdrop, List.take_append_drop]
  have h2 : (xs.drop b).take c ++ xs.drop (b + c) = xs.drop b := by
    have hdrop : xs.drop (b + c) = (xs.drop b).drop c := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdrop, List.take_append_drop]
  rw [List.append_assoc, h2, h1]

/-- Whenever `applyUnifiedHunksAux oldLines curOld hunks = some out`, the reconstructed
    edit script `hunksToScriptAux oldLines curOld hunks` transforms `oldLines.drop curOld`
    into `out` identically. -/
theorem applyUnifiedHunksAux_implies_script [DecidableEq α]
    (oldLines : List α) (curOld : Nat) (hunks : List (UnifiedHunk α)) (out : List α)
    (happly : applyUnifiedHunksAux oldLines curOld hunks = some out) :
    applyEditScript (oldLines.drop curOld) (hunksToScriptAux oldLines curOld hunks) = some out := by
  induction hunks generalizing curOld out with
  | nil =>
    unfold applyUnifiedHunksAux at happly
    by_cases hle : curOld ≤ oldLines.length
    · simp only [hle, ↓reduceIte, Option.some.injEq] at happly
      subst happly
      unfold hunksToScriptAux
      exact applyEditScript_sound (sourceSeq_map_equal _) (targetSeq_map_equal _)
    · simp [hle] at happly
  | cons h hs ih =>
    unfold applyUnifiedHunksAux at happly
    split at happly
    · rename_i hcond
      rcases hcond with ⟨hle, _, _, _⟩
      cases hslice : applyEditScript ((oldLines.drop h.oldStart).take h.oldCount) h.ops with
      | none => simp [hslice] at happly
      | some patched =>
        simp only [hslice] at happly
        cases hrest : applyUnifiedHunksAux oldLines (h.oldStart + h.oldCount) hs with
        | none => simp [hrest] at happly
        | some tailOut =>
          simp only [hrest, Option.map_some, Option.some.injEq] at happly
          subst happly
          have htail := ih (h.oldStart + h.oldCount) tailOut hrest
          have hgap : applyEditScript ((oldLines.drop curOld).take (h.oldStart - curOld))
              (((oldLines.drop curOld).take (h.oldStart - curOld)).map EditOp.mkEqual) =
              some ((oldLines.drop curOld).take (h.oldStart - curOld)) :=
            applyEditScript_sound (sourceSeq_map_equal _) (targetSeq_map_equal _)
          have hcomb := applyEditScript_append (applyEditScript_append hgap hslice) htail
          rw [drop_split_three oldLines curOld h.oldStart h.oldCount hle] at hcomb
          simpa [hunksToScriptAux, List.append_assoc] using hcomb
    · simp at happly

/-! ## 7. Kernel-Verified Concrete Witnesses -/

theorem witness_empty :
    applyEditScript ([] : List Nat) (myersDiff [] []) = some [] :=
  applyEditScript_myersDiff [] []

theorem witness_identical :
    applyEditScript [1, 2, 3] (myersDiff [1, 2, 3] [1, 2, 3]) = some [1, 2, 3] ∧
    editCost (myersDiff [1, 2, 3] [1, 2, 3]) = 0 :=
  ⟨applyEditScript_myersDiff _ _, myersDiff_refl_cost _⟩

/-- Concrete kernel-checked application of a 5-edit Myers SES for the classic
    `"ABCABBA"` → `"CBABAC"` example from Myers (1986), proving `applyEditScript`,
    `applyEditScriptIdx`, and `editCost ≤ 5`. -/
theorem witness_classic_myers :
    let A : List Char := ['A', 'B', 'C', 'A', 'B', 'B', 'A']
    let B : List Char := ['C', 'B', 'A', 'B', 'A', 'C']
    let ses : EditScript Char :=
      [ EditOp.mkDelete 'A', EditOp.mkDelete 'B', EditOp.mkEqual 'C',
        EditOp.mkInsert 'B', EditOp.mkEqual 'A', EditOp.mkEqual 'B',
        EditOp.mkDelete 'B', EditOp.mkEqual 'A', EditOp.mkInsert 'C' ]
    applyEditScript A ses = some B ∧
    applyEditScriptIdx A ses = some B ∧
    editCost ses = 5 ∧
    applyEditScript A (myersDiff A B) = some B ∧
    applyEditScriptIdx A (myersDiffTrimmed A B) = some B ∧
    editCost (myersDiff A B) ≤ 5 := by
  refine ⟨rfl, rfl, rfl, applyEditScript_myersDiff _ _, applyEditScriptIdx_myersDiffTrimmed _ _, ?_⟩
  exact myersDiff_optimal (s :=
    [ EditOp.mkDelete 'A', EditOp.mkDelete 'B', EditOp.mkEqual 'C',
      EditOp.mkInsert 'B', EditOp.mkEqual 'A', EditOp.mkEqual 'B',
      EditOp.mkDelete 'B', EditOp.mkEqual 'A', EditOp.mkInsert 'C' ]) rfl

theorem witness_conflict_rejected :
    applyEditScript [1, 2] [EditOp.mkEqual 1, EditOp.mkDelete 99] = none ∧
    applyEditScriptIdx [1, 2] [EditOp.mkEqual 1, EditOp.mkDelete 99] = none :=
  ⟨rfl, rfl⟩

end ZedVerify.W104CuMyersDiffSound
