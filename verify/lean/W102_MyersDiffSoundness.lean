/-!
# Myers Diff & Shortest Edit Script (SES) Soundness
Task: `w102_27_lean_myers_diff_opt` — Standalone Lean 4 (`Init` only; zero trust, zero warnings).
Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W102_MyersDiffSoundness.lean`
Formalizes edit scripts (`keep` / `ins` / `del`) between lists `xs` and `ys`, strict checked and
total application (`applyScript` / `apply`), diagonal-snake Myers shortest-edit-script computation
(`diff`), exact roundtrip (`apply (diff xs ys) xs = ys`), empty-diff iff (`isEmptyDiff (diff xs ys)
↔ xs = ys`), global SES optimality (`(diff xs ys).editCost ≤ s.editCost`), and full metric laws
(identity of indiscernibles, symmetry, triangle inequality, common-prefix invariance).
-/

namespace ZedVerify.W102MyersDiffSoundness

/-! ## 1. Edit Operations, Scripts, Projections & Inversion -/
inductive EditOp (α : Type u) where
  | keep (a : α) | ins (a : α) | del (a : α)
  deriving DecidableEq, Repr
abbrev EditScript (α : Type u) := List (EditOp α)

namespace EditOp
def isEdit : EditOp α → Bool | .keep _ => false | .ins _ => true | .del _ => true
def invert : EditOp α → EditOp α | .keep a => .keep a | .ins a => .del a | .del a => .ins a
theorem invert_involutive (op : EditOp α) : op.invert.invert = op := by cases op <;> rfl
theorem isEdit_invert (op : EditOp α) : op.invert.isEdit = op.isEdit := by cases op <;> rfl
end EditOp

namespace EditScript

/-- Number of non-keep operations (`ins` and `del`), i.e., Myers edit distance `D`. -/
def editCost : EditScript α → Nat
  | [] => 0
  | .keep _ :: rest => editCost rest
  | .ins _ :: rest => editCost rest + 1
  | .del _ :: rest => editCost rest + 1

/-- Predicate stating that a script performs no insertions or deletions (empty diff). -/
def isEmptyDiff (s : EditScript α) : Prop := ∀ op ∈ s, op.isEdit = false

/-- Decidable boolean check for an empty diff. -/
def isEmptyDiffBool (s : EditScript α) : Bool := editCost s == 0

/-- Source list consumed by an edit script (`keep` and `del` elements). -/
def source : EditScript α → List α
  | [] => [] | .keep a :: r => a :: source r | .ins _ :: r => source r | .del a :: r => a :: source r

/-- Target list produced by an edit script (`keep` and `ins` elements). -/
def target : EditScript α → List α
  | [] => [] | .keep a :: r => a :: target r | .ins a :: r => a :: target r | .del _ :: r => target r

/-- Invert every operation in an edit script to map target back to source. -/
def invert : EditScript α → EditScript α
  | [] => [] | op :: rest => op.invert :: invert rest
theorem editCost_append (s₁ s₂ : EditScript α) : editCost (s₁ ++ s₂) = editCost s₁ + editCost s₂ := by
  induction s₁ with
  | nil => simp [editCost]
  | cons op rest ih => cases op <;> simp [editCost, ih, Nat.add_comm, Nat.add_left_comm]
theorem source_append (s₁ s₂ : EditScript α) : source (s₁ ++ s₂) = source s₁ ++ source s₂ := by
  induction s₁ with | nil => rfl | cons op rest ih => cases op <;> simp [source, ih]
theorem target_append (s₁ s₂ : EditScript α) : target (s₁ ++ s₂) = target s₁ ++ target s₂ := by
  induction s₁ with | nil => rfl | cons op rest ih => cases op <;> simp [target, ih]
theorem source_map_keep (xs : List α) : source (xs.map EditOp.keep) = xs := by
  induction xs with | nil => rfl | cons x rest ih => simp [source, ih]
theorem target_map_keep (xs : List α) : target (xs.map EditOp.keep) = xs := by
  induction xs with | nil => rfl | cons x rest ih => simp [target, ih]
theorem editCost_map_keep (xs : List α) : editCost (xs.map EditOp.keep) = 0 := by
  induction xs with | nil => rfl | cons x rest ih => simp [editCost, ih]
theorem editCost_invert (s : EditScript α) : editCost (invert s) = editCost s := by
  induction s with | nil => rfl | cons op rest ih => cases op <;> simp [invert, EditOp.invert, editCost, ih]
theorem source_invert (s : EditScript α) : source (invert s) = target s := by
  induction s with | nil => rfl | cons op rest ih => cases op <;> simp [invert, EditOp.invert, source, target, ih]
theorem target_invert (s : EditScript α) : target (invert s) = source s := by
  induction s with | nil => rfl | cons op rest ih => cases op <;> simp [invert, EditOp.invert, source, target, ih]
theorem invert_involutive (s : EditScript α) : invert (invert s) = s := by
  induction s with | nil => rfl | cons op rest ih => simp [invert, EditOp.invert_involutive, ih]
theorem isEmptyDiff_iff_editCost_eq_zero (s : EditScript α) : isEmptyDiff s ↔ editCost s = 0 := by
  induction s with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  | cons op rest ih =>
      cases op with
      | keep a =>
          refine ⟨fun h => by simpa [editCost] using ih.mp (fun o ho => h o (List.mem_cons_of_mem _ ho)),
                  fun h o ho => ?_⟩
          cases ho with
          | head => rfl
          | tail _ hmem => exact ih.mpr (by simpa [editCost] using h) o hmem
      | ins a =>
          exact ⟨fun h => by have := h (.ins a) List.mem_cons_self; simp [EditOp.isEdit] at this,
                 fun h => by simp [editCost] at h⟩
      | del a =>
          exact ⟨fun h => by have := h (.del a) List.mem_cons_self; simp [EditOp.isEdit] at this,
                 fun h => by simp [editCost] at h⟩
theorem isEmptyDiffBool_eq_true_iff (s : EditScript α) : isEmptyDiffBool s = true ↔ isEmptyDiff s := by
  simp [isEmptyDiffBool, isEmptyDiff_iff_editCost_eq_zero]
theorem editCost_eq_zero_implies_source_eq_target (s : EditScript α) :
    editCost s = 0 → source s = target s := by
  induction s with
  | nil => intro _; rfl
  | cons op rest ih =>
      cases op with
      | keep a => intro h; simp [source, target, ih (by simpa [editCost] using h)]
      | ins _ => intro h; simp [editCost] at h
      | del _ => intro h; simp [editCost] at h

end EditScript

/-! ## 2. Strict Checked Application (`applyScript`) & Total Application (`apply`) -/
def applyScript [DecidableEq α] : EditScript α → List α → Option (List α)
  | [], [] => some []
  | [], _ :: _ => none
  | .keep a :: rest, x :: xs => if x = a then (applyScript rest xs).map (a :: ·) else none
  | .keep _ :: _, [] => none
  | .ins a :: rest, xs => (applyScript rest xs).map (a :: ·)
  | .del a :: rest, x :: xs => if x = a then applyScript rest xs else none
  | .del _ :: _, [] => none
def apply [DecidableEq α] (s : EditScript α) (xs : List α) : List α :=
  match applyScript s xs with | some ys => ys | none => []
def ValidScript [DecidableEq α] (s : EditScript α) (xs ys : List α) : Prop :=
  applyScript s xs = some ys
theorem applyScript_eq_some_iff [DecidableEq α] (s : EditScript α) (xs ys : List α) :
    applyScript s xs = some ys ↔ EditScript.source s = xs ∧ EditScript.target s = ys := by
  induction s generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp [applyScript, EditScript.source, EditScript.target]
  | cons op rest ih =>
      cases op with
      | keep a =>
          cases xs with
          | nil => simp [applyScript, EditScript.source]
          | cons x xs' =>
              by_cases hxa : x = a
              · subst hxa
                cases ys with
                | nil => simp [applyScript, EditScript.target]
                | cons y ys' =>
                    simp only [applyScript, ↓reduceIte, Option.map_eq_some_iff,
                      EditScript.source, EditScript.target, List.cons.injEq]
                    exact ⟨fun ⟨zs, hzs, hc⟩ => let ⟨hs, ht⟩ := (ih xs' zs).mp hzs; ⟨⟨trivial, hs⟩, hc.1, hc.2 ▸ ht⟩,
                           fun ⟨⟨_, hs⟩, hya, ht⟩ => by subst hya; exact ⟨ys', (ih xs' ys').mpr ⟨hs, ht⟩, rfl, rfl⟩⟩
              · have hne : a ≠ x := fun h => hxa h.symm
                simp [applyScript, hxa, EditScript.source, hne]
      | ins a =>
          cases ys with
          | nil => simp [applyScript, EditScript.target]
          | cons y ys' =>
              simp only [applyScript, Option.map_eq_some_iff,
                EditScript.source, EditScript.target, List.cons.injEq]
              exact ⟨fun ⟨zs, hzs, hc⟩ => let ⟨hs, ht⟩ := (ih xs zs).mp hzs; ⟨hs, hc.1, hc.2 ▸ ht⟩,
                     fun ⟨hs, hya, ht⟩ => by subst hya; exact ⟨ys', (ih xs ys').mpr ⟨hs, ht⟩, rfl, rfl⟩⟩
      | del a =>
          cases xs with
          | nil => simp [applyScript, EditScript.source]
          | cons x xs' =>
              by_cases hxa : x = a
              · subst hxa; simp [applyScript, EditScript.source, EditScript.target, ih]
              · have hne : a ≠ x := fun h => hxa h.symm
                simp [applyScript, hxa, EditScript.source, hne]
theorem validScript_iff [DecidableEq α] (s : EditScript α) (xs ys : List α) :
    ValidScript s xs ys ↔ EditScript.source s = xs ∧ EditScript.target s = ys :=
  applyScript_eq_some_iff s xs ys
theorem apply_of_valid [DecidableEq α] {s : EditScript α} {xs ys : List α}
    (h : ValidScript s xs ys) : apply s xs = ys := by simp [apply, ValidScript] at h ⊢; rw [h]
theorem validScript_invert [DecidableEq α] {s : EditScript α} {xs ys : List α}
    (h : ValidScript s xs ys) : ValidScript (EditScript.invert s) ys xs := by
  rw [validScript_iff] at h ⊢
  exact ⟨by rw [EditScript.source_invert, h.2], by rw [EditScript.target_invert, h.1]⟩
theorem validScript_append [DecidableEq α] {s₁ s₂ : EditScript α} {xs₁ xs₂ ys₁ ys₂ : List α}
    (h₁ : ValidScript s₁ xs₁ ys₁) (h₂ : ValidScript s₂ xs₂ ys₂) :
    ValidScript (s₁ ++ s₂) (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  rw [validScript_iff] at h₁ h₂ ⊢
  exact ⟨by rw [EditScript.source_append, h₁.1, h₂.1], by rw [EditScript.target_append, h₁.2, h₂.2]⟩
theorem validScript_zero_cost_eq [DecidableEq α] {s : EditScript α} {xs ys : List α}
    (h : ValidScript s xs ys) (h0 : EditScript.editCost s = 0) : xs = ys := by
  rw [validScript_iff] at h; rw [← h.1, ← h.2]
  exact EditScript.editCost_eq_zero_implies_source_eq_target s h0

/-! ## 3. Myers Shortest Edit Script Algorithm (`diff`) & Soundness -/

/-- Myers-style shortest edit script with greedy diagonal snake on matching heads
    and minimum-cost branch selection between deletion and insertion on mismatches. -/
def diff [DecidableEq α] : List α → List α → EditScript α
  | [], [] => []
  | [], y :: ys => .ins y :: diff [] ys
  | x :: xs, [] => .del x :: diff xs []
  | x :: xs, y :: ys =>
      if x = y then .keep x :: diff xs ys
      else
        let delBranch : EditScript α := .del x :: diff xs (y :: ys)
        let insBranch : EditScript α := .ins y :: diff (x :: xs) ys
        if EditScript.editCost delBranch ≤ EditScript.editCost insBranch then delBranch else insBranch
termination_by xs ys => xs.length + ys.length
def editDist [DecidableEq α] (xs ys : List α) : Nat := EditScript.editCost (diff xs ys)
theorem diff_source_target [DecidableEq α] (xs ys : List α) :
    EditScript.source (diff xs ys) = xs ∧ EditScript.target (diff xs ys) = ys := by
  match xs, ys with
  | [], [] => simp [diff, EditScript.source, EditScript.target]
  | [], y :: ys =>
      have ih := diff_source_target [] ys
      simp [diff, EditScript.source, EditScript.target, ih.1, ih.2]
  | x :: xs, [] =>
      have ih := diff_source_target xs []
      simp [diff, EditScript.source, EditScript.target, ih.1, ih.2]
  | x :: xs, y :: ys =>
      unfold diff
      by_cases hxy : x = y
      · subst hxy; have ih := diff_source_target xs ys
        simp [EditScript.source, EditScript.target, ih.1, ih.2]
      · simp only [hxy, ↓reduceIte]
        have ihD := diff_source_target xs (y :: ys)
        have ihI := diff_source_target (x :: xs) ys
        split <;> simp [EditScript.source, EditScript.target, ihD.1, ihD.2, ihI.1, ihI.2]
termination_by xs.length + ys.length
theorem diff_source [DecidableEq α] (xs ys : List α) : EditScript.source (diff xs ys) = xs :=
  (diff_source_target xs ys).1
theorem diff_target [DecidableEq α] (xs ys : List α) : EditScript.target (diff xs ys) = ys :=
  (diff_source_target xs ys).2

/-- Strict checked roundtrip: `applyScript (diff xs ys) xs = some ys`. -/
theorem applyScript_diff [DecidableEq α] (xs ys : List α) : applyScript (diff xs ys) xs = some ys :=
  (applyScript_eq_some_iff (diff xs ys) xs ys).mpr (diff_source_target xs ys)
theorem validScript_diff [DecidableEq α] (xs ys : List α) : ValidScript (diff xs ys) xs ys :=
  applyScript_diff xs ys

/-- Exact roundtrip theorem: `apply (diff xs ys) xs = ys`. -/
theorem apply_diff [DecidableEq α] (xs ys : List α) : apply (diff xs ys) xs = ys :=
  apply_of_valid (validScript_diff xs ys)

/-- Reverse roundtrip theorem: applying the inverted diff to `ys` recovers `xs`. -/
theorem apply_diff_invert [DecidableEq α] (xs ys : List α) :
    apply (EditScript.invert (diff xs ys)) ys = xs :=
  apply_of_valid (validScript_invert (validScript_diff xs ys))
theorem diff_refl [DecidableEq α] (xs : List α) : diff xs xs = xs.map EditOp.keep := by
  induction xs with | nil => simp [diff] | cons x rest ih => simp [diff, ih]

/-- Empty diff (zero edit cost) holds iff `xs = ys`. -/
theorem diff_editCost_eq_zero_iff [DecidableEq α] (xs ys : List α) :
    EditScript.editCost (diff xs ys) = 0 ↔ xs = ys :=
  ⟨fun h0 => validScript_zero_cost_eq (validScript_diff xs ys) h0,
   fun heq => by subst heq; rw [diff_refl, EditScript.editCost_map_keep]⟩

/-- Empty diff (`isEmptyDiff`) holds iff `xs = ys`. -/
theorem diff_isEmptyDiff_iff [DecidableEq α] (xs ys : List α) :
    EditScript.isEmptyDiff (diff xs ys) ↔ xs = ys := by
  rw [EditScript.isEmptyDiff_iff_editCost_eq_zero]; exact diff_editCost_eq_zero_iff xs ys

/-- Decidable boolean empty-diff check holds iff `xs = ys`. -/
theorem diff_isEmptyDiffBool_iff [DecidableEq α] (xs ys : List α) :
    EditScript.isEmptyDiffBool (diff xs ys) = true ↔ xs = ys := by
  rw [EditScript.isEmptyDiffBool_eq_true_iff]; exact diff_isEmptyDiff_iff xs ys

/-! ## 4. Global Shortest-Edit-Script (SES) Optimality & Metric Laws -/
def dropTargetHead : EditScript α → EditScript α
  | [] => [] | .del a :: r => .del a :: dropTargetHead r | .ins _ :: r => r | .keep a :: r => .del a :: r
def dropSourceHead : EditScript α → EditScript α
  | [] => [] | .ins a :: r => .ins a :: dropSourceHead r | .del _ :: r => r | .keep a :: r => .ins a :: r
theorem dropTargetHead_spec (s : EditScript α) {y : α} {ys : List α}
    (htgt : EditScript.target s = y :: ys) :
    EditScript.source (dropTargetHead s) = EditScript.source s ∧
    EditScript.target (dropTargetHead s) = ys ∧
    EditScript.editCost (dropTargetHead s) ≤ EditScript.editCost s + 1 := by
  induction s with
  | nil => simp [EditScript.target] at htgt
  | cons op rest ih =>
      cases op with
      | del a =>
          simp only [EditScript.target] at htgt
          have ⟨hsrc, ht, hcost⟩ := ih htgt
          exact ⟨by simp [dropTargetHead, EditScript.source, hsrc],
                 by simp [dropTargetHead, EditScript.target, ht],
                 by simp [dropTargetHead, EditScript.editCost]; omega⟩
      | ins a =>
          simp only [EditScript.target, List.cons.injEq] at htgt
          exact ⟨by simp [dropTargetHead, EditScript.source], by simp [dropTargetHead, htgt.2],
                 by simp [dropTargetHead, EditScript.editCost]; omega⟩
      | keep a =>
          simp only [EditScript.target, List.cons.injEq] at htgt
          exact ⟨by simp [dropTargetHead, EditScript.source],
                 by simp [dropTargetHead, EditScript.target, htgt.2],
                 by simp [dropTargetHead, EditScript.editCost]⟩
theorem dropSourceHead_spec (s : EditScript α) {x : α} {xs : List α}
    (hsrc : EditScript.source s = x :: xs) :
    EditScript.source (dropSourceHead s) = xs ∧
    EditScript.target (dropSourceHead s) = EditScript.target s ∧
    EditScript.editCost (dropSourceHead s) ≤ EditScript.editCost s + 1 := by
  induction s with
  | nil => simp [EditScript.source] at hsrc
  | cons op rest ih =>
      cases op with
      | ins a =>
          simp only [EditScript.source] at hsrc
          have ⟨hs, htgt, hcost⟩ := ih hsrc
          exact ⟨by simp [dropSourceHead, EditScript.source, hs],
                 by simp [dropSourceHead, EditScript.target, htgt],
                 by simp [dropSourceHead, EditScript.editCost]; omega⟩
      | del a =>
          simp only [EditScript.source, List.cons.injEq] at hsrc
          exact ⟨by simp [dropSourceHead, hsrc.2], by simp [dropSourceHead, EditScript.target],
                 by simp [dropSourceHead, EditScript.editCost]; omega⟩
      | keep a =>
          simp only [EditScript.source, List.cons.injEq] at hsrc
          exact ⟨by simp [dropSourceHead, EditScript.source, hsrc.2],
                 by simp [dropSourceHead, EditScript.target],
                 by simp [dropSourceHead, EditScript.editCost]⟩
theorem diff_optimal_aux [DecidableEq α] :
    (xs ys : List α) → (s : EditScript α) →
    EditScript.source s = xs → EditScript.target s = ys →
    EditScript.editCost (diff xs ys) ≤ EditScript.editCost s
  | [], [], _, _, _ => by simp [diff, EditScript.editCost]
  | [], _ :: _, [], _, htgt => by simp [EditScript.target] at htgt
  | [], _ :: _, .keep _ :: _, hsrc, _ => by simp [EditScript.source] at hsrc
  | [], _ :: _, .del _ :: _, hsrc, _ => by simp [EditScript.source] at hsrc
  | [], y :: ys, .ins _ :: rest, hsrc, htgt => by
      simp only [EditScript.source, EditScript.target, List.cons.injEq] at hsrc htgt
      have ih := diff_optimal_aux [] ys rest hsrc htgt.2
      simp [diff, EditScript.editCost]; omega
  | _ :: _, [], [], hsrc, _ => by simp [EditScript.source] at hsrc
  | _ :: _, [], .keep _ :: _, _, htgt => by simp [EditScript.target] at htgt
  | _ :: _, [], .ins _ :: _, _, htgt => by simp [EditScript.target] at htgt
  | x :: xs, [], .del _ :: rest, hsrc, htgt => by
      simp only [EditScript.source, EditScript.target, List.cons.injEq] at hsrc htgt
      have ih := diff_optimal_aux xs [] rest hsrc.2 htgt
      simp [diff, EditScript.editCost]; omega
  | _ :: _, _ :: _, [], hsrc, _ => by simp [EditScript.source] at hsrc
  | x :: xs, y :: ys, .keep _ :: rest, hsrc, htgt => by
      simp only [EditScript.source, EditScript.target, List.cons.injEq] at hsrc htgt
      have hxy : x = y := hsrc.1.symm.trans htgt.1; subst hxy
      have ih := diff_optimal_aux xs ys rest hsrc.2 htgt.2
      simp [diff, EditScript.editCost, ih]
  | x :: xs, y :: ys, .del _ :: rest, hsrc, htgt => by
      simp only [EditScript.source, EditScript.target, List.cons.injEq] at hsrc htgt
      by_cases hxy : x = y
      · subst hxy
        have ⟨hds, hdt, hdc⟩ := dropTargetHead_spec rest htgt
        have ih := diff_optimal_aux xs ys (dropTargetHead rest) (hds.trans hsrc.2) hdt
        simp [diff, EditScript.editCost]; omega
      · have ih := diff_optimal_aux xs (y :: ys) rest hsrc.2 htgt
        unfold diff; simp only [hxy, ↓reduceIte]
        split
        · simp [EditScript.editCost]; omega
        · rename_i hlt; simp [EditScript.editCost] at hlt ⊢; omega
  | x :: xs, y :: ys, .ins _ :: rest, hsrc, htgt => by
      simp only [EditScript.source, EditScript.target, List.cons.injEq] at hsrc htgt
      by_cases hxy : x = y
      · subst hxy
        have ⟨hds, hdt, hdc⟩ := dropSourceHead_spec rest hsrc
        have ih := diff_optimal_aux xs ys (dropSourceHead rest) hds (hdt.trans htgt.2)
        simp [diff, EditScript.editCost]; omega
      · have ih := diff_optimal_aux (x :: xs) ys rest hsrc htgt.2
        unfold diff; simp only [hxy, ↓reduceIte]
        split
        · rename_i hle; simp [EditScript.editCost] at hle ⊢; omega
        · simp [EditScript.editCost]; omega
termination_by xs ys _ _ _ => xs.length + ys.length

/-- Global SES optimality: `diff xs ys` achieves minimum `editCost` over all valid scripts. -/
theorem diff_optimal [DecidableEq α] (xs ys : List α) (s : EditScript α)
    (h : ValidScript s xs ys) : EditScript.editCost (diff xs ys) ≤ EditScript.editCost s := by
  rw [validScript_iff] at h; exact diff_optimal_aux xs ys s h.1 h.2

/-- Sequential composition of two compatible edit scripts (`s₁.target = s₂.source`). -/
def composeScript : EditScript α → EditScript α → EditScript α
  | .del a :: s₁, s₂ => .del a :: composeScript s₁ s₂
  | s₁, .ins c :: s₂ => .ins c :: composeScript s₁ s₂
  | .keep a :: s₁, .keep _ :: s₂ => .keep a :: composeScript s₁ s₂
  | .keep a :: s₁, .del _ :: s₂ => .del a :: composeScript s₁ s₂
  | .ins _ :: s₁, .keep c :: s₂ => .ins c :: composeScript s₁ s₂
  | .ins _ :: s₁, .del _ :: s₂ => composeScript s₁ s₂
  | [], [] => [] | [], .keep _ :: _ => [] | [], .del _ :: _ => []
  | .keep _ :: _, [] => [] | .ins _ :: _, [] => []
theorem composeScript_spec (s₁ s₂ : EditScript α)
    (hmid : EditScript.target s₁ = EditScript.source s₂) :
    EditScript.source (composeScript s₁ s₂) = EditScript.source s₁ ∧
    EditScript.target (composeScript s₁ s₂) = EditScript.target s₂ ∧
    EditScript.editCost (composeScript s₁ s₂) ≤
      EditScript.editCost s₁ + EditScript.editCost s₂ := by
  match s₁, s₂ with
  | .del a :: s₁, s₂ =>
      simp only [EditScript.target] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec s₁ s₂ hmid
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost]; omega⟩
  | [], .ins c :: s₂ =>
      simp only [EditScript.source] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec [] s₂ hmid
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost] at hc ⊢; omega⟩
  | .keep a :: s₁, .ins c :: s₂ =>
      simp only [EditScript.source] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec (.keep a :: s₁) s₂ hmid
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost] at hc ⊢; omega⟩
  | .ins a :: s₁, .ins c :: s₂ =>
      simp only [EditScript.source] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec (.ins a :: s₁) s₂ hmid
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost] at hc ⊢; omega⟩
  | .keep a :: s₁, .keep b :: s₂ =>
      simp only [EditScript.target, EditScript.source, List.cons.injEq] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec s₁ s₂ hmid.2
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, hmid.1, ht],
             by simp only [composeScript, EditScript.editCost]; omega⟩
  | .keep a :: s₁, .del b :: s₂ =>
      simp only [EditScript.target, EditScript.source, List.cons.injEq] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec s₁ s₂ hmid.2
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost]; omega⟩
  | .ins a :: s₁, .keep c :: s₂ =>
      simp only [EditScript.target, EditScript.source, List.cons.injEq] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec s₁ s₂ hmid.2
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost]; omega⟩
  | .ins a :: s₁, .del b :: s₂ =>
      simp only [EditScript.target, EditScript.source, List.cons.injEq] at hmid
      have ⟨hs, ht, hc⟩ := composeScript_spec s₁ s₂ hmid.2
      exact ⟨by simp [composeScript, EditScript.source, hs], by simp [composeScript, EditScript.target, ht],
             by simp only [composeScript, EditScript.editCost]; omega⟩
  | [], [] => simp [composeScript, EditScript.source, EditScript.target, EditScript.editCost]
  | [], .keep _ :: _ => simp [EditScript.target, EditScript.source] at hmid
  | [], .del _ :: _ => simp [EditScript.target, EditScript.source] at hmid
  | .keep _ :: _, [] => simp [EditScript.target, EditScript.source] at hmid
  | .ins _ :: _, [] => simp [EditScript.target, EditScript.source] at hmid
termination_by s₁.length + s₂.length

/-- Metric law 1 (Identity of Indiscernibles): `editDist xs ys = 0 ↔ xs = ys`. -/
theorem editDist_eq_zero_iff [DecidableEq α] (xs ys : List α) : editDist xs ys = 0 ↔ xs = ys :=
  diff_editCost_eq_zero_iff xs ys

/-- Metric law 2 (Symmetry): `editDist xs ys = editDist ys xs`. -/
theorem editDist_symm [DecidableEq α] (xs ys : List α) : editDist xs ys = editDist ys xs := by
  have h1 : editDist xs ys ≤ editDist ys xs := by
    simpa [editDist, EditScript.editCost_invert] using
      diff_optimal xs ys _ (validScript_invert (validScript_diff ys xs))
  have h2 : editDist ys xs ≤ editDist xs ys := by
    simpa [editDist, EditScript.editCost_invert] using
      diff_optimal ys xs _ (validScript_invert (validScript_diff xs ys))
  omega

/-- Metric law 3 (Triangle Inequality): `editDist xs zs ≤ editDist xs ys + editDist ys zs`. -/
theorem editDist_triangle [DecidableEq α] (xs ys zs : List α) :
    editDist xs zs ≤ editDist xs ys + editDist ys zs := by
  have hmid : EditScript.target (diff xs ys) = EditScript.source (diff ys zs) := by
    rw [diff_target, diff_source]
  have ⟨hs, ht, hc⟩ := composeScript_spec (diff xs ys) (diff ys zs) hmid
  have hvalid : ValidScript (composeScript (diff xs ys) (diff ys zs)) xs zs :=
    (validScript_iff _ _ _).mpr ⟨hs.trans (diff_source xs ys), ht.trans (diff_target ys zs)⟩
  have hopt := diff_optimal xs zs _ hvalid
  unfold editDist; omega

/-- Common-prefix (diagonal snake) invariance of `diff` and `editDist`. -/
theorem diff_append_left [DecidableEq α] (p xs ys : List α) :
    diff (p ++ xs) (p ++ ys) = p.map EditOp.keep ++ diff xs ys := by
  induction p with | nil => rfl | cons a rest ih => simp [diff, ih]
theorem editDist_append_left [DecidableEq α] (p xs ys : List α) :
    editDist (p ++ xs) (p ++ ys) = editDist xs ys := by
  simp [editDist, diff_append_left, EditScript.editCost_append, EditScript.editCost_map_keep]

/-! ## 5. Master Soundness Theorem & Kernel-Checked Witnesses -/
theorem myers_diff_master_soundness [DecidableEq α] (xs ys : List α) :
    apply (diff xs ys) xs = ys ∧
    applyScript (diff xs ys) xs = some ys ∧
    (EditScript.isEmptyDiff (diff xs ys) ↔ xs = ys) ∧
    apply (EditScript.invert (diff xs ys)) ys = xs ∧
    (∀ s : EditScript α, ValidScript s xs ys →
      EditScript.editCost (diff xs ys) ≤ EditScript.editCost s) :=
  ⟨apply_diff xs ys, applyScript_diff xs ys, diff_isEmptyDiff_iff xs ys,
   apply_diff_invert xs ys, diff_optimal xs ys⟩
theorem ex_roundtrip_abc :
    apply (diff ["a", "b", "c"] ["a", "d", "c", "e"]) ["a", "b", "c"] = ["a", "d", "c", "e"] :=
  apply_diff ["a", "b", "c"] ["a", "d", "c", "e"]
theorem ex_editDist_abc : editDist ["a", "b", "c"] ["a", "d", "c", "e"] = 3 := by
  simp [editDist, diff, EditScript.editCost]
theorem ex_empty_diff_refl : EditScript.isEmptyDiffBool (diff [1, 2, 3] [1, 2, 3]) = true := by
  simp [diff_isEmptyDiffBool_iff]
theorem ex_nonempty_diff : EditScript.isEmptyDiffBool (diff [1, 2, 3] [1, 3]) = false := by
  simp [EditScript.isEmptyDiffBool, diff, EditScript.editCost]

end ZedVerify.W102MyersDiffSoundness
