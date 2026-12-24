/-
  ZedVerify.CollQueryCombinatorsSound — Zero-trust Lean 4 (`--trust=0`) soundness proofs
  for Zed collection query combinators (`design/03-03 §3.4.1`):
  1. `.any`/`.all`/`.none` De Morgan dualities, membership specs, and short-circuit vs.
     `@cryptosafe` constant-time full-scan equivalence for total predicates.
  2. `.partition(p)` length conservation, `.where` fusion, and complement invariants.
  3. `.takeWhile`/`.dropWhile`/`.span` reconstruction, maximal prefix, and antitone law.
  4. `.windows`/`.chunks`/`.distinct`/`.dedup` exact length bounds and idempotence.
  5. Fail-closed negative controls for non-monotone, stateful, and fallible predicates.
-/
namespace ZedVerify.CollQueryCombinatorsSound
/-! ## Section 1: Quantifiers (`.any`/`.all`/`.none`) & `@cryptosafe` Full-Scan -/
def collAny {α : Type} (p : α → Bool) : List α → Bool | [] => false | x :: xs => p x || collAny p xs
def collAll {α : Type} (p : α → Bool) : List α → Bool | [] => true | x :: xs => p x && collAll p xs
def collNone {α : Type} (p : α → Bool) (xs : List α) : Bool := collAll (fun x => !p x) xs
/-- Branchless constant-time select (`ctselect`) for `@cryptosafe` full-scan lowering. -/
def ctSelect (cond t f : Bool) : Bool := (cond && t) || (!cond && f)
def anyShortEval {α : Type} (p : α → Bool) : List α → Bool × Nat
  | [] => (false, 0)
  | x :: xs => match p x with | true => (true, 1) | false => let r := anyShortEval p xs; (r.1, r.2 + 1)
def anyFullScanAcc {α : Type} (p : α → Bool) (acc : Bool) : List α → Bool × Nat
  | [] => (acc, 0) | x :: xs => let r := anyFullScanAcc p (ctSelect (p x) true acc) xs; (r.1, r.2 + 1)
def anyFullScan {α : Type} (p : α → Bool) (xs : List α) : Bool × Nat := anyFullScanAcc p false xs
def allShortEval {α : Type} (p : α → Bool) : List α → Bool × Nat
  | [] => (true, 0)
  | x :: xs => match p x with | true => let r := allShortEval p xs; (r.1, r.2 + 1) | false => (false, 1)
def allFullScanAcc {α : Type} (p : α → Bool) (acc : Bool) : List α → Bool × Nat
  | [] => (acc, 0) | x :: xs => let r := allFullScanAcc p (ctSelect (p x) acc false) xs; (r.1, r.2 + 1)
def allFullScan {α : Type} (p : α → Bool) (xs : List α) : Bool × Nat := allFullScanAcc p true xs
def noneShortEval {α : Type} (p : α → Bool) (xs : List α) : Bool × Nat := allShortEval (fun x => !p x) xs
def noneFullScan {α : Type} (p : α → Bool) (xs : List α) : Bool × Nat := allFullScan (fun x => !p x) xs
/-- Theorem 1: De Morgan dualities connecting `.any`, `.all`, and `.none`. -/
theorem quantifier_de_morgan {α : Type} (p : α → Bool) (xs : List α) :
    collNone p xs = !(collAny p xs) ∧ collAll p xs = !(collAny (fun x => !p x) xs) ∧
    collAny p xs = !(collAll (fun x => !p x) xs) ∧ collNone (fun x => !p x) xs = collAll p xs := by
  have h1 : ∀ (q : α → Bool) (l : List α), collNone q l = !(collAny q l) := by
    intro q l; induction l with
    | nil => rfl
    | cons x r ih => change (!q x && collNone q r) = !(q x || collAny q r); cases q x <;> simp [ih]
  have h2 : ∀ l : List α, collNone (fun x => !p x) l = collAll p l := by
    intro l; induction l with
    | nil => rfl
    | cons x r ih => unfold collNone collAll; rw [Bool.not_not]; exact congrArg (p x && ·) ih
  exact ⟨h1 p xs, (h2 xs).symm.trans (h1 (fun x => !p x) xs),
    by rw [show collAll (fun x => !p x) xs = !(collAny p xs) from h1 p xs, Bool.not_not], h2 xs⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.quantifier_de_morgan' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.quantifier_de_morgan
/-- Theorem 2: Propositional membership specifications for `.any`, `.all`, and `.none`. -/
theorem quant_mem_spec {α : Type} (p : α → Bool) (xs : List α) :
    (collAny p xs = true ↔ ∃ x, x ∈ xs ∧ p x = true) ∧
    (collAll p xs = true ↔ ∀ x, x ∈ xs → p x = true) ∧
    (collNone p xs = true ↔ ∀ x, x ∈ xs → p x = false) := by
  have hall : ∀ (q : α → Bool) (l : List α), collAll q l = true ↔ ∀ x, x ∈ l → q x = true := by
    intro q l; induction l with
    | nil => exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
    | cons a tl ih =>
        simp only [collAll, Bool.and_eq_true, List.mem_cons, ih]
        exact Iff.intro (fun ⟨ha, ht⟩ x hx => hx.elim (· ▸ ha) (ht x))
          (fun h => ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩)
  have hany : collAny p xs = true ↔ ∃ x, x ∈ xs ∧ p x = true := by
    induction xs with
    | nil => exact Iff.intro (fun h => Bool.noConfusion h) (fun ⟨_, h, _⟩ => nomatch h)
    | cons a tl ih =>
        simp only [collAny, Bool.or_eq_true, List.mem_cons, ih]
        exact Iff.intro
          (fun h => h.elim (fun ha => ⟨a, Or.inl rfl, ha⟩) (fun ⟨x, hx, hp⟩ => ⟨x, Or.inr hx, hp⟩))
          (fun ⟨x, hx, hp⟩ => hx.elim (fun he => Or.inl (he ▸ hp)) (fun ht => Or.inr ⟨x, ht, hp⟩))
  refine ⟨hany, hall p xs, Iff.intro (fun h x hx => ?_) (fun h => ?_)⟩
  · have hnp := (hall (fun y => !p y) xs).mp h x hx; cases hp : p x <;> simp [hp] at hnp ⊢
  · exact (hall (fun y => !p y) xs).mpr (fun x hx => by rw [h x hx]; rfl)
/-- info: 'ZedVerify.CollQueryCombinatorsSound.quant_mem_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.quant_mem_spec
/-- Theorem 3: Short-circuit `.any` equals `@cryptosafe` full-scan `.any` for total `p`. -/
theorem any_short_eq_full {α : Type} (p : α → Bool) (xs : List α) :
    (anyShortEval p xs).1 = (anyFullScan p xs).1 ∧ (anyShortEval p xs).1 = collAny p xs ∧
    (anyShortEval p xs).2 ≤ xs.length ∧ (anyFullScan p xs).2 = xs.length := by
  have hfull : ∀ acc (l : List α), (anyFullScanAcc p acc l).1 = (acc || collAny p l) ∧
      (anyFullScanAcc p acc l).2 = l.length := by
    intro acc l; induction l generalizing acc with
    | nil => exact ⟨by cases acc <;> rfl, rfl⟩
    | cons x tl ih =>
        have h := ih (ctSelect (p x) true acc)
        exact ⟨by simp only [anyFullScanAcc, collAny, h.1]; unfold ctSelect; cases acc <;> cases p x <;> rfl,
               by simp only [anyFullScanAcc, List.length_cons, h.2]⟩
  have hshort : (anyShortEval p xs).1 = collAny p xs ∧ (anyShortEval p xs).2 ≤ xs.length := by
    induction xs with
    | nil => exact ⟨rfl, Nat.le_refl 0⟩
    | cons x tl ih => unfold anyShortEval collAny; cases p x with
        | false => exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
        | true => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
  have hf := hfull false xs; exact ⟨hshort.1.trans hf.1.symm, hshort.1, hshort.2, hf.2⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.any_short_eq_full' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.any_short_eq_full
/-- Theorem 4: Short-circuit `.all` equals `@cryptosafe` full-scan `.all` for total `p`. -/
theorem all_short_eq_full {α : Type} (p : α → Bool) (xs : List α) :
    (allShortEval p xs).1 = (allFullScan p xs).1 ∧ (allShortEval p xs).1 = collAll p xs ∧
    (allShortEval p xs).2 ≤ xs.length ∧ (allFullScan p xs).2 = xs.length := by
  have hfull : ∀ acc (l : List α), (allFullScanAcc p acc l).1 = (acc && collAll p l) ∧
      (allFullScanAcc p acc l).2 = l.length := by
    intro acc l; induction l generalizing acc with
    | nil => exact ⟨by cases acc <;> rfl, rfl⟩
    | cons x tl ih =>
        have h := ih (ctSelect (p x) acc false)
        exact ⟨by simp only [allFullScanAcc, collAll, h.1]; unfold ctSelect; cases acc <;> cases p x <;> rfl,
               by simp only [allFullScanAcc, List.length_cons, h.2]⟩
  have hshort : (allShortEval p xs).1 = collAll p xs ∧ (allShortEval p xs).2 ≤ xs.length := by
    induction xs with
    | nil => exact ⟨rfl, Nat.le_refl 0⟩
    | cons x tl ih => unfold allShortEval collAll; cases p x with
        | false => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
        | true => exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
  have hf := hfull true xs; exact ⟨hshort.1.trans hf.1.symm, hshort.1, hshort.2, hf.2⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.all_short_eq_full' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.all_short_eq_full
/-- Theorem 5: `@cryptosafe` full-scan visit counts depend solely on length; `.none` agrees. -/
theorem cryptosafe_const_time {α : Type} (p : α → Bool) (xs ys : List α)
    (hlen : xs.length = ys.length) :
    (anyFullScan p xs).2 = (anyFullScan p ys).2 ∧ (allFullScan p xs).2 = (allFullScan p ys).2 ∧
    (noneShortEval p xs).1 = (noneFullScan p xs).1 ∧ (noneFullScan p xs).2 = (noneFullScan p ys).2 :=
  ⟨(any_short_eq_full p xs).2.2.2.trans (hlen.trans (any_short_eq_full p ys).2.2.2.symm),
   (all_short_eq_full p xs).2.2.2.trans (hlen.trans (all_short_eq_full p ys).2.2.2.symm),
   (all_short_eq_full (fun x => !p x) xs).1,
   (all_short_eq_full (fun x => !p x) xs).2.2.2.trans
     (hlen.trans (all_short_eq_full (fun x => !p x) ys).2.2.2.symm)⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.cryptosafe_const_time' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.cryptosafe_const_time
/-! ## Section 2: `.partition(p)` Conservation & Complement Predicate Invariants -/
def collWhere {α : Type} (p : α → Bool) : List α → List α
  | [] => [] | x :: xs => match p x with | true => x :: collWhere p xs | false => collWhere p xs
def collPartition {α : Type} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => let r := collPartition p xs
      match p x with | true => (x :: r.1, r.2) | false => (r.1, x :: r.2)
/-- Theorem 6: `.partition(p)` strictly conserves total element count. -/
theorem partition_len_conserve {α : Type} (p : α → Bool) (xs : List α) :
    (collPartition p xs).1.length + (collPartition p xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih => unfold collPartition; cases p x with
      | false => change _ + (_ + 1) = tl.length + 1; rw [← Nat.add_assoc, ih]
      | true => change (_ + 1) + _ = tl.length + 1; rw [Nat.succ_add, ih]
/-- info: 'ZedVerify.CollQueryCombinatorsSound.partition_len_conserve' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.partition_len_conserve
/-- Theorem 7: `.partition(p)` maintains `all p` on `.1` and `all (!p)` / `none p` on `.2`. -/
theorem partition_complement_inv {α : Type} (p : α → Bool) (xs : List α) :
    collAll p (collPartition p xs).1 = true ∧
    collAll (fun x => !p x) (collPartition p xs).2 = true ∧
    collNone p (collPartition p xs).2 = true := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x tl ih => unfold collPartition; cases hx : p x with
      | false => exact ⟨ih.1, by change !p x && _ = true; rw [hx]; exact ih.2.1,
          by change !p x && _ = true; rw [hx]; exact ih.2.2⟩
      | true => exact ⟨by change p x && _ = true; rw [hx]; exact ih.1, ih.2.1, ih.2.2⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.partition_complement_inv' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.partition_complement_inv
/-- Theorem 8: Single-pass `.partition(p)` fuses `.where` and yields disjoint complement membership. -/
theorem partition_mem_iff {α : Type} (p : α → Bool) (xs : List α) :
    (collPartition p xs).1 = collWhere p xs ∧ (collPartition p xs).2 = collWhere (fun x => !p x) xs ∧
    (∀ x, x ∈ (collPartition p xs).1 ↔ x ∈ xs ∧ p x = true) ∧
    (∀ x, x ∈ (collPartition p xs).2 ↔ x ∈ xs ∧ p x = false) := by
  have hwhere : ∀ (q : α → Bool) (l : List α) (y : α), y ∈ collWhere q l ↔ y ∈ l ∧ q y = true := by
    intro q l y; induction l with
    | nil => exact Iff.intro (fun h => nomatch h) (fun ⟨h, _⟩ => nomatch h)
    | cons a tl ih =>
        unfold collWhere; cases ha : q a <;> simp only [List.mem_cons, ih]
        · exact Iff.intro (fun ⟨ht, hq⟩ => ⟨Or.inr ht, hq⟩)
            (fun ⟨h, hq⟩ => ⟨h.resolve_left (fun he => by rw [he, ha] at hq; cases hq), hq⟩)
        · exact Iff.intro
            (fun h => h.elim (fun he => ⟨Or.inl he, he ▸ ha⟩) (fun ⟨ht, hq⟩ => ⟨Or.inr ht, hq⟩))
            (fun ⟨h, hq⟩ => h.elim Or.inl (fun ht => Or.inr ⟨ht, hq⟩))
  have hfuse : (collPartition p xs).1 = collWhere p xs ∧
      (collPartition p xs).2 = collWhere (fun x => !p x) xs := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons a tl ih => unfold collPartition collWhere; cases p a with
        | false => exact ⟨ih.1, congrArg (a :: ·) ih.2⟩
        | true => exact ⟨congrArg (a :: ·) ih.1, ih.2⟩
  refine ⟨hfuse.1, hfuse.2, fun x => hfuse.1 ▸ hwhere p xs x, fun x => ?_⟩
  rw [hfuse.2, hwhere]
  exact Iff.intro (fun ⟨hm, hnp⟩ => ⟨hm, by cases h : p x <;> simp [h] at hnp ⊢⟩)
    (fun ⟨hm, hp⟩ => ⟨hm, by rw [hp]; rfl⟩)
/-- info: 'ZedVerify.CollQueryCombinatorsSound.partition_mem_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.partition_mem_iff
/-! ## Section 3: `.takeWhile`/`.dropWhile`/`.span` Reconstruction & Monotonicity -/
def collTakeWhile {α : Type} (p : α → Bool) : List α → List α
  | [] => [] | x :: xs => match p x with | true => x :: collTakeWhile p xs | false => []
def collDropWhile {α : Type} (p : α → Bool) : List α → List α
  | [] => [] | x :: xs => match p x with | true => collDropWhile p xs | false => x :: xs
def collSpan {α : Type} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => match p x with | true => let r := collSpan p xs; (x :: r.1, r.2) | false => ([], x :: xs)
/-- Prefix-closed (antitone) predicate: once `p x = false`, all later elements fail `p`. -/
def IsAntitone {α : Type} (p : α → Bool) : List α → Prop
  | [] => True | x :: xs => (p x = false → collAll (fun y => !p y) xs = true) ∧ IsAntitone p xs
/-- Theorem 9: `.span(p)` equals `(takeWhile, dropWhile)`, reconstructs `xs`, and conserves length. -/
theorem span_reconstruct {α : Type} (p : α → Bool) (xs : List α) :
    collSpan p xs = (collTakeWhile p xs, collDropWhile p xs) ∧
    (collSpan p xs).1 ++ (collSpan p xs).2 = xs ∧ collTakeWhile p xs ++ collDropWhile p xs = xs ∧
    (collSpan p xs).1.length + (collSpan p xs).2.length = xs.length := by
  have hb : collSpan p xs = (collTakeWhile p xs, collDropWhile p xs) ∧
      (collSpan p xs).1 ++ (collSpan p xs).2 = xs := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x tl ih => unfold collSpan collTakeWhile collDropWhile; cases p x with
        | false => exact ⟨rfl, rfl⟩
        | true => exact ⟨by rw [ih.1], congrArg (x :: ·) ih.2⟩
  exact ⟨hb.1, hb.2, by have h := hb.2; rw [hb.1] at h; exact h, by rw [← List.length_append, hb.2]⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.span_reconstruct' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.span_reconstruct
/-- Theorem 10: `.span(p)` splits at the maximal `p`-prefix: `all p span.1` and head of `span.2` fails. -/
theorem span_maximal_prefix {α : Type} (p : α → Bool) (xs : List α) :
    collAll p (collSpan p xs).1 = true ∧ (∀ y ys, (collSpan p xs).2 = y :: ys → p y = false) := by
  induction xs with
  | nil => exact ⟨rfl, fun _ _ h => nomatch h⟩
  | cons x tl ih => unfold collSpan; cases hx : p x with
      | false => exact ⟨rfl, fun y ys h => by injection h with hxy _; rw [← hxy, hx]⟩
      | true => exact ⟨by change p x && _ = true; rw [hx]; exact ih.1, ih.2⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.span_maximal_prefix' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.span_maximal_prefix
/-- Theorem 11: For antitone `p`, short-circuiting `.span`/`.takeWhile` equals `.partition`/`.where`. -/
theorem span_eq_part_anti {α : Type} (p : α → Bool) (xs : List α) (hanti : IsAntitone p xs) :
    collSpan p xs = collPartition p xs ∧ collTakeWhile p xs = collWhere p xs := by
  have hfalse : ∀ l : List α, collAll (fun y => !p y) l = true → collPartition p l = ([], l) := by
    intro l hl; induction l with
    | nil => rfl
    | cons a tl ih =>
        simp only [collAll, Bool.and_eq_true] at hl
        unfold collPartition; rw [show p a = false by cases h : p a <;> simp [h] at hl ⊢, ih hl.2]
  have hsp : collSpan p xs = collPartition p xs := by
    induction xs with
    | nil => rfl
    | cons x tl ih => unfold collSpan collPartition; cases hx : p x with
        | false => rw [hfalse tl (hanti.1 hx)]
        | true => rw [ih hanti.2]
  exact ⟨hsp, (congrArg Prod.fst ((span_reconstruct p xs).1.symm.trans hsp)).trans
    (partition_mem_iff p xs).1⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.span_eq_part_anti' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.span_eq_part_anti
/-! ## Section 4: `.windows`/`.chunks`/`.distinct`/`.dedup` Bounds & Idempotence -/
def collWindows {α : Type} (w : Nat) : List α → List (List α)
  | [] => []
  | x :: xs => if w = 0 then [] else if (x :: xs).length < w then []
      else (x :: xs).take w :: collWindows w xs
def collChunksGo {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => [] | _ + 1, [] => []
  | fuel + 1, x :: xs => (x :: xs).take k :: collChunksGo k fuel ((x :: xs).drop k)
def collChunks {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  if k = 0 then [] else collChunksGo k xs.length xs
def noDups {α : Type} [DecidableEq α] : List α → Bool | [] => true | x :: xs => decide (x ∉ xs) && noDups xs
def collDistinctAcc {α : Type} [DecidableEq α] (seen : List α) : List α → List α
  | [] => [] | x :: xs => if x ∈ seen then collDistinctAcc seen xs else x :: collDistinctAcc (x :: seen) xs
def collDistinct {α : Type} [DecidableEq α] (xs : List α) : List α := collDistinctAcc [] xs
def noAdjDups {α : Type} [DecidableEq α] : List α → Bool
  | [] => true | [_] => true | x :: y :: xs => !decide (x = y) && noAdjDups (y :: xs)
def collDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => [] | [x] => [x] | x :: y :: xs => if x = y then collDedup (y :: xs) else x :: collDedup (y :: xs)
/-- Theorem 12: `.windows(w)` exact count (`n + 1 - w`), bound `≤ n`, and uniform width `w`. -/
theorem windows_len_width {α : Type} (w : Nat) (xs : List α) :
    (w = 0 → (collWindows w xs).length = 0) ∧
    (0 < w → (collWindows w xs).length = if w ≤ xs.length then xs.length + 1 - w else 0) ∧
    (collWindows w xs).length ≤ xs.length ∧ (∀ win, win ∈ collWindows w xs → win.length = w) := by
  refine Decidable.byCases (p := w = 0) (fun hw0 => ?_) (fun hw0 => ?_)
  · subst hw0; rw [show collWindows 0 xs = [] by cases xs <;> rfl]
    exact ⟨fun _ => rfl, fun h => False.elim (Nat.lt_irrefl 0 h), Nat.zero_le _, fun _ h => nomatch h⟩
  · have hwPos : 0 < w := Nat.pos_of_ne_zero hw0
    induction xs with
    | nil => exact ⟨fun h => False.elim (hw0 h),
        fun hw => by rw [List.length_nil, ite_eq_right (Nat.not_le.mpr hw)]; rfl,
        Nat.le_refl 0, fun _ h => nomatch h⟩
    | cons x tl ih =>
        unfold collWindows; rw [ite_eq_right hw0]; split
        · next hlt => exact ⟨fun h => False.elim (hw0 h),
            fun _ => by rw [ite_eq_right (Nat.not_le.mpr hlt)]; rfl, Nat.zero_le _, fun _ h => nomatch h⟩
        · next hlt =>
            have hle : w ≤ (x :: tl).length := Nat.le_of_not_lt hlt
            refine ⟨fun h => False.elim (hw0 h), fun _ => ?_,
              by rw [List.length_cons, List.length_cons]; exact Nat.succ_le_succ ih.2.2.1, ?_⟩
            · rw [ite_eq_left hle, List.length_cons, ih.2.1 hwPos, List.length_cons]
              rw [List.length_cons] at hle; split <;> omega
            · intro win hwin; cases hwin with
              | head => rw [List.length_take]; exact Nat.min_eq_left hle
              | tail _ hm => exact ih.2.2.2 win hm
/-- info: 'ZedVerify.CollQueryCombinatorsSound.windows_len_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.windows_len_width
/-- Theorem 13: `.chunks(k)` (`k > 0`) exact count `(n+k-1)/k`, `≤ n`, `.flatten = xs`, `1 ≤ len ≤ k`. -/
theorem chunks_len_bounds {α : Type} (k : Nat) (xs : List α) :
    (k = 0 → collChunks k xs = []) ∧
    (0 < k → (collChunks k xs).length = (xs.length + k - 1) / k ∧
      (collChunks k xs).length ≤ xs.length ∧ (collChunks k xs).flatten = xs ∧
      (∀ c, c ∈ collChunks k xs → 1 ≤ c.length ∧ c.length ≤ k)) := by
  have hgo : ∀ (hk : 0 < k) (fuel : Nat) (l : List α), l.length ≤ fuel →
      (collChunksGo k fuel l).length = (l.length + k - 1) / k ∧
      (collChunksGo k fuel l).length ≤ l.length ∧ (collChunksGo k fuel l).flatten = l ∧
      (∀ c, c ∈ collChunksGo k fuel l → 1 ≤ c.length ∧ c.length ≤ k) := by
    intro hk fuel; have hz : 0 = (0 + k - 1) / k := by
      rw [Nat.zero_add]; exact (Nat.div_eq_of_lt (Nat.sub_lt hk Nat.zero_lt_one)).symm
    induction fuel with
    | zero => intro l hl; cases l with
        | nil => exact ⟨hz, Nat.le_refl 0, rfl, fun _ h => nomatch h⟩
        | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hl)
    | succ f ih => intro l hl; cases l with
        | nil => exact ⟨hz, Nat.le_refl 0, rfl, fun _ h => nomatch h⟩
        | cons x tl =>
            unfold collChunksGo
            have hdrop : ((x :: tl).drop k).length ≤ tl.length := by
              rw [List.length_drop, List.length_cons]; omega
            have hr := ih ((x :: tl).drop k) (Nat.le_trans hdrop (Nat.le_of_succ_le_succ hl))
            refine ⟨?_, by rw [List.length_cons, List.length_cons]
                           exact Nat.succ_le_succ (Nat.le_trans hr.2.1 hdrop),
              by simp only [List.flatten_cons, hr.2.2.1, List.take_append_drop], ?_⟩
            · rw [List.length_cons, hr.1, List.length_drop, List.length_cons,
                show tl.length + 1 + k - 1 = tl.length + k by omega, Nat.add_div_right _ hk]
              refine Decidable.byCases (p := tl.length + 1 ≤ k)
                (fun h => by rw [Nat.sub_eq_zero_of_le h, ← hz, Nat.div_eq_of_lt (by omega : tl.length < k)])
                (fun h => by rw [show tl.length + 1 - k + k - 1 = tl.length by omega])
            · intro c hc; cases hc with
              | head => rw [List.length_take, List.length_cons]
                        exact ⟨Nat.le_min.mpr ⟨hk, Nat.succ_le_succ (Nat.zero_le _)⟩, Nat.min_le_left _ _⟩
              | tail _ hm => exact hr.2.2.2 c hm
  refine ⟨fun hk => by unfold collChunks; rw [ite_eq_left hk], fun hk => ?_⟩
  unfold collChunks; rw [ite_eq_right (Nat.ne_of_gt hk)]; exact hgo hk xs.length xs (Nat.le_refl _)
/-- info: 'ZedVerify.CollQueryCombinatorsSound.chunks_len_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.chunks_len_bounds
/-- Theorem 14: `.distinct` never increases length, removes duplicates, and preserves membership. -/
theorem distinct_len_mem {α : Type} [DecidableEq α] (xs : List α) :
    (collDistinct xs).length ≤ xs.length ∧ noDups (collDistinct xs) = true ∧
    (∀ y, y ∈ collDistinct xs ↔ y ∈ xs) := by
  have hacc : ∀ (seen l : List α), (collDistinctAcc seen l).length ≤ l.length ∧
      (∀ y, y ∈ collDistinctAcc seen l ↔ y ∈ l ∧ y ∉ seen) ∧ noDups (collDistinctAcc seen l) = true := by
    intro seen l; induction l generalizing seen with
    | nil => exact ⟨Nat.le_refl 0, fun _ => Iff.intro (fun h => nomatch h) (fun ⟨h, _⟩ => nomatch h), rfl⟩
    | cons x tl ih =>
        unfold collDistinctAcc; split
        · next hxIn =>
            have hr := ih seen; refine ⟨Nat.le_trans hr.1 (Nat.le_succ _), fun y => ?_, hr.2.2⟩
            rw [hr.2.1 y]; simp only [List.mem_cons]
            exact Iff.intro (fun ⟨ht, hn⟩ => ⟨Or.inr ht, hn⟩)
              (fun ⟨h, hn⟩ => ⟨h.resolve_left (fun he => hn (he ▸ hxIn)), hn⟩)
        · next hxNot =>
            have hr := ih (x :: seen)
            have hnot : x ∉ collDistinctAcc (x :: seen) tl :=
              fun h => ((hr.2.1 x).mp h).2 (List.mem_cons_self ..)
            refine ⟨Nat.succ_le_succ hr.1, fun y => ?_,
              by unfold noDups; rw [decide_eq_true hnot]; exact hr.2.2⟩
            simp only [List.mem_cons, hr.2.1 y]
            exact Iff.intro
              (fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hxNot⟩)
                (fun ⟨ht, hn⟩ => ⟨Or.inr ht, fun hs => hn (Or.inr hs)⟩))
              (fun ⟨hm, hn⟩ => hm.elim Or.inl (fun ht =>
                Decidable.byCases (p := y = x) Or.inl (fun hne => Or.inr ⟨ht, fun h => h.elim hne hn⟩)))
  have h0 := hacc [] xs
  exact ⟨h0.1, h0.2.2, fun y => Iff.intro (fun h => ((h0.2.1 y).mp h).1)
    (fun h => (h0.2.1 y).mpr ⟨h, fun m => nomatch m⟩)⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.distinct_len_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.distinct_len_mem
/-- Theorem 15: `.distinct` is idempotent: `distinct (distinct xs) = distinct xs`. -/
theorem distinct_idemp {α : Type} [DecidableEq α] (xs : List α) :
    collDistinct (collDistinct xs) = collDistinct xs := by
  have hfix : ∀ (seen l : List α), noDups l = true → (∀ y, y ∈ l → y ∉ seen) →
      collDistinctAcc seen l = l := by
    intro seen l; induction l generalizing seen with
    | nil => intro _ _; rfl
    | cons x tl ih =>
        intro hnd hdisj; simp only [noDups, Bool.and_eq_true] at hnd
        unfold collDistinctAcc; rw [ite_eq_right (hdisj x (List.mem_cons_self ..))]
        rw [ih (x :: seen) hnd.2 (fun y hytl hyx => by cases hyx with
          | head => exact of_decide_eq_true hnd.1 hytl
          | tail _ hys => exact hdisj y (List.mem_cons_of_mem x hytl) hys)]
  exact hfix [] (collDistinct xs) (distinct_len_mem xs).2.1 (fun _ _ h => nomatch h)
/-- info: 'ZedVerify.CollQueryCombinatorsSound.distinct_idemp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.distinct_idemp
/-- Theorem 16: `.dedup` never increases length, removes adjacent duplicates, and preserves membership. -/
theorem dedup_len_noadj {α : Type} [DecidableEq α] (xs : List α) :
    (collDedup xs).length ≤ xs.length ∧ noAdjDups (collDedup xs) = true ∧
    (∀ y, y ∈ collDedup xs ↔ y ∈ xs) := by
  have hhead : ∀ (x : α) (tl : List α), ∃ rest, collDedup (x :: tl) = x :: rest := by
    intro x tl; induction tl generalizing x with
    | nil => exact ⟨[], rfl⟩
    | cons y ys ih =>
        unfold collDedup; split
        · next h => subst h; exact ih x
        · exact ⟨collDedup (y :: ys), rfl⟩
  induction xs with
  | nil => exact ⟨Nat.le_refl 0, rfl, fun _ => Iff.rfl⟩
  | cons x tl ih => cases tl with
      | nil => exact ⟨Nat.le_refl 1, rfl, fun _ => Iff.rfl⟩
      | cons y ys =>
          unfold collDedup; split
          · next h =>
              subst h; refine ⟨Nat.le_trans ih.1 (Nat.le_succ _), ih.2.1, fun z => ?_⟩
              rw [ih.2.2 z]; simp only [List.mem_cons]; exact Iff.intro Or.inr (fun hm => hm.elim Or.inl id)
          · next h =>
              obtain ⟨rest, hrest⟩ := hhead y ys
              refine ⟨Nat.succ_le_succ ih.1, ?_, fun z => by simp only [List.mem_cons, ih.2.2 z]⟩
              have hn := ih.2.1; rw [hrest] at hn ⊢
              simp only [noAdjDups, decide_eq_false h, Bool.not_false, Bool.true_and, hn]
/-- info: 'ZedVerify.CollQueryCombinatorsSound.dedup_len_noadj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.dedup_len_noadj
/-- Theorem 17: `.dedup` is idempotent, commutes under `.distinct`, and satisfies `distinct ≤ dedup`. -/
theorem dedup_idemp_ord {α : Type} [DecidableEq α] (xs : List α) :
    collDedup (collDedup xs) = collDedup xs ∧ collDistinct (collDedup xs) = collDistinct xs ∧
    (collDistinct xs).length ≤ (collDedup xs).length := by
  have hfix : ∀ l : List α, noAdjDups l = true → collDedup l = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x tl ih => cases tl with
        | nil => intro _; rfl
        | cons y ys =>
            intro h; simp only [noAdjDups, Bool.and_eq_true, Bool.not_eq_true'] at h
            unfold collDedup; rw [ite_eq_right (fun he => by rw [decide_eq_true he] at h; cases h.1), ih h.2]
  have hdist : ∀ (seen l : List α), collDistinctAcc seen (collDedup l) = collDistinctAcc seen l := by
    intro seen l; induction l generalizing seen with
    | nil => rfl
    | cons x tl ih => cases tl with
        | nil => rfl
        | cons y ys =>
            unfold collDedup; split
            · next h =>
                subst h; rw [ih seen]
                refine Decidable.byCases (p := x ∈ seen)
                  (fun hm => by conv => rhs; unfold collDistinctAcc; rw [ite_eq_left hm])
                  (fun hm => by
                    conv => rhs; unfold collDistinctAcc; rw [ite_eq_right hm]
                    conv => lhs; unfold collDistinctAcc; rw [ite_eq_right hm]
                    conv => rhs; arg 2; unfold collDistinctAcc; rw [ite_eq_left (List.mem_cons_self ..)])
            · refine Decidable.byCases (p := x ∈ seen)
                (fun hm => by unfold collDistinctAcc; rw [ite_eq_left hm, ite_eq_left hm, ih seen])
                (fun hm => by unfold collDistinctAcc; rw [ite_eq_right hm, ite_eq_right hm, ih (x :: seen)])
  have hd : collDistinct (collDedup xs) = collDistinct xs := hdist [] xs
  exact ⟨hfix (collDedup xs) (dedup_len_noadj xs).2.1, hd, by rw [← hd]; exact (distinct_len_mem _).1⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.dedup_idemp_ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.dedup_idemp_ord
/-! ## Section 5: Fail-Closed Negative Controls -/
def unsoundAnyStopOnFalse {α : Type} (p : α → Bool) : List α → Bool | [] => false | x :: _ => p x
def xorFullScan (p : Nat → Bool) : Bool → List Nat → Bool
  | acc, [] => acc | acc, x :: xs => xorFullScan p (acc != p x) xs
def unsoundXorShort (p : Nat → Bool) : Bool → List Nat → Bool
  | true, _ => true | false, [] => false | false, x :: xs => unsoundXorShort p (p x) xs
def statefulAnyShort (p : Nat → Nat → Bool × Nat) (st : Nat) : List Nat → Bool × Nat
  | [] => (false, st) | x :: xs => let r := p st x; if r.1 then (true, r.2) else statefulAnyShort p r.2 xs
def statefulAnyFull (p : Nat → Nat → Bool × Nat) (st : Nat) (acc : Bool) : List Nat → Bool × Nat
  | [] => (acc, st) | x :: xs => let r := p st x; statefulAnyFull p r.2 (acc || r.1) xs
inductive TriBool where | ok (b : Bool) | err deriving DecidableEq, Repr
def anyTriShort (p : Nat → TriBool) : List Nat → TriBool
  | [] => .ok false
  | x :: xs => match p x with | .ok true => .ok true | .ok false => anyTriShort p xs | .err => .err
def anyTriFull (p : Nat → TriBool) (acc : TriBool) : List Nat → TriBool
  | [] => acc
  | x :: xs => anyTriFull p
      (match acc, p x with | .err, _ | _, .err => .err | .ok a, .ok b => .ok (a || b)) xs
/-- Negative Control 1: Non-monotone `isEven` breaks `.where`->`.takeWhile`, `.partition`->`.span`,
    and early-exit-on-false `.any`. -/
theorem neg_ctrl_nonmonotone_prefix :
    let isEven : Nat → Bool := fun n => n % 2 == 0
    ¬ IsAntitone isEven [2, 3, 4] ∧ collTakeWhile isEven [2, 3, 4] ≠ collWhere isEven [2, 3, 4] ∧
    collSpan isEven [2, 3, 4] ≠ collPartition isEven [2, 3, 4] ∧
    unsoundAnyStopOnFalse isEven [3, 4] = false ∧ collAny isEven [3, 4] = true :=
  ⟨fun h => (by have h1 := h.2.1 rfl; cases h1), by decide, by decide, rfl, rfl⟩
/-- info: 'ZedVerify.CollQueryCombinatorsSound.neg_ctrl_nonmonotone_prefix' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.neg_ctrl_nonmonotone_prefix
/-- Negative Control 2: Short-circuiting non-monotone `xor` or stateful `p` diverges from full-scan. -/
theorem neg_ctrl_nonmonotone_fold :
    let pPos : Nat → Bool := fun n => n > 0
    let pState : Nat → Nat → Bool × Nat := fun st x => (x > 0, st + 1)
    unsoundXorShort pPos false [1, 2] = true ∧ xorFullScan pPos false [1, 2] = false ∧
    statefulAnyShort pState 0 [1, 2, 3] = (true, 1) ∧ statefulAnyFull pState 0 false [1, 2, 3] = (true, 3) ∧
    (statefulAnyShort pState 0 [1, 2, 3]).2 ≠ (statefulAnyFull pState 0 false [1, 2, 3]).2 := by decide
/-- info: 'ZedVerify.CollQueryCombinatorsSound.neg_ctrl_nonmonotone_fold' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.neg_ctrl_nonmonotone_fold
/-- Negative Control 3: Dropping totality lets short-circuit `.any` suppress a downstream `#err`. -/
theorem neg_ctrl_fallible_short :
    let p : Nat → TriBool := fun n => if n == 0 then .err else .ok true
    anyTriShort p [1, 0] = .ok true ∧ anyTriFull p (.ok false) [1, 0] = .err ∧
    anyTriShort p [1, 0] ≠ anyTriFull p (.ok false) [1, 0] := by decide
/-- info: 'ZedVerify.CollQueryCombinatorsSound.neg_ctrl_fallible_short' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.neg_ctrl_fallible_short
/-- Negative Control 4: Short-circuit `.any` leaks secret witness position (`1 ≠ 4`),
    whereas `@cryptosafe` full-scan visits `4 = 4` elements on equal-length inputs. -/
theorem neg_ctrl_short_timing_leak :
    let p : Nat → Bool := fun x => decide (x = 1)
    let s1 : List Nat := [1, 0, 0, 0]; let s2 : List Nat := [0, 0, 0, 1]
    s1.length = s2.length ∧ (anyShortEval p s1).1 = (anyShortEval p s2).1 ∧
    (anyShortEval p s1).2 = 1 ∧ (anyShortEval p s2).2 = 4 ∧
    (anyShortEval p s1).2 ≠ (anyShortEval p s2).2 ∧
    (anyFullScan p s1).2 = (anyFullScan p s2).2 ∧ (anyFullScan p s1).2 = 4 := by decide
/-- info: 'ZedVerify.CollQueryCombinatorsSound.neg_ctrl_short_timing_leak' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CollQueryCombinatorsSound.neg_ctrl_short_timing_leak

end ZedVerify.CollQueryCombinatorsSound
