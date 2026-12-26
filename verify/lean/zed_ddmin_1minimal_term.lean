/-!
# Formal Verification of Hierarchical Delta-Debugging (`shrink_ast_ddmin`)
Standalone Lean 4 mechanization (core `Init` only, self-contained, fully mechanized) of
`zed/tooling/self_fuzz/shrink_ast_ddmin.zed` & `shrink_ast_ddmin_helpers.zed`:
1. Chunk geometry & sublist safety (`chunkBounds`, `sliceChunk`, `complementChunk`, `removeIndex`).
2. Well-founded termination (`ddminMeasure`) & exact quadratic probe bound (`4*n² + 6*n + 2`).
3. Unconditional 1-minimality (`IsOneMinimal`) across all output lengths (`0`, `1`, `2`, `≥ 3`).
4. Hierarchical 3-tier pipeline (`blocks → lines → tokens`) soundness & aggregate probe bound.
5. Executable 1-minimality verifier equivalence (`verify1Minimal_iff`) & negative controls.
-/

namespace Zed.Ddmin

/-! ## Section 1: Chunk Geometry, Sublists, and 1-Minimality -/
def chunkBounds (n gran idx : Nat) : Nat × Nat :=
  if n == 0 || gran == 0 || idx >= gran then (0, 0)
  else
    let base := n / gran
    let rem := n % gran
    let start := if idx < rem then idx * (base + 1) else rem * (base + 1) + (idx - rem) * base
    (start, start + if idx < rem then base + 1 else base)
def sliceChunk (xs : List α) (lo hi : Nat) : List α := (xs.drop lo).take (hi - lo)
def complementChunk (xs : List α) (lo hi : Nat) : List α := xs.take lo ++ xs.drop hi
def removeIndex (xs : List α) (idx : Nat) : List α := complementChunk xs idx (idx + 1)
def IsOneMinimal (pred : List α → Bool) (xs : List α) : Prop :=
  pred xs = true ∧ ∀ i, i < xs.length → pred (removeIndex xs i) = false
def StrictlyDecreasing : List Nat → Prop
  | [] | [_] => True
  | a :: b :: rest => b < a ∧ StrictlyDecreasing (b :: rest)
theorem chunkBounds_le (n gran idx : Nat) (hn : 0 < n) (hg : 0 < gran) (hi : idx < gran) :
    (chunkBounds n gran idx).1 ≤ (chunkBounds n gran idx).2 ∧ (chunkBounds n gran idx).2 ≤ n := by
  have hcond : (n == 0 || gran == 0 || idx >= gran) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [chunkBounds, hcond, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hdiv : gran * (n / gran) + n % gran = n := Nat.div_add_mod n gran
  have hrem_lt : n % gran < gran := Nat.mod_lt n hg
  split
  · rename_i hlt
    calc idx * (n / gran + 1) + (n / gran + 1)
        = (idx + 1) * (n / gran + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (n % gran) * (n / gran + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (n % gran) * (n / gran) + n % gran := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ gran * (n / gran) + n % gran := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = n := hdiv
  · rename_i hge
    calc (n % gran) * (n / gran + 1) + (idx - n % gran) * (n / gran) + n / gran
        = (n % gran) * (n / gran) + n % gran + (idx - n % gran) * (n / gran) + n / gran := by
          rw [Nat.mul_add, Nat.mul_one]
      _ = ((n % gran) * (n / gran) + (idx - n % gran) * (n / gran) + 1 * (n / gran)) + n % gran := by omega
      _ = (n % gran + (idx - n % gran) + 1) * (n / gran) + n % gran := by rw [← Nat.add_mul, ← Nat.add_mul]
      _ = (idx + 1) * (n / gran) + n % gran := by congr 2; omega
      _ ≤ gran * (n / gran) + n % gran := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = n := hdiv
theorem chunkBounds_unit (n idx : Nat) (hn : 0 < n) (hi : idx < n) :
    chunkBounds n n idx = (idx, idx + 1) := by
  have hcond : (n == 0 || n == 0 || idx >= n) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [chunkBounds, hcond, Bool.false_eq_true, ↓reduceIte, Nat.div_self hn,
    Nat.mod_self, Nat.not_lt_zero, Nat.zero_mul, Nat.sub_zero, Nat.mul_one, Nat.zero_add]
theorem sliceChunk_sublist (xs : List α) (lo hi : Nat) : List.Sublist (sliceChunk xs lo hi) xs :=
  ((xs.drop lo).take_sublist (hi - lo)).trans (xs.drop_sublist lo)
theorem complementChunk_sublist (xs : List α) (lo hi : Nat) (hle : lo ≤ hi) :
    List.Sublist (complementChunk xs lo hi) xs := by
  unfold complementChunk; conv => rhs; rw [(xs.take_append_drop lo).symm]
  apply List.Sublist.append (List.Sublist.refl _)
  rw [show xs.drop hi = (xs.drop lo).drop (hi - lo) by rw [List.drop_drop, Nat.add_sub_of_le hle]]
  exact (xs.drop lo).drop_sublist (hi - lo)
theorem sliceChunk_length_lt (xs : List α) (lo hi : Nat) (hspan : hi - lo < xs.length) :
    (sliceChunk xs lo hi).length < xs.length := by
  simp only [sliceChunk, List.length_take, List.length_drop]; omega
theorem complementChunk_length_lt (xs : List α) (lo hi : Nat) (hlt : lo < hi) (hhi : hi ≤ xs.length) :
    (complementChunk xs lo hi).length < xs.length := by
  simp only [complementChunk, List.length_append, List.length_take, List.length_drop]; omega
theorem sliceChunk_two_eq_remove (xs : List α) (hlen : xs.length = 2) :
    sliceChunk xs 0 1 = removeIndex xs 1 ∧ sliceChunk xs 1 2 = removeIndex xs 0 := by
  match xs, hlen with | [a, b], _ => simp [sliceChunk, removeIndex, complementChunk]

/-! ## Section 2: Single-Phase Chunk Scanner (`phase_seq`) -/
structure PhaseOut (α : Type) where
  reduced : Bool
  nextCur : List α
  probes : Nat
def phaseScan (pred : List α → Bool) (cur : List α) (gran : Nat) (comp : Bool)
    (idx probes : Nat) : PhaseOut α :=
  if _h : idx < gran then
    if (chunkBounds cur.length gran idx).2 ≤ (chunkBounds cur.length gran idx).1 ||
       (chunkBounds cur.length gran idx).2 - (chunkBounds cur.length gran idx).1 ≥ cur.length then
      phaseScan pred cur gran comp (idx + 1) probes
    else
      let cand := if comp then complementChunk cur (chunkBounds cur.length gran idx).1 (chunkBounds cur.length gran idx).2
                  else sliceChunk cur (chunkBounds cur.length gran idx).1 (chunkBounds cur.length gran idx).2
      if pred cand then { reduced := true, nextCur := cand, probes := probes + 1 }
      else phaseScan pred cur gran comp (idx + 1) (probes + 1)
  else { reduced := false, nextCur := cur, probes := probes }
termination_by gran - idx
theorem phaseScan_invariants (pred : List α → Bool) (cur : List α) (gran : Nat) (comp : Bool)
    (idx probes : Nat) (hn : 0 < cur.length) (hg : 0 < gran) :
    let out := phaseScan pred cur gran comp idx probes
    out.probes ≤ probes + (gran - idx) ∧
    (out.reduced = true →
      List.Sublist out.nextCur cur ∧ out.nextCur.length < cur.length ∧ pred out.nextCur = true) ∧
    (out.reduced = false →
      out.nextCur = cur ∧
      ∀ i, idx ≤ i → i < gran →
        (chunkBounds cur.length gran i).1 < (chunkBounds cur.length gran i).2 →
        (chunkBounds cur.length gran i).2 - (chunkBounds cur.length gran i).1 < cur.length →
        pred (if comp then complementChunk cur (chunkBounds cur.length gran i).1 (chunkBounds cur.length gran i).2
              else sliceChunk cur (chunkBounds cur.length gran i).1 (chunkBounds cur.length gran i).2) = false) := by
  unfold phaseScan; dsimp only
  split
  · rename_i hidx
    have hble := chunkBounds_le cur.length gran idx hn hg hidx
    split
    · rename_i hskip
      have ih := phaseScan_invariants pred cur gran comp (idx + 1) probes hn hg
      refine ⟨by omega, ih.2.1, fun hred => ⟨(ih.2.2 hred).1, fun i hge hlt hltb hspan => ?_⟩⟩
      by_cases heq : i = idx
      · subst heq; simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip; omega
      · exact (ih.2.2 hred).2 i (by omega) hlt hltb hspan
    · rename_i hnoskip
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hnoskip
      cases hpred : pred (if comp then complementChunk cur (chunkBounds cur.length gran idx).1 (chunkBounds cur.length gran idx).2
                          else sliceChunk cur (chunkBounds cur.length gran idx).1 (chunkBounds cur.length gran idx).2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := phaseScan_invariants pred cur gran comp (idx + 1) (probes + 1) hn hg
        refine ⟨by omega, ih.2.1, fun hred => ⟨(ih.2.2 hred).1, fun i hge hlt hltb hspan => ?_⟩⟩
        by_cases heq : i = idx
        · subst heq; exact hpred
        · exact (ih.2.2 hred).2 i (by omega) hlt hltb hspan
      · simp only [↓reduceIte]
        refine ⟨by omega, fun _ => ⟨?_, ?_, hpred⟩, (fun h => by cases h)⟩
        · cases comp
          · exact sliceChunk_sublist cur _ _
          · exact complementChunk_sublist cur _ _ hble.1
        · cases comp
          · exact sliceChunk_length_lt cur _ _ hnoskip.2
          · exact complementChunk_length_lt cur _ _ hnoskip.1 hble.2
  · rename_i hdone
    simp only
    exact ⟨by omega, (fun h => by cases h), fun _ => ⟨trivial, fun i hge hlt => by omega⟩⟩
termination_by gran - idx

/-! ## Section 3: Well-Founded `ddminLoop`, Probe Potential, and 1-Minimality -/
def effGran (len gran : Nat) : Nat := min (max gran 2) len
def ddminMeasure (len gran : Nat) : Nat := len * len + (len - min gran len)
def probePotential (len gran : Nat) : Nat :=
  4 * (len * len) + if effGran len gran < len then 6 * len - 2 * effGran len gran else 2 * len
def probeBound (n : Nat) : Nat := 4 * (n * n) + 6 * n + 2
theorem sq_step_le {a b : Nat} (hlt : a < b) : a * a + 2 * a + 1 ≤ b * b := by
  calc a * a + 2 * a + 1 = (a + 1) * (a + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    _ ≤ b * b := Nat.mul_le_mul hlt hlt
theorem ddminMeasure_shrink_lt {len' len gran' gran : Nat} (hlt : len' < len) :
    ddminMeasure len' gran' < ddminMeasure len gran := by
  unfold ddminMeasure; have := sq_step_le hlt; omega
theorem ddminMeasure_refine_lt {len gran : Nat} (hge2 : 2 ≤ len) (hlt : effGran len gran < len) :
    ddminMeasure len (min (effGran len gran * 2) len) < ddminMeasure len gran := by
  unfold ddminMeasure effGran at *; omega
theorem probePotential_shrink {len' len gran' gran : Nat} (hlt : len' < len) :
    probePotential len' gran' + 2 * len ≤ probePotential len gran := by
  unfold probePotential effGran; have := sq_step_le hlt; split <;> split <;> omega
theorem probePotential_refine {len gran : Nat} (hge2 : 2 ≤ len) (hlt : effGran len gran < len) :
    probePotential len (min (effGran len gran * 2) len) + 2 * effGran len gran ≤ probePotential len gran := by
  unfold probePotential effGran at *; split <;> omega
inductive DdminStatus where
  | empty | initialPass | converged
  deriving DecidableEq, Repr
structure DdminResult (α : Type) where
  status : DdminStatus
  minimal : List α
  probes : Nat
  trace : List Nat
def ddminLoop (pred : List α → Bool) (cur : List α) (gran probes : Nat)
    (traceRev : List Nat) : DdminResult α :=
  if hlen : cur.length < 2 then
    { status := .converged, minimal := cur, probes := probes, trace := traceRev.reverse }
  else
    have hg_pos : 0 < effGran cur.length gran := by unfold effGran; omega
    have hcur_pos : 0 < cur.length := by omega
    let ps := phaseScan pred cur (effGran cur.length gran) false 0 probes
    if hps : ps.reduced then
      have _ := ddminMeasure_shrink_lt (gran' := 2) (gran := gran)
        ((phaseScan_invariants pred cur (effGran cur.length gran) false 0 probes hcur_pos hg_pos).2.1 hps).2.1
      ddminLoop pred ps.nextCur 2 ps.probes (ps.nextCur.length :: traceRev)
    else if hg2 : effGran cur.length gran > 2 then
      let pc := phaseScan pred cur (effGran cur.length gran) true 0 ps.probes
      if hpc : pc.reduced then
        have _ := ddminMeasure_shrink_lt (gran' := max (effGran cur.length gran - 1) 2) (gran := gran)
          ((phaseScan_invariants pred cur (effGran cur.length gran) true 0 ps.probes hcur_pos hg_pos).2.1 hpc).2.1
        ddminLoop pred pc.nextCur (max (effGran cur.length gran - 1) 2) pc.probes (pc.nextCur.length :: traceRev)
      else if hdone : effGran cur.length gran ≥ cur.length then
        { status := .converged, minimal := cur, probes := pc.probes, trace := traceRev.reverse }
      else
        have _ := ddminMeasure_refine_lt (len := cur.length) (gran := gran) (by omega) (by omega)
        ddminLoop pred cur (min (effGran cur.length gran * 2) cur.length) pc.probes traceRev
    else if hdone : effGran cur.length gran ≥ cur.length then
      { status := .converged, minimal := cur, probes := ps.probes, trace := traceRev.reverse }
    else
      have _ := ddminMeasure_refine_lt (len := cur.length) (gran := gran) (by omega) (by omega)
      ddminLoop pred cur (min (effGran cur.length gran * 2) cur.length) ps.probes traceRev
termination_by ddminMeasure cur.length gran
def StrictlyIncreasing : List Nat → Prop
  | [] | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyIncreasing (b :: rest)
theorem strictlyIncreasing_cons_of_lt {x curLen : Nat} {tr : List Nat}
    (hinc : StrictlyIncreasing tr) (hhead : ∀ h, tr.head? = some h → curLen ≤ h) (hlt : x < curLen) :
    StrictlyIncreasing (x :: tr) := by
  cases tr with | nil => trivial | cons h t => exact ⟨by have := hhead h rfl; omega, hinc⟩
theorem strictlyDecreasing_append_singleton {xs : List Nat} {x : Nat}
    (hdec : StrictlyDecreasing xs) (hlast : ∀ y, xs.getLast? = some y → x < y) :
    StrictlyDecreasing (xs ++ [x]) := by
  match xs with
  | [] => trivial
  | [a] => exact ⟨hlast a rfl, trivial⟩
  | a :: b :: rest =>
    exact ⟨hdec.1, strictlyDecreasing_append_singleton hdec.2 fun y hy =>
      hlast y (by simpa [List.getLast?_cons_cons] using hy)⟩
theorem strictlyDecreasing_reverse {xs : List Nat} (hinc : StrictlyIncreasing xs) :
    StrictlyDecreasing xs.reverse := by
  induction xs with
  | nil => trivial
  | cons a t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => trivial
    | cons b rest =>
      refine strictlyDecreasing_append_singleton (ih hinc.2) fun y hy => ?_
      have hlast : (b :: rest).reverse.getLast? = some b := by simp [List.reverse_cons]
      rw [hlast] at hy; injection hy with heq; subst heq; exact hinc.1
theorem ddminLoop_invariants (pred : List α → Bool) (cur : List α) (gran probes : Nat)
    (traceRev : List Nat) (hfail : pred cur = true) (hnull : pred [] = false)
    (htr : StrictlyIncreasing traceRev) (htr_head : ∀ h, traceRev.head? = some h → cur.length ≤ h) :
    let res := ddminLoop pred cur gran probes traceRev
    res.status = .converged ∧ List.Sublist res.minimal cur ∧ res.minimal.length ≤ cur.length ∧
    pred res.minimal = true ∧ IsOneMinimal pred res.minimal ∧
    res.probes ≤ probes + probePotential cur.length gran ∧ StrictlyDecreasing res.trace := by
  unfold ddminLoop; dsimp only
  split
  · rename_i hlen; dsimp only
    refine ⟨rfl, List.Sublist.refl _, Nat.le_refl _, hfail, ⟨hfail, fun i hi => ?_⟩,
            Nat.le_add_right _ _, strictlyDecreasing_reverse htr⟩
    have hcur1 : cur.length = 1 := by omega
    match cur, hcur1 with
    | [a], _ =>
      have hi0 : i = 0 := by omega
      subst hi0; simpa [removeIndex, complementChunk] using hnull
  · rename_i hlen
    have hcur_pos : 0 < cur.length := by omega
    have hg_pos : 0 < effGran cur.length gran := by unfold effGran; omega
    have hps_inv := phaseScan_invariants pred cur (effGran cur.length gran) false 0 probes hcur_pos hg_pos
    split
    · rename_i hps
      have hps_t := hps_inv.2.1 hps
      have _ := ddminMeasure_shrink_lt (gran' := 2) (gran := gran) hps_t.2.1
      have ih := ddminLoop_invariants pred _ 2 (phaseScan pred cur (effGran cur.length gran) false 0 probes).probes _
        hps_t.2.2 hnull (strictlyIncreasing_cons_of_lt htr htr_head hps_t.2.1) (fun _ hh => by injection hh with heq; omega)
      have hpot := probePotential_shrink (gran' := 2) (gran := gran) hps_t.2.1
      have hge_le : effGran cur.length gran ≤ cur.length := Nat.min_le_right _ _
      exact ⟨ih.1, ih.2.1.trans hps_t.1, Nat.le_trans ih.2.2.1 (Nat.le_of_lt hps_t.2.1),
             ih.2.2.2.1, ih.2.2.2.2.1, by omega, ih.2.2.2.2.2.2⟩
    · rename_i hps_f
      have hps_res := hps_inv.2.2 (Bool.eq_false_iff.mpr hps_f)
      split
      · rename_i hg2
        have hpc_inv := phaseScan_invariants pred cur (effGran cur.length gran) true 0
                          (phaseScan pred cur (effGran cur.length gran) false 0 probes).probes hcur_pos hg_pos
        split
        · rename_i hpc
          have hpc_t := hpc_inv.2.1 hpc
          have _ := ddminMeasure_shrink_lt (gran' := max (effGran cur.length gran - 1) 2) (gran := gran) hpc_t.2.1
          have ih := ddminLoop_invariants pred _ (max (effGran cur.length gran - 1) 2)
            (phaseScan pred cur (effGran cur.length gran) true 0 (phaseScan pred cur (effGran cur.length gran) false 0 probes).probes).probes _
            hpc_t.2.2 hnull (strictlyIncreasing_cons_of_lt htr htr_head hpc_t.2.1) (fun _ hh => by injection hh with heq; omega)
          have hpot := probePotential_shrink (gran' := max (effGran cur.length gran - 1) 2) (gran := gran) hpc_t.2.1
          have hge_le : effGran cur.length gran ≤ cur.length := Nat.min_le_right _ _
          exact ⟨ih.1, ih.2.1.trans hpc_t.1, Nat.le_trans ih.2.2.1 (Nat.le_of_lt hpc_t.2.1),
                 ih.2.2.2.1, ih.2.2.2.2.1, by omega, ih.2.2.2.2.2.2⟩
        · rename_i hpc_f
          have hpc_res := hpc_inv.2.2 (Bool.eq_false_iff.mpr hpc_f)
          split
          · rename_i hdone; dsimp only
            have hgeq : effGran cur.length gran = cur.length := by unfold effGran at *; omega
            have hpot_ge : 2 * cur.length ≤ probePotential cur.length gran := by
              unfold probePotential; rw [hgeq]; simp only [Nat.lt_irrefl, ↓reduceIte]; omega
            refine ⟨rfl, List.Sublist.refl _, Nat.le_refl _, hfail, ⟨hfail, fun i hi => ?_⟩,
                    by omega, strictlyDecreasing_reverse htr⟩
            have htested := hpc_res.2 i (Nat.zero_le _) (by omega)
            rw [hgeq, chunkBounds_unit cur.length i hcur_pos hi] at htested
            exact htested (by omega) (by omega)
          · rename_i hnotdone
            have hlt_g : effGran cur.length gran < cur.length := by omega
            have _ := ddminMeasure_refine_lt (len := cur.length) (gran := gran) (by omega) hlt_g
            have ih := ddminLoop_invariants pred cur (min (effGran cur.length gran * 2) cur.length)
              (phaseScan pred cur (effGran cur.length gran) true 0 (phaseScan pred cur (effGran cur.length gran) false 0 probes).probes).probes
              traceRev hfail hnull htr htr_head
            have hpot := probePotential_refine (gran := gran) (by omega) hlt_g
            exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, by omega, ih.2.2.2.2.2.2⟩
      · rename_i hng2
        split
        · rename_i hdone; dsimp only
          have hlen2 : cur.length = 2 := by unfold effGran at *; omega
          have hgeq : effGran cur.length gran = 2 := by unfold effGran at *; omega
          have hpot_ge : 2 ≤ probePotential cur.length gran := by
            unfold probePotential; rw [hgeq, hlen2]; simp only [Nat.lt_irrefl, ↓reduceIte]; omega
          refine ⟨rfl, List.Sublist.refl _, Nat.le_refl _, hfail, ⟨hfail, fun i hi => ?_⟩,
                  by omega, strictlyDecreasing_reverse htr⟩
          have hpair := sliceChunk_two_eq_remove cur hlen2
          have h0 := hps_res.2 0 (Nat.zero_le _) (by omega)
          have h1 := hps_res.2 1 (Nat.zero_le _) (by omega)
          rw [hgeq, hlen2, chunkBounds_unit 2 0 (by omega) (by omega)] at h0
          rw [hgeq, hlen2, chunkBounds_unit 2 1 (by omega) (by omega)] at h1
          have hi_cases : i = 0 ∨ i = 1 := by omega
          rcases hi_cases with rfl | rfl
          · rw [← hpair.2]; exact h1 (by omega) (by omega)
          · rw [← hpair.1]; exact h0 (by omega) (by omega)
        · rename_i hnotdone
          have hlt_g : effGran cur.length gran < cur.length := by omega
          have _ := ddminMeasure_refine_lt (len := cur.length) (gran := gran) (by omega) hlt_g
          have ih := ddminLoop_invariants pred cur (min (effGran cur.length gran * 2) cur.length)
            (phaseScan pred cur (effGran cur.length gran) false 0 probes).probes traceRev hfail hnull htr htr_head
          have hpot := probePotential_refine (gran := gran) (by omega) hlt_g
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, by omega, ih.2.2.2.2.2.2⟩
termination_by ddminMeasure cur.length gran
def ddminReduce (pred : List α → Bool) (items : List α) : DdminResult α :=
  if items.isEmpty then { status := .empty, minimal := [], probes := 0, trace := [0] }
  else if !pred items then { status := .initialPass, minimal := items, probes := 1, trace := [items.length] }
  else if pred [] then { status := .converged, minimal := [], probes := 2, trace := [items.length, 0] }
  else ddminLoop pred items 2 2 [items.length]
theorem ddminReduce_sound_1minimal_bounded (pred : List α → Bool) (items : List α)
    (hne : items ≠ []) (hfail : pred items = true) :
    let res := ddminReduce pred items
    res.status = .converged ∧ List.Sublist res.minimal items ∧ res.minimal.length ≤ items.length ∧
    pred res.minimal = true ∧ IsOneMinimal pred res.minimal ∧
    res.probes ≤ probeBound items.length ∧ StrictlyDecreasing res.trace := by
  have hempty : items.isEmpty = false := by cases items with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [ddminReduce, hempty, hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hnull : pred []
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hloop := ddminLoop_invariants pred items 2 2 [items.length] hfail hnull trivial
      (fun h hh => by injection hh with heq; omega)
    have hpot_le : 2 + probePotential items.length 2 ≤ probeBound items.length := by
      unfold probePotential probeBound effGran; split <;> omega
    exact ⟨hloop.1, hloop.2.1, hloop.2.2.1, hloop.2.2.2.1, hloop.2.2.2.2.1,
           Nat.le_trans hloop.2.2.2.2.2.1 hpot_le, hloop.2.2.2.2.2.2⟩
  · simp only [↓reduceIte]
    have hpos : 0 < items.length := by cases items with | nil => exact absurd rfl hne | cons _ _ => simp
    exact ⟨trivial, List.nil_sublist _, Nat.zero_le _, hnull, ⟨hnull, fun _ hi => by simp at hi⟩,
           by unfold probeBound; omega, ⟨hpos, trivial⟩⟩

/-! ## Section 4: Hierarchical 3-Tier Pipeline (`ddmin_shrink_hierarchical`) -/
structure HierPipeline (Doc Blk Ln Tok : Type) where
  splitBlocks : Doc → List Blk
  joinBlocks  : List Blk → Doc
  splitLines  : Doc → List Ln
  joinLines   : List Ln → Doc
  tokenize    : Doc → List Tok
  joinTokens  : List Tok → Doc
structure HierDdminResult (Doc Blk Ln Tok : Type) where
  blockRes    : DdminResult Blk
  lineRes     : DdminResult Ln
  tokenRes    : DdminResult Tok
  finalDoc    : Doc
  totalProbes : Nat
def ddminTierStep (sp : Doc → List β) (jn : List β → Doc) (predDoc : Doc → Bool) (d : Doc) :
    DdminResult β × Doc :=
  let r := ddminReduce (fun xs => predDoc (jn xs)) (sp d)
  (r, if r.status == .converged then jn r.minimal else d)
def ddminShrinkHierarchical (pipe : HierPipeline Doc Blk Ln Tok)
    (predDoc : Doc → Bool) (src : Doc) : HierDdminResult Doc Blk Ln Tok :=
  let (rb, s1) := ddminTierStep pipe.splitBlocks pipe.joinBlocks predDoc src
  let (rl, s2) := ddminTierStep pipe.splitLines pipe.joinLines predDoc s1
  let (rt, s3) := ddminTierStep pipe.tokenize pipe.joinTokens predDoc s2
  { blockRes := rb, lineRes := rl, tokenRes := rt, finalDoc := s3, totalProbes := rb.probes + rl.probes + rt.probes }
theorem ddminTierStep_sound (sp : Doc → List β) (jn : List β → Doc) (predDoc : Doc → Bool) (d : Doc)
    (hd : predDoc d = true) (hrt : sp d ≠ [] → predDoc (jn (sp d)) = true) :
    let step := ddminTierStep sp jn predDoc d
    predDoc step.2 = true ∧ step.1.probes ≤ probeBound (sp d).length ∧
    (sp d ≠ [] → step.1.status = .converged ∧ IsOneMinimal (fun xs => predDoc (jn xs)) step.1.minimal) := by
  dsimp only [ddminTierStep]
  by_cases hne : sp d = []
  · simp [ddminReduce, hd, hne, probeBound]
  · have h := ddminReduce_sound_1minimal_bounded (fun xs => predDoc (jn xs)) (sp d) hne (hrt hne)
    simp only [h.1, beq_self_eq_true, ↓reduceIte]
    exact ⟨h.2.2.2.1, h.2.2.2.2.2.1, fun _ => ⟨trivial, h.2.2.2.2.1⟩⟩
theorem ddminShrinkHierarchical_sound_1minimal_bounded
    (pipe : HierPipeline Doc Blk Ln Tok) (predDoc : Doc → Bool) (src : Doc) (hfail : predDoc src = true)
    (hblk : ∀ d, predDoc d = true → pipe.splitBlocks d ≠ [] → predDoc (pipe.joinBlocks (pipe.splitBlocks d)) = true)
    (hln  : ∀ d, predDoc d = true → pipe.splitLines d ≠ [] → predDoc (pipe.joinLines (pipe.splitLines d)) = true)
    (htok : ∀ d, predDoc d = true → pipe.tokenize d ≠ [] → predDoc (pipe.joinTokens (pipe.tokenize d)) = true) :
    let out := ddminShrinkHierarchical pipe predDoc src
    let s1 := (ddminTierStep pipe.splitBlocks pipe.joinBlocks predDoc src).2
    let s2 := (ddminTierStep pipe.splitLines pipe.joinLines predDoc s1).2
    predDoc out.finalDoc = true ∧
    (pipe.splitBlocks src ≠ [] → out.blockRes.status = .converged ∧ IsOneMinimal (fun bs => predDoc (pipe.joinBlocks bs)) out.blockRes.minimal) ∧
    (pipe.splitLines s1 ≠ [] → out.lineRes.status = .converged ∧ IsOneMinimal (fun ls => predDoc (pipe.joinLines ls)) out.lineRes.minimal) ∧
    (pipe.tokenize s2 ≠ [] → out.tokenRes.status = .converged ∧ IsOneMinimal (fun ts => predDoc (pipe.joinTokens ts)) out.tokenRes.minimal) ∧
    out.totalProbes ≤ probeBound (pipe.splitBlocks src).length + probeBound (pipe.splitLines s1).length + probeBound (pipe.tokenize s2).length := by
  dsimp only [ddminShrinkHierarchical]
  have hb := ddminTierStep_sound pipe.splitBlocks pipe.joinBlocks predDoc src hfail (hblk src hfail)
  have hl := ddminTierStep_sound pipe.splitLines pipe.joinLines predDoc _ hb.1 (hln _ hb.1)
  have ht := ddminTierStep_sound pipe.tokenize pipe.joinTokens predDoc _ hl.1 (htok _ hl.1)
  exact ⟨ht.1, hb.2.2, hl.2.2, ht.2.2, by omega⟩

/-! ## Section 5: Executable 1-Minimality Verifier & Negative Controls -/
def verify1Minimal (pred : List α → Bool) (xs : List α) : Bool :=
  pred xs && (List.range xs.length).all (fun i => !pred (removeIndex xs i))
theorem verify1Minimal_iff (pred : List α → Bool) (xs : List α) :
    verify1Minimal pred xs = true ↔ IsOneMinimal pred xs := by
  simp only [verify1Minimal, IsOneMinimal, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
theorem ddminReduce_initialPass_no_fabrication (pred : List α → Bool) (items : List α)
    (hne : items ≠ []) (hpass : pred items = false) :
    let res := ddminReduce pred items
    res.status = .initialPass ∧ res.minimal = items ∧ res.probes = 1 := by
  have he : items.isEmpty = false := by cases items with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp [ddminReduce, he, hpass]
theorem oneMinimal_ne_globalMinimal :
    ∃ (pred : List Nat → Bool) (xs ys : List Nat),
      IsOneMinimal pred xs ∧ pred ys = true ∧ ys.length < xs.length := by
  refine ⟨fun l => l == [1, 2] || l == [3], [1, 2], [3], ?_, by decide, by decide⟩
  refine ⟨by decide, fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl <;> decide
theorem ddminReduce_concrete_instance :
    let pred : List Nat → Bool := fun xs => xs.contains 2 && xs.contains 5
    let res := ddminReduce pred [0, 1, 2, 3, 4, 5, 6, 7]
    res.status = .converged ∧ List.Sublist res.minimal [0, 1, 2, 3, 4, 5, 6, 7] ∧
    verify1Minimal pred res.minimal = true ∧ res.probes ≤ 306 := by
  have h := ddminReduce_sound_1minimal_bounded (fun xs => xs.contains 2 && xs.contains 5)
              [0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
  exact ⟨h.1, h.2.1, (verify1Minimal_iff _ _).mpr h.2.2.2.2.1, h.2.2.2.2.2.1⟩

#print axioms ddminReduce_sound_1minimal_bounded
#print axioms ddminShrinkHierarchical_sound_1minimal_bounded
#print axioms verify1Minimal_iff

end Zed.Ddmin
