/-
  ZedVerify.VerifyCombinedCertLinear — Zero-trust Lean 4 (`--trust=0`) soundness proofs
  for `O(V + E)` sparse-vec / timestamp-indexed combined certificate & Perceus RC-plan
  verification (`zed/selfhost/zir/rc_verify.zed`, `zed/selfhost/zir/rc_verify/state.zed`,
  `zed/selfhost/verify/cert_replay.zed`, `zed/selfhost/verify/fuse_check/unique_alias.zed`) vs `O(V^2)`:
  * ZIR region graph of `N` values with live, dropped, unique, and moved-outer state,
  * `hasStamp st cur v := st.getD v 0 == cur`, `stamp_fresh_after_bump`, `stamp_set_iff_mem`,
    `stamp_monotonic_preserves_invariant`, `verifyTimestampLinear_equiv_verifyNaive`,
  * Positive multi-region control and fail-closed negative controls.
-/

namespace ZedVerify.VerifyCombinedCertLinear

/-! ## Section 1: Sparse Timestamp Table Primitives & Core Lemmas -/

def hasStamp (st : List Nat) (cur v : Nat) : Bool := st.getD v 0 == cur
def markStamp (st : List Nat) (stamp v : Nat) : List Nat := st.set v stamp
def markStamps (st : List Nat) (stamp : Nat) : List Nat → List Nat
  | [] => st
  | u :: us => markStamps (markStamp st stamp u) stamp us
def memNat : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, v => (x == v) || memNat xs v

/-- `O(1)`-reset timestamp-indexed sparse set over `0..N-1`. -/
structure StampSet where
  stamp    : List Nat
  curStamp : Nat
  deriving DecidableEq, Repr

def StampSet.init (n : Nat) : StampSet := { stamp := List.replicate n 0, curStamp := 0 }
def StampSet.has (s : StampSet) (v : Nat) : Bool := hasStamp s.stamp s.curStamp v
def StampSet.bump (s : StampSet) : StampSet := { s with curStamp := s.curStamp + 1 }
def StampSet.insert (s : StampSet) (v : Nat) : StampSet := { s with stamp := markStamp s.stamp s.curStamp v }
def StampSet.markAll (s : StampSet) (vs : List Nat) : StampSet := { s with stamp := markStamps s.stamp s.curStamp vs }
def StampSet.inv (s : StampSet) (n : Nat) : Prop := s.stamp.length = n ∧ ∀ x ∈ s.stamp, x ≤ s.curStamp

theorem memNat_iff_mem (xs : List Nat) (v : Nat) : memNat xs v = true ↔ v ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => Bool.noConfusion h), (fun h => nomatch h)⟩
  | cons x tl ih =>
      refine ⟨(fun h => by unfold memNat at h; cases hx : (x == v); (· rw [hx] at h; exact List.mem_cons_of_mem x (ih.mp h)); exact Nat.eq_of_beq_eq_true hx ▸ List.mem_cons_self ..),
        (fun h => by unfold memNat; cases h with | head => have hr : (v == v) = true := Nat.beq_refl v; rw [hr]; rfl | tail _ ht => rw [ih.mpr ht, Bool.or_true])⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.memNat_iff_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.memNat_iff_mem

/-- Theorem 1 (`O(1)` reset without clearing): if every entry in `st` is `≤ cur`,
    bumping `cur -> cur + 1` makes `hasStamp st (cur + 1) v = false` for ALL `v`. -/
theorem stamp_fresh_after_bump (st : List Nat) (cur v : Nat)
    (hb : ∀ x ∈ st, x ≤ cur) : hasStamp st (cur + 1) v = false := by
  have hle : st.getD v 0 ≤ cur := by
    induction st generalizing v with
    | nil => exact Nat.zero_le cur
    | cons a tl ih => cases v with | zero => exact hb a (List.mem_cons_self ..) | succ k => exact ih k (fun x hx => hb x (List.mem_cons_of_mem a hx))
  unfold hasStamp; cases hEq : (st.getD v 0 == cur + 1)
  · rfl
  · exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le hle) (Nat.eq_of_beq_eq_true hEq))
/-- info: 'ZedVerify.VerifyCombinedCertLinear.stamp_fresh_after_bump' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.stamp_fresh_after_bump

theorem markStamp_props (st : List Nat) (stamp u : Nat) :
    (markStamp st stamp u).length = st.length ∧
    (u < st.length → (markStamp st stamp u).getD u 0 = stamp) ∧
    (∀ v, u ≠ v → (markStamp st stamp u).getD v 0 = st.getD v 0) ∧
    (∀ x, x ∈ markStamp st stamp u → x = stamp ∨ x ∈ st) := by
  refine ⟨List.length_set, (fun hu => by unfold markStamp List.getD; rw [List.getElem?_set_self hu]; rfl),
    (fun v hne => by unfold markStamp List.getD; rw [List.getElem?_set_ne hne]), (fun x hx => ?_)⟩
  unfold markStamp at hx; induction st generalizing u with
  | nil => cases hx
  | cons a tl ih => cases u with
    | zero => cases hx with | head => exact Or.inl rfl | tail _ h => exact Or.inr (List.mem_cons_of_mem a h)
    | succ k => cases hx with | head => exact Or.inr (List.mem_cons_self ..) | tail _ h => rcases ih k h with hEq | hm; exact Or.inl hEq; exact Or.inr (List.mem_cons_of_mem a hm)
/-- info: 'ZedVerify.VerifyCombinedCertLinear.markStamp_props' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.markStamp_props

theorem markStamps_inv (st : List Nat) (stamp bound : Nat) (vs : List Nat)
    (hb : ∀ x ∈ st, x ≤ bound) (hs : stamp ≤ bound) :
    (markStamps st stamp vs).length = st.length ∧ ∀ x ∈ markStamps st stamp vs, x ≤ bound := by
  induction vs generalizing st with
  | nil => exact ⟨rfl, hb⟩
  | cons u us ih =>
      have hp := markStamp_props st stamp u
      have ⟨hl, hbd⟩ := ih (markStamp st stamp u) (fun x hx => by rcases hp.2.2.2 x hx with h | hm; exact h ▸ hs; exact hb x hm)
      exact ⟨hl.trans hp.1, hbd⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.markStamps_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.markStamps_inv

theorem markStamps_getD (st : List Nat) (stamp : Nat) (vs : List Nat) (v : Nat) :
    (v ∈ vs → v < st.length → (markStamps st stamp vs).getD v 0 = stamp) ∧
    (v ∉ vs → (markStamps st stamp vs).getD v 0 = st.getD v 0) ∧
    (st.getD v 0 = stamp → (markStamps st stamp vs).getD v 0 = stamp) := by
  induction vs generalizing st with
  | nil => exact ⟨(fun h _ => nomatch h), (fun _ => rfl), (fun h => h)⟩
  | cons u us ih =>
      have hp := markStamp_props st stamp u; have hih := ih (markStamp st stamp u)
      refine ⟨(fun hm hv => by cases hm with | head => exact hih.2.2 (hp.2.1 hv) | tail _ h => exact hih.1 h (hp.1.symm ▸ hv)),
        (fun hn => (hih.2.1 (fun h => hn (List.mem_cons_of_mem u h))).trans (hp.2.2.1 v (fun h => hn (h ▸ List.mem_cons_self ..)))),
        (fun hcur => hih.2.2 ?_)⟩
      cases hEq : (u == v)
      · exact (hp.2.2.1 v (fun h => by have hr : (v == v) = true := Nat.beq_refl v; rw [h, hr] at hEq; cases hEq)).trans hcur
      · have huv := Nat.eq_of_beq_eq_true hEq; subst huv; cases hlt : decide (u < st.length)
        · have hge : st.length ≤ u := Nat.le_of_not_lt (of_decide_eq_false hlt)
          have h1 : (markStamp st stamp u).getD u 0 = 0 := by unfold markStamp List.getD; rw [List.getElem?_eq_none (hp.1.symm ▸ hge)]; rfl
          have h0 : st.getD u 0 = 0 := by unfold List.getD; rw [List.getElem?_eq_none hge]; rfl
          exact h1.trans (h0.symm.trans hcur)
        · exact hp.2.1 (of_decide_eq_true hlt)
/-- info: 'ZedVerify.VerifyCombinedCertLinear.markStamps_getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.markStamps_getD

/-- Theorem 2: Marking in-bounds values `vs` with `cur + 1` makes
    `hasStamp st' (cur + 1) v = true ↔ v ∈ vs`. -/
theorem stamp_set_iff_mem (st : List Nat) (cur : Nat) (vs : List Nat) (v : Nat)
    (hb : ∀ x ∈ st, x ≤ cur) (hin : ∀ u ∈ vs, u < st.length) :
    hasStamp (markStamps st (cur + 1) vs) (cur + 1) v = true ↔ v ∈ vs := by
  have hg := markStamps_getD st (cur + 1) vs v
  refine ⟨(fun h => ?_), (fun hv => by unfold hasStamp; rw [hg.1 hv (hin v hv)]; exact Nat.beq_refl _)⟩
  cases hm : memNat vs v
  · have hnm : v ∉ vs := fun hv => by have ht := (memNat_iff_mem vs v).mpr hv; rw [hm] at ht; cases ht
    unfold hasStamp at h; rw [hg.2.1 hnm] at h
    have hf := stamp_fresh_after_bump st cur v hb; unfold hasStamp at hf; rw [hf] at h; cases h
  · exact (memNat_iff_mem vs v).mp hm
/-- info: 'ZedVerify.VerifyCombinedCertLinear.stamp_set_iff_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.stamp_set_iff_mem

theorem stampSet_ops_props (s : StampSet) (n v : Nat) :
    (StampSet.init n).inv n ∧ (s.inv n → s.bump.inv n) ∧ (s.inv n → (s.insert v).inv n) ∧
    (v < s.stamp.length → ∀ u, (s.insert v).has u = ((v == u) || s.has u)) := by
  have hp := markStamp_props s.stamp s.curStamp v
  refine ⟨⟨List.length_replicate, fun x hx => (List.eq_of_mem_replicate hx) ▸ Nat.le_refl 0⟩,
    (fun h => ⟨h.1, fun x hx => Nat.le_trans (h.2 x hx) (Nat.le_succ s.curStamp)⟩),
    (fun h => ⟨hp.1.trans h.1, fun x hx => by rcases hp.2.2.2 x hx with hEq | hm; exact hEq ▸ Nat.le_refl _; exact h.2 x hm⟩),
    (fun hv u => ?_)⟩
  unfold StampSet.insert StampSet.has hasStamp; dsimp only; cases hEq : (v == u)
  · rw [hp.2.2.1 u (fun h => by have hr : (u == u) = true := Nat.beq_refl u; rw [h, hr] at hEq; cases hEq)]; rfl
  · have hvu := Nat.eq_of_beq_eq_true hEq; subst hvu; have hr : (s.curStamp == s.curStamp) = true := Nat.beq_refl _
    rw [hp.2.1 hv, hr]; rfl
/-- info: 'ZedVerify.VerifyCombinedCertLinear.stampSet_ops_props' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.stampSet_ops_props

/-! ## Section 2: ZIR Region Graph, Naive `O(N^2)` & Linear `O(N)` Verifiers -/

inductive RcCertOp where
  | defVal (v : Nat) (isUnique : Bool) | borrowUse (v : Nat) | consumeUnique (v : Nat)
  | dropVal (v : Nat) | childCapture (moved : List Nat) (captures : List Nat)
  deriving DecidableEq, Repr

structure RegionTrace where
  ops     : List RcCertOp
  results : List Nat
  deriving DecidableEq, Repr
structure RegionGraph where
  numVals : Nat
  regions : List RegionTrace
  deriving DecidableEq, Repr

def naiveDefined : List RcCertOp → Nat → Bool
  | [], _ => false | .defVal u _ :: r, v => (u == v) || naiveDefined r v | _ :: r, v => naiveDefined r v
def naiveUnique : List RcCertOp → Nat → Bool
  | [], _ => false | .defVal u uniq :: r, v => (uniq && (u == v)) || naiveUnique r v | _ :: r, v => naiveUnique r v
def naiveDropped : List RcCertOp → Nat → Bool
  | [], _ => false
  | .consumeUnique u :: r, v => (u == v) || naiveDropped r v
  | .dropVal u :: r, v => (u == v) || naiveDropped r v
  | .childCapture moved _ :: r, v => memNat moved v || naiveDropped r v
  | _ :: r, v => naiveDropped r v
def naiveDefinedVals : List RcCertOp → List Nat
  | [] => [] | .defVal v _ :: r => v :: naiveDefinedVals r | _ :: r => naiveDefinedVals r
def naiveDropBatch (n : Nat) (hist : List RcCertOp) (seen : List Nat) : List Nat → Option (List Nat)
  | [] => some seen
  | v :: vs => if decide (v < n) && naiveDefined hist v && !(naiveDropped hist v || memNat seen v) then naiveDropBatch n hist (v :: seen) vs else none

def verifyOpNaive (n : Nat) (hist : List RcCertOp) (op : RcCertOp) : Option (List RcCertOp) :=
  match op with
  | .defVal v _ => if decide (v < n) && !naiveDefined hist v then some (op :: hist) else none
  | .borrowUse v => if decide (v < n) && naiveDefined hist v && !naiveDropped hist v then some (op :: hist) else none
  | .consumeUnique v => if decide (v < n) && naiveDefined hist v && !naiveDropped hist v && naiveUnique hist v then some (op :: hist) else none
  | .dropVal v => if decide (v < n) && naiveDefined hist v && !naiveDropped hist v then some (op :: hist) else none
  | .childCapture moved captures =>
      match naiveDropBatch n hist [] moved with
      | none => none
      | some _ =>
          if captures.all (fun c => decide (c < n) && (memNat moved c || (naiveDefined hist c && !(naiveDropped hist c || memNat moved c))))
          then some (op :: hist) else none

def verifyOpsNaive (n : Nat) (hist : List RcCertOp) : List RcCertOp → Option (List RcCertOp)
  | [] => some hist | op :: r => match verifyOpNaive n hist op with | none => none | some h' => verifyOpsNaive n h' r
def verifyRegionNaive (n : Nat) (reg : RegionTrace) : Bool :=
  match verifyOpsNaive n [] reg.ops with
  | none => false
  | some hist => match naiveDropBatch n hist [] reg.results with
      | none => false | some retSeen => (naiveDefinedVals hist).all (fun v => naiveDropped hist v || memNat retSeen v)
/-- Reference `O(N^2)` verifier scanning all prior ops and moved sets per step. -/
def verifyNaive (g : RegionGraph) : Bool := g.regions.all (verifyRegionNaive g.numVals)

/-- Reusable `O(N)` timestamp-indexed sparse-table state across all regions. -/
structure LinearState where
  live    : StampSet
  drop    : StampSet
  unique  : StampSet
  moved   : StampSet
  touched : List Nat
  deriving DecidableEq, Repr

def LinearState.init (n : Nat) : LinearState :=
  { live := StampSet.init n, drop := StampSet.init n, unique := StampSet.init n, moved := StampSet.init n, touched := [] }
def LinearState.resetRegion (st : LinearState) : LinearState :=
  { live := st.live.bump, drop := st.drop.bump, unique := st.unique.bump, moved := st.moved, touched := [] }
def LinearState.inv (st : LinearState) (n : Nat) : Prop :=
  st.live.inv n ∧ st.drop.inv n ∧ st.unique.inv n ∧ st.moved.inv n

def linearDropBatch (n : Nat) (live drop : StampSet) : List Nat → Option StampSet
  | [] => some drop
  | v :: vs => if decide (v < n) && live.has v && !drop.has v then linearDropBatch n live (drop.insert v) vs else none

def verifyOpWith (bumpMoved : StampSet → StampSet) (n : Nat) (st : LinearState) (op : RcCertOp) : Option LinearState :=
  match op with
  | .defVal v isUnique =>
      if decide (v < n) && !st.live.has v then
        some { st with live := st.live.insert v, unique := if isUnique then st.unique.insert v else st.unique, touched := v :: st.touched }
      else none
  | .borrowUse v => if decide (v < n) && st.live.has v && !st.drop.has v then some st else none
  | .consumeUnique v => if decide (v < n) && st.live.has v && !st.drop.has v && st.unique.has v then some { st with drop := st.drop.insert v } else none
  | .dropVal v => if decide (v < n) && st.live.has v && !st.drop.has v then some { st with drop := st.drop.insert v } else none
  | .childCapture moved captures =>
      match linearDropBatch n st.live st.drop moved with
      | none => none
      | some drop' =>
          let moved' := (bumpMoved st.moved).markAll moved
          if captures.all (fun c => decide (c < n) && (moved'.has c || (st.live.has c && !drop'.has c)))
          then some { st with drop := drop', moved := moved' } else none

def verifyOpsWith (bumpMoved : StampSet → StampSet) (n : Nat) (st : LinearState) : List RcCertOp → Option LinearState
  | [] => some st | op :: r => match verifyOpWith bumpMoved n st op with | none => none | some s' => verifyOpsWith bumpMoved n s' r
def verifyRegionWith (bumpMoved : StampSet → StampSet) (n : Nat) (st : LinearState) (reg : RegionTrace) : Option LinearState :=
  match verifyOpsWith bumpMoved n st.resetRegion reg.ops with
  | none => none
  | some st1 => match linearDropBatch n st1.live st1.drop reg.results with
      | none => none | some dropF => if st1.touched.all (fun v => dropF.has v) then some { st1 with drop := dropF } else none
def verifyRegionsWith (bumpMoved : StampSet → StampSet) (n : Nat) (st : LinearState) : List RegionTrace → Option LinearState
  | [] => some st | reg :: r => match verifyRegionWith bumpMoved n st reg with | none => none | some s' => verifyRegionsWith bumpMoved n s' r
def verifyOpLinear := verifyOpWith StampSet.bump
/-- Linear `O(V + E)` timestamp-indexed sparse-table combined-cert & RC-plan verifier. -/
def verifyTimestampLinear (g : RegionGraph) : Bool :=
  (verifyRegionsWith StampSet.bump g.numVals (LinearState.init g.numVals) g.regions).isSome

/-! ## Section 3: Monotonicity Invariant & Exact Equivalence Proofs -/

/-- Theorem 4: Every linear verifier step preserves `∀ x ∈ st, x ≤ curStamp` (and table
    length `n`) while keeping all `curStamp` counters monotonically non-decreasing. -/
theorem stamp_monotonic_preserves_invariant (n : Nat) (st st' : LinearState) (op : RcCertOp)
    (hInv : st.inv n) (hStep : verifyOpLinear n st op = some st') :
    st'.inv n ∧ st.live.curStamp ≤ st'.live.curStamp ∧ st.drop.curStamp ≤ st'.drop.curStamp ∧
    st.unique.curStamp ≤ st'.unique.curStamp ∧ st.moved.curStamp ≤ st'.moved.curStamp := by
  have hBatch : ∀ (live drop drop' : StampSet) (vs : List Nat),
      drop.inv n → linearDropBatch n live drop vs = some drop' → drop'.inv n ∧ drop'.curStamp = drop.curStamp := by
    intro live drop drop' vs hD hR; induction vs generalizing drop with
    | nil => cases hR; exact ⟨hD, rfl⟩
    | cons v vs ih => unfold linearDropBatch at hR; split at hR; exact ih (drop.insert v) ((stampSet_ops_props drop n v).2.2.1 hD) hR; cases hR
  rcases hInv with ⟨hL, hD, hU, hM⟩; unfold verifyOpLinear verifyOpWith at hStep
  cases op with
  | defVal v isUnique =>
      dsimp only at hStep; split at hStep <;> cases hStep
      have hU' : (if isUnique then st.unique.insert v else st.unique).inv n := by cases isUnique with | false => exact hU | true => exact (stampSet_ops_props st.unique n v).2.2.1 hU
      have hUc : st.unique.curStamp ≤ (if isUnique then st.unique.insert v else st.unique).curStamp := by cases isUnique <;> exact Nat.le_refl _
      exact ⟨⟨(stampSet_ops_props st.live n v).2.2.1 hL, hD, hU', hM⟩, Nat.le_refl _, Nat.le_refl _, hUc, Nat.le_refl _⟩
  | borrowUse v => dsimp only at hStep; split at hStep <;> cases hStep; exact ⟨⟨hL, hD, hU, hM⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | consumeUnique v => dsimp only at hStep; split at hStep <;> cases hStep; exact ⟨⟨hL, (stampSet_ops_props st.drop n v).2.2.1 hD, hU, hM⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | dropVal v => dsimp only at hStep; split at hStep <;> cases hStep; exact ⟨⟨hL, (stampSet_ops_props st.drop n v).2.2.1 hD, hU, hM⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | childCapture moved captures =>
      dsimp only at hStep; cases hd : linearDropBatch n st.live st.drop moved with
      | none => rw [hd] at hStep; cases hStep
      | some drop' =>
          rw [hd] at hStep; dsimp only at hStep; have ⟨hD', hDc⟩ := hBatch st.live st.drop drop' moved hD hd
          split at hStep <;> cases hStep
          have hMb := (stampSet_ops_props st.moved n 0).2.1 hM
          have ⟨hMl, hMbd⟩ := markStamps_inv st.moved.stamp (st.moved.curStamp + 1) (st.moved.curStamp + 1) moved hMb.2 (Nat.le_refl _)
          exact ⟨⟨hL, hD', hU, ⟨hMl.trans hMb.1, hMbd⟩⟩, Nat.le_refl _, hDc ▸ Nat.le_refl _, Nat.le_refl _, Nat.le_succ _⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.stamp_monotonic_preserves_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.stamp_monotonic_preserves_invariant

def StateSync (n : Nat) (hist : List RcCertOp) (st : LinearState) : Prop :=
  st.inv n ∧ st.touched = naiveDefinedVals hist ∧ (∀ v, st.live.has v = naiveDefined hist v) ∧
  (∀ v, st.drop.has v = naiveDropped hist v) ∧ (∀ v, st.unique.has v = naiveUnique hist v)

theorem list_all_congr {α : Type} (xs : List α) (p q : α → Bool) (h : ∀ x, p x = q x) : xs.all p = xs.all q := by
  induction xs with | nil => rfl | cons a tl ih => simp only [List.all_cons, h a, ih]
/-- info: 'ZedVerify.VerifyCombinedCertLinear.list_all_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.list_all_congr

theorem linearDropBatch_equiv_naiveDropBatch (n : Nat) (hist : List RcCertOp)
    (live drop : StampSet) (seen vs : List Nat) (hDropInv : drop.inv n)
    (hLive : ∀ w, live.has w = naiveDefined hist w)
    (hDrop : ∀ w, drop.has w = (naiveDropped hist w || memNat seen w)) :
    (linearDropBatch n live drop vs = none ∧ naiveDropBatch n hist seen vs = none) ∨
    (∃ drop' seen', linearDropBatch n live drop vs = some drop' ∧ naiveDropBatch n hist seen vs = some seen' ∧
      drop'.inv n ∧ (∀ u ∈ vs, u < n) ∧ (∀ w, drop'.has w = (naiveDropped hist w || memNat seen' w)) ∧
      (∀ w, memNat seen' w = (memNat vs w || memNat seen w))) := by
  induction vs generalizing drop seen with
  | nil => exact Or.inr ⟨drop, seen, rfl, rfl, hDropInv, (fun _ h => nomatch h), hDrop, (fun _ => rfl)⟩
  | cons v vs ih =>
      unfold linearDropBatch naiveDropBatch; rw [hLive v, hDrop v]
      cases hg : (decide (v < n) && naiveDefined hist v && !(naiveDropped hist v || memNat seen v))
      · exact Or.inl ⟨rfl, rfl⟩
      · have hv : v < n := of_decide_eq_true (by cases hd : decide (v < n); (· rw [hd] at hg; cases hg); rfl)
        have hDrop' : ∀ w, (drop.insert v).has w = (naiveDropped hist w || memNat (v :: seen) w) := fun w => by
          rw [(stampSet_ops_props drop n v).2.2.2 (hDropInv.1.symm ▸ hv) w, hDrop w]
          change ((v == w) || (naiveDropped hist w || memNat seen w)) = (naiveDropped hist w || ((v == w) || memNat seen w))
          cases (v == w) <;> cases naiveDropped hist w <;> cases memNat seen w <;> rfl
        rcases ih (drop.insert v) (v :: seen) ((stampSet_ops_props drop n v).2.2.1 hDropInv) hDrop' with
          ⟨hl, hn⟩ | ⟨drop', seen', hl, hn, hinv', hlt, hhas', hmem'⟩
        · exact Or.inl ⟨hl, hn⟩
        · refine Or.inr ⟨drop', seen', hl, hn, hinv', (fun u hu => by cases hu with | head => exact hv | tail _ h => exact hlt u h), hhas', fun w => ?_⟩
          rw [hmem' w]; change (memNat vs w || ((v == w) || memNat seen w)) = (((v == w) || memNat vs w) || memNat seen w)
          cases (v == w) <;> cases memNat vs w <;> cases memNat seen w <;> rfl
/-- info: 'ZedVerify.VerifyCombinedCertLinear.linearDropBatch_equiv_naiveDropBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.linearDropBatch_equiv_naiveDropBatch

theorem verifyOpLinear_equiv_naive (n : Nat) (hist : List RcCertOp) (st : LinearState) (op : RcCertOp)
    (hSync : StateSync n hist st) :
    (verifyOpWith StampSet.bump n st op = none ∧ verifyOpNaive n hist op = none) ∨
    (∃ st' hist', verifyOpWith StampSet.bump n st op = some st' ∧ verifyOpNaive n hist op = some hist' ∧ StateSync n hist' st') := by
  rcases hSync with ⟨⟨hLi, hDi, hUi, hMi⟩, hT, hL, hD, hU⟩
  cases op with
  | defVal v isUnique =>
      dsimp only [verifyOpWith, verifyOpNaive]; rw [hL v]
      cases hc : (decide (v < n) && !naiveDefined hist v)
      · exact Or.inl ⟨rfl, rfl⟩
      · have hv : v < n := of_decide_eq_true (by cases hd : decide (v < n); (· rw [hd] at hc; cases hc); rfl)
        refine Or.inr ⟨_, _, rfl, rfl, ⟨(stampSet_ops_props st.live n v).2.2.1 hLi, hDi, ?_, hMi⟩,
          by simp only [naiveDefinedVals, hT], (fun w => by rw [(stampSet_ops_props st.live n v).2.2.2 (hLi.1.symm ▸ hv) w, hL w]; rfl), hD, ?_⟩
        · cases isUnique with | false => exact hUi | true => exact (stampSet_ops_props st.unique n v).2.2.1 hUi
        · intro w; cases isUnique
          · simp only [Bool.false_eq_true, ↓reduceIte, naiveUnique, Bool.false_and, Bool.false_or]; exact hU w
          · simp only [↓reduceIte, naiveUnique, Bool.true_and]; rw [(stampSet_ops_props st.unique n v).2.2.2 (hUi.1.symm ▸ hv) w, hU w]
  | borrowUse v =>
      dsimp only [verifyOpWith, verifyOpNaive]; rw [hL v, hD v]
      cases (decide (v < n) && naiveDefined hist v && !naiveDropped hist v)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨st, _, rfl, rfl, ⟨hLi, hDi, hUi, hMi⟩, hT, hL, hD, hU⟩
  | consumeUnique v =>
      dsimp only [verifyOpWith, verifyOpNaive]; rw [hL v, hD v, hU v]
      cases hc : (decide (v < n) && naiveDefined hist v && !naiveDropped hist v && naiveUnique hist v)
      · exact Or.inl ⟨rfl, rfl⟩
      · have hv : v < n := of_decide_eq_true (by cases hd : decide (v < n); (· rw [hd] at hc; cases hc); rfl)
        exact Or.inr ⟨_, _, rfl, rfl, ⟨hLi, (stampSet_ops_props st.drop n v).2.2.1 hDi, hUi, hMi⟩, hT, hL,
          (fun w => by rw [(stampSet_ops_props st.drop n v).2.2.2 (hDi.1.symm ▸ hv) w, hD w]; rfl), hU⟩
  | dropVal v =>
      dsimp only [verifyOpWith, verifyOpNaive]; rw [hL v, hD v]
      cases hc : (decide (v < n) && naiveDefined hist v && !naiveDropped hist v)
      · exact Or.inl ⟨rfl, rfl⟩
      · have hv : v < n := of_decide_eq_true (by cases hd : decide (v < n); (· rw [hd] at hc; cases hc); rfl)
        exact Or.inr ⟨_, _, rfl, rfl, ⟨hLi, (stampSet_ops_props st.drop n v).2.2.1 hDi, hUi, hMi⟩, hT, hL,
          (fun w => by rw [(stampSet_ops_props st.drop n v).2.2.2 (hDi.1.symm ▸ hv) w, hD w]; rfl), hU⟩
  | childCapture moved captures =>
      dsimp only [verifyOpWith, verifyOpNaive]
      rcases linearDropBatch_equiv_naiveDropBatch n hist st.live st.drop [] moved hDi hL (fun w => by rw [hD w]; exact (Bool.or_false _).symm) with
        ⟨hl, hn⟩ | ⟨drop', seen', hl, hn, hDi', hlt, hhas', hmem'⟩
      · rw [hl, hn]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hl, hn]; dsimp only
        have hDropEq : ∀ w, drop'.has w = (naiveDropped hist w || memNat moved w) := fun w => by rw [hhas' w, hmem' w]; exact congrArg _ (Bool.or_false _)
        let moved' := st.moved.bump.markAll moved
        have hMovedEq : ∀ w, moved'.has w = memNat moved w := fun w => by
          have hiff : moved'.has w = true ↔ w ∈ moved :=
            stamp_set_iff_mem st.moved.stamp st.moved.curStamp moved w hMi.2 (fun u hu => hMi.1.symm ▸ hlt u hu)
          cases hm1 : moved'.has w <;> cases hm2 : memNat moved w
          · rfl
          · have ht := hiff.mpr ((memNat_iff_mem moved w).mp hm2); rw [hm1] at ht; cases ht
          · have ht := (memNat_iff_mem moved w).mpr (hiff.mp hm1); rw [hm2] at ht; cases ht
          · rfl
        have hCapsEq := list_all_congr captures
          (fun c => decide (c < n) && (moved'.has c || (st.live.has c && !drop'.has c)))
          (fun c => decide (c < n) && (memNat moved c || (naiveDefined hist c && !(naiveDropped hist c || memNat moved c))))
          (fun c => by rw [hMovedEq c, hL c, hDropEq c])
        change (if captures.all (fun c => decide (c < n) && (moved'.has c || (st.live.has c && !drop'.has c)))
                then some { st with drop := drop', moved := moved' } else none) = none ∧ _ ∨ _
        rw [hCapsEq]
        cases captures.all (fun c => decide (c < n) && (memNat moved c || (naiveDefined hist c && !(naiveDropped hist c || memNat moved c))))
        · exact Or.inl ⟨rfl, rfl⟩
        · have hMb := (stampSet_ops_props st.moved n 0).2.1 hMi
          have ⟨hMl, hMbd⟩ := markStamps_inv st.moved.stamp (st.moved.curStamp + 1) (st.moved.curStamp + 1) moved hMb.2 (Nat.le_refl _)
          exact Or.inr ⟨_, _, rfl, rfl, ⟨hLi, hDi', hUi, ⟨hMl.trans hMb.1, hMbd⟩⟩, hT, hL,
            (fun w => by unfold naiveDropped; rw [hDropEq w, Bool.or_comm]), hU⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.verifyOpLinear_equiv_naive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.verifyOpLinear_equiv_naive

theorem verifyRegionLinear_equiv_naive (n : Nat) (st : LinearState) (reg : RegionTrace) (hInv : st.inv n) :
    (verifyRegionWith StampSet.bump n st reg = none ∧ verifyRegionNaive n reg = false) ∨
    (∃ st', verifyRegionWith StampSet.bump n st reg = some st' ∧ verifyRegionNaive n reg = true ∧ st'.inv n) := by
  have hOps : ∀ (ops : List RcCertOp) (hist : List RcCertOp) (s : LinearState), StateSync n hist s →
      (verifyOpsWith StampSet.bump n s ops = none ∧ verifyOpsNaive n hist ops = none) ∨
      (∃ s' h', verifyOpsWith StampSet.bump n s ops = some s' ∧ verifyOpsNaive n hist ops = some h' ∧ StateSync n h' s') := by
    intro ops; induction ops with
    | nil => intro hist s hS; exact Or.inr ⟨s, hist, rfl, rfl, hS⟩
    | cons op rest ih => intro hist s hS; unfold verifyOpsWith verifyOpsNaive; rcases verifyOpLinear_equiv_naive n hist s op hS with ⟨hl, hn⟩ | ⟨s1, h1, hl, hn, hS1⟩; (· rw [hl, hn]; exact Or.inl ⟨rfl, rfl⟩); (· rw [hl, hn]; exact ih h1 s1 hS1)
  rcases hInv with ⟨hLi, hDi, hUi, hMi⟩
  have hSync0 : StateSync n [] st.resetRegion :=
    ⟨⟨(stampSet_ops_props st.live n 0).2.1 hLi, (stampSet_ops_props st.drop n 0).2.1 hDi, (stampSet_ops_props st.unique n 0).2.1 hUi, hMi⟩, rfl,
     fun v => stamp_fresh_after_bump st.live.stamp st.live.curStamp v hLi.2,
     fun v => stamp_fresh_after_bump st.drop.stamp st.drop.curStamp v hDi.2,
     fun v => stamp_fresh_after_bump st.unique.stamp st.unique.curStamp v hUi.2⟩
  unfold verifyRegionWith verifyRegionNaive
  rcases hOps reg.ops [] st.resetRegion hSync0 with ⟨hl, hn⟩ | ⟨st1, hist1, hl, hn, hSync1⟩
  · rw [hl, hn]; exact Or.inl ⟨rfl, rfl⟩
  · rw [hl, hn]; dsimp only
    rcases hSync1 with ⟨⟨hL1, hD1, hU1, hM1⟩, hT1, hLhas, hDhas, _⟩
    rcases linearDropBatch_equiv_naiveDropBatch n hist1 st1.live st1.drop [] reg.results hD1 hLhas (fun w => by rw [hDhas w]; exact (Bool.or_false _).symm) with
      ⟨hlb, hnb⟩ | ⟨dropF, retSeen, hlb, hnb, hDFi, _, hDFhas, _⟩
    · rw [hlb, hnb]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hlb, hnb]; dsimp only
      have hLeak : st1.touched.all (fun v => dropF.has v) = (naiveDefinedVals hist1).all (fun v => naiveDropped hist1 v || memNat retSeen v) := by rw [hT1]; exact list_all_congr _ _ _ hDFhas
      rw [hLeak]
      cases (naiveDefinedVals hist1).all (fun v => naiveDropped hist1 v || memNat retSeen v)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨{ st1 with drop := dropF }, rfl, rfl, ⟨hL1, hDFi, hU1, hM1⟩⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.verifyRegionLinear_equiv_naive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.verifyRegionLinear_equiv_naive

/-- Theorem 3: End-to-end equivalence — `verifyTimestampLinear` (`O(V + E)`) accepts and
    rejects the exact same ZIR region graphs as `verifyNaive` (`O(V^2)`). -/
theorem verifyTimestampLinear_equiv_verifyNaive (g : RegionGraph) :
    verifyTimestampLinear g = verifyNaive g := by
  have hRegs : ∀ (regs : List RegionTrace) (st : LinearState), st.inv g.numVals →
      (verifyRegionsWith StampSet.bump g.numVals st regs).isSome = regs.all (verifyRegionNaive g.numVals) := by
    intro regs; induction regs with
    | nil => intro _ _; rfl
    | cons reg rest ih => intro st hI; unfold verifyRegionsWith; simp only [List.all_cons]; rcases verifyRegionLinear_equiv_naive g.numVals st reg hI with ⟨hl, hn⟩ | ⟨st', hl, hn, hI'⟩; (· rw [hl, hn]; rfl); (· rw [hl, hn]; exact ih st' hI')
  have h0 := (stampSet_ops_props (StampSet.init g.numVals) g.numVals 0).1
  exact hRegs g.regions (LinearState.init g.numVals) ⟨h0, h0, h0, h0⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.verifyTimestampLinear_equiv_verifyNaive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.verifyTimestampLinear_equiv_verifyNaive

/-! ## Section 4: Positive Control & Fail-Closed Negative Controls -/

def buggyBumpUnbumped (m : StampSet) : StampSet := { m with curStamp := if m.curStamp == 0 then 1 else m.curStamp }
def wrapBump (bound cur : Nat) : Nat := if cur + 1 < bound then cur + 1 else 1
def buggyVerifyUnbumped (g : RegionGraph) : Bool := (verifyRegionsWith buggyBumpUnbumped g.numVals (LinearState.init g.numVals) g.regions).isSome
def buggyVerifyWrapStamp (bound : Nat) (g : RegionGraph) : Bool := (verifyRegionsWith (fun m => { m with curStamp := wrapBump bound m.curStamp }) g.numVals (LinearState.init g.numVals) g.regions).isSome

def posMultiRegionGraph : RegionGraph :=
  { numVals := 3, regions :=
      [ { ops := [.defVal 0 true, .borrowUse 0, .consumeUnique 0, .defVal 1 false, .defVal 2 false, .childCapture [1] [1, 2]], results := [2] },
        { ops := [.defVal 0 false, .defVal 1 true, .borrowUse 1, .consumeUnique 1, .dropVal 0], results := [] } ] }
theorem pos_ctrl_multi_region_rc_cert_accepted :
    verifyTimestampLinear posMultiRegionGraph = true ∧ verifyNaive posMultiRegionGraph = true := ⟨rfl, rfl⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.pos_ctrl_multi_region_rc_cert_accepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.pos_ctrl_multi_region_rc_cert_accepted

/-- Negative Control 1: Unbumped `curStamp` causes stale collision & unsound UAD accept. -/
theorem neg_ctrl_unbumped_stamp_false_positive :
    let stUnbumped := markStamps (markStamps [0] 1 [0]) 1 []
    let uadGraph : RegionGraph := { numVals := 1, regions := [{ ops := [.defVal 0 false, .childCapture [0] [0], .childCapture [] [0]], results := [] }] }
    hasStamp stUnbumped 1 0 = true ∧ (0 ∉ ([] : List Nat)) ∧
    verifyNaive uadGraph = false ∧ verifyTimestampLinear uadGraph = false ∧
    buggyVerifyUnbumped uadGraph = true := ⟨rfl, (fun h => nomatch h), rfl, rfl, rfl⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.neg_ctrl_unbumped_stamp_false_positive' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.neg_ctrl_unbumped_stamp_false_positive

/-- Negative Control 2: Wrapping `curStamp` (`wrapBump 3 2 = 1`) collides with live stamp `1`. -/
theorem neg_ctrl_overflow_wrap_collision :
    let st2 := markStamps (markStamps [0, 0] 1 [0]) 2 [1]
    let wrapGraph : RegionGraph := { numVals := 2, regions := [{ ops := [.defVal 0 false, .defVal 1 false, .childCapture [0] [0], .childCapture [1] [1], .childCapture [] [0]], results := [] }] }
    wrapBump 3 2 = 1 ∧ hasStamp st2 (wrapBump 3 2) 0 = true ∧ (0 ∉ ([] : List Nat)) ∧
    verifyNaive wrapGraph = false ∧ verifyTimestampLinear wrapGraph = false ∧
    buggyVerifyWrapStamp 3 wrapGraph = true := ⟨rfl, rfl, (fun h => nomatch h), rfl, rfl, rfl⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.neg_ctrl_overflow_wrap_collision' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.neg_ctrl_overflow_wrap_collision

/-- Negative Control 3: Double-free, unique double-consume, forged unique, and leak fail closed. -/
theorem neg_ctrl_rc_and_unique_violations_rejected :
    let doubleFree : RegionGraph := { numVals := 1, regions := [{ ops := [.defVal 0 false, .dropVal 0, .dropVal 0], results := [] }] }
    let doubleUniq : RegionGraph := { numVals := 1, regions := [{ ops := [.defVal 0 true, .consumeUnique 0, .consumeUnique 0], results := [] }] }
    let forgedUniq : RegionGraph := { numVals := 1, regions := [{ ops := [.defVal 0 false, .consumeUnique 0], results := [] }] }
    let memLeak    : RegionGraph := { numVals := 1, regions := [{ ops := [.defVal 0 false], results := [] }] }
    verifyTimestampLinear doubleFree = false ∧ verifyNaive doubleFree = false ∧
    verifyTimestampLinear doubleUniq = false ∧ verifyNaive doubleUniq = false ∧
    verifyTimestampLinear forgedUniq = false ∧ verifyNaive forgedUniq = false ∧
    verifyTimestampLinear memLeak = false ∧ verifyNaive memLeak = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- info: 'ZedVerify.VerifyCombinedCertLinear.neg_ctrl_rc_and_unique_violations_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.VerifyCombinedCertLinear.neg_ctrl_rc_and_unique_violations_rejected

end ZedVerify.VerifyCombinedCertLinear
