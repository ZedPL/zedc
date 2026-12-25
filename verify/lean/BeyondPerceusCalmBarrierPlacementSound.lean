/-
  Beyond-Perceus Wave 44 — Complete-CALM Monotone-Cone Barrier Placement Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusCalmBarrierPlacementSound.lean

  Zero-trust, pure Lean 4.36 formalization proving soundness of Complete-CALM
  monotone-cone barrier elimination (`pen` vs `commitment` lanes):
    - Monotone operators (`.where`, `.map`, join-semilattice reducers, `card >= k`)
      stay in the coordination-free `pen` lane and converge without epoch barriers.
    - Absence-sensitive operators (`.all`, `card == k`, `else #notFound`) require
      `commitment`-lane epoch barriers to prevent premature retractable answers.
    - Three concrete negative-control counterexamples show why omitting the epoch
      barrier on `.all`, `== k`, or `else #notFound` breaks soundness.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusCalmBarrierPlacementSound.lean
-/

namespace ZedVerify.BeyondPerceusCalmBarrierPlacementSound

/-! ## Section 1: Finite Bag/Set Order, Dedup Cardinality, and Join-Semilattices -/

/-- Subset relation on finite `Nat` message bags (prefix vs. complete arrivals). -/
def SubSet (xs ys : List Nat) : Prop := ∀ x, x ∈ xs → x ∈ ys

/-- Set equivalence on finite `Nat` message bags (reordering and duplication). -/
def SetEq (xs ys : List Nat) : Prop := ∀ x, x ∈ xs ↔ x ∈ ys

theorem setEq_to_subSet_left {xs ys : List Nat} (h : SetEq xs ys) : SubSet xs ys :=
  fun x hx => (h x).mp hx

theorem setEq_to_subSet_right {xs ys : List Nat} (h : SetEq xs ys) : SubSet ys xs :=
  fun x hx => (h x).mpr hx

/-- Deduplicate a list while preserving membership (exact set cardinality). -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- Distinct-element cardinality of a message bag. -/
def bagCard (xs : List Nat) : Nat := (dedup xs).length

theorem mem_dedup {x : Nat} : ∀ {xs : List Nat}, x ∈ dedup xs ↔ x ∈ xs
  | [] => Iff.rfl
  | y :: ys => by
      by_cases h : y ∈ ys
      · simp only [dedup, h, ↓reduceIte]
        constructor
        · intro hx; exact List.mem_cons_of_mem y (mem_dedup.mp hx)
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact mem_dedup.mpr h
          · exact mem_dedup.mpr hmem
      · simp only [dedup, h, ↓reduceIte, List.mem_cons, mem_dedup]

theorem nodup_dedup : ∀ xs : List Nat, (dedup xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
      by_cases h : y ∈ ys
      · simp only [dedup, h, ↓reduceIte]; exact nodup_dedup ys
      · simp only [dedup, h, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun hy => h (mem_dedup.mp hy), nodup_dedup ys⟩

/-- Remove one copy of `a` from a list. -/
def removeNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeNat a xs

theorem mem_removeNat_of_ne {a b : Nat} {xs : List Nat} (hne : b ≠ a) (hb : b ∈ xs) :
    b ∈ removeNat a xs := by
  induction xs with
  | nil => cases hb
  | cons x xs ih =>
      rcases List.mem_cons.mp hb with rfl | hmem
      · simp only [removeNat, hne, ↓reduceIte]; exact List.mem_cons_self
      · by_cases hx : x = a
        · simp only [removeNat, hx, ↓reduceIte]; exact hmem
        · simp only [removeNat, hx, ↓reduceIte]; exact List.mem_cons_of_mem x (ih hmem)

theorem length_removeNat_of_mem {a : Nat} : ∀ {xs : List Nat}, a ∈ xs →
    (removeNat a xs).length + 1 = xs.length
  | [], h => by cases h
  | x :: xs, h => by
      by_cases hx : x = a
      · simp only [removeNat, hx, ↓reduceIte, List.length_cons]
      · simp only [removeNat, hx, ↓reduceIte, List.length_cons]
        rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hx
        · have := length_removeNat_of_mem hmem; omega

theorem nodup_length_le_of_subset : ∀ {xs ys : List Nat},
    xs.Nodup → SubSet xs ys → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      rcases List.nodup_cons.mp hnd with ⟨hx_not_in, hnd_xs⟩
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : SubSet xs (removeNat x ys) := fun b hb =>
        mem_removeNat_of_ne (fun h => hx_not_in (h ▸ hb)) (hsub b (List.mem_cons_of_mem x hb))
      have hlen_rec := nodup_length_le_of_subset hnd_xs hsub'
      have hlen_rem := length_removeNat_of_mem hx_ys
      simp only [List.length_cons]; omega

/-- **Theorem 1 (`bagCard_monotone`)**: Distinct-element cardinality is monotone in `SubSet`. -/
theorem bagCard_monotone {xs ys : List Nat} (h : SubSet xs ys) :
    bagCard xs ≤ bagCard ys :=
  nodup_length_le_of_subset (nodup_dedup xs) fun x hx =>
    mem_dedup.mpr (h x (mem_dedup.mp hx))

/-- **Theorem 2 (`bagCard_setEq`)**: Distinct-element cardinality is invariant under `SetEq`. -/
theorem bagCard_setEq {xs ys : List Nat} (h : SetEq xs ys) :
    bagCard xs = bagCard ys :=
  Nat.le_antisymm
    (bagCard_monotone (setEq_to_subSet_left h))
    (bagCard_monotone (setEq_to_subSet_right h))

/-- Bounded join-semilattice algebraic interface (models Zed CALM reducers). -/
structure JoinSemilattice (L : Type) where
  bot : L
  join : L → L → L
  le : L → L → Prop
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_comm : ∀ a b, join a b = join b a
  join_idem : ∀ a, join a a = a
  join_bot_left : ∀ a, join bot a = a
  le_iff_join : ∀ a b, le a b ↔ join a b = b

/-- Concrete `MaxNat` join-semilattice (`bot = 0`, `join = Nat.max`). -/
def maxNatLattice : JoinSemilattice Nat where
  bot := 0
  join := Nat.max
  le := (· ≤ ·)
  join_assoc := Nat.max_assoc
  join_comm := Nat.max_comm
  join_idem := Nat.max_self
  join_bot_left := Nat.zero_max
  le_iff_join := fun a b =>
    ⟨fun h => Nat.max_eq_right h, fun h => by rw [← h]; exact Nat.le_max_left a b⟩

/-- Semilattice join reduction over a finite bag of elements. -/
def foldJoin {L : Type} (S : JoinSemilattice L) (f : Nat → L) : List Nat → L
  | [] => S.bot
  | x :: xs => S.join (f x) (foldJoin S f xs)

theorem join_le_of_mem {L : Type} (S : JoinSemilattice L) (f : Nat → L)
    {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    S.join (f x) (foldJoin S f xs) = foldJoin S f xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [foldJoin]
      rcases List.mem_cons.mp hx with rfl | hmem
      · rw [← S.join_assoc, S.join_idem]
      · rw [← S.join_assoc, S.join_comm (f x) (f y), S.join_assoc, ih hmem]

/-- **Theorem 3 (`join_semilattice_fold_monotone`)**:
    Any semilattice join reducer is monotone under growing arrivals (`SubSet`). -/
theorem join_semilattice_fold_monotone {L : Type} (S : JoinSemilattice L) (f : Nat → L)
    {xs ys : List Nat} (hsub : SubSet xs ys) :
    S.le (foldJoin S f xs) (foldJoin S f ys) := by
  rw [S.le_iff_join]
  induction xs with
  | nil => exact S.join_bot_left _
  | cons x xs ih =>
      have hx : x ∈ ys := hsub x List.mem_cons_self
      have hxs : SubSet xs ys := fun z hz => hsub z (List.mem_cons_of_mem x hz)
      simp only [foldJoin]
      rw [S.join_assoc, ih hxs, join_le_of_mem S f hx]

/-- **Theorem 4 (`join_semilattice_fold_convergent`)**:
    Any semilattice join reducer converges to the exact same value across all
    reordered or duplicated message deliveries (`SetEq`) with zero coordination. -/
theorem join_semilattice_fold_convergent {L : Type} (S : JoinSemilattice L) (f : Nat → L)
    {xs ys : List Nat} (heq : SetEq xs ys) :
    foldJoin S f xs = foldJoin S f ys := by
  have h1 := (S.le_iff_join _ _).mp (join_semilattice_fold_monotone S f (setEq_to_subSet_left heq))
  have h2 := (S.le_iff_join _ _).mp (join_semilattice_fold_monotone S f (setEq_to_subSet_right heq))
  rw [← h2, S.join_comm, h1]

/-! ## Section 2: Complete-CALM Lanes, Operators, and Barrier Semantics -/

/-- Complete-CALM execution lanes: coordination-free `pen` vs. barriered `commitment`. -/
inductive CalmLane where
  | pen
  | commitment
  deriving DecidableEq, Repr

/-- Monotone-cone bag-to-bag stage transforms (`.where` and `.map`). -/
inductive StageOp where
  | whereOp (p : Nat → Bool)
  | mapOp (f : Nat → Nat)

/-- Full operator set covering monotone `pen` ops and absence-sensitive `commitment` ops. -/
inductive CalmOp where
  | whereOp (p : Nat → Bool)
  | mapOp (f : Nat → Nat)
  | joinMax (f : Nat → Nat)
  | thresholdCard (k : Nat)
  | allOp (p : Nat → Bool)
  | exactCard (k : Nat)
  | lookupElseNotFound (key : Nat)

/-- Lane classifier assigning monotone operators to `pen` and absence operators to `commitment`. -/
def opLane : CalmOp → CalmLane
  | .whereOp _            => .pen
  | .mapOp _              => .pen
  | .joinMax _            => .pen
  | .thresholdCard _      => .pen
  | .allOp _              => .commitment
  | .exactCard _          => .commitment
  | .lookupElseNotFound _ => .commitment

/-- Complete-CALM barrier predicate: only `commitment`-lane operators require an epoch barrier. -/
def needsBarrier (op : CalmOp) : Bool :=
  match opLane op with
  | .pen        => false
  | .commitment => true

/-- Observable output domain (`notYetFinal` models `#notYetFinal`; `lookupVal none` models
    `else #notFound`). -/
inductive ObsVal where
  | bag (xs : List Nat)
  | natVal (n : Nat)
  | boolVal (b : Bool)
  | lookupVal (found : Option Nat)
  | notYetFinal

/-- Information order on observations (`notYetFinal` is bottom; `#notFound` is NOT
    below `some v` because emitting `#notFound` before epoch closure is retractable). -/
def ObsLe : ObsVal → ObsVal → Prop
  | .notYetFinal, _              => True
  | .bag xs, .bag ys             => SubSet xs ys
  | .natVal a, .natVal b         => a ≤ b
  | .boolVal a, .boolVal b       => (a = true → b = true)
  | .lookupVal a, .lookupVal b   => a = b
  | _, _                         => False

/-- Observational equivalence (`SetEq` on bags, strict equality on scalar/option values). -/
def ObsEq : ObsVal → ObsVal → Prop
  | .bag xs, .bag ys => SetEq xs ys
  | a, b             => a = b

/-- Raw (unbarriered) evaluation of a `CalmOp` on a snapshot bag `xs`. -/
def evalOpRaw (op : CalmOp) (xs : List Nat) : ObsVal :=
  match op with
  | .whereOp p            => .bag (xs.filter p)
  | .mapOp f              => .bag (xs.map f)
  | .joinMax f            => .natVal (foldJoin maxNatLattice f xs)
  | .thresholdCard k      => .boolVal (decide (bagCard xs ≥ k))
  | .allOp p              => .boolVal (xs.all p)
  | .exactCard k          => .boolVal (decide (bagCard xs = k))
  | .lookupElseNotFound k => .lookupVal (if k ∈ xs then some k else none)

/-- Complete-CALM barriered evaluation: `pen` ops run immediately; `commitment` ops yield
    `#notYetFinal` until the epoch barrier closes (`epochClosed = true`). -/
def evalOpBarriered (op : CalmOp) (xs : List Nat) (epochClosed : Bool) : ObsVal :=
  if needsBarrier op && !epochClosed then .notYetFinal else evalOpRaw op xs

/-- Evaluate a single monotone-cone bag transform (`.where` or `.map`). -/
def evalStage (st : StageOp) (xs : List Nat) : List Nat :=
  match st with
  | .whereOp p => xs.filter p
  | .mapOp f   => xs.map f

/-- Evaluate a multi-stage monotone-cone pipeline of `.where`/`.map` operators. -/
def evalCone : List StageOp → List Nat → List Nat
  | [], xs      => xs
  | s :: ss, xs => evalCone ss (evalStage s xs)

/-- Epoch barriers inserted for a monotone-cone pipeline + terminal sink:
    `0` for a `pen` sink, `1` (at the commitment cut) otherwise. -/
def coneBarrierCount (_stages : List StageOp) (sink : CalmOp) : Nat :=
  if needsBarrier sink then 1 else 0

/-! ## Section 3: Monotonicity, Barrier Elimination, and Commitment Soundness -/

theorem filter_subSet (p : Nat → Bool) {xs ys : List Nat} (h : SubSet xs ys) :
    SubSet (xs.filter p) (ys.filter p) := fun x hx => by
  rcases List.mem_filter.mp hx with ⟨hmem, hp⟩
  exact List.mem_filter.mpr ⟨h x hmem, hp⟩

theorem map_subSet (f : Nat → Nat) {xs ys : List Nat} (h : SubSet xs ys) :
    SubSet (xs.map f) (ys.map f) := fun y hy => by
  rcases List.mem_map.mp hy with ⟨x, hmem, rfl⟩
  exact List.mem_map.mpr ⟨x, h x hmem, rfl⟩

theorem evalCone_subSet (stages : List StageOp) {xs ys : List Nat} (h : SubSet xs ys) :
    SubSet (evalCone stages xs) (evalCone stages ys) := by
  induction stages generalizing xs ys with
  | nil => exact h
  | cons s ss ih =>
      apply ih
      cases s with
      | whereOp p => exact filter_subSet p h
      | mapOp f   => exact map_subSet f h

theorem evalCone_setEq (stages : List StageOp) {xs ys : List Nat} (h : SetEq xs ys) :
    SetEq (evalCone stages xs) (evalCone stages ys) := fun x =>
  ⟨evalCone_subSet stages (setEq_to_subSet_left h) x,
   evalCone_subSet stages (setEq_to_subSet_right h) x⟩

/-- **Theorem 5 (`pen_lane_monotone_preservation`)**:
    Every `pen`-lane operator (`.where`, `.map`, semilattice join reducer, `card >= k`)
    preserves `ObsLe` under growing arrival prefixes. -/
theorem pen_lane_monotone_preservation (op : CalmOp) (hpen : opLane op = .pen)
    {xs ys : List Nat} (hsub : SubSet xs ys) :
    ObsLe (evalOpRaw op xs) (evalOpRaw op ys) := by
  cases op with
  | whereOp p => exact filter_subSet p hsub
  | mapOp f => exact map_subSet f hsub
  | joinMax f => exact join_semilattice_fold_monotone maxNatLattice f hsub
  | thresholdCard k =>
      simp only [evalOpRaw, ObsLe, decide_eq_true_eq]
      exact fun hk => Nat.le_trans hk (bagCard_monotone hsub)
  | allOp _ | exactCard _ | lookupElseNotFound _ => cases hpen

/-- **Theorem 6 (`pen_lane_barrier_elimination_convergent`)**:
    Every `pen`-lane operator requires `0` barriers and converges identically across all
    `SetEq` distributed schedules without an epoch barrier. -/
theorem pen_lane_barrier_elimination_convergent (op : CalmOp) (hpen : opLane op = .pen)
    {xs ys : List Nat} (heq : SetEq xs ys) :
    needsBarrier op = false ∧ ObsEq (evalOpBarriered op xs false) (evalOpRaw op ys) := by
  have hnb : needsBarrier op = false := by simp [needsBarrier, hpen]
  refine ⟨hnb, ?_⟩
  simp only [evalOpBarriered, hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases op with
  | whereOp p =>
      intro x; simp only [List.mem_filter]
      exact ⟨fun ⟨hx, hp⟩ => ⟨(heq x).mp hx, hp⟩, fun ⟨hx, hp⟩ => ⟨(heq x).mpr hx, hp⟩⟩
  | mapOp f =>
      intro y; simp only [List.mem_map]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (heq x).mp hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, (heq x).mpr hx, h⟩⟩
  | joinMax f =>
      exact congrArg ObsVal.natVal (join_semilattice_fold_convergent maxNatLattice f heq)
  | thresholdCard k =>
      simp only [evalOpRaw, ObsEq, bagCard_setEq heq]
  | allOp _ | exactCard _ | lookupElseNotFound _ => cases hpen

/-- **Theorem 7 (`monotone_cone_pipeline_sound`)**:
    An arbitrary multi-stage monotone cone of `.where` and `.map` operators feeding a `pen`
    sink needs `0` epoch barriers, preserves `ObsLe` on arrival prefixes, and converges
    identically on all `SetEq` deliveries. -/
theorem monotone_cone_pipeline_sound (stages : List StageOp) (sink : CalmOp)
    (hpen : opLane sink = .pen) {xs ys : List Nat} :
    coneBarrierCount stages sink = 0 ∧
    (SubSet xs ys →
      ObsLe (evalOpBarriered sink (evalCone stages xs) false)
            (evalOpRaw sink (evalCone stages ys))) ∧
    (SetEq xs ys →
      ObsEq (evalOpBarriered sink (evalCone stages xs) false)
            (evalOpRaw sink (evalCone stages ys))) := by
  have hnb : needsBarrier sink = false := by simp [needsBarrier, hpen]
  refine ⟨by simp [coneBarrierCount, hnb], ?_, ?_⟩
  · intro hsub
    simp only [evalOpBarriered, hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact pen_lane_monotone_preservation sink hpen (evalCone_subSet stages hsub)
  · intro heq
    exact (pen_lane_barrier_elimination_convergent sink hpen (evalCone_setEq stages heq)).2

/-- **Theorem 8 (`complete_calm_barrier_placement_sound`)**:
    For EVERY operator (`pen` and `commitment`), Complete-CALM barrier placement:
    (a) never emits a retractable wrong answer before epoch closure (`ObsLe` against final);
    (b) converges to the exact final observation once the epoch barrier closes (`SetEq`). -/
theorem complete_calm_barrier_placement_sound (op : CalmOp) {xs final : List Nat} :
    (SubSet xs final → ObsLe (evalOpBarriered op xs false) (evalOpRaw op final)) ∧
    (SetEq xs final → ObsEq (evalOpBarriered op xs true) (evalOpRaw op final)) := by
  constructor
  · intro hsub
    cases hlane : opLane op with
    | pen =>
        have hnb : needsBarrier op = false := by simp [needsBarrier, hlane]
        simp only [evalOpBarriered, hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact pen_lane_monotone_preservation op hlane hsub
    | commitment =>
        have hnb : needsBarrier op = true := by simp [needsBarrier, hlane]
        simp only [evalOpBarriered, hnb, Bool.not_false, Bool.and_self, ↓reduceIte, ObsLe]
  · intro heq
    simp only [evalOpBarriered, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases op with
    | whereOp p       => exact (pen_lane_barrier_elimination_convergent (.whereOp p) rfl heq).2
    | mapOp f         => exact (pen_lane_barrier_elimination_convergent (.mapOp f) rfl heq).2
    | joinMax f       => exact (pen_lane_barrier_elimination_convergent (.joinMax f) rfl heq).2
    | thresholdCard k => exact (pen_lane_barrier_elimination_convergent (.thresholdCard k) rfl heq).2
    | allOp p =>
        simp only [evalOpRaw, ObsEq]; congr 1
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        exact ⟨fun h x hx => h x ((heq x).mpr hx), fun h x hx => h x ((heq x).mp hx)⟩
    | exactCard k =>
        simp only [evalOpRaw, ObsEq, bagCard_setEq heq]
    | lookupElseNotFound k =>
        simp only [evalOpRaw, ObsEq]
        by_cases hk : k ∈ xs
        · have hk' : k ∈ final := (heq k).mp hk
          simp only [hk, hk', ↓reduceIte]
        · have hk' : k ∉ final := fun h => hk ((heq k).mpr h)
          simp only [hk, hk', ↓reduceIte]

/-! ## Section 4: Concrete Negative Controls (Why Omitting Commitment Barriers Fails) -/

/-- **Negative Control 1 (`neg_ctrl_all_without_barrier_retracts`)**:
    Omitting the epoch barrier on `.all (· < 10)` emits `true` on `[1, 2]` and retracts
    to `false` on `[1, 2, 15]`, violating `ObsLe`. -/
theorem neg_ctrl_all_without_barrier_retracts :
    let op := CalmOp.allOp (fun x => decide (x < 10))
    opLane op = .commitment ∧ needsBarrier op = true ∧ SubSet [1, 2] [1, 2, 15] ∧
    evalOpRaw op [1, 2] = .boolVal true ∧ evalOpRaw op [1, 2, 15] = .boolVal false ∧
    ¬ ObsLe (evalOpRaw op [1, 2]) (evalOpRaw op [1, 2, 15]) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, fun h => by cases (h rfl)⟩
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl <;> simp

/-- **Negative Control 2 (`neg_ctrl_exact_card_without_barrier_retracts`)**:
    Omitting the epoch barrier on `card == 2` emits `true` on `[1, 2]` and retracts
    to `false` on `[1, 2, 3]`, violating `ObsLe`. -/
theorem neg_ctrl_exact_card_without_barrier_retracts :
    let op := CalmOp.exactCard 2
    opLane op = .commitment ∧ needsBarrier op = true ∧ SubSet [1, 2] [1, 2, 3] ∧
    evalOpRaw op [1, 2] = .boolVal true ∧ evalOpRaw op [1, 2, 3] = .boolVal false ∧
    ¬ ObsLe (evalOpRaw op [1, 2]) (evalOpRaw op [1, 2, 3]) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, fun h => by cases (h rfl)⟩
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl <;> simp

/-- **Negative Control 3 (`neg_ctrl_not_found_without_barrier_retracts`)**:
    Omitting the epoch barrier on `else #notFound` emits `none` on `[1, 2]` and retracts
    to `some 7` on `[1, 2, 7]`, violating `ObsLe`. -/
theorem neg_ctrl_not_found_without_barrier_retracts :
    let op := CalmOp.lookupElseNotFound 7
    opLane op = .commitment ∧ needsBarrier op = true ∧ SubSet [1, 2] [1, 2, 7] ∧
    evalOpRaw op [1, 2] = .lookupVal none ∧ evalOpRaw op [1, 2, 7] = .lookupVal (some 7) ∧
    ¬ ObsLe (evalOpRaw op [1, 2]) (evalOpRaw op [1, 2, 7]) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, fun h => by cases h⟩
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl <;> simp

/-! ## Section 5: Zero-Trust Kernel Axiom Audit -/

#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.bagCard_monotone
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.bagCard_setEq
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.join_semilattice_fold_monotone
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.join_semilattice_fold_convergent
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.pen_lane_monotone_preservation
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.pen_lane_barrier_elimination_convergent
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.monotone_cone_pipeline_sound
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.complete_calm_barrier_placement_sound
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.neg_ctrl_all_without_barrier_retracts
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.neg_ctrl_exact_card_without_barrier_retracts
#print axioms ZedVerify.BeyondPerceusCalmBarrierPlacementSound.neg_ctrl_not_found_without_barrier_retracts

end ZedVerify.BeyondPerceusCalmBarrierPlacementSound
