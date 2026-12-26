/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w94_lean_01_promise_calm_lanes`):
  Promise Theory + Complete CALM Pen-Lane vs. Commitment-Lane Classification,
  Signer Accountability, and LVar `#notYetFinal` Threshold-Read Monotonicity & Determinism

  Module: verify/lean/PromiseTheoryCalmLaneSound.lean
  Mirrors:
    - design/05-compilation-and-runtime/05-runtime-and-parallelism.md (§5.4)
    - zed/selfhost/check/calm_verdict.zed (`CommitKind`, `CalmLane`, `EvidenceGrade`, `CommitSigner`, `CalmOp`)
    - zed/lib/algo/lattice_calm.zed & zed/lib/algo/lattice_calm_signers.zed
    - zed/lib/cluster/calm_commitment_signer.zed

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust verified with:
    lean --trust=0 -DwarningAsError=true verify/lean/PromiseTheoryCalmLaneSound.lean
-/

namespace ZedVerify.PromiseTheoryCalmLaneSound

/-! ============================================================================
    Part 1: Promise Theory Autonomous Agents & Bounded Join-Semilattice Core
    ============================================================================ -/

/-- Autonomous agent identifier in Promise Theory. -/
abbrev AgentId := Nat

/-- Promise topic / capability identifier. -/
abbrev TopicId := Nat

/-- Monotonic coordination epoch / wave identifier. -/
abbrev Epoch := Nat

/-- Promise polarity: `give` (`+`, agent promises its own state/behavior) vs.
    `use` (`-`, agent voluntarily subscribes to another agent's promise). -/
inductive PromisePolarity where
  | give
  | use
  deriving DecidableEq, Repr

/-- An autonomous Promise Theory statement from `promiser` toward `promisee`. -/
structure Promise where
  promiser : AgentId
  promisee : AgentId
  polarity : PromisePolarity
  topic    : TopicId
  deriving DecidableEq, Repr

/-- Promise Theory autonomy rule: an issuer `a` may only issue a `give` (`+`)
    promise for itself (`promiser = a`), or a `use` (`-`) promise for its own
    intake (`promisee = a`). No agent can impose a `give` obligation on another. -/
def autonomousValid (issuer : AgentId) (p : Promise) : Bool :=
  match p.polarity with
  | .give => decide (p.promiser = issuer)
  | .use  => decide (p.promisee = issuer)

/-- Autonomy no-imposition theorem: if `issuer ≠ target`, then `issuer` cannot
    validly issue a `give` promise on behalf of `target`. -/
theorem autonomy_no_imposition (issuer target : AgentId) (p : Promise)
    (hne : target ≠ issuer) (hpol : p.polarity = .give) (hprom : p.promiser = target) :
    autonomousValid issuer p = false := by
  simp [autonomousValid, hpol, hprom, hne]

/-- Every valid `give` promise is self-authored by its promiser. -/
theorem autonomousValid_give_iff (issuer : AgentId) (p : Promise)
    (hpol : p.polarity = .give) :
    autonomousValid issuer p = true ↔ p.promiser = issuer := by
  simp [autonomousValid, hpol]

/-- Every valid `use` promise is self-subscribed by its promisee. -/
theorem autonomousValid_use_iff (issuer : AgentId) (p : Promise)
    (hpol : p.polarity = .use) :
    autonomousValid issuer p = true ↔ p.promisee = issuer := by
  simp [autonomousValid, hpol]

/-- A bounded join-semilattice with explicit bottom (`bot`), conflict/overflow
    top (`top`), associative/commutative/idempotent `join`, and decidable
    partial order `leq`. -/
structure BoundedJoinLattice (L : Type) where
  bot            : L
  top            : L
  join           : L → L → L
  leq            : L → L → Bool
  decEq          : DecidableEq L
  join_assoc     : ∀ a b c, join (join a b) c = join a (join b c)
  join_comm      : ∀ a b, join a b = join b a
  join_idem      : ∀ a, join a a = a
  join_bot_left  : ∀ a, join bot a = a
  join_top_left  : ∀ a, join top a = top
  leq_iff_join   : ∀ a b, leq a b = true ↔ join a b = b

section LatticeLaws

variable {L : Type} (lat : BoundedJoinLattice L)

theorem lat_join_bot_right (a : L) : lat.join a lat.bot = a := by
  rw [lat.join_comm, lat.join_bot_left]

theorem lat_join_top_right (a : L) : lat.join a lat.top = lat.top := by
  rw [lat.join_comm, lat.join_top_left]

theorem lat_leq_refl (a : L) : lat.leq a a = true :=
  (lat.leq_iff_join a a).2 (lat.join_idem a)

theorem lat_leq_antisymm {a b : L}
    (hab : lat.leq a b = true) (hba : lat.leq b a = true) : a = b := by
  have h1 : lat.join a b = b := (lat.leq_iff_join a b).1 hab
  have h2 : lat.join b a = a := (lat.leq_iff_join b a).1 hba
  rw [← h2, lat.join_comm, h1]

theorem lat_leq_trans {a b c : L}
    (hab : lat.leq a b = true) (hbc : lat.leq b c = true) : lat.leq a c = true := by
  have h1 : lat.join a b = b := (lat.leq_iff_join a b).1 hab
  have h2 : lat.join b c = c := (lat.leq_iff_join b c).1 hbc
  apply (lat.leq_iff_join a c).2
  calc lat.join a c = lat.join a (lat.join b c) := by rw [h2]
    _ = lat.join (lat.join a b) c := by rw [← lat.join_assoc]
    _ = lat.join b c := by rw [h1]
    _ = c := h2

theorem lat_bot_leq (a : L) : lat.leq lat.bot a = true :=
  (lat.leq_iff_join lat.bot a).2 (lat.join_bot_left a)

theorem lat_leq_top (a : L) : lat.leq a lat.top = true :=
  (lat.leq_iff_join a lat.top).2 (lat_join_top_right lat a)

theorem lat_leq_join_left (a b : L) : lat.leq a (lat.join a b) = true := by
  apply (lat.leq_iff_join a (lat.join a b)).2
  rw [← lat.join_assoc, lat.join_idem]

theorem lat_leq_join_right (a b : L) : lat.leq b (lat.join a b) = true := by
  rw [lat.join_comm]
  exact lat_leq_join_left lat b a

theorem lat_join_lub {a b u : L}
    (ha : lat.leq a u = true) (hb : lat.leq b u = true) :
    lat.leq (lat.join a b) u = true := by
  have ha' : lat.join a u = u := (lat.leq_iff_join a u).1 ha
  have hb' : lat.join b u = u := (lat.leq_iff_join b u).1 hb
  apply (lat.leq_iff_join (lat.join a b) u).2
  rw [lat.join_assoc, hb', ha']

theorem lat_join_mono {a1 a2 b1 b2 : L}
    (ha : lat.leq a1 a2 = true) (hb : lat.leq b1 b2 = true) :
    lat.leq (lat.join a1 b1) (lat.join a2 b2) = true :=
  lat_join_lub lat
    (lat_leq_trans lat ha (lat_leq_join_left lat a2 b2))
    (lat_leq_trans lat hb (lat_leq_join_right lat a2 b2))

theorem lat_top_leq_eq_top {a : L} (h : lat.leq lat.top a = true) : a = lat.top :=
  (lat_leq_antisymm lat (lat_leq_top lat a) h)

end LatticeLaws

/-! ### Finite Promise/Fact Store (`FactStore n`) Join-Semilattice -/

/-- A finite monotone store of `n` boolean facts / issued promises. -/
abbrev FactStore (n : Nat) := Fin n → Bool

def storeBot (n : Nat) : FactStore n := fun _ => false

def storeTop (n : Nat) : FactStore n := fun _ => true

def storeJoin {n : Nat} (a b : FactStore n) : FactStore n :=
  fun i => a i || b i

def storeInter {n : Nat} (a b : FactStore n) : FactStore n :=
  fun i => a i && b i

def storeSingle {n : Nat} (k : Fin n) : FactStore n :=
  fun i => decide (i = k)

/-- Decidable inclusion check `a ⊆ b` over `Fin n`. -/
def storeLeqAux : (m : Nat) → (m ≤ n) → FactStore n → FactStore n → Bool
  | 0, _, _, _ => true
  | m + 1, hm, a, b =>
      (!a ⟨m, hm⟩ || b ⟨m, hm⟩) && storeLeqAux m (Nat.le_of_succ_le hm) a b

def storeLeq {n : Nat} (a b : FactStore n) : Bool :=
  storeLeqAux n (Nat.le_refl n) a b

private theorem storeLeqAux_true_iff {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (a b : FactStore n),
      storeLeqAux m hm a b = true ↔
        ∀ (i : Fin n), i.val < m → (a i = true → b i = true)
  | 0, _, a, b => by
      constructor
      · intro _ i hi; exact False.elim (Nat.not_lt_zero _ hi)
      · intro _; rfl
  | m + 1, hm, a, b => by
      simp only [storeLeqAux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        have hrec := (storeLeqAux_true_iff m (Nat.le_of_succ_le hm) a b).1 htail
        by_cases heq : i.val = m
        · have hfin : i = ⟨m, hm⟩ := Fin.ext heq
          subst hfin
          intro ha
          cases hhead with
          | inl hfalse => rw [ha] at hfalse; cases hfalse
          | inr hb => exact hb
        · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq
          exact hrec i hlt
      · intro hall
        constructor
        · cases ha : a ⟨m, hm⟩
          · exact Or.inl rfl
          · exact Or.inr (hall ⟨m, hm⟩ (Nat.lt_succ_self m) ha)
        · exact (storeLeqAux_true_iff m (Nat.le_of_succ_le hm) a b).2
            (fun i hi => hall i (Nat.lt_succ_of_lt hi))

theorem storeLeq_iff {n : Nat} (a b : FactStore n) :
    storeLeq a b = true ↔ ∀ i : Fin n, a i = true → b i = true := by
  unfold storeLeq
  rw [storeLeqAux_true_iff]
  constructor
  · intro h i; exact h i i.isLt
  · intro h i _; exact h i

theorem storeLeq_iff_join {n : Nat} (a b : FactStore n) :
    storeLeq a b = true ↔ storeJoin a b = b := by
  rw [storeLeq_iff]
  constructor
  · intro h
    funext i
    unfold storeJoin
    cases ha : a i
    · simp
    · simp [h i ha]
  · intro h i ha
    have hi := congrFun h i
    unfold storeJoin at hi
    rw [ha] at hi
    simp at hi
    exact hi

/-- Decidable equality on `FactStore n`. -/
def storeEqAux : (m : Nat) → (m ≤ n) → FactStore n → FactStore n → Bool
  | 0, _, _, _ => true
  | m + 1, hm, a, b =>
      (a ⟨m, hm⟩ == b ⟨m, hm⟩) && storeEqAux m (Nat.le_of_succ_le hm) a b

private theorem storeEqAux_true_iff {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (a b : FactStore n),
      storeEqAux m hm a b = true ↔ ∀ (i : Fin n), i.val < m → a i = b i
  | 0, _, _, _ => by
      constructor
      · intro _ i hi; exact False.elim (Nat.not_lt_zero _ hi)
      · intro _; rfl
  | m + 1, hm, a, b => by
      simp only [storeEqAux, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        have hrec := (storeEqAux_true_iff m (Nat.le_of_succ_le hm) a b).1 htail
        by_cases heq : i.val = m
        · have hfin : i = ⟨m, hm⟩ := Fin.ext heq
          subst hfin
          exact hhead
        · exact hrec i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)
      · intro hall
        exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m),
          (storeEqAux_true_iff m (Nat.le_of_succ_le hm) a b).2
            (fun i hi => hall i (Nat.lt_succ_of_lt hi))⟩

def storeDecEq (n : Nat) : DecidableEq (FactStore n) := fun a b =>
  if h : storeEqAux n (Nat.le_refl n) a b = true then
    isTrue (funext fun i => (storeEqAux_true_iff n (Nat.le_refl n) a b).1 h i i.isLt)
  else
    isFalse (fun hab => h ((storeEqAux_true_iff n (Nat.le_refl n) a b).2
      (fun i _ => congrFun hab i)))

/-- `FactStore n` forms a verified `BoundedJoinLattice`. -/
def factStoreLattice (n : Nat) : BoundedJoinLattice (FactStore n) where
  bot := storeBot n
  top := storeTop n
  join := storeJoin
  leq := storeLeq
  decEq := storeDecEq n
  join_assoc := fun a b c => by funext i; simp [storeJoin, Bool.or_assoc]
  join_comm := fun a b => by funext i; simp [storeJoin, Bool.or_comm]
  join_idem := fun a => by funext i; simp [storeJoin]
  join_bot_left := fun a => by funext i; simp [storeJoin, storeBot]
  join_top_left := fun a => by funext i; simp [storeJoin, storeTop]
  leq_iff_join := storeLeq_iff_join

/-- Exact cardinality of a `FactStore n`. -/
def storeCountAux : (m : Nat) → (m ≤ n) → FactStore n → Nat
  | 0, _, _ => 0
  | m + 1, hm, s =>
      (if s ⟨m, hm⟩ then 1 else 0) + storeCountAux m (Nat.le_of_succ_le hm) s

def storeCount {n : Nat} (s : FactStore n) : Nat :=
  storeCountAux n (Nat.le_refl n) s

private theorem storeCountAux_le {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (s : FactStore n), storeCountAux m hm s ≤ m
  | 0, _, _ => Nat.le_refl 0
  | m + 1, hm, s => by
      unfold storeCountAux
      have hrec := storeCountAux_le m (Nat.le_of_succ_le hm) s
      cases s ⟨m, hm⟩ <;> simp <;> omega

theorem storeCount_le_n {n : Nat} (s : FactStore n) : storeCount s ≤ n :=
  storeCountAux_le n (Nat.le_refl n) s

private theorem storeCountAux_mono {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (a b : FactStore n),
      (∀ i : Fin n, a i = true → b i = true) →
      storeCountAux m hm a ≤ storeCountAux m hm b
  | 0, _, _, _, _ => Nat.le_refl 0
  | m + 1, hm, a, b, hle => by
      unfold storeCountAux
      have hrec := storeCountAux_mono m (Nat.le_of_succ_le hm) a b hle
      cases ha : a ⟨m, hm⟩
      · cases hb : b ⟨m, hm⟩ <;> simp <;> omega
      · have hb : b ⟨m, hm⟩ = true := hle ⟨m, hm⟩ ha
        rw [hb]; simp; omega

theorem storeCount_mono {n : Nat} {a b : FactStore n} (h : storeLeq a b = true) :
    storeCount a ≤ storeCount b :=
  storeCountAux_mono n (Nat.le_refl n) a b ((storeLeq_iff a b).1 h)

private theorem storeCountAux_inter_ge {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (a b : FactStore n),
      storeCountAux m hm a + storeCountAux m hm b ≤
        storeCountAux m hm (storeInter a b) + m
  | 0, _, _, _ => by simp [storeCountAux]
  | m + 1, hm, a, b => by
      unfold storeCountAux
      have hrec := storeCountAux_inter_ge m (Nat.le_of_succ_le hm) a b
      have hstep : storeInter a b ⟨m, hm⟩ = (a ⟨m, hm⟩ && b ⟨m, hm⟩) := rfl
      rw [hstep]
      cases a ⟨m, hm⟩ <;> cases b ⟨m, hm⟩ <;> simp <;> omega

/-- Inclusion-exclusion / pigeonhole intersection bound on `FactStore n`. -/
theorem storeCount_inter_ge {n : Nat} (a b : FactStore n) :
    storeCount a + storeCount b ≤ storeCount (storeInter a b) + n :=
  storeCountAux_inter_ge n (Nat.le_refl n) a b

private theorem storeCountAux_pos_exists {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (s : FactStore n),
      0 < storeCountAux m hm s → ∃ i : Fin n, s i = true
  | 0, _, _, h => by simp [storeCountAux] at h
  | m + 1, hm, s, h => by
      unfold storeCountAux at h
      cases hs : s ⟨m, hm⟩
      · rw [hs] at h; simp at h
        exact storeCountAux_pos_exists m (Nat.le_of_succ_le hm) s h
      · exact ⟨⟨m, hm⟩, hs⟩

theorem storeCount_pos_exists {n : Nat} {s : FactStore n} (h : 0 < storeCount s) :
    ∃ i : Fin n, s i = true :=
  storeCountAux_pos_exists n (Nat.le_refl n) s h

theorem storeCount_bot (n : Nat) : storeCount (storeBot n) = 0 := by
  unfold storeCount
  suffices ∀ (m : Nat) (hm : m ≤ n), storeCountAux m hm (storeBot n) = 0 from
    this n (Nat.le_refl n)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih => intro hm; simp [storeCountAux, storeBot, ih (Nat.le_of_succ_le hm)]

theorem storeCount_top (n : Nat) : storeCount (storeTop n) = n := by
  unfold storeCount
  suffices ∀ (m : Nat) (hm : m ≤ n), storeCountAux m hm (storeTop n) = m from
    this n (Nat.le_refl n)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      simp [storeCountAux, storeTop, ih (Nat.le_of_succ_le hm)]
      omega

/-- Folding an arrival list of messages into a `FactStore n`. -/
def storeOfList (n : Nat) : List (Fin n) → FactStore n
  | []      => storeBot n
  | x :: xs => storeJoin (storeSingle x) (storeOfList n xs)

theorem storeOfList_append (n : Nat) (xs ys : List (Fin n)) :
    storeOfList n (xs ++ ys) = storeJoin (storeOfList n xs) (storeOfList n ys) := by
  induction xs with
  | nil =>
      simp [storeOfList]
      funext i; simp [storeJoin, storeBot]
  | cons x xs ih =>
      simp [storeOfList, ih]
      funext i; simp [storeJoin, Bool.or_assoc]

theorem storeOfList_prefix_leq (n : Nat) (xs ys : List (Fin n)) :
    storeLeq (storeOfList n xs) (storeOfList n (xs ++ ys)) = true := by
  rw [storeOfList_append]
  exact lat_leq_join_left (factStoreLattice n) (storeOfList n xs) (storeOfList n ys)

theorem storeOfList_comm_two (n : Nat) (x y : Fin n) :
    storeOfList n [x, y] = storeOfList n [y, x] := by
  funext i
  simp [storeOfList, storeJoin, storeBot, Bool.or_comm]

/-! ============================================================================
    Part 2: Complete CALM Pen-Lane vs. Commitment-Lane Classification
    ============================================================================ -/

/-- Non-monotone commitment barrier category (mirrors `calm_verdict.zed`). -/
inductive CommitKind where
  | absence
  | ordering
  | choice
  | finalAggregation
  deriving DecidableEq, Repr

/-- Execution lane verdict: coordination-free `penFix` or barrier-gated `commitGen`. -/
inductive CalmLane where
  | penFix
  | commitGen (kind : CommitKind)
  deriving DecidableEq, Repr

/-- Verification-ladder evidence grade (`testGrade` NEVER substitutes for `proofGrade`). -/
inductive EvidenceGrade where
  | proofGrade
  | testGrade
  | unverified
  deriving DecidableEq, Repr

/-- Proved join-semilattice reducers eligible for coordination-free Pen-Lane execution. -/
inductive SemiReducer where
  | max
  | min
  | boolOr
  | setUnion
  deriving DecidableEq, Repr

/-- Operator vocabulary mirroring `zed/selfhost/check/calm_verdict.zed`. -/
inductive CalmOp where
  | opWhere
  | opMap
  | opFlatMap
  | opInnerJoin
  | opSemiReduce (r : SemiReducer)
  | opAny
  | opThresholdGe (k : Nat)
  | opMonotoneCall (grade : EvidenceGrade)
  | opNotContains
  | opAll
  | opCountEq (k : Nat)
  | opCountLt (k : Nat)
  | opSetDiff
  | opAntiJoin
  | opOuterJoin
  | opElseNotFound
  | opFirst
  | opLatestPerKey
  | opTopK (k : Nat)
  | opConflictingWrite (commutative : Bool)
  | opFinalSum
  | opFinalGroupCount
  | opUnknown
  deriving DecidableEq, Repr

/-- Fail-closed static CALM lane classifier for operators. -/
def classifyOp : CalmOp → CalmLane
  | .opWhere                   => .penFix
  | .opMap                     => .penFix
  | .opFlatMap                 => .penFix
  | .opInnerJoin               => .penFix
  | .opSemiReduce _            => .penFix
  | .opAny                     => .penFix
  | .opThresholdGe _           => .penFix
  | .opMonotoneCall .proofGrade => .penFix
  | .opMonotoneCall .testGrade  => .commitGen .choice
  | .opMonotoneCall .unverified => .commitGen .choice
  | .opNotContains             => .commitGen .absence
  | .opAll                     => .commitGen .absence
  | .opSetDiff                 => .commitGen .absence
  | .opAntiJoin                => .commitGen .absence
  | .opOuterJoin               => .commitGen .absence
  | .opElseNotFound            => .commitGen .absence
  | .opFirst                   => .commitGen .ordering
  | .opLatestPerKey            => .commitGen .ordering
  | .opTopK _                  => .commitGen .ordering
  | .opConflictingWrite true   => .penFix
  | .opConflictingWrite false  => .commitGen .choice
  | .opCountEq _               => .commitGen .finalAggregation
  | .opCountLt _               => .commitGen .finalAggregation
  | .opFinalSum                => .commitGen .finalAggregation
  | .opFinalGroupCount         => .commitGen .finalAggregation
  | .opUnknown                 => .commitGen .choice

/-- Compositional lane classification over an operator pipeline:
    a pipeline stays on `penFix` iff EVERY operator is `penFix`. -/
def classifyPipeline : List CalmOp → CalmLane
  | [] => .penFix
  | op :: rest =>
      match classifyOp op with
      | .penFix => classifyPipeline rest
      | .commitGen k => .commitGen k

/-- Pipeline stays on the coordination-free pen-lane iff all operators are `penFix`. -/
theorem classifyPipeline_penFix_iff (ops : List CalmOp) :
    classifyPipeline ops = .penFix ↔ ∀ op ∈ ops, classifyOp op = .penFix := by
  induction ops with
  | nil => simp [classifyPipeline]
  | cons op rest ih =>
      constructor
      · intro h x hx
        unfold classifyPipeline at h
        cases hop : classifyOp op with
        | penFix =>
            rw [hop] at h
            cases hx with
            | head => exact hop
            | tail _ hmem => exact (ih.1 h) x hmem
        | commitGen k =>
            rw [hop] at h
            cases h
      · intro hall
        unfold classifyPipeline
        have hop : classifyOp op = .penFix := hall op (List.Mem.head rest)
        rw [hop]
        exact ih.2 (fun x hx => hall x (List.Mem.tail op hx))

/-- Verification ladder soundness: `#testGrade` NEVER substitutes for `#proofGrade`. -/
theorem evidenceGrade_test_never_penFix :
    classifyOp (.opMonotoneCall .testGrade) ≠ .penFix := by
  decide

/-- Unverified calls fail closed to commitment-lane. -/
theorem evidenceGrade_unverified_never_penFix :
    classifyOp (.opMonotoneCall .unverified) ≠ .penFix := by
  decide

/-- Unknown operators fail closed to commitment-lane. -/
theorem unknown_op_fail_closed :
    classifyOp .opUnknown ≠ .penFix := by
  decide

/-! ### Semantic CALM Queries over `FactStore n` & Arrival Streams -/

/-- Boolean state queries over `FactStore n` spanning pen-lane and commitment-lane. -/
inductive CalmQuery (n : Nat) where
  | qHasFact      (i : Fin n)
  | qThresholdGe  (k : Nat)
  | qAny
  | qAnd          (q1 q2 : CalmQuery n)
  | qOr           (q1 q2 : CalmQuery n)
  | qAbsent       (i : Fin n)
  | qAll
  | qElseNotFound (i : Fin n)
  | qCountEq      (k : Nat)
  | qCountLt      (k : Nat)
  deriving DecidableEq, Repr

/-- Executable semantics of `CalmQuery n` on a `FactStore n`. -/
def evalQuery {n : Nat} : CalmQuery n → FactStore n → Bool
  | .qHasFact i,      s => s i
  | .qThresholdGe k,  s => decide (k ≤ storeCount s)
  | .qAny,            s => decide (0 < storeCount s)
  | .qAnd q1 q2,      s => evalQuery q1 s && evalQuery q2 s
  | .qOr q1 q2,       s => evalQuery q1 s || evalQuery q2 s
  | .qAbsent i,       s => !s i
  | .qAll,            s => decide (storeCount s = n)
  | .qElseNotFound i, s => !s i
  | .qCountEq k,      s => decide (storeCount s = k)
  | .qCountLt k,      s => decide (storeCount s < k)

/-- Static CALM lane classifier for `CalmQuery n`. -/
def classifyQuery {n : Nat} : CalmQuery n → CalmLane
  | .qHasFact _      => .penFix
  | .qThresholdGe _  => .penFix
  | .qAny            => .penFix
  | .qAnd q1 q2      =>
      match classifyQuery q1, classifyQuery q2 with
      | .penFix, .penFix => .penFix
      | .commitGen k, _  => .commitGen k
      | .penFix, .commitGen k => .commitGen k
  | .qOr q1 q2       =>
      match classifyQuery q1, classifyQuery q2 with
      | .penFix, .penFix => .penFix
      | .commitGen k, _  => .commitGen k
      | .penFix, .commitGen k => .commitGen k
  | .qAbsent _       => .commitGen .absence
  | .qAll            => .commitGen .absence
  | .qElseNotFound _ => .commitGen .absence
  | .qCountEq _      => .commitGen .finalAggregation
  | .qCountLt _      => .commitGen .finalAggregation

/-- Semantic monotonicity predicate on `FactStore n`. -/
def MonotonePred {n : Nat} (P : FactStore n → Bool) : Prop :=
  ∀ a b : FactStore n, storeLeq a b = true → P a = true → P b = true

/-- Delivery-order invariance over message arrival lists. -/
def OrderInvariant {n : Nat} {α : Type} (f : List (Fin n) → α) : Prop :=
  ∀ xs ys : List (Fin n), storeOfList n xs = storeOfList n ys → f xs = f ys

/-- **CALM Soundness Theorem (Pen-Lane ⇒ Monotonicity):**
    Every query classified as `penFix` is semantically monotone on `FactStore n`. -/
theorem penFix_query_monotone {n : Nat} (q : CalmQuery n)
    (h : classifyQuery q = .penFix) :
    MonotonePred (evalQuery q) := by
  induction q with
  | qHasFact i =>
      intro a b hle ha
      exact (storeLeq_iff a b).1 hle i ha
  | qThresholdGe k =>
      intro a b hle ha
      simp only [evalQuery, decide_eq_true_eq] at ha ⊢
      exact Nat.le_trans ha (storeCount_mono hle)
  | qAny =>
      intro a b hle ha
      simp only [evalQuery, decide_eq_true_eq] at ha ⊢
      exact Nat.lt_of_lt_of_le ha (storeCount_mono hle)
  | qAnd q1 q2 ih1 ih2 =>
      unfold classifyQuery at h
      cases h1 : classifyQuery q1 with
      | commitGen _ => rw [h1] at h; cases h
      | penFix =>
          rw [h1] at h
          cases h2 : classifyQuery q2 with
          | commitGen _ => rw [h2] at h; cases h
          | penFix =>
              intro a b hle ha
              simp only [evalQuery, Bool.and_eq_true] at ha ⊢
              exact ⟨ih1 h1 a b hle ha.1, ih2 h2 a b hle ha.2⟩
  | qOr q1 q2 ih1 ih2 =>
      unfold classifyQuery at h
      cases h1 : classifyQuery q1 with
      | commitGen _ => rw [h1] at h; cases h
      | penFix =>
          rw [h1] at h
          cases h2 : classifyQuery q2 with
          | commitGen _ => rw [h2] at h; cases h
          | penFix =>
              intro a b hle ha
              simp only [evalQuery, Bool.or_eq_true] at ha ⊢
              cases ha with
              | inl ha1 => exact Or.inl (ih1 h1 a b hle ha1)
              | inr ha2 => exact Or.inr (ih2 h2 a b hle ha2)
  | qAbsent _ => cases h
  | qAll => cases h
  | qElseNotFound _ => cases h
  | qCountEq _ => cases h
  | qCountLt _ => cases h

/-- Pen-lane queries are delivery-order invariant over message arrival streams. -/
theorem penFix_query_order_invariant {n : Nat} (q : CalmQuery n) :
    OrderInvariant (fun xs => evalQuery q (storeOfList n xs)) := by
  intro xs ys heq
  dsimp only
  rw [heq]

/-- Pen-lane queries never retract: once `true` on prefix `xs`, appending any
    additional messages `ys` preserves `true` without coordination barriers. -/
theorem penFix_query_no_retraction {n : Nat} (q : CalmQuery n)
    (hpen : classifyQuery q = .penFix) (xs ys : List (Fin n))
    (htrue : evalQuery q (storeOfList n xs) = true) :
    evalQuery q (storeOfList n (xs ++ ys)) = true :=
  penFix_query_monotone q hpen (storeOfList n xs) (storeOfList n (xs ++ ys))
    (storeOfList_prefix_leq n xs ys) htrue

/-- **Absence Non-Monotonicity Theorem:**
    `qAbsent i` (and `qElseNotFound i`) is NEVER monotone for any `i : Fin n`. -/
theorem absence_not_monotone {n : Nat} (i : Fin n) :
    ¬ MonotonePred (evalQuery (.qAbsent i)) := by
  intro hmono
  have hle : storeLeq (storeBot n) (storeTop n) = true :=
    lat_bot_leq (factStoreLattice n) (storeTop n)
  have hbot : evalQuery (.qAbsent i) (storeBot n) = true := by
    simp [evalQuery, storeBot]
  have htop := hmono (storeBot n) (storeTop n) hle hbot
  simp [evalQuery, storeTop] at htop

/-- `qElseNotFound i` is NEVER monotone for any `i : Fin n`. -/
theorem elseNotFound_not_monotone {n : Nat} (i : Fin n) :
    ¬ MonotonePred (evalQuery (.qElseNotFound i)) := by
  intro hmono
  have hle : storeLeq (storeBot n) (storeTop n) = true :=
    lat_bot_leq (factStoreLattice n) (storeTop n)
  have hbot : evalQuery (.qElseNotFound i) (storeBot n) = true := by
    simp [evalQuery, storeBot]
  have htop := hmono (storeBot n) (storeTop n) hle hbot
  simp [evalQuery, storeTop] at htop

/-- Exact-count `qCountEq 0` is NEVER monotone for any `n > 0`. -/
theorem countEq_zero_not_monotone {n : Nat} (hn : 0 < n) :
    ¬ MonotonePred (evalQuery (.qCountEq 0 : CalmQuery n)) := by
  intro hmono
  have hle : storeLeq (storeBot n) (storeTop n) = true :=
    lat_bot_leq (factStoreLattice n) (storeTop n)
  have hbot : evalQuery (.qCountEq 0) (storeBot n) = true := by
    simp [evalQuery, storeCount_bot]
  have htop := hmono (storeBot n) (storeTop n) hle hbot
  simp [evalQuery, storeCount_top] at htop
  omega

/-- Upper-bound count `qCountLt k` is NEVER monotone when `0 < k ≤ n`. -/
theorem countLt_not_monotone {n k : Nat} (hk0 : 0 < k) (hkn : k ≤ n) :
    ¬ MonotonePred (evalQuery (.qCountLt k : CalmQuery n)) := by
  intro hmono
  have hle : storeLeq (storeBot n) (storeTop n) = true :=
    lat_bot_leq (factStoreLattice n) (storeTop n)
  have hbot : evalQuery (.qCountLt k) (storeBot n) = true := by
    simp [evalQuery, storeCount_bot, hk0]
  have htop := hmono (storeBot n) (storeTop n) hle hbot
  simp [evalQuery, storeCount_top] at htop
  omega

/-- Ordering-lane operators (`opFirst`, `opLatestPerKey`) on arrival streams. -/
def evalFirstArrived {n : Nat} : List (Fin n) → Option (Fin n)
  | []     => none
  | x :: _ => some x

def evalLatestArrived {n : Nat} : List (Fin n) → Option (Fin n)
  | []      => none
  | [x]     => some x
  | _ :: xs => evalLatestArrived xs

/-- Non-commutative choice operator (`opConflictingWrite false`): last-writer-wins
    selection between two conflicting values written on arrival. -/
def evalNonCommChoice {n : Nat} (xs : List (Fin n)) : Option (Fin n) :=
  evalLatestArrived xs

/-- **Ordering Sensitivity Theorem (`opFirst`):**
    Whenever `n ≥ 2`, `evalFirstArrived` violates delivery-order invariance. -/
theorem firstArrived_not_order_invariant {n : Nat} (hn : 2 ≤ n) :
    ¬ OrderInvariant (@evalFirstArrived n) := by
  intro hinv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hsame : storeOfList n [i0, i1] = storeOfList n [i1, i0] :=
    storeOfList_comm_two n i0 i1
  have heq := hinv [i0, i1] [i1, i0] hsame
  simp [evalFirstArrived, i0, i1] at heq

/-- **Ordering / Choice Sensitivity Theorem (`opLatestPerKey` / `opConflictingWrite false`):**
    Whenever `n ≥ 2`, `evalLatestArrived` (and non-commutative choice) violates
    delivery-order invariance. -/
theorem latestArrived_not_order_invariant {n : Nat} (hn : 2 ≤ n) :
    ¬ OrderInvariant (@evalLatestArrived n) := by
  intro hinv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hsame : storeOfList n [i0, i1] = storeOfList n [i1, i0] :=
    storeOfList_comm_two n i0 i1
  have heq := hinv [i0, i1] [i1, i0] hsame
  simp [evalLatestArrived, i0, i1] at heq

/-- **Complete CALM Lane Dichotomy:**
    Every `CalmQuery n` is classified into either coordination-free `penFix`
    (with proved monotonicity & non-retraction) or a barrier-gated `commitGen k`. -/
theorem calm_lane_complete_dichotomy {n : Nat} (q : CalmQuery n) :
    (classifyQuery q = .penFix ∧ MonotonePred (evalQuery q)) ∨
    (∃ k : CommitKind, classifyQuery q = .commitGen k) := by
  cases h : classifyQuery q with
  | penFix => exact Or.inl ⟨rfl, penFix_query_monotone q h⟩
  | commitGen k => exact Or.inr ⟨k, rfl⟩

/-! ============================================================================
    Part 3: Signer Accountability & Fail-Closed Commitment Barriers
    ============================================================================ -/

/-- Deployment target governing signer admission (`#local` vs `#cluster`). -/
inductive DeployTarget where
  | localTarget
  | clusterTarget
  deriving DecidableEq, Repr

/-- Explicit named commitment signer policy (mirrors `calm_verdict.zed` & `calm_commitment_signer.zed`). -/
inductive CommitSigner (n : Nat) where
  | singleOwner (owner : Fin n)
  | quorum      (req : Nat)
  | witness     (witnessId : AgentId)
  | escrow      (budget : Nat)
  | localRuntime
  deriving DecidableEq, Repr

/-- Fail-closed signer policy validation:
    - `quorum req` requires strict majority (`2 * req > n`), `req > 0`, and `req ≤ n`.
    - `escrow budget` requires `budget > 0`.
    - `localRuntime` is ONLY valid on `localTarget` (fail-closed on `clusterTarget`). -/
def validSigner {n : Nat} (t : DeployTarget) : CommitSigner n → Bool
  | .singleOwner _ => true
  | .quorum req    => decide (0 < req ∧ req ≤ n ∧ 2 * req > n)
  | .witness _     => true
  | .escrow b      => decide (0 < b)
  | .localRuntime  => decide (t = .localTarget)

/-- Epoch-bound commitment attestation presented at a `commitGen` barrier. -/
structure Attestation (n : Nat) where
  epoch        : Epoch
  signer       : CommitSigner n
  voters       : FactStore n
  witnessToken : Option AgentId
  escrowUsed   : Nat
  decision     : Bool

/-- Fail-closed attestation verification for a named signer at `expectedEpoch`. -/
def verifyAttestation {n : Nat} (t : DeployTarget)
    (expectedEpoch : Epoch) (expectedSigner : CommitSigner n)
    (att : Attestation n) : Bool :=
  validSigner t expectedSigner &&
  decide (att.epoch = expectedEpoch) &&
  decide (att.signer = expectedSigner) &&
  match expectedSigner with
  | .singleOwner o => att.voters o
  | .quorum req    => decide (req ≤ storeCount att.voters)
  | .witness w     => decide (att.witnessToken = some w)
  | .escrow b      => decide (att.escrowUsed ≤ b)
  | .localRuntime  => decide (t = .localTarget)

/-- Cluster deployments fail closed on `#localRuntime` signers. -/
theorem cluster_rejects_localRuntime (n : Nat) :
    validSigner .clusterTarget (.localRuntime : CommitSigner n) = false := by
  rfl

/-- Every verified attestation implies the signer policy passed fail-closed validation. -/
theorem verifyAttestation_implies_validSigner {n : Nat}
    (t : DeployTarget) (e : Epoch) (s : CommitSigner n) (att : Attestation n)
    (hv : verifyAttestation t e s att = true) :
    validSigner t s = true := by
  unfold verifyAttestation at hv
  simp only [Bool.and_eq_true] at hv
  exact hv.1.1.1

/-- Cross-epoch replay rejection: an attestation verified for `e1` fails at `e2 ≠ e1`. -/
theorem verifyAttestation_epoch_bound {n : Nat}
    (t : DeployTarget) (e1 e2 : Epoch) (s : CommitSigner n) (att : Attestation n)
    (hv : verifyAttestation t e1 s att = true) (hne : e1 ≠ e2) :
    verifyAttestation t e2 s att = false := by
  unfold verifyAttestation at hv ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have heq : att.epoch = e1 := hv.1.1.2
  have hne' : att.epoch ≠ e2 := by rw [heq]; exact hne
  simp [hne']

/-- Single-owner accountability: a verified `singleOwner o` attestation proves
    that owner `o` explicitly signed (`att.voters o = true`). -/
theorem singleOwner_accountable {n : Nat}
    (t : DeployTarget) (e : Epoch) (o : Fin n) (att : Attestation n)
    (hv : verifyAttestation t e (.singleOwner o) att = true) :
    att.voters o = true := by
  unfold verifyAttestation at hv
  simp only [Bool.and_eq_true] at hv
  exact hv.2

/-- Witness accountability: a verified `witness w` attestation carries token `some w`. -/
theorem witness_accountable {n : Nat}
    (t : DeployTarget) (e : Epoch) (w : AgentId) (att : Attestation n)
    (hv : verifyAttestation t e (.witness w) att = true) :
    att.witnessToken = some w := by
  unfold verifyAttestation at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.2

/-- Escrow accountability: a verified `escrow b` attestation never exceeds budget `b`. -/
theorem escrow_budget_bounded {n : Nat}
    (t : DeployTarget) (e : Epoch) (b : Nat) (att : Attestation n)
    (hv : verifyAttestation t e (.escrow b) att = true) :
    att.escrowUsed ≤ b ∧ 0 < b := by
  unfold verifyAttestation validSigner at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.2, hv.1.1.1⟩

/-- **Quorum Pigeonhole Intersection Theorem:**
    Any two verified `quorum req` attestations over `Fin n` share at least one
    common accountable signer `i : Fin n` who signed both. -/
theorem quorum_pigeonhole_intersection {n : Nat}
    (t : DeployTarget) (e : Epoch) (req : Nat) (att1 att2 : Attestation n)
    (hv1 : verifyAttestation t e (.quorum req) att1 = true)
    (hv2 : verifyAttestation t e (.quorum req) att2 = true) :
    ∃ i : Fin n, att1.voters i = true ∧ att2.voters i = true := by
  unfold verifyAttestation validSigner at hv1 hv2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
  have hmaj : 2 * req > n := hv1.1.1.1.2.2
  have hc1 : req ≤ storeCount att1.voters := hv1.2
  have hc2 : req ≤ storeCount att2.voters := hv2.2
  have hinter := storeCount_inter_ge att1.voters att2.voters
  have hpos : 0 < storeCount (storeInter att1.voters att2.voters) := by omega
  rcases storeCount_pos_exists hpos with ⟨i, hi⟩
  unfold storeInter at hi
  simp only [Bool.and_eq_true] at hi
  exact ⟨i, hi.1, hi.2⟩

/-- Honest non-equivocation invariant for a given epoch: no voter `i` signs
    two attestations with conflicting boolean decisions. -/
def NonEquivocating {n : Nat} (att1 att2 : Attestation n) : Prop :=
  ∀ i : Fin n, att1.voters i = true → att2.voters i = true →
    att1.decision = att2.decision

/-- **Quorum No-Split-Brain Agreement Theorem:**
    Under honest non-equivocation, any two verified `quorum req` attestations
    at the same epoch MUST agree on `decision`. -/
theorem quorum_no_split_brain {n : Nat}
    (t : DeployTarget) (e : Epoch) (req : Nat) (att1 att2 : Attestation n)
    (hv1 : verifyAttestation t e (.quorum req) att1 = true)
    (hv2 : verifyAttestation t e (.quorum req) att2 = true)
    (hhonest : NonEquivocating att1 att2) :
    att1.decision = att2.decision := by
  rcases quorum_pigeonhole_intersection t e req att1 att2 hv1 hv2 with ⟨i, hi1, hi2⟩
  exact hhonest i hi1 hi2

/-- Escrow budget state with local monotone deduction conserving `spent + remaining = total`. -/
structure EscrowState where
  total     : Nat
  spent     : Nat
  remaining : Nat
  deriving DecidableEq, Repr

def escrowInit (total : Nat) : EscrowState :=
  { total := total, spent := 0, remaining := total }

def escrowSpend (st : EscrowState) (delta : Nat) : Option EscrowState :=
  if delta ≤ st.remaining then
    some { total := st.total, spent := st.spent + delta, remaining := st.remaining - delta }
  else
    none

theorem escrowSpend_conserves_budget (st st' : EscrowState) (delta : Nat)
    (hinv : st.spent + st.remaining = st.total)
    (hstep : escrowSpend st delta = some st') :
    st'.spent + st'.remaining = st'.total ∧ st'.total = st.total ∧ st.spent ≤ st'.spent := by
  unfold escrowSpend at hstep
  split at hstep
  · rename_i hle
    injection hstep with heq
    subst heq
    refine ⟨?_, rfl, Nat.le_add_right _ _⟩
    simp only
    omega
  · cases hstep

/-- A compiled pipeline stage with optional commitment signer binding. -/
structure SignedStage (n : Nat) where
  op     : CalmOp
  signer : Option (CommitSigner n)

/-- Static barrier-admission rule:
    - `penFix` stages require NO barrier (`true` without any signer).
    - `commitGen` stages REQUIRE a valid `some s` signer for deployment target `t`. -/
def stageAdmitted {n : Nat} (t : DeployTarget) (st : SignedStage n) : Bool :=
  match classifyOp st.op with
  | .penFix => true
  | .commitGen _ =>
      match st.signer with
      | none   => false
      | some s => validSigner t s

theorem penFix_stage_barrier_free {n : Nat} (t : DeployTarget) (st : SignedStage n)
    (hpen : classifyOp st.op = .penFix) :
    stageAdmitted t st = true := by
  simp [stageAdmitted, hpen]

theorem commitGen_stage_requires_valid_signer {n : Nat} (t : DeployTarget)
    (st : SignedStage n) (k : CommitKind)
    (hcom : classifyOp st.op = .commitGen k)
    (hadm : stageAdmitted t st = true) :
    ∃ s : CommitSigner n, st.signer = some s ∧ validSigner t s = true := by
  unfold stageAdmitted at hadm
  rw [hcom] at hadm
  cases hs : st.signer with
  | none => rw [hs] at hadm; cases hadm
  | some s => rw [hs] at hadm; exact ⟨s, rfl, hadm⟩

/-! ============================================================================
    Part 4: LVar `#notYetFinal` Threshold-Read Monotonicity & Determinism
    ============================================================================ -/

/-- Outcome of an LVar threshold read (mirrors Zed's `#notYetFinal` failure atom). -/
inductive ReadOutcome (α : Type) where
  | notYetFinal
  | ok (v : α)
  | latticeConflict
  deriving DecidableEq, Repr

/-- Non-retracting refinement order on `ReadOutcome α`:
    `notYetFinal` may refine to any outcome; `ok v` may ONLY stay `ok v` or
    escalate to `latticeConflict` (NEVER retracting to `notYetFinal` or flipping
    to a different witness `ok v'`). -/
inductive OutcomeRefines {α : Type} : ReadOutcome α → ReadOutcome α → Prop where
  | fromNotYet (o : ReadOutcome α) : OutcomeRefines .notYetFinal o
  | okSame     (v : α)             : OutcomeRefines (.ok v) (.ok v)
  | okToTop    (v : α)             : OutcomeRefines (.ok v) .latticeConflict
  | conflict   :                     OutcomeRefines .latticeConflict .latticeConflict

theorem outcomeRefines_refl {α : Type} (o : ReadOutcome α) : OutcomeRefines o o := by
  cases o with
  | notYetFinal     => exact OutcomeRefines.fromNotYet .notYetFinal
  | ok v            => exact OutcomeRefines.okSame v
  | latticeConflict => exact OutcomeRefines.conflict

theorem outcomeRefines_trans {α : Type} {o1 o2 o3 : ReadOutcome α}
    (h12 : OutcomeRefines o1 o2) (h23 : OutcomeRefines o2 o3) :
    OutcomeRefines o1 o3 := by
  cases h12 with
  | fromNotYet _ => exact OutcomeRefines.fromNotYet o3
  | okSame v     => exact h23
  | okToTop v    =>
      cases h23 with
      | conflict => exact OutcomeRefines.okToTop v
  | conflict     => exact h23

theorem outcomeRefines_antisymm {α : Type} {o1 o2 : ReadOutcome α}
    (h12 : OutcomeRefines o1 o2) (h21 : OutcomeRefines o2 o1) : o1 = o2 := by
  cases h12 with
  | fromNotYet o => cases h21; rfl
  | okSame v     => rfl
  | okToTop v    => cases h21
  | conflict     => rfl

/-- Quasi-determinism predicate: any two succeeding threshold reads agree on the
    exact same witness value. -/
def QuasiEq {α : Type} (o1 o2 : ReadOutcome α) : Prop :=
  ∀ v1 v2 : α, o1 = .ok v1 → o2 = .ok v2 → v1 = v2

theorem quasiEq_symm {α : Type} {o1 o2 : ReadOutcome α} (h : QuasiEq o1 o2) :
    QuasiEq o2 o1 :=
  fun v2 v1 h2 h1 => (h v1 v2 h1 h2).symm

/-- Pairwise incompatibility of a threshold set `T` in a `BoundedJoinLattice L`:
    any two distinct thresholds join to `lat.top`. This is the exact LVar
    condition guaranteeing deterministic threshold-read selection. -/
def PairwiseIncompatible {L : Type} (lat : BoundedJoinLattice L) (T : List L) : Prop :=
  ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → lat.join t1 t2 = lat.top

/-- Helper searching a threshold list for the first threshold `t ≤ s`. -/
def findThreshold {L : Type} (lat : BoundedJoinLattice L) : List L → L → Option L
  | [], _ => none
  | t :: ts, s => if lat.leq t s = true then some t else findThreshold lat ts s

/-- Deterministic LVar threshold read returning `#notYetFinal` below threshold,
    `.ok t` upon reaching a threshold `t ∈ T`, and `#latticeConflict` at `top`. -/
def thresholdRead {L : Type} (lat : BoundedJoinLattice L) (T : List L) (s : L) :
    ReadOutcome L :=
  letI := lat.decEq
  if s = lat.top then
    .latticeConflict
  else
    match findThreshold lat T s with
    | some t => .ok t
    | none   => .notYetFinal

private theorem findThreshold_some_mem_leq {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (s t : L) (h : findThreshold lat T s = some t) :
    t ∈ T ∧ lat.leq t s = true := by
  induction T with
  | nil => simp [findThreshold] at h
  | cons x xs ih =>
      unfold findThreshold at h
      split at h
      · rename_i hle
        injection h with hxt
        subst hxt
        exact ⟨List.Mem.head xs, hle⟩
      · rcases ih h with ⟨hmem, hle⟩
        exact ⟨List.Mem.tail x hmem, hle⟩

private theorem findThreshold_none_iff {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (s : L) :
    findThreshold lat T s = none ↔ ∀ t ∈ T, lat.leq t s = false := by
  induction T with
  | nil => simp [findThreshold]
  | cons x xs ih =>
      unfold findThreshold
      cases hle : lat.leq x s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h t ht
          cases ht with
          | head => exact hle
          | tail _ hm => exact (ih.1 h) t hm
        · intro hall
          exact ih.2 (fun t ht => hall t (List.Mem.tail x ht))
      · simp only [↓reduceIte, reduceCtorEq, false_iff]
        intro hall
        have hx := hall x (List.Mem.head xs)
        rw [hle] at hx
        cases hx

private theorem findThreshold_exists_some {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (s t : L) (hmem : t ∈ T) (hle : lat.leq t s = true) :
    ∃ t' : L, findThreshold lat T s = some t' := by
  cases h : findThreshold lat T s with
  | some t' => exact ⟨t', rfl⟩
  | none =>
      have hfalse := (findThreshold_none_iff lat T s).1 h t hmem
      rw [hle] at hfalse
      cases hfalse

/-- Exact characterization of `#notYetFinal`: a threshold read returns
    `#notYetFinal` iff `s ≠ top` and no threshold `t ∈ T` satisfies `t ≤ s`. -/
theorem thresholdRead_notYetFinal_iff {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (s : L) :
    thresholdRead lat T s = .notYetFinal ↔
      s ≠ lat.top ∧ ∀ t ∈ T, lat.leq t s = false := by
  unfold thresholdRead
  letI := lat.decEq
  split
  · rename_i htop
    simp [htop]
  · rename_i hntop
    cases hf : findThreshold lat T s with
    | some t =>
        constructor
        · intro h; cases h
        · rintro ⟨_, hall⟩
          rcases findThreshold_some_mem_leq lat T s t hf with ⟨hmem, hle⟩
          have hfalse := hall t hmem
          rw [hle] at hfalse
          cases hfalse
    | none =>
        constructor
        · intro _; exact ⟨hntop, (findThreshold_none_iff lat T s).1 hf⟩
        · intro _; rfl

/-- Unique witness lemma: under `PairwiseIncompatible lat T`, any conflict-free
    state `s ≠ top` satisfies at most ONE threshold in `T`. -/
theorem thresholdRead_unique_witness {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (hinc : PairwiseIncompatible lat T) {s t1 t2 : L}
    (hntop : s ≠ lat.top)
    (hmem1 : t1 ∈ T) (hle1 : lat.leq t1 s = true)
    (hmem2 : t2 ∈ T) (hle2 : lat.leq t2 s = true) :
    t1 = t2 := by
  letI := lat.decEq
  by_cases heq : t1 = t2
  · exact heq
  · have hjoin_top : lat.join t1 t2 = lat.top := hinc t1 hmem1 t2 hmem2 heq
    have hlub : lat.leq (lat.join t1 t2) s = true := lat_join_lub lat hle1 hle2
    rw [hjoin_top] at hlub
    exact False.elim (hntop (lat_top_leq_eq_top lat hlub))

/-- **LVar Non-Retraction Theorem:**
    Once `thresholdRead lat T s1 = .ok t`, any conflict-free upward growth
    `s1 ≤ s2` (`s2 ≠ top`) MUST return the exact same `.ok t` — never retracting
    to `#notYetFinal` and never flipping to another witness. -/
theorem thresholdRead_non_retraction {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (hinc : PairwiseIncompatible lat T) {s1 s2 t : L}
    (hread : thresholdRead lat T s1 = .ok t)
    (hle : lat.leq s1 s2 = true) (hntop2 : s2 ≠ lat.top) :
    thresholdRead lat T s2 = .ok t := by
  unfold thresholdRead at hread ⊢
  letI := lat.decEq
  split at hread
  · cases hread
  · cases hf1 : findThreshold lat T s1 with
    | none => rw [hf1] at hread; cases hread
    | some t1 =>
        rw [hf1] at hread
        injection hread with ht1
        subst ht1
        rcases findThreshold_some_mem_leq lat T s1 t1 hf1 with ⟨hmem1, hle1⟩
        have hle1_s2 : lat.leq t1 s2 = true := lat_leq_trans lat hle1 hle
        simp only [hntop2, ↓reduceIte]
        rcases findThreshold_exists_some lat T s2 t1 hmem1 hle1_s2 with ⟨t2, hf2⟩
        rw [hf2]
        rcases findThreshold_some_mem_leq lat T s2 t2 hf2 with ⟨hmem2, hle2⟩
        have heq := thresholdRead_unique_witness lat T hinc hntop2 hmem2 hle2 hmem1 hle1_s2
        rw [heq]

/-- **LVar Threshold-Read Monotonicity Theorem:**
    Under `PairwiseIncompatible lat T`, `s1 ≤ s2` implies
    `OutcomeRefines (thresholdRead lat T s1) (thresholdRead lat T s2)`. -/
theorem thresholdRead_monotone_refines {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (hinc : PairwiseIncompatible lat T) {s1 s2 : L}
    (hle : lat.leq s1 s2 = true) :
    OutcomeRefines (thresholdRead lat T s1) (thresholdRead lat T s2) := by
  letI := lat.decEq
  cases h1 : thresholdRead lat T s1 with
  | notYetFinal => exact OutcomeRefines.fromNotYet _
  | ok t =>
      by_cases htop2 : s2 = lat.top
      · have h2 : thresholdRead lat T s2 = .latticeConflict := by
          unfold thresholdRead; simp only [htop2, ↓reduceIte]
        rw [h2]
        exact OutcomeRefines.okToTop t
      · have h2 := thresholdRead_non_retraction lat T hinc h1 hle htop2
        rw [h2]
        exact OutcomeRefines.okSame t
  | latticeConflict =>
      unfold thresholdRead at h1
      split at h1
      · rename_i htop1
        subst htop1
        have htop2 : s2 = lat.top := lat_top_leq_eq_top lat hle
        have h2 : thresholdRead lat T s2 = .latticeConflict := by
          unfold thresholdRead; simp only [htop2, ↓reduceIte]
        rw [h2]
        exact OutcomeRefines.conflict
      · cases hf : findThreshold lat T s1 <;> rw [hf] at h1 <;> cases h1

/-- **Threshold-List Order-Independence Theorem:**
    Under `PairwiseIncompatible lat T1`, any two threshold lists `T1`, `T2` with
    the same membership produce the exact same `thresholdRead` outcome. -/
theorem thresholdRead_order_independent {L : Type} (lat : BoundedJoinLattice L)
    (T1 T2 : List L) (hinc : PairwiseIncompatible lat T1)
    (hsame : ∀ t, t ∈ T1 ↔ t ∈ T2) (s : L) :
    thresholdRead lat T1 s = thresholdRead lat T2 s := by
  unfold thresholdRead
  letI := lat.decEq
  split
  · rfl
  · rename_i hntop
    cases hf1 : findThreshold lat T1 s with
    | none =>
        have hnone1 := (findThreshold_none_iff lat T1 s).1 hf1
        have hnone2 : findThreshold lat T2 s = none :=
          (findThreshold_none_iff lat T2 s).2 (fun t ht => hnone1 t ((hsame t).2 ht))
        rw [hnone2]
    | some t1 =>
        rcases findThreshold_some_mem_leq lat T1 s t1 hf1 with ⟨hmem1, hle1⟩
        have hmem1_2 : t1 ∈ T2 := (hsame t1).1 hmem1
        rcases findThreshold_exists_some lat T2 s t1 hmem1_2 hle1 with ⟨t2, hf2⟩
        rw [hf2]
        rcases findThreshold_some_mem_leq lat T2 s t2 hf2 with ⟨hmem2, hle2⟩
        have hmem2_1 : t2 ∈ T1 := (hsame t2).2 hmem2
        have heq := thresholdRead_unique_witness lat T1 hinc hntop hmem1 hle1 hmem2_1 hle2
        rw [heq]

/-- **LVar Quasi-Determinism Theorem:**
    If two reachable states `s1` and `s2` share a conflict-free upper bound `u`
    (`s1 ≤ u`, `s2 ≤ u`, `u ≠ top`), then their threshold reads are quasi-equal. -/
theorem thresholdRead_quasi_deterministic {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (hinc : PairwiseIncompatible lat T) {s1 s2 u : L}
    (hle1 : lat.leq s1 u = true) (hle2 : lat.leq s2 u = true) (hntop : u ≠ lat.top) :
    QuasiEq (thresholdRead lat T s1) (thresholdRead lat T s2) := by
  intro v1 v2 hr1 hr2
  have hu1 := thresholdRead_non_retraction lat T hinc hr1 hle1 hntop
  have hu2 := thresholdRead_non_retraction lat T hinc hr2 hle2 hntop
  rw [hu1] at hu2
  injection hu2

/-! ### Multi-LVar Growing Store, Confluence & Freeze Barrier -/

/-- Functional store mapping LVar addresses to bounded join-semilattice states. -/
abbrev LVarStore (L : Type) := Nat → L

/-- Pointwise partial order on `LVarStore L`. -/
def storeOrder {L : Type} (lat : BoundedJoinLattice L) (st1 st2 : LVarStore L) : Prop :=
  ∀ k : Nat, lat.leq (st1 k) (st2 k) = true

/-- Monotone `put(k, v)` operation joining `v` into cell `k`. -/
def applyPut {L : Type} (lat : BoundedJoinLattice L)
    (st : LVarStore L) (k : Nat) (v : L) : LVarStore L :=
  fun k' => if k' = k then lat.join (st k) v else st k'

/-- Executing a schedule (list) of `(addr, val)` `put` operations. -/
def applyPuts {L : Type} (lat : BoundedJoinLattice L)
    (st : LVarStore L) : List (Nat × L) → LVarStore L
  | []             => st
  | (k, v) :: rest => applyPuts lat (applyPut lat st k v) rest

theorem applyPut_monotone {L : Type} (lat : BoundedJoinLattice L)
    (st : LVarStore L) (k : Nat) (v : L) :
    storeOrder lat st (applyPut lat st k v) := by
  intro k'
  unfold applyPut
  split
  · rename_i heq; subst heq; exact lat_leq_join_left lat (st k') v
  · exact lat_leq_refl lat (st k')

theorem applyPuts_monotone {L : Type} (lat : BoundedJoinLattice L)
    (st : LVarStore L) (ops : List (Nat × L)) :
    storeOrder lat st (applyPuts lat st ops) := by
  induction ops generalizing st with
  | nil => intro k; exact lat_leq_refl lat (st k)
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      intro k'
      exact lat_leq_trans lat
        (applyPut_monotone lat st k v k')
        (ih (applyPut lat st k v) k')

/-- **Store Put Commutativity:**
    Any two concurrent `put` operations commute on the LVar store! -/
theorem applyPut_comm {L : Type} (lat : BoundedJoinLattice L)
    (st : LVarStore L) (k1 k2 : Nat) (v1 v2 : L) :
    applyPut lat (applyPut lat st k1 v1) k2 v2 =
      applyPut lat (applyPut lat st k2 v2) k1 v1 := by
  funext k'
  unfold applyPut
  by_cases h1 : k' = k1 <;> by_cases h2 : k' = k2
  · subst h1
    have hk : k' = k2 := h2
    subst hk
    simp only [↓reduceIte]
    rw [lat.join_assoc, lat.join_comm v1 v2, ← lat.join_assoc]
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- **Church-Rosser Diamond Property for LVar Stores:**
    Any two diverging single-step `put` transitions rejoin in one step. -/
theorem store_diamond {L : Type} (lat : BoundedJoinLattice L)
    (st : LVarStore L) (k1 k2 : Nat) (v1 v2 : L) :
    ∃ st',
      st' = applyPut lat (applyPut lat st k1 v1) k2 v2 ∧
      st' = applyPut lat (applyPut lat st k2 v2) k1 v1 :=
  ⟨applyPut lat (applyPut lat st k1 v1) k2 v2, rfl, applyPut_comm lat st k1 k2 v1 v2⟩

/-- Pointwise join of two LVar stores. -/
def storePointwiseJoin {L : Type} (lat : BoundedJoinLattice L)
    (st1 st2 : LVarStore L) : LVarStore L :=
  fun k => lat.join (st1 k) (st2 k)

/-- **Multi-Schedule LVar Quasi-Determinism:**
    For any two reachable stores `st1`, `st2` whose pointwise join at cell `k`
    is conflict-free (`lat.join (st1 k) (st2 k) ≠ lat.top`), threshold reads at
    `k` are quasi-deterministic. -/
theorem lvar_store_quasi_deterministic {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (hinc : PairwiseIncompatible lat T)
    (st1 st2 : LVarStore L) (k : Nat)
    (hcf : lat.join (st1 k) (st2 k) ≠ lat.top) :
    QuasiEq (thresholdRead lat T (st1 k)) (thresholdRead lat T (st2 k)) :=
  thresholdRead_quasi_deterministic lat T hinc
    (lat_leq_join_left lat (st1 k) (st2 k))
    (lat_leq_join_right lat (st1 k) (st2 k))
    hcf

/-- LVar cell with explicit signer-gated freeze barrier bridging Pen-Lane to Commitment-Lane. -/
structure LVarCell (L : Type) (n : Nat) where
  epoch  : Epoch
  signer : CommitSigner n
  val    : L
  frozen : Bool

/-- Exact (non-monotone) freeze read: returns `#notYetFinal` before freeze,
    and `.ok cell.val` once sealed by a verified commitment signer. -/
def readExact {L : Type} {n : Nat} (cell : LVarCell L n) : ReadOutcome L :=
  if cell.frozen then .ok cell.val else .notYetFinal

/-- Signer-gated freeze transition: only seals the cell if `verifyAttestation` succeeds. -/
def freezeCell {L : Type} {n : Nat} (t : DeployTarget)
    (cell : LVarCell L n) (att : Attestation n) : Option (LVarCell L n) :=
  if !cell.frozen && verifyAttestation t cell.epoch cell.signer att then
    some { cell with frozen := true }
  else
    none

/-- Monotone put on an `LVarCell`: rejected once frozen (immutability after barrier). -/
def putCell {L : Type} {n : Nat} (lat : BoundedJoinLattice L)
    (cell : LVarCell L n) (v : L) : Option (LVarCell L n) :=
  if cell.frozen then none else some { cell with val := lat.join cell.val v }

theorem readExact_unfrozen_notYetFinal {L : Type} {n : Nat} (cell : LVarCell L n)
    (huf : cell.frozen = false) :
    readExact cell = .notYetFinal := by
  simp [readExact, huf]

theorem freezeCell_unlocks_exact_and_blocks_writes {L : Type} {n : Nat}
    (lat : BoundedJoinLattice L) (t : DeployTarget)
    (cell cell' : LVarCell L n) (att : Attestation n) (v : L)
    (hfr : freezeCell t cell att = some cell') :
    cell'.frozen = true ∧
    readExact cell' = .ok cell.val ∧
    putCell lat cell' v = none ∧
    verifyAttestation t cell.epoch cell.signer att = true := by
  unfold freezeCell at hfr
  split at hfr
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    injection hfr with heq
    subst heq
    exact ⟨rfl, by simp [readExact], by simp [putCell], hcond.2⟩
  · cases hfr

/-! ### Concrete Bounded Lattice Instance: `FlatLVar` (Single-Assignment IVar) -/

/-- Flat lattice with bottom, single-assigned `Nat` value, and conflict `top`. -/
inductive FlatVal where
  | bot
  | val (v : Nat)
  | top
  deriving DecidableEq, Repr

def flatJoin : FlatVal → FlatVal → FlatVal
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .val a, .val b => if a = b then .val a else .top

def flatLeq : FlatVal → FlatVal → Bool
  | .bot, _ => true
  | _, .top => true
  | .val a, .val b => decide (a = b)
  | _, _ => false

def flatValLattice : BoundedJoinLattice FlatVal where
  bot := .bot
  top := .top
  join := flatJoin
  leq := flatLeq
  decEq := inferInstance
  join_assoc := fun a b c => by
    cases a with
    | bot => cases b <;> cases c <;> rfl
    | top =>
        cases b with
        | bot => cases c <;> rfl
        | top => cases c <;> rfl
        | val y =>
            cases c with
            | bot => rfl
            | top => rfl
            | val z => by_cases h : y = z <;> simp [flatJoin, h]
    | val x =>
        cases b with
        | bot => cases c <;> rfl
        | top => cases c <;> rfl
        | val y =>
            cases c with
            | bot => by_cases h : x = y <;> simp [flatJoin, h]
            | top => by_cases h : x = y <;> simp [flatJoin, h]
            | val z =>
                by_cases h1 : x = y
                · subst h1; by_cases h2 : x = z <;> simp [flatJoin, h2]
                · by_cases h2 : y = z
                  · subst h2; simp [flatJoin, h1]
                  · simp [flatJoin, h1, h2]
  join_comm := fun a b => by
    cases a <;> cases b <;> simp [flatJoin]
    rename_i x y
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h; simp [h, h']
  join_idem := fun a => by cases a <;> simp [flatJoin]
  join_bot_left := fun a => by cases a <;> simp [flatJoin]
  join_top_left := fun a => by cases a <;> simp [flatJoin]
  leq_iff_join := fun a b => by
    cases a <;> cases b <;> simp [flatLeq, flatJoin]
    rename_i x y
    by_cases h : x = y
    · subst h; simp
    · simp [h]

/-! ============================================================================
    Part 5: Negative-Control Counterexamples & Kernel-Checked Witnesses
    ============================================================================ -/

/-- Counterexample 1: Non-majority quorum (`n = 4, req = 2`) permits split-brain!
    Disjoint subsets `{0, 1}` and `{2, 3}` both reach count `2`, violating agreement. -/
theorem counterexample_non_majority_split_brain :
    let v1 : FactStore 4 := fun i => decide (i.val < 2)
    let v2 : FactStore 4 := fun i => decide (2 ≤ i.val)
    storeCount v1 = 2 ∧ storeCount v2 = 2 ∧
    storeCount (storeInter v1 v2) = 0 ∧
    validSigner .clusterTarget (.quorum 2 : CommitSigner 4) = false := by
  decide

/-- Counterexample 2: Absence query (`qAbsent 0`) retracts `true → false` under a
    single monotone message arrival (`[] → [0]`). -/
theorem counterexample_absence_retraction :
    let q : CalmQuery 2 := .qAbsent ⟨0, by omega⟩
    evalQuery q (storeOfList 2 []) = true ∧
    evalQuery q (storeOfList 2 [⟨0, by omega⟩]) = false ∧
    classifyQuery q = .commitGen .absence := by
  decide

/-- Counterexample 3: Ordering query (`opFirst`) diverges on `[0, 1]` vs `[1, 0]`
    even though both arrival streams produce the exact same `FactStore 2`. -/
theorem counterexample_ordering_divergence :
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    storeOfList 2 [i0, i1] = storeOfList 2 [i1, i0] ∧
    evalFirstArrived [i0, i1] ≠ evalFirstArrived [i1, i0] ∧
    classifyOp .opFirst = .commitGen .ordering := by
  refine ⟨storeOfList_comm_two 2 ⟨0, by omega⟩ ⟨1, by omega⟩, by decide, rfl⟩

/-- Counterexample 4: Non-commutative choice (`opConflictingWrite false`) diverges
    on `[0, 1]` vs `[1, 0]`, forcing commitment-lane classification. -/
theorem counterexample_choice_divergence :
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    evalNonCommChoice [i0, i1] ≠ evalNonCommChoice [i1, i0] ∧
    classifyOp (.opConflictingWrite false) = .commitGen .choice ∧
    classifyOp (.opConflictingWrite true) = .penFix := by
  decide

/-- Counterexample 5: `#testGrade` evidence is rejected from `penFix` and requires
    a commitment signer when deployed on `#cluster`. -/
theorem counterexample_testGrade_fail_closed :
    classifyOp (.opMonotoneCall .testGrade) = .commitGen .choice ∧
    stageAdmitted .clusterTarget
      ({ op := .opMonotoneCall .testGrade, signer := none } : SignedStage 3) = false ∧
    stageAdmitted .clusterTarget
      ({ op := .opMonotoneCall .proofGrade, signer := none } : SignedStage 3) = true := by
  decide

/-- Counterexample 6: `#localRuntime` signer is rejected on `#cluster` target,
    while valid majority `quorum 2` over 3 nodes is admitted. -/
theorem counterexample_cluster_localRuntime_rejected :
    stageAdmitted .clusterTarget
      ({ op := .opNotContains, signer := some .localRuntime } : SignedStage 3) = false ∧
    stageAdmitted .clusterTarget
      ({ op := .opNotContains, signer := some (.quorum 2) } : SignedStage 3) = true := by
  decide

/-- Counterexample 7: Cross-epoch attestation replay is rejected fail-closed. -/
theorem counterexample_cross_epoch_replay_rejected :
    let att : Attestation 3 := {
      epoch := 1
      signer := .quorum 2
      voters := fun i => decide (i.val < 2)
      witnessToken := none
      escrowUsed := 0
      decision := true
    }
    verifyAttestation .clusterTarget 1 (.quorum 2) att = true ∧
    verifyAttestation .clusterTarget 2 (.quorum 2) att = false := by
  decide

/-- Counterexample 8: Dropping `PairwiseIncompatible` breaks order-independence
    of `thresholdRead` on `FactStore 2` (two compatible thresholds `{0}` and `{1}`
    both hold at `storeTop 2`? Even below `top`: in `FactStore 3`, `{0}` and `{1}`
    both hold at `{0, 1} ≠ top`, so `[t0, t1]` returns `t0` while `[t1, t0]` returns `t1`!). -/
theorem counterexample_compatible_thresholds_order_dependent :
    let t0 : FactStore 3 := storeSingle ⟨0, by omega⟩
    let t1 : FactStore 3 := storeSingle ⟨1, by omega⟩
    let s  : FactStore 3 := storeJoin t0 t1
    thresholdRead (factStoreLattice 3) [t0, t1] s = .ok t0 ∧
    thresholdRead (factStoreLattice 3) [t1, t0] s = .ok t1 ∧
    t0 ≠ t1 := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [storeSingle] at h0

/-- Executable witness: `FlatVal` LVar threshold read progresses deterministically
    from `#notYetFinal` (at `.bot`) to `.ok (.val 42)` (at `.val 42`), stays
    `.ok (.val 42)` under idempotent join, and escalates to `#latticeConflict`
    only on conflicting write `.val 99`. -/
theorem witness_flat_lvar_threshold_progression :
    let T : List FlatVal := [.val 42, .val 99]
    thresholdRead flatValLattice T .bot = .notYetFinal ∧
    thresholdRead flatValLattice T (.val 42) = .ok (.val 42) ∧
    thresholdRead flatValLattice T (flatJoin (.val 42) (.val 42)) = .ok (.val 42) ∧
    thresholdRead flatValLattice T (flatJoin (.val 42) (.val 99)) = .latticeConflict := by
  decide

/-- Executable witness: Pen-lane pipeline classification vs. mixed pipeline
    downgrade to commitment-lane. -/
theorem witness_pipeline_classification :
    classifyPipeline [.opWhere, .opMap, .opSemiReduce .max, .opThresholdGe 2] = .penFix ∧
    classifyPipeline [.opWhere, .opNotContains, .opMap] = .commitGen .absence ∧
    classifyPipeline [.opMap, .opTopK 5] = .commitGen .ordering ∧
    classifyPipeline [.opMap, .opFinalSum] = .commitGen .finalAggregation := by
  decide

/-! ============================================================================
    Part 6: Master Composition Theorem & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- **Master Soundness Theorem (`w94_lean_01_promise_calm_lanes`):**
    Unifies all four verified pillars:
    1. Promise Theory autonomy (no external `give` imposition).
    2. Complete CALM pen-lane vs. commitment-lane separation (pen-lane ⇒
       monotone & non-retracting; absence/ordering/choice/finalAgg fail closed).
    3. Signer accountability (fail-closed validation, epoch binding, and
       majority-quorum no-split-brain agreement).
    4. LVar `#notYetFinal` threshold-read monotonicity, non-retraction, and
       quasi-determinism under pairwise-incompatible thresholds. -/
theorem master_promise_calm_lvar_soundness
    {n : Nat} {L : Type} (lat : BoundedJoinLattice L)
    (T : List L) (hinc : PairwiseIncompatible lat T) :
    -- (1) Promise Theory autonomy: no agent can impose `give` on another
    (∀ issuer target p, target ≠ issuer → p.polarity = .give → p.promiser = target →
        autonomousValid issuer p = false) ∧
    -- (2) Complete CALM lane classification: penFix ⇒ monotone & non-retracting
    (∀ q : CalmQuery n, classifyQuery q = .penFix →
        MonotonePred (evalQuery q) ∧
        ∀ xs ys, evalQuery q (storeOfList n xs) = true →
          evalQuery q (storeOfList n (xs ++ ys)) = true) ∧
    -- (3) Signer accountability: majority quorum guarantees no split-brain
    (∀ t e req (att1 att2 : Attestation n),
        verifyAttestation t e (.quorum req) att1 = true →
        verifyAttestation t e (.quorum req) att2 = true →
        NonEquivocating att1 att2 →
        att1.decision = att2.decision) ∧
    -- (4) LVar threshold-read monotonicity & quasi-determinism
    (∀ s1 s2 : L, lat.leq s1 s2 = true →
        OutcomeRefines (thresholdRead lat T s1) (thresholdRead lat T s2)) ∧
    (∀ s1 s2 u : L, lat.leq s1 u = true → lat.leq s2 u = true → u ≠ lat.top →
        QuasiEq (thresholdRead lat T s1) (thresholdRead lat T s2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact autonomy_no_imposition
  · intro q hpen
    exact ⟨penFix_query_monotone q hpen,
      fun xs ys htrue => penFix_query_no_retraction q hpen xs ys htrue⟩
  · intro t e req att1 att2 hv1 hv2 hhonest
    exact quorum_no_split_brain t e req att1 att2 hv1 hv2 hhonest
  · intro s1 s2 hle
    exact thresholdRead_monotone_refines lat T hinc hle
  · intro s1 s2 u h1 h2 hntop
    exact thresholdRead_quasi_deterministic lat T hinc h1 h2 hntop

end ZedVerify.PromiseTheoryCalmLaneSound
