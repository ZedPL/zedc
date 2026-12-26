/-
  Promise Theory + Complete CALM Monotonicity Theorem
  Zero-trust standalone Lean 4 formalization (`Init` only, zero Mathlib, zero axioms).

  Mechanizes:
  1. Bounded join-semilattice (`JoinSemilattice`) and derived partial order (`le`)
     with reflexivity, antisymmetry, transitivity, bottom, monotonicity, and LUB laws.
  2. Unordered message-set accumulation (`accum`, `accumFromBot`) over finite traces,
     proving set-monotonicity, inflationarity, arrival-order & duplication invariance
     (`calm_order_duplication_invariance`), and existence + uniqueness of the least
     upper bound (`calm_unique_lub`).
  3. Complete CALM monotone-query convergence (`calm_monotone_query_converges`),
     join-homomorphism commutation (`calm_joinHom_commutes`), and Bool-lattice
     permanence of monotone threshold queries.
  4. Concrete Promise Theory operational model (`AgentId`, `PromiseMsg`, `PromiseVec`,
     `admitPromise`) with autonomy / non-imposition (`imposition_no_effect`),
     scope isolation (`autonomous_scope_isolation`), replica convergence, and
     coordination-free quorum stability (`quorum_calm_stable`).
  5. Negative-control counterexamples proving commutativity, idempotence, query
     monotonicity, and the Promise Theory autonomy guard are each strictly necessary.
-/
namespace ZedVerify.CalmPromiseMonotonic

/-! ## 1. Bounded Join-Semilattice and Derived Partial Order -/

/-- A bounded join-semilattice `(L, ⊥, ⊔)` axiomatized algebraically. -/
class JoinSemilattice (L : Type) where
  bot : L
  join : L → L → L
  join_assoc : ∀ a b c : L, join (join a b) c = join a (join b c)
  join_comm : ∀ a b : L, join a b = join b a
  join_idem : ∀ a : L, join a a = a
  bot_join : ∀ a : L, join bot a = a

export JoinSemilattice (bot join join_assoc join_comm join_idem bot_join)

/-- Induced partial order on a join-semilattice: `a ≤ b ↔ a ⊔ b = b`. -/
def le {L : Type} [JoinSemilattice L] (a b : L) : Prop := join a b = b

theorem join_bot {L : Type} [JoinSemilattice L] (a : L) : join a bot = a := by
  rw [join_comm, bot_join]

theorem le_refl {L : Type} [JoinSemilattice L] (a : L) : le a a := join_idem a

theorem le_antisymm {L : Type} [JoinSemilattice L] {a b : L}
    (hab : le a b) (hba : le b a) : a = b := by
  have h2 : join a b = a := by rw [join_comm]; exact hba
  exact h2.symm.trans hab

theorem le_trans {L : Type} [JoinSemilattice L] {a b c : L}
    (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  calc join a c
      = join a (join b c) := by rw [hbc]
    _ = join (join a b) c := by rw [join_assoc]
    _ = join b c := by rw [hab]
    _ = c := hbc

theorem bot_le {L : Type} [JoinSemilattice L] (a : L) : le bot a := bot_join a

theorem le_join_left {L : Type} [JoinSemilattice L] (a b : L) : le a (join a b) := by
  unfold le; rw [← join_assoc, join_idem]

theorem le_join_right {L : Type} [JoinSemilattice L] (a b : L) : le b (join a b) := by
  rw [join_comm]; exact le_join_left b a

theorem join_lub {L : Type} [JoinSemilattice L] {a b c : L}
    (hac : le a c) (hbc : le b c) : le (join a b) c := by
  unfold le at hac hbc ⊢; rw [join_assoc, hbc, hac]

theorem join_mono {L : Type} [JoinSemilattice L] {a₁ a₂ b₁ b₂ : L}
    (ha : le a₁ a₂) (hb : le b₁ b₂) : le (join a₁ b₁) (join a₂ b₂) :=
  join_lub (le_trans ha (le_join_left a₂ b₂)) (le_trans hb (le_join_right a₂ b₂))

/-! ## 2. Unordered Message-Set Accumulation & Complete CALM Convergence -/

/-- Left-fold join-semilattice accumulation of a message trace from initial state `init`. -/
def accum {M L : Type} [JoinSemilattice L] (eval : M → L) (init : L) (ms : List M) : L :=
  ms.foldl (fun acc m => join acc (eval m)) init

/-- Accumulation starting from the bottom element `⊥`. -/
def accumFromBot {M L : Type} [JoinSemilattice L] (eval : M → L) (ms : List M) : L :=
  accum eval bot ms

theorem accum_nil {M L : Type} [JoinSemilattice L] (eval : M → L) (init : L) :
    accum eval init [] = init := rfl

theorem accum_cons {M L : Type} [JoinSemilattice L] (eval : M → L) (init : L)
    (m : M) (ms : List M) :
    accum eval init (m :: ms) = accum eval (join init (eval m)) ms := rfl

/-- Shifting the initial state out of `accum` via associativity of `⊔`. -/
theorem accum_shift {M L : Type} [JoinSemilattice L] (eval : M → L) :
    ∀ (ms : List M) (init : L), accum eval init ms = join init (accumFromBot eval ms)
  | [], init => by simp [accum, accumFromBot, join_bot]
  | m :: ms, init => by
      simp only [accum_cons, accumFromBot]
      rw [accum_shift eval ms (join init (eval m)), accum_shift eval ms (join bot (eval m))]
      rw [bot_join, join_assoc]

theorem accum_append {M L : Type} [JoinSemilattice L] (eval : M → L)
    (init : L) (ms₁ ms₂ : List M) :
    accum eval init (ms₁ ++ ms₂) = join (accum eval init ms₁) (accumFromBot eval ms₂) := by
  unfold accum; rw [List.foldl_append]
  exact accum_shift eval ms₂ (List.foldl (fun acc m => join acc (eval m)) init ms₁)

/-- Accumulation is inflationary: new messages never decrease the state. -/
theorem accum_inflationary {M L : Type} [JoinSemilattice L] (eval : M → L)
    (init : L) (ms : List M) : le init (accum eval init ms) := by
  rw [accum_shift]; exact le_join_left init (accumFromBot eval ms)

/-- Accumulation is monotone in the initial state. -/
theorem accum_mono_init {M L : Type} [JoinSemilattice L] (eval : M → L)
    {s₁ s₂ : L} (hs : le s₁ s₂) (ms : List M) :
    le (accum eval s₁ ms) (accum eval s₂ ms) := by
  rw [accum_shift, accum_shift]; exact join_mono hs (le_refl _)

/-- Every message in `ms` is bounded above by the accumulated state. -/
theorem mem_le_accum {M L : Type} [JoinSemilattice L] (eval : M → L) :
    ∀ (ms : List M) (init : L) {m : M}, m ∈ ms → le (eval m) (accum eval init ms)
  | [], _, _, h => nomatch h
  | x :: xs, init, m, h => by
      rw [accum_cons]
      cases h with
      | head => exact le_trans (le_join_right init (eval x)) (accum_inflationary eval _ xs)
      | tail _ hmem => exact mem_le_accum eval xs (join init (eval x)) hmem

/-- Universal LUB property: any upper bound of `init` and all `eval m` bounds `accum`. -/
theorem accum_lub {M L : Type} [JoinSemilattice L] (eval : M → L) :
    ∀ (ms : List M) (init u : L),
      le init u → (∀ m, m ∈ ms → le (eval m) u) → le (accum eval init ms) u
  | [], _, _, hinit, _ => hinit
  | x :: xs, init, u, hinit, hall => by
      rw [accum_cons]
      apply accum_lub eval xs (join init (eval x)) u
      · exact join_lub hinit (hall x (List.Mem.head xs))
      · intro m hm; exact hall m (List.Mem.tail x hm)

/-- Set inclusion and extensional set equality over message traces (ignoring order & duplicates). -/
def MsgSubset {M : Type} (ms₁ ms₂ : List M) : Prop := ∀ m, m ∈ ms₁ → m ∈ ms₂
def SameMsgSet {M : Type} (ms₁ ms₂ : List M) : Prop := ∀ m, m ∈ ms₁ ↔ m ∈ ms₂

/-- Subset monotonicity: delivering a superset of messages yields a `≤`-larger state. -/
theorem accum_le_of_subset {M L : Type} [JoinSemilattice L] (eval : M → L)
    {ms₁ ms₂ : List M} (hsub : MsgSubset ms₁ ms₂) :
    le (accumFromBot eval ms₁) (accumFromBot eval ms₂) := by
  apply accum_lub eval ms₁ bot (accumFromBot eval ms₂) (bot_le _)
  intro m hm; exact mem_le_accum eval ms₂ bot (hsub m hm)

/-- Complete CALM arrival-order and duplication invariance from `⊥`. -/
theorem calm_order_duplication_invariance {M L : Type} [JoinSemilattice L] (eval : M → L)
    {ms₁ ms₂ : List M} (heq : SameMsgSet ms₁ ms₂) :
    accumFromBot eval ms₁ = accumFromBot eval ms₂ :=
  le_antisymm
    (accum_le_of_subset eval (fun m hm => (heq m).mp hm))
    (accum_le_of_subset eval (fun m hm => (heq m).mpr hm))

/-- Generalized CALM invariance from any common initial state `init`. -/
theorem calm_order_duplication_invariance_init {M L : Type} [JoinSemilattice L]
    (eval : M → L) (init : L) {ms₁ ms₂ : List M} (heq : SameMsgSet ms₁ ms₂) :
    accum eval init ms₁ = accum eval init ms₂ := by
  rw [accum_shift, accum_shift, calm_order_duplication_invariance eval heq]

/--
  Complete CALM Unique Least Upper Bound Theorem:
  For any finite unordered message set `ms`, `accumFromBot eval ms` is an upper bound
  of `{ eval m | m ∈ ms }`, is below every other upper bound, and is the unique element
  with that property.
-/
theorem calm_unique_lub {M L : Type} [JoinSemilattice L] (eval : M → L) (ms : List M) :
    (∀ m, m ∈ ms → le (eval m) (accumFromBot eval ms)) ∧
    (∀ u, (∀ m, m ∈ ms → le (eval m) u) → le (accumFromBot eval ms) u) ∧
    (∀ v, (∀ m, m ∈ ms → le (eval m) v) →
          (∀ u, (∀ m, m ∈ ms → le (eval m) u) → le v u) →
          v = accumFromBot eval ms) := by
  refine ⟨fun m hm => mem_le_accum eval ms bot hm,
          fun u hu => accum_lub eval ms bot u (bot_le u) hu, ?_⟩
  intro v hv_ub hv_least
  exact le_antisymm
    (hv_least (accumFromBot eval ms) (fun m hm => mem_le_accum eval ms bot hm))
    (accum_lub eval ms bot v (bot_le v) hv_ub)

/-! ## 3. Monotone Queries, Join-Homomorphisms, and Coordination-Free Determinism -/

/-- A function between join-semilattices is monotone iff it preserves `≤`. -/
def Monotone {L₁ L₂ : Type} [JoinSemilattice L₁] [JoinSemilattice L₂] (f : L₁ → L₂) : Prop :=
  ∀ a b, le a b → le (f a) (f b)

/-- A bounded join-semilattice homomorphism preserves `⊥` and `⊔`. -/
structure JoinHom {L₁ L₂ : Type} [JoinSemilattice L₁] [JoinSemilattice L₂] (f : L₁ → L₂) : Prop where
  map_bot : f bot = bot
  map_join : ∀ a b, f (join a b) = join (f a) (f b)

theorem joinHom_monotone {L₁ L₂ : Type} [JoinSemilattice L₁] [JoinSemilattice L₂]
    {f : L₁ → L₂} (hf : JoinHom f) : Monotone f := by
  intro a b hab; unfold le at hab ⊢; rw [← hf.map_join, hab]

/--
  Complete CALM Monotone Query Convergence:
  Every monotone query `f` over accumulated lattice state is prefix-monotone as more
  messages arrive and strictly deterministic across all permutations and duplications.
-/
theorem calm_monotone_query_converges {M L₁ L₂ : Type}
    [JoinSemilattice L₁] [JoinSemilattice L₂]
    (eval : M → L₁) {f : L₁ → L₂} (hf : Monotone f) :
    (∀ ms₁ ms₂, MsgSubset ms₁ ms₂ →
      le (f (accumFromBot eval ms₁)) (f (accumFromBot eval ms₂))) ∧
    (∀ ms₁ ms₂, SameMsgSet ms₁ ms₂ →
      f (accumFromBot eval ms₁) = f (accumFromBot eval ms₂)) :=
  ⟨fun _ _ hsub => hf _ _ (accum_le_of_subset eval hsub),
   fun _ _ heq => by rw [calm_order_duplication_invariance eval heq]⟩

/-- Join-homomorphisms commute directly with unordered message-set accumulation. -/
theorem calm_joinHom_commutes {M L₁ L₂ : Type}
    [JoinSemilattice L₁] [JoinSemilattice L₂]
    (eval : M → L₁) {f : L₁ → L₂} (hf : JoinHom f) :
    ∀ (ms : List M), f (accumFromBot eval ms) = accumFromBot (fun m => f (eval m)) ms
  | [] => hf.map_bot
  | m :: ms => by
      simp only [accumFromBot, accum_cons, bot_join]
      rw [accum_shift eval ms (eval m), accum_shift (fun x => f (eval x)) ms (f (eval m))]
      rw [hf.map_join, calm_joinHom_commutes eval hf ms]

/-- Boolean threshold lattice `(Bool, false, ||)`. -/
instance : JoinSemilattice Bool where
  bot := false
  join := or
  join_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  join_comm := by intro a b; cases a <;> cases b <;> rfl
  join_idem := by intro a; cases a <;> rfl
  bot_join := by intro a; cases a <;> rfl

/-- Once a monotone `Bool`-valued query becomes `true`, no additional messages can retract it. -/
theorem calm_bool_query_permanent {M L : Type} [JoinSemilattice L]
    (eval : M → L) {q : L → Bool} (hq : Monotone q)
    {ms₁ ms₂ : List M} (hsub : MsgSubset ms₁ ms₂)
    (htrue : q (accumFromBot eval ms₁) = true) :
    q (accumFromBot eval ms₂) = true := by
  have hle : le (q (accumFromBot eval ms₁)) (q (accumFromBot eval ms₂)) :=
    hq _ _ (accum_le_of_subset eval hsub)
  unfold le at hle; rw [htrue] at hle
  change (true || q (accumFromBot eval ms₂)) = q (accumFromBot eval ms₂) at hle
  simpa using hle.symm

/-! ## 4. Promise Theory Operational Model (Autonomous Agents & Quorum CALM) -/

/-- Four autonomous agents in a Promise Theory cluster. -/
inductive AgentId where | a0 | a1 | a2 | a3 deriving DecidableEq, Repr

/-- A signed promise message: `promiser` commits to monotonic `epoch`, attested by `signer`. -/
structure PromiseMsg where
  promiser : AgentId
  signer : AgentId
  epoch : Nat
  deriving DecidableEq, Repr

/-- Per-agent monotonic commitment vector `(Nat⁴, 0, pointwise max)`. -/
structure PromiseVec where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  deriving DecidableEq, Repr

def PromiseVec.slot (v : PromiseVec) : AgentId → Nat
  | .a0 => v.v0 | .a1 => v.v1 | .a2 => v.v2 | .a3 => v.v3

def PromiseVec.singleton (a : AgentId) (e : Nat) : PromiseVec :=
  match a with
  | .a0 => ⟨e, 0, 0, 0⟩ | .a1 => ⟨0, e, 0, 0⟩
  | .a2 => ⟨0, 0, e, 0⟩ | .a3 => ⟨0, 0, 0, e⟩

private theorem nat_max_assoc (a b c : Nat) :
    Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) := by
  simp only [Nat.max_def]; repeat (first | split | omega)
private theorem nat_max_comm (a b : Nat) : Nat.max a b = Nat.max b a := by
  simp only [Nat.max_def]; repeat (first | split | omega)
private theorem nat_max_idem (a : Nat) : Nat.max a a = a := by
  simp only [Nat.max_def]; split <;> omega
private theorem nat_zero_max (a : Nat) : Nat.max 0 a = a := by
  simp only [Nat.max_def]; split <;> omega
private theorem nat_max_zero (a : Nat) : Nat.max a 0 = a := by
  simp only [Nat.max_def]; split <;> omega
private theorem nat_le_of_max_eq {a b : Nat} (h : Nat.max a b = b) : a ≤ b := by
  simp only [Nat.max_def] at h; split at h <;> omega

instance : JoinSemilattice PromiseVec where
  bot := ⟨0, 0, 0, 0⟩
  join u v := ⟨Nat.max u.v0 v.v0, Nat.max u.v1 v.v1, Nat.max u.v2 v.v2, Nat.max u.v3 v.v3⟩
  join_assoc := by
    intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    simp only [PromiseVec.mk.injEq]
    exact ⟨nat_max_assoc _ _ _, nat_max_assoc _ _ _, nat_max_assoc _ _ _, nat_max_assoc _ _ _⟩
  join_comm := by
    intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp only [PromiseVec.mk.injEq]
    exact ⟨nat_max_comm _ _, nat_max_comm _ _, nat_max_comm _ _, nat_max_comm _ _⟩
  join_idem := by
    intro ⟨a0, a1, a2, a3⟩
    simp only [PromiseVec.mk.injEq]
    exact ⟨nat_max_idem _, nat_max_idem _, nat_max_idem _, nat_max_idem _⟩
  bot_join := by
    intro ⟨a0, a1, a2, a3⟩
    simp only [PromiseVec.mk.injEq]
    exact ⟨nat_zero_max _, nat_zero_max _, nat_zero_max _, nat_zero_max _⟩

/--
  Promise Theory admission filter:
  An autonomous agent can only make promises about its own behavior (`signer = promiser`).
  External impositions (`signer ≠ promiser`) evaluate to `⊥` and have zero effect.
-/
def admitPromise (m : PromiseMsg) : PromiseVec :=
  if m.signer = m.promiser then PromiseVec.singleton m.promiser m.epoch else bot

/-- Non-imposition: an external imposition (`signer ≠ promiser`) evaluates to `⊥`. -/
theorem imposition_no_effect (m : PromiseMsg) (himp : m.signer ≠ m.promiser) :
    admitPromise m = bot := by
  unfold admitPromise; simp [himp]

private theorem slot_join (u v : PromiseVec) (a : AgentId) :
    (join u v).slot a = Nat.max (u.slot a) (v.slot a) := by
  cases a <;> rfl

private theorem slot_admit_ne (m : PromiseMsg) (a : AgentId) (hne : m.promiser ≠ a) :
    (admitPromise m).slot a = 0 := by
  unfold admitPromise
  split
  · cases hm : m.promiser <;> cases a <;> simp_all [PromiseVec.singleton, PromiseVec.slot]
  · cases a <;> rfl

/-- Promise Theory Autonomous Scope Isolation: other promisers cannot alter agent `a`'s state. -/
theorem autonomous_scope_isolation (a : AgentId) :
    ∀ (ms : List PromiseMsg) (init : PromiseVec),
      (∀ m, m ∈ ms → m.promiser ≠ a) →
      (accum admitPromise init ms).slot a = init.slot a
  | [], _, _ => rfl
  | x :: xs, init, hall => by
      rw [accum_cons]
      have hx : x.promiser ≠ a := hall x (List.Mem.head xs)
      have hxs : ∀ m, m ∈ xs → m.promiser ≠ a := fun m hm => hall m (List.Mem.tail x hm)
      rw [autonomous_scope_isolation a xs (join init (admitPromise x)) hxs]
      rw [slot_join, slot_admit_ne x a hx, nat_max_zero]

/-- End-to-end Promise Theory replica convergence: arrival order & duplicates do not matter. -/
theorem promise_replica_convergence {ms₁ ms₂ : List PromiseMsg} (heq : SameMsgSet ms₁ ms₂) :
    accumFromBot admitPromise ms₁ = accumFromBot admitPromise ms₂ :=
  calm_order_duplication_invariance admitPromise heq

/-- Count how many of the 4 autonomous agents have reached at least `target` epoch. -/
def countAtLeast (target : Nat) (v : PromiseVec) : Nat :=
  (if target ≤ v.v0 then 1 else 0) + (if target ≤ v.v1 then 1 else 0) +
  (if target ≤ v.v2 then 1 else 0) + (if target ≤ v.v3 then 1 else 0)

/-- Quorum predicate: at least `q` agents have autonomously promised epoch `≥ target`. -/
def quorumReached (q target : Nat) (v : PromiseVec) : Bool :=
  decide (q ≤ countAtLeast target v)

theorem promiseVec_le_slots {u v : PromiseVec} (h : le u v) :
    u.v0 ≤ v.v0 ∧ u.v1 ≤ v.v1 ∧ u.v2 ≤ v.v2 ∧ u.v3 ≤ v.v3 := by
  unfold le at h
  cases u with | mk u0 u1 u2 u3 =>
  cases v with | mk v0 v1 v2 v3 =>
  change PromiseVec.mk (Nat.max u0 v0) (Nat.max u1 v1) (Nat.max u2 v2) (Nat.max u3 v3) =
         PromiseVec.mk v0 v1 v2 v3 at h
  simp only [PromiseVec.mk.injEq] at h
  exact ⟨nat_le_of_max_eq h.1, nat_le_of_max_eq h.2.1,
         nat_le_of_max_eq h.2.2.1, nat_le_of_max_eq h.2.2.2⟩

private theorem ind_mono {t a b : Nat} (h : a ≤ b) :
    (if t ≤ a then 1 else 0) ≤ (if t ≤ b then 1 else 0) := by
  split <;> split <;> omega

/-- Quorum attainment is a monotone `PromiseVec → Bool` query. -/
theorem quorumReached_monotone (q target : Nat) : Monotone (quorumReached q target) := by
  intro u v huv
  have ⟨h0, h1, h2, h3⟩ := promiseVec_le_slots huv
  have hcnt : countAtLeast target u ≤ countAtLeast target v := by
    unfold countAtLeast
    have i0 := ind_mono (t := target) h0; have i1 := ind_mono (t := target) h1
    have i2 := ind_mono (t := target) h2; have i3 := ind_mono (t := target) h3
    omega
  unfold le quorumReached
  change (decide (q ≤ countAtLeast target u) || decide (q ≤ countAtLeast target v)) =
         decide (q ≤ countAtLeast target v)
  by_cases hqu : q ≤ countAtLeast target u
  · have hqv : q ≤ countAtLeast target v := Nat.le_trans hqu hcnt
    simp [hqu, hqv]
  · simp [hqu]

/--
  Coordination-Free Quorum Stability (CALM applied to Promise Theory):
  Once a quorum is reached on any delivered message trace `ms₁`, it remains permanently
  reached on every superset trace `ms₂` regardless of arrival order or duplicates.
-/
theorem quorum_calm_stable (q target : Nat) {ms₁ ms₂ : List PromiseMsg}
    (hsub : MsgSubset ms₁ ms₂)
    (hreached : quorumReached q target (accumFromBot admitPromise ms₁) = true) :
    quorumReached q target (accumFromBot admitPromise ms₂) = true :=
  calm_bool_query_permanent admitPromise (quorumReached_monotone q target) hsub hreached

/-! ## 5. Negative-Control Counterexamples (Necessity of Each Precondition) -/

/-- Counterexample 1: Non-commutative overwrite (`LWW`) breaks order-independence. -/
theorem neg_noncomm_order_dependent :
    ∃ (ms₁ ms₂ : List Nat), SameMsgSet ms₁ ms₂ ∧
      ms₁.foldl (fun _ x => x) 0 ≠ ms₂.foldl (fun _ x => x) 0 := by
  refine ⟨[1, 2], [2, 1], ?_, by decide⟩
  intro m; simp [or_comm]

/-- Counterexample 2: Non-idempotent addition (`+`) breaks duplication-invariance. -/
theorem neg_nonidem_dup_dependent :
    ∃ (ms₁ ms₂ : List Nat), SameMsgSet ms₁ ms₂ ∧
      ms₁.foldl Nat.add 0 ≠ ms₂.foldl Nat.add 0 := by
  refine ⟨[1], [1, 1], ?_, by decide⟩
  intro m; simp

/-- Counterexample 3: Non-monotone negation query (`a0` still at epoch 0) is unstable. -/
theorem neg_nonmono_query_unstable :
    let qNonMono : PromiseVec → Bool := fun v => decide (v.v0 = 0)
    let p : PromiseMsg := ⟨.a0, .a0, 1⟩
    MsgSubset ([] : List PromiseMsg) [p] ∧
    qNonMono (accumFromBot admitPromise []) = true ∧
    qNonMono (accumFromBot admitPromise [p]) = false :=
  ⟨(fun _ hm => nomatch hm), rfl, rfl⟩

/-- Counterexample 4: Dropping the Promise Theory autonomy guard allows external imposition. -/
theorem neg_missing_autonomy_guard_allows_imposition :
    let unguardedAdmit : PromiseMsg → PromiseVec :=
      fun m => PromiseVec.singleton m.promiser m.epoch
    let forged : PromiseMsg := ⟨.a0, .a1, 7⟩
    forged.signer ≠ forged.promiser ∧
    (admitPromise forged).slot .a0 = 0 ∧
    (unguardedAdmit forged).slot .a0 = 7 :=
  ⟨by decide, rfl, rfl⟩

end ZedVerify.CalmPromiseMonotonic
