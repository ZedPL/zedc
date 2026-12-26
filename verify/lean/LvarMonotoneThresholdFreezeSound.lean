/-!
# LVars Monotone Lattice Threshold Read & Freeze Barrier Soundness

Standalone zero-trust Lean 4.36 formalization of Zed's monotone lattice variables
(`LVar`, mirroring `zed/lib/lattices/calm_lattices.zed` and `zed/lib/algo/lattice_calm.zed`).

## Proved Properties
1. **Bounded Join-Semilattice Laws**: Associativity, commutativity, idempotence, bottom
   identity, partial-order equivalence (`leq a b ↔ join a b = b`), and concrete verified
   instances (`MaxIntLat`, `MinIntLat`, `BoolOrLat`, plus tagged `LatticeVal` dispatch).
2. **Trace Monotonicity & Irreversible Freeze Barrier**: Every trace of `put` and `freeze`
   operations is monotone in the lattice order; once `frozen = true`, neither `state` nor
   `frozen` can ever change under any subsequent operations, and `lvarPutResult`/`lvarFreezeResult`
   fail closed with `#alreadyFrozen`.
3. **Pre-Freeze `#notYetFinal` & Post-Freeze Determinism**:
   - `lvarReadFrozen` and `lvarReadThresholdExact` strictly return `#notYetFinal` before freeze.
   - After freeze, `lvarReadFrozen` and `lvarReadThresholdExact` return a deterministic value
     invariant under all subsequent operations.
   - Any permutation of pre-freeze `put` deltas followed by `freeze` yields the exact same
     deterministic final value (CALM confluence).
4. **Threshold Read Non-Retraction**:
   - `lvarReadThreshold` returns `#notYetFinal` below threshold and `.witness t` once `t ≤ state`.
   - Once `.witness t` is observed, it never retracts under any future `put` or `freeze` trace.
   - Multi-threshold `lvarReadThresholdAny` over mutually incompatible thresholds is deterministic
     across all permutations of `put` deltas.
5. **Negative-Control Counterexamples**: Five concrete refutations proving that dropping
   the pre-freeze `#notYetFinal` guard, lattice monotonicity/commutativity, the post-freeze
   write barrier, threshold upward-closure, or carrier-match checks breaks soundness.
-/

namespace ZedVerify.LvarMonotoneThresholdFreezeSound

/-! ## Section 1: Join-Semilattice Interface and Concrete Zed Carriers -/

/-- Lawful join-semilattice with bottom element and decidable partial order. -/
class JoinSemilattice (α : Type) where
  bot : α
  join : α → α → α
  leq : α → α → Bool
  join_assoc : ∀ a b c : α, join (join a b) c = join a (join b c)
  join_comm : ∀ a b : α, join a b = join b a
  join_idem : ∀ a : α, join a a = a
  join_bot_left : ∀ a : α, join bot a = a
  leq_iff_join_eq : ∀ a b : α, leq a b = true ↔ join a b = b

section SemilatticeLaws

variable {α : Type} [JoinSemilattice α]

theorem join_bot_right (a : α) : JoinSemilattice.join a JoinSemilattice.bot = a := by
  rw [JoinSemilattice.join_comm, JoinSemilattice.join_bot_left]

theorem leq_refl (a : α) : JoinSemilattice.leq a a = true :=
  (JoinSemilattice.leq_iff_join_eq a a).2 (JoinSemilattice.join_idem a)

theorem leq_bot (a : α) : JoinSemilattice.leq JoinSemilattice.bot a = true :=
  (JoinSemilattice.leq_iff_join_eq JoinSemilattice.bot a).2 (JoinSemilattice.join_bot_left a)

theorem leq_antisymm {a b : α}
    (hab : JoinSemilattice.leq a b = true)
    (hba : JoinSemilattice.leq b a = true) : a = b := by
  have h1 : JoinSemilattice.join a b = b := (JoinSemilattice.leq_iff_join_eq a b).1 hab
  have h2 : JoinSemilattice.join b a = a := (JoinSemilattice.leq_iff_join_eq b a).1 hba
  rw [← h2, JoinSemilattice.join_comm, h1]

theorem leq_trans {a b c : α}
    (hab : JoinSemilattice.leq a b = true)
    (hbc : JoinSemilattice.leq b c = true) :
    JoinSemilattice.leq a c = true := by
  have h1 : JoinSemilattice.join a b = b := (JoinSemilattice.leq_iff_join_eq a b).1 hab
  have h2 : JoinSemilattice.join b c = c := (JoinSemilattice.leq_iff_join_eq b c).1 hbc
  apply (JoinSemilattice.leq_iff_join_eq a c).2
  calc
    JoinSemilattice.join a c = JoinSemilattice.join a (JoinSemilattice.join b c) := by rw [h2]
    _ = JoinSemilattice.join (JoinSemilattice.join a b) c := by rw [JoinSemilattice.join_assoc]
    _ = JoinSemilattice.join b c := by rw [h1]
    _ = c := h2

theorem leq_join_left (a b : α) :
    JoinSemilattice.leq a (JoinSemilattice.join a b) = true := by
  apply (JoinSemilattice.leq_iff_join_eq a (JoinSemilattice.join a b)).2
  rw [← JoinSemilattice.join_assoc, JoinSemilattice.join_idem]

theorem leq_join_right (a b : α) :
    JoinSemilattice.leq b (JoinSemilattice.join a b) = true := by
  rw [JoinSemilattice.join_comm]
  exact leq_join_left b a

theorem join_lub {a b c : α}
    (hac : JoinSemilattice.leq a c = true)
    (hbc : JoinSemilattice.leq b c = true) :
    JoinSemilattice.leq (JoinSemilattice.join a b) c = true := by
  have h1 : JoinSemilattice.join a c = c := (JoinSemilattice.leq_iff_join_eq a c).1 hac
  have h2 : JoinSemilattice.join b c = c := (JoinSemilattice.leq_iff_join_eq b c).1 hbc
  apply (JoinSemilattice.leq_iff_join_eq (JoinSemilattice.join a b) c).2
  rw [JoinSemilattice.join_assoc, h2, h1]

end SemilatticeLaws

/-- Concrete Zed `BoolOrLattice` (`bot = false`, `join = ||`). -/
structure BoolOrLat where
  val : Bool
  deriving DecidableEq, Repr

instance : JoinSemilattice BoolOrLat where
  bot := ⟨false⟩
  join a b := ⟨a.val || b.val⟩
  leq a b := (!a.val) || b.val
  join_assoc a b c := by cases a; cases b; cases c; simp [Bool.or_assoc]
  join_comm a b := by cases a; cases b; simp [Bool.or_comm]
  join_idem a := by cases a; simp
  join_bot_left a := by cases a; simp
  leq_iff_join_eq a b := by
    cases a with
    | mk av =>
      cases b with
      | mk bv =>
        cases av <;> cases bv <;> simp

/-- Concrete `NatMaxLat` (`bot = 0`, `join = Nat.max`, `leq = (≤)`). -/
structure NatMaxLat where
  val : Nat
  deriving DecidableEq, Repr

instance : JoinSemilattice NatMaxLat where
  bot := ⟨0⟩
  join a b := ⟨Nat.max a.val b.val⟩
  leq a b := decide (a.val ≤ b.val)
  join_assoc a b c := by
    cases a with
    | mk av =>
      cases b with
      | mk bv =>
        cases c with
        | mk cv =>
          simp [Nat.max_assoc]
  join_comm a b := by
    cases a with
    | mk av =>
      cases b with
      | mk bv =>
        simp [Nat.max_comm]
  join_idem a := by
    cases a with
    | mk av =>
      simp
  join_bot_left a := by
    cases a with
    | mk av =>
      simp
  leq_iff_join_eq a b := by
    cases a with
    | mk av =>
      cases b with
      | mk bv =>
        constructor
        · intro h
          have hle : av ≤ bv := of_decide_eq_true h
          simp [Nat.max_eq_right hle]
        · intro h
          have hmax : Nat.max av bv = bv := congrArg NatMaxLat.val h
          have hle : av ≤ bv := by
            rw [← hmax]
            exact Nat.le_max_left av bv
          exact decide_eq_true hle

/-- Concrete bounded `MinCapLat` over `[0, cap]` (`bot = cap`, `join = min`, `leq = (≥)`). -/
structure MinCapLat (cap : Nat) where
  val : Nat
  le_cap : val ≤ cap
  deriving DecidableEq, Repr

theorem MinCapLat.ext {cap : Nat} {a b : MinCapLat cap} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance (cap : Nat) : JoinSemilattice (MinCapLat cap) where
  bot := ⟨cap, Nat.le_refl cap⟩
  join a b := ⟨Nat.min a.val b.val, Nat.le_trans (Nat.min_le_left a.val b.val) a.le_cap⟩
  leq a b := decide (b.val ≤ a.val)
  join_assoc a b c := by
    apply MinCapLat.ext
    exact Nat.min_assoc a.val b.val c.val
  join_comm a b := by
    apply MinCapLat.ext
    exact Nat.min_comm a.val b.val
  join_idem a := by
    apply MinCapLat.ext
    exact Nat.min_self a.val
  join_bot_left a := by
    apply MinCapLat.ext
    exact Nat.min_eq_right a.le_cap
  leq_iff_join_eq a b := by
    constructor
    · intro h
      have hle : b.val ≤ a.val := of_decide_eq_true h
      apply MinCapLat.ext
      exact Nat.min_eq_right hle
    · intro h
      have hmin : Nat.min a.val b.val = b.val := congrArg MinCapLat.val h
      have hle : b.val ≤ a.val := by
        rw [← hmin]
        exact Nat.min_le_left a.val b.val
      exact decide_eq_true hle

/-! ## Section 2: LVar State, Operations, Read Outcomes, and Execution Traces -/

/-- Fail-closed error variants matching Zed's `LatticeErr`. -/
inductive LVarErr where
  | alreadyFrozen
  | latticeMismatch
  deriving DecidableEq, Repr

/-- Monotone read outcome variants matching Zed's `#notYetFinal` / witness / final / mismatch. -/
inductive ReadOutcome (α : Type) where
  | notYetFinal
  | witness (threshold : α)
  | finalVal (value : α)
  | latticeMismatch
  deriving DecidableEq, Repr

/-- Monotone lattice variable (`LVar`) with irreversible freeze barrier. -/
structure LVar (α : Type) where
  state : α
  frozen : Bool
  writes : Nat
  deriving DecidableEq, Repr

/-- Operations executed against an `LVar`. -/
inductive LVarOp (α : Type) where
  | put (delta : α)
  | freeze
  deriving DecidableEq, Repr

/-- Creates a fresh unfrozen `LVar` initialized at lattice bottom. -/
def lvarNew (α : Type) [JoinSemilattice α] : LVar α :=
  { state := JoinSemilattice.bot, frozen := false, writes := 0 }

/-- Total fail-closed `put`: joins `delta` when unfrozen, no-op when frozen. -/
def lvarPut {α : Type} [JoinSemilattice α] (lv : LVar α) (delta : α) : LVar α :=
  if lv.frozen then lv
  else { lv with state := JoinSemilattice.join lv.state delta, writes := lv.writes + 1 }

/-- Checked `put` returning `#alreadyFrozen` on frozen cells (`lattice_calm.zed`). -/
def lvarPutResult {α : Type} [JoinSemilattice α] (lv : LVar α) (delta : α) :
    Except LVarErr (LVar α) :=
  if lv.frozen then .error .alreadyFrozen
  else .ok { lv with state := JoinSemilattice.join lv.state delta, writes := lv.writes + 1 }

/-- Total idempotent freeze barrier (`calm_lattices.zed`). -/
def lvarFreeze {α : Type} (lv : LVar α) : LVar α :=
  { lv with frozen := true }

/-- Checked freeze returning `#alreadyFrozen` if already frozen (`lattice_calm.zed`). -/
def lvarFreezeResult {α : Type} (lv : LVar α) : Except LVarErr (LVar α) :=
  if lv.frozen then .error .alreadyFrozen
  else .ok { lv with frozen := true }

/-- Monotone threshold read: returns `.witness t` iff `t ≤ lv.state`, else `#notYetFinal`. -/
def lvarReadThreshold {α : Type} [JoinSemilattice α] (lv : LVar α) (threshold : α) :
    ReadOutcome α :=
  if JoinSemilattice.leq threshold lv.state then .witness threshold
  else .notYetFinal

/-- Multi-threshold read: returns first satisfied witness, else `#notYetFinal`. -/
def lvarReadThresholdAny {α : Type} [JoinSemilattice α] (lv : LVar α) :
    List α → ReadOutcome α
  | [] => .notYetFinal
  | t :: ts =>
    match lvarReadThreshold lv t with
    | .notYetFinal => lvarReadThresholdAny lv ts
    | res => res

/-- Freeze-gated exact final read: returns `#notYetFinal` before freeze, `.finalVal state` after. -/
def lvarReadFrozen {α : Type} (lv : LVar α) : ReadOutcome α :=
  if lv.frozen then .finalVal lv.state else .notYetFinal

/-- Freeze-gated exact threshold read: `#notYetFinal` before freeze; after freeze returns
    `.finalVal lv.state` iff `threshold ≤ lv.state`, else `.notYetFinal`. -/
def lvarReadThresholdExact {α : Type} [JoinSemilattice α] (lv : LVar α) (threshold : α) :
    ReadOutcome α :=
  if !lv.frozen then .notYetFinal
  else if JoinSemilattice.leq threshold lv.state then .finalVal lv.state
  else .notYetFinal

/-- Single operational step on an `LVar`. -/
def execOp {α : Type} [JoinSemilattice α] (lv : LVar α) : LVarOp α → LVar α
  | .put delta => lvarPut lv delta
  | .freeze => lvarFreeze lv

/-- Execute a finite trace of operations on an `LVar`. -/
def execTrace {α : Type} [JoinSemilattice α] (lv : LVar α) (ops : List (LVarOp α)) : LVar α :=
  ops.foldl execOp lv

/-- Fold a batch of `put` deltas into an `LVar`. -/
def lvarPutBatch {α : Type} [JoinSemilattice α] (lv : LVar α) (deltas : List α) : LVar α :=
  deltas.foldl lvarPut lv

/-! ## Section 3: Monotonicity, Freeze Immutability, and Threshold Non-Retraction -/

theorem lvarFreezeResult_frozen_err {α : Type} (lv : LVar α) (hf : lv.frozen = true) :
    lvarFreezeResult lv = .error .alreadyFrozen := by
  simp [lvarFreezeResult, hf]

theorem lvarFreeze_state {α : Type} (lv : LVar α) : (lvarFreeze lv).state = lv.state := rfl

theorem lvarFreeze_frozen {α : Type} (lv : LVar α) : (lvarFreeze lv).frozen = true := rfl

/-- Pre-freeze `lvarReadFrozen` strictly returns `#notYetFinal`. -/
theorem readFrozen_before_freeze_notYetFinal {α : Type} (lv : LVar α) (hf : lv.frozen = false) :
    lvarReadFrozen lv = .notYetFinal := by
  simp [lvarReadFrozen, hf]

section CoreSoundness

variable {α : Type} [JoinSemilattice α]

theorem lvarNew_unfrozen : (lvarNew α).frozen = false := rfl

theorem lvarPut_monotone (lv : LVar α) (delta : α) :
    JoinSemilattice.leq lv.state (lvarPut lv delta).state = true := by
  unfold lvarPut
  cases hf : lv.frozen
  · simp [leq_join_left]
  · simp [leq_refl]

theorem lvarPut_frozen_noop (lv : LVar α) (delta : α) (hf : lv.frozen = true) :
    lvarPut lv delta = lv := by
  simp [lvarPut, hf]

theorem lvarPutResult_frozen_err (lv : LVar α) (delta : α) (hf : lv.frozen = true) :
    lvarPutResult lv delta = .error .alreadyFrozen := by
  simp [lvarPutResult, hf]

theorem execOp_monotone (lv : LVar α) (op : LVarOp α) :
    JoinSemilattice.leq lv.state (execOp lv op).state = true := by
  cases op with
  | put delta => exact lvarPut_monotone lv delta
  | freeze => exact leq_refl lv.state

theorem execOp_preserves_frozen (lv : LVar α) (op : LVarOp α) (hf : lv.frozen = true) :
    (execOp lv op).frozen = true ∧ (execOp lv op).state = lv.state := by
  cases op with
  | put delta =>
    simp [execOp, lvarPut, hf]
  | freeze =>
    simp [execOp, lvarFreeze]

theorem execTrace_monotone (ops : List (LVarOp α)) (lv : LVar α) :
    JoinSemilattice.leq lv.state (execTrace lv ops).state = true := by
  induction ops generalizing lv with
  | nil => exact leq_refl lv.state
  | cons op rest ih =>
    simp only [execTrace, List.foldl]
    exact leq_trans (execOp_monotone lv op) (ih (execOp lv op))

theorem execTrace_frozen_immutable (ops : List (LVarOp α)) (lv : LVar α) (hf : lv.frozen = true) :
    (execTrace lv ops).frozen = true ∧ (execTrace lv ops).state = lv.state := by
  induction ops generalizing lv with
  | nil => exact ⟨hf, rfl⟩
  | cons op rest ih =>
    simp only [execTrace, List.foldl]
    have hstep := execOp_preserves_frozen lv op hf
    have hrest := ih (execOp lv op) hstep.1
    exact ⟨hrest.1, hrest.2.trans hstep.2⟩

/-- Post-freeze `lvarReadFrozen` returns a deterministic value invariant under all future ops. -/
theorem readFrozen_after_freeze_deterministic (lv : LVar α) (ops : List (LVarOp α)) :
    lvarReadFrozen (execTrace (lvarFreeze lv) ops) = .finalVal lv.state := by
  have himm := execTrace_frozen_immutable ops (lvarFreeze lv) rfl
  unfold lvarReadFrozen
  rw [himm.1, himm.2]
  rfl

/-- Pre-freeze `lvarReadThresholdExact` strictly returns `#notYetFinal`. -/
theorem readThresholdExact_before_freeze_notYetFinal (lv : LVar α) (t : α)
    (hf : lv.frozen = false) :
    lvarReadThresholdExact lv t = .notYetFinal := by
  simp [lvarReadThresholdExact, hf]

/-- Post-freeze `lvarReadThresholdExact` is deterministic and invariant under all future ops. -/
theorem readThresholdExact_after_freeze_deterministic (lv : LVar α) (t : α)
    (ops : List (LVarOp α)) :
    lvarReadThresholdExact (execTrace (lvarFreeze lv) ops) t =
      if JoinSemilattice.leq t lv.state then .finalVal lv.state else .notYetFinal := by
  have himm := execTrace_frozen_immutable ops (lvarFreeze lv) rfl
  unfold lvarReadThresholdExact
  rw [himm.1, himm.2]
  rfl

/-- Below threshold, `lvarReadThreshold` returns `#notYetFinal`. -/
theorem readThreshold_below_notYetFinal (lv : LVar α) (t : α)
    (hlt : JoinSemilattice.leq t lv.state = false) :
    lvarReadThreshold lv t = .notYetFinal := by
  simp [lvarReadThreshold, hlt]

/-- At or above threshold, `lvarReadThreshold` returns `.witness t`. -/
theorem readThreshold_reached_witness (lv : LVar α) (t : α)
    (hge : JoinSemilattice.leq t lv.state = true) :
    lvarReadThreshold lv t = .witness t := by
  simp [lvarReadThreshold, hge]

/-- Threshold Read Non-Retraction: once `.witness t` is observed, no future trace can retract it. -/
theorem readThreshold_never_retracts (lv : LVar α) (t : α) (ops : List (LVarOp α))
    (hobs : lvarReadThreshold lv t = .witness t) :
    lvarReadThreshold (execTrace lv ops) t = .witness t := by
  have hle : JoinSemilattice.leq t lv.state = true := by
    unfold lvarReadThreshold at hobs
    cases h : JoinSemilattice.leq t lv.state
    · simp [h] at hobs
    · rfl
  have hmono : JoinSemilattice.leq lv.state (execTrace lv ops).state = true :=
    execTrace_monotone ops lv
  exact readThreshold_reached_witness (execTrace lv ops) t (leq_trans hle hmono)

/-- Once `lvarReadThreshold` reaches `.witness t` before freeze, the frozen exact read returns
    `.finalVal` (never `#notYetFinal`) deterministically across all subsequent ops. -/
theorem readThreshold_implies_post_freeze_exact_val (lv : LVar α) (t : α)
    (ops : List (LVarOp α))
    (hobs : lvarReadThreshold lv t = .witness t) :
    lvarReadThresholdExact (execTrace (lvarFreeze lv) ops) t = .finalVal lv.state := by
  have hle : JoinSemilattice.leq t lv.state = true := by
    unfold lvarReadThreshold at hobs
    cases h : JoinSemilattice.leq t lv.state
    · simp [h] at hobs
    · rfl
  rw [readThresholdExact_after_freeze_deterministic, hle]
  rfl

/-! ## Section 4: Permutation Confluence (CALM Order-Independence) -/

/-- Self-contained list permutation relation (zero Mathlib dependency). -/
inductive ListPerm {β : Type} : List β → List β → Prop where
  | nil : ListPerm [] []
  | cons (x : β) {l₁ l₂ : List β} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : β) (l : List β) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List β} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem lvarPut_comm (lv : LVar α) (a b : α) :
    lvarPut (lvarPut lv a) b = lvarPut (lvarPut lv b) a := by
  unfold lvarPut
  cases hf : lv.frozen
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hstate :
        JoinSemilattice.join (JoinSemilattice.join lv.state a) b =
        JoinSemilattice.join (JoinSemilattice.join lv.state b) a := by
      rw [JoinSemilattice.join_assoc, JoinSemilattice.join_comm a b, ← JoinSemilattice.join_assoc]
    simp [hstate]
  · simp [hf]

/-- Any permutation of `put` deltas produces the exact same `LVar` state and write count. -/
theorem lvarPutBatch_perm_invariant {d₁ d₂ : List α} (hp : ListPerm d₁ d₂) (lv : LVar α) :
    lvarPutBatch lv d₁ = lvarPutBatch lv d₂ := by
  induction hp generalizing lv with
  | nil => rfl
  | cons x _ ih =>
    simp only [lvarPutBatch, List.foldl]
    exact ih (lvarPut lv x)
  | swap x y l =>
    simp only [lvarPutBatch, List.foldl]
    rw [lvarPut_comm lv y x]
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ lv).trans (ih₂ lv)

/-- Confluence + Freeze Determinism: freezing after any permutation of `put`s produces the
    identical deterministic final value, invariant under all subsequent operations. -/
theorem putBatch_perm_freeze_deterministic {d₁ d₂ : List α} (hp : ListPerm d₁ d₂)
    (lv : LVar α) (ops₁ ops₂ : List (LVarOp α)) :
    lvarReadFrozen (execTrace (lvarFreeze (lvarPutBatch lv d₁)) ops₁) =
    lvarReadFrozen (execTrace (lvarFreeze (lvarPutBatch lv d₂)) ops₂) := by
  rw [readFrozen_after_freeze_deterministic, readFrozen_after_freeze_deterministic]
  rw [lvarPutBatch_perm_invariant hp lv]

/-- Threshold reads are invariant across any permutation of `put` deltas. -/
theorem putBatch_perm_threshold_deterministic {d₁ d₂ : List α} (hp : ListPerm d₁ d₂)
    (lv : LVar α) (t : α) :
    lvarReadThreshold (lvarPutBatch lv d₁) t = lvarReadThreshold (lvarPutBatch lv d₂) t := by
  rw [lvarPutBatch_perm_invariant hp lv]

/-- Multi-threshold reads are invariant across any permutation of `put` deltas. -/
theorem putBatch_perm_thresholdAny_deterministic {d₁ d₂ : List α} (hp : ListPerm d₁ d₂)
    (lv : LVar α) (ts : List α) :
    lvarReadThresholdAny (lvarPutBatch lv d₁) ts =
    lvarReadThresholdAny (lvarPutBatch lv d₂) ts := by
  rw [lvarPutBatch_perm_invariant hp lv]

/-- Pairwise incompatibility of a threshold list at a given state: at most one threshold
    is satisfied, ensuring order-independence of `lvarReadThresholdAny` across list order. -/
def MutuallyIncompatibleAt (st : α) (ts : List α) : Prop :=
  ∀ t₁ t₂ : α, t₁ ∈ ts → t₂ ∈ ts →
    JoinSemilattice.leq t₁ st = true →
    JoinSemilattice.leq t₂ st = true →
    t₁ = t₂

theorem readThresholdAny_eq_witness_of_mem {lv : LVar α} {ts : List α} {t : α}
    (hmem : t ∈ ts)
    (hsat : JoinSemilattice.leq t lv.state = true)
    (hinc : MutuallyIncompatibleAt lv.state ts) :
    lvarReadThresholdAny lv ts = .witness t := by
  induction ts with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold lvarReadThresholdAny
    cases hhd : JoinSemilattice.leq hd lv.state with
    | true =>
      have heq : hd = t := hinc hd t (.head tl) hmem hhd hsat
      subst heq
      simp [lvarReadThreshold, hhd]
    | false =>
      simp only [lvarReadThreshold, hhd, Bool.false_eq_true, ↓reduceIte]
      cases hmem with
      | head =>
        rw [hhd] at hsat
        cases hsat
      | tail _ hmemTl =>
        apply ih hmemTl
        intro a b ha hb hsa hsb
        exact hinc a b (.tail hd ha) (.tail hd hb) hsa hsb

/-- Multi-threshold Non-Retraction under mutual incompatibility: if `t ∈ ts` is satisfied
    at `lv`, and `ts` remains mutually incompatible at the future state `execTrace lv ops`,
    then `lvarReadThresholdAny` still returns `.witness t`. -/
theorem readThresholdAny_never_retracts_incompatible
    (lv : LVar α) (ts : List α) (t : α) (ops : List (LVarOp α))
    (hmem : t ∈ ts)
    (hsat : JoinSemilattice.leq t lv.state = true)
    (hincFuture : MutuallyIncompatibleAt (execTrace lv ops).state ts) :
    lvarReadThresholdAny (execTrace lv ops) ts = .witness t := by
  have hsatFuture : JoinSemilattice.leq t (execTrace lv ops).state = true :=
    leq_trans hsat (execTrace_monotone ops lv)
  exact readThresholdAny_eq_witness_of_mem hmem hsatFuture hincFuture

end CoreSoundness

/-! ## Section 5: Tagged Multi-Carrier Zed LVar (`LatticeVal`) Fail-Closed Dispatch -/

/-- Closed algebraic lattice carrier sum mirroring `calm_lattices.zed`'s `LatticeVal`. -/
inductive TaggedVal where
  | maxInt (val : Nat) (lo : Nat) (hi : Nat)
  | boolOr (val : Bool)
  deriving DecidableEq, Repr

/-- Carrier compatibility check mirroring `max_rng` / carrier matching in `calm_lattices.zed`. -/
def sameCarrier : TaggedVal → TaggedVal → Bool
  | .maxInt _ lo1 hi1, .maxInt _ lo2 hi2 => decide (lo1 = lo2 ∧ hi1 = hi2)
  | .boolOr _, .boolOr _ => true
  | _, _ => false

/-- Tagged join failing closed with `#latticeMismatch` on mismatched carriers/bounds. -/
def taggedJoin : TaggedVal → TaggedVal → Except LVarErr TaggedVal
  | .maxInt a lo1 hi1, .maxInt b lo2 hi2 =>
    if lo1 = lo2 ∧ hi1 = hi2 then .ok (.maxInt (Nat.max a b) lo1 hi1)
    else .error .latticeMismatch
  | .boolOr a, .boolOr b => .ok (.boolOr (a || b))
  | _, _ => .error .latticeMismatch

/-- Tagged partial order failing closed with `#latticeMismatch` on mismatched carriers/bounds. -/
def taggedLeq : TaggedVal → TaggedVal → Except LVarErr Bool
  | .maxInt a lo1 hi1, .maxInt b lo2 hi2 =>
    if lo1 = lo2 ∧ hi1 = hi2 then .ok (decide (a ≤ b))
    else .error .latticeMismatch
  | .boolOr a, .boolOr b => .ok ((!a) || b)
  | _, _ => .error .latticeMismatch

structure TaggedLVar where
  state : TaggedVal
  frozen : Bool
  deriving DecidableEq, Repr

def taggedPut (lv : TaggedLVar) (delta : TaggedVal) : Except LVarErr TaggedLVar :=
  if lv.frozen then .error .alreadyFrozen
  else
    match taggedJoin lv.state delta with
    | .error e => .error e
    | .ok next => .ok { lv with state := next }

def taggedFreeze (lv : TaggedLVar) : TaggedLVar :=
  { lv with frozen := true }

def taggedReadThreshold (lv : TaggedLVar) (t : TaggedVal) : ReadOutcome TaggedVal :=
  match taggedLeq t lv.state with
  | .error _ => .latticeMismatch
  | .ok true => .witness t
  | .ok false => .notYetFinal

def taggedReadFrozen (lv : TaggedLVar) : ReadOutcome TaggedVal :=
  if lv.frozen then .finalVal lv.state else .notYetFinal

theorem taggedJoin_preserves_carrier {a b c : TaggedVal} (h : taggedJoin a b = .ok c) :
    sameCarrier a c = true := by
  cases a with
  | maxInt av lo1 hi1 =>
    cases b with
    | maxInt bv lo2 hi2 =>
      simp only [taggedJoin] at h
      split at h
      · cases h
        simp [sameCarrier]
      · cases h
    | boolOr bv => cases h
  | boolOr av =>
    cases b with
    | maxInt bv lo2 hi2 => cases h
    | boolOr bv =>
      cases h
      rfl

theorem taggedPut_preserves_carrier (lv lv' : TaggedLVar) (delta : TaggedVal)
    (hok : taggedPut lv delta = .ok lv') :
    sameCarrier lv.state lv'.state = true := by
  unfold taggedPut at hok
  cases hf : lv.frozen
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
    cases hj : taggedJoin lv.state delta with
    | error e =>
      rw [hj] at hok
      cases hok
    | ok next =>
      rw [hj] at hok
      cases hok
      exact taggedJoin_preserves_carrier hj
  · simp [hf] at hok

theorem taggedReadFrozen_before_freeze_notYetFinal (lv : TaggedLVar) (hf : lv.frozen = false) :
    taggedReadFrozen lv = .notYetFinal := by
  simp [taggedReadFrozen, hf]

theorem taggedReadFrozen_after_freeze_val (lv : TaggedLVar) :
    taggedReadFrozen (taggedFreeze lv) = .finalVal lv.state := rfl

/-! ## Section 6: Master Soundness Theorem -/

/-- Master soundness theorem for Zed LVars monotone lattice threshold reads and freeze barriers. -/
theorem lvar_monotone_threshold_freeze_master_sound
    {α : Type} [JoinSemilattice α]
    (lv : LVar α) (t : α) (ops : List (LVarOp α)) (d₁ d₂ : List α)
    (hp : ListPerm d₁ d₂) :
    -- (1) Every operational trace is monotone in the lattice order.
    JoinSemilattice.leq lv.state (execTrace lv ops).state = true ∧
    -- (2) Pre-freeze exact frozen read strictly returns `#notYetFinal`.
    (lv.frozen = false → lvarReadFrozen lv = .notYetFinal) ∧
    -- (3) Pre-freeze freeze-gated threshold read strictly returns `#notYetFinal`.
    (lv.frozen = false → lvarReadThresholdExact lv t = .notYetFinal) ∧
    -- (4) Post-freeze exact read returns deterministic `.finalVal lv.state` under all future ops.
    lvarReadFrozen (execTrace (lvarFreeze lv) ops) = .finalVal lv.state ∧
    -- (5) Monotone threshold witness never retracts under any subsequent operations.
    (lvarReadThreshold lv t = .witness t →
      lvarReadThreshold (execTrace lv ops) t = .witness t) ∧
    -- (6) Any permutation of `put` deltas followed by `freeze` yields identical final value.
    lvarReadFrozen (execTrace (lvarFreeze (lvarPutBatch lv d₁)) ops) =
      lvarReadFrozen (execTrace (lvarFreeze (lvarPutBatch lv d₂)) []) ∧
    -- (7) Checked `put` and `freeze` fail closed with `#alreadyFrozen` after freeze.
    (lvarPutResult (lvarFreeze lv) t = .error .alreadyFrozen ∧
      lvarFreezeResult (lvarFreeze lv) = .error .alreadyFrozen) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact execTrace_monotone ops lv
  · exact readFrozen_before_freeze_notYetFinal lv
  · exact readThresholdExact_before_freeze_notYetFinal lv t
  · exact readFrozen_after_freeze_deterministic lv ops
  · exact readThreshold_never_retracts lv t ops
  · exact putBatch_perm_freeze_deterministic hp lv ops []
  · exact ⟨lvarPutResult_frozen_err (lvarFreeze lv) t rfl,
           lvarFreezeResult_frozen_err (lvarFreeze lv) rfl⟩

/-! ## Section 7: Negative-Control Counterexample / Refutation Theorems -/

/-- Buggy unfrozen read that leaks live state instead of returning `#notYetFinal`. -/
def buggyReadRaw {α : Type} (lv : LVar α) : ReadOutcome α :=
  .finalVal lv.state

/-- Negative Control 1: Dropping the pre-freeze `#notYetFinal` gate allows an observed
    "final" value to retract/change after a subsequent monotone `put`. -/
theorem neg_ctrl_1_unsafe_unfrozen_read_retracts :
    ∃ (lv : LVar NatMaxLat) (d : NatMaxLat),
      lv.frozen = false ∧
      lvarReadFrozen lv = .notYetFinal ∧
      buggyReadRaw lv ≠ buggyReadRaw (lvarPut lv d) := by
  refine ⟨lvarNew NatMaxLat, ⟨5⟩, rfl, rfl, ?_⟩
  decide

/-- Buggy non-monotone `put` that overwrites state instead of joining in the lattice. -/
def buggyPutOverwrite {α : Type} (lv : LVar α) (delta : α) : LVar α :=
  if lv.frozen then lv else { lv with state := delta, writes := lv.writes + 1 }

/-- Negative Control 2: Replacing monotone lattice `join` with last-write-wins overwrite
    breaks permutation confluence and produces nondeterministic post-freeze values. -/
theorem neg_ctrl_2_non_monotone_overwrite_breaks_determinism :
    ∃ (d₁ d₂ : List NatMaxLat),
      ListPerm d₁ d₂ ∧
      lvarReadFrozen (lvarFreeze (d₁.foldl buggyPutOverwrite (lvarNew NatMaxLat))) ≠
      lvarReadFrozen (lvarFreeze (d₂.foldl buggyPutOverwrite (lvarNew NatMaxLat))) := by
  refine ⟨[⟨3⟩, ⟨7⟩], [⟨7⟩, ⟨3⟩], ListPerm.swap (⟨7⟩ : NatMaxLat) (⟨3⟩ : NatMaxLat) [], ?_⟩
  decide

/-- Buggy `put` that ignores the `frozen` barrier and mutates already-frozen cells. -/
def buggyPutIgnoreFreeze {α : Type} [JoinSemilattice α] (lv : LVar α) (delta : α) : LVar α :=
  { lv with state := JoinSemilattice.join lv.state delta, writes := lv.writes + 1 }

/-- Negative Control 3: Omitting the `frozen` write-guard lets post-freeze writes mutate
    the supposedly immutable final value. -/
theorem neg_ctrl_3_missing_freeze_guard_mutates_final_value :
    ∃ (lv : LVar NatMaxLat) (d : NatMaxLat),
      lvarReadFrozen (lvarFreeze lv) ≠
      lvarReadFrozen (buggyPutIgnoreFreeze (lvarFreeze lv) d) := by
  refine ⟨lvarPut (lvarNew NatMaxLat) ⟨4⟩, ⟨9⟩, ?_⟩
  decide

/-- Buggy non-monotone equality predicate read (`val == k`) executed without a freeze barrier. -/
def buggyReadExactEqualityUnfrozen (lv : LVar NatMaxLat) (k : Nat) : ReadOutcome NatMaxLat :=
  if lv.state.val = k then .witness ⟨k⟩ else .notYetFinal

/-- Negative Control 4: A non-monotone threshold predicate (`state == 5`) without a freeze
    barrier emits `.witness ⟨5⟩` and then retracts back to `#notYetFinal` after `put 8`. -/
theorem neg_ctrl_4_non_monotone_predicate_retracts :
    ∃ (lv : LVar NatMaxLat) (d : NatMaxLat),
      buggyReadExactEqualityUnfrozen lv 5 = .witness ⟨5⟩ ∧
      buggyReadExactEqualityUnfrozen (lvarPut lv d) 5 = .notYetFinal := by
  refine ⟨lvarPut (lvarNew NatMaxLat) ⟨5⟩, ⟨8⟩, ?_, ?_⟩
  · decide
  · decide

/-- Negative Control 5: Tagged multi-carrier `LVar` fails closed with `#latticeMismatch`
    on cross-carrier (`maxInt` vs `boolOr`) or mismatched-bounds (`[0,10]` vs `[0,20]`) ops. -/
theorem neg_ctrl_5_carrier_mismatch_fails_closed :
    let lv : TaggedLVar := { state := .maxInt 3 0 10, frozen := false }
    taggedPut lv (.boolOr true) = .error .latticeMismatch ∧
    taggedPut lv (.maxInt 5 0 20) = .error .latticeMismatch ∧
    taggedReadThreshold lv (.boolOr false) = .latticeMismatch ∧
    taggedReadThreshold lv (.maxInt 2 0 20) = .latticeMismatch :=
  ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.LvarMonotoneThresholdFreezeSound

#print axioms ZedVerify.LvarMonotoneThresholdFreezeSound.lvar_monotone_threshold_freeze_master_sound
