/-!
# Stage1 `mustConsume` Linear Resource Obligation Discharge Soundness

Formalizes Zed Stage 1's `mustConsume` linear resource obligation verifier
across sequential blocks, conditional branches, multi-way pattern matches,
loops, and scoped resource introductions, mirroring
`zed/selfhost/check/elab/verify.zed` (`ConsumeViolationKind`).

Proves:
1. Canonical sorted finite live-obligation set algebra (`Sorted`, `insertRes`,
   `removeRes`, membership, and extensionality).
2. Step-by-step operational trace safety (`SafeTrace`), exact linear
   acquire/consume conservation, and prefix-level zero-double-close &
   linear-uniqueness invariants.
3. Master soundness theorem (`checkProgram_sound_exact_once`): every
   accepted program consumes every linear resource EXACTLY ONCE on EVERY
   control-flow path with zero leaks, zero double-closes, and only
   authorized consumers.
4. Non-vacuity (`checkStmt_has_exec`), compositionality, commutativity,
   associativity, consumer-policy monotonicity, violation rejection
   theorems, and positive end-to-end witnesses.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1LinearResourceMustConsumeSound

-- ============================================================================
-- Section 1: Resource Identifiers, Consumer Policy & Canonical Live Sets
-- ============================================================================
abbrev ResId := Nat
abbrev ConsumerId := Nat

/-- Policy mapping each linear resource to its authorized consumer functions. -/
structure ConsumePolicy where
  authorized : ResId → ConsumerId → Bool

def AllGt (k : ResId) : List ResId → Prop
  | [] => True
  | x :: xs => k < x ∧ AllGt k xs

def Sorted : List ResId → Prop
  | [] => True
  | x :: xs => AllGt x xs ∧ Sorted xs

def memBool (r : ResId) : List ResId → Bool
  | [] => false
  | x :: xs => if r == x then true else memBool r xs

def insertRes (r : ResId) : List ResId → List ResId
  | [] => [r]
  | x :: xs => if r < x then r :: x :: xs else if r == x then x :: xs else x :: insertRes r xs

def removeRes (r : ResId) : List ResId → List ResId
  | [] => []
  | x :: xs => if r == x then xs else x :: removeRes r xs

theorem memBool_iff_mem (r : ResId) : ∀ s : List ResId, memBool r s = true ↔ r ∈ s
  | [] => by simp [memBool]
  | x :: xs => by
    simp only [memBool, List.mem_cons]
    by_cases h : r = x
    · subst h; simp
    · simp [beq_false_of_ne h, h, memBool_iff_mem r xs]

theorem memBool_false_iff_not_mem (r : ResId) (s : List ResId) :
    memBool r s = false ↔ r ∉ s := by
  rw [← memBool_iff_mem]; cases memBool r s <;> simp

theorem allGt_of_lt {a b : ResId} {s : List ResId} (hab : a < b) (h : AllGt b s) : AllGt a s := by
  induction s with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.lt_trans hab h.1, ih h.2⟩

theorem lt_of_mem_allGt {k x : ResId} {s : List ResId} (h : AllGt k s) (hm : x ∈ s) : k < x := by
  induction s with
  | nil => cases hm
  | cons _ _ ih => cases hm with | head => exact h.1 | tail _ hm' => exact ih h.2 hm'

private theorem allGt_insertRes {k r : ResId} {s : List ResId}
    (hkr : k < r) (hks : AllGt k s) : AllGt k (insertRes r s) := by
  induction s with
  | nil => exact ⟨hkr, trivial⟩
  | cons _ _ ih => simp only [insertRes]; split; exact ⟨hkr, hks⟩; split; exact hks; exact ⟨hks.1, ih hks.2⟩

theorem sorted_insertRes {r : ResId} {s : List ResId} (hs : Sorted s) :
    Sorted (insertRes r s) := by
  induction s with
  | nil => exact ⟨trivial, trivial⟩
  | cons x _ ih =>
    simp only [insertRes]; split
    · next hlt => exact ⟨⟨hlt, allGt_of_lt hlt hs.1⟩, hs⟩
    · split
      · exact hs
      · next hnotlt hneq =>
        have hne : r ≠ x := fun heq => hneq (beq_iff_eq.mpr heq)
        exact ⟨allGt_insertRes (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) (Ne.symm hne)) hs.1, ih hs.2⟩

private theorem allGt_removeRes {k r : ResId} {s : List ResId} (hks : AllGt k s) :
    AllGt k (removeRes r s) := by
  induction s with
  | nil => trivial
  | cons _ _ ih => simp only [removeRes]; split; exact hks.2; exact ⟨hks.1, ih hks.2⟩

theorem sorted_removeRes {r : ResId} {s : List ResId} (hs : Sorted s) :
    Sorted (removeRes r s) := by
  induction s with
  | nil => trivial
  | cons _ _ ih => simp only [removeRes]; split; exact hs.2; exact ⟨allGt_removeRes hs.1, ih hs.2⟩

theorem mem_insertRes (x r : ResId) (s : List ResId) : x ∈ insertRes r s ↔ x = r ∨ x ∈ s := by
  induction s with
  | nil => simp [insertRes]
  | cons y _ ih =>
    simp only [insertRes]; split
    · simp [List.mem_cons]
    · split
      · next _ heq => have hry : r = y := eq_of_beq heq; subst hry; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩

theorem mem_removeRes_of_sorted {s : List ResId} (hs : Sorted s) (x r : ResId) :
    x ∈ removeRes r s ↔ x ≠ r ∧ x ∈ s := by
  induction s with
  | nil => simp [removeRes]
  | cons y _ ih =>
    simp only [removeRes]; split
    · next heq =>
      have hry : r = y := eq_of_beq heq; subst hry
      exact ⟨fun hx => ⟨Nat.ne_of_gt (lt_of_mem_allGt hs.1 hx), List.mem_cons_of_mem r hx⟩,
             fun ⟨hne, hm⟩ => by cases hm with | head => exact absurd rfl hne | tail _ hx => exact hx⟩
    · next hneq =>
      have hry : r ≠ y := fun h => hneq (beq_iff_eq.mpr h)
      simp only [List.mem_cons, ih hs.2]
      exact ⟨fun h => by cases h with
               | inl hxy => subst hxy; exact ⟨Ne.symm hry, Or.inl rfl⟩
               | inr hr => exact ⟨hr.1, Or.inr hr.2⟩,
             fun ⟨hxr, hm⟩ => hm.elim Or.inl (fun hys => Or.inr ⟨hxr, hys⟩)⟩

/-- Canonical extensionality: two sorted live sets with identical members are equal. -/
theorem sorted_ext {s1 s2 : List ResId} (h1 : Sorted s1) (h2 : Sorted s2)
    (heq : ∀ r, r ∈ s1 ↔ r ∈ s2) : s1 = s2 := by
  induction s1 generalizing s2 with
  | nil =>
    cases s2 with
    | nil => rfl
    | cons y _ => exact absurd ((heq y).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | cons x _ ih =>
    cases s2 with
    | nil => exact absurd ((heq x).mp (List.mem_cons_self ..)) List.not_mem_nil
    | cons y _ =>
      have hxy : x = y := by
        cases (heq x).mp (List.mem_cons_self ..) with
        | head => rfl
        | tail _ hxy' =>
          cases (heq y).mpr (List.mem_cons_self ..) with
          | head => rfl
          | tail _ hyx' =>
            exact absurd (Nat.lt_trans (lt_of_mem_allGt h2.1 hxy') (lt_of_mem_allGt h1.1 hyx'))
              (Nat.lt_irrefl y)
      subst hxy; congr 1
      apply ih h1.2 h2.2
      intro r
      exact ⟨fun hr => by
               have hrx := Nat.ne_of_gt (lt_of_mem_allGt h1.1 hr)
               cases (heq r).mp (List.mem_cons_of_mem x hr) with
               | head => exact absurd rfl hrx | tail _ h => exact h,
             fun hr => by
               have hrx := Nat.ne_of_gt (lt_of_mem_allGt h2.1 hr)
               cases (heq r).mpr (List.mem_cons_of_mem x hr) with
               | head => exact absurd rfl hrx | tail _ h => exact h⟩

-- ============================================================================
-- Section 2: Stage1 Structured Control-Flow IR & Execution Traces
-- ============================================================================
/-- Structured Stage 1 statements manipulating `mustConsume` linear resources. -/
inductive Stmt where
  | noop | acquire (r : ResId) | consume (r : ResId) (c : ConsumerId)
  | seq (s1 s2 : Stmt) | block (body : List Stmt) | branch (t e : Stmt)
  | matchCase (arms : List Stmt) | loop (body : Stmt) | withScope (r : ResId) (body : Stmt)

inductive Event where
  | evAcquire (r : ResId)
  | evConsume (r : ResId) (c : ConsumerId)
  deriving Repr, DecidableEq

abbrev Trace := List Event
def acquireCount (r : ResId) : Trace → Nat
  | [] => 0
  | .evAcquire r' :: rest => (if r' = r then 1 else 0) + acquireCount r rest
  | .evConsume _ _ :: rest => acquireCount r rest

def consumeCount (r : ResId) : Trace → Nat
  | [] => 0
  | .evAcquire _ :: rest => consumeCount r rest
  | .evConsume r' _ :: rest => (if r' = r then 1 else 0) + consumeCount r rest

def AllAuthorized (pol : ConsumePolicy) : Trace → Prop
  | [] => True
  | .evAcquire _ :: rest => AllAuthorized pol rest
  | .evConsume r c :: rest => pol.authorized r c = true ∧ AllAuthorized pol rest

theorem acquireCount_append (r : ResId) (tr1 tr2 : Trace) :
    acquireCount r (tr1 ++ tr2) = acquireCount r tr1 + acquireCount r tr2 := by
  induction tr1 with | nil => simp [acquireCount] | cons e _ ih => cases e <;> simp [acquireCount, ih, Nat.add_assoc]

theorem consumeCount_append (r : ResId) (tr1 tr2 : Trace) :
    consumeCount r (tr1 ++ tr2) = consumeCount r tr1 + consumeCount r tr2 := by
  induction tr1 with | nil => simp [consumeCount] | cons e _ ih => cases e <;> simp [consumeCount, ih, Nat.add_assoc]

theorem allAuthorized_append {pol : ConsumePolicy} {tr1 tr2 : Trace} :
    AllAuthorized pol (tr1 ++ tr2) ↔ AllAuthorized pol tr1 ∧ AllAuthorized pol tr2 := by
  induction tr1 with
  | nil => simp [AllAuthorized]
  | cons e _ ih => cases e with | evAcquire _ => exact ih | evConsume _ _ => simp only [List.cons_append, AllAuthorized, ih, and_assoc]

/-- Non-deterministic big-step path semantics covering every control-flow path. -/
inductive Exec : Stmt → Trace → Prop where
  | noop : Exec .noop []
  | acquire (r : ResId) : Exec (.acquire r) [.evAcquire r]
  | consume (r : ResId) (c : ConsumerId) : Exec (.consume r c) [.evConsume r c]
  | seq {s1 s2 tr1 tr2} : Exec s1 tr1 → Exec s2 tr2 → Exec (.seq s1 s2) (tr1 ++ tr2)
  | blockNil : Exec (.block []) []
  | blockCons {s rest tr1 tr2} : Exec s tr1 → Exec (.block rest) tr2 → Exec (.block (s :: rest)) (tr1 ++ tr2)
  | branchThen {t e tr} : Exec t tr → Exec (.branch t e) tr
  | branchElse {t e tr} : Exec e tr → Exec (.branch t e) tr
  | matchArm {arms a tr} : a ∈ arms → Exec a tr → Exec (.matchCase arms) tr
  | loopZero {body} : Exec (.loop body) []
  | loopStep {body tr1 tr2} : Exec body tr1 → Exec (.loop body) tr2 → Exec (.loop body) (tr1 ++ tr2)
  | withScope {r body tr} : Exec body tr → Exec (.withScope r body) (.evAcquire r :: tr)

-- ============================================================================
-- Section 3: Step-by-Step Dynamic Trace Safety & Linear Balance Laws
-- ============================================================================
/-- Strict linear resource trace discipline (no double-acquire/close, authorized only). -/
inductive SafeTrace (pol : ConsumePolicy) : List ResId → Trace → List ResId → Prop where
  | nil (s : List ResId) : SafeTrace pol s [] s
  | acquire {s s' : List ResId} {r : ResId} {tr : Trace} :
      r ∉ s → SafeTrace pol (insertRes r s) tr s' → SafeTrace pol s (.evAcquire r :: tr) s'
  | consume {s s' : List ResId} {r : ResId} {c : ConsumerId} {tr : Trace} :
      r ∈ s → pol.authorized r c = true → SafeTrace pol (removeRes r s) tr s' →
      SafeTrace pol s (.evConsume r c :: tr) s'

theorem safeTrace_append {pol : ConsumePolicy} {s1 s2 s3 : List ResId} {tr1 tr2 : Trace}
    (h1 : SafeTrace pol s1 tr1 s2) (h2 : SafeTrace pol s2 tr2 s3) : SafeTrace pol s1 (tr1 ++ tr2) s3 := by
  induction h1 with
  | nil _ => exact h2
  | acquire hnot _ ih => exact .acquire hnot (ih h2)
  | consume hmem hauth _ ih => exact .consume hmem hauth (ih h2)

theorem safeTrace_split {pol : ConsumePolicy} {s s' : List ResId} {tr1 tr2 : Trace}
    (h : SafeTrace pol s (tr1 ++ tr2) s') : ∃ sm, SafeTrace pol s tr1 sm ∧ SafeTrace pol sm tr2 s' := by
  induction tr1 generalizing s with
  | nil => exact ⟨s, .nil s, h⟩
  | cons e _ ih =>
    cases e with
    | evAcquire _ => cases h with | acquire hn hr => obtain ⟨sm, h1, h2⟩ := ih hr; exact ⟨sm, .acquire hn h1, h2⟩
    | evConsume _ _ => cases h with | consume hm ha hr => obtain ⟨sm, h1, h2⟩ := ih hr; exact ⟨sm, .consume hm ha h1, h2⟩

theorem safeTrace_preserves_sorted {pol : ConsumePolicy} {s s' : List ResId} {tr : Trace}
    (hs : Sorted s) (h : SafeTrace pol s tr s') : Sorted s' := by
  induction h with | nil _ => exact hs | acquire _ _ ih => exact ih (sorted_insertRes hs) | consume _ _ _ ih => exact ih (sorted_removeRes hs)

theorem safeTrace_allAuthorized {pol : ConsumePolicy} {s s' : List ResId} {tr : Trace}
    (h : SafeTrace pol s tr s') : AllAuthorized pol tr := by
  induction h with | nil _ => trivial | acquire _ _ ih => exact ih | consume _ ha _ ih => exact ⟨ha, ih⟩

theorem safeTrace_deterministic {pol : ConsumePolicy} {s s1 s2 : List ResId} {tr : Trace}
    (h1 : SafeTrace pol s tr s1) (h2 : SafeTrace pol s tr s2) : s1 = s2 := by
  induction h1 generalizing s2 with
  | nil _ => cases h2; rfl
  | acquire _ _ ih => cases h2 with | acquire _ h2' => exact ih h2'
  | consume _ _ _ ih => cases h2 with | consume _ _ h2' => exact ih h2'

/-- Exact linear conservation equation: initial + acquisitions = consumptions + final. -/
theorem safeTrace_count_balance {pol : ConsumePolicy} {s s' : List ResId} {tr : Trace}
    (hs : Sorted s) (h : SafeTrace pol s tr s') (r : ResId) :
    (if r ∈ s then 1 else 0) + acquireCount r tr = consumeCount r tr + (if r ∈ s' then 1 else 0) := by
  induction h with
  | nil _ => simp [acquireCount, consumeCount]
  | @acquire s0 _ r0 _ hnot _ ih =>
    have ih' := ih (sorted_insertRes hs); simp only [acquireCount, consumeCount]
    by_cases hrr : r0 = r
    · subst hrr
      have hmem_ins : r0 ∈ insertRes r0 s0 := (mem_insertRes r0 r0 s0).mpr (Or.inl rfl)
      simp only [hnot, hmem_ins, ↓reduceIte] at ih' ⊢; omega
    · have hiff : r ∈ insertRes r0 s0 ↔ r ∈ s0 := by
        rw [mem_insertRes]; exact ⟨fun h => h.elim (fun heq => absurd heq.symm hrr) id, Or.inr⟩
      simp only [hrr, ↓reduceIte]
      by_cases hm : r ∈ s0
      · have hm' := hiff.mpr hm; simp only [hm, hm', ↓reduceIte] at ih' ⊢; omega
      · have hm' : r ∉ insertRes r0 s0 := fun hx => hm (hiff.mp hx)
        simp only [hm, hm', ↓reduceIte] at ih' ⊢; omega
  | @consume s0 _ r0 _ _ hmem _ _ ih =>
    have ih' := ih (sorted_removeRes hs); simp only [acquireCount, consumeCount]
    by_cases hrr : r0 = r
    · subst hrr
      have hnot_rem : r0 ∉ removeRes r0 s0 := by
        rw [mem_removeRes_of_sorted hs]; intro ⟨hne, _⟩; exact hne rfl
      simp only [hmem, hnot_rem, ↓reduceIte] at ih' ⊢; omega
    · have hiff : r ∈ removeRes r0 s0 ↔ r ∈ s0 := by
        rw [mem_removeRes_of_sorted hs]; exact ⟨fun h => h.2, fun h => ⟨Ne.symm hrr, h⟩⟩
      simp only [hrr, ↓reduceIte]
      by_cases hm : r ∈ s0
      · have hm' := hiff.mpr hm; simp only [hm, hm', ↓reduceIte] at ih' ⊢; omega
      · have hm' : r ∉ removeRes r0 s0 := fun hx => hm (hiff.mp hx)
        simp only [hm, hm', ↓reduceIte] at ih' ⊢; omega
theorem safeTrace_empty_exact_balance {pol : ConsumePolicy} {tr : Trace}
    (h : SafeTrace pol [] tr []) (r : ResId) : consumeCount r tr = acquireCount r tr := by
  have hbal := safeTrace_count_balance (by trivial : Sorted []) h r; simp at hbal; omega

/-- Prefix linear invariant: at every intermediate point, `consumeCount ≤ acquireCount ≤ consumeCount + 1`. -/
theorem safeTrace_prefix_linear_bounds {pol : ConsumePolicy} {s' : List ResId}
    {tr p q : Trace} (h : SafeTrace pol [] tr s') (hsplit : tr = p ++ q) (r : ResId) :
    consumeCount r p ≤ acquireCount r p ∧ acquireCount r p ≤ consumeCount r p + 1 := by
  subst hsplit
  obtain ⟨_, hp, _⟩ := safeTrace_split h
  have hbal := safeTrace_count_balance (by trivial : Sorted []) hp r
  simp only [List.not_mem_nil, ↓reduceIte, Nat.zero_add] at hbal; split at hbal <;> omega
theorem safeTrace_policy_mono {pol1 pol2 : ConsumePolicy}
    (hmono : ∀ r c, pol1.authorized r c = true → pol2.authorized r c = true)
    {s s' : List ResId} {tr : Trace} (h : SafeTrace pol1 s tr s') : SafeTrace pol2 s tr s' := by
  induction h with
  | nil s0 => exact .nil s0
  | acquire hnot _ ih => exact .acquire hnot ih
  | consume hmem hauth _ ih => exact .consume hmem (hmono _ _ hauth) ih

-- ============================================================================
-- Section 4: Stage1 Static `mustConsume` Verifier
-- ============================================================================
inductive ConsumeViolation where
  | alreadyLive (r : ResId) | notLiveOrDoubleConsumed (r : ResId)
  | unauthorizedConsumer (r : ResId) (c : ConsumerId)
  | branchConsumptionMismatch (thenOut elseOut : List ResId)
  | emptyMatch | matchArmMismatch (expected actual : List ResId)
  | loopNotObligationNeutral (before after : List ResId)
  | unconsumedAtExit (leaked : List ResId) | unconsumedAtScopeExit (r : ResId)
  deriving Repr, DecidableEq

mutual
  def checkStmt (pol : ConsumePolicy) (Γ : List ResId) : Stmt → Except ConsumeViolation (List ResId)
    | .noop => .ok Γ
    | .acquire r => if memBool r Γ then .error (.alreadyLive r) else .ok (insertRes r Γ)
    | .consume r c =>
      if !memBool r Γ then .error (.notLiveOrDoubleConsumed r)
      else if !pol.authorized r c then .error (.unauthorizedConsumer r c) else .ok (removeRes r Γ)
    | .seq s1 s2 => match checkStmt pol Γ s1 with | .error e => .error e | .ok Γ1 => checkStmt pol Γ1 s2
    | .block body => checkBlock pol Γ body
    | .branch t e =>
      match checkStmt pol Γ t with
      | .error err => .error err
      | .ok Γt => match checkStmt pol Γ e with
        | .error err => .error err
        | .ok Γe => if Γt == Γe then .ok Γt else .error (.branchConsumptionMismatch Γt Γe)
    | .matchCase arms =>
      match arms with
      | [] => .error .emptyMatch
      | a :: rest => match checkStmt pol Γ a with
        | .error err => .error err | .ok Γ0 => checkMatchArms pol Γ Γ0 rest
    | .loop body =>
      match checkStmt pol Γ body with
      | .error err => .error err
      | .ok Γ' => if Γ' == Γ then .ok Γ else .error (.loopNotObligationNeutral Γ Γ')
    | .withScope r body =>
      if memBool r Γ then .error (.alreadyLive r)
      else match checkStmt pol (insertRes r Γ) body with
        | .error err => .error err
        | .ok Γ' => if memBool r Γ' then .error (.unconsumedAtScopeExit r) else .ok Γ'

  def checkBlock (pol : ConsumePolicy) (Γ : List ResId) : List Stmt → Except ConsumeViolation (List ResId)
    | [] => .ok Γ
    | s :: rest => match checkStmt pol Γ s with | .error e => .error e | .ok Γ1 => checkBlock pol Γ1 rest

  def checkMatchArms (pol : ConsumePolicy) (Γ Γ0 : List ResId) : List Stmt → Except ConsumeViolation (List ResId)
    | [] => .ok Γ0
    | a :: rest => match checkStmt pol Γ a with
      | .error e => .error e
      | .ok Γa => if Γa == Γ0 then checkMatchArms pol Γ Γ0 rest else .error (.matchArmMismatch Γ0 Γa)
end

def checkProgram (pol : ConsumePolicy) (s : Stmt) : Except ConsumeViolation Unit :=
  match checkStmt pol [] s with
  | .error e => .error e
  | .ok Γ' => if Γ' == [] then .ok () else .error (.unconsumedAtExit Γ')

-- ============================================================================
-- Section 5: Core Soundness Proofs Across All Control-Flow Constructs
-- ============================================================================
theorem checkMatchArms_eq_expected {pol : ConsumePolicy} {Γ Γ0 Γ' : List ResId}
    {arms : List Stmt} (h : checkMatchArms pol Γ Γ0 arms = .ok Γ') : Γ' = Γ0 := by
  induction arms with
  | nil => simp only [checkMatchArms, Except.ok.injEq] at h; exact h.symm
  | cons a _ ih =>
    simp only [checkMatchArms] at h
    cases hca : checkStmt pol Γ a with
    | error _ => simp [hca] at h
    | ok Γa =>
      simp only [hca] at h
      by_cases heq : (Γa == Γ0) = true
      · simp only [heq, ↓reduceIte] at h; exact ih h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem checkMatchArms_mem {pol : ConsumePolicy} {Γ Γ0 Γ' : List ResId}
    {arms : List Stmt} (h : checkMatchArms pol Γ Γ0 arms = .ok Γ')
    {a : Stmt} (ha : a ∈ arms) : checkStmt pol Γ a = .ok Γ0 := by
  induction arms with
  | nil => cases ha
  | cons hd _ ih =>
    simp only [checkMatchArms] at h
    cases hchd : checkStmt pol Γ hd with
    | error _ => simp [hchd] at h
    | ok Γa =>
      simp only [hchd] at h
      by_cases heq : (Γa == Γ0) = true
      · simp only [heq, ↓reduceIte] at h
        cases ha with | head => rw [eq_of_beq heq] at hchd; exact hchd | tail _ htl => exact ih h htl
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Main inductive soundness theorem across all 9 statement forms. -/
theorem checkStmt_sound {pol : ConsumePolicy} {s : Stmt} {tr : Trace} (hexec : Exec s tr) :
    ∀ {Γ Γ' : List ResId}, checkStmt pol Γ s = .ok Γ' → SafeTrace pol Γ tr Γ' := by
  induction hexec with
  | noop => intro Γ Γ' h; simp only [checkStmt, Except.ok.injEq] at h; subst h; exact .nil Γ
  | acquire r =>
    intro Γ Γ' h; simp only [checkStmt] at h
    by_cases hm : memBool r Γ = true
    · simp [hm] at h
    · have hmf := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
      exact .acquire ((memBool_false_iff_not_mem r Γ).mp hmf) (.nil _)
  | consume r c =>
    intro Γ Γ' h; simp only [checkStmt] at h
    by_cases hm : memBool r Γ = true
    · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ha : pol.authorized r c = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; exact .consume ((memBool_iff_mem r Γ).mp hm) ha (.nil _)
      · simp [Bool.eq_false_iff.mpr ha] at h
    · simp [Bool.eq_false_iff.mpr hm] at h
  | @seq s1 _ _ _ _ _ ih1 ih2 =>
    intro Γ Γ' h; simp only [checkStmt] at h
    cases h1 : checkStmt pol Γ s1 with
    | error _ => simp [h1] at h
    | ok _ => simp only [h1] at h; exact safeTrace_append (ih1 h1) (ih2 h)
  | blockNil => intro Γ Γ' h; simp only [checkStmt, checkBlock, Except.ok.injEq] at h; subst h; exact .nil Γ
  | @blockCons s0 _ _ _ _ _ ih1 ih2 =>
    intro Γ Γ' h; simp only [checkStmt, checkBlock] at h
    cases h1 : checkStmt pol Γ s0 with
    | error _ => simp [h1] at h
    | ok _ => simp only [h1] at h; exact safeTrace_append (ih1 h1) (ih2 (by simpa [checkStmt] using h))
  | @branchThen t e _ _ ih =>
    intro Γ Γ' h; simp only [checkStmt] at h
    cases ht : checkStmt pol Γ t with
    | error _ => simp [ht] at h
    | ok Γt =>
      simp only [ht] at h
      cases he : checkStmt pol Γ e with
      | error _ => simp [he] at h
      | ok Γe =>
        simp only [he] at h
        by_cases heq : (Γt == Γe) = true
        · simp only [heq, ↓reduceIte, Except.ok.injEq] at h; subst h; exact ih ht
        · simp [heq] at h
  | @branchElse t e _ _ ih =>
    intro Γ Γ' h; simp only [checkStmt] at h
    cases ht : checkStmt pol Γ t with
    | error _ => simp [ht] at h
    | ok Γt =>
      simp only [ht] at h
      cases he : checkStmt pol Γ e with
      | error _ => simp [he] at h
      | ok Γe =>
        simp only [he] at h
        by_cases heq : (Γt == Γe) = true
        · simp only [heq, ↓reduceIte, Except.ok.injEq] at h; subst h; rw [eq_of_beq heq]; exact ih he
        · simp [heq] at h
  | @matchArm arms _ _ ha _ ih =>
    intro Γ Γ' h
    cases arms with
    | nil => cases ha
    | cons a0 _ =>
      simp only [checkStmt] at h
      cases h0 : checkStmt pol Γ a0 with
      | error _ => simp [h0] at h
      | ok _ =>
        simp only [h0] at h; have hΓ' := checkMatchArms_eq_expected h; subst hΓ'
        cases ha with | head => exact ih h0 | tail _ hrest => exact ih (checkMatchArms_mem h hrest)
  | @loopZero body =>
    intro Γ Γ' h; simp only [checkStmt] at h
    cases hb : checkStmt pol Γ body with
    | error _ => simp [hb] at h
    | ok Γb =>
      simp only [hb] at h
      by_cases heq : (Γb == Γ) = true
      · simp only [heq, ↓reduceIte, Except.ok.injEq] at h; subst h; exact .nil Γ
      · simp [heq] at h
  | @loopStep body _ _ _ _ ihBody ihRest =>
    intro Γ Γ' h; have hloop := h; simp only [checkStmt] at h
    cases hb : checkStmt pol Γ body with
    | error _ => simp [hb] at h
    | ok Γb =>
      simp only [hb] at h
      by_cases heq : (Γb == Γ) = true
      · simp only [heq, ↓reduceIte, Except.ok.injEq] at h; subst h
        have hEq := eq_of_beq heq; subst hEq; exact safeTrace_append (ihBody hb) (ihRest hloop)
      · simp [heq] at h
  | @withScope r body _ _ ih =>
    intro Γ Γ' h; simp only [checkStmt] at h
    by_cases hm : memBool r Γ = true
    · simp [hm] at h
    · have hmf := Bool.eq_false_iff.mpr hm; simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : checkStmt pol (insertRes r Γ) body with
      | error _ => simp [hb] at h
      | ok Γb =>
        simp only [hb] at h
        by_cases hmb : memBool r Γb = true
        · simp [hmb] at h
        · have hmbf := Bool.eq_false_iff.mpr hmb
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
          exact .acquire ((memBool_false_iff_not_mem r Γ).mp hmf) (ih hb)

/-- Every accepted loop is obligation-neutral (`Γ' = Γ`) across all `k ≥ 0` iterations. -/
theorem checkStmt_loop_balanced {pol : ConsumePolicy} {Γ Γ' : List ResId} {body : Stmt}
    (hs : Sorted Γ) (h : checkStmt pol Γ (.loop body) = .ok Γ') :
    Γ' = Γ ∧ ∀ tr, Exec (.loop body) tr →
      SafeTrace pol Γ tr Γ ∧ ∀ r, consumeCount r tr = acquireCount r tr := by
  have hEq : Γ' = Γ := by
    simp only [checkStmt] at h
    cases hb : checkStmt pol Γ body with
    | error _ => simp [hb] at h
    | ok Γb =>
      simp only [hb] at h
      by_cases heq : (Γb == Γ) = true
      · simp only [heq, ↓reduceIte, Except.ok.injEq] at h; exact h.symm
      · simp [heq] at h
  subst hEq
  refine ⟨rfl, fun tr hexec => ?_⟩
  have hsafe := checkStmt_sound hexec h
  exact ⟨hsafe, fun r => by have hbal := safeTrace_count_balance hs hsafe r; omega⟩

/-- Every accepted `withScope r body` discharges `r` before exit on every path. -/
theorem checkStmt_withScope_discharged {pol : ConsumePolicy} {Γ Γ' : List ResId}
    {r : ResId} {body : Stmt} (hs : Sorted Γ)
    (h : checkStmt pol Γ (.withScope r body) = .ok Γ') :
    r ∉ Γ ∧ r ∉ Γ' ∧ ∀ tr, Exec (.withScope r body) tr →
      acquireCount r tr ≥ 1 ∧ consumeCount r tr = acquireCount r tr := by
  have hparts : r ∉ Γ ∧ r ∉ Γ' := by
    simp only [checkStmt] at h
    by_cases hm : memBool r Γ = true
    · simp [hm] at h
    · have hmf := Bool.eq_false_iff.mpr hm; simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : checkStmt pol (insertRes r Γ) body with
      | error _ => simp [hb] at h
      | ok Γb =>
        simp only [hb] at h
        by_cases hmb : memBool r Γb = true
        · simp [hmb] at h
        · have hmbf := Bool.eq_false_iff.mpr hmb
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
          exact ⟨(memBool_false_iff_not_mem r Γ).mp hmf, (memBool_false_iff_not_mem r Γb).mp hmbf⟩
  refine ⟨hparts.1, hparts.2, fun tr hexec => ?_⟩
  have hsafe := checkStmt_sound hexec h
  have hbal := safeTrace_count_balance hs hsafe r
  simp only [hparts.1, hparts.2, ↓reduceIte] at hbal
  cases hexec with | withScope _ => simp only [acquireCount, ↓reduceIte] at hbal ⊢; omega

-- ============================================================================
-- Section 6: Master Whole-Program Exact-Once Soundness Theorems
-- ============================================================================
theorem checkProgram_iff_empty (pol : ConsumePolicy) (s : Stmt) :
    checkProgram pol s = .ok () ↔ checkStmt pol [] s = .ok [] := by
  unfold checkProgram; cases checkStmt pol [] s with | error _ => simp | ok Γ' => cases Γ' <;> simp

/-- **Master Soundness Theorem**: Every accepted program executes safely along
    EVERY control-flow path, uses only authorized consumers, satisfies exact
    linear balance (`consumeCount = acquireCount`), and maintains prefix-level
    zero-double-close and linear uniqueness at every intermediate step. -/
theorem checkProgram_sound_exact_once {pol : ConsumePolicy} {s : Stmt}
    (hok : checkProgram pol s = .ok ()) {tr : Trace} (hexec : Exec s tr) :
    SafeTrace pol [] tr [] ∧ AllAuthorized pol tr ∧
    (∀ r, consumeCount r tr = acquireCount r tr) ∧
    (∀ p q, tr = p ++ q → ∀ r,
      consumeCount r p ≤ acquireCount r p ∧ acquireCount r p ≤ consumeCount r p + 1) := by
  have hsafe := checkStmt_sound hexec ((checkProgram_iff_empty pol s).mp hok)
  exact ⟨hsafe, safeTrace_allAuthorized hsafe, safeTrace_empty_exact_balance hsafe,
         fun p q hsplit r => safeTrace_prefix_linear_bounds hsafe hsplit r⟩

theorem checkProgram_acquired_once_consumed_once {pol : ConsumePolicy} {s : Stmt}
    (hok : checkProgram pol s = .ok ()) {tr : Trace} (hexec : Exec s tr)
    {r : ResId} (hacq : acquireCount r tr = 1) : consumeCount r tr = 1 := by
  have h := (checkProgram_sound_exact_once hok hexec).2.2.1 r; omega
theorem checkProgram_zero_leaks {pol : ConsumePolicy} {s : Stmt}
    (hok : checkProgram pol s = .ok ()) {tr : Trace} (hexec : Exec s tr) (r : ResId) :
    ¬ (consumeCount r tr < acquireCount r tr) := by
  have h := (checkProgram_sound_exact_once hok hexec).2.2.1 r; omega
theorem checkProgram_zero_double_close {pol : ConsumePolicy} {s : Stmt}
    (hok : checkProgram pol s = .ok ()) {tr : Trace} (hexec : Exec s tr) (r : ResId) :
    ¬ (consumeCount r tr > acquireCount r tr) := by
  have h := (checkProgram_sound_exact_once hok hexec).2.2.1 r; omega
theorem checkProgram_zero_phantom_consume {pol : ConsumePolicy} {s : Stmt}
    (hok : checkProgram pol s = .ok ()) {tr : Trace} (hexec : Exec s tr)
    {r : ResId} (hzero : acquireCount r tr = 0) : consumeCount r tr = 0 := by
  have h := (checkProgram_sound_exact_once hok hexec).2.2.1 r; omega

-- ============================================================================
-- Section 7: Non-Vacuity, Compositionality & Algebraic Laws
-- ============================================================================
mutual
  /-- Non-vacuity: every accepted statement admits at least one execution trace. -/
  theorem checkStmt_has_exec {pol : ConsumePolicy} :
      ∀ (s : Stmt) {Γ Γ' : List ResId}, checkStmt pol Γ s = .ok Γ' → ∃ tr, Exec s tr
    | .noop, _, _, _ => ⟨[], .noop⟩
    | .acquire r, _, _, _ => ⟨[.evAcquire r], .acquire r⟩
    | .consume r c, _, _, _ => ⟨[.evConsume r c], .consume r c⟩
    | .seq s1 s2, Γ, _, h => by
      simp only [checkStmt] at h
      cases h1 : checkStmt pol Γ s1 with
      | error _ => simp [h1] at h
      | ok _ =>
        simp only [h1] at h
        obtain ⟨t1, ht1⟩ := checkStmt_has_exec s1 h1; obtain ⟨t2, ht2⟩ := checkStmt_has_exec s2 h
        exact ⟨t1 ++ t2, .seq ht1 ht2⟩
    | .block body, _, _, h => checkBlock_has_exec body h
    | .branch t _, Γ, _, h => by
      simp only [checkStmt] at h
      cases ht : checkStmt pol Γ t with
      | error _ => simp [ht] at h | ok _ => obtain ⟨tr, htr⟩ := checkStmt_has_exec t ht; exact ⟨tr, .branchThen htr⟩
    | .matchCase arms, Γ, _, h => by
      cases arms with
      | nil => simp [checkStmt] at h
      | cons a _ =>
        simp only [checkStmt] at h
        cases ha : checkStmt pol Γ a with
        | error _ => simp [ha] at h
        | ok _ => obtain ⟨tr, htr⟩ := checkStmt_has_exec a ha; exact ⟨tr, .matchArm (List.mem_cons_self ..) htr⟩
    | .loop _, _, _, _ => ⟨[], .loopZero⟩
    | .withScope r body, Γ, _, h => by
      simp only [checkStmt] at h
      by_cases hm : memBool r Γ = true
      · simp [hm] at h
      · have hmf := Bool.eq_false_iff.mpr hm; simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h
        cases hb : checkStmt pol (insertRes r Γ) body with
        | error _ => simp [hb] at h | ok _ => obtain ⟨tr, htr⟩ := checkStmt_has_exec body hb; exact ⟨.evAcquire r :: tr, .withScope htr⟩

  theorem checkBlock_has_exec {pol : ConsumePolicy} :
      ∀ (body : List Stmt) {Γ Γ' : List ResId}, checkBlock pol Γ body = .ok Γ' → ∃ tr, Exec (.block body) tr
    | [], _, _, _ => ⟨[], .blockNil⟩
    | b :: bs, Γ, _, h => by
      simp only [checkBlock] at h
      cases hb : checkStmt pol Γ b with
      | error _ => simp [hb] at h
      | ok _ =>
        simp only [hb] at h
        obtain ⟨t1, ht1⟩ := checkStmt_has_exec b hb; obtain ⟨t2, ht2⟩ := checkBlock_has_exec bs h
        exact ⟨t1 ++ t2, .blockCons ht1 ht2⟩
end

theorem checkProgram_seq_compose {pol : ConsumePolicy} {s1 s2 : Stmt}
    (h1 : checkProgram pol s1 = .ok ()) (h2 : checkProgram pol s2 = .ok ()) :
    checkProgram pol (.seq s1 s2) = .ok () := by
  rw [checkProgram_iff_empty] at h1 h2 ⊢; simp [checkStmt, h1, h2]

theorem checkProgram_branch_compose {pol : ConsumePolicy} {t e : Stmt}
    (ht : checkProgram pol t = .ok ()) (he : checkProgram pol e = .ok ()) :
    checkProgram pol (.branch t e) = .ok () := by
  rw [checkProgram_iff_empty] at ht he ⊢; simp [checkStmt, ht, he]

theorem checkProgram_loop_compose {pol : ConsumePolicy} {body : Stmt}
    (hb : checkProgram pol body = .ok ()) : checkProgram pol (.loop body) = .ok () := by
  rw [checkProgram_iff_empty] at hb ⊢; simp [checkStmt, hb]

theorem checkStmt_branch_comm {pol : ConsumePolicy} {Γ Γ' : List ResId} {t e : Stmt}
    (h : checkStmt pol Γ (.branch t e) = .ok Γ') : checkStmt pol Γ (.branch e t) = .ok Γ' := by
  simp only [checkStmt] at h ⊢
  cases ht : checkStmt pol Γ t with
  | error _ => simp [ht] at h
  | ok Γt =>
    simp only [ht] at h
    cases he : checkStmt pol Γ e with
    | error _ => simp [he] at h
    | ok Γe =>
      simp only [he] at h ⊢
      by_cases heq : (Γt == Γe) = true
      · simp only [heq, ↓reduceIte, Except.ok.injEq] at h; subst h; have hEq := eq_of_beq heq; subst hEq; simp
      · simp [heq] at h

theorem checkStmt_seq_assoc (pol : ConsumePolicy) (Γ : List ResId) (s1 s2 s3 : Stmt) :
    checkStmt pol Γ (.seq (.seq s1 s2) s3) = checkStmt pol Γ (.seq s1 (.seq s2 s3)) := by
  simp only [checkStmt]
  cases checkStmt pol Γ s1 with | error _ => rfl | ok Γ1 => cases checkStmt pol Γ1 s2 <;> rfl

mutual
  /-- Consumer-policy monotonicity: widening authorized consumers preserves acceptance. -/
  theorem checkStmt_policy_mono {pol1 pol2 : ConsumePolicy}
      (hmono : ∀ r c, pol1.authorized r c = true → pol2.authorized r c = true) :
      ∀ (s : Stmt) {Γ Γ' : List ResId}, checkStmt pol1 Γ s = .ok Γ' → checkStmt pol2 Γ s = .ok Γ'
    | .noop, _, _, h => h
    | .acquire _, _, _, h => h
    | .consume r c, Γ, _, h => by
      simp only [checkStmt] at h ⊢
      by_cases hm : memBool r Γ = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ha1 : pol1.authorized r c = true
        · have ha2 := hmono r c ha1; simp only [ha1, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        · simp [Bool.eq_false_iff.mpr ha1] at h
      · simp [Bool.eq_false_iff.mpr hm] at h
    | .seq s1 s2, Γ, _, h => by
      simp only [checkStmt] at h ⊢
      cases h1 : checkStmt pol1 Γ s1 with
      | error _ => simp [h1] at h
      | ok _ => simp only [h1] at h; rw [checkStmt_policy_mono hmono s1 h1]; exact checkStmt_policy_mono hmono s2 h
    | .block body, _, _, h => checkBlock_policy_mono hmono body h
    | .branch t e, Γ, _, h => by
      simp only [checkStmt] at h ⊢
      cases ht : checkStmt pol1 Γ t with
      | error _ => simp [ht] at h
      | ok _ =>
        simp only [ht] at h
        cases he : checkStmt pol1 Γ e with
        | error _ => simp [he] at h
        | ok _ => simp only [he] at h; rw [checkStmt_policy_mono hmono t ht, checkStmt_policy_mono hmono e he]; exact h
    | .matchCase arms, Γ, _, h => by
      cases arms with
      | nil => simp [checkStmt] at h
      | cons a rest =>
        simp only [checkStmt] at h ⊢
        cases ha : checkStmt pol1 Γ a with
        | error _ => simp [ha] at h
        | ok _ => simp only [ha] at h; rw [checkStmt_policy_mono hmono a ha]; exact checkMatchArms_policy_mono hmono rest h
    | .loop body, Γ, _, h => by
      simp only [checkStmt] at h ⊢
      cases hb : checkStmt pol1 Γ body with
      | error _ => simp [hb] at h | ok _ => simp only [hb] at h; rw [checkStmt_policy_mono hmono body hb]; exact h
    | .withScope r body, Γ, _, h => by
      simp only [checkStmt] at h ⊢
      by_cases hm : memBool r Γ = true
      · simp [hm] at h
      · have hmf := Bool.eq_false_iff.mpr hm; simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hb : checkStmt pol1 (insertRes r Γ) body with
        | error _ => simp [hb] at h | ok _ => simp only [hb] at h; rw [checkStmt_policy_mono hmono body hb]; exact h

  theorem checkBlock_policy_mono {pol1 pol2 : ConsumePolicy}
      (hmono : ∀ r c, pol1.authorized r c = true → pol2.authorized r c = true) :
      ∀ (body : List Stmt) {Γ Γ' : List ResId}, checkBlock pol1 Γ body = .ok Γ' → checkBlock pol2 Γ body = .ok Γ'
    | [], _, _, h => h
    | b :: bs, Γ, _, h => by
      simp only [checkBlock] at h ⊢
      cases hb : checkStmt pol1 Γ b with
      | error _ => simp [hb] at h | ok _ => simp only [hb] at h; rw [checkStmt_policy_mono hmono b hb]; exact checkBlock_policy_mono hmono bs h

  theorem checkMatchArms_policy_mono {pol1 pol2 : ConsumePolicy}
      (hmono : ∀ r c, pol1.authorized r c = true → pol2.authorized r c = true) :
      ∀ (arms : List Stmt) {Γ Γ0 Γ' : List ResId}, checkMatchArms pol1 Γ Γ0 arms = .ok Γ' → checkMatchArms pol2 Γ Γ0 arms = .ok Γ'
    | [], _, _, _, h => h
    | a :: rest, Γ, Γ0, _, h => by
      simp only [checkMatchArms] at h ⊢
      cases ha : checkStmt pol1 Γ a with
      | error _ => simp [ha] at h
      | ok Γa =>
        simp only [ha] at h; rw [checkStmt_policy_mono hmono a ha]
        by_cases heq : (Γa == Γ0) = true
        · simp only [heq, ↓reduceIte] at h ⊢; exact checkMatchArms_policy_mono hmono rest h
        · simp [heq] at h
end

-- ============================================================================
-- Section 8: Violation Rejection Theorems & Concrete End-to-End Witnesses
-- ============================================================================
theorem reject_unconsumed_at_exit (pol : ConsumePolicy) (r : ResId) :
    checkProgram pol (.acquire r) = .error (.unconsumedAtExit [r]) := by simp [checkProgram, checkStmt, memBool, insertRes]
theorem reject_double_close {pol : ConsumePolicy} {r : ResId} {c : ConsumerId} (hauth : pol.authorized r c = true) :
    checkProgram pol (.seq (.acquire r) (.seq (.consume r c) (.consume r c))) = .error (.notLiveOrDoubleConsumed r) := by
  simp [checkProgram, checkStmt, memBool, insertRes, removeRes, hauth]
theorem reject_unauthorized_consumer {pol : ConsumePolicy} {r : ResId} {c : ConsumerId} (hunauth : pol.authorized r c = false) :
    checkProgram pol (.seq (.acquire r) (.consume r c)) = .error (.unauthorizedConsumer r c) := by
  simp [checkProgram, checkStmt, memBool, insertRes, hunauth]
theorem reject_branch_mismatch {pol : ConsumePolicy} {r : ResId} {c : ConsumerId} (hauth : pol.authorized r c = true) :
    checkProgram pol (.seq (.acquire r) (.branch (.consume r c) .noop)) = .error (.branchConsumptionMismatch [] [r]) := by
  simp [checkProgram, checkStmt, memBool, insertRes, removeRes, hauth]
theorem reject_match_arm_mismatch {pol : ConsumePolicy} {r : ResId} {c : ConsumerId} (hauth : pol.authorized r c = true) :
    checkProgram pol (.seq (.acquire r) (.matchCase [.consume r c, .noop])) = .error (.matchArmMismatch [] [r]) := by
  simp [checkProgram, checkStmt, checkMatchArms, memBool, insertRes, removeRes, hauth]
theorem reject_empty_match (pol : ConsumePolicy) :
    checkProgram pol (.matchCase []) = .error .emptyMatch := by simp [checkProgram, checkStmt]
theorem reject_loop_leak (pol : ConsumePolicy) (r : ResId) :
    checkProgram pol (.loop (.acquire r)) = .error (.loopNotObligationNeutral [] [r]) := by
  simp [checkProgram, checkStmt, memBool, insertRes]
theorem reject_loop_consumes_outer {pol : ConsumePolicy} {r : ResId} {c : ConsumerId} (hauth : pol.authorized r c = true) :
    checkProgram pol (.seq (.acquire r) (.loop (.consume r c))) = .error (.loopNotObligationNeutral [r] []) := by
  simp [checkProgram, checkStmt, memBool, insertRes, removeRes, hauth]
theorem reject_already_live (pol : ConsumePolicy) (r : ResId) :
    checkProgram pol (.seq (.acquire r) (.acquire r)) = .error (.alreadyLive r) := by
  simp [checkProgram, checkStmt, memBool, insertRes]
theorem reject_withScope_leak (pol : ConsumePolicy) (r : ResId) :
    checkProgram pol (.withScope r .noop) = .error (.unconsumedAtScopeExit r) := by
  simp [checkProgram, checkStmt, memBool, insertRes]

def samplePolicy : ConsumePolicy where
  authorized r c := (r == 0 && (c == 10 || c == 11)) || (r == 1 && (c == 20 || c == 21))

def witnessBranchProgram : Stmt := .block [.acquire 0, .branch (.consume 0 10) (.consume 0 11)]

theorem witnessBranchProgram_accepted : checkProgram samplePolicy witnessBranchProgram = .ok () := rfl

theorem witnessBranchProgram_exact_once {tr : Trace} (hexec : Exec witnessBranchProgram tr) :
    consumeCount 0 tr = 1 ∧ AllAuthorized samplePolicy tr := by
  have hsound := checkProgram_sound_exact_once witnessBranchProgram_accepted hexec
  have hacq : acquireCount 0 tr = 1 := by
    cases hexec with
    | blockCons h1 h2 =>
      cases h1; cases h2 with
      | blockCons h3 h4 =>
        cases h4; cases h3 with | branchThen ht => cases ht; rfl | branchElse he => cases he; rfl
  exact ⟨by have := hsound.2.2.1 0; omega, hsound.2.1⟩

def witnessLoopMatchProgram : Stmt :=
  .withScope 0 (.seq (.loop (.seq (.acquire 1) (.matchCase [.consume 1 20, .consume 1 21]))) (.consume 0 10))

theorem witnessLoopMatchProgram_accepted : checkProgram samplePolicy witnessLoopMatchProgram = .ok () := rfl

theorem witnessLoopMatchProgram_sound {tr : Trace} (hexec : Exec witnessLoopMatchProgram tr) :
    SafeTrace samplePolicy [] tr [] ∧ AllAuthorized samplePolicy tr ∧
    (∀ r, consumeCount r tr = acquireCount r tr) := by
  have h := checkProgram_sound_exact_once witnessLoopMatchProgram_accepted hexec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ZedVerify.Stage1LinearResourceMustConsumeSound
