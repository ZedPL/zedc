/-
  Wave 92 — Formal Zero-Trust Lean 4 Soundness Proof
  Task: w92_lean_18_raft_election_safe
  Repository: ZedPL/zedc
  Module: verify/lean/w92/RaftElectionSafetyAtMostOneLeaderSound.lean

  Formal Proof of Raft Election Safety:
  At most one leader can be elected in any given term under quorum intersection.

  Contents:
    1. Weighted & Uniform Majority Quorum Intersection (Pigeonhole / Inclusion-Exclusion):
       - `weightSum`, `countTrue`, inclusion-exclusion identity `weightSum_or_add_and`,
         and strict majority intersection (`weighted_majority_quorum_intersection`,
         `majority_quorum_intersection`).
       - `List NodeId` duplicate-free (`NodupList`) majority quorum intersection
         (`list_majority_quorum_intersection`).
       - Abstract `QuorumSystem` generalization (`abstract_quorum_election_safety`).
    2. Asynchronous Raft Distributed State Machine:
       - Per-server state (`currentTerm`, `votedFor`, `role`, `votesGranted`, `log`),
         log up-to-dateness predicate (`logUpToDate`), and monotonic message soup
         (`sentMsgs` modeling arbitrary message delay, duplication, reordering, and loss).
       - Full Raft election & replication transitions (`Step`): `timeout`,
         `handleRequestVoteGrantHigherTerm`, `handleRequestVoteGrantSameTerm`,
         `handleRequestVoteDeny`, `handleRequestVoteRespGrant`, `becomeLeader`,
         `stepDown`, `clientAppend`, `leaderBroadcast`.
    3. Inductive Safety Invariant (`RaftInv`) & Preservation:
       - `VoteTermBound`, `AtMostOneVotePerTerm`, `VotesGrantedBackedByMsg`,
         `LeaderHasQuorum`, and `AppendEntriesHasQuorum`.
       - Proves `init_inv`, `step_preserves_inv`, `stepStar_preserves_inv`,
         `stepStar_msgs_mono`, and `stepStar_term_mono`.
    4. Main Raft Election Safety Theorems:
       - `raft_election_safety_concurrent`: at most one leader in any term in any reachable state.
       - `raft_election_safety_historical`: at most one leader ever elected in a given term
         across any two states `s₁ →* s₂` along a reachable trace (even after step-down).
       - `raft_election_safety_appendEntries`: at most one leader ever emits `appendEntries`
         in any given term.
       - `abstract_quorum_election_safety`: abstract quorum system election safety.
    5. Executable Deterministic Trace Runner & Soundness Bridge:
       - `Action`, `execStep`, `execTrace` with `execStep_sound` and `execTrace_sound`.
       - Concrete executable 3-node, 5-node, split-vote, term-advancement, and weighted
         quorum witnesses verified by kernel reduction (`rfl` / `decide`).
    6. Negative Counterexample Theorems:
       - Half-quorum (`2 * k ≥ N`) violates election safety in a 4-node cluster.
       - Double-voting violates election safety even under strict majority in a 3-node cluster.
       - Distinct terms legitimately permit distinct leaders (term equality is necessary).
       - Non-strict weighted half-quorums fail to intersect.

  Zero-Trust Guarantee:
    ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
    ZERO `native_decide`, ZERO external imports (pure core Lean 4).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/RaftElectionSafetyAtMostOneLeaderSound.lean
-/

namespace ZedVerify.RaftElectionSafetyAtMostOneLeaderSound

/-! ## Section 1: Weighted & Uniform Majority Quorum Intersection -/

/-- Node identifier in a finite cluster `0, 1, ..., numNodes - 1`. -/
abbrev NodeId := Nat

/-- Monotonically increasing Raft election term. -/
abbrev Term := Nat

/-- Sum of weights `w i` over `i ∈ {0, ..., n - 1}` satisfying `p i = true`. -/
def weightSum (w : NodeId → Nat) (p : NodeId → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => weightSum w p k + if p k then w k else 0

/-- Total weight of all nodes `0 .. n - 1`. -/
def totalWeight (w : NodeId → Nat) (n : Nat) : Nat :=
  weightSum w (fun _ => true) n

/-- Count of nodes in `0 .. n - 1` satisfying `p i = true`. -/
def countTrue (p : NodeId → Bool) (n : Nat) : Nat :=
  weightSum (fun _ => 1) p n

theorem weightSum_le_total (w : NodeId → Nat) (p : NodeId → Bool) :
    ∀ n, weightSum w p n ≤ totalWeight w n
  | 0 => Nat.le_refl 0
  | k + 1 => by
      have ih := weightSum_le_total w p k
      unfold totalWeight at ih ⊢
      simp only [weightSum]
      cases p k <;> simp <;> omega

theorem weightSum_or_add_and (w : NodeId → Nat) (p q : NodeId → Bool) :
    ∀ n,
      weightSum w (fun i => p i || q i) n + weightSum w (fun i => p i && q i) n =
        weightSum w p n + weightSum w q n
  | 0 => rfl
  | k + 1 => by
      have ih := weightSum_or_add_and w p q k
      simp only [weightSum]
      by_cases hp : p k = true <;> by_cases hq : q k = true <;> simp [hp, hq] <;> omega

theorem exists_of_weightSum_pos (w : NodeId → Nat) (p : NodeId → Bool) :
    ∀ n, 0 < weightSum w p n → ∃ v, v < n ∧ p v = true ∧ 0 < w v
  | 0, h => by simp [weightSum] at h
  | k + 1, h => by
      simp only [weightSum] at h
      cases hp : p k with
      | false =>
        simp [hp] at h
        obtain ⟨v, hv, hpv, hwv⟩ := exists_of_weightSum_pos w p k h
        exact ⟨v, Nat.lt_succ_of_lt hv, hpv, hwv⟩
      | true =>
        simp [hp] at h
        by_cases hwk : 0 < w k
        · exact ⟨k, Nat.lt_succ_self k, hp, hwk⟩
        · have hpos : 0 < weightSum w p k := by omega
          obtain ⟨v, hv, hpv, hwv⟩ := exists_of_weightSum_pos w p k hpos
          exact ⟨v, Nat.lt_succ_of_lt hv, hpv, hwv⟩

/-- Weighted Majority Quorum Intersection Theorem:
    Any two strict weighted majorities over `0 .. n - 1` share a positively weighted voter. -/
theorem weighted_majority_quorum_intersection
    (w : NodeId → Nat) (p q : NodeId → Bool) (n : Nat)
    (hp : 2 * weightSum w p n > totalWeight w n)
    (hq : 2 * weightSum w q n > totalWeight w n) :
    ∃ v, v < n ∧ p v = true ∧ q v = true ∧ 0 < w v := by
  have hUnion : weightSum w (fun i => p i || q i) n ≤ totalWeight w n :=
    weightSum_le_total w (fun i => p i || q i) n
  have hIE := weightSum_or_add_and w p q n
  have hInterPos : 0 < weightSum w (fun i => p i && q i) n := by omega
  obtain ⟨v, hv, hpq, hwv⟩ := exists_of_weightSum_pos w (fun i => p i && q i) n hInterPos
  cases hpv : p v <;> cases hqv : q v
  · simp [hpv, hqv] at hpq
  · simp [hpv, hqv] at hpq
  · simp [hpv, hqv] at hpq
  · exact ⟨v, hv, hpv, hqv, hwv⟩

theorem totalWeight_ones : ∀ n, totalWeight (fun _ => 1) n = n
  | 0 => rfl
  | k + 1 => by
      have ih := totalWeight_ones k
      unfold totalWeight at ih ⊢
      simp only [weightSum, ite_true]
      omega

theorem countTrue_le (p : NodeId → Bool) (n : Nat) : countTrue p n ≤ n := by
  have h := weightSum_le_total (fun _ => 1) p n
  rw [totalWeight_ones] at h
  exact h

/-- Uniform Majority Quorum Intersection Theorem (Pigeonhole Principle):
    Any two strict majorities over `n` nodes share at least one node `v < n`. -/
theorem majority_quorum_intersection
    (p q : NodeId → Bool) (n : Nat)
    (hp : 2 * countTrue p n > n)
    (hq : 2 * countTrue q n > n) :
    ∃ v, v < n ∧ p v = true ∧ q v = true := by
  have hp' : 2 * weightSum (fun _ => 1) p n > totalWeight (fun _ => 1) n := by
    rw [totalWeight_ones]; exact hp
  have hq' : 2 * weightSum (fun _ => 1) q n > totalWeight (fun _ => 1) n := by
    rw [totalWeight_ones]; exact hq
  obtain ⟨v, hv, hpv, hqv, _⟩ :=
    weighted_majority_quorum_intersection (fun _ => 1) p q n hp' hq'
  exact ⟨v, hv, hpv, hqv⟩

/-- Helper: Boolean membership in a `List NodeId`. -/
def memBool (xs : List NodeId) (x : NodeId) : Bool :=
  xs.any (fun y => decide (y = x))

theorem memBool_eq_true_iff (xs : List NodeId) (x : NodeId) :
    memBool xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    simp [memBool]
  | cons a t ih =>
    simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mp hTail)
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mpr hTail)

/-- Duplicate-free list predicate. -/
inductive NodupList : List NodeId → Prop where
  | nil : NodupList []
  | cons {a : NodeId} {t : List NodeId} : a ∉ t → NodupList t → NodupList (a :: t)

theorem weightSum_ext (w : NodeId → Nat) (p q : NodeId → Bool) :
    ∀ n, (∀ i, i < n → p i = q i) → weightSum w p n = weightSum w q n
  | 0, _ => rfl
  | k + 1, h => by
      have ih := weightSum_ext w p q k (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hk := h k (Nat.lt_succ_self k)
      simp only [weightSum, ih, hk]

theorem countTrue_point_add (p : NodeId → Bool) (a : NodeId) :
    ∀ n, a < n → p a = false →
      countTrue (fun i => decide (i = a) || p i) n = countTrue p n + 1
  | 0, ha, _ => absurd ha (Nat.not_lt_zero a)
  | k + 1, ha, hpa => by
      unfold countTrue
      simp only [weightSum]
      by_cases hka : k = a
      · subst hka
        have hEq :
            weightSum (fun _ => 1) (fun i => decide (i = k) || p i) k =
              weightSum (fun _ => 1) p k := by
          apply weightSum_ext
          intro i hi
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [hne]
        simp [hEq, hpa]
      · have halt : a < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha) (Ne.symm hka)
        have ih := countTrue_point_add p a k halt hpa
        unfold countTrue at ih
        have hdec : decide (k = a) = false := by simp [hka]
        simp only [hdec, Bool.false_or, ih]
        exact Nat.add_right_comm _ 1 _

theorem countTrue_memBool_eq_length :
    ∀ (xs : List NodeId) (n : Nat),
      NodupList xs → (∀ x, x ∈ xs → x < n) →
      countTrue (memBool xs) n = xs.length
  | [], n, _, _ => by
      have hZero : ∀ k, countTrue (memBool []) k = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ m ih =>
          unfold countTrue at ih ⊢
          simp [weightSum, memBool, ih]
      exact hZero n
  | a :: t, n, NodupList.cons hnotmem hnd, hbound => by
      have ha : a < n := hbound a (List.mem_cons_self)
      have htBound : ∀ x, x ∈ t → x < n := fun x hx => hbound x (List.mem_cons_of_mem a hx)
      have ih := countTrue_memBool_eq_length t n hnd htBound
      have hpa : memBool t a = false := by
        cases h : memBool t a with
        | false => rfl
        | true =>
          exact absurd ((memBool_eq_true_iff t a).mp h) hnotmem
      have hExt :
          countTrue (memBool (a :: t)) n =
            countTrue (fun i => decide (i = a) || memBool t i) n := by
        unfold countTrue
        apply weightSum_ext
        intro i _
        simp only [memBool, List.any_cons]
        by_cases hia : i = a
        · subst hia; simp
        · have hai : a ≠ i := Ne.symm hia
          simp [hia, hai]
      rw [hExt, countTrue_point_add (memBool t) a n ha hpa, ih]
      rfl

/-- List-Based Majority Quorum Intersection Theorem:
    Two duplicate-free lists of voters in `0 .. n - 1` each of size `> n / 2` share a voter. -/
theorem list_majority_quorum_intersection
    (xs ys : List NodeId) (n : Nat)
    (hndX : NodupList xs) (hndY : NodupList ys)
    (hbX : ∀ x, x ∈ xs → x < n) (hbY : ∀ y, y ∈ ys → y < n)
    (hmajX : 2 * xs.length > n) (hmajY : 2 * ys.length > n) :
    ∃ v, v ∈ xs ∧ v ∈ ys := by
  have hcX : 2 * countTrue (memBool xs) n > n := by
    rw [countTrue_memBool_eq_length xs n hndX hbX]; exact hmajX
  have hcY : 2 * countTrue (memBool ys) n > n := by
    rw [countTrue_memBool_eq_length ys n hndY hbY]; exact hmajY
  obtain ⟨v, _, hvX, hvY⟩ := majority_quorum_intersection (memBool xs) (memBool ys) n hcX hcY
  exact ⟨v, (memBool_eq_true_iff xs v).mp hvX, (memBool_eq_true_iff ys v).mp hvY⟩

/-- Abstract Quorum System over `NodeId`: any collection of quorums whose pairs intersect. -/
structure QuorumSystem where
  isQuorum  : (NodeId → Bool) → Prop
  intersect : ∀ q₁ q₂, isQuorum q₁ → isQuorum q₂ → ∃ v, q₁ v = true ∧ q₂ v = true

/-- Every weighted majority configuration defines a valid `QuorumSystem`. -/
def weightedMajorityQuorumSystem (w : NodeId → Nat) (n : Nat) : QuorumSystem where
  isQuorum q := 2 * weightSum w q n > totalWeight w n
  intersect q₁ q₂ h₁ h₂ := by
    obtain ⟨v, _, hv₁, hv₂, _⟩ := weighted_majority_quorum_intersection w q₁ q₂ n h₁ h₂
    exact ⟨v, hv₁, hv₂⟩

/-- Every uniform majority configuration over `n` nodes defines a valid `QuorumSystem`. -/
def uniformMajorityQuorumSystem (n : Nat) : QuorumSystem :=
  weightedMajorityQuorumSystem (fun _ => 1) n

/-- Abstract Quorum Election Safety:
    Under any `QuorumSystem`, if every voter casts at most one vote per term and every
    elected leader holds a quorum of votes in its term, at most one leader can be elected
    in any given term. -/
theorem abstract_quorum_election_safety
    (QS : QuorumSystem)
    (voted : NodeId → Term → NodeId → Prop)
    (hSingleVote : ∀ v t c₁ c₂, voted v t c₁ → voted v t c₂ → c₁ = c₂)
    (l₁ l₂ : NodeId) (t : Term)
    (q₁ q₂ : NodeId → Bool)
    (hq₁ : QS.isQuorum q₁) (hq₂ : QS.isQuorum q₂)
    (hBacked₁ : ∀ v, q₁ v = true → voted v t l₁)
    (hBacked₂ : ∀ v, q₂ v = true → voted v t l₂) :
    l₁ = l₂ := by
  obtain ⟨v, hv₁, hv₂⟩ := QS.intersect q₁ q₂ hq₁ hq₂
  exact hSingleVote v t l₁ l₂ (hBacked₁ v hv₁) (hBacked₂ v hv₂)


/-! ## Section 2: Asynchronous Raft Distributed State Machine -/

/-- Raft server roles. -/
inductive Role where
  | follower
  | candidate
  | leader
  deriving DecidableEq, Repr

/-- A single replicated Raft log entry. -/
structure LogEntry where
  term : Term
  cmd  : Nat
  deriving DecidableEq, Repr

/-- Last log index (1-based length; 0 for empty log) and last log term. -/
def lastLogIndex (log : List LogEntry) : Nat := log.length

def lastLogTerm (log : List LogEntry) : Term :=
  match log.reverse with
  | [] => 0
  | e :: _ => e.term

/-- Raft §5.4.1 log up-to-dateness check:
    Candidate's log `(cLastIdx, cLastTerm)` is at least as up-to-date as voter's `vLog`. -/
def logUpToDate (cLastIdx : Nat) (cLastTerm : Term) (vLog : List LogEntry) : Bool :=
  let vTerm := lastLogTerm vLog
  let vIdx  := lastLogIndex vLog
  decide (vTerm < cLastTerm ∨ (vTerm = cLastTerm ∧ vIdx ≤ cLastIdx))

/-- Per-server Raft state. -/
structure ServerState where
  currentTerm  : Term
  votedFor     : Option NodeId
  role         : Role
  votesGranted : NodeId → Bool
  log          : List LogEntry

/-- Network messages in Raft elections and leader heartbeats. -/
inductive Msg where
  | requestVote (candidate : NodeId) (term : Term) (lastIdx : Nat) (lastTerm : Term)
  | requestVoteResp (voter : NodeId) (candidate : NodeId) (term : Term) (granted : Bool)
  | appendEntries (leader : NodeId) (term : Term)
  deriving DecidableEq, Repr

/-- Global asynchronous Raft cluster state.
    `sentMsgs` records all messages ever sent on the network; delivering any `m ∈ sentMsgs`
    models arbitrary asynchronous delay, reordering, duplication, and loss. -/
structure RaftState where
  numNodes : Nat
  servers  : NodeId → ServerState
  sentMsgs : List Msg

/-- Update a single server's state in the cluster map. -/
def updateServer (servers : NodeId → ServerState) (i : NodeId) (st : ServerState) :
    NodeId → ServerState :=
  fun j => if j = i then st else servers j

/-- Initial server state: term 0, follower, no vote cast, empty log. -/
def initServer : ServerState where
  currentTerm  := 0
  votedFor     := none
  role         := Role.follower
  votesGranted := fun _ => false
  log          := []

/-- Initial cluster state for `n` nodes. -/
def initState (n : Nat) : RaftState where
  numNodes := n
  servers  := fun _ => initServer
  sentMsgs := []

/-! ### State Transition Constructors -/

def timeoutState (s : RaftState) (i : NodeId) : RaftState :=
  let st := s.servers i
  let t' := st.currentTerm + 1
  let st' : ServerState := {
    currentTerm  := t'
    votedFor     := some i
    role         := Role.candidate
    votesGranted := fun v => decide (v = i)
    log          := st.log
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers i st'
    sentMsgs :=
      Msg.requestVoteResp i i t' true ::
      Msg.requestVote i t' (lastLogIndex st.log) (lastLogTerm st.log) ::
      s.sentMsgs }

def grantHigherState (s : RaftState) (v c : NodeId) (t : Term) : RaftState :=
  let st := s.servers v
  let st' : ServerState := {
    currentTerm  := t
    votedFor     := some c
    role         := Role.follower
    votesGranted := fun _ => false
    log          := st.log
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers v st'
    sentMsgs := Msg.requestVoteResp v c t true :: s.sentMsgs }

def grantSameState (s : RaftState) (v c : NodeId) (t : Term) : RaftState :=
  let st := s.servers v
  let st' : ServerState := {
    currentTerm  := st.currentTerm
    votedFor     := some c
    role         := st.role
    votesGranted := st.votesGranted
    log          := st.log
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers v st'
    sentMsgs := Msg.requestVoteResp v c t true :: s.sentMsgs }

def denyVoteState (s : RaftState) (v c : NodeId) (t : Term) : RaftState :=
  let st := s.servers v
  let st' : ServerState :=
    if st.currentTerm < t then
      { currentTerm  := t
        votedFor     := none
        role         := Role.follower
        votesGranted := fun _ => false
        log          := st.log }
    else st
  { numNodes := s.numNodes
    servers  := updateServer s.servers v st'
    sentMsgs := Msg.requestVoteResp v c t false :: s.sentMsgs }

def collectVoteState (s : RaftState) (c v : NodeId) : RaftState :=
  let st := s.servers c
  let st' : ServerState := {
    currentTerm  := st.currentTerm
    votedFor     := st.votedFor
    role         := st.role
    votesGranted := fun u => decide (u = v) || st.votesGranted u
    log          := st.log
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers c st'
    sentMsgs := s.sentMsgs }

def becomeLeaderState (s : RaftState) (c : NodeId) : RaftState :=
  let st := s.servers c
  let st' : ServerState := {
    currentTerm  := st.currentTerm
    votedFor     := st.votedFor
    role         := Role.leader
    votesGranted := st.votesGranted
    log          := st.log
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers c st'
    sentMsgs := Msg.appendEntries c st.currentTerm :: s.sentMsgs }

def stepDownState (s : RaftState) (i : NodeId) (t : Term) : RaftState :=
  let st := s.servers i
  let st' : ServerState := {
    currentTerm  := t
    votedFor     := none
    role         := Role.follower
    votesGranted := fun _ => false
    log          := st.log
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers i st'
    sentMsgs := s.sentMsgs }

def clientAppendState (s : RaftState) (l : NodeId) (cmd : Nat) : RaftState :=
  let st := s.servers l
  let st' : ServerState := {
    currentTerm  := st.currentTerm
    votedFor     := st.votedFor
    role         := st.role
    votesGranted := st.votesGranted
    log          := st.log ++ [{ term := st.currentTerm, cmd := cmd }]
  }
  { numNodes := s.numNodes
    servers  := updateServer s.servers l st'
    sentMsgs := s.sentMsgs }

def leaderBroadcastState (s : RaftState) (l : NodeId) : RaftState :=
  { numNodes := s.numNodes
    servers  := s.servers
    sentMsgs := Msg.appendEntries l (s.servers l).currentTerm :: s.sentMsgs }

/-- Asynchronous single-step Raft transition relation. -/
inductive Step : RaftState → RaftState → Prop where
  | timeout (s : RaftState) (i : NodeId)
      (hi : i < s.numNodes) :
      Step s (timeoutState s i)

  | handleRequestVoteGrantHigherTerm (s : RaftState) (v c : NodeId)
      (t lastIdx lastTerm : Nat)
      (hv : v < s.numNodes)
      (hMsg : Msg.requestVote c t lastIdx lastTerm ∈ s.sentMsgs)
      (hHigher : (s.servers v).currentTerm < t)
      (hUpToDate : logUpToDate lastIdx lastTerm (s.servers v).log = true) :
      Step s (grantHigherState s v c t)

  | handleRequestVoteGrantSameTerm (s : RaftState) (v c : NodeId)
      (t lastIdx lastTerm : Nat)
      (hv : v < s.numNodes)
      (hMsg : Msg.requestVote c t lastIdx lastTerm ∈ s.sentMsgs)
      (hSame : (s.servers v).currentTerm = t)
      (hCanVote : (s.servers v).votedFor = none ∨ (s.servers v).votedFor = some c)
      (hUpToDate : logUpToDate lastIdx lastTerm (s.servers v).log = true) :
      Step s (grantSameState s v c t)

  | handleRequestVoteDeny (s : RaftState) (v c : NodeId)
      (t lastIdx lastTerm : Nat)
      (hv : v < s.numNodes)
      (hMsg : Msg.requestVote c t lastIdx lastTerm ∈ s.sentMsgs) :
      Step s (denyVoteState s v c t)

  | handleRequestVoteRespGrant (s : RaftState) (c v : NodeId) (t : Term)
      (hc : c < s.numNodes)
      (hMsg : Msg.requestVoteResp v c t true ∈ s.sentMsgs)
      (hCand : (s.servers c).role = Role.candidate)
      (hTerm : (s.servers c).currentTerm = t) :
      Step s (collectVoteState s c v)

  | becomeLeader (s : RaftState) (c : NodeId)
      (hc : c < s.numNodes)
      (hCand : (s.servers c).role = Role.candidate)
      (hQuorum : 2 * countTrue (s.servers c).votesGranted s.numNodes > s.numNodes) :
      Step s (becomeLeaderState s c)

  | stepDown (s : RaftState) (i : NodeId) (t : Term)
      (hi : i < s.numNodes)
      (hHigher : (s.servers i).currentTerm < t) :
      Step s (stepDownState s i t)

  | clientAppend (s : RaftState) (l : NodeId) (cmd : Nat)
      (hl : l < s.numNodes)
      (hLead : (s.servers l).role = Role.leader) :
      Step s (clientAppendState s l cmd)

  | leaderBroadcast (s : RaftState) (l : NodeId)
      (hl : l < s.numNodes)
      (hLead : (s.servers l).role = Role.leader) :
      Step s (leaderBroadcastState s l)

/-- Reflexive-transitive closure of `Step` (multi-step execution trace). -/
inductive StepStar : RaftState → RaftState → Prop where
  | refl (s : RaftState) : StepStar s s
  | tail {s₁ s₂ s₃ : RaftState} : StepStar s₁ s₂ → Step s₂ s₃ → StepStar s₁ s₃

/-- A state `s` is reachable in an `n`-node Raft cluster if `initState n →* s`. -/
def Reachable (n : Nat) (s : RaftState) : Prop :=
  StepStar (initState n) s


/-! ## Section 3: Inductive Safety Invariants & Preservation Proofs -/

/-- Monotonicity of `numNodes` across a single transition. -/
theorem step_numNodes_eq {s s' : RaftState} (h : Step s s') :
    s'.numNodes = s.numNodes := by
  cases h <;> rfl

/-- Monotonicity of `sentMsgs` across a single transition. -/
theorem step_msgs_mono {s s' : RaftState} (h : Step s s') :
    ∀ m, m ∈ s.sentMsgs → m ∈ s'.sentMsgs := by
  cases h with
  | timeout _ _ =>
    intro m hm
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  | handleRequestVoteGrantHigherTerm _ _ _ _ _ _ _ _ _ =>
    intro m hm; exact List.mem_cons_of_mem _ hm
  | handleRequestVoteGrantSameTerm _ _ _ _ _ _ _ _ _ _ =>
    intro m hm; exact List.mem_cons_of_mem _ hm
  | handleRequestVoteDeny _ _ _ _ _ _ _ =>
    intro m hm; exact List.mem_cons_of_mem _ hm
  | handleRequestVoteRespGrant _ _ _ _ _ _ _ =>
    intro m hm; exact hm
  | becomeLeader _ _ _ _ =>
    intro m hm; exact List.mem_cons_of_mem _ hm
  | stepDown _ _ _ _ =>
    intro m hm; exact hm
  | clientAppend _ _ _ _ =>
    intro m hm; exact hm
  | leaderBroadcast _ _ _ =>
    intro m hm; exact List.mem_cons_of_mem _ hm

/-- Monotonicity of per-server `currentTerm` across a single transition. -/
theorem step_term_mono {s s' : RaftState} (h : Step s s') :
    ∀ i, (s.servers i).currentTerm ≤ (s'.servers i).currentTerm := by
  cases h with
  | timeout i _ =>
    intro j
    by_cases hji : j = i
    · subst hji; simp [timeoutState, updateServer]
    · simp [timeoutState, updateServer, hji]
  | handleRequestVoteGrantHigherTerm v _ t _ _ _ _ hHigher _ =>
    intro j
    by_cases hjv : j = v
    · subst hjv; simp [grantHigherState, updateServer]; exact Nat.le_of_lt hHigher
    · simp [grantHigherState, updateServer, hjv]
  | handleRequestVoteGrantSameTerm v _ _ _ _ _ _ _ _ _ =>
    intro j
    by_cases hjv : j = v
    · subst hjv; simp [grantSameState, updateServer]
    · simp [grantSameState, updateServer, hjv]
  | handleRequestVoteDeny v _ t _ _ _ _ =>
    intro j
    by_cases hjv : j = v
    · subst hjv
      simp only [denyVoteState, updateServer, ite_true]
      split
      · rename_i hlt; exact Nat.le_of_lt hlt
      · exact Nat.le_refl _
    · simp [denyVoteState, updateServer, hjv]
  | handleRequestVoteRespGrant c _ _ _ _ _ _ =>
    intro j
    by_cases hjc : j = c
    · subst hjc; simp [collectVoteState, updateServer]
    · simp [collectVoteState, updateServer, hjc]
  | becomeLeader c _ _ _ =>
    intro j
    by_cases hjc : j = c
    · subst hjc; simp [becomeLeaderState, updateServer]
    · simp [becomeLeaderState, updateServer, hjc]
  | stepDown i t _ hHigher =>
    intro j
    by_cases hji : j = i
    · subst hji; simp [stepDownState, updateServer]; exact Nat.le_of_lt hHigher
    · simp [stepDownState, updateServer, hji]
  | clientAppend l _ _ _ =>
    intro j
    by_cases hjl : j = l
    · subst hjl; simp [clientAppendState, updateServer]
    · simp [clientAppendState, updateServer, hjl]
  | leaderBroadcast _ _ _ =>
    intro j; exact Nat.le_refl _

theorem stepStar_numNodes_eq {s₁ s₂ : RaftState} (h : StepStar s₁ s₂) :
    s₂.numNodes = s₁.numNodes := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [step_numNodes_eq hstep, ih]

theorem stepStar_msgs_mono {s₁ s₂ : RaftState} (h : StepStar s₁ s₂) :
    ∀ m, m ∈ s₁.sentMsgs → m ∈ s₂.sentMsgs := by
  induction h with
  | refl => intro m hm; exact hm
  | tail _ hstep ih => intro m hm; exact step_msgs_mono hstep m (ih m hm)

theorem stepStar_term_mono {s₁ s₂ : RaftState} (h : StepStar s₁ s₂) :
    ∀ i, (s₁.servers i).currentTerm ≤ (s₂.servers i).currentTerm := by
  induction h with
  | refl => intro i; exact Nat.le_refl _
  | tail _ hstep ih => intro i; exact Nat.le_trans (ih i) (step_term_mono hstep i)

/-- Inductive Safety Invariant for Raft Election Safety. -/
structure RaftInv (s : RaftState) : Prop where
  /-- Every granted vote message from `v` in term `t` satisfies `t ≤ currentTerm(v)`,
      and if `t = currentTerm(v)` then `votedFor(v) = some c`. -/
  voteTermBound :
    ∀ v c t,
      Msg.requestVoteResp v c t true ∈ s.sentMsgs →
      t ≤ (s.servers v).currentTerm ∧
      (t = (s.servers v).currentTerm → (s.servers v).votedFor = some c)
  /-- Each voter `v` grants at most one candidate's vote in any given term `t`. -/
  atMostOneVotePerTerm :
    ∀ v c₁ c₂ t,
      Msg.requestVoteResp v c₁ t true ∈ s.sentMsgs →
      Msg.requestVoteResp v c₂ t true ∈ s.sentMsgs →
      c₁ = c₂
  /-- Every vote recorded in a candidate's or leader's `votesGranted` set is backed by
      a granted `requestVoteResp` message in `sentMsgs` for its current term. -/
  votesGrantedBacked :
    ∀ c v,
      c < s.numNodes →
      ((s.servers c).role = Role.candidate ∨ (s.servers c).role = Role.leader) →
      (s.servers c).votesGranted v = true →
      Msg.requestVoteResp v c (s.servers c).currentTerm true ∈ s.sentMsgs
  /-- Every current leader holds a strict majority quorum in its `votesGranted` set. -/
  leaderHasQuorum :
    ∀ l,
      l < s.numNodes →
      (s.servers l).role = Role.leader →
      2 * countTrue (s.servers l).votesGranted s.numNodes > s.numNodes
  /-- Every `appendEntries l t` ever sent is backed by a strict majority quorum of
      granted `requestVoteResp` messages for `(l, t)` in `sentMsgs`. -/
  appendEntriesHasQuorum :
    ∀ l t,
      Msg.appendEntries l t ∈ s.sentMsgs →
      ∃ q : NodeId → Bool,
        2 * countTrue q s.numNodes > s.numNodes ∧
        (∀ v, v < s.numNodes → q v = true → Msg.requestVoteResp v l t true ∈ s.sentMsgs)

/-- Initial state satisfies `RaftInv`. -/
theorem init_inv (n : Nat) : RaftInv (initState n) where
  voteTermBound := by
    intro v c t hMem
    cases hMem
  atMostOneVotePerTerm := by
    intro v c₁ c₂ t hMem _
    cases hMem
  votesGrantedBacked := by
    intro c v _ hRole _
    simp [initState, initServer] at hRole
  leaderHasQuorum := by
    intro l _ hRole
    simp [initState, initServer] at hRole
  appendEntriesHasQuorum := by
    intro l t hMem
    cases hMem

/-- Helper: lifting `appendEntriesHasQuorum` across message-monotone transitions
    when no new `appendEntries` is emitted. -/
private theorem lift_appendEntriesHasQuorum
    {s s' : RaftState}
    (hInv : RaftInv s)
    (hMono : ∀ m, m ∈ s.sentMsgs → m ∈ s'.sentMsgs)
    (hNum : s'.numNodes = s.numNodes)
    (hNoNewAE : ∀ l t, Msg.appendEntries l t ∈ s'.sentMsgs → Msg.appendEntries l t ∈ s.sentMsgs) :
    ∀ l t,
      Msg.appendEntries l t ∈ s'.sentMsgs →
      ∃ q : NodeId → Bool,
        2 * countTrue q s'.numNodes > s'.numNodes ∧
        (∀ v, v < s'.numNodes → q v = true → Msg.requestVoteResp v l t true ∈ s'.sentMsgs) := by
  intro l t hAE
  obtain ⟨q, hMaj, hBack⟩ := hInv.appendEntriesHasQuorum l t (hNoNewAE l t hAE)
  refine ⟨q, ?_, ?_⟩
  · rw [hNum]; exact hMaj
  · intro v hv hqv
    rw [hNum] at hv
    exact hMono _ (hBack v hv hqv)

/-- Core Inductive Preservation Theorem: every Raft transition preserves `RaftInv`. -/
theorem step_preserves_inv {s s' : RaftState} (hInv : RaftInv s) (hStep : Step s s') :
    RaftInv s' := by
  have hMono := step_msgs_mono hStep
  cases hStep with
  | timeout i hi =>
    constructor
    · intro v c t hMem
      simp only [timeoutState, List.mem_cons] at hMem; simp only [timeoutState]
      rcases hMem with hNew | hRV | hOld
      · cases hNew
        simp only [updateServer, ite_true]
        exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · cases hRV
      · obtain ⟨hLe, hVf⟩ := hInv.voteTermBound v c t hOld
        by_cases hvi : v = i
        · subst hvi
          simp only [updateServer, ite_true]
          exact ⟨Nat.le_succ_of_le hLe, fun hEq => absurd (hEq ▸ hLe) (Nat.not_succ_le_self _)⟩
        · simp only [updateServer, hvi, ite_false]
          exact ⟨hLe, hVf⟩
    · intro v c₁ c₂ t h₁ h₂
      simp only [timeoutState, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁New | h₁RV | h₁Old
      · cases h₁New
        rcases h₂ with h₂New | h₂RV | h₂Old
        · cases h₂New; rfl
        · cases h₂RV
        · obtain ⟨hLe, _⟩ := hInv.voteTermBound i c₂ ((s.servers i).currentTerm + 1) h₂Old
          exact absurd hLe (Nat.not_succ_le_self _)
      · cases h₁RV
      · rcases h₂ with h₂New | h₂RV | h₂Old
        · cases h₂New
          obtain ⟨hLe, _⟩ := hInv.voteTermBound i c₁ ((s.servers i).currentTerm + 1) h₁Old
          exact absurd hLe (Nat.not_succ_le_self _)
        · cases h₂RV
        · exact hInv.atMostOneVotePerTerm v c₁ c₂ t h₁Old h₂Old
    · intro c v hc hRole hVg
      by_cases hci : c = i
      · subst hci
        simp only [timeoutState, updateServer, ite_true] at hVg ⊢
        have hvi : v = c := by simpa using hVg
        subst hvi
        exact List.mem_cons_self
      · simp only [timeoutState, updateServer, hci, ite_false] at hc hRole hVg ⊢
        have hOld := hInv.votesGrantedBacked c v hc hRole hVg
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hOld)
    · intro l hl hLead
      by_cases hli : l = i
      · subst hli; simp [timeoutState, updateServer] at hLead
      · simp only [timeoutState, updateServer, hli, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · apply lift_appendEntriesHasQuorum hInv hMono rfl
      intro l t hMem
      simp only [timeoutState, List.mem_cons] at hMem
      rcases hMem with h₁ | h₂ | hOld
      · cases h₁
      · cases h₂
      · exact hOld

  | handleRequestVoteGrantHigherTerm v c t lastIdx lastTerm hv _ hHigher _ =>
    constructor
    · intro u cand term hMem
      simp only [grantHigherState, List.mem_cons] at hMem; simp only [grantHigherState]
      rcases hMem with hNew | hOld
      · cases hNew
        simp only [updateServer, ite_true]
        exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hOld
        by_cases huv : u = v
        · subst huv
          simp only [updateServer, ite_true]
          exact ⟨Nat.le_trans hLe (Nat.le_of_lt hHigher), fun hEq => absurd (Nat.lt_of_lt_of_le hHigher (hEq ▸ hLe)) (Nat.lt_irrefl _)⟩
        · simp only [updateServer, huv, ite_false]
          exact ⟨hLe, hVf⟩
    · intro u c₁ c₂ term h₁ h₂
      simp only [grantHigherState, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁New | h₁Old
      · cases h₁New
        rcases h₂ with h₂New | h₂Old
        · cases h₂New; rfl
        · obtain ⟨hLe, _⟩ := hInv.voteTermBound v c₂ t h₂Old
          exact absurd (Nat.lt_of_lt_of_le hHigher hLe) (Nat.lt_irrefl _)
      · rcases h₂ with h₂New | h₂Old
        · cases h₂New
          obtain ⟨hLe, _⟩ := hInv.voteTermBound v c₁ t h₁Old
          exact absurd (Nat.lt_of_lt_of_le hHigher hLe) (Nat.lt_irrefl _)
        · exact hInv.atMostOneVotePerTerm u c₁ c₂ term h₁Old h₂Old
    · intro cand u hcand hRole hVg
      by_cases hcv : cand = v
      · subst hcv; simp [grantHigherState, updateServer] at hRole
      · simp only [grantHigherState, updateServer, hcv, ite_false] at hcand hRole hVg ⊢
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
    · intro l hl hLead
      by_cases hlv : l = v
      · subst hlv; simp [grantHigherState, updateServer] at hLead
      · simp only [grantHigherState, updateServer, hlv, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · apply lift_appendEntriesHasQuorum hInv hMono rfl
      intro l term hMem
      simp only [grantHigherState, List.mem_cons] at hMem
      rcases hMem with h₁ | hOld
      · cases h₁
      · exact hOld

  | handleRequestVoteGrantSameTerm v c t lastIdx lastTerm hv _ hSame hCanVote _ =>
    constructor
    · intro u cand term hMem
      simp only [grantSameState, List.mem_cons] at hMem; simp only [grantSameState]
      rcases hMem with hNew | hOld
      · cases hNew
        simp only [updateServer, ite_true]
        exact ⟨Nat.le_of_eq hSame.symm, fun _ => trivial⟩
      · obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hOld
        by_cases huv : u = v
        · subst huv
          simp only [updateServer, ite_true]
          refine ⟨hLe, fun hEq => ?_⟩
          have hOldVf := hVf hEq
          cases hCanVote with
          | inl hNone => rw [hNone] at hOldVf; cases hOldVf
          | inr hSome => rw [hSome] at hOldVf; exact hOldVf
        · simp only [updateServer, huv, ite_false]
          exact ⟨hLe, hVf⟩
    · intro u c₁ c₂ term h₁ h₂
      simp only [grantSameState, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁New | h₁Old
      · cases h₁New
        rcases h₂ with h₂New | h₂Old
        · cases h₂New; rfl
        · obtain ⟨_, hVf⟩ := hInv.voteTermBound v c₂ t h₂Old
          have hOldVf := hVf hSame.symm
          cases hCanVote with
          | inl hNone => rw [hNone] at hOldVf; cases hOldVf
          | inr hSome =>
            rw [hSome] at hOldVf
            injection hOldVf
      · rcases h₂ with h₂New | h₂Old
        · cases h₂New
          obtain ⟨_, hVf⟩ := hInv.voteTermBound v c₁ t h₁Old
          have hOldVf := hVf hSame.symm
          cases hCanVote with
          | inl hNone => rw [hNone] at hOldVf; cases hOldVf
          | inr hSome =>
            rw [hSome] at hOldVf
            injection hOldVf with hEq
            exact hEq.symm
        · exact hInv.atMostOneVotePerTerm u c₁ c₂ term h₁Old h₂Old
    · intro cand u hcand hRole hVg
      by_cases hcv : cand = v
      · subst hcv
        simp only [grantSameState, updateServer, ite_true] at hcand hRole hVg ⊢
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
      · simp only [grantSameState, updateServer, hcv, ite_false] at hcand hRole hVg ⊢
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
    · intro l hl hLead
      by_cases hlv : l = v
      · subst hlv
        simp only [grantSameState, updateServer, ite_true] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
      · simp only [grantSameState, updateServer, hlv, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · apply lift_appendEntriesHasQuorum hInv hMono rfl
      intro l term hMem
      simp only [grantSameState, List.mem_cons] at hMem
      rcases hMem with h₁ | hOld
      · cases h₁
      · exact hOld

  | handleRequestVoteDeny v c t lastIdx lastTerm hv _ =>
    constructor
    · intro u cand term hMem
      simp only [denyVoteState, List.mem_cons] at hMem ⊢
      rcases hMem with hNew | hOld
      · cases hNew
      · obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hOld
        by_cases huv : u = v
        · subst huv
          simp only [updateServer, ite_true]
          split
          · rename_i hlt
            exact ⟨Nat.le_trans hLe (Nat.le_of_lt hlt), fun hEq => by dsimp at hEq; exact absurd (Nat.lt_of_lt_of_le hlt (hEq ▸ hLe)) (Nat.lt_irrefl _)⟩
          · exact ⟨hLe, hVf⟩
        · simp only [updateServer, huv, ite_false]
          exact ⟨hLe, hVf⟩
    · intro u c₁ c₂ term h₁ h₂
      simp only [denyVoteState, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁New | h₁Old
      · cases h₁New
      · rcases h₂ with h₂New | h₂Old
        · cases h₂New
        · exact hInv.atMostOneVotePerTerm u c₁ c₂ term h₁Old h₂Old
    · intro cand u hcand hRole hVg
      by_cases hcv : cand = v
      · subst hcv
        simp only [denyVoteState, updateServer, ite_true] at hcand hRole hVg ⊢
        split at hRole
        · simp at hRole
        · rename_i hnotlt
          simp only [hnotlt, ite_false] at hVg ⊢
          exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
      · simp only [denyVoteState, updateServer, hcv, ite_false] at hcand hRole hVg ⊢
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
    · intro l hl hLead
      by_cases hlv : l = v
      · subst hlv
        simp only [denyVoteState, updateServer, ite_true] at hl hLead ⊢
        split at hLead
        · simp at hLead
        · rename_i hnotlt
          simp only [hnotlt, ite_false]
          exact hInv.leaderHasQuorum l hl hLead
      · simp only [denyVoteState, updateServer, hlv, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · apply lift_appendEntriesHasQuorum hInv hMono rfl
      intro l term hMem
      simp only [denyVoteState, List.mem_cons] at hMem
      rcases hMem with h₁ | hOld
      · cases h₁
      · exact hOld

  | handleRequestVoteRespGrant c v t hc hMsg hCand hTerm =>
    constructor
    · intro u cand term hMem
      obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hMem
      by_cases huc : u = c
      · subst huc; simp only [collectVoteState, updateServer, ite_true]; exact ⟨hLe, hVf⟩
      · simp only [collectVoteState, updateServer, huc, ite_false]; exact ⟨hLe, hVf⟩
    · exact hInv.atMostOneVotePerTerm
    · intro cand u hcand hRole hVg
      by_cases hcc : cand = c
      · subst hcc
        simp only [collectVoteState, updateServer, ite_true] at hcand hRole hVg ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hVg
        cases hVg with
        | inl huv =>
          subst huv
          rw [hTerm]
          exact hMsg
        | inr hOldVg =>
          exact hInv.votesGrantedBacked cand u hcand hRole hOldVg
      · simp only [collectVoteState, updateServer, hcc, ite_false] at hcand hRole hVg ⊢
        exact hInv.votesGrantedBacked cand u hcand hRole hVg
    · intro l hl hLead
      by_cases hlc : l = c
      · subst hlc
        simp only [collectVoteState, updateServer, ite_true] at hLead
        rw [hCand] at hLead
        cases hLead
      · simp only [collectVoteState, updateServer, hlc, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · exact hInv.appendEntriesHasQuorum

  | becomeLeader c hc hCand hQuorum =>
    constructor
    · intro u cand term hMem
      simp only [becomeLeaderState, List.mem_cons] at hMem; simp only [becomeLeaderState]
      rcases hMem with hNew | hOld
      · cases hNew
      · obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hOld
        by_cases huc : u = c
        · subst huc; simp only [updateServer, ite_true]; exact ⟨hLe, hVf⟩
        · simp only [updateServer, huc, ite_false]; exact ⟨hLe, hVf⟩
    · intro u c₁ c₂ term h₁ h₂
      simp only [becomeLeaderState, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁New | h₁Old
      · cases h₁New
      · rcases h₂ with h₂New | h₂Old
        · cases h₂New
        · exact hInv.atMostOneVotePerTerm u c₁ c₂ term h₁Old h₂Old
    · intro cand u hcand hRole hVg
      by_cases hcc : cand = c
      · subst hcc
        simp only [becomeLeaderState, updateServer, ite_true] at hcand hVg ⊢
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand (Or.inl hCand) hVg)
      · simp only [becomeLeaderState, updateServer, hcc, ite_false] at hcand hRole hVg ⊢
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
    · intro l hl hLead
      by_cases hlc : l = c
      · subst hlc
        simp only [becomeLeaderState, updateServer, ite_true]
        exact hQuorum
      · simp only [becomeLeaderState, updateServer, hlc, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · intro l term hMem
      simp only [becomeLeaderState, List.mem_cons] at hMem; simp only [becomeLeaderState]
      rcases hMem with hNew | hOld
      · cases hNew
        refine ⟨(s.servers c).votesGranted, hQuorum, ?_⟩
        intro v _ hqv
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked c v hc (Or.inl hCand) hqv)
      · obtain ⟨q, hMaj, hBack⟩ := hInv.appendEntriesHasQuorum l term hOld
        exact ⟨q, hMaj, fun v hv hqv => List.mem_cons_of_mem _ (hBack v hv hqv)⟩

  | stepDown i t hi hHigher =>
    constructor
    · intro u cand term hMem
      obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hMem
      by_cases hui : u = i
      · subst hui
        simp only [stepDownState, updateServer, ite_true]
        exact ⟨Nat.le_trans hLe (Nat.le_of_lt hHigher), fun hEq => absurd (Nat.lt_of_lt_of_le hHigher (hEq ▸ hLe)) (Nat.lt_irrefl _)⟩
      · simp only [stepDownState, updateServer, hui, ite_false]
        exact ⟨hLe, hVf⟩
    · exact hInv.atMostOneVotePerTerm
    · intro cand u hcand hRole hVg
      by_cases hci : cand = i
      · subst hci; simp [stepDownState, updateServer] at hRole
      · simp only [stepDownState, updateServer, hci, ite_false] at hcand hRole hVg ⊢
        exact hInv.votesGrantedBacked cand u hcand hRole hVg
    · intro l hl hLead
      by_cases hli : l = i
      · subst hli; simp [stepDownState, updateServer] at hLead
      · simp only [stepDownState, updateServer, hli, ite_false] at hl hLead ⊢
        exact hInv.leaderHasQuorum l hl hLead
    · exact hInv.appendEntriesHasQuorum

  | clientAppend l cmd hl hLead =>
    constructor
    · intro u cand term hMem
      obtain ⟨hLe, hVf⟩ := hInv.voteTermBound u cand term hMem
      by_cases hul : u = l
      · subst hul; simp only [clientAppendState, updateServer, ite_true]; exact ⟨hLe, hVf⟩
      · simp only [clientAppendState, updateServer, hul, ite_false]; exact ⟨hLe, hVf⟩
    · exact hInv.atMostOneVotePerTerm
    · intro cand u hcand hRole hVg
      by_cases hcl : cand = l
      · subst hcl
        simp only [clientAppendState, updateServer, ite_true] at hcand hRole hVg ⊢
        exact hInv.votesGrantedBacked cand u hcand hRole hVg
      · simp only [clientAppendState, updateServer, hcl, ite_false] at hcand hRole hVg ⊢
        exact hInv.votesGrantedBacked cand u hcand hRole hVg
    · intro l' hl' hLead'
      by_cases hll : l' = l
      · subst hll
        simp only [clientAppendState, updateServer, ite_true] at hl' hLead' ⊢
        exact hInv.leaderHasQuorum l' hl' hLead'
      · simp only [clientAppendState, updateServer, hll, ite_false] at hl' hLead' ⊢
        exact hInv.leaderHasQuorum l' hl' hLead'
    · exact hInv.appendEntriesHasQuorum

  | leaderBroadcast l hl hLead =>
    constructor
    · intro u cand term hMem
      simp only [leaderBroadcastState, List.mem_cons] at hMem; simp only [leaderBroadcastState]
      rcases hMem with hNew | hOld
      · cases hNew
      · exact hInv.voteTermBound u cand term hOld
    · intro u c₁ c₂ term h₁ h₂
      simp only [leaderBroadcastState, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁New | h₁Old
      · cases h₁New
      · rcases h₂ with h₂New | h₂Old
        · cases h₂New
        · exact hInv.atMostOneVotePerTerm u c₁ c₂ term h₁Old h₂Old
    · intro cand u hcand hRole hVg
      exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked cand u hcand hRole hVg)
    · exact hInv.leaderHasQuorum
    · intro l' term hMem
      simp only [leaderBroadcastState, List.mem_cons] at hMem; simp only [leaderBroadcastState]
      rcases hMem with hNew | hOld
      · cases hNew
        refine ⟨(s.servers l).votesGranted, hInv.leaderHasQuorum l hl hLead, ?_⟩
        intro v _ hqv
        exact List.mem_cons_of_mem _ (hInv.votesGrantedBacked l v hl (Or.inr hLead) hqv)
      · obtain ⟨q, hMaj, hBack⟩ := hInv.appendEntriesHasQuorum l' term hOld
        exact ⟨q, hMaj, fun v hv hqv => List.mem_cons_of_mem _ (hBack v hv hqv)⟩

/-- Multi-step preservation of `RaftInv`. -/
theorem stepStar_preserves_inv {s₁ s₂ : RaftState} (hInv : RaftInv s₁) (h : StepStar s₁ s₂) :
    RaftInv s₂ := by
  induction h with
  | refl => exact hInv
  | tail _ hstep ih => exact step_preserves_inv ih hstep

/-- Every reachable Raft state satisfies `RaftInv`. -/
theorem reachable_inv {n : Nat} {s : RaftState} (hReach : Reachable n s) :
    RaftInv s :=
  stepStar_preserves_inv (init_inv n) hReach


/-! ## Section 4: Main Raft Election Safety Theorems -/

/-- **Main Theorem 1 (Concurrent Raft Election Safety):**
    In any reachable state of an `n`-node Raft cluster, if two nodes `l₁` and `l₂`
    are both in the `leader` role in the same term, then `l₁ = l₂`. -/
theorem raft_election_safety_concurrent
    {n : Nat} {s : RaftState} (hReach : Reachable n s)
    {l₁ l₂ : NodeId}
    (hl₁ : l₁ < s.numNodes) (hl₂ : l₂ < s.numNodes)
    (hLead₁ : (s.servers l₁).role = Role.leader)
    (hLead₂ : (s.servers l₂).role = Role.leader)
    (hSameTerm : (s.servers l₁).currentTerm = (s.servers l₂).currentTerm) :
    l₁ = l₂ := by
  have hInv := reachable_inv hReach
  have hQ₁ := hInv.leaderHasQuorum l₁ hl₁ hLead₁
  have hQ₂ := hInv.leaderHasQuorum l₂ hl₂ hLead₂
  obtain ⟨v, _, hv₁, hv₂⟩ :=
    majority_quorum_intersection
      (s.servers l₁).votesGranted (s.servers l₂).votesGranted s.numNodes hQ₁ hQ₂
  have hMsg₁ := hInv.votesGrantedBacked l₁ v hl₁ (Or.inr hLead₁) hv₁
  have hMsg₂ := hInv.votesGrantedBacked l₂ v hl₂ (Or.inr hLead₂) hv₂
  rw [hSameTerm] at hMsg₁
  exact hInv.atMostOneVotePerTerm v l₁ l₂ (s.servers l₂).currentTerm hMsg₁ hMsg₂

/-- **Main Theorem 2 (Historical / Across-Time Raft Election Safety):**
    Along any reachable execution `initState n →* s₁ →* s₂`, even if leader `l₁`
    subsequently stepped down after term `t`, if `l₁` was leader in term `t` at `s₁`
    and `l₂` is leader in term `t` at `s₂`, then `l₁ = l₂`. -/
theorem raft_election_safety_historical
    {n : Nat} {s₁ s₂ : RaftState}
    (hReach₁ : Reachable n s₁)
    (hTrace : StepStar s₁ s₂)
    {l₁ l₂ : NodeId} {t : Term}
    (hl₁ : l₁ < s₁.numNodes) (hl₂ : l₂ < s₂.numNodes)
    (hLead₁ : (s₁.servers l₁).role = Role.leader)
    (hTerm₁ : (s₁.servers l₁).currentTerm = t)
    (hLead₂ : (s₂.servers l₂).role = Role.leader)
    (hTerm₂ : (s₂.servers l₂).currentTerm = t) :
    l₁ = l₂ := by
  have hInv₁ := reachable_inv hReach₁
  have hInv₂ := stepStar_preserves_inv hInv₁ hTrace
  have hNum : s₂.numNodes = s₁.numNodes := stepStar_numNodes_eq hTrace
  have hQ₁ := hInv₁.leaderHasQuorum l₁ hl₁ hLead₁
  have hQ₂ := hInv₂.leaderHasQuorum l₂ hl₂ hLead₂
  rw [hNum] at hQ₂
  obtain ⟨v, _, hv₁, hv₂⟩ :=
    majority_quorum_intersection
      (s₁.servers l₁).votesGranted (s₂.servers l₂).votesGranted s₁.numNodes hQ₁ hQ₂
  have hMsg₁InS₁ : Msg.requestVoteResp v l₁ t true ∈ s₁.sentMsgs := by
    rw [← hTerm₁]
    exact hInv₁.votesGrantedBacked l₁ v hl₁ (Or.inr hLead₁) hv₁
  have hMsg₁InS₂ : Msg.requestVoteResp v l₁ t true ∈ s₂.sentMsgs :=
    stepStar_msgs_mono hTrace _ hMsg₁InS₁
  have hMsg₂InS₂ : Msg.requestVoteResp v l₂ t true ∈ s₂.sentMsgs := by
    rw [← hTerm₂]
    exact hInv₂.votesGrantedBacked l₂ v hl₂ (Or.inr hLead₂) hv₂
  exact hInv₂.atMostOneVotePerTerm v l₁ l₂ t hMsg₁InS₂ hMsg₂InS₂

/-- **Main Theorem 3 (AppendEntries Leader Uniqueness per Term):**
    In any reachable state, if both `appendEntries l₁ t` and `appendEntries l₂ t`
    were ever sent for the same term `t`, then `l₁ = l₂`. -/
theorem raft_election_safety_appendEntries
    {n : Nat} {s : RaftState} (hReach : Reachable n s)
    {l₁ l₂ : NodeId} {t : Term}
    (hAE₁ : Msg.appendEntries l₁ t ∈ s.sentMsgs)
    (hAE₂ : Msg.appendEntries l₂ t ∈ s.sentMsgs) :
    l₁ = l₂ := by
  have hInv := reachable_inv hReach
  obtain ⟨q₁, hMaj₁, hBack₁⟩ := hInv.appendEntriesHasQuorum l₁ t hAE₁
  obtain ⟨q₂, hMaj₂, hBack₂⟩ := hInv.appendEntriesHasQuorum l₂ t hAE₂
  obtain ⟨v, hv, hv₁, hv₂⟩ := majority_quorum_intersection q₁ q₂ s.numNodes hMaj₁ hMaj₂
  exact hInv.atMostOneVotePerTerm v l₁ l₂ t (hBack₁ v hv hv₁) (hBack₂ v hv hv₂)


/-! ## Section 5: Executable Deterministic Simulator & Concrete Witnesses -/

/-- Explicit executable Raft actions for deterministic trace simulation. -/
inductive Action where
  | timeout (i : NodeId)
  | grantVote (v c : NodeId) (t lastIdx lastTerm : Nat)
  | denyVote (v c : NodeId) (t lastIdx lastTerm : Nat)
  | collectVote (c v : NodeId) (t : Term)
  | becomeLeader (c : NodeId)
  | stepDown (i : NodeId) (t : Term)
  | clientAppend (l : NodeId) (cmd : Nat)
  | leaderBroadcast (l : NodeId)
  deriving DecidableEq, Repr

/-- Boolean membership check for `Msg` in `sentMsgs`. -/
def hasMsg (ms : List Msg) (m : Msg) : Bool :=
  ms.any (fun x => decide (x = m))

theorem hasMsg_eq_true_iff (ms : List Msg) (m : Msg) :
    hasMsg ms m = true ↔ m ∈ ms := by
  induction ms with
  | nil => simp [hasMsg]
  | cons a t ih =>
    simp only [hasMsg, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mp hTail)
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mpr hTail)

/-- Deterministic single-step executable Raft transition function. -/
def execStep (s : RaftState) : Action → Option RaftState
  | Action.timeout i =>
    if i < s.numNodes then some (timeoutState s i) else none
  | Action.grantVote v c t lastIdx lastTerm =>
    if v < s.numNodes &&
       hasMsg s.sentMsgs (Msg.requestVote c t lastIdx lastTerm) &&
       logUpToDate lastIdx lastTerm (s.servers v).log then
      let st := s.servers v
      if st.currentTerm < t then
        some (grantHigherState s v c t)
      else if st.currentTerm = t && (st.votedFor == none || st.votedFor == some c) then
        some (grantSameState s v c t)
      else none
    else none
  | Action.denyVote v c t lastIdx lastTerm =>
    if v < s.numNodes && hasMsg s.sentMsgs (Msg.requestVote c t lastIdx lastTerm) then
      some (denyVoteState s v c t)
    else none
  | Action.collectVote c v t =>
    if c < s.numNodes &&
       hasMsg s.sentMsgs (Msg.requestVoteResp v c t true) &&
       (s.servers c).role == Role.candidate &&
       (s.servers c).currentTerm == t then
      some (collectVoteState s c v)
    else none
  | Action.becomeLeader c =>
    if c < s.numNodes &&
       (s.servers c).role == Role.candidate &&
       decide (2 * countTrue (s.servers c).votesGranted s.numNodes > s.numNodes) then
      some (becomeLeaderState s c)
    else none
  | Action.stepDown i t =>
    if i < s.numNodes && (s.servers i).currentTerm < t then
      some (stepDownState s i t)
    else none
  | Action.clientAppend l cmd =>
    if l < s.numNodes && (s.servers l).role == Role.leader then
      some (clientAppendState s l cmd)
    else none
  | Action.leaderBroadcast l =>
    if l < s.numNodes && (s.servers l).role == Role.leader then
      some (leaderBroadcastState s l)
    else none

/-- Execute a list of actions sequentially from state `s`. -/
def execTrace (s : RaftState) : List Action → Option RaftState
  | [] => some s
  | a :: rest =>
    match execStep s a with
    | none => none
    | some s' => execTrace s' rest

/-- Soundness of the executable step function against the relational `Step`. -/
theorem execStep_sound {s s' : RaftState} {a : Action} (h : execStep s a = some s') :
    Step s s' := by
  cases a with
  | timeout i =>
    simp only [execStep] at h
    split at h
    · rename_i hi
      injection h with hEq
      subst hEq
      exact Step.timeout s i hi
    · cases h
  | grantVote v c t lastIdx lastTerm =>
    simp only [execStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨⟨hv, hMsgB⟩, hUtd⟩ := hCond
      have hMsg := (hasMsg_eq_true_iff s.sentMsgs _).mp hMsgB
      split at h
      · rename_i hHigher
        injection h with hEq
        subst hEq
        exact Step.handleRequestVoteGrantHigherTerm s v c t lastIdx lastTerm hv hMsg hHigher hUtd
      · split at h
        · rename_i hSameCond
          simp only [Bool.or_eq_true, beq_iff_eq] at hSameCond
          obtain ⟨hSame, hCanVote⟩ := hSameCond
          injection h with hEq
          subst hEq
          exact Step.handleRequestVoteGrantSameTerm s v c t lastIdx lastTerm hv hMsg hSame hCanVote hUtd
        · cases h
    · cases h
  | denyVote v c t lastIdx lastTerm =>
    simp only [execStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨hv, hMsgB⟩ := hCond
      have hMsg := (hasMsg_eq_true_iff s.sentMsgs _).mp hMsgB
      injection h with hEq
      subst hEq
      exact Step.handleRequestVoteDeny s v c t lastIdx lastTerm hv hMsg
    · cases h
  | collectVote c v t =>
    simp only [execStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨⟨⟨hc, hMsgB⟩, hCand⟩, hTerm⟩ := hCond
      have hMsg := (hasMsg_eq_true_iff s.sentMsgs _).mp hMsgB
      injection h with hEq
      subst hEq
      exact Step.handleRequestVoteRespGrant s c v t hc hMsg hCand hTerm
    · cases h
  | becomeLeader c =>
    simp only [execStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨⟨hc, hCand⟩, hQuorum⟩ := hCond
      injection h with hEq
      subst hEq
      exact Step.becomeLeader s c hc hCand hQuorum
    · cases h
  | stepDown i t =>
    simp only [execStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨hi, hHigher⟩ := hCond
      injection h with hEq
      subst hEq
      exact Step.stepDown s i t hi hHigher
    · cases h
  | clientAppend l cmd =>
    simp only [execStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨hl, hLead⟩ := hCond
      injection h with hEq
      subst hEq
      exact Step.clientAppend s l cmd hl hLead
    · cases h
  | leaderBroadcast l =>
    simp only [execStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split at h
    · rename_i hCond
      obtain ⟨hl, hLead⟩ := hCond
      injection h with hEq
      subst hEq
      exact Step.leaderBroadcast s l hl hLead
    · cases h

/-- Soundness of `execTrace` against `StepStar`. -/
theorem execTrace_sound {s s' : RaftState} {acts : List Action}
    (h : execTrace s acts = some s') :
    StepStar s s' := by
  induction acts generalizing s with
  | nil =>
    simp only [execTrace] at h
    injection h with hEq
    subst hEq
    exact StepStar.refl s
  | cons a rest ih =>
    simp only [execTrace] at h
    cases hStep : execStep s a with
    | none => simp [hStep] at h
    | some sMid =>
      simp [hStep] at h
      have h1 : Step s sMid := execStep_sound hStep
      have hRest : StepStar sMid s' := ih h
      have hTrans : ∀ {a b c : RaftState}, Step a b → StepStar b c → StepStar a c := by
        intro a b c hab hbc
        induction hbc with
        | refl => exact StepStar.tail (StepStar.refl a) hab
        | tail _ hstep ih' => exact StepStar.tail ih' hstep
      exact hTrans h1 hRest

/-! ### Concrete Executable Witnesses (`rfl` / `decide`) -/

/-- Witness 1: 3-node cluster where Node 0 wins term 1 with quorum `{0, 1}`
    while Node 2 also times out in term 1 and cannot steal Node 1's vote. -/
def trace3NodeElection : List Action :=
  [ Action.timeout 0,
    Action.grantVote 1 0 1 0 0,
    Action.collectVote 0 1 1,
    Action.becomeLeader 0,
    Action.timeout 2,
    Action.denyVote 1 2 1 0 0 ]

def witness3NodeFinal : Option (Role × Term × Role × Term × Nat × Nat) :=
  match execTrace (initState 3) trace3NodeElection with
  | none => none
  | some s =>
    some ( (s.servers 0).role, (s.servers 0).currentTerm,
           (s.servers 2).role, (s.servers 2).currentTerm,
           countTrue (s.servers 0).votesGranted 3,
           countTrue (s.servers 2).votesGranted 3 )

theorem witness_3node_election_rfl :
    witness3NodeFinal = some (Role.leader, 1, Role.candidate, 1, 2, 1) := rfl

/-- Witness 2: In the 3-node trace, Node 1 refuses to grant a second vote to Node 2
    in term 1 (`execStep` returns `none`). -/
theorem witness_3node_double_vote_rejected :
    (match execTrace (initState 3) trace3NodeElection with
     | none => false
     | some s => (execStep s (Action.grantVote 1 2 1 0 0)).isNone) = true := rfl

/-- Witness 3: 5-node cluster split-vote resolution in term 1:
    Node 0 gets `{0, 1, 4}` (quorum 3/5) and becomes leader; Node 2 gets `{2, 3}` (2/5)
    and is blocked from becoming leader (`execStep ... (becomeLeader 2) = none`). -/
def trace5NodeSplitVote : List Action :=
  [ Action.timeout 0,
    Action.timeout 2,
    Action.grantVote 1 0 1 0 0,
    Action.grantVote 3 2 1 0 0,
    Action.grantVote 4 0 1 0 0,
    Action.collectVote 0 1 1,
    Action.collectVote 0 4 1,
    Action.collectVote 2 3 1,
    Action.becomeLeader 0 ]

theorem witness_5node_split_vote_leader_rfl :
    (match execTrace (initState 5) trace5NodeSplitVote with
     | none => none
     | some s =>
       some ((s.servers 0).role, countTrue (s.servers 0).votesGranted 5,
             (s.servers 2).role, countTrue (s.servers 2).votesGranted 5,
             (execStep s (Action.becomeLeader 2)).isNone)) =
    some (Role.leader, 3, Role.candidate, 2, true) := rfl

/-- Witness 4: Weighted majority quorum intersection witness on weights `[4, 3, 2, 1, 1]`
    (total weight 11, strict majority ≥ 6). -/
def sampleWeights : NodeId → Nat
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | _ => 0

def quorumA (v : NodeId) : Bool := decide (v = 0 ∨ v = 1)
def quorumB (v : NodeId) : Bool := decide (v = 0 ∨ v = 2)

theorem witness_weighted_majority_decide :
    totalWeight sampleWeights 5 = 11 ∧
    weightSum sampleWeights quorumA 5 = 7 ∧
    weightSum sampleWeights quorumB 5 = 6 ∧
    2 * weightSum sampleWeights quorumA 5 > totalWeight sampleWeights 5 ∧
    2 * weightSum sampleWeights quorumB 5 > totalWeight sampleWeights 5 ∧
    (quorumA 0 = true ∧ quorumB 0 = true) := by
  decide


/-! ## Section 6: Negative Counterexample Theorems (Necessity of Hypotheses) -/

/-- **Counterexample 1 (Weakening Strict Majority to Half `2 * k ≥ N` Breaks Election Safety):**
    In a 4-node cluster (`N = 4`), if quorums only require `2 * k ≥ 4` (i.e. size ≥ 2),
    two distinct leaders `0` and `2` can both achieve half-quorums (`{0, 1}` and `{2, 3}`)
    in term 1 even though every single voter casts at most one vote in term 1. -/
theorem counterexample_half_quorum_split_brain :
    ∃ (n : Nat) (l₁ l₂ : NodeId) (t : Term)
      (q₁ q₂ : NodeId → Bool)
      (voted : NodeId → Term → NodeId → Prop),
      l₁ ≠ l₂ ∧
      2 * countTrue q₁ n ≥ n ∧
      2 * countTrue q₂ n ≥ n ∧
      (∀ v t' c₁ c₂, voted v t' c₁ → voted v t' c₂ → c₁ = c₂) ∧
      (∀ v, v < n → q₁ v = true → voted v t l₁) ∧
      (∀ v, v < n → q₂ v = true → voted v t l₂) := by
  refine ⟨4, 0, 2, 1,
    (fun v => decide (v = 0 ∨ v = 1)),
    (fun v => decide (v = 2 ∨ v = 3)),
    (fun v t' c => t' = 1 ∧ (((v = 0 ∨ v = 1) ∧ c = 0) ∨ ((v = 2 ∨ v = 3) ∧ c = 2))),
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro v t' c₁ c₂ h₁ h₂
    rcases h₁ with ⟨_, ⟨hv₁, hc₁⟩ | ⟨hv₁, hc₁⟩⟩ <;>
    rcases h₂ with ⟨_, ⟨hv₂, hc₂⟩ | ⟨hv₂, hc₂⟩⟩
    · rw [hc₁, hc₂]
    · rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
    · rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
    · rw [hc₁, hc₂]
  · intro v _ hq
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    simpa using hq
  · intro v _ hq
    refine ⟨rfl, Or.inr ⟨?_, rfl⟩⟩
    simpa using hq

/-- **Counterexample 2 (Double-Voting Breaks Election Safety Even Under Strict Majority):**
    In a 3-node cluster (`N = 3`) with strict majority quorums (`2 * k > 3`, i.e., size ≥ 2),
    if voter `1` double-votes for both candidate `0` and candidate `2` in term 1, then both
    `0` (with quorum `{0, 1}`) and `2` (with quorum `{1, 2}`) satisfy strict majority in term 1. -/
theorem counterexample_double_vote_breaks_safety :
    ∃ (n : Nat) (l₁ l₂ : NodeId) (t : Term)
      (q₁ q₂ : NodeId → Bool)
      (voted : NodeId → Term → NodeId → Prop),
      l₁ ≠ l₂ ∧
      2 * countTrue q₁ n > n ∧
      2 * countTrue q₂ n > n ∧
      (∀ v, v < n → q₁ v = true → voted v t l₁) ∧
      (∀ v, v < n → q₂ v = true → voted v t l₂) ∧
      ¬ (∀ v t' c₁ c₂, voted v t' c₁ → voted v t' c₂ → c₁ = c₂) := by
  refine ⟨3, 0, 2, 1,
    (fun v => decide (v = 0 ∨ v = 1)),
    (fun v => decide (v = 1 ∨ v = 2)),
    (fun v t' c => t' = 1 ∧ (((v = 0 ∨ v = 1) ∧ c = 0) ∨ ((v = 1 ∨ v = 2) ∧ c = 2))),
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro v _ hq
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    simpa using hq
  · intro v _ hq
    refine ⟨rfl, Or.inr ⟨?_, rfl⟩⟩
    simpa using hq
  · intro hSingle
    have h02 : (0 : NodeId) = 2 :=
      hSingle 1 1 0 2 ⟨rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩ ⟨rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    cases h02

/-- **Counterexample 3 (Distinct Terms Legitimately Permit Distinct Leaders):**
    Proves constructively that the same-term hypothesis `t₁ = t₂` in Election Safety
    is strictly necessary: in a 3-node Raft cluster, there is a valid reachable trace
    where Node 0 is elected leader in term 1 and Node 1 is elected leader in term 2. -/
def traceTwoTermsTwoLeadersPart1 : List Action :=
  [ Action.timeout 0,
    Action.grantVote 1 0 1 0 0,
    Action.collectVote 0 1 1,
    Action.becomeLeader 0 ]

def traceTwoTermsTwoLeadersPart2 : List Action :=
  [ Action.timeout 1,
    Action.grantVote 2 1 2 0 0,
    Action.collectVote 1 2 2,
    Action.becomeLeader 1 ]

theorem counterexample_distinct_terms_allow_distinct_leaders :
    ∃ (s₁ s₂ : RaftState),
      Reachable 3 s₁ ∧
      StepStar s₁ s₂ ∧
      (s₁.servers 0).role = Role.leader ∧
      (s₁.servers 0).currentTerm = 1 ∧
      (s₂.servers 1).role = Role.leader ∧
      (s₂.servers 1).currentTerm = 2 ∧
      (0 : NodeId) ≠ 1 := by
  cases h₁ : execTrace (initState 3) traceTwoTermsTwoLeadersPart1 with
  | none =>
    have : (execTrace (initState 3) traceTwoTermsTwoLeadersPart1).isSome = true := rfl
    rw [h₁] at this
    cases this
  | some s₁ =>
    cases h₂ : execTrace s₁ traceTwoTermsTwoLeadersPart2 with
    | none =>
      have : ((execTrace (initState 3) traceTwoTermsTwoLeadersPart1).bind
               (fun st => execTrace st traceTwoTermsTwoLeadersPart2)).isSome = true := rfl
      rw [h₁, Option.bind_some, h₂] at this
      cases this
    | some s₂ =>
      refine ⟨s₁, s₂, execTrace_sound h₁, execTrace_sound h₂, ?_, ?_, ?_, ?_, by decide⟩
      · have hCheck :
            (match execTrace (initState 3) traceTwoTermsTwoLeadersPart1 with
             | none => false
             | some st => (st.servers 0).role == Role.leader) = true := rfl
        rw [h₁] at hCheck
        exact beq_iff_eq.mp hCheck
      · have hCheck :
            (match execTrace (initState 3) traceTwoTermsTwoLeadersPart1 with
             | none => false
             | some st => (st.servers 0).currentTerm == 1) = true := rfl
        rw [h₁] at hCheck
        exact beq_iff_eq.mp hCheck
      · have hCheck :
            (match (execTrace (initState 3) traceTwoTermsTwoLeadersPart1).bind
                     (fun st => execTrace st traceTwoTermsTwoLeadersPart2) with
             | none => false
             | some st => (st.servers 1).role == Role.leader) = true := rfl
        rw [h₁, Option.bind_some, h₂] at hCheck
        exact beq_iff_eq.mp hCheck
      · have hCheck :
            (match (execTrace (initState 3) traceTwoTermsTwoLeadersPart1).bind
                     (fun st => execTrace st traceTwoTermsTwoLeadersPart2) with
             | none => false
             | some st => (st.servers 1).currentTerm == 2) = true := rfl
        rw [h₁, Option.bind_some, h₂] at hCheck
        exact beq_iff_eq.mp hCheck

/-- **Counterexample 4 (Non-Strict Weighted Half-Quorums Fail to Intersect):**
    With weights `[2, 2]` (total weight 4), two disjoint sets of weight 2 satisfy
    `2 * weight ≥ totalWeight` yet have empty intersection. -/
def twoNodeEqualWeights : NodeId → Nat
  | 0 => 2
  | 1 => 2
  | _ => 0

theorem counterexample_weighted_half_no_intersection :
    let q₁ : NodeId → Bool := fun v => decide (v = 0)
    let q₂ : NodeId → Bool := fun v => decide (v = 1)
    2 * weightSum twoNodeEqualWeights q₁ 2 ≥ totalWeight twoNodeEqualWeights 2 ∧
    2 * weightSum twoNodeEqualWeights q₂ 2 ≥ totalWeight twoNodeEqualWeights 2 ∧
    ∀ v, v < 2 → ¬ (q₁ v = true ∧ q₂ v = true) := by
  refine ⟨by decide, by decide, ?_⟩
  intro v _ ⟨h₁, h₂⟩
  have hv0 : v = 0 := by simpa using h₁
  have hv1 : v = 1 := by simpa using h₂
  rw [hv0] at hv1
  cases hv1

end ZedVerify.RaftElectionSafetyAtMostOneLeaderSound
