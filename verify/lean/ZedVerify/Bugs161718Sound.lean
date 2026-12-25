/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proofs for Bugs #16, #17, and #18:
  (1) Bug #16 (`SubdagSubstTransitiveLiveSound`, `zed/selfhost/opt/egraph/zir_bridge/subdag.zed`):
      Bounded transitive substitution chain resolution (`resolveSubst`) preserves
      liveness of transitively substituted definers without divergence on cycles,
      and complete child-region traversal covers all 7 region-carrying RVSDG node
      kinds (`Gamma`, `Theta`, `Lambda`, `ElseHandle`, `ParBool`, `ParFork`,
      `DagSchedule`), with decidable counterexamples for 1-hop lookup and omitted
      `ParFork`/`DagSchedule`.
  (2) Bug #17 (`StreamBridgeAccDomainSound`, `zed/selfhost/opt/stream_bridge_lower.zed`):
      Seeding fused `Theta` accumulator facts from the widened loop-carried
      `acc_params` invariant is inductive for all `n : Nat` iterations, preserving
      exact constant-folding semantics, with a decidable counterexample showing
      singleton `init_acc` (`[0..=0]`) mis-constant-folds `foldN 0 (a + 2*i + 1) n`
      away from `n^2`.
  (3) Bug #18 (`DiscardReindexCarrierSound`, `zed/selfhost/opt/laws/group_d2.zed`,
      `zed/selfhost/opt/laws/group_a2.zed`, `zed/selfhost/verify/law_replay/group_a2.zed`):
      `discardCarrier Range = Map` and `discardCarrier Array = Map` preserve Law 5
      (`DiscardReindexCommutation`) value and runtime carrier-tag soundness, with
      decidable `#typeMismatch` counterexamples when copying `Range` or `Array`
      carriers onto `Discard`.
-/
namespace ZedVerify.Bugs161718Sound

/-! ## 1. Bug #16 — `SubdagSubstTransitiveLiveSound` -/

def lookupSubst : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, val) :: rest, v => if k == v then some val else lookupSubst rest v

def oneHopLookup (m : List (Nat × Nat)) (v : Nat) : Nat :=
  match lookupSubst m v with
  | some next => next
  | none => v

def resolveSubst (m : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v =>
      match lookupSubst m v with
      | some next => if next == v then v else resolveSubst m fuel next
      | none => v

def IsFixedPoint (m : List (Nat × Nat)) (v : Nat) : Prop :=
  match lookupSubst m v with
  | none => True
  | some next => next = v

inductive StepChain (m : List (Nat × Nat)) : Nat → Nat → Nat → Prop where
  | zero (v : Nat) : StepChain m 0 v v
  | step {k u w z : Nat} (hl : lookupSubst m u = some w) (hne : w ≠ u)
      (hrest : StepChain m k w z) : StepChain m (k + 1) u z

theorem resolveSubst_zero (m : List (Nat × Nat)) (v : Nat) :
    resolveSubst m 0 v = v := rfl
/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_zero

theorem resolveSubst_fixed_point (m : List (Nat × Nat)) (v : Nat)
    (hfp : IsFixedPoint m v) :
    ∀ fuel, resolveSubst m fuel v = v := by
  intro fuel
  cases fuel with
  | zero => rfl
  | succ f =>
      unfold resolveSubst
      unfold IsFixedPoint at hfp
      cases hl : lookupSubst m v with
      | none => rfl
      | some next =>
          rw [hl] at hfp
          subst hfp
          simp

/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_fixed_point

theorem resolveSubst_self_loop_stable (m : List (Nat × Nat)) (v : Nat)
    (hself : lookupSubst m v = some v) :
    ∀ fuel, resolveSubst m fuel v = v := by
  intro fuel
  apply resolveSubst_fixed_point m v
  unfold IsFixedPoint
  rw [hself]

/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_self_loop_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_self_loop_stable

theorem resolveSubst_fixed_idempotent (m : List (Nat × Nat)) (fuel v : Nat)
    (hfp : IsFixedPoint m (resolveSubst m fuel v)) :
    ∀ f2, resolveSubst m f2 (resolveSubst m fuel v) = resolveSubst m fuel v :=
  resolveSubst_fixed_point m (resolveSubst m fuel v) hfp

/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_fixed_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_fixed_idempotent

theorem resolveSubst_chain_exact (m : List (Nat × Nat)) :
    ∀ {k u z fuel : Nat},
      StepChain m k u z → IsFixedPoint m z → k ≤ fuel →
      resolveSubst m fuel u = z := by
  intro k u z fuel hchain hfp hle
  induction hchain generalizing fuel with
  | zero v =>
      exact resolveSubst_fixed_point m v hfp fuel
  | @step k u w z hl hne hrest ih =>
      cases fuel with
      | zero => omega
      | succ f =>
          unfold resolveSubst
          rw [hl]
          dsimp only
          have hbeq : (w == u) = false := beq_false_of_ne hne
          rw [hbeq]
          exact ih hfp (Nat.le_of_succ_le_succ hle)

/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_chain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_chain_exact

theorem resolveSubst_preserves_transitive_live (m : List (Nat × Nat))
    (results : List Nat) (k vRoot vDef fuel : Nat)
    (hroot : vRoot ∈ results)
    (hchain : StepChain m k vRoot vDef)
    (hfp : IsFixedPoint m vDef)
    (hle : k ≤ fuel) :
    vDef ∈ results.map (resolveSubst m fuel) := by
  have hres : resolveSubst m fuel vRoot = vDef :=
    resolveSubst_chain_exact m hchain hfp hle
  rw [← hres]
  exact List.mem_map_of_mem hroot

/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_preserves_transitive_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_preserves_transitive_live

def twoCycleSubst : List (Nat × Nat) := [(20, 21), (21, 20)]

theorem resolveSubst_cycle_bounded :
    ∀ fuel : Nat,
      (resolveSubst twoCycleSubst fuel 20 = 20 ∨ resolveSubst twoCycleSubst fuel 20 = 21) ∧
      (resolveSubst twoCycleSubst fuel 21 = 20 ∨ resolveSubst twoCycleSubst fuel 21 = 21) := by
  intro fuel
  induction fuel with
  | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | succ f ih =>
      constructor
      · simp only [resolveSubst, twoCycleSubst, lookupSubst]
        exact ih.2
      · simp only [resolveSubst, twoCycleSubst, lookupSubst]
        exact ih.1

/-- info: 'ZedVerify.Bugs161718Sound.resolveSubst_cycle_bounded' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.resolveSubst_cycle_bounded

def bug16ChainSubst : List (Nat × Nat) := [(3, 2), (2, 1), (1, 99)]

theorem bug16_one_hop_counterexample :
    oneHopLookup bug16ChainSubst 3 = 2 ∧
    resolveSubst bug16ChainSubst 3 3 = 99 ∧
    (99 ∈ [3].map (oneHopLookup bug16ChainSubst)) = false ∧
    (99 ∈ [3].map (resolveSubst bug16ChainSubst 3)) = true := by
  decide

/-- info: 'ZedVerify.Bugs161718Sound.bug16_one_hop_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.bug16_one_hop_counterexample

inductive RvsdgNode where
  | constNode (out : Nat)
  | primNode (inputs : List Nat) (out : Nat)
  | gamma (branches : List Nat)
  | theta (body : Nat)
  | lambda (body : Nat)
  | elseHandle (body : Nat) (handlers : List Nat) (defaultArm : Option Nat)
  | parBool (branches : List Nat)
  | parFork (branches : List Nat)
  | dagSchedule (chunks : List Nat)
  deriving DecidableEq, Repr

def childRegionsComplete : RvsdgNode → List Nat
  | .constNode _ => []
  | .primNode _ _ => []
  | .gamma branches => branches
  | .theta body => [body]
  | .lambda body => [body]
  | .elseHandle body handlers defaultArm =>
      match defaultArm with
      | some d => body :: handlers ++ [d]
      | none => body :: handlers
  | .parBool branches => branches
  | .parFork branches => branches
  | .dagSchedule chunks => chunks

def childRegionsBuggy : RvsdgNode → List Nat
  | .constNode _ => []
  | .primNode _ _ => []
  | .gamma branches => branches
  | .theta body => [body]
  | .lambda body => [body]
  | .elseHandle body handlers defaultArm =>
      match defaultArm with
      | some d => body :: handlers ++ [d]
      | none => body :: handlers
  | .parBool branches => branches
  | .parFork _ => []
  | .dagSchedule _ => []

inductive DirectChildRegion : RvsdgNode → Nat → Prop where
  | gamma {bs r} (h : r ∈ bs) : DirectChildRegion (.gamma bs) r
  | theta (body : Nat) : DirectChildRegion (.theta body) body
  | lambda (body : Nat) : DirectChildRegion (.lambda body) body
  | elseBody (body : Nat) (hs : List Nat) (d : Option Nat) :
      DirectChildRegion (.elseHandle body hs d) body
  | elseHandler {body hs d r} (h : r ∈ hs) :
      DirectChildRegion (.elseHandle body hs d) r
  | elseDefault (body : Nat) (hs : List Nat) (d : Nat) :
      DirectChildRegion (.elseHandle body hs (some d)) d
  | parBool {bs r} (h : r ∈ bs) : DirectChildRegion (.parBool bs) r
  | parFork {bs r} (h : r ∈ bs) : DirectChildRegion (.parFork bs) r
  | dagSchedule {cs r} (h : r ∈ cs) : DirectChildRegion (.dagSchedule cs) r

theorem childRegionsComplete_covers_parFork (bs : List Nat) (r : Nat) (h : r ∈ bs) :
    r ∈ childRegionsComplete (.parFork bs) := h

/-- info: 'ZedVerify.Bugs161718Sound.childRegionsComplete_covers_parFork' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.childRegionsComplete_covers_parFork

theorem childRegionsComplete_covers_dagSchedule (cs : List Nat) (r : Nat) (h : r ∈ cs) :
    r ∈ childRegionsComplete (.dagSchedule cs) := h

/-- info: 'ZedVerify.Bugs161718Sound.childRegionsComplete_covers_dagSchedule' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.childRegionsComplete_covers_dagSchedule

theorem childRegionsComplete_covers_all_seven (n : RvsdgNode) (r : Nat)
    (h : DirectChildRegion n r) :
    r ∈ childRegionsComplete n := by
  cases h with
  | gamma hr => exact hr
  | theta _ => exact List.Mem.head _
  | lambda _ => exact List.Mem.head _
  | elseBody _ hs d =>
      cases d with
      | none => exact List.Mem.head _
      | some _ => exact List.Mem.head _
  | elseHandler hr =>
      rename_i d
      cases d with
      | none => exact List.Mem.tail _ hr
      | some _ =>
          simp only [childRegionsComplete]
          exact List.Mem.tail _ (List.mem_append_left _ hr)
  | elseDefault body hs d =>
      simp only [childRegionsComplete]
      exact List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))
  | parBool hr => exact hr
  | parFork hr => exact hr
  | dagSchedule hr => exact hr

/-- info: 'ZedVerify.Bugs161718Sound.childRegionsComplete_covers_all_seven' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.childRegionsComplete_covers_all_seven

inductive ReachableRegion (regions : Nat → List RvsdgNode) : Nat → Nat → Prop where
  | refl (r : Nat) : ReachableRegion regions r r
  | step {r0 r1 r2 : Nat} {n : RvsdgNode}
      (hreach : ReachableRegion regions r0 r1)
      (hnode : n ∈ regions r1)
      (hchild : DirectChildRegion n r2) :
      ReachableRegion regions r0 r2

inductive ReachableVia (children : RvsdgNode → List Nat) (regions : Nat → List RvsdgNode) :
    Nat → Nat → Prop where
  | refl (r : Nat) : ReachableVia children regions r r
  | step {r0 r1 r2 : Nat} {n : RvsdgNode}
      (hreach : ReachableVia children regions r0 r1)
      (hnode : n ∈ regions r1)
      (hchild : r2 ∈ children n) :
      ReachableVia children regions r0 r2

theorem childRegionsComplete_reachable_sound (regions : Nat → List RvsdgNode)
    {r0 r : Nat} (h : ReachableRegion regions r0 r) :
    ReachableVia childRegionsComplete regions r0 r := by
  induction h with
  | refl => exact ReachableVia.refl r0
  | step _ hnode hchild ih =>
      exact ReachableVia.step ih hnode (childRegionsComplete_covers_all_seven _ _ hchild)

/-- info: 'ZedVerify.Bugs161718Sound.childRegionsComplete_reachable_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.childRegionsComplete_reachable_sound

theorem bug16_missing_parFork_dagSchedule_counterexample :
    childRegionsBuggy (.parFork [10, 11]) = [] ∧
    childRegionsBuggy (.dagSchedule [20, 21]) = [] ∧
    (10 ∈ childRegionsComplete (.parFork [10, 11])) = true ∧
    (20 ∈ childRegionsComplete (.dagSchedule [20, 21])) = true := by
  decide

/-- info: 'ZedVerify.Bugs161718Sound.bug16_missing_parFork_dagSchedule_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.bug16_missing_parFork_dagSchedule_counterexample

/-! ## 2. Bug #17 — `StreamBridgeAccDomainSound` -/

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.mem (iv : Interval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

def Interval.singleton (c : Int) : Interval := ⟨c, c⟩

def Interval.join (a b : Interval) : Interval :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

inductive AccDomain where
  | interval (iv : Interval)
  | top
  deriving DecidableEq, Repr

def AccDomain.mem : AccDomain → Int → Prop
  | .interval iv, x => iv.mem x
  | .top, _ => True

def Interval.widen (prev next : Interval) : AccDomain :=
  if next.lo < prev.lo ∨ next.hi > prev.hi then .top else .interval prev

def AccDomain.asConst : AccDomain → Option Int
  | .interval iv => if iv.lo == iv.hi then some iv.lo else none
  | .top => none

structure ThetaFold where
  init : Int
  step : Int → Nat → Int
  cond : Int → Nat → Bool

def foldN (init : Int) (step : Int → Nat → Int) : Nat → Int
  | 0 => init
  | n + 1 => step (foldN init step n) n

def foldNWithConstFold (d : AccDomain) (init : Int) (step : Int → Nat → Int) : Nat → Int
  | 0 => init
  | n + 1 =>
      match d.asConst with
      | some c => c
      | none => step (foldNWithConstFold d init step n) n

theorem interval_mem_join_left (a b : Interval) (x : Int) (h : a.mem x) :
    (a.join b).mem x := by
  simp only [Interval.mem, Interval.join] at *
  constructor <;> omega

/-- info: 'ZedVerify.Bugs161718Sound.interval_mem_join_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.interval_mem_join_left

theorem interval_mem_join_right (a b : Interval) (x : Int) (h : b.mem x) :
    (a.join b).mem x := by
  simp only [Interval.mem, Interval.join] at *
  constructor <;> omega

/-- info: 'ZedVerify.Bugs161718Sound.interval_mem_join_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.interval_mem_join_right

theorem accDomain_widen_sound (prev next : Interval) (x : Int) :
    (prev.mem x → (Interval.widen prev next).mem x) ∧
    (next.mem x → (Interval.widen prev next).mem x) := by
  unfold Interval.widen
  split
  · exact ⟨fun _ => trivial, fun _ => trivial⟩
  · rename_i hnot
    constructor
    · intro hp; exact hp
    · intro hn
      unfold AccDomain.mem Interval.mem at *
      omega

/-- info: 'ZedVerify.Bugs161718Sound.accDomain_widen_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.accDomain_widen_sound

theorem theta_foldN_inductive (f : ThetaFold) (d : AccDomain)
    (hinit : d.mem f.init)
    (hstep : ∀ a i, d.mem a → d.mem (f.step a i)) :
    ∀ n : Nat, d.mem (foldN f.init f.step n) := by
  intro n
  induction n with
  | zero => exact hinit
  | succ k ih => exact hstep (foldN f.init f.step k) k ih

/-- info: 'ZedVerify.Bugs161718Sound.theta_foldN_inductive' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.theta_foldN_inductive

theorem accDomain_asConst_eq (d : AccDomain) (c x : Int)
    (hc : d.asConst = some c) (hmem : d.mem x) :
    x = c := by
  cases d with
  | top => simp [AccDomain.asConst] at hc
  | interval iv =>
      simp only [AccDomain.asConst] at hc
      split at hc
      · rename_i heq
        have hlo : iv.lo = iv.hi := eq_of_beq heq
        injection hc with hlc
        subst hlc
        unfold AccDomain.mem Interval.mem at hmem
        omega
      · cases hc

/-- info: 'ZedVerify.Bugs161718Sound.accDomain_asConst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.accDomain_asConst_eq

theorem constFold_sound_under_inductive_domain (f : ThetaFold) (d : AccDomain)
    (hinit : d.mem f.init)
    (hstep : ∀ a i, d.mem a → d.mem (f.step a i)) :
    ∀ n : Nat, foldNWithConstFold d f.init f.step n = foldN f.init f.step n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold foldNWithConstFold foldN
      cases hc : d.asConst with
      | none =>
          rw [ih]
      | some c =>
          have hmem : d.mem (foldN f.init f.step (k + 1)) :=
            theta_foldN_inductive f d hinit hstep (k + 1)
          have heq : foldN f.init f.step (k + 1) = c :=
            accDomain_asConst_eq d c _ hc hmem
          exact heq.symm

/-- info: 'ZedVerify.Bugs161718Sound.constFold_sound_under_inductive_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.constFold_sound_under_inductive_domain

theorem top_domain_inductive_and_no_misconst (f : ThetaFold) :
    AccDomain.top.asConst = none ∧
    ∀ n : Nat, foldNWithConstFold .top f.init f.step n = foldN f.init f.step n := by
  constructor
  · rfl
  · exact constFold_sound_under_inductive_domain f .top trivial (fun _ _ _ => trivial)

/-- info: 'ZedVerify.Bugs161718Sound.top_domain_inductive_and_no_misconst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.top_domain_inductive_and_no_misconst

def oddStep (a : Int) (i : Nat) : Int := a + (2 * (i : Int) + 1)

theorem odd_sum_foldN_eq_sq :
    ∀ n : Nat, foldN 0 oddStep n = (n : Int) * (n : Int) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [foldN, oddStep, ih]
      have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hcast]
      have h1 : ((k : Int) + 1) * ((k : Int) + 1) =
          (k : Int) * (k : Int) + (2 * (k : Int) + 1) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      omega

/-- info: 'ZedVerify.Bugs161718Sound.odd_sum_foldN_eq_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.odd_sum_foldN_eq_sq

theorem bug17_singleton_init_counterexample :
    (AccDomain.interval (Interval.singleton 0)).asConst = some 0 ∧
    oddStep 0 0 = 1 ∧
    foldN 0 oddStep 5 = 25 ∧
    foldNWithConstFold (.interval (Interval.singleton 0)) 0 oddStep 5 = 0 ∧
    foldNWithConstFold .top 0 oddStep 5 = 25 := by
  decide

/-- info: 'ZedVerify.Bugs161718Sound.bug17_singleton_init_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.bug17_singleton_init_counterexample

/-! ## 3. Bug #18 — `DiscardReindexCarrierSound` -/

inductive Carrier where
  | range
  | array
  | map
  | set
  deriving DecidableEq, Repr

def discardCarrier : Carrier → Carrier
  | .range => .map
  | .array => .map
  | .map => .map
  | .set => .set

structure TaggedColl where
  carrier : Carrier
  entries : List (Int × Int)
  deriving DecidableEq, Repr

inductive RuntimeOutcome where
  | ok (val : TaggedColl)
  | typeMismatch
  deriving DecidableEq, Repr

def evalDiscard (c : TaggedColl) (p : Int → Bool) : TaggedColl :=
  ⟨discardCarrier c.carrier, c.entries.filter (fun kv => !p kv.1)⟩

def evalReindex (c : TaggedColl) (f : Int → Int) : TaggedColl :=
  ⟨.map, c.entries.map (fun kv => (f kv.1, kv.2))⟩

def checkCarrier (expected : Carrier) (v : TaggedColl) : RuntimeOutcome :=
  if v.carrier == expected then .ok v else .typeMismatch

theorem discardCarrier_range_eq_map :
    discardCarrier .range = .map := rfl

/-- info: 'ZedVerify.Bugs161718Sound.discardCarrier_range_eq_map' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.discardCarrier_range_eq_map

theorem discardCarrier_array_eq_map :
    discardCarrier .array = .map := rfl

/-- info: 'ZedVerify.Bugs161718Sound.discardCarrier_array_eq_map' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.discardCarrier_array_eq_map

theorem discardCarrier_idempotent (c : Carrier) :
    discardCarrier (discardCarrier c) = discardCarrier c := by
  cases c <;> rfl

/-- info: 'ZedVerify.Bugs161718Sound.discardCarrier_idempotent' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.discardCarrier_idempotent

theorem discard_reindex_entries_commute (entries : List (Int × Int))
    (f : Int → Int) (p : Int → Bool) :
    (entries.map (fun kv => (f kv.1, kv.2))).filter (fun kv => !p kv.1) =
    (entries.filter (fun kv => !p (f kv.1))).map (fun kv => (f kv.1, kv.2)) := by
  induction entries with
  | nil => rfl
  | cons kv rest ih =>
      simp only [List.map_cons, List.filter_cons]
      cases hp : p (f kv.1) with
      | true =>
          simp [ih]
      | false =>
          simp [ih]

/-- info: 'ZedVerify.Bugs161718Sound.discard_reindex_entries_commute' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.discard_reindex_entries_commute

theorem law5_discard_reindex_commutation_sound (c : TaggedColl)
    (f : Int → Int) (p : Int → Bool) :
    evalDiscard (evalReindex c f) p =
    evalReindex (evalDiscard c (fun k => p (f k))) f := by
  unfold evalDiscard evalReindex
  simp only [discardCarrier]
  congr 1
  exact discard_reindex_entries_commute c.entries f p

/-- info: 'ZedVerify.Bugs161718Sound.law5_discard_reindex_commutation_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.law5_discard_reindex_commutation_sound

theorem law5_commuted_discard_carrier_sound (c : TaggedColl)
    (f : Int → Int) (p : Int → Bool) :
    checkCarrier (discardCarrier c.carrier) (evalDiscard c (fun k => p (f k))) =
    .ok (evalDiscard c (fun k => p (f k))) := by
  unfold checkCarrier evalDiscard
  simp

/-- info: 'ZedVerify.Bugs161718Sound.law5_commuted_discard_carrier_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.law5_commuted_discard_carrier_sound

theorem bug18_copy_range_carrier_typeMismatch_counterexample :
    checkCarrier .range (evalDiscard ⟨.range, [(0, 10), (1, 20)]⟩ (fun k => k == 0)) =
      .typeMismatch ∧
    checkCarrier (discardCarrier .range) (evalDiscard ⟨.range, [(0, 10), (1, 20)]⟩ (fun k => k == 0)) =
      .ok ⟨.map, [(1, 20)]⟩ := by
  decide

/-- info: 'ZedVerify.Bugs161718Sound.bug18_copy_range_carrier_typeMismatch_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.bug18_copy_range_carrier_typeMismatch_counterexample

theorem bug18_copy_array_carrier_typeMismatch_counterexample :
    checkCarrier .array (evalDiscard ⟨.array, [(0, 10), (1, 20)]⟩ (fun k => k == 1)) =
      .typeMismatch ∧
    checkCarrier (discardCarrier .array) (evalDiscard ⟨.array, [(0, 10), (1, 20)]⟩ (fun k => k == 1)) =
      .ok ⟨.map, [(0, 10)]⟩ := by
  decide

/-- info: 'ZedVerify.Bugs161718Sound.bug18_copy_array_carrier_typeMismatch_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Bugs161718Sound.bug18_copy_array_carrier_typeMismatch_counterexample

end ZedVerify.Bugs161718Sound
