/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Codex C3 — Qualified `(module, name)` Proof-Audit Dependency Closure &
  Explicit `#unverifiedCallee` Obligations
  (`zed/selfhost/verify/proof_audit/trust_closure.zed`,
   `zed/selfhost/zedc_full/cli_tools_trust_ast.zed`,
   `zed/selfhost/zedc_full/cli_tools_trust.zed`)
  Repository: ZedPL/zedc
  Module: verify/lean/CodexC3ProofAuditQualifiedTrustClosureSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proof establishing:
    1. Qualified `(module, name)` symbol non-aliasing and lookup identity preservation.
    2. Fail-closed workspace loading and root resolution.
    3. Fuel-bounded, cycle-safe transitive dependency closure with explicit
       `#unverifiedCallee` obligations for unresolved or dangling callees.
    4. Master end-to-end soundness theorem: no unverified callee, local obligation,
       truncated traversal, or failed workspace load can ever be certified as trusted.
    5. Four constructive negative-control counterexamples proving each guard is necessary.
-/

namespace ZedVerify.CodexC3ProofAuditQualifiedTrustClosureSound

/-! ## Part 1: Core Data Model — Qualified `(module, name)` Keys & Obligations -/

/-- Qualified symbol key `(module, name)` preventing cross-module bare-name aliasing. -/
structure QualSym where
  modName : String
  symName : String
  deriving DecidableEq, Repr

/-- Explicit trust obligations collected during proof-audit dependency closure. -/
inductive ObligationKind where
  | assumeNote       : String → ObligationKind
  | foreignBoundary  : String → String → ObligationKind
  | capabilityGrant  : String → ObligationKind
  | unverifiedWaiver : String → ObligationKind
  | unverifiedCallee : QualSym → QualSym → ObligationKind
  deriving DecidableEq, Repr

/-- A single trust obligation attributed to an owning qualified symbol. -/
structure Obligation where
  owner : QualSym
  kind  : ObligationKind
  deriving DecidableEq, Repr

/-- Callee reference emitted by module resolution: resolved qualified target or unresolved target. -/
inductive CalleeTarget where
  | resolved   : QualSym → CalleeTarget
  | unresolved : QualSym → CalleeTarget
  deriving DecidableEq, Repr

/-- One qualified symbol node inside a loaded workspace trust graph. -/
structure SymbolNode where
  id               : QualSym
  localObligations : List Obligation
  callees          : List CalleeTarget
  deriving DecidableEq, Repr

/-- Loaded whole-workspace dependency graph. -/
structure TrustGraph where
  nodes : List SymbolNode
  deriving DecidableEq, Repr

/-- Result of loading workspace modules before running proof-audit closure. -/
inductive WorkspaceLoadResult where
  | ok  : TrustGraph → WorkspaceLoadResult
  | err : String → WorkspaceLoadResult
  deriving DecidableEq, Repr

/-- Trust tier assigned to a completed dependency closure. -/
inductive TrustTier where
  | verifiedPure           : TrustTier
  | trustedWithAssumptions : TrustTier
  | unverified             : TrustTier
  deriving DecidableEq, Repr

/-- Final verdict of `auditWorkspace`. -/
inductive AuditVerdict where
  | certified : QualSym → TrustTier → List QualSym → List Obligation → AuditVerdict
  | rejected  : String → AuditVerdict
  deriving DecidableEq, Repr

/-- Returns `true` iff the verdict certifies the target as fully trusted (`verifiedPure`). -/
def isCertifiedTrusted : AuditVerdict → Bool
  | .certified _ .verifiedPure _ _ => true
  | _ => false

/-! ## Part 2: Qualified Lookup, Closure Traversal & Classification -/

/-- Exact qualified `(module, name)` node lookup. -/
def lookupNode (g : TrustGraph) (q : QualSym) : Option SymbolNode :=
  g.nodes.find? (fun n => decide (n.id = q))

/-- Predicate flagging obligations that force `TrustTier.unverified`. -/
def isUnverifiedObligation : Obligation → Bool
  | ⟨_, .unverifiedWaiver _⟩   => true
  | ⟨_, .unverifiedCallee _ _⟩ => true
  | _                          => false

/-- Deterministic trust-tier classifier over the full collected obligation list. -/
def classifyObligations (obs : List Obligation) : TrustTier :=
  if obs.isEmpty then .verifiedPure
  else if obs.any isUnverifiedObligation then .unverified
  else .trustedWithAssumptions

/-- Splits a node's callees into resolved worklist edges `(owner, target)` and explicit
    `#unverifiedCallee` obligations for unresolved callees. -/
def splitCallees (owner : QualSym) : List CalleeTarget → List (QualSym × QualSym) × List Obligation
  | [] => ([], [])
  | .resolved c :: rest =>
      let (edges, obs) := splitCallees owner rest
      ((owner, c) :: edges, obs)
  | .unresolved c :: rest =>
      let (edges, obs) := splitCallees owner rest
      (edges, Obligation.mk owner (.unverifiedCallee owner c) :: obs)

/-- Fuel-bounded, cycle-safe transitive dependency closure over qualified `(module, name)` keys.
    Returns `(visited, obligations, fuelExhausted)`. -/
def walkClosure (g : TrustGraph) :
    Nat → List (QualSym × QualSym) → List QualSym → List Obligation →
    List QualSym × List Obligation × Bool
  | _, [], visited, accObs => (visited, accObs, false)
  | 0, _ :: _, visited, accObs => (visited, accObs, true)
  | fuel + 1, (caller, target) :: rest, visited, accObs =>
      if visited.contains target then
        walkClosure g fuel rest visited accObs
      else
        match lookupNode g target with
        | none =>
            let ob := Obligation.mk caller (.unverifiedCallee caller target)
            walkClosure g fuel rest visited (accObs ++ [ob])
        | some node =>
            let (nextEdges, unresObs) := splitCallees node.id node.callees
            walkClosure g fuel (nextEdges ++ rest) (target :: visited)
              (accObs ++ node.localObligations ++ unresObs)

/-- Audits a single root symbol inside a successfully loaded `TrustGraph`. -/
def auditClosureFromRoot (g : TrustGraph) (root : QualSym) (fuel : Nat) : AuditVerdict :=
  match lookupNode g root with
  | none => .rejected "missing root symbol"
  | some _ =>
      let (visited, obs, exhausted) := walkClosure g fuel [(root, root)] [] []
      if exhausted then .rejected "closure fuel exhausted"
      else .certified root (classifyObligations obs) visited obs

/-- End-to-end proof-audit entry point gating closure on workspace load success. -/
def auditWorkspace (load : WorkspaceLoadResult) (root : QualSym) (fuel : Nat) : AuditVerdict :=
  match load with
  | .err reason => .rejected reason
  | .ok g => auditClosureFromRoot g root fuel

/-! ## Part 3: Graph Reachability & Helper Lemmas -/

/-- One-step resolved call edge `u → v` in `g`. -/
def DirectEdge (g : TrustGraph) (u v : QualSym) : Prop :=
  ∃ n, lookupNode g u = some n ∧ CalleeTarget.resolved v ∈ n.callees

/-- Reflexive-transitive reachability in `g`. -/
inductive Reachable (g : TrustGraph) : QualSym → QualSym → Prop where
  | refl (u : QualSym) : Reachable g u u
  | step {u v w : QualSym} : DirectEdge g u v → Reachable g v w → Reachable g u w

theorem qualSym_distinct_modules_never_alias (m1 m2 n : String) (h : m1 ≠ m2) :
    QualSym.mk m1 n ≠ QualSym.mk m2 n := by
  intro heq; cases heq; exact h rfl

theorem lookupNode_preserves_id (g : TrustGraph) (q : QualSym) (n : SymbolNode)
    (h : lookupNode g q = some n) : n.id = q := by
  unfold lookupNode at h
  have hp := List.find?_some h
  exact of_decide_eq_true hp

theorem splitCallees_resolved_mem (owner : QualSym) (cs : List CalleeTarget) (c : QualSym)
    (h : CalleeTarget.resolved c ∈ cs) : (owner, c) ∈ (splitCallees owner cs).1 := by
  induction cs with
  | nil => cases h
  | cons hd tl ih =>
      cases hd with
      | resolved _ =>
          simp only [splitCallees]
          cases h with
          | head => exact List.Mem.head _
          | tail _ htl => exact List.Mem.tail _ (ih htl)
      | unresolved _ =>
          simp only [splitCallees]
          cases h with
          | tail _ htl => exact ih htl

theorem splitCallees_unresolved_mem (owner : QualSym) (cs : List CalleeTarget) (c : QualSym)
    (h : CalleeTarget.unresolved c ∈ cs) :
    Obligation.mk owner (.unverifiedCallee owner c) ∈ (splitCallees owner cs).2 := by
  induction cs with
  | nil => cases h
  | cons hd tl ih =>
      cases hd with
      | resolved _ =>
          simp only [splitCallees]
          cases h with
          | tail _ htl => exact ih htl
      | unresolved _ =>
          simp only [splitCallees]
          cases h with
          | head => exact List.Mem.head _
          | tail _ htl => exact List.Mem.tail _ (ih htl)

theorem splitCallees_no_unresolved_of_nil (owner : QualSym) (cs : List CalleeTarget)
    (h : (splitCallees owner cs).2 = []) (c : QualSym) : CalleeTarget.unresolved c ∉ cs := by
  intro hmem
  have hob := splitCallees_unresolved_mem owner cs c hmem
  rw [h] at hob; cases hob

theorem classifyObligations_unverified_of_mem (obs : List Obligation) (ob : Obligation)
    (hmem : ob ∈ obs) (hunv : isUnverifiedObligation ob = true) :
    classifyObligations obs = .unverified := by
  cases obs with
  | nil => cases hmem
  | cons hd tl =>
      unfold classifyObligations
      have hany : (hd :: tl).any isUnverifiedObligation = true :=
        List.any_eq_true.mpr ⟨ob, hmem, hunv⟩
      simp [hany]

theorem unverifiedCallee_forces_unverified_tier (obs : List Obligation)
    (owner caller callee : QualSym)
    (hmem : Obligation.mk owner (.unverifiedCallee caller callee) ∈ obs) :
    classifyObligations obs = .unverified :=
  classifyObligations_unverified_of_mem obs _ hmem rfl

theorem classifyObligations_verifiedPure_iff_nil (obs : List Obligation) :
    classifyObligations obs = .verifiedPure ↔ obs = [] := by
  cases obs with
  | nil => simp [classifyObligations]
  | cons hd tl =>
      unfold classifyObligations
      cases h : (hd :: tl).any isUnverifiedObligation <;> simp

/-! ## Part 4: Closure Invariants & Monotonicity -/

/-- Obligations already collected are never dropped by `walkClosure`. -/
theorem walkClosure_obs_monotone (g : TrustGraph) (fuel : Nat)
    (wl : List (QualSym × QualSym)) (vis : List QualSym) (accObs : List Obligation)
    (vis' : List QualSym) (obs' : List Obligation) (exh : Bool)
    (h : walkClosure g fuel wl vis accObs = (vis', obs', exh)) :
    ∀ ob ∈ accObs, ob ∈ obs' := by
  induction fuel generalizing wl vis accObs vis' obs' exh with
  | zero =>
      cases wl <;> (simp only [walkClosure, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact fun _ ho => ho)
  | succ k ih =>
      cases wl with
      | nil =>
          simp only [walkClosure, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; exact fun _ ho => ho
      | cons hd tl =>
          rcases hd with ⟨caller, target⟩
          simp only [walkClosure] at h
          split at h
          · exact ih tl vis accObs vis' obs' exh h
          · cases hlook : lookupNode g target with
            | none =>
                simp only [hlook] at h
                intro ob hob
                exact ih tl vis (accObs ++ [Obligation.mk caller (.unverifiedCallee caller target)])
                  vis' obs' exh h ob (List.mem_append_left _ hob)
            | some node =>
                simp only [hlook] at h
                intro ob hob
                have hmem : ob ∈ accObs ++ node.localObligations ++ (splitCallees node.id node.callees).2 :=
                  List.mem_append_left _ (List.mem_append_left _ hob)
                exact ih ((splitCallees node.id node.callees).1 ++ tl) (target :: vis)
                  (accObs ++ node.localObligations ++ (splitCallees node.id node.callees).2)
                  vis' obs' exh h ob hmem

/-- Visited symbols are never removed by `walkClosure`. -/
theorem walkClosure_vis_monotone (g : TrustGraph) (fuel : Nat)
    (wl : List (QualSym × QualSym)) (vis : List QualSym) (accObs : List Obligation)
    (vis' : List QualSym) (obs' : List Obligation) (exh : Bool)
    (h : walkClosure g fuel wl vis accObs = (vis', obs', exh)) :
    ∀ q ∈ vis, q ∈ vis' := by
  induction fuel generalizing wl vis accObs vis' obs' exh with
  | zero =>
      cases wl <;> (simp only [walkClosure, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; exact fun _ hq => hq)
  | succ k ih =>
      cases wl with
      | nil =>
          simp only [walkClosure, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _, _⟩; exact fun _ hq => hq
      | cons hd tl =>
          rcases hd with ⟨caller, target⟩
          simp only [walkClosure] at h
          split at h
          · exact ih tl vis accObs vis' obs' exh h
          · cases hlook : lookupNode g target with
            | none =>
                simp only [hlook] at h
                exact ih tl vis _ vis' obs' exh h
            | some node =>
                simp only [hlook] at h
                intro q hq
                exact ih _ (target :: vis) _ vis' obs' exh h q (List.Mem.tail _ hq)

/-- Clean node property: exists in `g`, has zero local obligations, and zero unresolved callees. -/
def NodeClean (g : TrustGraph) (q : QualSym) : Prop :=
  ∃ n, lookupNode g q = some n ∧
    n.localObligations = [] ∧
    ∀ c, CalleeTarget.unresolved c ∉ n.callees

/-- Worklist invariant for a zero-obligation, non-exhausted closure. -/
theorem walkClosure_zero_obs_invariant (g : TrustGraph) (fuel : Nat)
    (wl : List (QualSym × QualSym)) (vis : List QualSym) (vis' : List QualSym)
    (hwalk : walkClosure g fuel wl vis [] = (vis', [], false))
    (hvisClean : ∀ q ∈ vis, NodeClean g q)
    (hvisClosed : ∀ u v, u ∈ vis → DirectEdge g u v → v ∈ vis ∨ ∃ c, (c, v) ∈ wl) :
    (∀ p ∈ wl, p.2 ∈ vis') ∧
    (∀ q ∈ vis', NodeClean g q) ∧
    (∀ u v, u ∈ vis' → DirectEdge g u v → v ∈ vis') := by
  induction fuel generalizing wl vis vis' with
  | zero =>
      cases wl with
      | nil =>
          simp only [walkClosure, Prod.mk.injEq] at hwalk
          rcases hwalk with ⟨rfl, _, _⟩
          refine ⟨?_, hvisClean, ?_⟩
          · intro _ hp; cases hp
          · intro u v hu hedge
            rcases hvisClosed u v hu hedge with hv | ⟨_, hmem⟩
            · exact hv
            · cases hmem
      | cons _ _ => simp [walkClosure] at hwalk
  | succ k ih =>
      cases wl with
      | nil =>
          simp only [walkClosure, Prod.mk.injEq] at hwalk
          rcases hwalk with ⟨rfl, _, _⟩
          refine ⟨?_, hvisClean, ?_⟩
          · intro _ hp; cases hp
          · intro u v hu hedge
            rcases hvisClosed u v hu hedge with hv | ⟨_, hmem⟩
            · exact hv
            · cases hmem
      | cons hd tl =>
          rcases hd with ⟨caller, target⟩
          simp only [walkClosure] at hwalk
          split at hwalk
          · rename_i hcont
            have htargetMem : target ∈ vis := List.contains_iff_mem.mp hcont
            have hvisClosed' : ∀ u v, u ∈ vis → DirectEdge g u v → v ∈ vis ∨ ∃ c, (c, v) ∈ tl := by
              intro u v hu hedge
              rcases hvisClosed u v hu hedge with hv | ⟨c, hc⟩
              · exact Or.inl hv
              · cases hc with
                | head => exact Or.inl htargetMem
                | tail _ htl => exact Or.inr ⟨c, htl⟩
            rcases ih tl vis vis' hwalk hvisClean hvisClosed' with ⟨hwl', hclean', hclosed'⟩
            refine ⟨?_, hclean', hclosed'⟩
            intro p hp
            cases hp with
            | head => exact walkClosure_vis_monotone g k tl vis [] vis' [] false hwalk target htargetMem
            | tail _ htl => exact hwl' p htl
          · cases hlook : lookupNode g target with
            | none =>
                simp only [hlook] at hwalk
                have hcontra := walkClosure_obs_monotone g k tl vis
                  ([] ++ [Obligation.mk caller (.unverifiedCallee caller target)])
                  vis' [] false hwalk (Obligation.mk caller (.unverifiedCallee caller target)) (by simp)
                cases hcontra
            | some node =>
                simp only [hlook] at hwalk
                have hlocNil : node.localObligations = [] := by
                  cases hloc : node.localObligations with
                  | nil => rfl
                  | cons ob _ =>
                      have hcontra := walkClosure_obs_monotone g k
                        ((splitCallees node.id node.callees).1 ++ tl) (target :: vis)
                        ([] ++ node.localObligations ++ (splitCallees node.id node.callees).2)
                        vis' [] false hwalk ob (by rw [hloc]; simp)
                      cases hcontra
                have hunresNil : (splitCallees node.id node.callees).2 = [] := by
                  cases hun : (splitCallees node.id node.callees).2 with
                  | nil => rfl
                  | cons ob _ =>
                      have hcontra := walkClosure_obs_monotone g k
                        ((splitCallees node.id node.callees).1 ++ tl) (target :: vis)
                        ([] ++ node.localObligations ++ (splitCallees node.id node.callees).2)
                        vis' [] false hwalk ob (by rw [hun]; simp)
                      cases hcontra
                simp only [hlocNil, hunresNil, List.append_nil] at hwalk
                have htargetClean : NodeClean g target :=
                  ⟨node, hlook, hlocNil, splitCallees_no_unresolved_of_nil node.id node.callees hunresNil⟩
                have hvisClean' : ∀ q ∈ target :: vis, NodeClean g q := by
                  intro q hq
                  cases hq with
                  | head => exact htargetClean
                  | tail _ htl => exact hvisClean q htl
                have hvisClosed' : ∀ u v, u ∈ target :: vis → DirectEdge g u v →
                    v ∈ target :: vis ∨ ∃ c, (c, v) ∈ (splitCallees node.id node.callees).1 ++ tl := by
                  intro u v hu hedge
                  cases hu with
                  | head =>
                      rcases hedge with ⟨n', hlook', hcal⟩
                      rw [hlook] at hlook'; cases hlook'
                      exact Or.inr ⟨node.id, List.mem_append_left _ (splitCallees_resolved_mem node.id node.callees v hcal)⟩
                  | tail _ huvis =>
                      rcases hvisClosed u v huvis hedge with hv | ⟨c, hc⟩
                      · exact Or.inl (List.Mem.tail _ hv)
                      · cases hc with
                        | head => exact Or.inl (List.Mem.head _)
                        | tail _ htl => exact Or.inr ⟨c, List.mem_append_right _ htl⟩
                rcases ih ((splitCallees node.id node.callees).1 ++ tl) (target :: vis) vis'
                    hwalk hvisClean' hvisClosed' with ⟨hwl', hclean', hclosed'⟩
                refine ⟨?_, hclean', hclosed'⟩
                intro p hp
                cases hp with
                | head =>
                    exact walkClosure_vis_monotone g k ((splitCallees node.id node.callees).1 ++ tl)
                      (target :: vis) [] vis' [] false hwalk target (List.Mem.head _)
                | tail _ htl =>
                    exact hwl' p (List.mem_append_right _ htl)

/-! ## Part 5: Master Zero-Trust Soundness Theorems -/

/-- Theorem 1: A failed workspace load always returns `.rejected` and is never certified. -/
theorem failed_workspace_load_never_certified (reason : String) (root : QualSym) (fuel : Nat) :
    auditWorkspace (.err reason) root fuel = .rejected reason ∧
    isCertifiedTrusted (auditWorkspace (.err reason) root fuel) = false := by
  simp [auditWorkspace, isCertifiedTrusted]

/-- Theorem 2: A missing root symbol always returns `.rejected` and is never certified. -/
theorem missing_root_never_certified (g : TrustGraph) (root : QualSym) (fuel : Nat)
    (hmiss : lookupNode g root = none) :
    auditWorkspace (.ok g) root fuel = .rejected "missing root symbol" ∧
    isCertifiedTrusted (auditWorkspace (.ok g) root fuel) = false := by
  simp [auditWorkspace, auditClosureFromRoot, hmiss, isCertifiedTrusted]

/-- Theorem 3 (Master Soundness): If `auditWorkspace` certifies `TrustTier.verifiedPure`, then
    workspace loading succeeded and every symbol transitively reachable from `root` is visited,
    clean (exists, zero local obligations, zero unresolved callees), and has no dangling callees. -/
theorem master_certified_trusted_sound
    (load : WorkspaceLoadResult) (root r : QualSym) (fuel : Nat)
    (vis : List QualSym) (obs : List Obligation)
    (hcert : auditWorkspace load root fuel = .certified r .verifiedPure vis obs) :
    ∃ g, load = .ok g ∧ r = root ∧ obs = [] ∧ root ∈ vis ∧
      ∀ target, Reachable g root target →
        target ∈ vis ∧ NodeClean g target ∧
        (∀ c, DirectEdge g target c → (lookupNode g c).isSome = true) := by
  cases load with
  | err reason => simp [auditWorkspace] at hcert
  | ok g =>
      simp only [auditWorkspace, auditClosureFromRoot] at hcert
      cases hroot : lookupNode g root with
      | none => simp only [hroot] at hcert; cases hcert
      | some _ =>
          simp only [hroot] at hcert
          cases hwalk : walkClosure g fuel [(root, root)] [] [] with
          | mk visW restW =>
              cases restW with
              | mk obsW exhW =>
                  simp only [hwalk] at hcert
                  cases exhW with
                  | true => simp at hcert
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, AuditVerdict.certified.injEq] at hcert
                      rcases hcert with ⟨rfl, htier, rfl, rfl⟩
                      have hobsNil : obsW = [] := (classifyObligations_verifiedPure_iff_nil obsW).mp htier
                      subst hobsNil
                      rcases walkClosure_zero_obs_invariant g fuel [(root, root)] [] visW hwalk
                          (fun _ h => nomatch h) (fun _ _ h _ => nomatch h) with
                        ⟨hwl, hclean, hclosed⟩
                      have hrootVis : root ∈ visW := hwl (root, root) (List.Mem.head _)
                      refine ⟨g, rfl, rfl, rfl, hrootVis, ?_⟩
                      intro target hreach
                      have hreachVis : ∀ u v, Reachable g u v → u ∈ visW → v ∈ visW := by
                        intro u v hr hu
                        induction hr with
                        | refl _ => exact hu
                        | step hedge _ ih => exact ih (hclosed _ _ hu hedge)
                      have htVis : target ∈ visW := hreachVis root target hreach hrootVis
                      refine ⟨htVis, hclean target htVis, ?_⟩
                      intro c hedge
                      rcases hclean c (hclosed target c htVis hedge) with ⟨nc, hlookc, _, _⟩
                      simp [hlookc]

/-- Theorem 4 (Contrapositive): Any reachable unclean node (missing, unresolved callee, or
    local obligation) prevents `auditWorkspace` from ever certifying trusted for any fuel. -/
theorem unverified_callee_or_obligation_blocks_trust
    (g : TrustGraph) (root target : QualSym) (fuel : Nat)
    (hreach : Reachable g root target) (hbad : ¬ NodeClean g target) :
    isCertifiedTrusted (auditWorkspace (.ok g) root fuel) = false := by
  cases h : auditWorkspace (.ok g) root fuel with
  | rejected _ => rfl
  | certified r tier vis obs =>
      cases tier with
      | verifiedPure =>
          rcases master_certified_trusted_sound (.ok g) root r fuel vis obs h with
            ⟨_, hok, _, _, _, hall⟩
          cases hok
          exact False.elim (hbad (hall target hreach).2.1)
      | trustedWithAssumptions => rfl
      | unverified => rfl

/-- Theorem 5 (Explicit `#unverifiedCallee` Emission): A direct `.unresolved` callee on `root`
    forces `TrustTier.unverified` and records `Obligation.mk root (.unverifiedCallee root c)`. -/
theorem direct_unresolved_callee_emits_obligation
    (g : TrustGraph) (root c : QualSym) (n : SymbolNode) (fuel : Nat)
    (hlook : lookupNode g root = some n) (hcal : CalleeTarget.unresolved c ∈ n.callees)
    (hcert : auditWorkspace (.ok g) root fuel = .certified r tier vis obs) :
    tier = .unverified ∧ Obligation.mk root (.unverifiedCallee root c) ∈ obs := by
  have hid : n.id = root := lookupNode_preserves_id g root n hlook
  simp only [auditWorkspace, auditClosureFromRoot, hlook] at hcert
  cases fuel with
  | zero => simp [walkClosure] at hcert
  | succ k =>
      simp only [walkClosure, List.contains_nil, Bool.false_eq_true, ↓reduceIte, hlook] at hcert
      cases hwalk : walkClosure g k ((splitCallees n.id n.callees).1 ++ []) [root]
          ([] ++ n.localObligations ++ (splitCallees n.id n.callees).2) with
      | mk visW restW =>
          cases restW with
          | mk obsW exhW =>
              simp only [hwalk] at hcert
              cases exhW with
              | true => simp at hcert
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, AuditVerdict.certified.injEq] at hcert
                  rcases hcert with ⟨_, rfl, _, rfl⟩
                  have hobSplit : Obligation.mk n.id (.unverifiedCallee n.id c) ∈
                      (splitCallees n.id n.callees).2 :=
                    splitCallees_unresolved_mem n.id n.callees c hcal
                  have hobIn : Obligation.mk n.id (.unverifiedCallee n.id c) ∈ obsW :=
                    walkClosure_obs_monotone g k _ _ _ visW obsW false hwalk _
                      (List.mem_append_right _ hobSplit)
                  rw [hid] at hobIn
                  exact ⟨unverifiedCallee_forces_unverified_tier obsW root root c hobIn, hobIn⟩

/-! ## Part 6: Constructive Negative-Control Counterexamples -/

/-- Negative Control 1: Buggy bare-name lookup ignoring module qualification. -/
def buggyBareLookup (g : TrustGraph) (q : QualSym) : Option SymbolNode :=
  g.nodes.find? (fun n => decide (n.id.symName = q.symName))

def buggyBareWalk (g : TrustGraph) :
    Nat → List (QualSym × QualSym) → List QualSym → List Obligation →
    List QualSym × List Obligation × Bool
  | _, [], visited, accObs => (visited, accObs, false)
  | 0, _ :: _, visited, accObs => (visited, accObs, true)
  | fuel + 1, (caller, target) :: rest, visited, accObs =>
      if visited.contains target then buggyBareWalk g fuel rest visited accObs
      else match buggyBareLookup g target with
        | none => buggyBareWalk g fuel rest visited
            (accObs ++ [Obligation.mk caller (.unverifiedCallee caller target)])
        | some node =>
            let (nextEdges, unresObs) := splitCallees node.id node.callees
            buggyBareWalk g fuel (nextEdges ++ rest) (target :: visited)
              (accObs ++ node.localObligations ++ unresObs)

def buggyBareAudit (g : TrustGraph) (root : QualSym) (fuel : Nat) : AuditVerdict :=
  let (vis, obs, exh) := buggyBareWalk g fuel [(root, root)] [] []
  if exh then .rejected "fuel" else .certified root (classifyObligations obs) vis obs

def nc1Graph : TrustGraph :=
  ⟨[ { id := ⟨"modA", "helper"⟩, localObligations := [], callees := [] },
     { id := ⟨"modB", "helper"⟩, localObligations := [], callees := [.unresolved ⟨"ext", "ffi"⟩] },
     { id := ⟨"modB", "entry"⟩, localObligations := [], callees := [.resolved ⟨"modB", "helper"⟩] } ]⟩

theorem negative_control_1_bare_lookup_falsely_certifies :
    isCertifiedTrusted (buggyBareAudit nc1Graph ⟨"modB", "entry"⟩ 8) = true ∧
    isCertifiedTrusted (auditWorkspace (.ok nc1Graph) ⟨"modB", "entry"⟩ 8) = false := by decide

/-- Negative Control 2: Buggy walker silently dropping unresolved/missing callees. -/
def buggyDropUnresolvedWalk (g : TrustGraph) :
    Nat → List QualSym → List QualSym → List Obligation → List QualSym × List Obligation
  | _, [], visited, accObs => (visited, accObs)
  | 0, _ :: _, visited, accObs => (visited, accObs)
  | fuel + 1, target :: rest, visited, accObs =>
      if visited.contains target then buggyDropUnresolvedWalk g fuel rest visited accObs
      else match lookupNode g target with
        | none => buggyDropUnresolvedWalk g fuel rest visited accObs
        | some node =>
            let nextTargets := (splitCallees node.id node.callees).1.map Prod.snd
            buggyDropUnresolvedWalk g fuel (nextTargets ++ rest) (target :: visited)
              (accObs ++ node.localObligations)

def buggyDropUnresolvedAudit (g : TrustGraph) (root : QualSym) (fuel : Nat) : AuditVerdict :=
  let (vis, obs) := buggyDropUnresolvedWalk g fuel [root] [] []
  .certified root (classifyObligations obs) vis obs

def nc2Graph : TrustGraph :=
  ⟨[ { id := ⟨"app", "main"⟩, localObligations := [], callees := [.unresolved ⟨"ext", "unknown"⟩] } ]⟩

theorem negative_control_2_dropping_unverified_callee_falsely_certifies :
    isCertifiedTrusted (buggyDropUnresolvedAudit nc2Graph ⟨"app", "main"⟩ 8) = true ∧
    isCertifiedTrusted (auditWorkspace (.ok nc2Graph) ⟨"app", "main"⟩ 8) = false := by decide

/-- Negative Control 3: Buggy auditor ignoring `WorkspaceLoadResult.err` via fallback graph. -/
def buggyIgnoreLoadErrorAudit (fallback : TrustGraph) (load : WorkspaceLoadResult)
    (root : QualSym) (fuel : Nat) : AuditVerdict :=
  match load with
  | .ok g => auditClosureFromRoot g root fuel
  | .err _ => auditClosureFromRoot fallback root fuel

def nc3FallbackGraph : TrustGraph :=
  ⟨[ { id := ⟨"sec", "verify"⟩, localObligations := [], callees := [] } ]⟩

theorem negative_control_3_ignoring_failed_load_falsely_certifies :
    isCertifiedTrusted
      (buggyIgnoreLoadErrorAudit nc3FallbackGraph (.err "parse failure") ⟨"sec", "verify"⟩ 8) = true ∧
    isCertifiedTrusted
      (auditWorkspace (.err "parse failure") ⟨"sec", "verify"⟩ 8) = false := by decide

/-- Negative Control 4: Buggy auditor ignoring fuel exhaustion and certifying truncated walk. -/
def buggyIgnoreFuelAudit (g : TrustGraph) (root : QualSym) (fuel : Nat) : AuditVerdict :=
  let (vis, obs, _) := walkClosure g fuel [(root, root)] [] []
  .certified root (classifyObligations obs) vis obs

def nc4Graph : TrustGraph :=
  ⟨[ { id := ⟨"m", "a"⟩, localObligations := [], callees := [.resolved ⟨"m", "b"⟩] },
     { id := ⟨"m", "b"⟩, localObligations := [], callees := [.resolved ⟨"m", "c"⟩] },
     { id := ⟨"m", "c"⟩, localObligations := [], callees := [.unresolved ⟨"ext", "untrusted"⟩] } ]⟩

theorem negative_control_4_ignoring_fuel_exhaustion_falsely_certifies :
    isCertifiedTrusted (buggyIgnoreFuelAudit nc4Graph ⟨"m", "a"⟩ 2) = true ∧
    isCertifiedTrusted (auditWorkspace (.ok nc4Graph) ⟨"m", "a"⟩ 2) = false := by decide

end ZedVerify.CodexC3ProofAuditQualifiedTrustClosureSound
